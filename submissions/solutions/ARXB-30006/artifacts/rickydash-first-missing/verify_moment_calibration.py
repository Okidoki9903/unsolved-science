"""Independent rational/Decimal verification from count distributions and logarithmic derivatives."""
from collections import Counter, defaultdict
from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json

from check import ordered
from check_unordered import forget
from finite_check import direct_count_bounds
from full_calibration import balanced_coupons


GRID = 10**49
ZERO, ONE = (Q(0),Q(0)), (Q(1),Q(1))


def bound(lo,hi):
    assert lo <= hi
    return Q((lo*GRID).__floor__(),GRID), Q((hi*GRID).__ceil__(),GRID)


def add(x,y):
    return bound(x[0]+y[0], x[1]+y[1])


def times(x,y):
    corners = [a*b for a in x for b in y]
    return bound(min(corners),max(corners))


def factor(x,k):
    return bound(*sorted((x[0]*k,x[1]*k)))


def exp_ends(lo,hi):
    with localcontext() as ctx:
        ctx.prec = 78
        ctx.rounding = ROUND_FLOOR
        a = Decimal(lo.numerator)/Decimal(lo.denominator)
        ctx.rounding = ROUND_CEILING
        b = Decimal(hi.numerator)/Decimal(hi.denominator)
        # Decimal.exp is correctly rounded to nearest. One adjacent number
        # outwards covers either direction of its rounding.
        return bound(max(Q(0),Q(a.exp().next_minus())),min(Q(1),Q(b.exp().next_plus())))


def power(x,k):
    assert x[0] >= 0
    return bound(x[0]**k,x[1]**k)


def exponential_derivatives(classes,t,order):
    log_derivatives = [ZERO]*(order+1)
    value = ONE
    for p,count in classes.items():
        q = exp_ends(-t[1]*p,-t[0]*p)
        seen = add(ONE,factor(q,-1))
        assert seen[0] > 0
        value = times(value,power(seen,count))
        derivatives = [seen]+[factor(q,(-1)**(r+1)*p**r) for r in range(1,order+1)]
        own = [ZERO]
        for r in range(1,order+1):
            total = derivatives[r]
            for s in range(1,r):
                total = add(total, factor(times(derivatives[s],own[r-s]), -comb(r-1,s)))
            own.append(times(total,(1/seen[1],1/seen[0])))
            log_derivatives[r] = add(log_derivatives[r],factor(own[r],count))
    result = [value]
    for r in range(1,order+1):
        total = ZERO
        for s in range(1,r+1):
            total = add(total,factor(times(log_derivatives[s],result[r-s]),comb(r-1,s-1)))
        result.append(total)
    return result


def count_correction(row,order):
    deficit = 1-sum(row)
    lo = sum(m*p for m,p in enumerate(row))
    mean = lo, lo+(len(row)-1)*deficit
    by_degree = [[] for _ in range(order+1)]
    for m in range(len(row)):
        values = [ONE]
        for s in range(1,order+1):
            slope = (m-s+1-mean[1], m-s+1-mean[0])
            total = times(slope,values[-1])
            if s >= 2:
                total = add(total,factor(times(mean,values[-2]),-1))
            values.append(factor(total,Q(1,s)))
        for dest,x in zip(by_degree,values):
            dest.append(x)
    mixed = []
    for column in by_degree:
        lo = sum(p*x[0] for p,x in zip(row,column)) + deficit*min(x[0] for x in column)
        hi = sum(p*x[1] for p,x in zip(row,column)) + deficit*max(x[1] for x in column)
        mixed.append(bound(lo,hi))
    mixed[0], mixed[1] = ONE, ZERO
    return mean,mixed


def classes_by_label(convention,j):
    plane = ordered(j)
    if convention == "ordered":
        return Counter(plane.values())
    combined = defaultdict(Q)
    for shape,p in plane.items():
        combined[forget(shape)] += p
    return Counter(combined.values())


def verify():
    reference = json.loads(Path(__file__).with_name("moment-results.json").read_text())
    orders = (0,2,3,4)
    conventions = ("ordered","unordered")
    hosts = (256,512,1000)
    assert set(reference) == {f"{c}_{n}" for c in conventions for n in hosts}
    sizes,requests = defaultdict(set),defaultdict(set)
    for key,row in reference.items():
        convention,text = key.split("_")
        n = int(text)
        cutoff = row["support_upper_bound"]
        assert sum(classes_by_label(convention,cutoff).values()) > n//cutoff
        for j in range(3,cutoff):
            sizes[j].add(n)
            requests[convention,j].add(n)
    counts = {j:direct_count_bounds(j,ns,bits=80) for j,ns in sizes.items()}
    tails, corrected = {}, {}
    for (convention,j),ns in requests.items():
        classes = classes_by_label(convention,j)
        words = balanced_coupons(classes,max(ns)//j)
        for n in ns:
            row = counts[j][n]
            assert sum(classes.values()) <= n//j
            low = sum(x*y for x,y in zip(row,words))
            high = 1-sum(x*(1-y) for x,y in zip(row,words))
            tails[convention,n,j] = low,high
            t,coefficients = count_correction(row,4)
            derivatives = exponential_derivatives(classes,t,4)
            partial = ZERO
            for r,(c,derivative) in enumerate(zip(coefficients,derivatives)):
                partial = add(partial,times(c,derivative))
                if r in orders:
                    corrected[convention,n,j,r] = partial

    checks = atom_checks = 0
    widest = Q(0)
    for key,ref in reference.items():
        convention,text = key.split("_")
        n = int(text)
        stop = ref["support_upper_bound"]
        for r in orders:
            old_true = old_pred = ONE
            lower = upper = Q(0)
            for j in range(3,stop+1):
                target = tails[convention,n,j] if j < stop else ZERO
                raw = corrected[convention,n,j,r] if j < stop else ZERO
                pred = tuple(max(Q(0),min(x,y)) for x,y in zip(old_pred,raw))
                a = max(Q(0),old_true[0]-target[1]), min(Q(1),old_true[1]-target[0])
                b = max(Q(0),old_pred[0]-pred[1]), min(Q(1),old_pred[1]-pred[0])
                if r == 2:
                    x,y = map(Q,ref["order_two_atoms"][str(j)])
                    assert max(x,b[0]) <= min(y,b[1])
                    atom_checks += 1
                lower += max(Q(0),a[0]-b[1],b[0]-a[1])/2
                upper += max(a[1]-b[0],b[1]-a[0])/2
                old_true,old_pred = target,pred
            x,y = map(Q,ref["exact_mean_corrected_tv"][str(r)])
            assert x <= lower <= upper <= y, (key,r,float(lower),float(upper),ref)
            widest = max(widest,upper-lower)
            checks += 1
    assert widest < Q(1,10**13)
    return {"total_variation_intervals_independently_enclosed":checks,
            "second_order_atom_intersections":atom_checks,
            "target_host_convention_tails_recomputed":len(tails),
            "maximum_independent_total_variation_interval_width_below":"1e-13"}


if __name__ == "__main__":
    result = verify()
    stored = Path(__file__).with_name("moment-independent.json")
    if stored.exists():
        assert json.loads(stored.read_text()) == result
    print(json.dumps(result,indent=2))

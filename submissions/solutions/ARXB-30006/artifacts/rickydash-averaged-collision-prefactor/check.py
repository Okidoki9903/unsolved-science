"""Exact finite checks and rate certificates for critical tree-shape moments."""

import json
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import cache


SCALE = 10**18
SEED = 48
CUTOFF = 2048


@cache
def harmonic(n):
    return sum((F(1,i) for i in range(1,n+1)),F(0))


@cache
def moment(n, s, ordered=False):
    """Exact integer moments, from the split recurrence in upstream PR 2311."""
    if n == 1:
        return F(1)
    h = harmonic(n-1)
    oriented = sum((F(n,2*i*(n-i))/h)**s * moment(i,s,ordered)*moment(n-i,s,ordered)
                   for i in range(1,n))
    if ordered:
        return oriented
    placements = 2**(s-1)
    total = placements*oriented
    if n%2 == 0:
        m = n//2
        total -= (placements-1)*(F(n,2*m*m)/h)**s*moment(m,2*s)
    return total


@cache
def plane_law(n):
    if n == 1:
        return {():F(1)}
    law = {}
    for i in range(1,n):
        split = F(n,2*i*(n-i))/harmonic(n-1)
        for left, lp in plane_law(i).items():
            for right, rp in plane_law(n-i).items():
                law[left,right] = split*lp*rp
    return law


@cache
def forget_order(shape):
    if not shape:
        return ()
    return tuple(sorted(forget_order(child) for child in shape))


def finite_shapes():
    integer_checks = real_checks = count = 0
    for ordered in (False,True):
        laws = {}
        for n in range(1,10):
            if ordered:
                laws[n] = list(plane_law(n).values())
                count += len(laws[n])
            else:
                merged = defaultdict(F)
                for tree,p in plane_law(n).items():
                    merged[forget_order(tree)] += p
                laws[n] = list(merged.values())
            assert sum(laws[n]) == 1
            for s in range(1,6):
                assert sum(p**s for p in laws[n]) == moment(n,s,ordered)
                integer_checks += 1
        with localcontext() as ctx:
            ctx.prec = 65
            def dec(x):
                return Decimal(x.numerator)/Decimal(x.denominator)
            def power(x):
                return x*x.sqrt()
            m = {n:sum(power(dec(p)) for p in law) for n,law in laws.items()}
            for n in range(2,10):
                q = [dec(F(n,2*i*(n-i))/harmonic(n-1)) for i in range(1,n)]
                predicted = sum(power(q[i-1])*m[i]*m[n-i] for i in range(1,n))
                if not ordered:
                    multiplicity = Decimal(2).sqrt()
                    predicted *= multiplicity
                    if n%2 == 0:
                        k = n//2
                        predicted -= (multiplicity-1)*power(q[k-1])*sum(dec(p)**3 for p in laws[k])
                assert abs(predicted-m[n]) < Decimal('1e-58')
                real_checks += 1
    return dict(plane_shapes_including_single_leaf=count,
                exact_integer_moment_checks=integer_checks, three_halves_checks=real_checks)


def rounded(numerator,denominator,upper):
    return -(-numerator//denominator) if upper else numerator//denominator


def grid_harmonics(upper):
    h = [0]
    for i in range(1,CUTOFF+1):
        h.append(h[-1]+rounded(SCALE,i,upper))
    return h


def enclose(rate, upper, h):
    """Grid bounds for a_n = S_3(n)/(n^3 r^n) using only positive terms."""
    a = [0]
    for n in range(1,SEED+1):
        x = moment(n,3)*SCALE/(n**3*rate**n)
        a.append(rounded(x.numerator,x.denominator,upper))
    for n in range(SEED+1,CUTOFF+1):
        # Factor four clears the equal-size correction. At least one quarter
        # and at most all of the uncorrected central contribution survives.
        numer = 8*sum(a[i]*a[n-i] for i in range(1,(n+1)//2))
        if n%2 == 0:
            numer += (4 if upper else 1)*a[n//2]**2
        a.append(rounded(numer*SCALE**2,8*h[n-1]**3,upper))
    for n in range(SEED+1,SEED+9):
        exact = moment(n,3)/(n**3*rate**n)
        bound = F(a[n],SCALE)
        assert (bound >= exact) if upper else (bound <= exact)
    return a


def certificate():
    hlo, hhi = grid_harmonics(False),grid_harmonics(True)
    lower, upper = F(1926,10000),F(1933,10000)
    lo = enclose(lower,False,hhi)
    hi = enclose(upper,True,hlo)
    low_h,high_h = F(hlo[-1],SCALE),F(hhi[-1],SCALE)
    # H_(2m) <= H_m + 1 for m >= N. The doubling inequality propagates
    # any strict excess over this fixed K_N to exponential growth.
    low_mass = F(sum(lo),SCALE)
    observed = low_mass/high_h**3
    threshold = 8*(1+1/low_h)**6
    assert observed > threshold
    # Compute the excluded part of the square of the positive prefix.
    running = 0
    tail_square = 0
    for i in range(1,CUTOFF+1):
        running += hi[CUTOFF+1-i]
        tail_square += hi[i]*running
    high_mass = F(sum(hi),SCALE)
    gap = low_h**3-high_mass
    remainder = F(tail_square,SCALE**2)
    assert gap > 0 and gap**2 > remainder
    return dict(order=3, shape_convention='unordered', exact_seed=SEED, cutoff=CUTOFF,
                strictly_above=str(lower), strictly_below=str(upper),
                lower_test_mass_ratio_floor_milli=int(observed*1000),
                lower_test_threshold_ceiling_milli=-(-threshold*1000//1),
                upper_test_positive_gap_floor_milli=int(gap*1000),
                upper_test_squared_margin_floor_milli=int((gap**2-remainder)*1000))


if __name__ == '__main__':
    print(json.dumps({'direct_enumeration':finite_shapes(),'three_tree_rate':certificate()},indent=2))

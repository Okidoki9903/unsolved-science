"""Check factorial-moment witnesses, collision bounds and reported quantiles."""

import argparse
from collections import Counter
from decimal import Decimal, Inexact, MAX_EMAX, MIN_EMIN, localcontext
from fractions import Fraction
import gzip
import json
from math import comb, isqrt
from pathlib import Path

from check import clades, size, tree_law
from finite_tail import GRID, build_moments
from verify_finite_maximum import restricted_sum

REF = 10 ** 46


def div_up(a, b):
    return -((-a) // b)


def decimal_product(a, b, limit):
    """Exact coefficients from base-10 polynomial evaluation using decimal multiplication."""
    bound = min(len(a), len(b)) * max(a) * max(b)
    if not bound:
        return [0] * (limit + 1)
    digits = len(str(bound))
    def encode(values):
        return Decimal(''.join(str(v).zfill(digits) for v in reversed(values)))
    with localcontext() as ctx:
        ctx.prec = digits * (len(a) + len(b)) + 1
        ctx.Emax, ctx.Emin = MAX_EMAX, MIN_EMIN
        ctx.traps[Inexact] = True
        raw = format(encode(a) * encode(b), 'f')
    raw = raw.zfill(digits * div_up(len(raw), digits))
    result = [0] * (limit + 1)
    for index in range(min(len(raw) // digits, limit + 1)):
        end = len(raw) - digits * index
        result[index] = int(raw[end-digits:end])
    return result


def check_witness(j, limit, lo, hi, scale):
    """Check each endpoint as a sub- or supersolution, in full polynomial products."""
    assert len(lo) == len(hi) and 2 <= len(lo) <= 5
    lower_inv = [0] + [REF//i for i in range(1,limit+1)]
    upper_inv = [0] + [div_up(REF,i) for i in range(1,limit+1)]
    def partials(values):
        result = [0]
        for v in values[1:]:
            result.append(result[-1]+v)
        return result
    lower_h, upper_h = partials(lower_inv), partials(upper_inv)
    residuals = 0
    for below, arrays in [(True,lo),(False,hi)]:
        inv, h = (lower_inv,upper_h) if below else (upper_inv,lower_h)
        for r in range(1,len(lo)):
            x = arrays[r]
            assert len(x) == limit+1 and all(v >= 0 for v in x)
            assert not any(x[:r*j])
            linear = decimal_product(x,inv,limit)
            mixed = [0]*(limit+1)
            for a in range(1,r//2+1):
                part = decimal_product(arrays[a],arrays[r-a],limit)
                mult = 1 if a==r-a else 2
                for s in range(r*j,limit+1):
                    mixed[s] += mult*part[s]
            for s in range(r*j,limit+1):
                if r==1 and s==j:
                    assert (j*x[s] <= scale) if below else (j*x[s] >= scale)
                else:
                    left = 2*h[s-1]*x[s]*scale
                    right = 2*linear[s]*scale + REF*mixed[s]
                    assert (left <= right) if below else (left >= right), (j,s,r,below)
                residuals += 1
    for r in range(1,len(lo)):
        assert all(a <= b for a,b in zip(lo[r],hi[r],strict=True))
    return residuals


def upper_sqrt(v):
    a = v.numerator*REF**2
    t = isqrt(div_up(a,v.denominator))
    if t*t*v.denominator < a:
        t += 1
    bound = Fraction(t,REF)
    assert bound*bound >= v
    return bound


def recompute_bounds(n, m, u, moments):
    mu_low = mu_high = triple_four = Fraction(0)
    means, deviations = [], []
    for j in range(m,min(n//2,2*m-2)+1):
        (al,ah),(_,bh),(_,ch) = moments[n,j]
        q = restricted_sum(m,j,2,u)
        t = restricted_sum(m,j,3,u)
        mu_low += q*al
        mu_high += q*ah
        triple_four += 3*bh*t + 3*ch*q*q
        means.append(ah*q)
        deviations.append(q*upper_sqrt(ah+6*bh+6*ch-al*al))
    def off_diagonal(items):
        return (sum(items)**2 - sum(v*v for v in items))/2
    joint = triple_four + off_diagonal(means) + off_diagonal(deviations)
    return mu_low,mu_high,joint


def requested_sizes(data):
    needed = {}
    for case in data['cases']:
        n = case['leaves']
        for row in case['rows']:
            m = row['threshold']
            for j in range(m, min(n // 2, 2 * m - 2) + 1):
                needed.setdefault(j, set()).add(n)
    return needed


def verify_one_size(j, host_set, cache_dir):
    limit = max(host_set)
    file = cache_dir / f'{j}-{limit}.json.gz' if cache_dir else None
    if file and file.exists():
        with gzip.open(file, 'rt') as stream:
            lo, hi = json.load(stream)
    else:
        lo = build_moments(limit, j, GRID, False)
        hi = build_moments(limit, j, GRID, True)
    checks = check_witness(j, limit, lo, hi, GRID)
    moments = {(n, j): [(Fraction(n * lo[r][n], GRID), Fraction(n * hi[r][n], GRID))
                         for r in (2, 3, 4)] for n in host_set}
    return checks, moments


def verify_rows(data, cache_dir, endpoints_path=None):
    moments = {}
    residuals = 0
    for j, host_set in sorted(requested_sizes(data).items()):
        checks, group = verify_one_size(j, host_set, cache_dir)
        moments.update(group)
        residuals += checks
    if endpoints_path is not None:
        records = []
        for (host, j), bounds in sorted(moments.items()):
            scaled = [[v * GRID for v in pair] for pair in bounds]
            assert all(v.denominator == 1 for pair in scaled for v in pair)
            records.append([host, j, [[str(v.numerator) for v in pair] for pair in scaled]])
        compact = {'grid': str(GRID), 'orders': [2, 3, 4], 'records': records}
        endpoints_path.write_text(json.dumps(compact, separators=(',', ':')) + '\n')
    return verify_output(data, moments, residuals)


def verify_output(data, moments, residuals):
    brackets=quantiles=singletons=exact_comparisons=0
    finite=json.loads(Path(__file__).with_name('finite-maximum.json').read_text())
    truth={(c['leaves'],c['order']):dict(zip(c['thresholds'],c['probability_below'],strict=True))
           for c in finite['cases']}
    for c in data['cases']:
        n=c['leaves']
        bounds={}
        for row in c['rows']:
            m=row['threshold']
            low,high,b2=recompute_bounds(n,m,c['order']=='unordered',moments)
            d,e=map(Fraction,row['mean_minimal_pairs'])
            assert d<=low<=high<=e and b2<=Fraction(row['second_binomial_moment_upper'])
            a,b=map(Fraction,row['probability_at_least'])
            h=row['integer_bound_index']
            assert h>=1 and a<=max(0,(2*h*low-2*b2)/(h*(h+1)))
            assert b>=min(1,high)
            bounds[m]=(a,b)
            brackets+=1
            if (n,c['order']) in truth:
                l,u=map(Fraction,truth[n,c['order']][m])
                # The previously published intervals are rounded out separately.
                assert max(a,1-u)<=min(b,1-l)
                exact_comparisons+=1
        for label,interval in c['quantiles'].items():
            p=Fraction(label)
            lo=max([1]+[m for m,(a,b) in bounds.items() if 1-a<p])
            hi=min([n//2]+[m-1 for m,(a,b) in bounds.items() if 1-b>=p])
            assert [lo,hi]==interval
            quantiles+=1
            singletons+=(lo==hi)
    return {'factorial_moment_endpoint_checks':residuals,'threshold_bounds_checked':brackets,
            'quantile_intervals_checked':quantiles,'singleton_quantiles':singletons,
            'overlaps_with_full_finite_law':exact_comparisons}


def minimal_shapes(tree, m):
    if size(tree)<m:
        return []
    left,right=tree
    if max(size(left),size(right))<m:
        return [tree]
    return minimal_shapes(left,m)+minimal_shapes(right,m)


def verify_enumeration():
    trees=cases=nonzero_mixed=0
    for u,limit in [(False,10),(True,14)]:
        for n in range(2,limit+1):
            law=tree_law(n,u)
            trees+=len(law)
            moments={}
            counts={j:[Fraction(0)]*3 for j in range(2,n//2+1)}
            empirical={m:[Fraction(0)]*4 for m in range(2,n//2+1)}
            for tree,p in law.items():
                by_size=Counter(size(x) for x in clades(tree))
                for j,values in counts.items():
                    for r in (2,3,4):
                        values[r-2]+=p*comb(by_size[j],r)
                for m,row in empirical.items():
                    mult=Counter(minimal_shapes(tree,m))
                    edges=Counter()
                    for shape,k in mult.items():
                        edges[size(shape)]+=comb(k,2)
                    w=sum(edges.values())
                    row[0]+=p*w
                    row[1]+=p*comb(w,2)
                    row[2]+=p*(w>0)
                    row[3]+=p*(w*w-sum(e*e for e in edges.values()))/2
            for j,values in counts.items():
                moments[n,j]=[(v,v) for v in values]
            for m,(mean,second,event,cross) in empirical.items():
                low,hi,b2=recompute_bounds(n,m,u,moments)
                assert mean==low==hi and second<=b2 and event<=mean
                if mean:
                    t=2*b2/mean
                    h=max(1,div_up(t.numerator,t.denominator))
                    assert 2*(h*mean-b2)/(h*(h+1))<=event
                nonzero_mixed+=cross>0
                cases+=1
    return {'small_trees_enumerated':trees,'small_second_moment_and_event_checks':cases,
            'small_cases_with_cross_size_collisions':nonzero_mixed}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path,nargs='?',default=Path('finite-tail.json'))
    parser.add_argument('--witness-cache',type=Path,
                        help='optional local coefficient arrays; every endpoint is checked')
    parser.add_argument('--write-endpoints', type=Path, help='save the verified host moment intervals')
    args=parser.parse_args()
    data=json.loads(args.certificate.read_text())
    assert data['moment_grid']==str(GRID)
    print(json.dumps({**verify_rows(data,args.witness_cache,args.write_endpoints),**verify_enumeration()},indent=2))

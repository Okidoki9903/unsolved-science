"""Independently check Poisson CDFs, all event subsets and finite TV certificates."""

import argparse
from fractions import Fraction
from itertools import accumulate
import json
from operator import mul
from pathlib import Path

from check import ordered_collision
from check_windows import unordered_moment
from finite_mixture import read_endpoints
from finite_tv import UNIT, total_variation
from verify_finite_maximum import GRID as EXP_GRID, exp_point

TAG = 10 ** 49


def up(a, b):
    return -(-a // b)


def tagged_means(n, first):
    """Propagate a uniformly chosen leaf down its strictly decreasing size chain."""
    reciprocal_lo = [0] + [TAG//i for i in range(1, n+1)]
    reciprocal_hi = [0] + [up(TAG, i) for i in range(1, n+1)]
    harmonic_lo = list(accumulate(reciprocal_lo))
    harmonic_hi = list(accumulate(reciprocal_hi))
    # Visiting size s contributes v_s / H_(s-1) to a later 1/(s-j) weighted sum.
    left, right = [], []
    means = {}
    for j in range(n, first-1, -1):
        if j == n:
            vl = vh = TAG
        else:
            k = n-j
            vl = sum(map(mul, left, reciprocal_lo[k:0:-1])) // TAG
            vh = up(sum(map(mul, right, reciprocal_hi[k:0:-1])), TAG)
        assert 0 <= vl <= vh
        means[j] = Fraction(n*vl, j*TAG), Fraction(n*vh, j*TAG)
        left.append(vl*TAG // harmonic_hi[j-1])
        right.append(up(vh*TAG, harmonic_lo[j-1]))
    return means


def exp_interval(a, b):
    l = a*EXP_GRID
    h = b*EXP_GRID
    return Fraction(exp_point(up(h.numerator, h.denominator))[0], EXP_GRID), Fraction(
        exp_point(l.numerator//l.denominator)[1], EXP_GRID)


def tighter_proxy(n, cuts, moments, means, unordered, exact):
    last = max(j for host, j in moments if host == n)
    end = min(n, last+8)
    collision = (lambda j: unordered_moment(j, 2)) if unordered else ordered_collision
    high = Fraction(2*n*n, (end+1)*2**end) if end < n else Fraction(0)
    high += sum(Fraction(n*n, 2*j*j)*collision(j) for j in range(last+1, end+1))
    low = Fraction(0)
    result = {}
    for j in range(last, min(cuts)-1, -1):
        a, b = moments[n, j][0] if exact else (means[j][0]**2/2, means[j][1]**2/2)
        s = collision(j)
        low += a*s
        high += b*s
        if j in cuts:
            result[j] = exp_interval(low, high)
    return result


def integer(s):
    x = Fraction(s)*UNIT
    assert x.denominator == 1
    return x.numerator


def exhaustive(actual, proxy):
    k = len(actual)-1
    lower = upper_central = 0
    scores = {}
    for i in range(k):
        for j in range(i,k):
            forced = max(0, actual[j+1][0]-actual[i][1])
            q = min(UNIT, proxy[j+1][1]-proxy[i][0])
            scores[i,j] = forced-q
    for mask in range(1<<k):
        s = 0
        i = 0
        while i<k:
            if not mask & (1<<i):
                i+=1
                continue
            j=i
            while j+1<k and mask & (1<<(j+1)):
                j+=1
            s+=scores[i,j]
            i=j+1
        lower=max(lower,s)
        if not mask & (1 | (1<<(k-1))):
            upper_central=max(upper_central,-s)
    outside=proxy[1][1]+UNIT-proxy[-2][0]
    return lower,min(UNIT,outside+upper_central),1<<k


def check_lower_witness(runs, actual, proxy, expected):
    score = 0
    previous_end = -2
    for start, end in runs:
        assert previous_end + 1 < start <= end < len(actual) - 1
        actual_mass = max(0, actual[end + 1][0] - actual[start][1])
        proxy_mass = min(UNIT, proxy[end + 1][1] - proxy[start][0])
        score += actual_mass - proxy_mass
        previous_end = end
    assert score == expected


def closed_band(case):
    # Direct prefix and suffix extrema, independent of the in-place scan.
    raw=[(0,0)]
    for row in case['rows']:
        a,b=map(integer,row['combined_probability_at_least'])
        raw.append((UNIT-b,UNIT-a))
    raw.append((UNIT,UNIT))
    return [(max(x[0] for x in raw[:i+1]),min(x[1] for x in raw[i:])) for i in range(len(raw))]


def small_full_laws():
    def compositions(v,k):
        if k==1:
            yield (v,)
            return
        for i in range(v+1):
            for rest in compositions(v-i,k-1):
                yield (i,*rest)
    checks=0
    proxies=[(1,0,1,0,1,2),(0,0,0,0,0,5),(0,2,2,1,0,0)]
    unit=UNIT//5
    for p in compositions(5,6):
        pcdf=[0,*accumulate(i*unit for i in p)]
        boundaries=[0,2,3,4,6]
        actual=[(max(0,pcdf[i]-unit//2),min(UNIT,pcdf[i]+unit//2))
                if 0<i<6 else (pcdf[i],pcdf[i]) for i in boundaries]
        for q in proxies:
            qcdf=[0,*accumulate(i*unit for i in q)]
            proxy=[(qcdf[i],qcdf[i]) for i in boundaries]
            l,h,_=total_variation(actual,proxy)
            expected=sum(abs(i-j)*unit for i,j in zip(p,q))//2
            assert l<=expected<=h
            checks+=1
    return checks


def main(path):
    data=json.loads(path.read_text())
    folder=path.parent
    moments=read_endpoints(folder/'finite-moment-endpoints.json')
    mixtures=json.loads((folder/'finite-mixture.json').read_text())
    actual={(c['leaves'],c['order']):closed_band(c) for c in mixtures['cases']}
    control=json.loads((folder/'finite-maximum.json').read_text())
    true_errors={(c['leaves'],c['order']):c['total_variation'] for c in control['cases']}
    means={}
    for n in {c['leaves'] for c in data['cases']}:
        means[n]=tagged_means(n,min(j for host,j in moments if host==n))
    subsets=cases=cdfs=controls=0
    for c in data['cases']:
        n,order=c['leaves'],c['order']
        cuts=c['thresholds']
        for name,values in c['proxies'].items():
            ref=tighter_proxy(n,cuts,moments,means[n],order=='unordered',name=='exact_pair_mean')
            cq=[(0,0)]
            for j,pair in zip(cuts,values['proxy_cdf_at_thresholds'],strict=True):
                a,b=map(Fraction,pair)
                lo,hi=ref[j]
                assert a<=lo<=hi<=b
                cq.append(tuple(map(integer,pair)))
                cdfs+=1
            cq.append((UNIT,UNIT))
            low,high,count=exhaustive(actual[n,order],cq)
            assert (low,high)==tuple(map(integer,values['full_law_total_variation']))
            check_lower_witness(values['lower_witness_runs_of_collapsed_bins'], actual[n,order], cq, low)
            subsets+=count
            if (n,order) in true_errors:
                a,b=map(Fraction,true_errors[n,order][name])
                assert low<=UNIT*a<=UNIT*b<=high
                controls+=1
            cases+=1
    return {'full_tv_enclosures':cases,'independent_proxy_cdf_enclosures':cdfs,
            'event_subsets_exhausted':subsets,'comparisons_to_exact_100_leaf_errors':controls,
            'small_full_distribution_checks':small_full_laws()}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path,nargs='?',default=Path('finite-tv.json'))
    args=parser.parse_args()
    print(json.dumps(main(args.certificate),indent=2))

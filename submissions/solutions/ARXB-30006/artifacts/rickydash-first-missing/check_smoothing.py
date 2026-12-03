"""Check the discrete derivatives of coverage directly from exact missing-set probabilities."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
import json
from pathlib import Path

from all_sizes import ordered_masses, shape_masses
from check import ordered, split
from finite_check import positive_coupon_law
from full_calibration import balanced_coupons


def exact_derivatives(weights, last=36):
    size = len(weights)
    denominator = sum(weights)
    full = (1 << size)-1
    events = {0:1}
    complete = []
    first = []
    second = []
    for m in range(last+3):
        unit = denominator**m
        complete.append(Q(events.get(full,0),unit))
        one = [events.get(full^(1<<i),0) for i in range(size)]
        first.append(Q(sum(w*c for w,c in zip(weights,one)),unit*denominator))
        signed = -sum(w*w*c for w,c in zip(weights,one))
        for i,j in combinations(range(size),2):
            signed += 2*weights[i]*weights[j]*events.get(full^(1<<i)^(1<<j),0)
        second.append(Q(signed,unit*denominator**2))
        new = Counter()
        for mask, count in events.items():
            for i,w in enumerate(weights):
                new[mask|(1<<i)] += count*w
        events = new
    for m in range(last+1):
        assert first[m] == complete[m+1]-complete[m]
        assert second[m] == complete[m+2]-2*complete[m+1]+complete[m]
        assert 0 <= first[m] <= Q(size,m+1)
        assert abs(second[m]) <= Q(size*(size+1),(m+1)*(m+2))
    checks = 0
    for a in range(4, last//2+1):
        h = a//2
        curvature = Q(size*(size+1),(h+1)*(h+2))
        for r in range(last+1):
            d = r-a
            remainder = abs(complete[r]-complete[a]-d*first[a])
            bound = curvature*(d*d+abs(d))/2 if r >= h else 1+size
            assert remainder <= bound
            checks += 1
    return last+1, checks


def checks():
    bags = {(1,),(1,1),(1,99),(1,2,3,7),(1,1,1,10,20)}
    coupon_values = 0
    extensions = 0
    for convention in ("ordered","unordered"):
        for j in range(2,10):
            masses = shape_masses(convention,j)
            grown = shape_masses(convention,j+1)
            factor = split(j+1,1) * (1 if convention == "ordered" else 2)
            for p,c in masses.items():
                assert grown[factor*p] >= c
                extensions += c
            if j <= 6:
                maximum = 40
                assert positive_coupon_law(convention,j,maximum) == balanced_coupons(masses,maximum)
                coupon_values += maximum+1
            if sum(masses.values()) <= 6:
                den = lcm(*(p.denominator for p in masses))
                bags.add(tuple(sorted(int(den*p) for p,c in masses.items() for _ in range(c))))
    enumerated = 0
    for j in range(2,11):
        raw = ordered(j)
        assert Counter(raw.values()) == ordered_masses(j)
        enumerated += len(raw)
    tested = [exact_derivatives(w) for w in sorted(bags)]
    return {"distinct_coupon_spectra":len(tested),
            "first_and_second_difference_pairs":sum(n for n,_ in tested),
            "deterministic_taylor_bounds":sum(n for _,n in tested),
            "shape_extensions_counted":extensions,
            "plane_shapes_independently_regrouped":enumerated,
            "exact_balanced_word_comparisons":coupon_values}


if __name__ == "__main__":
    observed = checks()
    stored = Path(__file__).with_name("smoothing-checks.json")
    if stored.exists():
        assert observed == json.loads(stored.read_text())
    print(json.dumps(observed,indent=2))

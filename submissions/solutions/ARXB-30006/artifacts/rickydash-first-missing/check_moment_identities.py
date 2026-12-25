"""Exact small-tree, coverage-difference, Charlier, and derivative checks."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import json
from math import comb, factorial, lcm
from pathlib import Path

from all_sizes import shape_masses
from check import split
from finite_forecast import log_positive
from moment_forecast import binomial_moments, derivative_series


def clade_checks():
    orders = 5
    last = 36
    checked = matches = increments = 0
    for j in range(2,10):
        enclosures = binomial_moments(j,set(range(1,last+1)),orders)
        counts = {}
        means = {}
        for n in range(1,last+1):
            if n <= j:
                row = {int(n == j):Q(1)}
            else:
                row = Counter()
                for i in range(1,n):
                    q = split(n,i)
                    for a,pa in counts[i].items():
                        for b,pb in counts[n-i].items():
                            row[a+b] += q*pa*pb
            assert sum(row.values()) == 1
            counts[n] = row
            moments = [sum(pr*comb(m,r) for m,pr in row.items()) for r in range(orders+1)]
            t = means[n] = moments[1]
            for r,(lo,hi) in enumerate(enclosures[n]):
                assert lo <= moments[r] <= hi
                checked += 1
            c = [sum(moments[l]*(-t)**(r-l)/factorial(r-l) for l in range(r+1))
                 for r in range(orders+1)]
            for r in range(orders+1):
                assert sum(c[s]*t**(r-s)/factorial(r-s) for s in range(r+1)) == moments[r]
                matches += 1
            for i in range(1,n):
                assert abs(int(n==j)+means[i]+means[n-i]-t) <= 18
                increments += 1
    return checked,matches,increments


def mask_laws(weights, last):
    rows = [{0:Q(1)}]
    for _ in range(last):
        new = Counter()
        for mask,mass in rows[-1].items():
            for i,p in enumerate(weights):
                new[mask | (1<<i)] += mass*p
        rows.append(new)
    return rows


def difference_and_taylor_checks(weights):
    last,order = 15,5
    full = (1<<len(weights))-1
    masks = mask_laws(weights,last+order)
    values = [row.get(full,Q(0)) for row in masks]
    derivatives = [values]
    count = 0
    for s in range(1,order+1):
        prev = derivatives[-1]
        derivatives.append([b-a for a,b in zip(prev,prev[1:])])
        for m in range(last+1):
            signed = sum((-1)**(s+mask.bit_count())*prob*masks[m].get(full^mask,0)
                         for mask,prob in masks[s].items())
            bound = Q(factorial(s)*len(weights)**s*factorial(m), factorial(m+s))
            assert signed == derivatives[s][m] and abs(signed) <= bound
            count += 1
    # Newton polynomials work to either side of the anchor, including negative offsets.
    bounds = 0
    for a in (4,8,12):
        for m in range(last+1):
            for r in range(1,order):
                weight = Q(1)
                approximation = Q(0)
                for s in range(r+1):
                    approximation += weight*derivatives[s][a]
                    weight *= Q(m-a-s,s+1)
                lo, hi = sorted((m,a))
                largest = max(abs(v) for v in derivatives[r+1][lo:hi+1])
                assert abs(approximation-values[m]) <= (abs(m-a)+r+1)**(r+1)*largest
                bounds += 1
    return count,bounds


def jet_checks(weights):
    denominator = lcm(*(p.denominator for p in weights))
    log_lo,log_hi = log_positive(Q(2))
    count = 0
    for scale in (1,2):
        time = (scale*denominator*log_lo,scale*denominator*log_hi)
        computed = derivative_series(Counter(weights),time,5)
        exact = [Q(0)]*6
        for r in range(len(weights)+1):
            for sub in combinations(weights,r):
                mass = sum(sub,Q(0))
                avoid = Q(1,2**int(scale*denominator*mass))
                for s in range(len(exact)):
                    exact[s] += (-1)**r * (-mass)**s * avoid/factorial(s)
        for y,(a,b) in zip(exact,computed):
            assert a <= y <= b
            count += 1
    return count


def checks():
    spectra = {(Q(1),),(Q(1,2),Q(1,2)),(Q(1,10),Q(3,10),Q(6,10))}
    for convention,j in (("ordered",4),("unordered",5),("unordered",6)):
        masses = shape_masses(convention,j)
        spectra.add(tuple(sorted(p for p,c in masses.items() for _ in range(c))))
    moments,matches,increments = clade_checks()
    pairs = [difference_and_taylor_checks(w) for w in spectra]
    return {"binomial_moment_enclosures":moments, "polynomial_matching_identities":matches,
            "finite_split_increments":increments, "probability_spectra":len(spectra),
            "signed_coverage_difference_identities":sum(a for a,_ in pairs),
            "two_sided_newton_remainders":sum(b for _,b in pairs),
            "poisson_derivatives_against_exact_subset_formula":sum(jet_checks(w) for w in spectra)}


if __name__ == "__main__":
    observed = checks()
    stored = Path(__file__).with_name("moment-identities.json")
    if stored.exists():
        assert observed == json.loads(stored.read_text())
    print(json.dumps(observed,indent=2))

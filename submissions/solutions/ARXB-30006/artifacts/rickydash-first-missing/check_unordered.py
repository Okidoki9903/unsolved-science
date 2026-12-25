"""Cross-check the unordered recursion, finite host law, and Poisson product bounds."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import lcm, prod
from pathlib import Path
import json

from check import ordered, split
from unordered import harmonic, mass_classes, prediction


@cache
def forget(shape):
    if not shape:
        return ()
    a,b = map(forget,shape)
    return (min(a,b),max(a,b))


def check_shapes():
    total = 0
    plane_count = 0
    for k in range(2,12):
        reference = defaultdict(Q)
        for shape,probability in ordered(k).items():
            reference[forget(shape)] += probability
            plane_count += 1
        assert Counter(reference.values()) == mass_classes(k)
        total += len(reference)
    return plane_count, total


def check_extension():
    checked = 0
    for k in range(2,16):
        g = Q(k+1,k)/harmonic(k)
        parent = mass_classes(k+1)
        for mass,multiplicity in mass_classes(k).items():
            assert parent[g*mass] >= multiplicity
            checked += multiplicity
        mu_ratio = harmonic(k)/harmonic(k-1)*Q(k-1,k+1)
        assert 1/(g*mu_ratio) == Q(k,k-1)*harmonic(k-1)
    return checked


def expanded(k):
    return [mass for mass, count in mass_classes(k).items() for _ in range(count)]


def exact_products():
    tests = batches = 0
    for k in range(2,6):
        masses = expanded(k)
        den = lcm(*(p.denominator for p in masses))
        w = [int(p*den) for p in masses]
        for base in (Q(1,2),Q(5,6), Q(9,10)):
            # Independent absence probabilities are base**w under Poissonization.
            missing = [base**i for i in w]
            all_seen = prod(1-q for q in missing)
            inclusion = sum((-1)**r * sum(prod(subset) for subset in combinations(missing,r))
                            for r in range(len(w)+1))
            assert inclusion == all_seen
            tests += 1
            for r in (2,3,5):
                assert 1-prod(1-q**r for q in missing) <= (1-all_seen)**r
                batches += 1
    return tests, batches


def finite_coverages(k, nmax):
    p = expanded(k)
    full = (1<<len(p))-1
    law = [{0:Q(1)} for _ in range(nmax+1)]
    law[k] = {1<<idx:weight for idx,weight in enumerate(p)}
    # Enumerate the mask of distinct k-shapes retained by each root split.
    for n in range(k+1,nmax+1):
        d = defaultdict(Q)
        for i in range(1,n):
            root = split(n,i)
            for a,pa in law[i].items():
                for b,pb in law[n-i].items():
                    d[a|b] += root*pa*pb
        assert sum(d.values()) == 1
        law[n] = d
    # Independently compute the pgf E[z^N] for every forbidden subset.
    inclusion = [Q(0)]*(nmax+1)
    for size in range(len(p)+1):
        for subset in combinations(p,size):
            avoid = [Q(1)]*(nmax+1)
            avoid[k] = 1-sum(subset)
            for n in range(k+1,nmax+1):
                avoid[n] = sum(split(n,i)*avoid[i]*avoid[n-i] for i in range(1,n))
            for n in range(1,nmax+1):
                inclusion[n] += (-1)**size*avoid[n]
    for n in range(1,nmax+1):
        assert inclusion[n] == law[n].get(full,0)
    return inclusion


def band_bound():
    # Exact probability that full coverage changes between two fixed sample
    # counts, checked against the finite first-arrival union bound.
    tests = 0
    for k in range(2,7):
        p = expanded(k)
        def full(b):
            return sum((-1)**r * sum((1-sum(group))**b for group in combinations(p,r))
                       for r in range(len(p)+1))
        by_count = {b:full(b) for b in range(1,14)}
        for a,b in combinations(by_count,2):
            union = sum((1-v)**a*(1-(1-v)**(b-a)) for v in p)
            assert 0 <= by_count[b]-by_count[a] <= union
            tests += 1
    return tests


def main():
    plane,unordered = check_shapes()
    products,batches = exact_products()
    finite = {k:finite_coverages(k,24) for k in (2,3,4,5,6)}
    for k in range(2,6):
        assert all(finite[k][i] >= finite[k+1][i] for i in range(1,25))
    return {"ordered_trees_independently_regrouped":plane,"unordered_shapes_checked":unordered,
            "unary_extensions_counted":check_extension(),"exact_poisson_product_comparisons":products,
            "exact_batch_bounds":batches,"exact_fixed_count_first_arrival_bounds":band_bound(),
            "exact_finite_host_coverage_comparisons":5*24,
            "exact_finite_host_coverage_at_24_rounded":{k:round(float(v[-1]),12) for k,v in finite.items()},
            "asymptotic_10000_leaves":prediction(10000)}


if __name__ == "__main__":
    result = main()
    expected = Path(__file__).with_name("unordered-checks.json")
    if expected.exists():
        assert json.loads(json.dumps(result)) == json.loads(expected.read_text())
    print(json.dumps(result,indent=2))

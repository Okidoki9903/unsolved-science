"""Exact finite checks for ordered shape coverage and the caterpillar transition."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
import json
from math import comb, factorial, prod
from pathlib import Path

from transition import prediction


@cache
def harmonic(m):
    return sum((Q(1, i) for i in range(1, m + 1)), Q(0))


@cache
def split(n, i):
    return Q(n, 2 * i * (n-i)) / harmonic(n-1)


@cache
def cat(k):
    return k / (2**(k-1)*prod((harmonic(j) for j in range(1, k)), start=Q(1)))


@cache
def ordered(k):
    # A nested tuple is the shape. The root split likelihood and two child
    # probabilities are multiplied independently of the harmonic product test.
    if k == 1:
        return {(): Q(1)}
    out = {}
    for i in range(1, k):
        for left,p in ordered(i).items():
            for right,q in ordered(k-i).items():
                out[left,right] = split(k,i)*p*q
    return out


@cache
def classify(shape):
    if not shape:
        return 1, 0
    (i,u), (j,v) = map(classify, shape)
    n = i+j
    return n, max(u,v,n if min(i,j)>1 else 0)


def compare_shapes():
    counts = {}
    shape_checks = 0
    for k in range(2,12):
        law = ordered(k)
        p = cat(k)
        groups = defaultdict(int)
        for shape,weight in law.items():
            n, branch = classify(shape)
            assert n == k
            groups["comb" if not branch else "small" if branch < 6 else "large"] += 1
            if not branch:
                assert weight == p
            else:
                assert weight/p >= harmonic(branch-2) >= Q(3,2)
            if branch >= 6:
                assert weight/p >= Q(25,12)
        assert sum(law.values()) == 1
        assert min(law.values()) == p
        assert groups["comb"] == 2**(k-2)
        if k>=5:
            assert groups["comb"] + groups["small"] == 14*2**(k-5)
        counts[k] = dict(groups)
        shape_checks += len(law)
    return shape_checks, counts


def root_checks():
    count = 0
    for m in range(2,110):
        f = Q(1)
        for i in range(1, m//2 + 1):
            assert split(m,i)*cat(i)*cat(m-i)/cat(m) == f
            assert f >= 1
            if i>=2:
                assert f >= harmonic(m-2)
            f *= harmonic(m-i-1) / harmonic(i)
            count += 1
    return count


def factorial_checks():
    checked = 0
    for k in range(3,8):
        h, p = 2**(k-2), cat(k)
        distribution = [Q(0)]*h + [Q(1)]  # number of missing oriented combs
        for b in range(43):
            for j in range(1, min(h,3)+1):
                falling = lambda v: comb(v,j)*factorial(j) if v>=j else 0
                moment = sum(pr*falling(v) for v,pr in enumerate(distribution))
                assert moment == falling(h)*(1-j*p)**b
                checked += 1
            distribution = [pr*(1-v*p) + ((v+1)*p*distribution[v+1] if v<h else 0)
                            for v,pr in enumerate(distribution)]
    return checked


def mask_coverage(k, bound):
    full = (1 << len(ordered(k)))-1
    dist = [{} for _ in range(bound+1)]
    dist[1] = {0: Q(1)}
    for n in range(2,bound+1):
        if n<k:
            dist[n] = {0:Q(1)}
        elif n==k:
            dist[n] = {1<<i:p for i,p in enumerate(ordered(k).values())}
        else:
            row = defaultdict(Q)
            for i in range(1,n):
                weight = split(n,i)
                for a,p in dist[i].items():
                    for b,q in dist[n-i].items():
                        row[a|b] += weight*p*q
            dist[n] = row
        assert sum(dist[n].values()) == 1
    return [x.get(full,Q(0)) for x in dist]


def excluded_coverage(k, bound):
    # Conditional on the sizes alone, a set of k-shapes of total mass s
    # is wholly absent with probability E[(1-s)^N]. Use inclusion-exclusion.
    masses = list(ordered(k).values())
    answers = [Q(0) for _ in range(bound+1)]
    for r in range(len(masses)+1):
        for subset in combinations(masses, r):
            avoid = [Q(1) for _ in range(bound+1)]
            avoid[k] -= sum(subset)
            for n in range(k+1,bound+1):
                avoid[n] = sum(split(n,i)*avoid[i]*avoid[n-i] for i in range(1,n))
            for n in range(1,bound+1):
                answers[n] += (-1)**r*avoid[n]
    return answers


def calibration():
    checked = 0
    for k in range(2,124):
        def rate(j):
            # zeta(2)*d_j computed independently as zeta(2)*mu_j times p_j.
            return harmonic(j-1)*cat(j)/(j*(j-1))
        assert rate(k+1)/rate(k) == Q(k-1, 2*k)/harmonic(k-1)
        checked += 1
    return checked


def main():
    n_shapes, groups = compare_shapes()
    coverage = []
    examples = {}
    for k in (2,3,4):
        bound = 24
        direct, complement = mask_coverage(k,bound), excluded_coverage(k,bound)
        assert direct[1:] == complement[1:]
        coverage.append(len(direct)-1)
        assert all(direct[n]==0 for n in range(1, k*len(ordered(k))))
        examples[f"k{k}_n{bound}"] = round(float(direct[-1]),12)
    return {"ordered_shapes_checked":n_shapes,"shape_classes_by_leaf_count":groups,
            "root_ratio_checks":root_checks(),"missing_comb_factorial_moments":factorial_checks(),
            "exact_coverage_comparisons":sum(coverage),"finite_coverage_probabilities":examples,
            "adjacent_intensity_ratio_checks":calibration(),"asymptotic_examples":{n:prediction(n) for n in ("9493109","1e30")}}


if __name__ == "__main__":
    observed = main()
    expected = Path(__file__).with_name("checks.json")
    if expected.exists():
        assert json.loads(json.dumps(observed)) == json.loads(expected.read_text())
    print(json.dumps(observed,indent=2))

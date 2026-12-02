"""Exact direct-tree checks for the complex recurrence and its real deficit bound."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
import json

from check import forget_order, harmonic, plane_law


PHASES = ((Q(-1), Q(0)), (Q(0), Q(1)), (Q(3, 5), Q(4, 5)),
          (Q(5, 13), Q(-12, 13)), (Q(63, 65), Q(16, 65)), (Q(1), Q(0)))


def child_law(n, ordered):
    if ordered:
        return plane_law(n)
    reduced = defaultdict(Q)
    for t, p in plane_law(n).items():
        reduced[forget_order(t)] += p
    return reduced


@cache
def child_hist(n, ordered):
    return Counter(child_law(n, ordered).values())


def root_histograms(limit):
    # Enumerate actual probabilities of all pairs of plane child trees, then
    # project the resulting root into the unordered convention independently.
    ordered = defaultdict(lambda: defaultdict(Q))
    unordered = defaultdict(lambda: defaultdict(Q))
    count = 0
    for i in range(1, limit+1):
        for j in range(1, limit+1):
            n = i+j
            split = Q(n, 2*i*j)/harmonic(n-1)
            for left, p in plane_law(i).items():
                for right, q in plane_law(j).items():
                    root = (left, right)
                    mass = split*p*q
                    ordered[n][root] += mass
                    unordered[n][forget_order(root)] += mass
                    count += 1
    return ({ordering: {n: Counter(law.values()) for n, law in bucket.items()}
             for ordering, bucket in ((True, ordered), (False, unordered))}, count)


def moment(histogram, exponent):
    return sum((count * weight**exponent for weight, count in histogram.items()), Q(0))


def phase_powers(z, degree):
    a, b = z
    assert a*a+b*b == 1
    powers = [(Q(1), Q(0))]
    for _ in range(degree):
        u, v = powers[-1]
        powers.append((a*u-b*v, a*v+b*u))
    return powers


def run():
    tree_pairs = congruences = twists = positive_gaps = positive_corrections = 0
    for limit in (3, 4, 5, 6):
        hist, count = root_histograms(limit)
        tree_pairs += count
        for ordered, laws in hist.items():
            for s in (1, 2, 3, 5):
                c = 2**(s-1) if ordered else 1
                alpha = Q(0) if ordered else 1-Q(1, 2**(s-1))
                for radius in (Q(1, 2), Q(4, 5)):
                    child = {n: moment(child_hist(n, ordered), s)*radius**n/(c*n**s)
                             for n in range(1, limit+1)}
                    parent = {n: moment(h, s)*radius**n/(c*n**s) for n, h in laws.items()}
                    diagonal = {2*m: alpha*moment(child_hist(m, False), 2*s)*radius**(2*m)/m**(2*s)
                                for m in child}
                    weighted = {n: 2*harmonic(n-1)**s*a for n, a in parent.items()}
                    for mod in (2, 3, 4, 5, 7):
                        buckets = [sum(a for n, a in child.items() if n % mod == r) for r in range(mod)]
                        for r in range(mod):
                            cyclic = sum(v*buckets[(r-k) % mod] for k, v in enumerate(buckets))
                            discount = sum(e for n, e in diagonal.items() if n % mod == r)
                            assert sum(v for n, v in weighted.items() if n % mod == r) == cyclic-discount
                            congruences += 1

                    for phase in PHASES:
                        powers = phase_powers(phase, 2*limit)
                        u, v = (sum(a*powers[n][k] for n, a in child.items()) for k in (0, 1))
                        rc, ic = (sum(e*powers[n][k] for n, e in diagonal.items()) for k in (0, 1))
                        assert sum(w*powers[n][0] for n, w in weighted.items()) == u*u-v*v-rc
                        assert sum(w*powers[n][1] for n, w in weighted.items()) == 2*u*v-ic
                        p = sum(child.values())
                        gap = p-u
                        w2 = sum(w*(1-powers[n][0]) for n, w in weighted.items())
                        correction = sum(diagonal.values())-rc
                        assert 0 <= correction <= 4*alpha*max(child.values())*gap
                        assert w2 == 2*p*gap-gap*gap+v*v-correction
                        assert w2 >= 2*p*gap-gap*gap-4*alpha*max(child.values())*gap
                        positive_corrections += correction > 0
                        w = {n: a*(1-powers[n][0]) for n, a in parent.items()}
                        early = sum(value for n, value in w.items() if n <= limit)
                        high, low = harmonic(2*limit-1)**s, harmonic(limit-1)**s
                        assert w2/2 <= high*sum(w.values()) - (high-low)*early
                        if early:
                            assert w2/2 < high*sum(w.values())
                            positive_gaps += 1
                        twists += 1
    return {"maximum_child_size": 6, "enumerated_plane_child_pairs_over_four_cutoffs": tree_pairs,
            "integer_moments": [1, 2, 3, 5], "residue_moduli": [2, 3, 4, 5, 7],
            "exact_residue_convolution_checks": congruences, "exact_complex_square_and_deficit_checks": twists,
            "nonzero_identical_child_phase_corrections": positive_corrections,
            "strict_early_mass_checks": positive_gaps}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))

"""Exact split/merge check at small sizes for the longest-row argument."""

from itertools import combinations
from math import comb, factorial

from audit import product_dimension, strict_partitions


def check_switches(n):
    factorials = [factorial(i) for i in range(n + 1)]
    g = {p: product_dimension(p, n, factorials) for p in strict_partitions(n, n)}
    merges = set()
    for p, dimension in g.items():
        for u, r in combinations(p, 2):
            v = u + r
            if v in p:
                continue
            rest = [s for s in p if s != u and s != r]
            q = tuple(sorted(rest + [v], reverse=True))
            assert q in g
            # Cross-multiply the exact ratio before the estimates in (14).
            numerator = v
            denominator = (u - r) * comb(v, r)
            for s in rest:
                numerator *= abs(v - s) * (u + s) * (r + s)
                denominator *= (v + s) * abs(u - s) * abs(r - s)
            assert g[q] * denominator == dimension * numerator
            # The largest threshold crossed when both rows start below it is v.
            for threshold in {u + 1, v}:
                old = sum(j >= threshold for j in p)
                new = sum(j >= threshold for j in q)
                assert new == old + 1
            assert (q, v, r) not in merges
            merges.add((q, v, r))

    count = len(merges)
    for q in g:
        for v in q:
            for r in range(1, (v + 1) // 2):
                if r not in q and v - r not in q:
                    merges.remove((q, v, r))
    assert not merges
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python's -O option.")
    total = sum(check_switches(n) for n in range(1, 51))
    print("Exact dimension ratios, tail increments and inverse splits checked.")
    print("Merges across sizes 1 through 50", total)

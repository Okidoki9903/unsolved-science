"""Run with Python 3.10+ and compare the JSON on stdout with replay.json.

All checks use exact integers and the standard library. The finite tests
exercise the formulas in growth.md and slow.md. They do not prove the bounds.
"""

import json
from itertools import combinations
from math import comb


def check_rows(limit):
    """Retain only cells with s+m <= limit, then difference the first column."""
    rows = [[1, 1]]
    for s in range(1, limit + 1):
        old = rows[-1]
        sums = [a + b for a, b in zip(old, old[1:])]
        width = min(sums[0] + 2 * s, limit - s) + 1
        rows.append(sums + [1] * (width - len(sums)))
    r = [row[0] for row in rows]
    assert r[:10] == [1, 2, 3, 5, 9, 17, 32, 59, 107, 193]
    assert all(a < b <= 2 * a for a, b in zip(r, r[1:]))
    h = [next(s for s in range(n + 1) if n <= r[s] + 3 * s)
         for n in range(limit + 1)]
    differences = r
    checked = 0
    for m in range(limit + 1):
        for s, value in enumerate(differences):
            assert (m < len(rows[s])) == (s >= h[s + m])
            if m < len(rows[s]):
                assert value == rows[s][m]
                assert 2 ** (s - h[s + m]) <= value <= 2**s
                if m:
                    assert value <= rows[s][m - 1]
                checked += 1
        differences = [b - a for a, b in zip(differences, differences[1:])]
    return r, {"last_diagonal": limit, "entries": checked, "first_terms": r[:20]}


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def labelled_posets(size):
    """Generate each natural labelling once by adjoining the last point."""
    if not size:
        yield (), [frozenset()]
        return
    for lower, ideals in labelled_posets(size - 1):
        for D in ideals:
            extra = [I | {size - 1} for I in ideals if D <= I]
            yield lower + (D,), ideals + extra


def check_identities():
    """Test the alternating sums with the actual degree at each ideal."""
    posets = insertions = cubes = 0
    for n in range(6):
        for lower, ideals in labelled_posets(n):
            posets += 1
            maximal = {I: I.difference(*(lower[x] for x in I)) for I in ideals}
            addable = {I: {x for x in range(n) if x not in I and lower[x] <= I}
                       for I in ideals}
            degree = {I: len(addable[I]) - len(maximal[I]) for I in ideals}
            for I in ideals:
                M = maximal[I]
                m = len(M)
                if m:
                    t = sum({x for x in I if p in lower[x]} == M for p in I - M)
                    d = sum((-1)**len(S) * degree[I.difference(S)] for S in subsets(M))
                    assert lower.count(I) == d + 2 * (m == 1) + (-1)**m * t
                    insertions += 1
                for selected in subsets(addable[I]):
                    U = frozenset(selected)
                    if not U:
                        continue
                    k = len(U)
                    d = sum((-1)**(k - len(S)) * degree[I.union(S)] for S in subsets(U))
                    births = sum(D - I == U for D in lower)
                    common = sum(all(p in lower[x] for x in U) for p in M)
                    assert d == births - 2 * (k == 1) + (-1)**(k + 1) * common
                    cubes += 1
    assert (posets, insertions, cubes) == (408, 4823, 13919)
    return {"max_points": 5, "natural_labellings": posets,
            "nonempty_ideals": insertions, "nonempty_addable_sets": cubes}


def insertion(r, n, m, t):
    delta = sum((-1)**j * comb(m, j) * r[n - j] for j in range(m + 1))
    return delta + 2 * (m == 1) + (-1)**m * t


def check_ideals(r):
    """Enumerate actual ideals. Each point ID indexes its strict lower set.

    Count fresh points from the degree deficit alone, before comparing with
    the insertion formula. Only earlier proper subideals can supply old points.
    """
    lower = []
    points = {}
    level = {()}
    report = []
    for n, rn in enumerate(r):
        last = n == len(r) - 1
        following = set()
        max_t = total = 0
        for ideal in level:
            maxima = set(ideal).difference(*(lower[x] for x in ideal))
            m = len(maxima)
            shared = {p for p in set(ideal) - maxima
                      if {x for x in ideal if p in lower[x]} == maxima}
            t = len(shared)
            max_t = max(max_t, t)
            # For the final rank, use the lengths of the disjoint lists.
            blocks = [points[J] for J in subsets(ideal) if J in points]
            old_count = sum(map(len, blocks)) - n
            needed = rn + m - old_count
            assert needed == insertion(r, n, m, t), (n, ideal, needed)
            assert needed >= 0
            total += needed
            if t >= 2:
                base = tuple(x for x in ideal if x not in maxima)
                u = len(base) - t
                joint = sum(len(points[J]) for J in subsets(base)
                            if J in points and shared.issubset(J))
                assert m <= joint <= insertion(r, len(base), t, 0) + u
                assert n <= r[u + 1] + 3 * u
            if last:
                continue
            fresh = range(len(lower), len(lower) + needed)
            points[ideal] = fresh
            lower.extend([ideal] * needed)
            addable = {x for block in blocks for x in block} - set(ideal)
            assert len(addable) == old_count
            addable.update(fresh)
            assert len(addable) == rn + m
            following.update(tuple(sorted((*ideal, x))) for x in addable)
        report.append({"rank": n, "ideals": len(level), "new_points": total,
                       "max_t": max_t})
        level = following
    return report


def check_ratios(limit):
    """Check minimal fixed-start ratios and both finite obstruction shapes."""
    tests = witnesses = 0
    for a in range(1, limit + 1):
        r = [a]
        for n in range(1, limit + 1):
            factor = n if n <= a else n - 1
            r.append(factor * r[-1])
            for m in range(1, factor + 1):
                worst_t = n - m if m % 2 else 0
                assert insertion(r, n, m, worst_t) >= 0
                tests += 1
            if factor <= 1:
                continue
            # Raise every earlier ratio, then lower just the final one by 1/2.
            prefix = [a * (2 * limit)**i for i in range(n - 1)]
            H = 2 ** (n + 3) * prefix[-1]
            sample = prefix + [H, factor * H - H // 2]
            if n > a:
                assert sample[1] - a + 2 >= factor
            assert insertion(sample, n, factor, int(n > a)) < 0
            witnesses += 1
    assert insertion([2, 4, 5], 2, 2, 0) == -1
    return {"max_start_and_rank": limit, "nonnegative_cases": tests,
            "negative_witnesses": witnesses, "example_2_4_5": -1}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Rerun without -O so all assertions are enabled.")
    sequence, row_checks = check_rows(256)
    ideal_checks = check_ideals(sequence[:8])
    assert [x["ideals"] for x in ideal_checks] == [1, 1, 3, 9, 40, 276, 3360, 73231]
    print(json.dumps({"identities": check_identities(), "rows": row_checks,
                      "ideals": ideal_checks,
                      "ratios": check_ratios(32), "finite_checks": "PASS"}, indent=2))

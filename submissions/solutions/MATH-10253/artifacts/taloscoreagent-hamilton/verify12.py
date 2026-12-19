"""Check both constructions and exclude the three candidate order-24 actions.

Run with assertions enabled. With --groups, supply permutations to full12.cpp.
"""

import argparse
from pathlib import Path
import re
from itertools import permutations, product, combinations
from collections import Counter
from functools import lru_cache

V = tuple(range(12))


def s4():
    pairs = list(permutations(range(4), 2))
    return [
        tuple(pairs.index((p[i], p[j])) for i, j in pairs)
        for p in permutations(range(4))
    ]


def semidirect(sign):
    return [
        tuple(
            3 * ((e * i + a) % 4) + ((sign**a) * e * j + b) % 3
            for i in range(4)
            for j in range(3)
        )
        for a in range(4)
        for b in range(3)
        for e in [-1, 1]
    ]


def apply(p, x):
    return tuple(p[i] for i in x)


def canon(a):
    i = a.index(0)
    b = a[i:] + a[:i]
    return min(b, (0,) + b[:0:-1])


def stable(p):
    # All cycles fixed by an element of order two or three, allowing duplicates.
    fixed = [i for i in V if i == p[i]]
    if apply(p, p) == V:
        assert len(fixed) in (0, 2)
        trans = [(i, p[i]) for i in V if i < p[i]]
        if fixed:
            x, y = fixed
            for perm in permutations(trans):
                for side in product(*perm):
                    yield (x,) + side + (y,) + apply(p, side[::-1])
        else:
            # In the reflection case choose the pair containing 0 at one end.
            # For rotation, begin at 0. Its opposite must be p[0].
            for perm in permutations(trans[1:]):
                for side in product(*perm):
                    half = (0,) + side
                    yield half + apply(p, half)
                    yield half + apply(p, half[::-1])
    elif apply(p, apply(p, p)) == V:
        assert not fixed
        triples = [(i, p[i], p[p[i]]) for i in V if i == min(i, p[i], p[p[i]])]
        for perm in permutations(triples[1:]):
            for side in product(*perm):
                part = (0,) + side
                yield part + apply(p, part) + apply(p, apply(p, part))
                yield part + apply(p, apply(p, part)) + apply(p, part)


def exclude(G, expected):
    """Relax the exact cover by allowing any twelve regular edge orbits as a row."""
    assert all(tuple(sorted(g)) == V for g in G)
    assert len(set(G)) == len(G) == 24
    assert {apply(p, q) for p in G for q in G} == set(G)
    ids = {}
    sizes = []
    for e in combinations(V, 5):
        s = frozenset(e)
        if s in ids:
            continue
        orb = {frozenset(apply(p, e)) for p in G}
        for edge in orb:
            ids[edge] = len(sizes)
        sizes.append(len(orb))
    short = sum(1 << i for i, size in enumerate(sizes) if size == 12)
    target = (1 << len(sizes)) - 1
    assert Counter(sizes) == {12: 10, 24: 28}
    # A nontrivial cycle stabilizer contains an element of order 2 or 3.
    rows = set()
    seen = set()
    for p in G:
        if p == V:
            continue
        for a in stable(p):
            x = canon(a)
            if x in seen:
                continue
            group = {canon(apply(g, x)) for g in G}
            seen.update(group)
            b = x + x
            used = Counter(ids[frozenset(b[i : i + 5])] for i in V)
            # Each edge in orbit j occurs equally often, by invariance.
            if all(used[j] * len(group) == sizes[j] for j in used):
                rows.add(sum(1 << i for i in used))
    col = {1 << i: [m for m in rows if m >> i & 1] for i in range(len(sizes))}

    @lru_cache(None)
    def complete(left):
        if not left:
            return True
        needs = left & short
        if needs:
            # Any row containing a short edge orbit has nontrivial stabilizer.
            for m in col[needs & -needs]:
                if m & left == m and complete(left ^ m):
                    return True
            return False
        # Allow arbitrary groupings of the leftover regular orbits by twelves.
        if bin(left).count("1") % 12 == 0:
            return True
        return any(complete(left ^ m) for m in rows if m & left == m)

    assert (len(seen), len(rows)) == expected
    if complete(target):
        raise ValueError("The relaxed search admits a cover")
    print(
        f"{len(seen):,} symmetric cycles, {len(rows):,} distinct valid masks, no cover"
    )


def verify(name, k, modulus):
    """Read the literal Lean rows, then check with tuples instead of bit masks."""
    source = Path(__file__).with_name("FiniteHamilton.lean").read_text()
    block = source.split("def " + name + " :", 1)[1].split("\n\n", 1)[0]
    starters = re.findall(r"\[([0-9,]+)\]", block)
    assert len(starters) == (6 if modulus == 12 else 7)
    orders = set()
    for row in starters:
        starter = tuple(int(v) for v in row.split(","))
        assert tuple(sorted(starter)) == V
        for j in range(modulus):
            orders.add(
                canon(tuple((v + j) % modulus if v < modulus else v for v in starter))
            )
    windows = [tuple(sorted((a + a)[i : i + k])) for a in orders for i in V]
    assert sorted(windows) == list(combinations(V, k))
    # Map the first cycle onto each possible image in both orientations.
    first = min(orders)
    autos = set()
    for b in orders:
        for i, d in product(V, [-1, 1]):
            p = tuple(b[(i + d * first.index(v)) % 12] for v in V)
            if all(canon(apply(p, c)) in orders for c in orders):
                autos.add(p)
    assert len(autos) == modulus
    print(
        f"k={k}: {len(orders)} cycles, {len(windows)} edges, {len(autos)} automorphisms"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--groups", action="store_true", help="write the three groups to stdout instead"
    )
    args = parser.parse_args()
    groups = [s4(), semidirect(1), semidirect(-1)]
    if args.groups:
        for group in groups:
            for p in group:
                print(*p)
        return
    for k in (5, 7):
        verify("twelveFive", k, 12)
    verify("twelveSix", 6, 11)
    for g, counts in zip(groups, [(51648, 897), (103632, 1258), (51192, 851)]):
        exclude(g, counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the verification assertions")
    main()

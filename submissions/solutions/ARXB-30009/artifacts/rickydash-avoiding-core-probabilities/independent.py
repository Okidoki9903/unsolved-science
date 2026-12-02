"""Independent validation with trap-face closures and backward search to their basins."""

import csv
from itertools import combinations, product
from pathlib import Path
from collections import Counter
import json
import sys


def function_info(bits, n):
    states = range(2**n)
    support = frozenset(
        i for i in range(n) if any(bits[x] != bits[x ^ (1 << i)] for x in states)
    )
    return support, (len(support), sum(bits) // (1 << (n - len(support))))


def test(n, k):
    states = range(1 << n)
    all_states = frozenset(states)
    rules = [tuple((mask >> s) & 1 for s in states) for mask in range(1 << len(states))]
    info = {r: function_info(r, n) for r in rules}
    rules = [r for r in rules if len(info[r][0]) <= k]
    faces = [
        frozenset(
            x
            for x in states
            if all(v == 2 or (x >> i) & 1 == v for i, v in enumerate(pattern))
        )
        for pattern in product(range(3), repeat=n)
    ]
    # Encode which faces each local update can leave.
    face_cache = {}
    move = {}
    for r in rules:
        for i in range(n):
            m = [(x & ~(1 << i)) | (r[x] << i) for x in states]
            move[i, r] = m
            face_cache[i, r] = {f for f in faces if all(m[x] in f for x in f)}
    irreducible = Counter()
    true_count = 0
    for rs in product(rules, repeat=n):
        traps = set.intersection(*(face_cache[i, r] for i, r in enumerate(rs)))
        minimal = [t for t in traps if not any(u < t for u in traps)]
        basin = set.union(set(), *minimal)
        while True:
            previous = len(basin)
            basin.update(
                {
                    x
                    for x in states
                    if any(move[i, r][x] in basin for i, r in enumerate(rs))
                }
            )
            if len(basin) == previous:
                break
        if len(basin) == len(all_states):
            continue
        true_count += 1
        # A nontrivial proper autonomous subset exists precisely when an
        # effective interaction graph on these nodes is not strongly connected.
        autonomous = any(
            all(info[rs[i]][0] <= set(subset) for i in subset)
            for size in range(1, n)
            for subset in combinations(range(n), size)
        )
        if not autonomous:
            sig = tuple(sorted(info[r][1] for r in rs))
            irreducible[sig] += 1
    return dict(
        tested=len(rules) ** n,
        any_avoiding=true_count,
        irreducible_avoiding=sum(irreducible.values()),
    ), irreducible


def main(dest):
    result = {}
    for n in [2, 3]:
        counts, signatures = test(n, 2)
        with (dest / f"census-{n}.csv").open() as f:
            census = {
                tuple(
                    tuple(map(int, v.split("-")))
                    for v in a["arity_and_ones"].split("/")
                ): int(a["labeled_networks"])
                for a in csv.DictReader(f)
            }
        expected = {s: c for s, c in census.items() if all(k <= 2 for k, h in s)}
        assert dict(signatures) == expected
        result[str(n)] = counts
    (dest / "independent-sparse-census.json").write_text(
        json.dumps(result, indent=2) + "\n"
    )
    print(result)


if __name__ == "__main__":
    main(Path(sys.argv[1]))

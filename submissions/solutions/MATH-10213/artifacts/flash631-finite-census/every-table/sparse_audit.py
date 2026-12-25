"""Replay a sparse prescription against four banks and a different valid completion."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from uniform_audit import expected, reject, require
from uniform import Menus, build, fixed_table, verify
from check import check_table, shape


def main():
    parents = (0, 1, 2, 3, 4, 6, 8, 10)
    budget = len(parents)
    m = 10800
    records = []
    for e in (0, 1, 2, -1):
        n = 4*m+e
        original = fixed_table(n)
        menu = Menus(original, budget)
        prescribed = set(menu.hosts) | set(menu.early) | set(menu.late)
        require(len(prescribed) <= 37*40*(budget+1)+3, "too many reserved pairs")
        variants = [("published", original)]
        if e == 0:
            i, j, k = 3*m//2-2, 13*m//6-1, 19*m//6+1
            require(not prescribed.intersection((i, j, k)), "trade touches prescribed rows")
            alternate = list(original)
            a, b = original[i]
            c, d = original[j]
            f, g = original[k]
            alternate[i], alternate[j], alternate[k] = sorted((c, f)), sorted((b, g)), sorted((a, d))
            alternate = tuple(tuple(row) for row in reversed(alternate))
            check_table(alternate)
            require(len(set(original)-set(alternate)) == 3, "trade did not change three rows")
            variants.append(("three exchanged pairs and reversed row order", alternate))
            reflected = tuple((2*n+1-q, 2*n+1-p) for p, q in original)
            check_table(reflected)
            invalid = reject(lambda: build(n, 2, parents, sparse_budget=budget,
                                          supplied_rows=reflected), "missing prescribed sparse row")
            trade = dict(removed=[original[i], original[j], original[k]],
                         added=sorted(set(alternate)-set(original)))
        for name, supplied in variants:
            rows, blocks, hosts, moves = build(n, 2, parents, sparse_budget=budget, supplied_rows=supplied)
            vertices = verify(rows, blocks, hosts, parents, moves)
            require(shape(blocks) == shape(expected(n, 2, parents)), "rooted shape")
            records.append(dict(n=n, completion=name, reserved_pairs=len(prescribed), vertices=vertices,
                                hosts=hosts, moves=moves,
                                changed_rows=[[j, b] for j, b in enumerate(blocks)
                                              if b != (0, n+rows[j][0], n+rows[j][1])]))
    data = dict(budget=budget, parents=parents, cases=records, alternate_trade=trade,
                valid_table_without_sparse_pattern=invalid)
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()

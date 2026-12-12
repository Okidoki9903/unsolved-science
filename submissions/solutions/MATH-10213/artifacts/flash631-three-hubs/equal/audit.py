"""Compare the ordinary pairings to Dyer et al. and score literal labels."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import runpy


def published_pairs(m, odd):
    """Dyer et al. (2012), Tables 1–2, with the paper's one-based indices."""
    if odd:
        return [
            *((4*m+r+1, 8*m-r+3) for r in range(1, 2*m+1)),
            *((r, 4*m-r+1) for r in range(1, m+1)),
            *((m+r+2, 3*m-r+1) for r in range(1, m-1)),
            (m+1, m+2), (2*m+1, 6*m+2), (2*m+2, 4*m+1),
        ]
    return [
        *((4*m+r-1, 8*m-r+1) for r in range(1, 2*m+1)),
        *((r, 4*m-r-1) for r in range(1, m-1)),
        *((m+r+1, 3*m-r) for r in range(1, m-1)),
        (m-1, 3*m), (m, m+1), (2*m, 4*m-1), (2*m+1, 6*m),
    ]


def check_labels(t, rows, near=False):
    top = 9*t+3+near
    hubs = set(rows[0])
    if len(hubs) != 3 or len(rows) != 3*t+1:
        raise ArithmeticError((t, "incorrect central triangle or block count"))
    counts = Counter(v for row in rows for v in row)
    if len(counts) != 6*t+3 or min(counts) != 0 or max(counts) != top:
        raise ArithmeticError((t, "vertex labels"))
    if any(len(hubs.intersection(row)) != 1 for row in rows[1:]):
        raise ArithmeticError((t, "a petal meets the wrong number of hubs"))
    if any(count != (t+1 if v in hubs else 1) for v, count in counts.items()):
        raise ArithmeticError((t, "fan loads or private vertices"))
    edges = [abs(u-v) for row in rows for u, v in combinations(row, 2)]
    if sorted(edges) != [*range(1, top-near), top]:
        raise ArithmeticError((t, "edge differences"))


def main():
    directory = Path(__file__).resolve().parent
    proof = runpy.run_path(str(directory / "proof.py"))
    proof["small"]()
    check_labels(0, [(0, 1, 3)])
    for m in range(2, 130):
        for odd in (0, 1):
            t = 4*m+odd
            actual = [
                (p.value(m, j), q.value(m, j), rule)
                for p, q, upper, rule in proof["table"](odd)
                for j in range(upper.value(m)+1)
            ]
            if sorted((p, q) for p, q, _ in actual) != sorted(published_pairs(m, odd)):
                raise ArithmeticError((t, "disagreement with the published pairing"))
            rows = [(0, 1, 9*t+3)]
            for p, q, rule in actual:
                rows.extend(proof["fan"](t, p, q, rule))
            check_labels(t, rows)
    print("PASS published pairing comparison and literal labels for 256 table cases")
    print("PASS base triangle and the three ordinary small cases")
    near = runpy.run_path(str(directory / "near.py"))
    small = json.loads((directory / "near_small.json").read_bytes())
    for t, rows in small.items():
        check_labels(int(t), rows, near=True)
    for m in range(4, 132):
        for odd in (0, 1):
            k = 4*m+odd
            t = k+2
            shift = 9*k+7
            rows = [tuple(shift-a if a<0 else a for a in row) for row in near["SEEDS"][odd]]
            hubs = rows[0]
            for (p, q, upper), rule in zip(near["langford"](odd), near["RULES"][odd], strict=True):
                for j in range(upper.value(m)+1):
                    leaves = iter(near["vertices"](k, p.value(m, j), q.value(m, j), rule, hubs))
                    rows.extend((hub, next(leaves), next(leaves)) for hub in hubs)
            check_labels(t, rows, near=True)
    print("PASS literal near-graceful labels for 256 table cases and eight small cases")


if __name__ == "__main__":
    main()

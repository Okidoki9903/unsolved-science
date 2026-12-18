"""Check every finite count and template, plus a direct ordered-tuple test for N <= 16."""

import argparse
import csv
import json
import math
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path


def power_sums(q):
    return tuple(sum(x**k for x in q) for k in (1, 2, 3))


def orderings(q):
    return 24 // math.prod(math.factorial(n) for n in Counter(q).values())


def read_int_rows(path):
    with path.open(newline="") as stream:
        return [{k: int(v) for k, v in row.items()} for row in csv.DictReader(stream)]


def demand(test, description):
    if not test:
        raise ValueError(description)


def run(folder):
    counts = read_int_rows(folder / "counts.csv")
    direct = read_int_rows(folder / "independent_counts.csv")
    templates = read_int_rows(folder / "primitive_templates.csv")
    demand(
        [r["N"] for r in counts] == list(range(1, 257)) and len(direct) == len(counts),
        "Range or count tables incomplete",
    )
    for original, independent in zip(counts, direct, strict=True):
        demand(
            all(original[k] == v for k, v in independent.items()),
            f"Count mismatch for N={original['N']}",
        )
    widths = defaultdict(Counter)
    totals = defaultdict(Counter)
    seen = set()
    for r in templates:
        a = tuple(r[f"a{i}"] for i in range(1, 5))
        b = tuple(r[f"b{i}"] for i in range(1, 5))
        demand(
            min(a) == 0
            and min(b) > 0
            and max(a + b) == r["width"]
            and math.gcd(*a, *b) == 1,
            "Improper normalization",
        )
        demand(
            a == tuple(sorted(a))
            and b == tuple(sorted(b))
            and not set(a).intersection(b),
            "Invalid template",
        )
        demand(
            power_sums(a) == power_sums(b) and (a, b) not in seen,
            "Duplicate or unequal moments",
        )
        seen.add((a, b))
        asymmetric = int(a[0] + a[3] != a[1] + a[2])
        demand(
            asymmetric == r["centered_third_nonzero"],
            "Symmetry classification disagrees",
        )
        weight = 2 * orderings(a) * orderings(b)
        demand(weight == r["order_weight"], "Order multiplicity disagrees")
        widths[r["width"]][asymmetric] += 1
        totals[r["width"]][asymmetric] += weight
    for row in counts:
        n = row["N"]
        for category, key in enumerate(("symmetric", "asymmetric")):
            expected = sum(
                sum(n - d * w for d in range(1, (n - 1) // w + 1)) * groups[category]
                for w, groups in totals.items()
                if w < n
            )
            demand(
                expected == row[f"{key}_ordered"],
                f"Dilation/translation mismatch at N={n}",
            )
            demand(
                sum(groups[category] for w, groups in widths.items() if w < n)
                == row[f"primitive_{key}_to_N"],
                f"Primitive table mismatch at N={n}",
            )
    # Explicit ordered tuples. Grouping identical multisets independently gives the diagonal.
    for n in range(1, 17):
        moment_groups = Counter()
        diagonal_groups = Counter()
        for q in product(range(1, n + 1), repeat=4):
            moment_groups[power_sums(q)] += 1
            diagonal_groups[tuple(sorted(q))] += 1
        total = sum(c * c for c in moment_groups.values())
        diagonal = sum(c * c for c in diagonal_groups.values())
        demand(
            (total, diagonal)
            == (counts[n - 1]["total_ordered"], counts[n - 1]["diagonal_ordered"]),
            f"Explicit tuple mismatch at N={n}",
        )
    first = lambda field: next(row["N"] for row in counts if row[field])
    print(
        json.dumps(
            dict(
                agreed_bounds=len(counts),
                primitive_templates=len(seen),
                brute_force_bounds=16,
                first_off_diagonal_N=first("non_diagonal_ordered"),
                first_asymmetric_N=first("asymmetric_ordered"),
                ordered_non_diagonal_at_256=counts[-1]["non_diagonal_ordered"],
            ),
            indent=2,
        )
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument(
        "results",
        type=Path,
        nargs="?",
        default=Path(__file__).resolve().parent / "results",
    )
    run(p.parse_args().results)

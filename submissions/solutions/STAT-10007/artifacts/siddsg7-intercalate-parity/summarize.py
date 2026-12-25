"""Lift enumeration weights to uniform labeled Latin squares."""

import argparse
import csv
import json
import math
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path


REDUCED_TOTALS = {3: 1, 4: 4, 5: 56, 6: 9408, 7: 16942080, 8: 535281401856}
FLIPS = ((0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1))


def lift(path, order):
    weights = Counter()
    with path.open() as source:
        rows = csv.reader(source)
        assert next(rows) == ["intercalates", "odd_rows", "odd_columns", "odd_symbols",
                              "reduced_count"]
        for num, r, c, s, weight in (map(int, entry) for entry in rows):
            for flip in FLIPS:
                triple = tuple(order - x if b else x for x, b in zip((r, c, s), flip))
                weights[num, triple] += weight
    assert sum(weights.values()) == 4 * REDUCED_TOTALS[order]
    for (num, triple), weight in weights.items():
        assert sum(triple) % 2 == (order * (order - 1) // 2) % 2
        assert all(weights[num, p] == weight for p in permutations(triple))
        if order == 4:
            assert all(num == 2 * (6 - x * (4 - x)) for x in triple)
        if order == 5:
            assert all(num == x * (5 - x) for x in triple)
        if order == 7 and num % 2:
            assert all(0 < x < 7 for x in triple)
    return weights


def distance(first, second):
    first_total, second_total = sum(first.values()), sum(second.values())
    numerator = sum(abs(first[k] * second_total - second[k] * first_total)
                    for k in first.keys() | second.keys())
    return Fraction(numerator, 2 * first_total * second_total)


def probability(count, total):
    fraction = Fraction(count, total)
    return {"exact": str(fraction), "decimal": float(fraction)}


def describe(weights, order):
    strata = defaultdict(Counter)
    marginal = Counter()
    for (num, triple), weight in weights.items():
        strata[num][triple] = weight
        marginal[triple] += weight
    null = Counter({triple: math.prod(math.comb(order, x) for x in triple)
                    for triple in product(range(order + 1), repeat=3)
                    if (sum(triple) - order * (order - 1) // 2) % 2 == 0})
    total = sum(marginal.values())

    def metrics(counter):
        mass = sum(counter.values())
        return {
            "weight": mass,
            "share_of_order": probability(mass, total),
            "all_even_rows": probability(sum(w for t, w in counter.items() if t[0] == 0), mass),
            "tv_from_unconditional_parity_law": probability(distance(counter, marginal), 1),
            "tv_from_conditioned_binomial_model": probability(distance(counter, null), 1),
            "parity_triples": len(counter),
        }

    odd_counts = Counter()
    for num, counter in strata.items():
        if num % 2:
            odd_counts.update(counter)
    independence_tv = sum(Fraction(sum(c.values()), total) * distance(c, marginal)
                          for c in strata.values())
    return {
        "overall": metrics(marginal),
        "tv_between_joint_law_and_product_of_marginals": probability(independence_tv, 1),
        "odd_intercalate_count": metrics(odd_counts) if odd_counts else None,
        "by_intercalate_count": {str(k): metrics(v) for k, v in sorted(strata.items())},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("raw_directory", type=Path)
    parser.add_argument("output_directory", type=Path)
    args = parser.parse_args()
    diagnostics = {}
    with (args.output_directory / "joint-distribution.csv").open("w", newline="") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(("order", "intercalates", "odd_rows", "odd_columns", "odd_symbols", "weight"))
        for n in REDUCED_TOTALS:
            raw = args.raw_directory / (f"iso{n}.csv" if n >= 7 else f"reduced{n}.csv")
            weights = lift(raw, n)
            if n == 7:
                assert lift(args.raw_directory / "reduced7.csv", n) == weights
            diagnostics[str(n)] = describe(weights, n)
            for (num, triple), weight in sorted(weights.items()):
                writer.writerow((n, num, *triple, weight))
    with (args.output_directory / "diagnostics.json").open("w") as output:
        json.dump(diagnostics, output, indent=2)
        output.write("\n")


if __name__ == "__main__":
    main()

"""Finite-size probabilities for an autonomous, strongly connected avoiding core."""

import csv
import json
import math
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path
import sys


def read_signatures(p, n):
    with (p / f"census-{n}.csv").open() as stream:
        return [
            (
                tuple(
                    tuple(map(int, z.split("-")))
                    for z in row["arity_and_ones"].split("/")
                ),
                int(row["labeled_networks"]),
            )
            for row in csv.DictReader(stream)
        ]


def set_probability(n, k, p, signatures):
    scalar = type(p)
    one = scalar(1)
    per_rule = {}

    def probability(arity, ones):
        if arity > k:
            return scalar(0)
        inputs = scalar(math.comb(k, arity)) / scalar(math.comb(n, arity))
        repeat = 2 ** (k - arity)
        return inputs * p ** (ones * repeat) * (one - p) ** ((2**arity - ones) * repeat)

    result = scalar(0)
    for signature, count in signatures:
        term = scalar(count)
        for key in signature:
            if key not in per_rule:
                per_rule[key] = probability(*key)
            term *= per_rule[key]
        result += term
    return result


def no_core_prob(n, q2, q3):
    # Inclusion-exclusion matching polynomial for the n labeled nodes, where
    # a node outside all selected witness sets may still regulate those nodes
    # nominally if its input is ineffective. q2 and q3 use the original n.
    zero = type(q2)(0)
    one = type(q2)(1)
    avoid = [one]
    for j in range(1, n + 1):
        x = avoid[j - 1]
        if j >= 2:
            x -= (j - 1) * q2 * avoid[j - 2]
        if j >= 3:
            x -= math.comb(j - 1, 2) * q3 * avoid[j - 3]
        avoid.append(x)
    return avoid[-1]


def inclusion_sum(n, q2, q3):
    result = type(q2)(0)
    for a in range(n // 2 + 1):
        for b in range((n - 2 * a) // 3 + 1):
            number = math.factorial(n) // (
                math.factorial(n - 2 * a - 3 * b)
                * 2**a
                * math.factorial(a)
                * 6**b
                * math.factorial(b)
            )
            result += (-1) ** (a + b) * number * q2**a * q3**b
    return result


def main(dest):
    sig = {s: read_signatures(dest, s) for s in [2, 3]}
    out = []
    with localcontext() as ctx:
        ctx.prec = 90
        for n in [4, 5, 6, 7, 8, 9, 10, 20, 30, 40, 100, 1000]:
            for k in range(2, min(n, 5) + 1):
                if k == 2 and n <= 100:
                    p = Fraction(1, 2)
                else:
                    p = (1 - (1 - Decimal(2) / k).sqrt()) / 2
                q2 = set_probability(n, k, p, sig[2])
                q3 = set_probability(n, k, p, sig[3])
                if k == 2:
                    den = math.comb(n, 2)
                    assert abs(float(q2) * 64 * den**2 - 1) < 1e-12
                    assert abs(float(q3) * 256 * den**3 - 1) < 1e-12
                r2 = 1 - no_core_prob(n, q2, type(p)(0))
                r23 = 1 - no_core_prob(n, q2, q3)
                if n <= 10:
                    assert abs(float((1 - r23) - inclusion_sum(n, q2, q3))) < 1e-70
                assert r23 >= r2 > 0
                pair_mean = math.comb(n, 2) * q2
                triple_mean = math.comb(n, 3) * q3
                assert pair_mean + triple_mean >= r23
                record = dict(
                    N=n,
                    K=k,
                    output_bias=float(p),
                    pair_set_probability=float(q2),
                    triple_set_probability=float(q3),
                    expected_pair_cores=float(pair_mean),
                    expected_triple_cores=float(triple_mean),
                    any_pair_probability=float(r2),
                    any_two_or_three_probability=float(r23),
                    model_probability_floor_percent=float(100 * r23),
                )
                if isinstance(r23, Fraction) and n <= 40:
                    record["any_two_or_three_exact_fraction"] = str(r23)
                out.append(record)
    (dest / "ensemble-bounds.json").write_text(json.dumps(out, indent=2) + "\n")
    print(
        [
            (r["N"], r["K"], r["model_probability_floor_percent"])
            for r in out
            if r["K"] == 2
        ]
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]))

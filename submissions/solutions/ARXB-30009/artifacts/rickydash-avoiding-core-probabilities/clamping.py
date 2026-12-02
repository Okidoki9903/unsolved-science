"""Exact critical-ensemble probabilities after clamping all globally constant truth tables."""

from functools import lru_cache
import csv
import json
import math
from pathlib import Path
import sys
from flint import fmpq
from probability import read_signatures, no_core_prob


def choose(n, r):
    return math.comb(n, r) if 0 <= r <= n else 0


class CriticalBias:
    """Represent a+b*p exactly using p^2=p-1/(2K)."""

    def __init__(self, k):
        self.u = fmpq(1, 2 * k)
        self.one = (fmpq(1), fmpq(0))
        self.zero = (fmpq(0), fmpq(0))
        self.powers = [self.one]
        for i in range(max(24, 2**k)):
            a, b = self.powers[-1]
            self.powers.append((-b * self.u, a + b))

    def multiply(self, x, y):
        a, b = x
        c, d = y
        return a * c - b * d * self.u, a * d + b * c + b * d

    def bernoulli(self, ones, zeros):
        r = min(ones, zeros)
        a, b = self.powers[abs(ones - zeros)]
        if ones < zeros:
            a, b = a + b, -b
        m = self.u**r
        return m * a, m * b


def one_size(n, k, sigs, field):
    max_rows = 2**k
    c = field.powers[max_rows][0] * 2 + field.powers[max_rows][1]
    denominator = math.comb(n, k)
    total = fmpq(0)
    pair = fmpq(0)
    unconditional = None
    for m in range(n - 1):
        free = n - m

        @lru_cache(None)
        def prob(s, t):
            if s > k or s > free:
                return field.zero
            a = b = fmpq(0)
            for j in range(k - s + 1):
                ways = choose(m, j) * choose(free - s, k - s - j)
                if not ways:
                    continue
                copies = 2 ** (k - s - j)
                x, y = field.bernoulli(t * copies, (2**s - t) * copies)
                a += ways * x
                b += ways * y
            den = denominator * (1 - c)
            return a / den, b / den

        def on_set(size):
            if free < size:
                return fmpq(0)
            a = b = fmpq(0)
            for signature, count in sigs[size]:
                if any(s > k for s, _ in signature):
                    continue
                prod = field.one
                for key in signature:
                    prod = field.multiply(prod, prob(*key))
                a += count * prod[0]
                b += count * prod[1]
            # Global Boolean complementation pairs every signature with its
            # conjugate. For K=2 the quadratic has a repeated root, p=1/2.
            if k == 2:
                return a + b / 2
            assert b == 0
            return a

        q2, q3 = on_set(2), on_set(3)
        cond = 1 - no_core_prob(free, q2, q3)
        weights = choose(n, m) * c**m * (1 - c) ** free
        total += weights * cond
        pair += weights * (1 - no_core_prob(free, q2, fmpq(0)))
        if m == 0:
            unconditional = 1 - no_core_prob(n, q2 * (1 - c) ** 2, q3 * (1 - c) ** 3)
    assert 0 < unconditional <= total and pair <= total
    if k == 2:
        assert total == unconditional
    # Leading coefficient for the pair certificate, averaged over the
    # limiting number of constant inputs among the K-2 remaining inputs.
    alpha = sum(
        choose(k - 2, j) * c**j * (1 - c) ** (k - 2 - j) * field.u ** (2 ** (k - 1 - j))
        for j in range(k - 1)
    )
    leading = 2 * (k * (k - 1)) ** 2 * alpha**2
    row = dict(
        N=n,
        K=k,
        unconditional_floor_percent=float(100 * unconditional),
        clamped_pair_percent=float(100 * pair),
        clamped_pair_or_triple_floor_percent=float(100 * total),
        expected_global_constant_fraction=float(c),
        leading_coefficient_probability_times_N_squared=float(leading),
        leading_coefficient_exact=str(leading),
    )
    if n in [3, 4, 10, 20, 40] and k <= 3:
        row["exact_probability"] = str(total)
    return row


def main(dest):
    sigs = {s: read_signatures(dest, s) for s in [2, 3]}
    r = []
    for k in range(2, 6):
        field = CriticalBias(k)
        for n in [3, 4, 5, 6, 7, 8, 9, 10, 20, 30, 40]:
            if n >= k:
                r.append(one_size(n, k, sigs, field))
    # Compare the closed form to direct full-state counting at critical K=N=3.
    field = CriticalBias(3)
    direct_a = direct_b = fmpq(0)
    with (dest / "direct-three-node-weights.csv").open() as inp:
        for row in csv.DictReader(inp):
            ones = int(row["total_ones"])
            a, b = field.bernoulli(ones, 24 - ones)
            count = int(row["clamped_small_source"])
            direct_a += a * count
            direct_b += b * count
    assert direct_b == 0
    match = next(a for a in r if a["N"] == a["K"] == 3)
    assert str(direct_a) == match["exact_probability"]
    (dest / "constant-clamping.json").write_text(json.dumps(r, indent=2) + "\n")
    print(
        [(v["K"], v["clamped_pair_or_triple_floor_percent"]) for v in r if v["N"] == 20]
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]))

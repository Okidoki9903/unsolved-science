"""Enclose the least midpoint leakage over all nonnegative kernels of degree < 2n."""

import json
from pathlib import Path
from flint import arb, ctx, fmpq


def enclose(n, half_vector):
    if n < 1 or len(half_vector) != n or any(type(v) is not int or v <= 0 for v in half_vector):
        raise ValueError("The certificate must have n positive integer coefficients")
    vector = half_vector + half_vector[::-1]
    weights = [arb(0)] * (2 * n)
    for d in range(1, 2 * n, 2):
        weights[d] = 1 / (arb.pi() * n * d * arb.sin_pi_fmpq(fmpq(d, 4 * n)))
    # The reflection symmetry of vector and of the Toeplitz matrix makes
    # the remaining n ratios identical to these in reverse order.
    ratios = []
    for i in range(n):
        product = sum(weights[abs(i-j)] * vector[j] for j in range(1 - i % 2, 2 * n, 2))
        ratios.append(product / vector[i])
    return 1 - max(r.upper() for r in ratios), 1 - min(r.lower() for r in ratios)


if __name__ == "__main__":
    ctx.prec = 128
    ctx.threads = 1
    data = json.loads(Path(__file__).with_name("kernel_vectors.json").read_bytes())
    for row in data:
        lo, hi = enclose(row["n"], row["half_vector"])
        left, right = [arb(fmpq(t, 10**12)) for t in row["interval_1e12"]]
        if not left < lo or not hi < right or not right-left < arb(fmpq(4, 10**12)):
            raise ArithmeticError(f"Unverified enclosure at n={row['n']}")
        print(f"n={row['n']:3}: {row['interval_1e12']} / 10^12")

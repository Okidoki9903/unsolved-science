"""Certify the smoothing error for a grid with 2n cells.

Usage: python -B verify_transfer.py [n ...]
Requires python-flint 0.9.0. All numerical inequalities use Arb real balls.
"""

import argparse
from math import comb

from flint import arb, ctx, fmpq


def kernel_coefficients(n):
    # The coefficient of z**(2n-2+j) in (1+...+z**(n-1))**4.
    def coefficient(j):
        r = 2 * n - 2 + j
        return sum(
            (-1) ** s * comb(4, s) * comb(r - s * n + 3, 3)
            for s in range(min(4, r // n) + 1)
        )

    norm = coefficient(0)
    assert 3 * norm == n * (2 * n * n + 1)
    return [fmpq(coefficient(j), norm) for j in range(2 * n - 1)]


def staircase_loss(n, coeffs):
    pi = arb.pi()
    loss = arb(1)
    for j in range(1, len(coeffs), 2):
        sine = arb.sin_pi_fmpq(fmpq(j, 4 * n))
        loss -= 2 * coeffs[j] / (pi * n * j * sine)
    return loss


def sampled_interior_window(n):
    # Second computation. Build the Fourier coefficients by multiplying the
    # two triangular coefficient lists, then explicitly sample the window.
    triangle = [n - abs(i) for i in range(1 - n, n)]
    norm = sum(a * a for a in triangle)
    modes = []
    for j in range(1, 2 * n - 1, 2):
        numerator = sum(a * b for a, b in zip(triangle, triangle[j:]))
        modes.append((j, 2 * fmpq(numerator, norm * j) / arb.pi()))

    # All needed sines are at multiples of pi/(4n).
    sines = [arb.sin_pi_fmpq(fmpq(i, 4 * n)) for i in range(8 * n)]
    windows = [
        arb(fmpq(1, 2)) + sum(c * sines[(j * (2 * i + 1)) % (8 * n)] for j, c in modes)
        for i in range(2 * n)
    ]
    assert all(0 < value < 1 for value in windows)
    return windows


def check_capacity_bound(n, windows, target):
    # A half-period translation interchanges the aperture and its complement.
    b = windows + [1 - x for x in windows]
    # The circular aperture correlations at k and -k coincide.
    total = arb(0)
    for k in range(2 * n + 1):
        aperture = sum(x * y for x, y in zip(b, b[k:] + b[:k])) / n
        multiplicity = 1 if k == 0 or k == 2 * n else 2
        total += multiplicity * arb.min(2 * arb(target), aperture)
    assert total < 2 * n


# Strict rational upper bounds deduced from the exact staircase expression.
UPPER = {34: 23876100, 42: 19320367, 63: 12874238, 128: 6334518, 256: 3166979, 512: 1583450}
CAPACITY_LOWER = {34: 29250, 42: 29265, 63: 29278, 128: 29286, 256: 29288}


def main():
    if not __debug__:
        raise SystemExit("Run without Python's -O option to enable all checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orders", type=int, nargs="*", default=[1, 2, 3, *UPPER])
    args = parser.parse_args()
    if any(n < 1 for n in args.orders):
        parser.error("each n must be positive")
    ctx.prec = 120
    ctx.threads = 1
    for n in args.orders:
        coeffs = kernel_coefficients(n)
        loss = staircase_loss(n, coeffs)
        windows = sampled_interior_window(n)
        direct = sum(1 - value for value in windows) / n
        assert loss.overlaps(direct) and 0 < loss < fmpq(7, 2 * n)
        if n == 1:
            assert loss == 1 and direct == 1
        if n in UPPER:
            upper = fmpq(UPPER[n], 10**9)
            assert loss < upper and direct < upper
        print(f"n={n} cells={2*n} delta={loss} sampled-window check passed")
        if n in CAPACITY_LOWER:
            target = fmpq(CAPACITY_LOWER[n], 100000)
            check_capacity_bound(n, windows, target)
            print(f"n={n} aperture capacity certifies mu > {target}")


if __name__ == "__main__":
    main()

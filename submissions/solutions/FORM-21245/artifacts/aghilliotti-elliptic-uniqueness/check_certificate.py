#!/usr/bin/env python3
"""Check the angular Dirichlet counterexample certificate over Q(i).

Laurent dictionaries encode finite sums sum_k a[k] exp(i k theta).
The coefficient pairs are their exact real and imaginary parts.
"""

from collections import defaultdict
from fractions import Fraction as Q
from math import comb

ZERO = (Q(0), Q(0))
ONE = {0: (Q(1), Q(0))}


def complex_add(z, w):
    return z[0] + w[0], z[1] + w[1]


def complex_mul(z, w):
    return z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0]


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for k, z in polynomial.items():
            result[k] = complex_add(result.get(k, ZERO), z)
    return {k: z for k, z in result.items() if z != ZERO}


def scale(p, a):
    return {k: (a * z[0], a * z[1]) for k, z in p.items() if a != 0}


def multiply(p, q):
    result = {}
    for k, a in p.items():
        for j, b in q.items():
            result[k + j] = complex_add(result.get(k + j, ZERO), complex_mul(a, b))
    return {k: z for k, z in result.items() if z != ZERO}


def derivative(p):
    return {k: (-k * z[1], k * z[0]) for k, z in p.items() if k != 0}


def mean(p):
    dc = p.get(0, ZERO)
    assert dc[1] == 0
    return dc[0]


def antiderivative(p):
    assert mean(p) == 0
    return {k: (z[1] / k, -z[0] / k) for k, z in p.items() if k != 0}


def real_valued(p):
    return all(p.get(-k, ZERO) == (z[0], -z[1]) for k, z in p.items())


def pure_cos(k):
    return {k: (Q(1, 2), Q(0)), -k: (Q(1, 2), Q(0))}


def pure_sin(k):
    return {k: (Q(0), Q(-1, 2)), -k: (Q(0), Q(1, 2))}


def nonnegative_kernel(c_num, s_num, denominator, degree):
    """Exact expansion of (1 + c cos(2 theta) + s sin(2 theta))**degree."""
    assert c_num**2 + s_num**2 == denominator**2
    numerator = {0: (1, 0)}
    factors = {0: (2 * denominator, 0), 2: (c_num, -s_num), -2: (c_num, s_num)}
    for _ in range(degree):
        result = defaultdict(lambda: (0, 0))
        for k, z in numerator.items():
            for j, w in factors.items():
                result[k + j] = complex_add(result[k + j], complex_mul(z, w))
        numerator = result
    den = (2 * denominator) ** degree
    return {k: (Q(z[0], den), Q(z[1], den)) for k, z in numerator.items() if z != (0, 0)}


def check_transverse():
    """Verify the exact eigenfunction identity after clearing 8(3+s)."""
    phi = {(0, 0): 1, (2, 0): -1, (0, 2): -1}
    weight = {(0, 0): 2, (2, 0): -1, (0, 2): -1}
    divergence = defaultdict(int)
    for axis in (0, 1):
        for exponent, a in phi.items():
            if exponent[axis] == 0:
                continue
            for offset, b in weight.items():
                degree = [i + j for i, j in zip(exponent, offset)]
                degree[axis] -= 1
                c = a * b * exponent[axis] * degree[axis]
                if c != 0:
                    degree[axis] -= 1
                    divergence[tuple(degree)] += c
    assert dict(divergence) == {k: -8 * a for k, a in phi.items()}
    print("Exact transverse identity: div((2-s^2-t^2) grad(phi)) = -8 phi.")


def main():
    x, y = pure_cos(1), pure_sin(1)
    x2, y2, xy = multiply(x, x), multiply(y, y), multiply(x, y)
    assert add(x2, y2) == ONE

    w = add(y, scale(pure_cos(3), Q(1, 8)))
    assert pure_cos(3) == multiply(x, add(ONE, scale(y2, -4)))
    cases = (
        (x, w, add(scale(ONE, 16), scale(xy, -8)), scale(ONE, 16),
         (255, -32, 257, 256), Q(2380757, 1459814998)),
        (scale(w, -1), x, scale(ONE, Q(16, 3)),
         add(scale(ONE, Q(49, 12)), scale(y2, 5), scale(xy, -8)),
         (-35, -12, 37, 128), Q(94075, 4591626)),
    )
    for index, (z, target, h, c, kernel, expected_ratio) in enumerate(cases, 1):
        dz = derivative(z)
        assert add(z, scale(derivative(dz), -1)) == add(multiply(dz, h), multiply(target, c))
        if index == 1:
            assert c == scale(ONE, 16)
        else:
            x_minus_y = add(x, scale(y, -1))
            assert c == add(scale(ONE, Q(1, 12)), scale(y2, 5),
                            scale(multiply(x_minus_y, x_minus_y), 4))

        c_num, s_num, denominator, degree = kernel
        d, e = Q(c_num, denominator), Q(s_num, denominator)
        assert 1 + d > 0
        square_root_factor = add(scale(x, 1 + d), scale(y, e))
        assert add(ONE, scale(pure_cos(2), d), scale(pure_sin(2), e)) == scale(
            multiply(square_root_factor, square_root_factor), 1 / (1 + d)
        )
        f = nonnegative_kernel(c_num, s_num, denominator, degree)
        mean_f = mean(f)
        assert mean_f == Q(comb(2 * degree, degree), 2**degree) > 0
        pf = multiply(multiply(dz, target), f)
        assert mean(pf) / mean_f == expected_ratio > 0

        t = mean(h) / mean(pf)
        assert t > 0
        c_new = add(c, scale(multiply(multiply(dz, dz), f), t))
        h_new = add(h, scale(pf, -t))
        assert add(z, scale(derivative(dz), -1)) == add(multiply(dz, h_new), multiply(target, c_new))
        phi = antiderivative(h_new)
        assert derivative(phi) == h_new
        assert all(real_valued(p) for p in (z, target, f, c_new, h_new, phi))
        print(f"Case {index}: mean(PF)/mean(F) = {expected_ratio}, "
              f"verified real primitive with {len(phi)} nonzero coefficients.")

    print("Exact angular equations, positivity decompositions and periodic primitives pass.")
    check_transverse()


if __name__ == "__main__":
    main()

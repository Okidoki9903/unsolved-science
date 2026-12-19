"""Independent truncated formal-series check of the connected-antichain counts."""

from fractions import Fraction
from math import factorial, comb
import connected


def times(f, g):
    return [sum(f[j] * g[i - j] for j in range(i + 1)) for i in range(len(f))]


def check(d):
    n = len(d)
    x = [Fraction(v - 1, factorial(i)) for i, v in enumerate(d)]
    x[0] = Fraction(0)
    term = [Fraction(1)] + [Fraction(0)] * (n - 1)
    c = [Fraction(0)] * n
    for i in range(1, n):
        term = times(term, x)
        for j in range(i, n):
            c[j] += Fraction((-1) ** (i + 1), i) * term[j]
    c[1] -= 1
    total = times(c, [Fraction(1, factorial(i)) for i in range(n)])
    for col, expected in zip([c, total], connected.transform(d)):
        assert [v * factorial(j) for j, v in enumerate(col)] == expected
    return total[9] * factorial(9), sum(
        comb(10, k) * c[k] * factorial(k) for k in range(1, 10)
    )


d, steps = connected.inputs()
print(check(d))
for j in range(4):
    check([v + (i + j) ** 3 * steps.get(i, 0) for i, v in enumerate(d)])
print("Exact formal power series agree through n = 21 on all five inputs.")

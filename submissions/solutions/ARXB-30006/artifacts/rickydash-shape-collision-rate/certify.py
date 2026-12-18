"""Integer enclosure and induction certificates for unordered DTCS shape collisions."""

from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from hashlib import sha256
import json
from pathlib import Path

# Each stored integer represents a multiple of 1/Q. Only the display uses decimals.
Q = 10**18
EXACT_PREFIX = 32
LOW_RATE = Fraction(43175, 100000)
HIGH_RATE = Fraction(43176, 100000)
CUTOFF = 20000
REFERENCE_SHA256 = "df55bf2298dc8e0ac1adef9142b9a112e32c19819f35ad7f4c5c6f0706fc9cbf"


def ceil_div(a, b):
    return -(-a // b)


@cache
def harmonic(n):
    return sum((Fraction(1, i) for i in range(1, n + 1)), Fraction())


@cache
def moment(k, n):
    """Sum of the kth powers of the shape probabilities, from PR 2311's split law."""
    if n == 1:
        return Fraction(1)
    h = harmonic(n - 1)
    total = Fraction()
    for i in range(1, (n + 1) // 2):
        split = n / (h * i * (n - i))
        total += split**k * moment(k, i) * moment(k, n - i)
    if n % 2 == 0:
        m = n // 2
        twice_split = n / (h * m**2)
        correction = (1 - Fraction(2, 2**k)) * moment(2 * k, m)
        total += twice_split**k * (moment(k, m)**2 - correction) / 2
    return total


@cache
def shapes(n):
    """Enumerate unordered shapes directly by aggregating every ordered split."""
    if n == 1:
        return {(): Fraction(1)}
    distribution = {}
    for i in range(1, n):
        split = n / (2 * harmonic(n - 1) * i * (n - i))
        for left, a in shapes(i).items():
            for right, b in shapes(n - i).items():
                tree = tuple(sorted((left, right)))
                distribution[tree] = distribution.get(tree, 0) + split * a * b
    return distribution


def scaled_moment(k, n, r):
    return moment(k, n) / (n**k * r**(n * k // 2))


def units(x, upper):
    numerator = Q * x.numerator
    return ceil_div(numerator, x.denominator) if upper else numerator // x.denominator


def harmonic_grid(n, upper):
    out = [0]
    for i in range(1, n + 1):
        term = ceil_div(Q, i) if upper else Q // i
        out.append(out[-1] + term)
    return out


def off_center(values, n):
    return sum(values[i] * values[n - i] for i in range(1, (n + 1) // 2))


def enclose(r, nmax, upper, h_lower, h_upper):
    """One-sided bounds for x_n = S_2(n)/(n^2 r^n); the denominator rounds oppositely."""
    x = [0] + [units(scaled_moment(2, n, r), upper) for n in range(1, EXACT_PREFIX + 1)]
    y = [0] + [units(scaled_moment(4, n, r), not upper) for n in range(1, EXACT_PREFIX + 1)]
    h = h_lower if upper else h_upper
    if not upper:
        # Lower x needs upper y. Dropping the eighth-moment subtraction gives it.
        for n in range(EXACT_PREFIX + 1, nmax // 2 + 1):
            numerator = 2 * off_center(y, n)
            if n % 2 == 0:
                numerator += y[n // 2]**2
            y.append(ceil_div(numerator * Q**3, 2 * h_lower[n - 1]**4))
    for n in range(EXACT_PREFIX + 1, nmax + 1):
        numerator = 4 * off_center(x, n)
        if n % 2 == 0:
            m = n // 2
            # A missing lower fourth moment is replaced by zero. For a lower
            # enclosure use S_4(m) <= S_2(m)^2 as a second bound on the centre.
            y_bound = y[m] if m < len(y) else 0
            center = 2 * x[m]**2 - Q * y_bound
            numerator += center if upper else max(x[m]**2, center)
        denominator = 4 * h[n - 1]**2
        x.append(ceil_div(numerator * Q, denominator) if upper else numerator * Q // denominator)
    for n in range(EXACT_PREFIX + 1, EXACT_PREFIX + 13):
        exact = scaled_moment(2, n, r)
        bound = Fraction(x[n], Q)
        if upper:
            assert bound >= exact
        else:
            assert bound <= exact
    return x


def show(x):
    """Print a reproducible truncated decimal, always accompanied by the exact fraction."""
    v = x * 10**8
    u = v.numerator // v.denominator
    return {'fraction': str(x), 'decimal_floor': f'{u // 10**8}.{u % 10**8:08d}'}


def certify():
    for size in range(1, 14):
        distribution = shapes(size)
        assert sum(distribution.values()) == 1
        for k in (2, 4):
            assert sum(prob**k for prob in distribution.values()) == moment(k, size)
    n = CUTOFF
    hlo = harmonic_grid(n, False)
    hhi = harmonic_grid(n, True)
    up = enclose(HIGH_RATE, n, True, hlo, hhi)
    h = Fraction(hlo[n], Q)
    cap = Fraction(max(i * up[i] for i in range(1, n + 1)), Q)
    budget = Fraction(sum(up), Q)
    assert cap <= 2 * h and budget <= h**2

    lo = enclose(LOW_RATE, n - 1, False, hlo, hhi)
    offset = 2
    # t_i = 2 H_{i-1} + offset. Bound each shortfall in t_i - i*x_i from above.
    deficits = [max(0, 2 * hhi[i - 1] + offset * Q - i * lo[i]) for i in range(1, n)]
    cost = Fraction(sum(ceil_div(e, i) + ceil_div(e, n - i) for i, e in enumerate(deficits, 1)), Q)
    h_start = Fraction(hlo[n - 1], Q)
    t_start_upper = 2 * Fraction(hhi[n - 1], Q) + offset
    # 3 sum_{j>=1} 1/j^2 < 5, by the finite sum through j=5 and the integral tail.
    assert 3 * (sum(Fraction(1, k*k) for k in range(1, 6)) + Fraction(1, 5)) < 5
    slack = offset * h_start - 5 - cost - 2 * t_start_upper / n
    assert slack > 0
    return {
        'prefix_cutoff': n,
        'grid_denominator': Q,
        'exact_seed_through': EXACT_PREFIX,
        'lower_rate': str(LOW_RATE),
        'upper_rate': str(HIGH_RATE),
        'upper_cap': show(cap),
        'upper_cap_slack': show(2 * h - cap),
        'upper_sum_slack': show(h * h - budget),
        'lower_induction_slack': show(slack),
    }


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so that all certificate checks execute.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--reference', type=Path, help='Optional PR 2311 JSON containing small_exact')
    options = parser.parse_args()
    if options.reference:
        raw = options.reference.read_bytes()
        assert sha256(raw).hexdigest() == REFERENCE_SHA256
        data = json.loads(raw)
        assert [Fraction(v) for v in data['small_exact']] == [moment(2, n) for n in range(1, 14)]
    print(json.dumps(certify(), indent=2))

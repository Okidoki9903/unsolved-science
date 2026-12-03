"""Outward rational bounds for the two previously specified forecasts."""
from fractions import Fraction as Q
from functools import cache

from check import cat, harmonic
from unordered import mass_classes


GRID = 10**28


def outward(lower, upper):
    assert lower <= upper
    lo = (GRID * lower.numerator) // lower.denominator
    hi = -((-GRID * upper.numerator) // upper.denominator)
    return Q(lo, GRID), Q(hi, GRID)


def atan_reciprocal(q):
    x = Q(1, q)
    terms = 30
    partial = sum((-1)**i * x**(2*i+1) / (2*i+1) for i in range(terms))
    remainder_bound = x**(2*terms+1) / (2*terms+1)
    return partial, partial + remainder_bound


@cache
def zeta_two():
    a, b = atan_reciprocal(5)
    c, d = atan_reciprocal(239)
    return outward((16*a - 4*d)**2/6, (16*b - 4*c)**2/6)


@cache
def log_positive(x):
    assert x >= 1
    y = (x - 1) / (x + 1)
    terms = 45
    partial = 2*sum(y**(2*i+1) / (2*i+1) for i in range(terms))
    tail = 2*y**(2*terms+1) / ((2*terms+1)*(1-y*y))
    return outward(partial, partial + tail)


@cache
def exp_negative(x):
    assert x >= 0
    halvings = 0
    while x > 1:
        x /= 2
        halvings += 1
    term = value = Q(1)
    for i in range(1, 37):
        term *= -x/i
        value += term
    lower, upper = outward(value - term*x/37, value)
    for _ in range(halvings):
        lower, upper = outward(lower*lower, upper*upper)
    return lower, upper


def coverage_forecast(j, time):
    return poisson_product(mass_classes(j), time)


def poisson_product(classes, time):
    """Enclose a product over all labels using exact masses and multiplicities."""
    lower = upper = Q(1)
    for p, count in classes.items():
        low_factor = 1 - exp_negative(time[0]*p)[1]
        high_factor = 1 - exp_negative(time[1]*p)[0]
        while count:
            if count % 2:
                lower, upper = outward(lower*low_factor, upper*high_factor)
            count //= 2
            if count:
                low_factor, high_factor = outward(low_factor**2, high_factor**2)
    return lower, upper


def forecast_interval(convention, n, k):
    """Certify every threshold up to k, then the mass assigned to k+1."""
    zeta_lo, zeta_hi = zeta_two()
    log2_lo, log2_hi = log_positive(Q(2))
    for j in range(3, k+1):
        h = harmonic(j-1)
        scaled = n*h / (j*(j-1))
        t_lo, t_hi = scaled/zeta_hi, scaled/zeta_lo
        if convention == "ordered":
            orientations = 2**(j-2)
            q_lo = exp_negative(t_hi*cat(j))[0]
            q_hi = exp_negative(t_lo*cat(j))[1]
            cutoff = Q(1, orientations**2)
            if j == k:
                assert q_lo >= cutoff
                return (exp_negative(orientations*q_hi)[0],
                        exp_negative(orientations*q_lo)[1])
            assert q_hi < cutoff
        else:
            assert convention == "unordered"
            logh_lo, logh_hi = log_positive(h)
            ell_lo = 2 + 2*logh_lo/log2_hi
            ell_hi = 2 + 2*logh_hi/log2_lo
            gate = coverage_forecast(j, (t_lo/ell_hi, t_hi/ell_lo))
            if j == k:
                assert gate[1] <= Q(1, 2)
                return coverage_forecast(j, (t_lo, t_hi))
            assert gate[0] > Q(1, 2)
    raise ValueError("candidate size must be at least three")

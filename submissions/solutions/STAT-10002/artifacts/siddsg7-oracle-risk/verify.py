"""Check the oracle-risk identity, closed forms and rational maximum brackets."""
from fractions import Fraction as F
from itertools import product
import json
import math


DEGREE = 100


def coefficients(nu):
    yield F(1, nu + 1)
    moment = F(1)
    for k in range(1, DEGREE + 1):
        moment *= F(2 * k - 1, 2 * k + nu - 1)
        next_moment = moment * F(2 * k + 1, 2 * k + nu + 1)
        coefficient = (2 * k + 1) * next_moment - (2 * k - 1) * moment
        assert coefficient == moment * F((4 - 2 * nu) * k + nu + 2, 2 * k + nu + 1)
        assert abs(coefficient) <= 4 * k
        yield coefficient


def polynomial(coeffs, y):
    value = F(0)
    for coefficient in reversed(coeffs):
        value = value * y + coefficient
    return value


def tail(y, derivative=False):
    start = DEGREE + 1
    gap = 1 - y
    if derivative:
        power_sum = start**2 / gap + 2 * start * y / gap**2 + y * (1 + y) / gap**3
        return 4 * y**DEGREE * power_sum
    return 4 * y**start * (start / gap + y / gap**2)


def oracle_coordinate(t):
    return ((1 - t) / (1 + t)) ** 2


def n5_certificate():
    left = F("0.48264458538368679738")
    right = F("0.48264458538368679739")
    coeffs = list(coefficients(4))
    derivative = [k * c for k, c in enumerate(coeffs) if k]
    assert polynomial(derivative, left) > tail(left, derivative=True)
    assert polynomial(derivative, right) < -tail(right, derivative=True)

    lower_poly = F(1)
    upper_poly = F(1)
    for k, c in enumerate(coeffs):
        endpoints = (c * left**k, c * right**k)
        lower_poly += min(endpoints)
        upper_poly += max(endpoints)
    risk_lo = F("1.21809782606825132060")
    risk_hi = F("1.21809782606825132063")
    risk_tail = tail(right)
    assert risk_lo < lower_poly - risk_tail
    assert upper_poly + risk_tail < risk_hi

    t_lo = F("0.18013158792576784412")
    t_hi = F("0.18013158792576784415")
    assert oracle_coordinate(t_lo) > right
    assert oracle_coordinate(t_hi) < left
    return {
        "y_interval": ["0.48264458538368679738", "0.48264458538368679739"],
        "small_variance_ratio_interval": [
            "0.18013158792576784412", "0.18013158792576784415"
        ],
        "maximum_risk_ratio_interval": [
            "1.21809782606825132060", "1.21809782606825132063"
        ]
    }


def numerical_conditional_risk(nu, t):
    """Independent Simpson quadrature of the original conditional variance."""
    panels = 8192
    nodes = [math.pi * k / panels for k in range(panels + 1)]
    numerator = []
    denominator = []
    for k, theta in enumerate(nodes):
        simpson_weight = 1 if k in (0, panels) else 2 + 2 * (k % 2)
        density = simpson_weight * math.sin(theta)**(nu - 1)
        u = (1 + math.cos(theta)) / 2
        weight_1 = (1 - u) / (1 - u + t * u)
        conditional_ratio = (1 + t) * (t * weight_1**2 + (1 - weight_1)**2) / t
        numerator.append(density * conditional_ratio)
        denominator.append(density)
    return math.fsum(numerator) / math.fsum(denominator)


def main():
    identity_checks = 0
    for t, r in product((F(a, b) for a, b in product(range(1, 9), repeat=2)), repeat=2):
        weight = 1 / (1 + t * r)
        original = (1 + t) * (t * weight**2 + (1 - weight)**2) / t
        expected = 1 + t * ((r - 1) / (1 + t * r))**2
        assert expected == original
        assert expected == 1 + (1 / t) * ((1 / r - 1) / (1 + 1 / (t * r)))**2
        identity_checks += 1

    closed_forms = {
        1: lambda s: 1 / s - s / (1 + s),
        3: lambda s: s * (2 - s) / (1 + s)**2,
        5: lambda s: s**2 * (7 - 3 * s) / (3 * (1 + s)**3)
    }
    closed_form_checks = 0
    for nu, s in product(closed_forms, (F(k, 32) for k in range(16, 33))):
        y = 1 - s**2
        value = polynomial(list(coefficients(nu)), y)
        assert abs(closed_forms[nu](s) - value) <= tail(y)
        closed_form_checks += 1
    assert 1 + closed_forms[3](F(1, 2)) == F(4, 3)
    assert 1 + closed_forms[5](F(7, 8)) == F(2368, 2025)

    quadrature_checks = 0
    for nu, t in product(range(1, 15), (F(1, 9), F(1, 3), F(1), F(3), F(9))):
        y = oracle_coordinate(t)
        observed = numerical_conditional_risk(nu, float(t))
        prediction = 1 + polynomial(list(coefficients(nu)), y)
        assert abs(observed - float(prediction)) < 2e-10
        assert tail(y) < F(1, 10**15)
        quadrature_checks += 1

    print(json.dumps({
        "exact_conditional_risk_identity_checks": identity_checks,
        "exact_closed_form_series_checks": closed_form_checks,
        "independent_conditional_variance_quadratures": quadrature_checks,
        "n4_maximum_ratio": "4/3",
        "n5_maximum": n5_certificate(),
        "n6_maximum_ratio": "2368/2025",
        "rational_series_degree": DEGREE
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

"""Independent constructive checks for pairs and exact certificates for measured triples."""

from fractions import Fraction as F
from itertools import combinations
import math

from moments import weighted_moments
from traits import LOSS


def pair_witness(pair, lower, upper):
    """A Jensen bound and its endpoint chord give every feasible two-species mean."""
    a, b = sorted(pair, key=lambda c: c.k)
    assert a.k < b.k and lower < upper
    x = lambda r: r / (a.k + r)
    f = lambda t: a.k * t / (b.k + (a.k - b.k) * t)
    p, q = LOSS / a.mu, LOSS / b.mu
    low, high = x(lower), x(upper)
    if not low <= p <= high:
        return None
    top_weight = (p - low) / (high - low)
    chord = (1 - top_weight) * f(low) + top_weight * f(high)
    if not f(p) <= q <= chord:
        return None
    middle = a.k * p / (1 - p)
    mix = F(0) if chord == f(p) else (q - f(p)) / (chord - f(p))
    atoms = [
        (lower, mix * (1 - top_weight)),
        (middle, 1 - mix),
        (upper, mix * top_weight),
    ]
    if lower == 0:
        ratio = q / p
        peak = (ratio * b.k - a.k) / (1 - ratio)
        weight = p / x(peak)
        atoms = [(lower, 1 - weight), (peak, weight)]
    assert all(lower <= r <= upper and 0 <= w <= 1 for r, w in atoms)
    assert sum(w for _, w in atoms) == 1
    assert all(sum(w * c.growth(r) for r, w in atoms) == LOSS for c in pair)
    return [(r, w) for r, w in atoms if w]


def bisect_exact(poly, left, right):
    sl = poly(left)
    sr = poly(right)
    if sl == 0:
        return left, left
    if sr == 0:
        return right, right
    assert sl * sr < 0
    for _ in range(80):
        center = (left + right) / 2
        val = poly(center)
        if not val:
            return center, center
        if sl * val > 0:
            left, sl = center, val
        else:
            right = center
    return left, right


def bounds(z):
    # Fixed decimal outward rounding preserves the exact rational enclosure in JSON.
    scale = 10**15

    def fixed(integer):
        return f"{integer // scale}.{integer % scale:015d}"

    return [fixed(math.floor(z[0] * scale)), fixed(math.ceil(z[1] * scale))]


def orthogonal_nodes(moments, upper):
    m0, m1, m2, m3 = moments
    a = m0 * m2 - m1 * m1
    b = m1 * m2 - m0 * m3
    c = m1 * m3 - m2 * m2
    assert a > 0 and b * b > 4 * a * c
    q = lambda r: (a * r + b) * r + c
    mid = -b / (2 * a)
    assert 0 < mid < upper
    low = bisect_exact(q, F(0), mid)
    high = bisect_exact(q, mid, upper)
    return low, high, b / a, c / a


def triple_rule(curves, upper):
    """The extremal nodes are the roots of the monic degree-two orthogonal polynomial."""
    moments = weighted_moments(curves, [LOSS] * 3)
    low, high, linear, constant = orthogonal_nodes(moments, upper)
    g = curves[0].growth
    weight = lambda l, u: (LOSS - g(l)) / (g(u) - g(l))
    w_low, w_high = weight(low[1], high[1]), weight(low[0], high[0])
    assert 0 < w_low <= w_high < 1
    # The root intervals and the weight interval enclose the expectation of each curve.
    for curve in curves:
        g = curve.growth
        assert (1 - w_low) * g(low[0]) + w_low * g(high[0]) <= LOSS
        assert (1 - w_high) * g(low[1]) + w_high * g(high[1]) >= LOSS

    return dict(
        species=[c.name for c in curves],
        largest_possible_resource_floor=bounds(low),
        smallest_possible_resource_peak=bounds(high),
        time_fraction_at_peak=bounds((w_low, w_high)),
        root_polynomial_in_ascending_order=[str(constant), str(linear), "1"],
    )


def four_rule(curves, upper):
    """A zero-endpoint Gauss–Radau certificate for four measured strains."""
    m0, m1, m2, m3, m4 = weighted_moments(curves, [LOSS] * 4)
    s, t, b, c = orthogonal_nodes((m1, m2, m3, m4), upper)
    assert 0 < s[0] <= s[1] < m2 / m1 < t[0] <= t[1] <= upper
    denominator = (t[0] - s[1], t[1] - s[0])
    q = lambda x: math.prod(x + h.k for h in curves)
    # Positive quadrature weights for x dν, followed by multiplication by Q(x)/x.
    ps = (
        (t[0] * m1 - m2) / denominator[1] * q(s[0]) / s[1],
        (t[1] * m1 - m2) / denominator[0] * q(s[1]) / s[0],
    )
    pt = (
        (m2 - s[1] * m1) / denominator[1] * q(t[0]) / t[1],
        (m2 - s[0] * m1) / denominator[0] * q(t[1]) / t[0],
    )
    # q2(x)^2 / q2(0)^2 equals one at the origin and zero at both other nodes.
    p0 = (
        q(0)
        * (m4 + 2 * b * m3 + (b * b + 2 * c) * m2 + 2 * b * c * m1 + c * c * m0)
        / (c * c)
    )
    assert 0 < p0 < 1 and 0 < ps[0] <= ps[1] < 1 and 0 < pt[0] <= pt[1] < 1
    assert p0 + ps[0] + pt[0] <= 1 <= p0 + ps[1] + pt[1]
    for curve in curves:
        assert ps[0] * curve.growth(s[0]) + pt[0] * curve.growth(t[0]) <= LOSS
        assert ps[1] * curve.growth(s[1]) + pt[1] * curve.growth(t[1]) >= LOSS
    return dict(
        strains=[h.name for h in curves],
        positive_resource_levels=[bounds(s), bounds(t)],
        probabilities_at_zero_low_high=[bounds((p0, p0)), bounds(ps), bounds(pt)],
        root_polynomial_in_ascending_order=[str(c), str(b), "1"],
    )


def sharp_gap(a, b, c):
    """Exact relative minimax mismatch via a tangency of a mixture-growth ratio."""
    r = (b.mu * a.k - a.mu * b.k) / (a.mu - b.mu)
    derivative = lambda h: (h.mu / c.mu) * (h.k - c.k) / (h.k + r) ** 2
    w = derivative(b) / (derivative(b) - derivative(a))
    ratio = a.growth(r) / c.growth(r)
    assert a.growth(r) == b.growth(r) and 0 < w < 1 and ratio > 1 and r > 0
    # Clear the two positive pole factors from mixture/target - ratio.
    first = w * a.mu / c.mu
    second = (1 - w) * b.mu / c.mu
    A = first + second - ratio
    B = first * (c.k + b.k) + second * (c.k + a.k) - ratio * (a.k + b.k)
    C = first * c.k * b.k + second * c.k * a.k - ratio * a.k * b.k
    assert A > 0 and B == -2 * A * r and C == A * r * r
    eps = (ratio - 1) / (ratio + 1)
    mass = 2 * LOSS / (a.growth(r) + c.growth(r))
    assert 0 < mass < 1 and all(mass * x.growth(r) == LOSS * (1 + eps) for x in (a, b))
    assert mass * c.growth(r) == LOSS * (1 - eps)
    adjusted_mass = LOSS / ((1 + eps) * c.growth(r))
    assert 0 < adjusted_mass < 1 and (1 - eps) * a.growth(r) == (1 + eps) * c.growth(r)
    values = dict(
        positive_resource=r,
        first_species_weight=w,
        growth_ratio=ratio,
        square_coefficient=A,
        relative_minimax_error=eps,
        absolute_minimax_error_per_day=eps * LOSS,
        time_at_positive_resource=mass,
        time_at_positive_resource_after_scaling=adjusted_mass,
    )
    return dict(
        species=[a.name, b.name, c.name],
        exact={k: str(v) for k, v in values.items()},
        approximate={k: float(v) for k, v in values.items()},
    )


def independent_subset_check(group, established_pairs, triples, lower, upper):
    if any(not c.growth(lower) <= LOSS <= c.growth(upper) for c in group):
        return False
    if any(frozenset(g) not in established_pairs for g in combinations(group, 2)):
        return False
    if len(group) >= 3:
        for g in combinations(group, 3):
            if frozenset(g) not in triples:
                return False
    if len(group) > 3:
        # For these measured fits every group of four includes a certified incompatible subgroup.
        raise ValueError("A higher-order group needs its own constructive verification")
    return True

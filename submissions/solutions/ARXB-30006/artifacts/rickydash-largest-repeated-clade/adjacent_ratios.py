"""Certify adjacent shape-collision ratios and the fluctuation window of the largest repeat."""

import json
from fractions import Fraction as F
from pathlib import Path

from check_windows import unordered_moment
from finite_tail import outward
from occupation_poisson import ShapePowers, ceil_fraction, floor_fraction, host_free_weights, strict_cdf
from sibling_expansion import tv


M, N = 1024, 2048
GRID = 2 ** 180
CASES = (
    ("ordered", F("0.27444"), F("0.27500"), F("0.27467"), F("0.27470")),
    ("unordered", F("0.43138"), F("0.43225"), F("0.43175"), F("0.43176")),
)


def scaled_collision_prefix(unordered, r):
    """Enclose w_n = S_n/(n^2 r^n) on an integer grid."""
    low = [0, floor_fraction(GRID / r)]
    high = [0, ceil_fraction(GRID / r)]
    harmonic = F(0)
    for n in range(2, N + 1):
        harmonic += F(1, n - 1)
        unequal = range(1, (n + 1) // 2)
        a = 2 * sum(low[i] * low[n-i] for i in unequal)
        b = 2 * sum(high[i] * high[n-i] for i in unequal)
        if n % 2 == 0:
            k = n // 2
            a += low[k] ** 2
            b += high[k] ** 2
            if unordered:
                if k <= 64:
                    defect = GRID ** 2 * unordered_moment(k, 4) / (2 * k ** 4 * r ** n)
                    a -= ceil_fraction(defect)
                    b -= floor_fraction(defect)
                else:
                    # M_k < 9 k (0.49)^k implies S_{k,4} <= M_k^2 S_{k,2}.
                    assert F("0.49") ** 2 < F(3, 5) * r
                    upper = F(81, 2) * F(3, 5) ** k * high[k] * GRID
                    a -= ceil_fraction(upper)
        scale = F(2 if unordered else 1, 4 * GRID) / harmonic ** 2
        low.append(floor_fraction(a * scale))
        high.append(ceil_fraction(b * scale))
        assert 0 < low[-1] <= high[-1]
    return low, high, harmonic


def interval(a, b):
    return [outward(a, 10, False), outward(b, 10, True)]


def prefix_checks(unordered, r, t):
    low, high, harmonic = scaled_collision_prefix(unordered, r)
    lower_ratios = [r * low[i+1] / high[i] for i in range(M, N)]
    upper_ratios = [r * high[i+1] / low[i] for i in range(M, N)]
    scale = [F(i, i-2) for i in range(M, N)]
    largest_lo = max(x * y for x, y in zip(lower_ratios, scale))
    largest_hi = max(x * y for x, y in zip(upper_ratios, scale))
    assert min(lower_ratios) >= r and largest_hi <= t
    assert F(low[M], GRID) >= F(1, 100) and harmonic >= 8
    # Weighted deficits. The i+1 term in each identity absorbs the ratio R_i.
    d = sum(max(0, i * (high[i] - low[i+1])) for i in range(1, M))
    e = sum(max(0, (2-i) * (high[i] if i <= 2 else low[i]) + i * r / t * high[i+1])
            for i in range(1, M))
    factor = F(2 if unordered else 1, 2 * GRID) / harmonic ** 2
    assert d * factor < F(3, 5) and e * factor < 1
    return {
        "min_R_on_prefix": interval(min(lower_ratios), min(upper_ratios)),
        "max_iR_over_i_minus_2_on_prefix": interval(largest_lo, largest_hi),
        "scaled_collision_at_1024": interval(F(low[M], GRID), F(high[M], GRID)),
        "lower_and_upper_deficit_budget_ceils": [
            outward(d * factor, 8, True), outward(e * factor, 8, True)],
    }


def lattice_minimum(r):
    """F(log(1/r)/(1-r)) by a positive log series and the exponential enclosure."""
    x = (1-r) / (1+r)
    count = 76
    partial = sum(2 * x ** (2*k+1) / (2*k+1) for k in range(count))
    tail = 2 * x ** (2*count+1) / ((2*count+1) * (1-x*x))
    zlo, zhi = partial / (1-r), (partial+tail) / (1-r)
    a, b = strict_cdf(1, (zlo, zhi))
    return zlo * a, zhi * b


def gumbel_bounds(r, t, rho_low, rho_high):
    # log x <= x-1, max y exp(-y) < 3/8, max y^2 exp(-y) < 11/20.
    delta = max(rho_high / r, t / rho_low) - 1
    terms = []
    for h in range(1, 9):
        terms.extend([h * min(F(3, 8), t ** h / r),
                      h * min(F(3, 8), F(11, 20) * t ** h)])
    start = 9
    tail = t ** start * (start - (start - 1) * t) / (1 - t) ** 2
    scale = 1 / r + F(11, 20)
    total = delta * (sum(terms) + scale * tail)
    maximum = delta * max(max(terms), scale * tail)
    return {"cdf_limsup_upper": outward(maximum, 7, True),
            "tv_limsup_upper": outward(total, 7, True)}


def finite_comparison(case, weights, q):
    n, thresholds = case["leaves"], case["thresholds"]
    center = next(m for m in thresholds
                  if n*n*weights[m][0] >= 1 >= n*n*weights[m+1][1])
    xl, xh = (n*n*v for v in weights[center])
    actual = [(F(0), F(0))] * 2 + [tuple(map(F, pair)) for pair in case["probability_below"]]
    actual += [(F(1), F(1))] * 2
    model = [(F(0), F(0))]
    for j in range(1, thresholds[-1] + 2):
        factor = q ** (j-center)
        model.append(strict_cdf(1, (xl*factor, xh*factor)))
    model.append((F(1), F(1)))
    # Each of the two outside tails contains only model mass.
    assert len(model) == len(actual)
    lower, upper = tv(actual, model)
    return {"leaves": n, "center": center, "phase": interval(xl, xh),
            "true_tv_to_midpoint_gumbel": interval(lower, upper)}


def coverage_windows(t):
    rows = []
    for level in (F("0.95"), F("0.99")):
        for width in range(1, 24):
            candidates = []
            for left in range(width):
                right = width - left - 1
                a, b = t**right, t**(-left)
                prob = strict_cdf(1, (a,a))[0] - strict_cdf(1, (b,b))[1]
                candidates.append((prob, left, right))
            bound, left, right = max(candidates)
            if bound > level:
                rows.append({"level": str(level), "inclusive_offsets": [-left, right],
                             "liminf_coverage_lower": outward(bound, 8, False)})
                break
        else:
            raise ArithmeticError("no window met the requested coverage")
    return rows


def report():
    assert 4050 * F(3, 5) ** M * 100 * (2*M+1) ** 2 < 1
    assert F(3, 5) * F(2*M+3, 2*M+1) ** 2 < 1
    root = Path(__file__).parent
    sibling = json.loads((root / "sibling-expansion.json").read_text())
    finite = json.loads((root / "finite-maximum.json").read_text())["cases"]
    rows = []
    for order, r, t, rho_lo, rho_hi in CASES:
        assert r < rho_lo < rho_hi < t < F(1, 2)
        item = next(row for row in sibling["cases"] if row["order"] == order)
        k_low, k_high = map(F, item["coefficients"][0]["kappa"])
        lower, _ = lattice_minimum(r)
        _, upper = lattice_minimum(rho_hi)
        weights = host_free_weights(22, order == "unordered", ShapePowers(85))
        rows.append({
            "order": order, "r": str(r), "t": str(t),
            "rho_bracket": [str(rho_lo), str(rho_hi)],
            **prefix_checks(order == "unordered", r, t),
            "normalized_all_pair_tv_liminf": interval(k_low * lower, k_high * upper),
            "discrete_gumbel": gumbel_bounds(r, t, rho_lo, rho_hi),
            "uniform_windows": coverage_windows(t),
            "finite_comparisons": [finite_comparison(case, weights, (rho_lo+rho_hi)/2)
                                   for case in finite if case["order"] == order],
        })
    return {"first_induction_size": N, "first_ratio_bound": M, "cases": rows}


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))

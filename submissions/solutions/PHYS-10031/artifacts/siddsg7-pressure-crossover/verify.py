#!/usr/bin/env python3
"""Recompute the J-PARC crossover and preliminary midpoint diagnostics."""

import itertools
import json
import math
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUTS = json.loads((HERE / "inputs.json").read_text())
CELLS = INPUTS["paper"]["cells"]
VALUES = [F(cell["lifetime_s"]) for cell in CELLS]
VARIANCES = [F(cell["stat_s"]) ** 2 for cell in CELLS]
CONTRASTS = {
    "old_drop_100_to_50": (-1, 0, 1, 0),
    "new_drop_100_to_50": (0, -1, 0, 1),
    "at_100_new_minus_old": (-1, 1, 0, 0),
    "at_50_new_minus_old": (0, 0, -1, 1),
    "pressure_by_chopper": (1, -1, -1, 1),
}


def dot(coefficients, values):
    return sum(c * x for c, x in zip(coefficients, values, strict=True))


def interval(coefficients, bounds):
    products = [sorted(c * end for end in edges) for c, edges in zip(coefficients, bounds, strict=True)]
    return tuple(map(sum, zip(*products, strict=True)))


def nearest_zero(bounds):
    low, high = bounds
    return max(F(0), low, -high)


def fraction_fields(value):
    return {"exact": str(value), "decimal": float(value)}


def weighted_fit(values, variances):
    weights = [1 / v for v in variances]
    mean = dot(weights, values) / sum(weights)
    return mean, sum(w * (y - mean) ** 2 for w, y in zip(weights, values, strict=True))


def paper_results():
    settings = {
        "point": [(F(0), F(0)) for _ in CELLS],
        "cut_box": [tuple(map(F, cell["cut_s"])) for cell in CELLS],
        "cut_and_other_box": [
            tuple(F(a) + F(b) for a, b in zip(cell["cut_s"], cell["other_s"], strict=True))
            for cell in CELLS
        ],
    }
    rows = {}
    claims_checked = 0
    for name, coefficients in CONTRASTS.items():
        assert sum(coefficients) == 0
        observed = dot(coefficients, VALUES)
        variance = dot([c * c for c in coefficients], VARIANCES)
        intervals = {}
        for label, offsets in settings.items():
            bounds = [(v + a, v + b) for v, (a, b) in zip(VALUES, offsets, strict=True)]
            predicted = interval(coefficients, bounds)
            corners = [dot(coefficients, candidate) for candidate in itertools.product(*bounds)]
            assert predicted == (min(corners), max(corners))
            claims_checked += len(corners)
            intervals[label] = [float(end) for end in predicted]
        rows[name] = {
            "observed_s": fraction_fields(observed),
            "statistical_se_s": math.sqrt(variance),
            "statistical_z": float(observed) / math.sqrt(variance),
            "shifted_central_estimate_intervals_s": intervals,
        }

    # Pressure-only predictions have a separate free mean at each pressure.
    # The two pair residuals use disjoint statistical measurements.
    # This bound holds even for a nonlinear pressure correction at the two sampled pressures.
    pressure_bounds = {}
    for label, offsets in settings.items():
        bounds = [(v + a, v + b) for v, (a, b) in zip(VALUES, offsets, strict=True)]
        costs = []
        for i, j in [(0, 1), (2, 3)]:
            gap = nearest_zero((bounds[j][0] - bounds[i][1], bounds[j][1] - bounds[i][0]))
            costs.append(gap**2 / (VARIANCES[i] + VARIANCES[j]))
        pressure_bounds[label] = fraction_fields(sum(costs))

    constant_mean, constant_chi_square = weighted_fit(VALUES, VARIANCES)
    chopper_chi_square = sum(
        weighted_fit([VALUES[i], VALUES[j]], [VARIANCES[i], VARIANCES[j]])[1]
        for i, j in [(0, 2), (1, 3)]
    )
    pressure_chi_square = F(pressure_bounds["point"]["exact"])
    pair_chi_square = sum(
        weighted_fit(VALUES[i:i + 2], VARIANCES[i:i + 2])[1] for i in (0, 2)
    )
    assert pressure_chi_square == pair_chi_square
    claims_checked += 1

    interaction = CONTRASTS["pressure_by_chopper"]
    interaction_value = dot(interaction, VALUES)
    additive_chi_square = interaction_value**2 / sum(VARIANCES)
    additive_projection = [
        y - interaction_value * c * v / sum(VARIANCES)
        for y, c, v in zip(VALUES, interaction, VARIANCES, strict=True)
    ]
    assert dot(interaction, additive_projection) == 0
    assert sum(
        (y - fitted) ** 2 / v
        for y, fitted, v in zip(VALUES, additive_projection, VARIANCES, strict=True)
    ) == additive_chi_square
    claims_checked += 2

    # A sensitivity calculation with symmetric independent cut uncertainties.
    with_cut = [
        v + ((F(cell["cut_s"][1]) - F(cell["cut_s"][0])) / 2) ** 2
        for v, cell in zip(VARIANCES, CELLS, strict=True)
    ]
    chi_square_with_cut = interaction_value**2 / sum(with_cut)
    # Window for arbitrary common multiplicative pressure correction at 50 kPa.
    most_flexible = settings["cut_and_other_box"]
    min_new = VALUES[3] + most_flexible[3][0]
    max_old = VALUES[2] + most_flexible[2][1]

    crossover_ratio = VALUES[0] * VALUES[3] / (VALUES[1] * VALUES[2])
    assert crossover_ratio == (VALUES[3] / VALUES[1]) / (VALUES[2] / VALUES[0])
    claims_checked += 1

    return {
        "contrasts": rows,
        "multiplicative_crossover_ratio": fraction_fields(crossover_ratio),
        "fits_statistic_only": {
            "constant_value_s": float(constant_mean),
            "constant_chi_square_df3": fraction_fields(constant_chi_square),
            "pressure_only_chi_square_df2": fraction_fields(pressure_chi_square),
            "pressure_only_nominal_p": math.exp(-float(pressure_chi_square) / 2),
            "chopper_only_chi_square_df2": fraction_fields(chopper_chi_square),
            "additive_chi_square_df1": fraction_fields(additive_chi_square),
            "additive_nominal_p": math.erfc(math.sqrt(additive_chi_square / 2)),
            "additive_with_symmetrized_cut_chi_square_df1": fraction_fields(chi_square_with_cut),
            "additive_with_symmetrized_cut_nominal_p": math.erfc(math.sqrt(chi_square_with_cut / 2)),
        },
        "pressure_only_profiled_chi_square_minimum": pressure_bounds,
        "at_50_minimum_new_over_old_ratio_after_both_boxes": fraction_fields(min_new / max_old),
        "checks": claims_checked,
    }


def preliminary_results():
    digitizations = []
    for scan in INPUTS["preliminary"]["readings"]:
        top, bottom = (F(scan[name]) for name in ("y_at_1_030", "y_at_0_985"))
        scale = F("0.045") / (bottom - top)
        rows = {}
        for name, symbol, bar in zip(
            INPUTS["preliminary"]["order"], scan["symbol_bounds_y"], scan["bars_y"], strict=True
        ):
            center = F(sum(symbol), 2)
            observed = F("1.030") - (center - top) * scale
            rows[name] = {
                "ratio": float(observed),
                "down": float((bar[1] - center) * scale),
                "up": float((center - bar[0]) * scale),
            }

        def contrast(coefficients):
            observed = sum(c * rows[name]["ratio"] for name, c in coefficients.items())
            diagnostic_se = math.sqrt(sum(
                (c * (rows[name]["up"] + rows[name]["down"]) / 2) ** 2
                for name, c in coefficients.items()
            ))
            # Allow two pixels of reading error per point after scaling to 130 dpi.
            reading_halfwidth = sum(abs(c) for c in coefficients.values()) / 5500
            return {
                "normalized_difference": observed,
                "assumed_independent_symmetric_bar_se": diagnostic_se,
                "diagnostic_ratio_to_se": observed / diagnostic_se,
                "reading_halfwidth": reading_halfwidth,
            }

        digitizations.append(
            {
                "dpi": scan["dpi"],
                "points": rows,
                "75_minus_linear_midpoint": contrast({"75-new": 1, "50-new": -.5, "100-new": -.5}),
                "75_minus_higher_endpoint": contrast({"75-new": 1, "50-new": -1}),
                "50_minus_100_new": contrast({"50-new": 1, "100-new": -1}),
            }
        )
    maxima = {}
    for field in ("ratio", "up", "down"):
        maxima[field] = max(
            abs(digitizations[0]["points"][name][field] - digitizations[1]["points"][name][field])
            for name in INPUTS["preliminary"]["order"]
        )
    assert max(maxima.values()) < .0002
    assert sum(row["fills"] for row in CELLS) == 49
    assert sum(row["cycles"] for row in CELLS) == 8104
    return {"renderings": digitizations, "max_cross_render_disagreement": maxima, "checks": 3}


if __name__ == "__main__":
    print(json.dumps({"paper": paper_results(), "preliminary": preliminary_results()}, indent=2))

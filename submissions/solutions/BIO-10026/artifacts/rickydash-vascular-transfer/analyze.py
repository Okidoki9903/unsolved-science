"""Quantify a transferred vascular response and verify a reciprocal electrical counterexample."""

import argparse
from fractions import Fraction
from itertools import product
import json
import math
from pathlib import Path

import numpy as np
from scipy.stats import t


def coronary(record):
    control, depletion = (
        record[k] for k in ("control_column", "peroxide_removing_column")
    )
    effect = control["mean"] - depletion["mean"]
    n = record["n"]
    unit = 10 ** (-record["reported_decimal_places"])
    critical = float(t.ppf(0.975, n - 1))
    max_error = control["sem"] + depletion["sem"]
    interval = [effect - critical * max_error, effect + critical * max_error]
    rounded = [
        effect - unit - critical * (max_error + unit),
        effect + unit + critical * (max_error + unit),
    ]
    # For paired measurements the variance of the difference decreases linearly with correlation.
    rhos = np.linspace(-1, 1, 2001)
    sem = np.sqrt(
        control["sem"] ** 2
        + depletion["sem"] ** 2
        - 2 * rhos * control["sem"] * depletion["sem"]
    )
    assert np.isclose(sem.max(), max_error) and np.isclose(
        sem.min(), abs(control["sem"] - depletion["sem"])
    )
    assert min(effect - critical * sem) >= interval[0] - 1e-12
    assert max(effect + critical * sem) <= interval[1] + 1e-12
    # Verify bounds against all displayed-rounding corners and correlation endpoints.
    lower, upper = [], []
    for dm, dt, ds, du, rho in product(
        (-0.5, 0.5), (-0.5, 0.5), (-0.5, 0.5), (-0.5, 0.5), (-1, 1)
    ):
        diff = effect + (dm - dt) * unit
        c = control["sem"] + ds * unit
        q = depletion["sem"] + du * unit
        se = math.sqrt(max(0, c * c + q * q - 2 * rho * c * q))
        lower.append(diff - critical * se)
        upper.append(diff + critical * se)
    np.testing.assert_allclose([min(lower), max(upper)], rounded, atol=1e-12)
    return {
        "dilation_drop_percentage_points": effect,
        "proportional_reduction_of_group_means": effect / control["mean"],
        "residual_fraction_of_control_mean": depletion["mean"] / control["mean"],
        "critical_t_95_df3": critical,
        "max_paired_SEM_if_n_independent_pairs": max_error,
        "union_95_paired_t_intervals_over_all_correlations": interval,
        "union_after_display_rounding": rounded,
        "unknown_patient_clustering": "Not estimable from the reported group summaries.",
    }


def electrical(record):
    observed = record["localized_electrical_input"]
    a = Fraction(str(observed["endothelium_to_muscle"]["mean"]))
    b = Fraction(str(observed["muscle_to_endothelium"]["mean"]))
    # A pair of effective compartments, each leaking to ground and joined by a reciprocal conductance.
    # Use an arbitrary positive unit for junction conductance. The data contain only voltage ratios.
    junction = Fraction(1)
    leak_e = junction * (1 / b - 1)
    leak_m = junction * (1 / a - 1)
    det = (leak_e + junction) * (leak_m + junction) - junction**2
    zee = (leak_m + junction) / det
    zmm = (leak_e + junction) / det
    zcross = junction / det
    assert zcross / zee == a and zcross / zmm == b
    assert zmm / zee == a / b
    for scale in (Fraction(1, 100), Fraction(1), Fraction(2), Fraction(100)):
        y = np.array(
            [
                [float(scale * (leak_e + junction)), float(-scale * junction)],
                [float(-scale * junction), float(scale * (leak_m + junction))],
            ]
        )
        z = np.linalg.solve(y, np.eye(2))
        np.testing.assert_allclose(z[0, 1], z[1, 0], rtol=1e-12)
        np.testing.assert_allclose(
            [z[1, 0] / z[0, 0], z[0, 1] / z[1, 1]], [float(a), float(b)], rtol=1e-12
        )
    # An independent measurement in the source article can challenge the single-pair interpretation.
    # Resistances and voltage fractions are different group means from different sets of recordings.
    measured = record["input_resistances"]
    re = Fraction(str(measured["endothelium"]["mean"]))
    rm = Fraction(str(measured["muscle"]["mean"]))
    cross_from_e = a * re
    cross_from_m = b * rm
    assert cross_from_m / cross_from_e == (rm / re) / (a / b)
    return {
        "normalized_voltage_ratio_E_to_M": float(a),
        "normalized_voltage_ratio_M_to_E": float(b),
        "directional_ratio_point_estimate": float(a / b),
        "independent_table1_point_mean_check": {
            "observed_muscle_over_endothelial_input_resistance": float(rm / re),
            "implied_cross_impedance_from_E_input_megaohm": float(cross_from_e),
            "implied_cross_impedance_from_M_input_megaohm": float(cross_from_m),
            "ratio_of_implied_cross_impedances": float(cross_from_m / cross_from_e),
        },
        "reciprocal_example": {
            "junction_conductance": str(junction),
            "endothelial_leak_conductance": str(leak_e),
            "muscle_leak_conductance": str(leak_m),
            "cross_impedance_both_directions": str(zcross),
            "driving_point_impedance_E": str(zee),
            "driving_point_impedance_M": str(zmm),
            "driving_point_impedance_M_over_E": str(zmm / zee),
        },
    }


def main(out):
    records = json.loads(Path(__file__).with_name("observations.json").read_text())
    results = {
        "human_coronary": coronary(records["human_coronary"]),
        "guinea_pig_mesenteric": electrical(records["guinea_pig_mesenteric"]),
    }
    out.mkdir(parents=True, exist_ok=True)
    (out / "results.json").write_text(
        json.dumps(results, indent=2, allow_nan=False) + "\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    main(parser.parse_args().out)

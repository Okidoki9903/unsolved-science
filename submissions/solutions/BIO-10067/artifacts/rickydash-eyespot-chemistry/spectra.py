"""Compare calibrated linearly interpolated spectra with energy-weighted convex mixtures."""

from itertools import combinations
import numpy as np

TARGET = "CKGM F 6426"
VERTEBRATES = ("FOBU17591", "NHMD 199838", "Petromyzon marinus")
CEPHALOPODS = ("NHMUK PICC651A", "Loligo vulgaris RPL", "Loligo vulgaris sclera")


def block(name):
    return "Loligo" if name.startswith("Loligo") else name


def reference_profiles(energy, signals, shifts, targets, low, high, shift_target=0):
    grid = {
        k: energy + shifts[k] + (shift_target if i == 0 else 0)
        for i, k in enumerate(targets)
    }
    knots = np.unique(
        np.concatenate(
            ([low, high], *[g[(g > low) & (g < high)] for g in grid.values()])
        )
    )
    assert all(low > g[0] and high < g[-1] for g in grid.values())
    delta = np.diff(knots)
    # Two-node Gauss quadrature is exact for a product of two linear segments.
    fractions = 0.5 + np.array([-1, 1]) / (2 * np.sqrt(3))
    x = (knots[:-1, None] + delta[:, None] * fractions).ravel()
    w = np.repeat(np.sqrt(delta / (2 * (high - low))), 2)
    return np.array([np.interp(x, grid[k], signals[k]) * w for k in targets])


def closest(profiles):
    target, refs = profiles[0], profiles[1:]
    best = None
    for size in range(1, len(refs) + 1):
        for idx in combinations(range(len(refs)), size):
            active = refs[list(idx)]
            if len(active) == 1:
                w = np.ones(1)
            else:
                basis = (active[:-1] - active[-1]).T
                coefficients = np.linalg.lstsq(basis, target - active[-1], rcond=None)[
                    0
                ]
                w = np.r_[coefficients, 1 - coefficients.sum()]
            if np.min(w) < -1e-9:
                continue
            w = np.maximum(0, w)
            w /= w.sum()
            model = w @ active
            dist = float(np.linalg.norm(model - target))
            if best is None or dist < best[0]:
                weights = np.zeros(len(refs))
                weights[list(idx)] = w
                best = (dist, weights, model)
    distance, w, model = best
    # Projection optimality on the entire convex hull verifies the active-set search.
    assert np.min((refs - model) @ (model - target)) >= -1e-9
    return distance, w


def comparison(energy, signals, shifts, target, refs, low, high, delta=0):
    profiles = reference_profiles(
        energy, signals, shifts, (target, *refs), low, high, delta
    )
    rms, w = closest(profiles)
    return {"rms": rms, "weights": dict(zip(refs, map(float, w), strict=True))}


def analyze(energy, signals, shifts, arrow):
    windows = {
        "near_edge_8970_9010": (8970.0, 9010.0),
        "all_reported_lower_features": (8976.73, 8990.2),
        "above_reported_feature": (8990.2, 9010.0),
        "post_edge": (9010.0, 9040.0),
        "drawn_arrow_width": (arrow["left_eV"], arrow["right_eV"]),
        "text_feature": (8987.8, 8990.2),
    }
    reports = {}
    crossvalidation = []
    for name, (low, high) in windows.items():

        def fit(k, refs, delta=0):
            return comparison(energy, signals, shifts, k, refs, low, high, delta)

        targets = {
            "vertebrate": fit(TARGET, VERTEBRATES),
            "cephalopod": fit(TARGET, CEPHALOPODS),
            "cephalopod_without_nonmelanized_sclera": fit(TARGET, CEPHALOPODS[:-1]),
        }
        # Use the same calibrated interval in all comparisons; perturb only the fossil.
        sensitivity = [
            (
                float(delta),
                fit(TARGET, VERTEBRATES, delta)["rms"],
                fit(TARGET, CEPHALOPODS, delta)["rms"],
            )
            for delta in np.linspace(-1, 1, 41)
        ]
        margins = [c - v for _, v, c in sensitivity]
        reports[name] = dict(
            interval_eV=[low, high],
            target=targets,
            target_shift_grid_count=len(margins),
            calibration_perturbation_grid_eV=[-1, 1, 0.05],
            cephalopod_minus_vertebrate_rms_min=min(margins),
            cephalopod_minus_vertebrate_rms_max=max(margins),
        )
        for true_class, group in (
            ("vertebrate", VERTEBRATES),
            ("cephalopod", CEPHALOPODS),
        ):
            for k in group:
                vals = {
                    label: fit(k, tuple(x for x in ref if block(x) != block(k)))["rms"]
                    for label, ref in (
                        ("vertebrate", VERTEBRATES),
                        ("cephalopod", CEPHALOPODS),
                    )
                }
                closest_group = min(vals, key=vals.get)
                crossvalidation.append(
                    dict(
                        window=name,
                        held_out_taxon_block=block(k),
                        spectrum=k,
                        published_comparison_group=true_class,
                        closer_group=closest_group,
                        correct=int(closest_group == true_class),
                        vertebrate_rms=vals["vertebrate"],
                        cephalopod_rms=vals["cephalopod"],
                    )
                )
    return reports, crossvalidation

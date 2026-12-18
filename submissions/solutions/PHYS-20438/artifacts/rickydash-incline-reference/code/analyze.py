#!/usr/bin/env python3
"""Fixed reference-prediction benchmark in original normal-gait kinematics."""

from __future__ import annotations
import argparse, csv, hashlib, itertools, json, platform, time
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
METHODS = [
    "level_speed_matched",
    "condition_matched",
    "incline_linear",
    "opposite_slope_control",
    "incline_linear_thin",
    "condition_matched_thin",
]
TARGET_INDICES = [0, 1, 3, 4]
JOINTS = ["ankle", "knee"]
BOOTSTRAP_SEED = 20261202
BOOTSTRAP_DRAWS = 20000


def neighbors_and_weights(target, inclines):
    others = [i for i in range(len(inclines)) if i != target]
    nearest = sorted(others, key=lambda i: (abs(inclines[i] - inclines[target]), i))[:2]
    a, b = sorted(nearest, key=lambda i: inclines[i])
    x = inclines[target]
    weights = np.array(
        [
            (inclines[b] - x) / (inclines[b] - inclines[a]),
            (x - inclines[a]) / (inclines[b] - inclines[a]),
        ]
    )
    return [a, b], weights


def mean_reference(angles, train, speed, incline, selection):
    # Each participant contributes equally; no pooled-stride weighting by availability.
    participant_means = angles[train, speed, incline][:, selection].mean(axis=1)
    return participant_means.mean(axis=0)


def holm(pvalues):
    keys = sorted(pvalues, key=pvalues.get)
    adjusted = {}
    running = 0.0
    for rank, key in enumerate(keys):
        running = max(running, (len(keys) - rank) * pvalues[key])
        adjusted[key] = min(1.0, running)
    return adjusted


def run(input_path, out):
    began = time.monotonic()
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    source = np.load(input_path)
    angle = source["angles_degrees"]
    inc = source["inclines_degrees"]
    participants = source["participants"].tolist()
    speeds = source["speed_labels"].tolist()
    P, S, I, K, J, T = angle.shape
    assert (
        (P, S, I, J, T) == (10, 1, 5, 2, 150)
        and K % 4 == 0
        and np.isfinite(angle).all()
    )
    cap = K // 2
    details = source["events_frames_and_leg"]
    assert np.all(details[:, :, :, :cap, 3] == 1) and np.all(
        details[:, :, :, cap:, 3] == 2
    )
    full = np.arange(K)
    half = np.r_[np.arange(cap // 2), cap + np.arange(cap // 2)]
    thin = np.array([0, cap])
    pred = np.empty((P, S, 4, len(METHODS), J, T))
    mse = np.empty((P, S, 4, len(METHODS), J))
    mean_mse = np.empty_like(mse)
    variance = np.empty((P, S, 4, J))
    rows = []
    budget_rows = []
    for test in range(P):
        train = np.array([p for p in range(P) if p != test])
        assert test not in train and len(train) == 9
        for speed in range(S):
            for target_slot, target in enumerate(TARGET_INDICES):
                neighbor, weight = neighbors_and_weights(target, inc)
                assert target not in neighbor
                opposite = 4 - target
                references = {
                    "level_speed_matched": mean_reference(angle, train, speed, 2, full),
                    "condition_matched": mean_reference(
                        angle, train, speed, target, full
                    ),
                    "opposite_slope_control": mean_reference(
                        angle, train, speed, opposite, full
                    ),
                    "condition_matched_thin": mean_reference(
                        angle, train, speed, target, thin
                    ),
                }
                references["incline_linear"] = sum(
                    w * mean_reference(angle, train, speed, n, half)
                    for n, w in zip(neighbor, weight)
                )
                references["incline_linear_thin"] = sum(
                    w * mean_reference(angle, train, speed, n, thin)
                    for n, w in zip(neighbor, weight)
                )
                observed = angle[test, speed, target]
                observed_mean = observed.mean(axis=0)
                within = ((observed - observed_mean) ** 2).mean(axis=(0, 2))
                variance[test, speed, target_slot] = within
                for m, method in enumerate(METHODS):
                    reference = references[method]
                    pred[test, speed, target_slot, m] = reference
                    loss = ((observed - reference[None]) ** 2).mean(axis=(0, 2))
                    mean_loss = ((observed_mean - reference) ** 2).mean(axis=1)
                    mse[test, speed, target_slot, m] = loss
                    mean_mse[test, speed, target_slot, m] = mean_loss
                    np.testing.assert_allclose(
                        loss, mean_loss + within, rtol=1e-12, atol=1e-10
                    )
                    if method.startswith("incline_linear"):
                        source_conditions = neighbor
                        selected = half if method == "incline_linear" else thin
                    else:
                        source_conditions = [
                            2
                            if method == "level_speed_matched"
                            else opposite
                            if method == "opposite_slope_control"
                            else target
                        ]
                        selected = thin if method == "condition_matched_thin" else full
                    budget_rows.append(
                        {
                            "held_out_participant": participants[test],
                            "speed_label": speeds[speed],
                            "target_incline_degrees": float(inc[target]),
                            "method": method,
                            "training_participants": [participants[p] for p in train],
                            "source_inclines_degrees": [
                                float(inc[n]) for n in source_conditions
                            ],
                            "source_strides_per_cell_per_participant": len(selected),
                            "total_training_leg_strides": len(train)
                            * len(source_conditions)
                            * len(selected),
                            "target_incline_excluded": target not in source_conditions,
                            "weights": weight.tolist()
                            if method.startswith("incline_linear")
                            else [1.0],
                        }
                    )
                    for j, joint in enumerate(JOINTS):
                        rows.append(
                            {
                                "participant": participants[test],
                                "speed_label": speeds[speed],
                                "nominal_speed_m_per_second": float(
                                    source["nominal_speeds_m_per_second"][speed]
                                ),
                                "incline_degrees": float(inc[target]),
                                "setting": "interpolation"
                                if abs(inc[target]) == 5
                                else "extrapolation",
                                "joint": joint,
                                "method": method,
                                "test_leg_strides": K,
                                "mse_degrees_squared": float(loss[j]),
                                "rmse_degrees": float(np.sqrt(loss[j])),
                                "mean_waveform_rmse_degrees": float(
                                    np.sqrt(mean_loss[j])
                                ),
                                "within_cell_stride_rms_degrees": float(
                                    np.sqrt(within[j])
                                ),
                            }
                        )
    # Participant is the reporting unit, each target condition equally weighted.
    cohorts = {
        "interpolation": [1, 2],
        "extrapolation": [0, 3],
        "all_nonzero": [0, 1, 2, 3],
    }
    summary = {}
    participant_scores = {}
    paired = {}
    rng = np.random.Generator(np.random.PCG64(BOOTSTRAP_SEED))
    draws = rng.integers(0, P, size=(BOOTSTRAP_DRAWS, P))
    signs = np.array(list(itertools.product((-1.0, 1.0), repeat=P)))
    for setting, slots in cohorts.items():
        score = np.sqrt(
            mse[:, :, slots].mean(axis=(1, 2))
        )  # participant, method, joint
        score_mean = np.sqrt(mean_mse[:, :, slots].mean(axis=(1, 2)))
        participant_scores[setting] = score.tolist()
        summary[setting] = {}
        paired[setting] = {}
        for j, joint in enumerate(JOINTS):
            summary[setting][joint] = {}
            paired[setting][joint] = {}
            for m, method in enumerate(METHODS):
                v = score[:, m, j]
                summary[setting][joint][method] = {
                    "mean_participant_rmse_degrees": float(v.mean()),
                    "pooled_waveform_rmse_degrees": float(
                        np.sqrt(mse[:, :, slots, m, j].mean())
                    ),
                    "mean_participant_mean_waveform_rmse_degrees": float(
                        score_mean[:, m, j].mean()
                    ),
                    "participant_rmse_sd_degrees": float(v.std(ddof=1)),
                    "participant_count": P,
                    "conditions_per_participant": S * len(slots),
                    "test_leg_strides_per_participant": S * len(slots) * K,
                }
                if m == 0:
                    continue
                difference = score[:, 0, j] - v
                bootstrap = difference[draws].mean(axis=1)
                statistic = abs(difference.mean())
                pvalue = float(
                    np.mean(abs(signs @ difference / P) >= statistic - 1e-12)
                )
                paired[setting][joint][method] = {
                    "mean_rmse_reduction_degrees": float(difference.mean()),
                    "participant_reductions_degrees": difference.tolist(),
                    "participants_improved": int((difference > 0).sum()),
                    "bootstrap95_degrees": np.quantile(
                        bootstrap, [0.025, 0.975]
                    ).tolist(),
                    "enumerated_two_sided_signflip_p": pvalue,
                    "engineering_materiality_screen": bool(
                        difference.mean() >= 1.0 and (difference > 0).sum() >= 8
                    ),
                }
    primary_p = {
        joint: paired["interpolation"][joint]["incline_linear"][
            "enumerated_two_sided_signflip_p"
        ]
        for joint in JOINTS
    }
    for joint, adjusted in holm(primary_p).items():
        paired["interpolation"][joint]["incline_linear"]["holm_adjusted_primary_p"] = (
            adjusted
        )
    unique_budgets = {}
    for method in METHODS:
        # Every training person has the same selected source-cell/index pattern.
        keys = set()
        for b in [
            r
            for r in budget_rows
            if r["held_out_participant"] == participants[0] and r["method"] == method
        ]:
            selected = (
                half
                if method == "incline_linear"
                else thin
                if method in ("incline_linear_thin", "condition_matched_thin")
                else full
            )
            for incline in b["source_inclines_degrees"]:
                keys.update((b["speed_label"], incline, int(k)) for k in selected)
        unique_budgets[method] = {
            "unique_training_leg_strides_per_participant_all_targets": len(keys),
            "unique_training_conditions_per_participant_all_targets": len(
                {k[:2] for k in keys}
            ),
            "template_coefficients_per_joint_per_prediction": T,
        }
    result = {
        "problem_id": "PHYS-20438",
        "data_sha256": hashlib.sha256(Path(input_path).read_bytes()).hexdigest(),
        "protocol_sha256": hashlib.sha256(
            (ROOT / "protocol.json").read_bytes()
        ).hexdigest(),
        "addendum_sha256": hashlib.sha256(
            (ROOT / "protocol_addendum.json").read_bytes()
        ).hexdigest(),
        "participants": participants,
        "methods": METHODS,
        "joints": JOINTS,
        "counts": {
            "participants": P,
            "speed_labels": S,
            "inclines_in_source_subset": I,
            "selected_strides_per_cell": K,
            "source_cells_selected": P * S * I,
            "selected_leg_strides": P * S * I * K,
            "tested_nonzero_incline_cells": P * S * 4,
            "tested_distinct_leg_strides": P * S * 4 * K,
            "joint_waveform_predictions": P * S * 4 * K * J * len(METHODS),
        },
        "summary": summary,
        "paired_vs_level": paired,
        "participant_scores": participant_scores,
        "unique_source_budgets": unique_budgets,
        "bootstrap": {
            "seed": BOOTSTRAP_SEED,
            "draws": BOOTSTRAP_DRAWS,
            "generator": "NumPy PCG64",
            "unit": "participant",
        },
        "inference_limit": "Sign-flip enumeration and participant bootstrap are descriptive/conditional: selected cohort, overlapping LOPO training sets, and no randomized intervention.",
        "environment": {"python": platform.python_version(), "numpy": np.__version__},
        "elapsed_seconds": time.monotonic() - began,
    }
    (out / "analysis.json").write_text(json.dumps(result, indent=2) + "\n")
    (out / "split_and_budget_receipt.json").write_text(
        json.dumps(budget_rows, indent=2) + "\n"
    )
    with (out / "condition_scores.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    np.savez_compressed(
        out / "predictions.npz",
        reference_degrees=pred,
        mse_degrees_squared=mse,
        mean_waveform_mse_degrees_squared=mean_mse,
        within_cell_variance_degrees_squared=variance,
        target_inclines_degrees=inc[TARGET_INDICES],
        methods=np.array(METHODS),
        participants=np.array(participants),
    )
    print(
        json.dumps(
            {
                "counts": result["counts"],
                "interpolation": summary["interpolation"],
                "primary_comparisons": {
                    j: paired["interpolation"][j]["incline_linear"] for j in JOINTS
                },
                "extrapolation": summary["extrapolation"],
                "unique_source_budgets": unique_budgets,
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--input", type=Path, default=ROOT / "data/gait_strides.npz")
    p.add_argument("--output-dir", type=Path, default=ROOT / "results")
    a = p.parse_args()
    run(a.input, a.output_dir)

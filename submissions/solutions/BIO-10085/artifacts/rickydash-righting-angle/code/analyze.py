#!/usr/bin/env python3
"""Retrospective, whole-animal analysis of the 2025 monarch righting data."""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
REPS = 100_000
SEED = 10085


def wrap(x):
    return (np.asarray(x) + 180.0) % 360.0 - 180.0


def angle(z):
    return np.degrees(np.angle(z)) % 360.0


def error(observed, predicted):
    return np.abs(wrap(np.asarray(observed) - predicted))


def ci(x):
    return np.quantile(x, [0.025, 0.975]).tolist()


def describe(a):
    a = a[np.isfinite(a)]
    z = np.exp(1j * np.radians(a)).mean()
    return dict(
        n=len(a),
        mean_deg=float(angle(z)),
        mean_signed_from_up_deg=float(wrap(angle(z))),
        resultant_length=float(abs(z)),
        mean_lateral=float(np.sin(np.radians(a)).mean()),
        mean_absolute_error_from_up_deg=float(error(a, 0).mean()),
        north_lateral=int((np.sin(np.radians(a)) > 1e-12).sum()),
        south_lateral=int((np.sin(np.radians(a)) < -1e-12).sum()),
        exactly_up=int((error(a, 0) < 1e-12).sum()),
    )


def loo_scores(south, north, weights=None):
    """Every copy of a held-out animal is removed from its reference mean."""
    if weights is None:
        weights = np.ones(len(south))
    valid = np.isfinite(north)
    z = np.zeros(len(north), complex)
    z[valid] = np.exp(1j * np.radians(north[valid]))
    totals = np.sum(weights * z)
    predictions = angle(totals - weights * z)
    return predictions, np.column_stack(
        [error(south, predictions), error(south, -predictions), error(south, 0)]
    )


def score_bootstrap(south, north, reps, seed):
    rng = np.random.default_rng(seed)
    n = len(south)
    valid = np.isfinite(north)
    z = np.zeros(n, complex)
    z[valid] = np.exp(1j * np.radians(north[valid]))
    out = []
    for start in range(0, reps, 5000):
        w = rng.multinomial(n, np.full(n, 1 / n), size=min(5000, reps - start))
        # Exclude every bootstrap copy of each target animal from training.
        train = (w @ z)[:, None] - w * z
        assert np.all(np.abs(train[w > 0]) > 1e-10)
        mu = angle(train)
        scores = np.stack(
            [
                error(south[None, :], mu),
                error(south[None, :], -mu),
                np.broadcast_to(error(south, 0), w.shape),
            ],
            axis=2,
        )
        out.append((scores * w[:, :, None]).sum(axis=1) / n)
    return np.concatenate(out)


def summarize_scores(south, north, reps, seed):
    mu, scores = loo_scores(south, north)
    boot = score_bootstrap(south, north, reps, seed)
    return (
        dict(
            n_targets=len(south),
            n_north_references=int(np.isfinite(north).sum()),
            mean_absolute_error_deg=dict(
                zip(
                    ["compass", "opposite_lateral", "upright"],
                    scores.mean(axis=0).tolist(),
                )
            ),
            bootstrap_95pct_mae_deg={
                k: ci(boot[:, i])
                for i, k in enumerate(["compass", "opposite_lateral", "upright"])
            },
            opposite_minus_compass_deg=float((scores[:, 1] - scores[:, 0]).mean()),
            opposite_minus_compass_95pct_deg=ci(boot[:, 1] - boot[:, 0]),
            upright_minus_compass_deg=float((scores[:, 2] - scores[:, 0]).mean()),
            upright_minus_compass_95pct_deg=ci(boot[:, 2] - boot[:, 0]),
            opposite_worse_than_compass=int(
                (scores[:, 1] > scores[:, 0] + 1e-10).sum()
            ),
            opposite_ties_compass=int(
                (np.abs(scores[:, 1] - scores[:, 0]) <= 1e-10).sum()
            ),
        ),
        mu,
        scores,
    )


def write_csv(path, records):
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(records[0]))
        w.writeheader()
        w.writerows(records)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=Path, default=ROOT)
    ap.add_argument("--replicates", type=int, default=REPS)
    args = ap.parse_args()
    root, reps = args.root, args.replicates
    rows = list(csv.DictReader((root / "data/animal_orientations.csv").open()))
    assert len(rows) == 51 and len({r["animal_id"] for r in rows}) == 51

    def col(k):
        return np.array([float(r[k]) if r[k] else np.nan for r in rows])

    south, dest, north, follow = [
        col(k)
        for k in ["south_deg", "destination_deg", "north_deg", "followup_north_deg"]
    ]
    for a in [south, dest, north, follow]:
        assert np.all((a[np.isfinite(a)] >= 0) & (a[np.isfinite(a)] < 360))
    initial = np.isfinite(south)
    complete = initial & np.isfinite(dest) & np.isfinite(north)
    assert np.all(np.isfinite(north) <= initial)
    (root / "results").mkdir(exist_ok=True)
    (root / "figures").mkdir(exist_ok=True)

    primary, mu, scores = summarize_scores(south[initial], north[initial], reps, SEED)
    sensitivity, _, _ = summarize_scores(
        south[complete], north[complete], reps, SEED + 1
    )
    prediction_rows = []
    for r, m, loss in zip(np.array(rows)[initial], mu, scores):
        prediction_rows.append(
            dict(
                animal_id=r["animal_id"],
                observed_south_deg=float(r["south_deg"]),
                compass_prediction_deg=float(m),
                opposite_prediction_deg=float((-m) % 360),
                upright_prediction_deg=0,
                compass_error_deg=float(loss[0]),
                opposite_error_deg=float(loss[1]),
                upright_error_deg=float(loss[2]),
                has_later_north_measurement=bool(r["north_deg"]),
            )
        )
    write_csv(root / "results/heldout_predictions.csv", prediction_rows)

    # Joint sampling of each butterfly's complete three-condition record.
    a = np.column_stack([south[complete], dest[complete], north[complete]])
    rng = np.random.default_rng(SEED + 2)
    w = rng.multinomial(len(a), np.full(len(a), 1 / len(a)), size=reps)
    sines = np.sin(np.radians(a))
    bsin = w @ sines / len(a)
    bz = w @ np.exp(1j * np.radians(a)) / len(a)
    condition_stats = {}
    for j, name in enumerate(
        ["south_complete", "destination_complete", "north_complete"]
    ):
        q = describe(a[:, j])
        q["mean_lateral_95pct"] = ci(bsin[:, j])
        q["mean_signed_from_up_95pct_deg"] = ci(
            q["mean_signed_from_up_deg"] + wrap(angle(bz[:, j]) - q["mean_deg"])
        )
        condition_stats[name] = q
    # Deterministic symmetry diagnostic of the archived V-test's 0-degree target.
    # cos(theta) == cos(-theta): this score is unable to identify lateral sign.
    symmetry = []
    for j, name in enumerate(["south", "destination", "north"]):
        u = float(np.sqrt(2 * len(a)) * np.cos(np.radians(a[:, j])).mean())
        mirrored = float(np.sqrt(2 * len(a)) * np.cos(np.radians(-a[:, j])).mean())
        symmetry.append(
            dict(
                condition=name,
                n=len(a),
                v_test_expected_deg=0,
                recalculated_u=u,
                reflected_all_angles_u=mirrored,
                archived_u=[5.403, 5.961, 6.142][j],
            )
        )
    write_csv(root / "results/v_test_symmetry.csv", symmetry)
    changes = {}
    for j, name in enumerate(["south_minus_north", "destination_minus_north"]):
        changes[name] = dict(
            mean_lateral_change=float((sines[:, j] - sines[:, 2]).mean()),
            bootstrap_95pct=ci(bsin[:, j] - bsin[:, 2]),
        )
    write_csv(
        root / "results/paired_field_changes.csv",
        [
            dict(
                animal_id=rows[i]["animal_id"],
                south_minus_north_lateral=float(
                    np.sin(np.radians(south[i])) - np.sin(np.radians(north[i]))
                ),
                destination_minus_north_lateral=float(
                    np.sin(np.radians(dest[i])) - np.sin(np.radians(north[i]))
                ),
            )
            for i in np.flatnonzero(complete)
        ],
    )

    rng = np.random.default_rng(SEED + 3)
    group_stats, group_boot, cold_rows = {}, {}, []
    for label, name in [("Winter", "cold"), ("Fall", "fall_control")]:
        assigned = np.array([r["temperature_source_label"] == label for r in rows])
        seen = assigned & np.isfinite(follow) & np.isfinite(north)
        change = np.sin(np.radians(follow[seen])) - np.sin(np.radians(north[seen]))
        b = rng.choice(change, size=(reps, len(change)), replace=True).mean(axis=1)
        group_boot[name] = b
        # Hypothetical heading bounds; a posture after an animal's death does not exist.
        observed_sum = change.sum()
        missing_pre = np.sin(np.radians(north[assigned & ~seen]))
        lower = (observed_sum + (-1 - missing_pre).sum()) / assigned.sum()
        upper = (observed_sum + (1 - missing_pre).sum()) / assigned.sum()
        group_stats[name] = dict(
            assigned_in_workbook=int(assigned.sum()),
            observed_followups=int(seen.sum()),
            missing_followups=int((assigned & ~seen).sum()),
            before=describe(north[seen]),
            after=describe(follow[seen]),
            mean_lateral_change=float(change.mean()),
            bootstrap_95pct=ci(b),
            positive_changes=int((change > 1e-12).sum()),
            hypothetical_missing_heading_bounds=[float(lower), float(upper)],
        )
        for i in np.flatnonzero(assigned):
            cold_rows.append(
                dict(
                    animal_id=rows[i]["animal_id"],
                    group=name,
                    before_deg=float(north[i]),
                    after_deg=float(follow[i]) if np.isfinite(follow[i]) else "",
                    lateral_change=float(
                        np.sin(np.radians(follow[i])) - np.sin(np.radians(north[i]))
                    )
                    if np.isfinite(follow[i])
                    else "",
                    death_date=rows[i]["death_date"],
                )
            )
    write_csv(root / "results/temperature_changes.csv", cold_rows)
    cold_difference = (
        group_stats["cold"]["mean_lateral_change"]
        - group_stats["fall_control"]["mean_lateral_change"]
    )
    cold_ci = ci(group_boot["cold"] - group_boot["fall_control"])
    missing_difference_bounds = [
        group_stats["cold"]["hypothetical_missing_heading_bounds"][0]
        - group_stats["fall_control"]["hypothetical_missing_heading_bounds"][1],
        group_stats["cold"]["hypothetical_missing_heading_bounds"][1]
        - group_stats["fall_control"]["hypothetical_missing_heading_bounds"][0],
    ]

    # Hypothetical scorer noise, not an empirically estimated instrument precision.
    rng = np.random.default_rng(SEED + 4)
    jitter_results = []
    for _ in range(10_000):
        js = (south[initial] + rng.uniform(-5, 5, initial.sum())) % 360
        jn = (north[initial] + rng.uniform(-5, 5, initial.sum())) % 360
        _, loss = loo_scores(js, jn)
        jitter_results.append(
            [np.mean(loss[:, 1] - loss[:, 0]), np.mean(loss[:, 2] - loss[:, 0])]
        )
    jitter = np.array(jitter_results)
    result = dict(
        analysis="BIO-10085 vertical righting response",
        bootstrap_replicates=reps,
        bootstrap_seed_primary=SEED,
        input_sha256=hashlib.sha256(
            (root / "data/animal_orientations.csv").read_bytes()
        ).hexdigest(),
        denominators=dict(
            listed_animals=len(rows),
            initial_headings=int(initial.sum()),
            three_field_complete=int(complete.sum()),
            later_headings=int(np.isfinite(follow).sum()),
            attempted_trial_log_available=False,
        ),
        initial_all=describe(south[initial]),
        primary_heldout=primary,
        complete_case_sensitivity=sensitivity,
        complete_case_conditions=condition_stats,
        paired_field_changes=changes,
        temperature_groups=group_stats,
        archived_v_test_symmetry=symmetry,
        temperature_observed_difference=dict(
            cold_minus_control_lateral_change=float(cold_difference),
            bootstrap_95pct=cold_ci,
            hypothetical_missing_heading_difference_bounds=missing_difference_bounds,
        ),
        hypothetical_plus_minus_5deg_jitter=dict(
            replicates=10000,
            opposite_minus_compass_central_95pct_deg=ci(jitter[:, 0]),
            upright_minus_compass_central_95pct_deg=ci(jitter[:, 1]),
            note="Fixed observed animals, assumed independent uniform scorer noise; not a sampling CI or measured precision.",
        ),
    )
    (root / "results/results.json").write_text(
        json.dumps(result, indent=2, allow_nan=False) + "\n"
    )

    plt.rcParams.update(
        {"font.size": 10, "axes.spines.top": False, "axes.spines.right": False}
    )
    fig, axes = plt.subplots(1, 3, figsize=(12.5, 4.2), constrained_layout=True)
    ax = axes[0]
    names = ["Compass\npersistence", "Opposite\nlateral", "Upright\nrighting"]
    vals = list(primary["mean_absolute_error_deg"].values())
    intervals = np.array(list(primary["bootstrap_95pct_mae_deg"].values()))
    ax.bar(np.arange(3), vals, color=["#1f7a8c", "#d27045", "#8b929b"], width=0.62)
    ax.errorbar(
        np.arange(3),
        vals,
        yerr=np.vstack(
            [np.array(vals) - intervals[:, 0], intervals[:, 1] - np.array(vals)]
        ),
        fmt="none",
        color="black",
        capsize=4,
    )
    ax.set_xticks(np.arange(3), names)
    ax.set_ylabel("Mean circular absolute error (degrees)")
    ax.set_title("A  Held-out animals, initial southern field")
    ax.set_ylim(0, max(intervals[:, 1]) + 6)
    for i, v in enumerate(vals):
        ax.text(i, v + 0.9, f"{v:.1f}°", ha="center", fontsize=10)
    ax = axes[1]
    for i, colname in enumerate(["south_deg", "destination_deg", "north_deg"]):
        v = np.array([float(r[colname]) for r in np.array(rows)[complete]])
        y = np.sin(np.radians(v))
        ax.scatter(
            i + np.linspace(-0.12, 0.12, len(y)), y, s=16, alpha=0.6, color="#475e79"
        )
        q = condition_stats[
            ["south_complete", "destination_complete", "north_complete"][i]
        ]
        lo, hi = q["mean_lateral_95pct"]
        ax.errorbar(
            i,
            q["mean_lateral"],
            yerr=[[q["mean_lateral"] - lo], [hi - q["mean_lateral"]]],
            fmt="o",
            color="black",
            capsize=5,
        )
    ax.axhline(0, color="gray", lw=0.8)
    ax.set_xticks(range(3), ["South", "Destination", "North"])
    ax.set_ylabel("Lateral component sin(angle)\nsouthward ← 0 → northward")
    ax.set_title("B  Same 23 animals across fields")
    ax.set_ylim(-1.05, 1.05)
    ax = axes[2]
    for i, (name, color) in enumerate(
        [("cold", "#246780"), ("fall_control", "#b06635")]
    ):
        q = group_stats[name]
        seen = [r for r in cold_rows if r["group"] == name and r["after_deg"] != ""]
        for r in seen:
            ax.plot(
                [i - 0.15, i + 0.15],
                [
                    np.sin(np.radians(r["before_deg"])),
                    np.sin(np.radians(r["after_deg"])),
                ],
                color=color,
                alpha=0.55,
                marker="o",
                markersize=3,
            )
    ax.axhline(0, color="gray", lw=0.8)
    ax.set_xticks([0, 1], ["Cold\n10 of 12 observed", "Fall control\n4 of 11 observed"])
    ax.set_ylabel("Lateral component sin(angle)")
    ax.set_title("C  Before → after, original group labels")
    ax.set_ylim(-1.05, 1.05)
    fig.savefig(root / "figures/orientation_comparison.png", dpi=180)
    fig.savefig(root / "figures/orientation_comparison.pdf")
    plt.close(fig)
    print(
        json.dumps(
            {
                "primary": primary,
                "temperature_observed_difference": result[
                    "temperature_observed_difference"
                ],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Scientific plots; all example choices are fixed, not selected for performance."""

import json
from pathlib import Path
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
COLORS = {
    "level_speed_matched": "#b4632d",
    "condition_matched": "#2f8a78",
    "incline_linear": "#245a9a",
    "opposite_slope_control": "#8c657f",
    "incline_linear_thin": "#6b8ec3",
    "condition_matched_thin": "#8cbaab",
}
LABELS = {
    "level_speed_matched": "Speed-matched level",
    "condition_matched": "Same condition",
    "incline_linear": "Linear incline",
    "opposite_slope_control": "Opposite slope",
    "incline_linear_thin": "Linear incline, sparse",
    "condition_matched_thin": "Same condition, sparse",
}
plt.rcParams.update(
    {
        "font.family": "DejaVu Sans",
        "font.size": 10,
        "axes.titlesize": 11,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
    }
)


def run():
    r = json.loads((ROOT / "results/analysis.json").read_text())
    p = np.load(ROOT / "results/predictions.npz")
    d = np.load(ROOT / "data/gait_strides.npz")
    methods = r["methods"]
    (ROOT / "figures").mkdir(exist_ok=True)
    fig, axes = plt.subplots(2, 2, figsize=(10.5, 7.2), constrained_layout=True)
    for row, joint in enumerate(["ankle", "knee"]):
        for col, setting in enumerate(["interpolation", "extrapolation"]):
            ax = axes[row, col]
            scores = np.array(r["participant_scores"][setting])[:, :, row]
            for m, method in enumerate(methods):
                offset = (np.arange(10) - 4.5) * 0.035
                ax.scatter(
                    np.full(10, m) + offset,
                    scores[:, m],
                    s=11,
                    color=COLORS[method],
                    alpha=0.6,
                )
                ax.plot(
                    [m - 0.22, m + 0.22],
                    [scores[:, m].mean()] * 2,
                    color=COLORS[method],
                    linewidth=3,
                )
            ax.set(
                xticks=range(len(methods)),
                xticklabels=[
                    "Level",
                    "Condition",
                    "Linear",
                    "Opposite",
                    "Linear\nsparse",
                    "Condition\nsparse",
                ],
                ylabel=f"{joint.title()} waveform RMSE (deg)",
                title=f"{'ABCD'[row * 2 + col]}  {setting.title()}: {'unseen ±5°' if col == 0 else 'unseen ±10°'}",
            )
            ax.grid(axis="y", alpha=0.16)
            ax.set_ylim(bottom=0)
    fig.suptitle(
        "Held-out normal-gait references at nominal speed label 1.0\nEach point is one participant; horizontal lines are cohort means",
        fontsize=12,
    )
    fig.savefig(ROOT / "figures/reference_errors.png", dpi=200)
    fig.savefig(ROOT / "figures/reference_errors.pdf")
    plt.close(fig)
    # Fixed example: AB01, nominal 1.0 m/s label, +5-degree incline.
    fig, axes = plt.subplots(1, 2, figsize=(10, 4.2), constrained_layout=True)
    phase = d["gait_cycle_percent"]
    observed = d["angles_degrees"][0, 0, 3]
    for j, joint in enumerate(["ankle", "knee"]):
        ax = axes[j]
        mean = observed[:, j].mean(axis=0)
        sd = observed[:, j].std(axis=0, ddof=1)
        ax.fill_between(
            phase,
            mean - sd,
            mean + sd,
            color="#666666",
            alpha=0.17,
            label="Observed stride SD",
        )
        ax.plot(phase, mean, color="#333333", label="Observed mean", linewidth=2)
        for method in ["level_speed_matched", "condition_matched", "incline_linear"]:
            m = methods.index(method)
            ax.plot(
                phase,
                p["reference_degrees"][0, 0, 2, m, j],
                color=COLORS[method],
                label=LABELS[method],
                linewidth=1.5,
            )
        ax.set(
            xlabel="Normalized gait cycle (%)",
            ylabel=f"{joint.title()} angle (deg)",
            title=f"{joint.title()}: AB01, +5°, nominal speed label 1.0",
        )
        ax.grid(alpha=0.12)
    handles, labels = axes[1].get_legend_handles_labels()
    fig.legend(
        handles, labels, frameon=False, fontsize=8, loc="outside lower center", ncols=3
    )
    fig.savefig(ROOT / "figures/fixed_example.png", dpi=200)
    fig.savefig(ROOT / "figures/fixed_example.pdf")
    plt.close(fig)


if __name__ == "__main__":
    run()

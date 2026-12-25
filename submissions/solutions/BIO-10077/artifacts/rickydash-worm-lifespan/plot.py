"""Plot empirical variance shares and age reconstruction errors."""

import argparse
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def draw(results, peers, output):
    s = json.loads(results.read_text())
    e = json.loads(peers.read_text())
    colors = ["#176764", "#e1a14d", "#8479a9"]
    fig, (a, b) = plt.subplots(
        1, 2, figsize=(11.0, 4.1), gridspec_kw={"width_ratios": [1.25, 1]}
    )
    groups = [s["ordinary_deaths"], s["whole_scored_deaths"], *s["restricted_survival"]]
    labels = [
        "Ordinary deaths",
        "All scored deaths",
        "Through 12 days",
        "Through 14 days",
        "Through 16 days",
    ]
    y = np.arange(len(groups))[::-1]
    start = np.zeros(len(groups))
    for k, c, txt in zip(
        ("within_plate", "between_plates_within_scanner", "between_scanners"),
        colors,
        ("Within plate", "Between plates¹", "Between scanners"),
    ):
        vals = np.array([100 * row[k] for row in groups])
        a.barh(y, vals, left=start, height=0.56, color=c, label=txt)
        start += vals
    for i, row in zip(y, groups):
        a.text(
            4,
            i,
            f"{100 * row['within_plate']:.1f}%",
            color="white",
            va="center",
            fontweight="bold",
        )
    a.set(
        yticks=y,
        yticklabels=labels,
        xlim=(0, 100),
        xlabel="Share of measured variance (%)",
    )
    a.set_title(
        "A   Where lifespan variation occurs",
        loc="left",
        fontweight="bold",
        fontsize=12,
    )
    a.legend(
        loc="upper left",
        bbox_to_anchor=(-0.02, -0.19),
        ncol=3,
        fontsize=8,
        frameon=False,
        columnspacing=0.9,
    )
    cv = s["predictions"]
    ref = cv["rmse_scanner"]
    names = ["All peers", "Scanner peers", "Plate peers", "Calibrated mix²"]
    errors = [cv["rmse_global"], ref, cv["rmse_plate"], e["rmse_mixed"]]
    y2 = np.arange(4)[::-1]
    b.axvline(0, color="#a3acab", lw=1)
    for j, err in zip(y2, errors):
        change = 24 * (err - ref)
        b.plot([0, change], [j, j], lw=2, color="#6d8b88")
        b.scatter(change, j, s=42, color="#176764", zorder=2)
        b.text(
            change + (0.038 if change >= 0 else -0.038),
            j,
            f"{change:+.2f}",
            ha="left" if change >= 0 else "right",
            va="center",
            fontsize=9,
        )
    b.set(
        yticks=y2,
        yticklabels=names,
        xlim=(-0.65, 0.9),
        ylim=(-0.55, 3.55),
        xlabel="Change in RMSE vs. scanner peers (hours)",
    )
    b.set_title(
        "B   Predicting a held-out age", loc="left", fontweight="bold", fontsize=12
    )
    for ax in (a, b):
        ax.spines[["right", "top", "left"]].set_visible(False)
        ax.tick_params(axis="y", length=0)
    fig.subplots_adjust(left=0.14, right=0.98, wspace=0.43, top=0.86, bottom=0.26)
    fig.text(
        0.02,
        0.014,
        "¹ Within the same scanner.     ² Exploratory mixture calibrated on nine other scanners.",
        fontsize=8,
        color="#384c49",
    )
    fig.savefig(output, dpi=175)
    plt.close(fig)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("results", "peers", "output"):
        p.add_argument(k, type=Path)
    a = p.parse_args()
    draw(a.results, a.peers, a.output)

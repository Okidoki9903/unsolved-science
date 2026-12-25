"""Plot whole-flock forecast scores and the frequency of resolved turn delays."""

import argparse
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import PercentFormatter


def main(folder):
    turns = json.loads((folder / "results.json").read_text())["positions_50"]
    checks = json.loads((folder / "diagnostics.json").read_text())
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 10,
            "axes.spines.top": False,
            "axes.spines.right": False,
        }
    )
    fig, (left, right) = plt.subplots(
        1, 2, figsize=(9.2, 4.1), gridspec_kw={"width_ratios": [1.2, 1]}
    )
    for j, (label, row, c) in enumerate(
        [
            ("Turn delay", turns, "#125968"),
            ("Heading delay", checks["heading"], "#5b678e"),
            ("Front position", checks["geometry"], "#946b30"),
        ]
    ):
        yy = 2 - j
        score = row["equal_flock_score"]
        lo, hi = row["descriptive_flock_bootstrap_95"]
        pts = [r["credit"] for r in row["per_flock"]]
        left.scatter(
            pts,
            yy + np.linspace(-0.13, 0.13, len(pts)),
            s=22,
            color=c,
            alpha=0.4,
            edgecolor="none",
            zorder=2,
        )
        left.hlines(yy, lo, hi, color=c, lw=2)
        left.scatter(score, yy, color=c, marker="D", s=45, zorder=3, label=label)
    left.axvline(0.5, color="#6a7276", linestyle=":", linewidth=1.5)
    left.set(
        yticks=[2, 1, 0],
        yticklabels=["Turn delay", "Heading delay", "Front position"],
        ylim=(-0.55, 2.55),
        xlim=(0, 1),
        xlabel="Score on later flights",
    )
    left.xaxis.set_major_formatter(PercentFormatter(1))
    left.set_title(
        "Earlier front position as a predictor",
        loc="left",
        fontsize=12,
        fontweight="bold",
        pad=10,
    )
    idx = np.arange(1, 9)
    resolved = np.array([r["resolved_pair_flights"] for r in turns["per_flock"]])
    total = np.array([r["pair_flights"] for r in turns["per_flock"]])
    right.bar(idx, total - resolved, color="#dce4e5", label="Zero / tied")
    right.bar(idx, resolved, bottom=total - resolved, color="#125968", label="Resolved")
    right.set(
        xlabel="Flock",
        ylabel="Held-out pair observations",
        xticks=idx,
        yticks=range(0, 21, 5),
        ylim=(0, 23),
    )
    right.set_title(
        "Turn timing at 5 Hz", loc="left", fontsize=12, fontweight="bold", pad=10
    )
    right.legend(
        frameon=False,
        fontsize=9,
        loc="upper left",
        ncol=2,
        handlelength=0.9,
        columnspacing=0.9,
    )
    fig.subplots_adjust(left=0.15, right=0.98, top=0.85, bottom=0.23, wspace=0.46)
    fig.text(
        0.15,
        0.055,
        "Diamonds show equal-flock means. Lines span 95% whole-flock bootstrap intervals. Dots show individual flocks.",
        fontsize=8,
        color="#424a50",
    )
    fig.savefig(folder / "flight-forecasts.png", dpi=175)
    plt.close(fig)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    main(p.parse_args().folder)

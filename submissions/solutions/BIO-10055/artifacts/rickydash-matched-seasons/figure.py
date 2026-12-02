"""Plot every four-date comparison, grouped by lake."""

import argparse
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd


def main(folder):
    rows = pd.read_csv(folder / "blocks.csv")
    rows = rows[rows.design == "primary"]
    names = {"ME": "Mendota", "MO": "Monona", "WI": "Wingra", "Zurich": "Zürich"}
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "axes.spines.top": False,
            "axes.spines.right": False,
            "font.size": 10,
        }
    )
    fig, axes = plt.subplots(1, 2, figsize=(9.2, 4.25), sharey=True)
    labels = []
    for i, (lake, name) in enumerate(names.items()):
        group = rows[rows.lake == lake].sort_values("first_year")
        labels.append(f"{name}  ({len(group)})")
        for ax, col in zip(axes, ("union_difference", "bray_difference")):
            vals = group[col].to_numpy()
            y = 3 - i
            offsets = np.linspace(-0.15, 0.15, len(group)) if len(group) > 1 else [0]
            color = "#3b6b68" if lake != "Zurich" else "#7c527b"
            ax.scatter(
                vals,
                y + np.asarray(offsets),
                color=color,
                alpha=0.47,
                s=29,
                edgecolor="none",
            )
            ax.scatter(vals.mean(), y, marker="D", s=56, color=color, zorder=3)
    for ax, title, label in zip(
        axes,
        ("Additional genera in a pooled pair", "Change in biomass dissimilarity"),
        (
            "Cross-season minus season-matched union",
            "Cross-season minus season-matched Bray–Curtis",
        ),
    ):
        ax.axvline(0, color="#6b7375", linestyle=":", linewidth=1.2, zorder=0)
        ax.set_title(title, loc="left", fontsize=12, fontweight="bold", pad=10)
        ax.set_xlabel(label, fontsize=9, labelpad=9)
        ax.set_ylim(-0.48, 3.6)
        ax.set_axisbelow(True)
        ax.grid(axis="y", alpha=0.15)
    axes[0].set_yticks([3, 2, 1, 0], labels)
    fig.subplots_adjust(left=0.16, right=0.98, bottom=0.25, top=0.85, wspace=0.18)
    fig.text(
        0.16,
        0.065,
        "Dots show nonoverlapping two-year blocks. Diamonds show lake means. Parentheses give the block count.",
        fontsize=8.5,
        color="#424a50",
    )
    fig.savefig(folder / "seasonal-pooling.png", dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    main(p.parse_args().folder)

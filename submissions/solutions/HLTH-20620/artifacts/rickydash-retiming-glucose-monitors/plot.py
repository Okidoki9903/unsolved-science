"""Plot paired daily glucose-monitor disagreement using only public aggregate results."""

import argparse
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def draw(source, output):
    with source.open() as f:
        data = json.load(f)
    fig, (a, b) = plt.subplots(
        1, 2, figsize=(10.6, 4.25), gridspec_kw={"width_ratios": [1.15, 1]}
    )
    labels = ["All 44 people", "HbA1c <5.7%", "5.7% to 6.4%", "HbA1c >6.4%"]
    groups = [data["main"]] + [
        data["strata"][k] for k in ["under_5.7", "5.7_to_6.4", "over_6.4"]
    ]
    labels2 = ["Below 70 mg/dL", "Above 180 mg/dL"]
    colors = ["#11796e", "#d27c37"]
    ypos = np.arange(len(labels))
    raw = [v["raw"]["synchronous_mad"] for v in groups]
    floor = [v["raw"]["sorting_floor"] for v in groups]
    for axis, position, names, observed, minimum, xlabel, title in [
        (
            a,
            ypos,
            labels,
            raw,
            floor,
            "Mean absolute difference (mg/dL)",
            "Glucose readings",
        ),
        (
            b,
            np.arange(2),
            labels2,
            [
                100 * data["main"]["raw"][f"threshold_{k}_mismatch"]
                for k in ("low", "high")
            ],
            [
                100 * data["main"]["raw"][f"threshold_{k}_floor"]
                for k in ("low", "high")
            ],
            "Minutes with opposite labels (%)",
            "Threshold classifications",
        ),
    ]:
        axis.barh(
            position + 0.17,
            observed,
            height=0.3,
            color=colors[0],
            label="At the same minute",
        )
        axis.barh(
            position - 0.17,
            minimum,
            height=0.3,
            color=colors[1],
            label="Best within-day reassignment",
        )
        axis.set_yticks(position, names)
        axis.invert_yaxis()
        axis.set_xlabel(xlabel, fontsize=10)
        axis.set_title(title, loc="left", fontweight="bold", fontsize=13)
        axis.set_axisbelow(True)
        axis.grid(axis="x", alpha=0.22)
        axis.spines[["right", "top", "left"]].set_visible(False)
        axis.tick_params(axis="y", length=0)
        axis.set_xlim(0, max(observed) * 1.15)
    fig.legend(
        *a.get_legend_handles_labels(), loc="lower center", ncol=2, frameon=False
    )
    fig.subplots_adjust(left=0.15, right=0.985, top=0.85, bottom=0.27, wspace=0.65)
    fig.savefig(output, dpi=175, bbox_inches="tight", pad_inches=0.15)
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    draw(args.results, args.output)

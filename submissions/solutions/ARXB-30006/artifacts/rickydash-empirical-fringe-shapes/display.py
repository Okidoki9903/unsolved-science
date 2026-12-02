"""Produce the readable shape table and the comparison figure from saved results."""

import csv
import json
from pathlib import Path
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main(folder):
    source = json.loads((folder / "summary.json").read_text())
    variance = json.loads((folder / "finite-variance.json").read_text())
    panels = source["panels"]
    with (folder / "shape-comparison.csv").open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(
            [
                "panel",
                "tips",
                "draws",
                "clade_leaves",
                "shape",
                "mean_share_pct",
                "reconstruction_q025_pct",
                "reconstruction_q975_pct",
                "critical_pct",
                "yule_pct",
                "critical_sd_pp",
                "resolution_bound_added_pp",
            ]
        )
        for key, panel in panels.items():
            for j, shape in enumerate(source["shape_order"]):
                row = [
                    key,
                    panel["tips"],
                    panel["draws"],
                    shape["leaves"],
                    shape["newick"],
                ]
                values = [
                    100 * panel["proportions"][s][j] for s in ["mean", "q025", "q975"]
                ]
                values += [
                    100 * panel[m][j] for m in ["finite_critical", "finite_yule"]
                ]
                values += [
                    variance[key]["critical_sd_leaf_share_pp"][j],
                    panel["upper_bound_added_leaf_share_pp_by_size"][
                        str(shape["leaves"])
                    ],
                ]
                writer.writerow(row + [round(v, 8) for v in values])
    chosen = ["bird_hackett", "mammal_fbd", "plant_mb"]
    labels = ["Birds", "Mammals", "Seed plants"]
    pos = np.arange(3)
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(10.2, 4.1), layout="constrained")
    for key, y in zip(chosen, pos):
        p = panels[key]["proportions"]
        ax.plot([100 * p["q025"][0], 100 * p["q975"][0]], [y, y], color="#20585b", lw=2)
        ax.scatter(100 * p["mean"][0], y, color="#20585b", zorder=4, s=50)
    ax.axvline(
        100 * panels[chosen[0]]["finite_critical"][0],
        ls="--",
        color="#396a9b",
        label="Critical",
    )
    ax.axvline(
        100 * panels[chosen[0]]["finite_yule"][0], ls=":", color="#a64e21", label="Yule"
    )
    ax.set(
        yticks=pos,
        yticklabels=labels,
        ylim=(2.65, -0.5),
        xlim=(57, 68),
        xlabel="Tips in a sister pair (%)",
    )
    ax.set_title("Which tips share an immediate ancestor?", loc="left", fontsize=12)
    ax.legend(loc="lower left", frameon=False, ncol=2)
    for field, offset, color, name in [
        ("critical", -0.16, "#396a9b", "Critical"),
        ("yule", 0.16, "#a64e21", "Yule"),
    ]:
        gaps = [panels[k]["mean_absolute_" + field + "_gap_pp"] for k in chosen]
        bars = bx.barh(pos + offset, gaps, height=0.27, color=color, label=name)
        bx.bar_label(bars, fmt="%.2f", padding=3, fontsize=9)
    bx.set(
        yticks=pos,
        yticklabels=labels,
        ylim=(2.65, -0.5),
        xlim=(0, 3.3),
        xlabel="Mean absolute gap (percentage points)",
    )
    bx.set_title("Fit across all 13 branching patterns", loc="left", fontsize=12)
    bx.legend(loc="lower right", frameon=False, ncol=2)
    for a in (ax, bx):
        a.spines[["top", "right", "left"]].set_visible(False)
        a.tick_params(axis="y", length=0)
        a.grid(axis="x", alpha=0.13)
        a.set_axisbelow(True)
    fig.savefig(folder / "model-comparison.png", dpi=160)
    plt.close(fig)


if __name__ == "__main__":
    main(Path(sys.argv[1]))

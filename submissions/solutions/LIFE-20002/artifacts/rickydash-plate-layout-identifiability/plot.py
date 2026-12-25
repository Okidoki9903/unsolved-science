"""Draw the published layout and the position-adjusted endogenous-count profiles."""

import argparse
import csv
import json
from pathlib import Path
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
from matplotlib.ticker import FixedLocator

from design import composition


def main(design_file, directory):
    with design_file.open() as handle:
        plan = list(csv.DictReader(handle))
    with (directory / "well-reassignments.csv").open() as handle:
        moved = [
            r["well"] for r in csv.DictReader(handle) if r["grouping"] == "composition"
        ]
    responses = json.loads((directory / "dose-responses.json").read_text())["protocols"]
    letters = sorted({r["p_column"] for r in plan})
    groups = list(dict.fromkeys(composition(r) for r in plan))
    codes = {g: k for k, g in enumerate(groups)}
    colors = [
        "#bbbbbb",
        "#5a80ac",
        "#c67b3d",
        "#439183",
        "#b6cded",
        "#f3c8a1",
        "#a6d6c7",
    ]
    cells = np.zeros((len(letters), 24), dtype=int)
    for r in plan:
        cells[letters.index(r["p_column"]), int(r["p_row"]) - 1] = codes[composition(r)]
    plt.rcParams.update(
        {
            "font.size": 10,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "axes.labelcolor": "#203243",
            "text.color": "#203243",
            "xtick.color": "#203243",
            "ytick.color": "#203243",
        }
    )
    fig = plt.figure(figsize=(10.4, 8.2), layout="constrained")
    top, bottom = fig.subplots(2, 1, gridspec_kw={"height_ratios": [1.3, 1]})
    top.imshow(
        cells,
        cmap=ListedColormap(colors),
        aspect="auto",
        origin="upper",
        extent=[0.5, 24.5, 16.5, 0.5],
        interpolation="nearest",
    )
    top.set_xticks(range(1, 25))
    top.set_yticks(range(1, 17), letters, fontsize=8)
    top.set_ylabel("Lettered position")
    top.set_xlabel("Numbered position")
    top.set_title("The original 384-well design", loc="left", weight="bold", pad=31)
    for a, b, label in (
        (1, 3, "3.75 pg"),
        (4, 10, "7.5 pg"),
        (11, 17, "15 pg"),
        (18, 24, "30 pg"),
    ):
        top.text(
            (a + b) / 2, 0.0, label, ha="center", va="bottom", clip_on=False, fontsize=9
        )
        if a > 1:
            top.axvline(a - 0.5, color="white", lw=2.2)
    for x in range(1, 25):
        top.axvline(x + 0.5, color="white", alpha=0.4, lw=0.5)
    for y in range(1, 17):
        top.axhline(y + 0.5, color="white", alpha=0.4, lw=0.5)
    for well in moved:
        top.scatter(
            int(well[1:]),
            letters.index(well[0]) + 1,
            s=46,
            edgecolor="#202020",
            lw=1.4,
            facecolor="none",
        )
    for pos, g in zip([2.5, 5.5, 7.5, 9.5, 11.5, 13.5, 15.5], groups):
        top.text(24.85, pos, g, va="center", ha="left", fontsize=9, clip_on=False)
    top.spines[:].set_visible(False)
    bottom.set_title(
        "Endogenous molecule counts after adjustment for lettered position",
        loc="left",
        weight="bold",
        pad=10,
    )
    for name, color, label in (
        ("celseq2", "#2b6791", "CEL-seq2"),
        ("sortseq", "#a6521e", "SORT-seq"),
    ):
        profile = responses[name]["endogenous_log2_position_sensitivity"][
            "position_log2_profile_relative_to_1"
        ]
        bottom.plot(
            range(1, 25),
            profile,
            color=color,
            lw=2,
            marker="o",
            markersize=3.5,
            label=label,
        )
    for x in (3.5, 10.5, 17.5):
        bottom.axvline(x, color="#798592", ls="--", lw=0.9, alpha=0.75)
    bottom.set(
        xlabel="Numbered position",
        ylabel="Log₂ change from position 1",
        xlim=(0.5, 24.5),
    )
    bottom.xaxis.set_major_locator(
        FixedLocator([1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 24])
    )
    bottom.grid(axis="y", alpha=0.2)
    bottom.legend(loc="upper left", frameon=False)
    fig.savefig(
        directory / "plate-layout.png",
        dpi=160,
        facecolor="white",
        bbox_inches="tight",
        metadata={"Software": "CellBench plate reanalysis"},
    )
    plt.close(fig)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("design_csv", type=Path)
    p.add_argument("results_directory", type=Path)
    args = p.parse_args()
    main(args.design_csv, args.results_directory)

"""Show the fossil's calibrated absorption curve at both reported feature locations."""

import argparse
import json
from pathlib import Path
import csv
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from sources import read_data
from spectra import TARGET, VERTEBRATES, CEPHALOPODS


def make(source, out):
    _, energy, signals, shift = read_data(source)
    graphic = json.loads((out / "figure-registration.json").read_text())
    metrics = json.loads((out / "spectral-comparisons.json").read_text())[
        "near_edge_8970_9010"
    ]["target"]
    arrow = graphic["figures"]["author"]["arrows"][TARGET]["tip_eV"]
    plt.rcParams.update(
        {
            "font.size": 10,
            "axes.spines.right": False,
            "axes.spines.top": False,
            "text.color": "#263745",
            "axes.labelcolor": "#263745",
            "xtick.color": "#263745",
            "ytick.color": "#263745",
        }
    )
    fig, (ax, bx) = plt.subplots(
        2,
        1,
        figsize=(8.9, 7.7),
        layout="constrained",
        gridspec_kw={"height_ratios": [1.3, 1]},
    )
    ax.set_title(
        "The fossil’s copper absorption spectrum", loc="left", weight="bold", pad=12
    )
    ax.axvspan(
        8987.8, 8990.2, color="#d6bcf0", alpha=0.6, label="Feature interval in text"
    )
    ax.axvline(arrow, color="#8256a3", lw=1.5, ls="--", label="Arrow in figure")
    E = energy + shift[TARGET]
    sel = (E >= 8970) & (E <= 9010)
    ax.plot(
        E[sel],
        signals[TARGET][sel],
        color="#222b34",
        lw=2.1,
        label="Tullimonstrum, CKGM F 6426",
        zorder=5,
    )
    g = np.linspace(8970, 9010, 900)
    for key, color, labels, ref in (
        ("vertebrate", "#226b87", "Closest vertebrate mixture", VERTEBRATES),
        ("cephalopod", "#be6b30", "Closest cephalopod mixture", CEPHALOPODS),
    ):
        z = sum(
            metrics[key]["weights"][k] * np.interp(g, energy + shift[k], signals[k])
            for k in ref
        )
        ax.plot(g, z, label=labels, color=color, lw=1.6)
    ax.set(
        xlabel="Calibrated energy (eV)",
        ylabel="Normalized absorption",
        xlim=(8970, 9010),
    )
    ax.legend(
        loc="lower right",
        frameon=True,
        facecolor="white",
        framealpha=0.93,
        fontsize=8.6,
    )
    ax.grid(axis="y", alpha=0.14)
    table = list(csv.DictReader((out / "element-mixture-fits.csv").open()))
    subjects = ("CKGM F 6426", "FMNH PE 22061")
    positions = {k: i for i, k in enumerate(subjects)}
    shifts_y = {"two_local_vertebrates": -0.15, "local_Pohlsepia": 0.15}
    for lab, tag, col in (
        ("two_local_vertebrates", "Two local vertebrate specimens", "#226b87"),
        ("local_Pohlsepia", "Local Pohlsepia specimen", "#be6b30"),
    ):
        for num, sub in enumerate(subjects):
            pp = [
                r
                for r in table
                if r["target_specimen"] == sub and r["reference_group"] == lab
            ]
            vals = [float(v["nominal_symmetric_factor"]) for v in pp]
            y = positions[sub] + shifts_y[lab]
            bx.plot([min(vals), max(vals)], [y, y], color=col, lw=1.5)
            bx.scatter(
                vals,
                [y] * len(vals),
                color=col,
                s=40,
                label=tag if num == 0 else None,
                zorder=3,
            )
    bx.axvline(1, color="#555", ls=":", lw=1)
    bx.set_yticks([0, 1], subjects)
    bx.set_ylim(1.43, -0.4)
    bx.set_xlim(0.75, 8.6)
    bx.set(
        xlabel="Minimum multiplicative discrepancy across four elements",
        ylabel="Tullimonstrum specimen",
    )
    bx.set_title("Three measured regions per fossil", loc="left", weight="bold", pad=9)
    bx.grid(axis="x", alpha=0.14)
    bx.legend(loc="upper right", fontsize=8.6, frameon=False)
    fig.savefig(
        out / "fossil-eye-chemistry.png",
        dpi=170,
        bbox_inches="tight",
        metadata={"Software": "Fossil eye chemistry reanalysis"},
    )
    plt.close(fig)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("workbook", type=Path)
    p.add_argument("results", type=Path)
    a = p.parse_args()
    make(a.workbook, a.results)

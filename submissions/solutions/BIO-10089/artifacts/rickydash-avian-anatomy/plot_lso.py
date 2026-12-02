#!/usr/bin/env python3
"""Four-panel scientific figure from frozen source-derived results."""

import argparse, json
from pathlib import Path
import numpy as np
import pandas as pd
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def main():
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--results", type=Path, default=root / "results")
    ap.add_argument("--out", type=Path, default=root / "figure.png")
    a = ap.parse_args()
    d = json.loads((a.results / "results.json").read_text())
    s = pd.read_csv(a.results / "species_analysis.csv")
    metrics = pd.read_csv(a.results / "heldout_metrics.csv")
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 10,
            "axes.spines.top": False,
            "axes.spines.right": False,
        }
    )
    fig, axes = plt.subplots(2, 2, figsize=(12.3, 9.1))
    blue = "#1876a3"
    orange = "#d17c2f"
    grey = "#6a7177"
    ax = axes[0, 0]
    for label, color, desc in [
        (0, grey, "Non-perching (15 species)"),
        (1, blue, "Perching (29 species)"),
    ]:
        b = s[s.Perching == label]
        ax.scatter(
            b.Mass,
            b.prominence,
            s=42,
            c=color,
            edgecolors="white",
            linewidths=0.6,
            label=desc,
            alpha=0.88,
        )
    ax.set_xscale("log")
    ax.set_xlabel("AVONET species mean body mass (g; log scale)")
    ax.set_ylabel("Bony canal prominence (dimensionless)")
    ax.legend(frameon=False, fontsize=9, loc="upper left")
    ax.set_title(
        "A   Original measurements averaged within species",
        loc="left",
        weight="bold",
        pad=11,
    )
    ax.text(
        0.99,
        0.03,
        "67 specimens → 44 species\n5 species have repeated specimens",
        ha="right",
        va="bottom",
        transform=ax.transAxes,
        fontsize=9,
        color=grey,
    )
    ax = axes[0, 1]
    for j, (out, color, label) in enumerate(
        [
            ("log_prominence", blue, "Canal prominence"),
            ("log_expansion", orange, "Housing expansion"),
        ]
    ):
        for i, lam in enumerate([0.0, 0.5, 1.0]):
            fit = next(
                f
                for f in d["global_fits"]
                if f["dataset"] == "all_species"
                and f["model"] == "mass_quadratic_perch"
                and f["lambda"] == lam
            )
            coef = fit["coefficients"][out]["Perching"]
            low, high = fit["conditional_GLS_95pct_intervals"][out]["Perching"]
            y = i + (j - 0.5) * 0.15
            ax.errorbar(
                np.exp(coef),
                y,
                xerr=[[np.exp(coef) - np.exp(low)], [np.exp(high) - np.exp(coef)]],
                fmt="o",
                color=color,
                capsize=3,
                markersize=5,
                label=label if i == 0 else None,
            )
    ax.axvline(1, color=grey, lw=1, ls="--")
    ax.set_yticks([0, 1, 2], ["λ = 0 (independent)", "λ = 0.5", "λ = 1 (primary)"])
    ax.set_ylim(2.6, -0.5)
    ax.set_xlabel(
        "Perching / non-perching ratio at equal body mass\nConditional GLS 95% intervals; fixed tree"
    )
    ax.set_xlim(0.72, 2.25)
    ax.legend(frameon=False, loc="lower left", fontsize=8, ncol=2)
    ax.set_title(
        "B   Size and fixed phylogeny controls", loc="left", weight="bold", pad=11
    )
    ax = axes[1, 0]
    names = [
        "constant",
        "mass_quadratic",
        "mass_quadratic_perch",
        "mass_quadratic_terrestrial",
    ]
    labels = ["Constant", "Mass (baseline)", "Mass + perching", "Mass + terrestrial"]
    base = metrics[
        (metrics.dataset == "all_species") & (metrics["lambda"] == 1)
    ].set_index("model")
    y = np.arange(4)
    for delta, out, color, label in [
        (-0.16, "log_prominence", blue, "Canal prominence"),
        (0.16, "log_expansion", orange, "Housing expansion"),
    ]:
        values = [float(base.loc[n, "RMSE_" + out]) for n in names]
        ax.barh(y + delta, values, height=0.29, color=color, label=label)
        for yy, v in zip(y + delta, values):
            ax.text(v + 0.002, yy, f"{v:.3f}", va="center", fontsize=8, color=color)
    ax.set_yticks(y, labels)
    ax.set_ylim(4.15, -0.6)
    ax.set_xlim(0, 0.40)
    ax.set_xlabel("Log-scale RMSE on entirely held-out orders (lower is better)")
    ax.legend(frameon=False, fontsize=8, loc="lower left")
    ax.set_title(
        "C   Transfer across 25 order groups (primary λ = 1)",
        loc="left",
        weight="bold",
        pad=11,
    )
    ax = axes[1, 1]
    for i, lam in enumerate([0.0, 0.5, 1.0]):
        b = metrics[
            (metrics.dataset == "all_species") & (metrics["lambda"] == lam)
        ].set_index("model")
        gain = (
            b.loc["mass_quadratic", "joint_standardized_RMSE"]
            - b.loc["mass_quadratic_perch", "joint_standardized_RMSE"]
        )
        low, high = d["conditional_frozen_prediction_order_bootstrap_95pct_intervals"][
            f"lambda{lam:g}_mass_quadratic_perch_joint_RMSE_gain"
        ]
        ax.errorbar(
            gain,
            i,
            xerr=[[gain - low], [high - gain]],
            fmt="o",
            color=blue,
            capsize=4,
            markersize=6,
        )
    ax.axvline(0, color=grey, lw=1, ls="--")
    ax.set_yticks([0, 1, 2], ["λ = 0", "λ = 0.5", "λ = 1 (primary)"])
    ax.set_ylim(2.7, -0.5)
    ax.set_xlim(-0.08, 0.17)
    ax.set_xlabel(
        "Baseline joint standardized RMSE − mass + perching RMSE\nPositive = improvement; 5,000 frozen-fit order bootstrap draws"
    )
    ax.set_title(
        "D   Combined transfer gain remains uncertain",
        loc="left",
        weight="bold",
        pad=11,
    )
    ax.text(
        0.03,
        0.025,
        "Only 1 of 25 order groups has both labels.\nIntervals omit training-fit and tree uncertainty.",
        transform=ax.transAxes,
        fontsize=9,
        color=grey,
        va="bottom",
    )
    fig.suptitle(
        "Avian lumbosacral anatomy: a perching association, limited functional evidence",
        fontsize=15,
        weight="bold",
        x=0.05,
        ha="left",
        y=0.98,
    )
    fig.text(
        0.05,
        0.013,
        "Data: Stanchak et al. 2020 (original CT area profiles, author lifestyle labels and tree); AVONET v7 (species mass and order groups).\nBony canal shape and housing size are distinct proxies. Neither measures glycogen, sensory activity or balance performance.",
        fontsize=9,
        color=grey,
        va="bottom",
    )
    fig.subplots_adjust(
        left=0.13, right=0.97, top=0.91, bottom=0.125, wspace=0.48, hspace=0.58
    )
    fig.savefig(a.out, dpi=180, metadata={"Software": "plot_lso.py"})
    fig.savefig(
        a.out.with_suffix(".pdf"),
        metadata={"Creator": "plot_lso.py", "CreationDate": None, "ModDate": None},
    )
    plt.close(fig)


if __name__ == "__main__":
    main()

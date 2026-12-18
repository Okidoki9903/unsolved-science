#!/usr/bin/env python3
"""Make standalone scientific figures from measured phantom results."""

import argparse, json
from pathlib import Path
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

COLORS = {
    "standard_3p4ppm": "#b9652e",
    "fixed_room_3p5ppm": "#1f7891",
    "calibrated": "#233b6c",
}
LABELS = {
    "standard_3p4ppm": "Uncorrected 3.4 ppm",
    "fixed_room_3p5ppm": "Fixed 3.5 ppm",
    "calibrated": "Learned shift",
}
plt.rcParams.update(
    {
        "font.family": "DejaVu Sans",
        "font.size": 10,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.titlesize": 11,
        "figure.dpi": 150,
        "pdf.fonttype": 42,
    }
)


def plot(run_dir):
    result = json.loads((run_dir / "results/analysis.json").read_text())
    primary = result["results"]["primary_mean_magnitude"]
    fig, axes = plt.subplots(1, 3, figsize=(13, 3.75), constrained_layout=True)
    ax = axes[0]
    cal = primary["calibration"]
    delta = cal["delta_ppm"]
    x = np.array(cal["profile_delta_ppm"])
    y = np.array(cal["profile_sse"])
    ax.plot(x, y - y.min(), color=COLORS["calibrated"], label="Two mixture vials")
    null = result["pure_vial_null"]
    yn = np.array(null["sse"])
    ax.plot(
        null["delta_ppm"],
        yn - yn.min(),
        color="#888888",
        linestyle="--",
        label="Pure water + oil",
    )
    ax.axvline(delta, color=COLORS["calibrated"], alpha=0.7, linestyle=":")
    ax.axvline(0.1, color=COLORS["fixed_room_3p5ppm"], alpha=0.7, linestyle="--")
    ax.set(
        xlim=(0, 0.20),
        ylim=(-0.001, 0.08),
        xlabel="Common spectral shift δ (ppm)",
        ylabel="Profile SSE minus minimum",
        title="A  Calibration at Site 1 only",
    )
    ax.text(0.02, 0.075, f"Learned δ = {delta:.4f} ppm", fontsize=9, va="top")
    ax.legend(frameon=False, fontsize=8, loc="center right")
    ax = axes[1]
    sites = range(2, 7)
    for method in COLORS:
        rmse = [
            primary["summary"]["external_by_site"][str(s)][method]["rmse_pp"]
            for s in sites
        ]
        ax.plot(
            list(sites),
            rmse,
            "o-",
            color=COLORS[method],
            label=LABELS[method],
            linewidth=1.5,
            markersize=4,
        )
    ax.set(
        xticks=list(sites),
        xlabel="Held-out site",
        ylabel="RMSE against nominal PDFF (pp)",
        title="B  Five external sites / ten magnets",
        ylim=(0, 3.1),
    )
    ax.legend(frameon=False, fontsize=8, loc="upper left")
    ax = axes[2]
    fs = sorted(primary["summary"]["external_by_nominal_fraction"], key=float)
    for method in COLORS:
        err = [
            primary["summary"]["external_by_nominal_fraction"][f][method]["bias_pp"]
            for f in fs
        ]
        ax.plot(
            [float(f) * 100 for f in fs],
            err,
            "o-",
            color=COLORS[method],
            label=LABELS[method],
            linewidth=1.3,
            markersize=4,
        )
    ax.axhline(0, color="#999999", linewidth=0.8)
    ax.set(
        xlabel="Held-out nominal PDFF (%)",
        ylabel="Mean signed PDFF error (pp)",
        title="C  Bias depends on vial fraction",
    )
    fig.savefig(run_dir / "figures/phantom_validation.png", dpi=220)
    plt.close(fig)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("run_dir", type=Path)
    args = p.parse_args()
    (args.run_dir / "figures").mkdir(exist_ok=True)
    plot(args.run_dir)

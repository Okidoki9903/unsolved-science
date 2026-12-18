#!/usr/bin/env python3
from pathlib import Path
import json
import numpy as np
import pandas as pd
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

import argparse

parser = argparse.ArgumentParser(
    description="Render the three eggshell thermal comparisons."
)
parser.add_argument("folder", type=Path)
root = parser.parse_args().folder
r = json.loads((root / "results/results.json").read_text())
train = pd.read_csv(root / "results/paired_training_eggs.csv")
test = pd.read_csv(root / "results/heldout_chicken_predictions.csv")
colors = {
    "white": "#87939D",
    "blue": "#278E9B",
    "lightbrown": "#C88E58",
    "darkbrown": "#80532D",
}
labels = {
    "white": "White",
    "blue": "Blue-green",
    "lightbrown": "Light brown",
    "darkbrown": "Dark brown",
}
fig, axes = plt.subplots(1, 3, figsize=(15, 5.1))
a, b, c = axes
coef = r["models"]["brightness"]["coefficients"]
y = train.paired_temp_diff - coef["mass"] * train.mass
for cl in colors:
    mask = train["eggshell.color"] == cl
    a.scatter(
        train.loc[mask, "brightness"],
        y[mask],
        s=30,
        color=colors[cl],
        alpha=0.85,
        label=labels[cl],
        edgecolors="white",
        linewidths=0.35,
    )
xx = np.linspace(train.brightness.min() - 0.1, train.brightness.max() + 0.1, 100)
a.plot(xx, coef["intercept"] + coef["brightness"] * xx, color="#253545", lw=1.4)
a.set_xlabel("Brightness (author-standardized units)")
a.set_ylabel("Sun minus dark-room contrast, mass-adjusted (°C)")
a.set_title("Paired conditions in 48 eggs", fontsize=11)
a.text(
    0.03,
    0.03,
    "Brightness slope −1.28°C per unit\nConditional 95% CI −1.52 to −1.06",
    transform=a.transAxes,
    fontsize=9,
    va="bottom",
)
for cl in colors:
    mask = test["eggshell.color"] == cl
    b.scatter(
        test.loc[mask, "temp.diff"],
        test.loc[mask, "prediction_brightness"],
        color=colors[cl],
        s=32,
        alpha=0.85,
        edgecolors="white",
        linewidths=0.35,
    )
lo = min(test["temp.diff"].min(), test.prediction_brightness.min()) - 0.3
hi = max(test["temp.diff"].max(), test.prediction_brightness.max()) + 0.3
b.plot([lo, hi], [lo, hi], ls="--", lw=1, color="#89939B")
b.set_xlim(lo, hi)
b.set_ylim(lo, hi)
b.set_xlabel("Observed ambient-start contrast (°C)")
b.set_ylabel("Frozen model prediction (°C)")
b.set_title("Predictions for 44 held-out eggs", fontsize=11)
b.text(
    0.03,
    0.97,
    "Brightness + mass RMSE 0.57°C\nColour class alone 0.72°C\nMass alone 1.43°C",
    transform=b.transAxes,
    fontsize=9,
    va="top",
)
points = r["interior_surface_check"]["time_stratified_contrasts"]
tt = [p["time_minutes"] for p in points]
c.plot(
    tt,
    [p["surface_brown_minus_white"] for p in points],
    marker="o",
    color="#A45D35",
    label="Shell surface",
    lw=1.5,
)
c.plot(
    tt,
    [p["interior_brown_minus_white"] for p in points],
    marker="s",
    color="#277B9A",
    label="Egg interior",
    lw=1.5,
)
c.set_ylim(-0.25, 5.65)
c.set_xticks(tt)
c.set_xlabel("Minutes in sun (different eggs at each time)")
c.set_ylabel("Brown minus white contrast (°C)")
c.set_title("Surface and interior in 24 eggs", fontsize=11)
c.text(
    0.03,
    0.96,
    "Mean surface excess 2.94°C\nConditional 95% CI 2.53 to 3.35",
    transform=c.transAxes,
    fontsize=9,
    va="top",
)
core_handles, core_labels = c.get_legend_handles_labels()
for ax in axes:
    ax.spines[["top", "right"]].set_visible(False)
    ax.grid(alpha=0.12)
fig.suptitle(
    "How eggshell appearance predicts temperature differences",
    fontsize=15,
)
handles, legend_labels = a.get_legend_handles_labels()
fig.legend(
    handles,
    legend_labels,
    loc="lower center",
    bbox_to_anchor=(0.34, 0.065),
    ncol=4,
    frameon=False,
    fontsize=9,
)
fig.legend(
    core_handles,
    core_labels,
    loc="lower center",
    bbox_to_anchor=(0.83, 0.065),
    ncol=2,
    frameon=False,
    fontsize=9,
)
fig.text(
    0.015,
    0.02,
    "Wisocki et al. measured the eggs in one location. Intervals resample eggs within the recorded colour and exposure groups.",
    fontsize=9,
    color="#4C5861",
)
fig.tight_layout(rect=[0, 0.13, 1, 0.94])
fig.savefig(root / "thermal_benchmark.png", dpi=180)

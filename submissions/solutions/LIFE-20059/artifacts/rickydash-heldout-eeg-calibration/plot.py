"""Show the distribution of paired calibration effects in the held-out participants."""
import csv
import json
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import FuncFormatter

p = Path(__file__).resolve().parent
scores = list(csv.DictReader((p / "results/participants.csv").open()))
results = json.loads((p / "results/results.json").read_text())
keys = ["eyes_open", "eyes_closed", "task_unlabeled"]
labels = ["Eyes-open rest", "Eyes-closed rest", "Unlabeled task"]
fig, ax = plt.subplots(figsize=(8.7, 4.2), layout="constrained")
rng = np.random.default_rng(20261202)
for y, key in enumerate(keys[::-1]):
    changes = [100 * (float(r[key]) - float(r["uncalibrated"])) for r in scores]
    ax.scatter(changes, y + rng.uniform(-0.13, 0.13, len(scores)), s=23,
               color="#47798a", alpha=0.36, edgecolor="none", zorder=2)
    contrast = results["paired_contrasts"][key + "_minus_uncalibrated"]
    mean = 100 * contrast["mean"]
    lo, hi = np.array(contrast["ci95"]) * 100
    ax.plot([lo, hi], [y + 0.22, y + 0.22], lw=3, color="#803c15", solid_capstyle="round")
    ax.scatter([mean], [y + 0.22], marker="D", s=37, color="#803c15", zorder=3)
ax.axvline(0, color="#404a52", lw=1, linestyle="--")
ax.set_yticks([0.06, 1.06, 2.06], labels[::-1])
ax.set_ylim(-0.36, 2.62)
ax.xaxis.set_major_formatter(FuncFormatter(lambda x, pos: f"{x:+.0f}" if x else "0"))
ax.set_xlabel("Change in balanced accuracy from no calibration (percentage points)")
ax.set_title("A minute of calibration helped some EEG users and hurt others", loc="left", fontsize=15, pad=21)
ax.text(0, 1.012, "Dots show 36 people. Diamonds and bars show the mean and its paired 95% bootstrap interval.",
        transform=ax.transAxes, color="#46535b", fontsize=9.3, va="bottom")
ax.spines[["left", "right", "top"]].set_visible(False)
ax.tick_params(axis="y", length=0)
ax.grid(axis="x", color="#e5e9ed", lw=0.7)
ax.set_axisbelow(True)
fig.savefig(p / "calibration-effects.png", dpi=180, bbox_inches="tight", facecolor="white")

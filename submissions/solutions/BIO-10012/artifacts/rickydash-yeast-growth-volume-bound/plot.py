"""Plot the measured division volumes, growth rates and the limiting comparison."""
import csv
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

p = Path(__file__).resolve().parent
with (p / "results/culture_means.csv").open() as data:
    rows = list(csv.DictReader(data))
styles = {
    "glucose": ("o", "#24746d", "Glucose titration"),
    "ammonium": ("s", "#386ba3", "Ammonium titration"),
    "nitrogen source": ("^", "#76558f", "Nitrogen source"),
    "cycloheximide": ("D", "#b85727", "Translation inhibition"),
    "base medium": ("X", "#222a30", "Base medium"),
}
fig, ax = plt.subplots(figsize=(8.4, 4.8), layout="constrained")
for group, (marker, color, title) in styles.items():
    here = [r for r in rows if r["modulation"] == group]
    ax.scatter([float(r["rate_per_hour"]) for r in here], [float(r["mean_volume"]) for r in here],
               marker=marker, c=color, s=48, edgecolors="white", linewidths=0.5, label=title, zorder=3)
for key, delta in (("cycloheximide_6", (8, 4)), ("ammonium_5", (8, -13))):
    r = next(x for x in rows if x["culture_id"] == key)
    x, y = float(r["rate_per_hour"]), float(r["mean_volume"])
    ax.scatter([x],[y], s=115, facecolors="none", edgecolors="#202a32", lw=0.9)
    ax.annotate(f"{y:.1f} µm³", (x,y), xytext=delta, textcoords="offset points", fontsize=10)
ax.set_xlabel("Measured population growth rate (per hour)")
ax.set_ylabel("Mean cell volume at septation (µm³)")
ax.set_title("Slower-growing fission yeast can divide at a larger volume", loc="left", fontsize=15, pad=14)
ax.legend(ncol=2, frameon=False, fontsize=9, loc="upper left")
ax.set_ylim(42, 229)
ax.spines[["top", "right"]].set_visible(False)
ax.grid(axis="y", color="#e8ebee", lw=0.7)
ax.set_axisbelow(True)
fig.savefig(p/"division-volume.png", dpi=180, bbox_inches="tight", facecolor="white")

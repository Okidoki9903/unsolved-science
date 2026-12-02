"""Plot one paired mean error change per held-out flight."""

import csv
from pathlib import Path
import sys
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main(dest):
    with (dest / "per-flight.csv").open() as f:
        rows = list(csv.DictReader(f))
    fig, axes = plt.subplots(1, 2, figsize=(8.5, 4), sharey=True, layout="constrained")
    for ax, h in zip(axes, (2, 4), strict=True):
        for x, (camp, name) in enumerate([("D1", "Budapest"), ("D2", "Oxford")]):
            r = {
                (s["flight"], s["model"]): float(s["error_deg"])
                for s in rows
                if s["campaign"] == camp and int(s["horizon"]) == h
            }
            flights = sorted({key[0] for key in r})
            for where, method, col in [
                (-0.12, "companions", "#206565"),
                (0.12, "time_shift", "#ac7141"),
            ]:
                v = np.array([r[key, "geometry"] - r[key, method] for key in flights])
                ax.scatter(
                    x + where + np.linspace(-0.055, 0.055, len(v)),
                    np.sort(v),
                    s=18,
                    alpha=0.72,
                    color=col,
                )
                ax.plot(
                    [x + where - 0.08, x + where + 0.08],
                    [v.mean()] * 2,
                    color=col,
                    lw=3,
                )
        ax.axhline(0, color="0.4", lw=0.8)
        ax.set(
            xticks=[0, 1],
            xticklabels=["Budapest", "Oxford"],
            xlim=(-0.42, 1.42),
            title=f"Target begins {h} seconds later",
        )
        ax.spines[["top", "right"]].set_visible(False)
        ax.grid(axis="y", alpha=0.14)
    axes[0].set_ylabel("Reduction in angular error (degrees)")
    for name, col in [
        ("Aligned companion motion", "#206565"),
        ("Time-shifted control", "#ac7141"),
    ]:
        axes[1].scatter([], [], s=22, label=name, color=col)
    fig.legend(loc="outside lower center", ncols=2, frameon=False)
    fig.savefig(dest / "held-out-flight-gains.png", dpi=160)
    plt.close(fig)


if __name__ == "__main__":
    main(Path(sys.argv[1]))

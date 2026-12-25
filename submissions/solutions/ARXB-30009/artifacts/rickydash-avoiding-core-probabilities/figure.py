"""Plot the exact sparse-ensemble probability floor and the archive's 40-node cycle."""

import json
from pathlib import Path
import sys
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main(p):
    source = json.loads((p / "archive-counts.json").read_text())
    floors = json.loads((p / "ensemble-bounds.json").read_text())
    periods = json.loads((p / "archive-periods.json").read_text())
    run = next(a for a in periods if a["N"] == 40 and a["K"] == 2)
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(10.6, 4.1), layout="constrained")
    ref = sorted(
        [a for a in floors if a["K"] == 2 and a["N"] <= 40], key=lambda a: a["N"]
    )
    obs = sorted(
        [a for a in source if a["K"] == 2 and 4 <= a["N"] <= 40], key=lambda a: a["N"]
    )
    ax.plot(
        [a["N"] for a in ref],
        [a["model_probability_floor_percent"] for a in ref],
        color="#1b796a",
        lw=2,
        label="Proved probability floor",
    )
    ax.scatter(
        [a["N"] for a in obs],
        [a["percent"] for a in obs],
        s=22,
        facecolor="white",
        edgecolor="#ae5733",
        label="All archived rows",
        zorder=3,
    )
    ax.scatter(
        [40],
        [run["one_pass_rate_percent"]],
        s=45,
        marker="D",
        color="#244964",
        label="Repeated cohorts counted once",
        zorder=4,
    )
    ax.set(
        yscale="log",
        xlabel="Nodes in the network",
        ylabel="Networks with motif avoidance (%)",
        title="A   Networks with two inputs per node",
        xlim=(2, 43),
    )
    ax.legend(loc="upper right", frameon=False, fontsize=8)
    # Counts are taken from the observed terminal flag of every archived network.
    # Accumulate the actual sequence only at representative indices to keep the artifact small.
    curve = json.loads((p / "positive-discovery.json").read_text())
    pts = np.array(curve["trajectory"])
    bx.plot(pts[:, 0] / 1e6, pts[:, 1], color="#244964", lw=2)
    bx.axvspan(
        run["one_pass_rows"] / 1e6, run["rows"] / 1e6, color="#c77a38", alpha=0.13
    )
    bx.axvline(run["one_pass_rows"] / 1e6, ls="--", color="#ab5d2c", lw=1.2)
    bx.text(49, 430, "Repeated cohorts", ha="center", fontsize=9, color="#8b4925")
    bx.scatter(
        [run["one_pass_rows"] / 1e6],
        [run["one_pass_positive"]],
        s=35,
        color="#1b796a",
        zorder=3,
    )
    bx.set(
        xlabel="Networks logged (millions)",
        ylabel="Cumulative positive rows",
        title="B   The 40-node experiment",
        xlim=(0, 80),
        ylim=(-20, 1050),
    )
    for a in [ax, bx]:
        a.spines[["top", "right"]].set_visible(False)
        a.grid(axis="y", alpha=0.14)
        a.title.set_fontsize(11)
        a.title.set_ha("left")
        a.title.set_position((0, 1))
    fig.savefig(
        p / "rarity-and-repetition.png", dpi=170, metadata={"Software": "Matplotlib"}
    )
    plt.close(fig)


if __name__ == "__main__":
    main(Path(sys.argv[1]))

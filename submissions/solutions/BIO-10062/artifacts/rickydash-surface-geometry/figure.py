"""Show the station-to-station variability in trace geometry and prediction errors."""

import json
from pathlib import Path
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def draw(out):
    d = json.loads((out / "results.json").read_text())
    p = d["primary"]
    fig, (left, right) = plt.subplots(
        1, 2, figsize=(10.5, 4.8), gridspec_kw={"width_ratios": [1, 1.1]}
    )
    fig.subplots_adjust(left=0.13, right=0.98, top=0.77, bottom=0.19, wspace=0.31)
    fig.suptitle(
        "How opening count changes with trace width",
        x=0.035,
        y=0.965,
        ha="left",
        fontweight="bold",
        fontsize=18,
    )
    fig.text(
        0.036,
        0.875,
        "437 modern Paleodictyon traces in 385 photographs from four occupied Aleutian stations",
        fontsize=10,
        color="#505C65",
    )
    left.axvline(1, lw=0.9, ls="--", c="#888888")
    left.axvline(2, lw=0.9, ls="--", c="#888888")
    ys = np.array([4, 3, 2, 1])
    color = "#17736D"
    left.scatter(p["per_station"], ys, c=color, s=38, zorder=3)
    aggregate = p["pooled"]
    ci = d["bootstrap"]["100"]["slope95"]
    left.errorbar(
        aggregate,
        0,
        xerr=[[aggregate - ci[0]], [ci[1] - aggregate]],
        fmt="D",
        c="#242C36",
        capsize=3,
        lw=2,
    )
    left.set_yticks(
        [4, 3, 2, 1, 0],
        ["Station 4", "Station 8", "Station 12", "Station 14", "Pooled"],
    )
    left.set_xlim(0, 2.2)
    left.set_ylim(-0.6, 4.5)
    left.set_xticks([0, 0.5, 1, 1.5, 2])
    left.set_xlabel("Within-station log–log slope")
    left.set_title("Opening count versus width", loc="left", fontsize=12, pad=10)
    names = [
        "Constant count",
        "Width to power 1",
        "Width to power 2",
        "Fitted exponent",
    ]
    vals = [p["heldout"][k] for k in ["constant", "linear_size", "area", "free"]]
    y = np.arange(4)[::-1]
    right.barh(y, vals, height=0.53, color=["#8997A1", color, "#A95431", "#445D75"])
    for v, i in zip(vals, y):
        right.text(v + 0.005, i, f"{v:.3f}", va="center", fontsize=9)
    right.set_xlim(0, 0.362)
    right.set_yticks(y, names)
    right.set_xticks([0, 0.1, 0.2, 0.3])
    right.set_xlabel("Held-out RMSE (natural log openings)")
    right.set_title("Four stations weighted equally", loc="left", fontsize=12, pad=10)
    for ax in (left, right):
        ax.spines[["top", "right", "left"]].set_visible(False)
        ax.tick_params(axis="both", length=0)
        ax.grid(axis="x", alpha=0.16)
        ax.set_axisbelow(True)
    fig.text(
        0.035,
        0.035,
        "Pooled interval resamples blocks of 100 consecutive image numbers within the same station.",
        fontsize=8,
        color="#505C65",
    )
    fig.savefig(
        out / "surface-scaling.png",
        dpi=155,
        facecolor="white",
        metadata={"Software": "Matplotlib"},
    )
    plt.close(fig)


if __name__ == "__main__":
    draw(Path(sys.argv[1]))

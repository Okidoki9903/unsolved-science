"""Plot held-region site forecasts and the sampling effect within fixed assemblages."""

import argparse
from pathlib import Path

import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter
import numpy as np
import pandas as pd


def main(folder):
    results = pd.read_csv(folder / "forecasts.csv")
    primary = results[results.scenario == "primary"]
    rare = pd.read_csv(folder / "rarefaction.csv").sort_values("factor")
    fig, axes = plt.subplots(1, 2, figsize=(10.5, 4.3), layout="constrained")
    ax = axes[0]
    bounds = [
        min(primary.observed.min(), primary.cold_moisture.min()) - 0.1,
        max(primary.observed.max(), primary.cold_moisture.max()) + 0.1,
    ]
    ax.plot(bounds, bounds, color="0.5", ls="--", lw=1)
    ax.scatter(
        primary.observed,
        primary.cold_moisture,
        s=17,
        c="#17635f",
        alpha=0.52,
        linewidths=0,
        rasterized=True,
    )
    ax.set(
        xlim=bounds,
        ylim=bounds,
        xlabel="Observed 90th-percentile area (cm²)",
        ylabel="Predicted 90th-percentile area (cm²)",
        title="Upper leaf sizes at 351 held-out sites",
    )
    formatter = FuncFormatter(lambda x, _: f"{10**x:g}")
    ticks = np.arange(np.ceil(bounds[0]), np.floor(bounds[1]) + 1)
    ax.set_xticks(ticks)
    ax.set_yticks(ticks)
    ax.xaxis.set_major_formatter(formatter)
    ax.yaxis.set_major_formatter(formatter)
    ax.set_aspect("equal", adjustable="box")
    ax = axes[1]
    y = np.arange(1, len(rare) + 1) / len(rare)
    ax.step(
        np.r_[1, rare.factor.to_numpy()],
        np.r_[0, y],
        where="post",
        lw=2.1,
        color="#8e5126",
    )
    med = rare.factor.median()
    ax.scatter([med], [0.5], s=31, color="#8e5126", zorder=3)
    ax.annotate(
        f"Median {med:.2f}×", (med, 0.5), xytext=(10, -18), textcoords="offset points"
    )
    ax.set(
        xlabel="Increase in expected maximum on the geometric scale\n(40 species sampled versus 10)",
        ylabel="Cumulative fraction of sites",
        ylim=(-0.035, 1.06),
        title="Same assemblages at 63 sites",
    )
    for ax in axes:
        ax.spines[["right", "top"]].set_visible(False)
        ax.set_axisbelow(True)
        ax.grid(axis="y", alpha=0.19)
    fig.savefig(folder / "leaf-size-results.png", dpi=180, facecolor="white")
    plt.close(fig)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("results", type=Path)
    main(p.parse_args().results)

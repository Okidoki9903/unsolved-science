"""Draw whole-line pulse profiles and show the kernel-dependent peak correction."""

import json
from pathlib import Path
import sys
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main(p):
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(9.8, 3.9), layout="constrained")
    prof = json.loads((p / "profiles.json").read_text())
    for key, col in [("0.5", "#23576b"), ("0.75", "#16826e"), ("0.9", "#ba622c")]:
        pts = np.array(prof[key])
        x, v = pts.T
        ax.plot(
            np.r_[-x[:0:-1], x], np.r_[v[:0:-1], v], color=col, label=f"λ = {key}", lw=2
        )
    ax.axhline(1, color="#555555", ls=":", lw=1)
    ax.set(
        xlim=(-10, 10),
        ylim=(0.78, 6.3),
        xlabel="Distance from peak  (x/R)",
        ylabel="Density / background",
        title="A   Exponential perception",
    )
    ax.legend(frameon=False)
    rows = json.loads((p / "near_threshold.json").read_text())
    for k, col, label in [
        ("top-hat", "#23576b", "Uniform"),
        ("gaussian", "#16826e", "Gaussian"),
        ("exponential", "#ba622c", "Exponential"),
    ]:
        g = sorted(
            (r for r in rows if r["kernel"] == k), key=lambda r: r["one_minus_lambda"]
        )
        bx.plot(
            [r["one_minus_lambda"] for r in g],
            [r["scaled_peak_first_correction_observed"] for r in g],
            color=col,
            lw=1.5,
            marker="o",
            ms=4,
            label=label,
        )
        bx.scatter(
            0,
            g[0]["scaled_peak_first_correction_theory"],
            s=40,
            facecolor="white",
            edgecolor=col,
            zorder=4,
        )
    bx.set(
        xlabel="Distance below threshold  (δ = 1 − λ)",
        ylabel="Peak correction  [(w(0)/a − 1 − 3δ) / δ²]",
        title="B   First difference between perception rules",
        xlim=(-0.005, 0.096),
    )
    bx.legend(frameon=False, loc="upper left")
    for a in [ax, bx]:
        a.spines[["right", "top"]].set_visible(False)
        a.grid(axis="y", alpha=0.14)
        a.title.set_fontsize(11)
        a.title.set_ha("left")
        a.title.set_position((0, 1))
    fig.savefig(p / "wave-shapes.png", dpi=170, metadata={"Software": "Matplotlib"})
    plt.close(fig)


if __name__ == "__main__":
    main(Path(sys.argv[1]))

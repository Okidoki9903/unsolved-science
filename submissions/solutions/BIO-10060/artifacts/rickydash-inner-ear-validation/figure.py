"""Plot apparent and held-out accuracy with reference values for shuffled habitats."""

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter


def draw(hist, perm, validation, out):
    fig, axes = plt.subplots(1, 2, figsize=(10.4, 4.0), sharey=True)
    names = ["Original fit", "One species held out", "Close relatives held out"]
    for ax, (year, record) in zip(axes, hist.items()):
        close = validation[f"{year}_all_labelled"]["1"]["historical_metric"]
        values = [
            record["apparent"]["accuracy"],
            record["leave_one_out"]["accuracy"],
            close["accuracy"],
        ]
        n = record["apparent"]["n"]
        for j, (v, section) in enumerate(
            zip(values, ["apparent", "leave_one_out", None])
        ):
            ax.plot([0, v], [j, j], lw=2.5, color="#b9c6bf", zorder=0)
            ax.scatter([v], [j], s=78, color="#215e50", zorder=3)
            ax.text(
                v + (0.023 if v < 0.87 else -0.023),
                j - 0.13,
                f"{round(v * n)}/{n}",
                ha="left" if v < 0.87 else "right",
                fontsize=9,
                color="#174f45",
                weight="bold",
            )
            if section:
                data = perm[year][section]
                lo, hi = data["quantiles_025_975"]
                ax.plot([lo / n, hi / n], [j + 0.18] * 2, color="#945f3a", lw=2.3)
                ax.scatter(
                    [data["median"] / n],
                    [j + 0.18],
                    marker="D",
                    s=25,
                    color="#945f3a",
                    zorder=4,
                )
        ax.set_title(f"{year} reference set", loc="left", weight="bold", fontsize=13)
        ax.set_xlim(0, 1.045)
        ax.set_ylim(2.45, -0.44)
        ax.xaxis.set_major_formatter(PercentFormatter(1))
        ax.set_xticks([0, 0.25, 0.5, 0.75, 1])
        ax.set_xlabel("Correct habitat classifications")
        ax.grid(axis="x", alpha=0.16)
        ax.spines[["top", "right", "left"]].set_visible(False)
        ax.tick_params(axis="y", length=0)
    axes[0].set_yticks(range(3), labels=names)
    fig.text(
        0.5,
        0.015,
        "Brown diamonds and lines show the median and central 95% of random label permutations.",
        ha="center",
        fontsize=9,
        color="#784d31",
    )
    fig.tight_layout(rect=(0, 0.06, 1, 1), w_pad=2)
    fig.savefig(
        out / "habitat-validation.png",
        dpi=175,
        metadata={"Software": "Snake inner-ear validation"},
    )
    plt.close(fig)

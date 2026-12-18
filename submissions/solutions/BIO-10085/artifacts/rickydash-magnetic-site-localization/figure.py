"""Show the worst-case location bound and temporal transfer of site signatures."""

import json
from pathlib import Path
import sys
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def plot(p):
    loc = json.loads((p / "localization.json").read_text())
    tmp = json.loads((p / "template-transfer.json").read_text())
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(10.4, 4.1), layout="constrained")
    for year, col, sty, label in [
        (False, "#be6b31", "--", "Year hidden"),
        (True, "#215b6e", "-", "Year known"),
    ]:
        x = next(
            a
            for a in loc["scenarios"]
            if a["occupied_only"] and a["year_available"] == year
        )["all_error_curve_breakpoints"]
        step = [a for a in x if a["threshold_nT"] <= 250]
        ax.step(
            [0, *[a["threshold_nT"] for a in step], 250],
            [0, *[a["minimax_error_km"] for a in step], step[-1]["minimax_error_km"]],
            where="post",
            label=label,
            color=col,
            linestyle=sty,
            lw=2,
        )
    ax.scatter(
        10,
        loc["same_year_pair_witness_at_10nT"]["geographic_distance_km"] / 2,
        color="#215b6e",
        s=29,
        zorder=4,
    )
    ax.set(
        xlabel="Allowed field-reading error (nT)",
        ylabel="Smallest possible worst location error (km)",
        xlim=(0, 250),
        ylim=(-2, 63),
        title="A   Distinguishing occupied sites",
    )
    ax.legend(frameon=False, loc="lower right")
    for mode, col, label in [
        ("reference_corrected", "#16826e", "Regional drift corrected"),
        ("matched_frozen", "#a65331", "Uncorrected"),
    ]:
        arr = [a for a in tmp["results"] if a["mode"] == mode]
        bx.plot(
            [a["lag_years"] for a in arr],
            [100 * a["site_accuracy"] for a in arr],
            marker="o",
            color=col,
            label=label,
            lw=2,
        )
    bx.set(
        xlabel="Age of the reference map (years)",
        ylabel="Correct site assignments (%)",
        xticks=[1, 3, 5, 10, 14],
        ylim=(0, 105),
        title="B   Reusing old site signatures",
    )
    bx.legend(frameon=False, loc="center right")
    for a in [ax, bx]:
        a.spines[["top", "right"]].set_visible(False)
        a.grid(axis="y", alpha=0.14)
        a.title.set_fontsize(11)
        a.title.set_ha("left")
        a.title.set_position((0, 1))
    fig.savefig(
        p / "magnetic-localization.png", dpi=170, metadata={"Software": "Matplotlib"}
    )
    plt.close(fig)


if __name__ == "__main__":
    plot(Path(sys.argv[1]))

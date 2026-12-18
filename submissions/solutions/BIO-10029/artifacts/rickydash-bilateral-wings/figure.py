"""Plot repeatable wing-size difference and the fraction removed by matching flies."""

import argparse
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def main(out):
    d = json.loads((out / "results.json").read_text())
    primary = d["drosophila"]["size_both_magnifications"]["equal_group_weight"]
    shape = d["drosophila"]["shape_48_points"]["equal_group_weight"]
    external = list(d["sepsis_size"]["groups"].items())
    fig, (a, b) = plt.subplots(
        1, 2, figsize=(11.3, 4.6), gridspec_kw={"width_ratios": [1, 1.2]}
    )
    fig.subplots_adjust(left=0.14, right=0.98, top=0.76, bottom=0.22, wspace=0.66)
    fig.suptitle(
        "How closely do the two wings of one fly agree?",
        fontsize=16,
        fontweight="bold",
        y=0.96,
    )
    teal, orange = "#08746e", "#b75128"
    series = [
        ("D. melanogaster", primary),
        ("S. fulgens", external[0][1]),
        ("S. punctum", external[1][1]),
    ]
    for i, (name, r) in enumerate(series):
        y = 2 - i
        x1 = 100 * r["paired_repeatable_rms"]
        x2 = 100 * r["unrelated_repeatable_rms"]
        a.plot([x1, x2], [y, y], color="#b9c7cb", lw=2, zorder=1)
        a.scatter(
            [x1], [y], color=teal, s=48, zorder=2, label="Same fly" if i == 0 else None
        )
        a.scatter(
            [x2],
            [y],
            facecolor="white",
            edgecolor=orange,
            lw=2,
            s=48,
            zorder=2,
            label="Different flies" if i == 0 else None,
        )
        a.text(x2 + 0.55, y, f"{x2:.1f}", va="center", fontsize=9, color="#864527")
        a.text(
            x1 + 0.0,
            y + 0.13,
            f"{x1:.2f}",
            va="bottom",
            ha="center",
            fontsize=9,
            color=teal,
        )
    a.set_yticks([2, 1, 0], [q[0] for q in series], fontstyle="italic")
    a.set_xlim(-0.6, 18)
    a.set_ylim(-0.43, 2.48)
    a.set_xlabel("RMS difference in log size × 100")
    a.set_title("Repeatable size difference", loc="left", weight="bold", fontsize=12)
    a.legend(
        loc="upper left",
        bbox_to_anchor=(-0.02, -0.22),
        frameon=False,
        ncols=2,
        fontsize=9,
    )
    data = [
        ("Size · all settings", primary),
        (
            "Size · usual settings",
            d["posthoc_settings"]["size_canonical_settings"]["equal_group_weight"],
        ),
        ("Shape · all settings", shape),
        (
            "Shape · usual settings",
            d["posthoc_settings"]["shape_canonical_settings"]["equal_group_weight"],
        ),
    ]
    for i, (lab, r) in enumerate(data):
        y = 3 - i
        lo, hi = r["bootstrap_95"]["percent_reduction"]
        color = teal if i < 2 else "#5e629a"
        b.plot([lo, hi], [y, y], color=color, lw=3)
        b.scatter([r["percent_reduction"]], [y], s=48, color=color)
    b.set_yticks([3, 2, 1, 0], [q[0] for q in data], fontsize=9)
    b.set_xlim(39, 103)
    b.set_ylim(-0.4, 3.5)
    b.set_xticks([40, 60, 80, 100])
    b.set_xlabel("Reduction in repeatable variance (%)")
    b.set_title(
        "Matching effect in D. melanogaster", loc="left", weight="bold", fontsize=12
    )
    for ax in [a, b]:
        ax.grid(axis="x", color="#dce3e5", linewidth=0.65)
        ax.set_axisbelow(True)
        ax.spines[["top", "right", "left"]].set_visible(False)
        ax.tick_params(axis="y", length=0)
    fig.text(
        0.985,
        0.045,
        "Intervals resample whole flies within stock and sex.",
        ha="right",
        fontsize=9,
        color="#4f5e66",
    )
    fig.savefig(out / "bilateral-agreement.png", dpi=165)
    plt.close(fig)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    main(p.parse_args().out)

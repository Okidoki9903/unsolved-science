"""Compare observed field-risk bounds and the separate natural-nest prediction."""

import json
from pathlib import Path
import sys
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def plot(results, out):
    par = json.loads((results / "partridge.json").read_text())
    natural = json.loads((results / "plover.json").read_text())
    fig, (a, b) = plt.subplots(
        1, 2, figsize=(12, 4.4), gridspec_kw={"width_ratios": [1.23, 1]}
    )
    a.set_title(
        "Spanish partridge experiment", loc="left", fontsize=13, fontweight="bold"
    )
    rows = [
        ("Any predator, assigned", "observed_all_attacks_per_assigned"),
        ("Any predator, retained", "observed_all_attacks_per_retained"),
        ("Birds, assigned", "potential_bird_attacks_per_assigned"),
        ("Birds, retained", "potential_bird_attacks_per_retained"),
        ("All nests fully exposed¹", "complete_exposure_if_missing_fates_arbitrary"),
    ]
    for i, (label, key) in enumerate(rows):
        x = [v["percentage_points"] for v in par[key]]
        a.plot(x, [i, i], color="#18756e", linewidth=3, marker="o", markersize=5)
    a.set_yticks(range(len(rows)), [x[0] for x in rows])
    a.invert_yaxis()
    a.axvline(0, color="#6b6b6b", lw=1, ls="--")
    a.set_xlabel("White minus brown predation risk (percentage points)", fontsize=10)
    a.set_xlim(-11, 28)
    b.set_title(
        "South African plover nests", loc="left", fontsize=13, fontweight="bold"
    )
    names = ["All predation", "Visual-predator subset"]
    for i, key in enumerate(
        ["all_predation_gap_over_0_days", "visual_predator_subset_gap_over_0_days"]
    ):
        rec = natural[key]
        interval = rec["nest_bootstrap_95"]
        b.plot(interval, [i, i], color="#955b34", linewidth=3, solid_capstyle="round")
        b.scatter(rec["concordance"], i, color="#955b34", s=37, zorder=3)
    b.axvline(0.5, color="#6b6b6b", lw=1, ls="--")
    b.set(yticks=[0, 1], yticklabels=names, xlim=(0.2, 0.8), ylim=(1.7, -0.7))
    b.set_xlabel("Fraction of nest pairs ordered correctly", fontsize=10)
    for ax in (a, b):
        ax.grid(axis="x", alpha=0.22)
        ax.set_axisbelow(True)
        ax.spines[["top", "right", "left"]].set_visible(False)
        ax.tick_params(axis="y", length=0)
    fig.text(
        0.025,
        0.05,
        "Left: exact bounds from the field counts.  ¹Potential outcomes after machinery losses.     Right: nest-bootstrap 95% intervals.",
        fontsize=9,
        color="#414141",
    )
    fig.subplots_adjust(top=0.85, bottom=0.27, wspace=0.72, left=0.17, right=0.98)
    fig.savefig(out, dpi=160, bbox_inches="tight", pad_inches=0.16)
    plt.close(fig)


if __name__ == "__main__":
    plot(Path(sys.argv[1]), Path(sys.argv[2]))

"""Show the unit of uncertainty and the measurement support for paired trends."""

import argparse
from datetime import date
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.dates as mdates
import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator


def main(folder):
    results = json.loads((folder / "results.json").read_text())
    audit = json.loads((folder / "verification.json").read_text())
    paired = results["paired"]
    r = paired["primary"]
    exact = audit["primary_exact_clinician_bootstrap"]["exact_percentile_95"]
    fig, (ax, support) = plt.subplots(
        2, 1, figsize=(9.2, 6.35), gridspec_kw={"height_ratios": [2.1, 1.0]}
    )
    fig.subplots_adjust(top=0.89, bottom=0.10, left=0.27, right=0.96, hspace=0.71)
    fig.suptitle(
        "Recorded temperature in repeated examinations",
        fontweight="bold",
        fontsize=16,
        y=0.97,
    )
    teal, orange = "#08736e", "#a64928"
    rows = [
        ("Same observer, method, season\n1,224 people · 6 clinicians", r),
        (
            "Also same age band\n783 people · 6 clinicians",
            paired["same_five_year_age_band"],
        ),
        (
            "Same calendar month\n524 people · 5 clinicians",
            paired["same_calendar_month"],
        ),
        (
            "At least two years apart\n629 people · 1 clinician",
            paired["minimum_two_years"],
        ),
        ("Observer may change\n3,322 people", paired["allow_different_observers"]),
    ]
    vals = []
    for i, (lab, v) in enumerate(rows):
        y = 4 - i
        lo, hi = v["interval_weighted_slope_person_bootstrap_95"]
        estimate = v["interval_weighted_slope_c_per_decade"]
        ax.plot(
            [lo, hi],
            [y, y],
            lw=4,
            color=teal,
            solid_capstyle="round",
            label="Resample people" if i == 0 else None,
        )
        ax.scatter(
            [estimate], [y], s=45, facecolor="white", edgecolor=teal, lw=2, zorder=3
        )
        vals.append(lab)
    ax.plot(
        exact,
        [4.28, 4.28],
        color=orange,
        lw=2.4,
        marker="|",
        ms=9,
        label="Resample all six clinician groups (primary)",
    )
    ax.scatter(
        [r["interval_weighted_slope_c_per_decade"]],
        [4.28],
        color=orange,
        s=25,
        zorder=3,
    )
    ax.axvline(0, color="#647481", ls="--", lw=1, alpha=0.75)
    ax.set_yticks([4, 3, 2, 1, 0], vals, fontsize=9)
    ax.set_ylim(-0.45, 4.70)
    ax.set_xlim(-3, 3)
    ax.set_xlabel(
        "Paired trend (°C per decade), with 95% resampling intervals", fontsize=10
    )
    ax.legend(loc="lower right", fontsize=8, frameon=False)
    ax.grid(axis="x", color="#dbe2e5", lw=0.65)
    ax.set_axisbelow(True)
    ranges = results["original_method_coverage"]
    for key, y, color in [("oral", 1, orange), ("tympanic", 0, teal)]:
        d = ranges[key]
        endpoints = [date.fromisoformat(d[k]) for k in ("earliest", "latest")]
        support.plot(endpoints, [y, y], color=color, linewidth=8, solid_capstyle="butt")
    support.set_yticks(
        [1, 0], ["Oral · 1,098 visits", "Tympanic · 15,732 visits"], fontsize=9
    )
    support.set_ylim(-0.45, 1.55)
    support.set_title(
        "Coverage in the complete-case archive",
        loc="left",
        fontsize=11,
        fontweight="bold",
    )
    support.set_xlabel("Calendar year", fontsize=10)
    support.xaxis.set_major_locator(mdates.YearLocator(4))
    support.xaxis.set_major_formatter(mdates.DateFormatter("%Y"))
    support.grid(axis="x", color="#dbe2e5", lw=0.65)
    for axis in (ax, support):
        axis.spines[["top", "right", "left"]].set_visible(False)
        axis.tick_params(axis="y", length=0)
    fig.savefig(folder / "matched-temperatures.png", dpi=165)
    plt.close(fig)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    main(p.parse_args().folder)

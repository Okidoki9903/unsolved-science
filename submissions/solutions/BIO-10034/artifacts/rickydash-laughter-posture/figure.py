"""Plot aggregate metric comparisons in the primary laughter MRI cohort."""

import json
from pathlib import Path
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def draw(out):
    r = json.loads((out / "results.json").read_text())
    fig, (a, b) = plt.subplots(
        1, 2, figsize=(10.1, 4.5), gridspec_kw={"width_ratios": [1.07, 1]}
    )
    fig.subplots_adjust(left=0.12, right=0.98, bottom=0.23, top=0.75, wspace=0.30)
    fig.suptitle(
        "Vocal-tract shape during spontaneous and voluntary laughter",
        fontsize=16.5,
        fontweight="bold",
        x=0.04,
        y=0.96,
        ha="left",
    )
    fig.text(
        0.043,
        0.865,
        "Five speakers, 41 laughter runs and 8,568 retained MRI frames including vowels",
        fontsize=10,
        color="#515962",
    )
    colors = ["#436C88", "#A35333"]
    labels = ["Manhattan", "Euclidean"]
    for i, m in enumerate(("L1", "L2")):
        d = r["distance_to_vowels"][m]
        v = d["geometric_mean"]
        l, u = d["whole_speaker_percentile95"]
        a.errorbar(
            v, 1 - i, xerr=[[v - l], [u - v]], fmt="o", capsize=5, color=colors[i], lw=2
        )
        a.text(v, 1 - i + 0.15, f"{v:.3f}", fontsize=9, ha="center")
    a.axvline(1, ls="--", lw=0.9, c="#777777")
    a.set_yticks([1, 0], labels)
    a.set_ylim(-0.42, 1.55)
    a.set_xlim(0.83, 1.64)
    a.set_xlabel("Spontaneous / voluntary distance ratio")
    a.set_title(
        "Distance to the speaker’s vowel posture", loc="left", fontsize=11.3, pad=12
    )
    x = np.array([0, 1])
    for i, m in enumerate(("L1", "L2")):
        vals = [
            r["run_matched_reused_balanced_accuracy"][m],
            r["heldout_run_balanced_accuracy"][m],
        ]
        b.bar(x + (i - 0.5) * 0.30, vals, width=0.28, color=colors[i], label=labels[i])
    b.axhline(0.5, ls="--", lw=0.9, c="#777777")
    b.set_xticks(x, ["Reuse full-data\ncentres", "Hold out whole\nrecording runs"])
    b.set(ylim=(0, 1), yticks=[0, 0.25, 0.5, 0.75, 1])
    b.set_ylabel("Balanced accuracy")
    b.set_title(
        "Classifying the recorded laughter condition", loc="left", fontsize=11.3, pad=12
    )
    b.legend(
        frameon=False,
        fontsize=8,
        ncol=2,
        loc="upper center",
        bbox_to_anchor=(0.5, -0.25),
    )
    for ax, axis in [(a, "x"), (b, "y")]:
        ax.spines[["top", "right", "left"]].set_visible(False)
        ax.tick_params(axis="both", length=0)
        ax.grid(axis=axis, alpha=0.15)
        ax.set_axisbelow(True)
    fig.text(
        0.038,
        0.053,
        "Intervals resample five whole speakers. A ratio of one denotes equal distances.",
        fontsize=8,
        color="#515962",
    )
    fig.savefig(
        out / "laughter-posture.png",
        dpi=155,
        facecolor="white",
        metadata={"Software": "Matplotlib"},
    )
    plt.close(fig)


if __name__ == "__main__":
    draw(Path(sys.argv[1]))

"""Plot aggregate errors from the longitudinal hand-preference study."""

import json
from pathlib import Path
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def draw(folder):
    result = json.loads((folder / "results.json").read_text())
    p = result["primary"]
    late = result["common_late_prediction"]
    fig, (a, b) = plt.subplots(
        1, 2, figsize=(10.2, 4.5), gridspec_kw={"width_ratios": [1.4, 1]}
    )
    fig.subplots_adjust(left=0.08, right=0.98, top=0.78, bottom=0.23, wspace=0.29)
    fig.suptitle(
        "How much does earlier hand use predict?",
        fontsize=19,
        fontweight="bold",
        x=0.075,
        ha="left",
        y=0.97,
    )
    base = "#8A98A0"
    early = "#206769"
    near = "#AA552C"
    x = np.arange(3)
    for idx, (key, label, color) in enumerate(
        [
            ("training_mean", "Training-wave mean", base),
            ("linear", "Infant hand use", early),
        ]
    ):
        values = [r["rmse"][key] for r in p["folds"]]
        a.bar(x + (idx - 0.5) * 0.32, values, width=0.30, label=label, color=color)
    a.set(
        xticks=x,
        xticklabels=[f"Wave {r['wave']}\n{r['children']} children" for r in p["folds"]],
    )
    a.legend(
        frameon=False,
        loc="upper left",
        bbox_to_anchor=(-0.02, -0.17),
        ncol=2,
        fontsize=9,
    )
    a.set_title(
        "Predicting bimanual use at 18–24 months", loc="left", fontsize=12, pad=12
    )
    vals = [
        late["months12_14"]["pooled"]["training_mean"]["rmse"],
        late["months12_14"]["pooled"]["linear"]["rmse"],
        late["months18_20"]["pooled"]["linear"]["rmse"],
    ]
    b.bar([0, 1, 2], vals, color=[base, early, near], width=0.64)
    b.set(
        xticks=[0, 1, 2],
        xticklabels=["Training\nmean", "Acquisition\n12–14 mo", "Bimanual\n18–20 mo"],
    )
    for idx, v in enumerate(vals):
        b.text(idx, v + 0.012, f"{v:.3f}", ha="center", fontsize=9)
    b.set_title(
        "Predicting bimanual use at 22–24 months", loc="left", fontsize=12, pad=12
    )
    a.set_ylabel("Held-out RMSE (hand index from −1 to +1)")
    for ax in (a, b):
        ax.set_ylim(0, 0.65)
        ax.set_yticks([0, 0.2, 0.4, 0.6])
        ax.grid(axis="y", alpha=0.18)
        ax.set_axisbelow(True)
        ax.spines[["top", "right", "left"]].set_visible(False)
        ax.tick_params(axis="both", length=0)
    fig.text(
        0.65,
        0.09,
        "Both predictors evaluated on the same 88 children.",
        fontsize=8,
        color="#53595C",
    )
    fig.savefig(
        folder / "hand-use-prediction.png",
        dpi=155,
        facecolor="white",
        metadata={"Software": "Matplotlib"},
    )
    plt.close(fig)


if __name__ == "__main__":
    draw(Path(sys.argv[1]))

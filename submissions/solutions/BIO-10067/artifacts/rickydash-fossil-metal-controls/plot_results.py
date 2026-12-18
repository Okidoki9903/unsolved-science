#!/usr/bin/env python3
from pathlib import Path
import json
import numpy as np
import pandas as pd
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch, Rectangle

root = Path(__file__).resolve().parent
r = json.loads((root / "results/results.json").read_text())
d = pd.read_csv(root / "results/xrf_curated.csv")
d["ratio"] = np.log10(d["Cu concentration"] / d["Zn concentration"])
retinal = next(
    s["selection"] for s in r["tissue_scenarios"] if s["scenario"] == "retinal"
)
modern = r["data_grain"]["modern_reference_classes"]
col = {"vertebrate": "#277394", "cephalopod": "#B56836", "unknown": "#333D47"}
order = [
    ("Dicentrachus labrax", "Modern bass", "vertebrate"),
    ("Loligo vulgaris", "Modern squid", "cephalopod"),
    ("Octopus vulgaris", "Modern octopus", "cephalopod"),
    ("Petromyzon marinus", "Modern lamprey", "vertebrate"),
    ("Knightia", "Fossil Knightia", "vertebrate"),
    ("Tetradontiformes", "Fossil tetraodontiform", "vertebrate"),
    ("Keuppia", "Fossil Keuppia", "cephalopod"),
    ("Mayomyzon", "Fossil Mayomyzon †", "vertebrate"),
    ("Gilpichthys", "Fossil Gilpichthys †", "vertebrate"),
    ("Tullimonstrum gregarium (CKGM", "Tully CKGM F 6426", "unknown"),
    ("Tullimonstrum gregarium (FMNH", "Tully FMNH PE 22061", "unknown"),
    ("Pohlsepia", "Pohlsepia (withheld)", "unknown"),
]
fig, (a, b) = plt.subplots(
    1, 2, figsize=(14.6, 6.8), gridspec_kw={"width_ratios": [1.18, 1]}
)
modern_values = []
for index, (prefix, label, clade) in enumerate(order):
    subset = d[d.taxon.str.startswith(prefix)]
    if prefix in retinal:
        subset = subset[subset.tissue.isin(retinal[prefix])]
    values = subset.ratio.to_numpy()
    assert len(values) == 3
    point = values.mean()
    a.hlines(index, values.min(), values.max(), color=col[clade], lw=1.6)
    a.scatter(
        [point],
        [index],
        s=45,
        marker="D" if clade == "unknown" else "o",
        facecolors="white" if clade == "unknown" else col[clade],
        edgecolors=col[clade],
        linewidths=1.3,
        zorder=4,
    )
    if prefix in modern:
        modern_values.append((modern[prefix], point))
centres = {
    cl: np.mean([x for c, x in modern_values if c == cl])
    for cl in ["vertebrate", "cephalopod"]
}
cut = 0.5 * sum(centres.values())
left = d.ratio.min() - 0.25
right = d.ratio.max() + 0.25
a.set_xlim(left, right)
a.axvline(cut, ls="--", lw=1, color="#6D7780")
a.axhline(3.5, color="#C9CED3", lw=0.8)
a.set_yticks(range(len(order)), [x[1] for x in order], fontsize=9)
a.invert_yaxis()
a.set_xlabel("log₁₀(Cu / Zn); bars show three-ROI range")
a.set_title("Retinal references: 4/4 modern, 1/3 core fossils", fontsize=11)
a.text(
    cut + 0.05,
    -0.6,
    "Modern boundary",
    fontsize=8,
    color="#626D76",
    rotation=90,
    va="top",
)
a.spines[["top", "right"]].set_visible(False)
a.grid(axis="x", alpha=0.12)
encodings = ["log_absolute4", "log_Cu_Zn", "log_ratios2", "centred_log_ratios4"]
methods = ["nearest_centroid", "ridge_LDA", "nearest_taxon"]
labels = [
    "Four log metals",
    "log(Cu/Zn)",
    "log(Cu/Zn) +\nlog(Fe/Ti)",
    "Centred log ratios",
]
for yi, enc in enumerate(encodings):
    for xi, method in enumerate(methods):
        s = next(
            z
            for z in r["setting_summaries"]
            if z["encoding"] == enc
            and z["model"] == method
            and z["scenario"] == "retinal"
        )
        targets = [
            v
            for k, v in s["unknown_proxy_assignments"].items()
            if k.startswith("Tullimonstrum")
        ]
        assert len(targets) == 2
        codes = [
            "V" if v == "vertebrate" else "C" if v == "cephalopod" else "?"
            for v in targets
        ]
        fill = (
            "#D9E8F0"
            if codes == ["V", "V"]
            else "#F0DDCC"
            if codes == ["C", "C"]
            else "#E7E8EB"
        )
        b.add_patch(
            Rectangle(
                (xi - 0.49, yi - 0.47),
                0.98,
                0.94,
                facecolor=fill,
                edgecolor="white",
                linewidth=1.4,
            )
        )
        b.text(
            xi,
            yi,
            f"Modern {s['modern_holdout_correct']}/4\nFossil {s['core_fossils_correct']}/3\nTully {','.join(codes)}",
            ha="center",
            va="center",
            fontsize=9.3,
            color="#24313C",
        )
b.set_xlim(-0.5, 2.5)
b.set_ylim(3.5, -0.5)
b.set_yticks(range(4), labels, fontsize=9)
b.set_xticks(range(3), ["Centroid", "Ridge LDA", "Nearest genus"], fontsize=9)
b.set_title("Representation changes the Tully proxy labels", fontsize=11)
b.spines[["top", "right", "left", "bottom"]].set_visible(False)
b.tick_params(length=0)
fig.text(
    0.835,
    0.915,
    "No setting got all three core fossils right (0/156)",
    ha="center",
    fontsize=9.3,
    color="#8D3F30",
)
fig.suptitle(
    "Eye-metal proxy: modern separation and fossil transfer are different tests",
    fontsize=15,
)
legend = [
    Patch(facecolor=col["vertebrate"], label="Source-assigned vertebrate"),
    Patch(facecolor=col["cephalopod"], label="Source-assigned cephalopod"),
]
fig.legend(
    handles=legend,
    loc="lower left",
    bbox_to_anchor=(0.045, 0.055),
    frameon=False,
    ncol=2,
    fontsize=9,
)
fig.text(
    0.59,
    0.085,
    "C = modern cephalopod proxy; V = modern vertebrate proxy.\nThese labels are not fossil-affinity probabilities.",
    fontsize=9,
    color="#3F4B55",
)
fig.text(
    0.04,
    0.02,
    "Original Rogers et al. measurements. † Expanded source-assigned controls. ROI ranges and repeated settings are sensitivity checks, not independent animals.",
    fontsize=8.5,
    color="#4A5660",
)
fig.subplots_adjust(left=0.17, right=0.98, bottom=0.21, top=0.85, wspace=0.55)
fig.savefig(root / "metal_proxy_benchmark.png", dpi=180)
fig.savefig(root / "metal_proxy_benchmark.svg")

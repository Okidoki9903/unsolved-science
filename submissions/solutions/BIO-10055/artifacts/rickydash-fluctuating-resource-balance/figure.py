"""Draw the two all-resource dominance certificates in the measured plankton triples."""

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from traits import read_traits


def draw(fits, certificates, out):
    fig, axes = plt.subplots(1, 2, figsize=(11.4, 4.8))
    colors = ("#526c9c", "#ae6843", "#143e35")
    for ax, (resource, cert) in zip(axes, certificates.items()):
        curves = {c.name: c for c in read_traits(fits, resource)}
        a, b, c = [curves[n] for n in cert["species"]]
        info = cert["approximate"]
        peak = info["positive_resource"]
        weight = info["first_species_weight"]
        x = np.geomspace(0.035, 1500 if resource == "nitrogen" else 600, 550)

        def ratio(h):
            return float(h.mu / c.mu) * (float(c.k) + x) / (float(h.k) + x)

        y, z = ratio(a), ratio(b)
        mixture = weight * y + (1 - weight) * z
        ax.axhline(1, color="#343b3a", lw=1, ls=":")
        ax.plot(x, y, color=colors[0], ls="--", lw=1.45, label=a.name)
        ax.plot(x, z, color=colors[1], ls="-.", lw=1.45, label=b.name)
        ax.plot(x, mixture, color=colors[2], lw=2.7, label="Weighted average")
        ax.scatter(
            [peak],
            [info["growth_ratio"]],
            c=colors[2],
            s=45,
            zorder=4,
            edgecolor="white",
            linewidth=0.7,
        )
        ax.annotate(
            f"minimum {info['growth_ratio']:.3f}×",
            (peak, info["growth_ratio"]),
            xytext=(-17, 35),
            textcoords="offset points",
            bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.9, "pad": 1.8},
            arrowprops={"arrowstyle": "-", "color": colors[2], "lw": 0.7},
            fontsize=9,
            color=colors[2],
            weight="bold",
        )
        ax.set_xscale("log")
        ax.set_xlabel(
            "Nitrogen (µmol L⁻¹)"
            if resource == "nitrogen"
            else "Light (µmol photons m⁻² s⁻¹)"
        )
        ax.set_title(resource.capitalize(), loc="left", fontsize=14, weight="bold")
        ax.set_ylabel("Growth relative to " + c.name)
        ax.legend(frameon=False, fontsize=8.5, loc="best")
        ax.spines[["top", "right"]].set_visible(False)
        ax.grid(axis="y", alpha=0.15)
    fig.tight_layout(w_pad=3)
    fig.savefig(
        out / "growth-ratios.png",
        dpi=175,
        bbox_inches="tight",
        metadata={"Software": "Plankton resource-balance analysis"},
    )
    plt.close(fig)

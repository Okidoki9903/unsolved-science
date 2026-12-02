"""Map simulated tangential motion and its area-weighted distribution."""

from argparse import ArgumentParser
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from mesh import read_mesh, evaluate
from analysis import sample


def draw(archive, out):
    src, tgt, faces, _, _ = read_mesh(archive)
    ref = src[faces]
    tar = tgt[faces]
    p, _, jac, motion, tangent, _, _ = sample(ref, tar, 0, 0)
    # One marker per outer element, with anterior markers drawn last. Coordinates
    # are shown relative to the model's center (RAS axes) and use the same scale.
    order = np.argsort(p[:, 1])
    p = p - p.mean(axis=0)
    fig, (a, b) = plt.subplots(
        1, 2, figsize=(9, 4.7), gridspec_kw={"width_ratios": [0.82, 1.18]}
    )
    mesh = a.scatter(
        p[order, 0],
        p[order, 2],
        c=tangent[order],
        s=7,
        cmap="viridis",
        vmin=0,
        vmax=0.5,
        linewidths=0,
        rasterized=True,
    )
    a.set_aspect("equal")
    a.set_xlabel("Left–right position (mm)")
    a.set_ylabel("Inferior–superior position (mm)")
    a.set_title("Simulated outer wall", loc="left", fontsize=12, fontweight="bold")
    cb = fig.colorbar(mesh, ax=a, fraction=0.045, pad=0.04, extend="max")
    cb.set_label("Tangential motion (mm)", fontsize=9)
    # The CDF uses 3 × 3 Gauss reference areas, matching the reported primary result.
    co, w = np.polynomial.legendre.leggauss(3)
    weights = []
    all_motion = []
    tan = []
    for i, x in enumerate(co):
        for j, y in enumerate(co):
            _, _, area, m, t, _, _ = sample(ref, tar, x, y)
            weights.extend(w[i] * w[j] * area)
            all_motion.extend(m)
            tan.extend(t)
    weights = np.array(weights)
    for data, color, lab in [
        (tan, "#985b32", "Tangential component"),
        (all_motion, "#11776e", "Total tissue motion"),
    ]:
        data = np.asarray(data)
        idx = np.argsort(data)
        b.plot(
            data[idx],
            100 * weights[idx].cumsum() / weights.sum(),
            lw=2.2,
            color=color,
            label=lab,
        )
    b.set(
        xlabel="Displacement magnitude (mm)",
        ylabel="Outer-wall area at or below value (%)",
        ylim=(0, 101),
    )
    b.set_title(
        "Distribution across the wall", loc="left", fontsize=12, fontweight="bold"
    )
    b.legend(loc="lower right", frameon=False, fontsize=9)
    b.grid(alpha=0.22)
    b.spines[["top", "right"]].set_visible(False)
    a.spines[["top", "right"]].set_visible(False)
    fig.subplots_adjust(wspace=0.55, left=0.10, right=0.98, top=0.9, bottom=0.15)
    fig.savefig(out, dpi=170, bbox_inches="tight", pad_inches=0.15)
    plt.close(fig)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("output", type=Path)
    a = p.parse_args()
    draw(a.archive, a.output)

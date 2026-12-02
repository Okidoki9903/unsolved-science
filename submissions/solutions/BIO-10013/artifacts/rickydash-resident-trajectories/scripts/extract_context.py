"""Extract published numerical context; not a new cargo-tracking experiment."""

import argparse, csv, hashlib, json, re
from pathlib import Path

import numpy as np
from PIL import Image
import pymupdf


def run(data, out, source_dir=None):
    out.mkdir(parents=True, exist_ok=True)
    im = np.array(Image.open(data / "kurokawa2019_figure4_original.jpeg"))
    assert im.shape == (2091, 1783, 3)
    # Axes and final point checked visually against the original PDF page7.
    ys = np.array([2033.0, 1859.0, 1683.5])
    values = np.array([0.0, 1.0, 2.0])
    slope, intercept = np.polyfit(ys, values, 1)
    region = im[1680:2038, 1696:1701, :3].astype(float)
    green = (
        (region[:, :, 1] > 1.18 * region[:, :, 0])
        & (region[:, :, 1] > 1.15 * region[:, :, 2])
        & (region[:, :, 1] > 50)
    )
    mean_y = float(np.median(np.flatnonzero(green.any(axis=1)) + 1680))
    dark = im[1690:1820, 1688:1709, :3].max(axis=2) < 100
    counts = dark.sum(axis=1)
    cap_rows = np.flatnonzero((counts >= 7) & (counts <= 15)) + 1690
    # Ignore the mean/line intersection; the horizontal1.5grid line spans21pixels.
    upper = cap_rows[(cap_rows < mean_y - 10) & (cap_rows > 1690)]
    lower = cap_rows[(cap_rows > mean_y + 10) & (cap_rows < 1820)]
    top_y = float(np.median(upper))
    bottom_y = float(np.median(lower))
    endpoint = {
        "time_after_early_marker_disappearance_s": 22.4,
        "reported_n_cisternae": 6,
        "mean_relative_Axl2_signal": float(slope * mean_y + intercept),
        "reported_SEM_reconstructed": float(abs(slope) * (bottom_y - top_y) / 2),
        "digitization_scale_for_3_pixels": float(abs(slope) * 3),
        "mean_y_pixels": mean_y,
        "SEM_upper_y_pixels": top_y,
        "SEM_lower_y_pixels": bottom_y,
        "axis_y_at_0_1_2": ys.tolist(),
        "normalization": "Axl2 signal in each selected cisterna divided by its own signal at time0",
        "condition": "Tagged natural Axl2 cargo; uso1-1 transport synchronization and heat-induced expression",
        "interpretation": "Positive ensemble fluorescence, not a fraction of original cargo molecules retained.",
    }
    (out / "published_cargo_endpoint.json").write_text(
        json.dumps(endpoint, indent=2) + "\n"
    )
    if source_dir:
        package = Path(__file__).resolve().parents[1]
        manifest = json.loads((package / "sources.json").read_text())
        row = next(
            r for r in manifest["sources"] if r["file"] == "losev2006_tableS2.pdf"
        )
        p = source_dir / row["file"]
        assert hashlib.sha256(p.read_bytes()).hexdigest() == row["sha256"]
        text = pymupdf.open(p)[0].get_text()
        matches = re.findall(
            r"(?m)^([1-4])\n([\d.]+)\n(\d+) - (\d+)\n(\d+)(?=\n|$)", text
        )
        assert len(matches) == 4
        rows = [
            {
                "cell": int(a),
                "mean_early_cisternae": float(b),
                "expected_low": int(c),
                "expected_high": int(d),
                "observed_transitions": int(e),
                "observation_seconds": 600,
            }
            for a, b, c, d, e in matches
        ]
        with (data / "losev2006_tableS2.csv").open("w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=list(rows[0]))
            w.writeheader()
            w.writerows(rows)
    with (data / "losev2006_tableS2.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    counts = {
        "cells": len(rows),
        "observed_transitions": sum(int(r["observed_transitions"]) for r in rows),
        "expected_range": [
            sum(int(r["expected_low"]) for r in rows),
            sum(int(r["expected_high"]) for r in rows),
        ],
        "interpretation": "Published observed and model-expected counts, not a denominator of initiated or fully traceable cisternae.",
    }
    (out / "published_transition_counts.json").write_text(
        json.dumps(counts, indent=2) + "\n"
    )
    print(json.dumps({"cargo": endpoint, "counts": counts}, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    package = Path(__file__).resolve().parents[1]
    p.add_argument("--data-dir", type=Path, default=package / "data")
    p.add_argument("--out-dir", type=Path, default=package / "results/context")
    p.add_argument("--source-dir", type=Path)
    a = p.parse_args()
    run(a.data_dir, a.out_dir, a.source_dir)

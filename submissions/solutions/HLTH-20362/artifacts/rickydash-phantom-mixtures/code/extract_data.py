#!/usr/bin/env python3
"""Extract central vial ROIs from the original CC0 Zenodo 48266 MATLAB files.

Vial masks use magnitude images only. Released PDFF maps identify vial ranks;
this is not a blind test of vial identity or of water-fat swap detection.
"""

from __future__ import annotations
import argparse, hashlib, json
from pathlib import Path
import numpy as np
from scipy.io import loadmat
from scipy.ndimage import center_of_mass, distance_transform_edt, label, maximum_filter

NOMINAL = [0.0, 0.026, 0.053, 0.079, 0.105, 0.157, 0.209, 0.312, 0.413, 0.514, 1.0]
RADII = {"small": 0.35, "primary": 0.45, "large": 0.55}


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def extract(dataset_dir, output_dir):
    output_dir = Path(output_dir)
    output_dir.mkdir(parents=True, exist_ok=True)
    paths = sorted(Path(dataset_dir).glob("*.mat"))
    if len(paths) != 28:
        raise ValueError(f"Expected 28 source acquisitions, found {len(paths)}")
    rows, sources, pixels = [], [], {}
    for path in paths:
        data = loadmat(path, simplify_cells=True)
        acq = data["imDataAll"]
        images = np.asarray(acq["images"])
        te = np.asarray(acq["TE"], dtype=float).reshape(-1)
        if images.ndim != 4 or images.shape[2:] != (3, 6) or te.shape != (6,):
            raise ValueError((path.name, images.shape, te.shape))
        magnitude = np.abs(images)
        image = magnitude.mean(axis=(2, 3))
        distance = distance_transform_edt(image > 0.20 * image.max())
        peaks = (distance == maximum_filter(distance, size=7)) & (distance > 3)
        labels, count = label(peaks)
        centers = []
        for k in range(1, count + 1):
            x, y = center_of_mass(peaks, labels, k)
            radius = float(distance[int(round(x)), int(round(y))])
            centers.append((float(x), float(y), radius))
        typical_radius = np.median([c[2] for c in centers])
        centers = [
            c for c in centers if 0.65 * typical_radius < c[2] < 1.40 * typical_radius
        ]
        if len(centers) != 11:
            raise ValueError(f"{path.name}: {len(centers)} centers, expected 11")
        xx, yy = np.indices(image.shape)
        temporary = []
        for x, y, radius in centers:
            variants = {}
            for variant, fraction in RADII.items():
                mask = (xx - x) ** 2 + (yy - y) ** 2 < (fraction * radius) ** 2
                samples = images[mask]
                variants[variant] = {
                    "radius_pixels": fraction * radius,
                    "n_pixels_per_slice": int(mask.sum()),
                    "mean_magnitude": np.abs(samples).mean(axis=(0, 1)).tolist(),
                    "median_magnitude": np.median(
                        np.abs(samples), axis=(0, 1)
                    ).tolist(),
                    "published_pdff_median_pp": float(np.median(data["fwmc_ff"][mask])),
                }
            primary_mask = (xx - x) ** 2 + (yy - y) ** 2 < (0.45 * radius) ** 2
            temporary.append((x, y, radius, variants, images[primary_mask].copy()))
        temporary.sort(key=lambda item: item[3]["primary"]["published_pdff_median_pp"])
        for vial, (nominal, item) in enumerate(zip(NOMINAL, temporary), start=1):
            x, y, radius, variants, samples = item
            key = f"r{len(rows):03d}"
            pixels[key] = samples
            rows.append(
                {
                    "roi_key": key,
                    "acquisition": path.stem,
                    "source_file": path.name,
                    "site": int(path.stem[4]),
                    "visit": "begin"
                    if "_begin_" in path.stem
                    else "end"
                    if "_end_" in path.stem
                    else "single",
                    "field_tesla": float(acq["FieldStrength"]),
                    "nominal_field_tesla": 1.5 if "_1p5T_" in path.stem else 3.0,
                    "protocol": int(path.stem[-1]),
                    "nominal_fraction": nominal,
                    "vial_rank": vial,
                    "center_x": x,
                    "center_y": y,
                    "threshold_distance_radius_pixels": radius,
                    "te_seconds": te.tolist(),
                    "echo_polarity": np.asarray(acq["echo_polarity"])
                    .reshape(-1)
                    .tolist(),
                    "variants": variants,
                }
            )
        sources.append(
            {
                "file": path.name,
                "bytes": path.stat().st_size,
                "sha256": sha256(path),
                "image_shape": list(images.shape),
                "image_dtype": str(images.dtype),
            }
        )
    payload = {
        "dataset_doi": "10.5281/zenodo.48266",
        "license": "CC0-1.0",
        "nominal_fraction_source": "Original archive README.txt; construction targets, not certificates",
        "identity_method": "Rank of released PDFF-map median in image-derived central ROIs",
        "identity_limit": "Conditional vial identity; not an independent test of swap detection or identity",
        "roi_variants": RADII,
        "rows": rows,
    }
    (output_dir / "roi_signals.json").write_text(json.dumps(payload, indent=2) + "\n")
    (output_dir / "source_manifest.json").write_text(
        json.dumps(
            {
                "archive_file": "PDFF_Phantom_Data.zip",
                "archive_bytes": 183026609,
                "archive_md5": "ec076addb3c8b5ad615a8e7bb0d98792",
                "archive_sha256": "3dd517abfc8c1aefc3f5bac61833bc08dec663a3d20bb26a4588d10c59a9d4be",
                "url": "https://zenodo.org/records/48266/files/PDFF_Phantom_Data.zip?download=1",
                "files": sources,
            },
            indent=2,
        )
        + "\n"
    )
    np.savez_compressed(output_dir / "roi_pixels.npz", **pixels)
    print(
        json.dumps(
            {
                "acquisitions": len(paths),
                "vial_rois": len(rows),
                "primary_pixel_samples_complex": sum(a.size for a in pixels.values()),
                "primary_roi_file_bytes": (output_dir / "roi_pixels.npz")
                .stat()
                .st_size,
            }
        )
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--dataset-dir", required=True)
    p.add_argument("--output-dir", required=True)
    args = p.parse_args()
    extract(args.dataset_dir, args.output_dir)

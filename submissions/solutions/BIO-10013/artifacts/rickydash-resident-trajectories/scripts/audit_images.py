"""Deterministic two-movie projection audit; does not establish 3D lineage."""

import argparse
import csv, json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.stats import pearsonr
import tifffile

from analyze_traces import load_tracks


def audit(root, image_dir, out):
    tracks = load_tracks(root / "vrg4_ypt6_sec7.xlsx")
    results = []
    all_rows = []
    fig, axes = plt.subplots(2, 3, figsize=(12, 7))
    for structure in [1, 2]:
        file = image_dir / f"vrg4_ypt6_sec7_structure{structure}.tif"
        with tifffile.TiffFile(file) as f:
            a = f.asarray()
            axes_string = f.series[0].axes
        assert axes_string == "TCYX" and a.shape[1] == 4 and a.shape[2] % 2 == 0
        # The montage has a10pixel zero spacer, not a direct half-height join.
        row_nonzero = np.any(a != 0, axis=(0, 1, 3))
        middle = a.shape[2] // 2
        gap = np.flatnonzero(~row_nonzero[max(0, middle - 20) : middle + 20]) + max(
            0, middle - 20
        )
        assert len(gap) == 10 and np.all(np.diff(gap) == 1)
        top_end = int(gap[0])
        bottom_start = int(gap[-1] + 1)
        assert top_end == a.shape[2] - bottom_start
        original = a[:, :3, :top_end].astype(float)
        edited = a[:, :3, bottom_start:].astype(float)
        track = tracks[structure - 1]
        assert len(track["time"]) == len(a)
        # Readme: red=Sec7, green=Vrg4, blue=Halo-Ypt6. Ignore gray brightfield.
        sums = edited.sum(axis=(2, 3))
        comparisons = {}
        for j, name in enumerate(["Sec7", "Vrg4", "Ypt6"]):
            target = track["signals"][name]
            factor = np.dot(sums[:, j], target) / np.dot(sums[:, j], sums[:, j])
            residual = target - factor * sums[:, j]
            comparisons[name] = {
                "pearson_r": float(pearsonr(sums[:, j], target).statistic),
                "through_origin_factor": float(factor),
                "max_absolute_residual_in_workbook_units": float(
                    np.max(np.abs(residual))
                ),
                "residual_fraction_of_peak": float(
                    np.max(np.abs(residual)) / target.max()
                ),
            }
        retained = edited > 0
        equal = original[retained] == edited[retained]
        pixel_match = float(equal.mean())
        # Normalized channel sum supports localization throughout both phases.
        scales = np.array([np.sort(sums[:, j])[-3:].mean() for j in range(3)])
        rows = []
        for k in range(len(a)):
            support = edited[k].sum(axis=0) > 0
            if not support.any():
                continue
            weight = (edited[k] / scales[:, None, None]).sum(axis=0)
            yy, xx = np.indices(support.shape)
            cy = float((yy * weight).sum() / weight.sum())
            cx = float((xx * weight).sum() / weight.sum())
            dist = np.sqrt((yy - cy) ** 2 + (xx - cx) ** 2)
            disk = dist <= 5
            annulus = (dist >= 8) & (dist <= 12)
            field_mask = dist > 12
            green = original[k, 1]
            background = float(np.median(green[annulus]))
            focal = max(0.0, float((green[disk] - background).sum()))
            field = float(green[field_mask].sum())
            rows.append(
                {
                    "structure": structure,
                    "sample_index": k,
                    "time_s": float(track["time"][k]),
                    "focal_center_y": cy,
                    "focal_center_x": cx,
                    "edited_Vrg4_sum": float(sums[k, 1]),
                    "original_focal_Vrg4_background_subtracted_sum": focal,
                    "original_rest_field_Vrg4_sum": field,
                    "focal_to_field_Vrg4_ratio": focal / field if field else None,
                }
            )
        all_rows += rows
        gp = int(np.argmax(track["signals"]["Vrg4"]))
        rp = int(np.argmax(track["signals"]["Sec7"]))
        by_index = {r["sample_index"]: r for r in rows}
        before, after = by_index[gp], by_index[rp]
        field_ratio = (
            after["original_rest_field_Vrg4_sum"]
            / before["original_rest_field_Vrg4_sum"]
        )
        focal_ratio = (
            after["original_focal_Vrg4_background_subtracted_sum"]
            / before["original_focal_Vrg4_background_subtracted_sum"]
        )
        normalized_ratio = (
            after["focal_to_field_Vrg4_ratio"] / before["focal_to_field_Vrg4_ratio"]
        )
        result = {
            "structure": structure,
            "shape": list(a.shape),
            "axes": axes_string,
            "original_panel_rows": [0, top_end],
            "spacer_rows": [top_end, bottom_start],
            "edited_panel_rows": [bottom_start, a.shape[2]],
            "quantification_comparison": comparisons,
            "retained_pixels_matching_original_fraction": pixel_match,
            "audited_frames_with_nonempty_mask": len(rows),
            "Vrg4_peak_sample": gp,
            "Sec7_peak_sample": rp,
            "rest_field_Vrg4_late_over_early": field_ratio,
            "background_subtracted_focal_Vrg4_late_over_early": focal_ratio,
            "field_normalized_focal_Vrg4_late_over_early": normalized_ratio,
            "interpretation": "Processed-projection diagnostic, not a raw bleach correction or3D cisterna identity test.",
        }
        results.append(result)
        ax = axes[structure - 1, 0]
        for j, name, color in [
            (0, "Sec7", "#d2353d"),
            (1, "Vrg4", "#159949"),
            (2, "Ypt6", "#6470b0"),
        ]:
            ax.plot(track["time"], sums[:, j] / scales[j], color=color, label=name)
        ax.set(
            title=f"Structure {structure}: independent pixel sums",
            xlabel="Time (s)",
            ylabel="Normalized edited signal",
        )
        ax.legend(fontsize=8)
        ax = axes[structure - 1, 1]
        times = [r["time_s"] for r in rows]
        ratios = np.array([r["focal_to_field_Vrg4_ratio"] for r in rows])
        field = np.array([r["original_rest_field_Vrg4_sum"] for r in rows])
        ax.plot(times, ratios / ratios.max(), color="#159949", label="Focal / field")
        ax.plot(times, field / field.max(), color="#777777", label="Rest of field")
        ax.set(
            title="Vrg4: focal decline versus field",
            xlabel="Time (s)",
            ylabel="Scaled diagnostic",
        )
        ax.legend(fontsize=8)
        # Show a source projection near the Vrg4 maximum, without edited panel.
        frame = (original[gp] / np.array([3520, 3507, 4211])[:, None, None]).transpose(
            1, 2, 0
        )
        axes[structure - 1, 2].imshow(np.clip(frame, 0, 1))
        early = by_index[gp]
        axes[structure - 1, 2].plot(
            early["focal_center_x"],
            early["focal_center_y"],
            "o",
            mfc="none",
            mec="white",
            ms=12,
        )
        axes[structure - 1, 2].set(title="Original projection; target circled")
        axes[structure - 1, 2].axis("off")
    out.mkdir(parents=True, exist_ok=True)
    with (out / "projection_audit.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(all_rows[0]))
        w.writeheader()
        w.writerows(all_rows)
    (out / "summary.json").write_text(json.dumps(results, indent=2) + "\n")
    fig.suptitle(
        "Two deterministic image audits: structures 1 and 2; processed projections only"
    )
    fig.tight_layout(rect=[0, 0, 1, 0.96])
    fig.savefig(out / "audit.png", dpi=160)
    plt.close(fig)
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    package = Path(__file__).resolve().parents[1]
    p.add_argument("--data-dir", type=Path, default=package / "data")
    p.add_argument("--image-dir", type=Path, default=package / "downloaded_sources")
    p.add_argument("--out-dir", type=Path, default=package / "results/image_audit")
    a = p.parse_args()
    audit(a.data_dir, a.image_dir, a.out_dir)

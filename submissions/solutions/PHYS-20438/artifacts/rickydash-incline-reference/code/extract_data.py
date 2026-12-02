#!/usr/bin/env python3
"""Select original sagittal kinematics using a frozen, leg-balanced stride rule."""

from __future__ import annotations
import argparse, hashlib, json, time
from pathlib import Path
import h5py
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
SPEEDS = ["s1"]
INCLINES = ["in10", "in5", "i0", "i5", "i10"]
JOINTS = ["AnkleAngles", "KneeAngles"]
PUBLISHED_BYTES = 1532987696
PUBLISHED_MD5 = "e62fb9cd3aa8dba5b81a5c9f59e5c910"


def hashes(path):
    md5 = hashlib.md5()
    sha = hashlib.sha256()
    with Path(path).open("rb") as stream:
        while block := stream.read(8 * 1024 * 1024):
            md5.update(block)
            sha.update(block)
    return md5.hexdigest(), sha.hexdigest()


def extract(path, out):
    path = Path(path)
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    assert path.stat().st_size == PUBLISHED_BYTES
    md5, sha = hashes(path)
    assert md5 == PUBLISHED_MD5
    protocol_hash = hashlib.sha256((ROOT / "protocol.json").read_bytes()).hexdigest()
    frozen = json.loads((ROOT / "results/protocol_freeze.json").read_text())
    assert frozen["protocol_sha256"] == protocol_hash
    cells = []
    source_counts = []
    with h5py.File(path, "r") as source:
        participants = sorted(source["Normalized"].keys())
        assert participants == [f"AB{i:02d}" for i in range(1, 11)]
        for participant in participants:
            for si, speed in enumerate(SPEEDS):
                for ii, incline in enumerate(INCLINES):
                    stem = f"Normalized/{participant}/Walk/{speed}/{incline}"
                    group = source[stem]
                    events = np.asarray(group["events/StrideDetails"][()]).T
                    angle_arrays = [
                        np.asarray(group["jointAngles"][joint][:, 0, :])
                        for joint in JOINTS
                    ]
                    assert (
                        angle_arrays[0].shape
                        == angle_arrays[1].shape
                        == (len(events), 150)
                    )
                    angles = np.stack(angle_arrays, axis=1)
                    assert events.shape == (len(events), 4)
                    assert np.all(np.isin(events[:, 3], [1.0, 2.0]))
                    assert np.allclose(
                        events[:, 1] - events[:, 0], events[:, 2], atol=1e-10, rtol=0
                    )
                    valid = np.isfinite(angles).all(axis=(1, 2)) & np.isfinite(
                        events
                    ).all(axis=1)
                    legs = {
                        leg: np.array(
                            sorted(
                                np.where(valid & (events[:, 3] == leg))[0],
                                key=lambda k: (events[k, 0], int(k)),
                            ),
                            dtype=np.int64,
                        )
                        for leg in (1, 2)
                    }
                    cells.append((participant, si, ii, stem, angles, events, legs))
                    source_counts.append(
                        {
                            "participant": participant,
                            "speed_label": speed,
                            "incline_label": incline,
                            "source_stride_count": len(events),
                            "finite_stride_count": int(valid.sum()),
                            "left_count": len(legs[1]),
                            "right_count": len(legs[2]),
                            "hdf5_angle_shapes": {
                                joint: list(group["jointAngles"][joint].shape)
                                for joint in JOINTS
                            },
                        }
                    )
    minimum = min(len(legs[leg]) for _, _, _, _, _, _, legs in cells for leg in (1, 2))
    cap = min(10, minimum)
    cap = 2 * (cap // 2)  # even per-leg cap makes neighbor budgets identical
    assert cap >= 5, ("Too few complete finite strides per leg", cap)
    budget = 2 * cap
    angles_out = np.empty((10, 1, 5, budget, 2, 150), dtype=np.float64)
    events_out = np.empty((10, 1, 5, budget, 4), dtype=np.float64)
    index_out = np.empty((10, 1, 5, budget), dtype=np.int64)
    selected_cells = []
    for participant, si, ii, stem, angles, events, legs in cells:
        pi = participants.index(participant)
        chosen = np.concatenate((legs[1][:cap], legs[2][:cap]))
        angles_out[pi, si, ii] = angles[chosen]
        events_out[pi, si, ii] = events[chosen]
        index_out[pi, si, ii] = chosen
        selected_cells.append(
            {
                "participant": participant,
                "speed_label": SPEEDS[si],
                "incline_label": INCLINES[ii],
                "hdf5_base_path": stem,
                "selected_source_indices_zero_based": chosen.tolist(),
                "selected_angle_sha256_float64_c_order": hashlib.sha256(
                    angles[chosen].tobytes(order="C")
                ).hexdigest(),
            }
        )
    np.savez_compressed(
        out / "gait_strides.npz",
        angles_degrees=angles_out,
        events_frames_and_leg=events_out,
        selected_source_indices=index_out,
        participants=np.array(participants),
        speed_labels=np.array(SPEEDS),
        nominal_speeds_m_per_second=np.array([1.0]),
        incline_labels=np.array(INCLINES),
        inclines_degrees=np.array([-10.0, -5.0, 0.0, 5.0, 10.0]),
        joints=np.array(["ankle", "knee"]),
        gait_cycle_percent=np.linspace(0, 100, 150),
    )
    receipt = {
        "dataset_doi": "10.6084/m9.figshare.14558184.v1",
        "source_file": "Normalized.mat",
        "source_url": "https://ndownloader.figshare.com/files/28998063",
        "source_bytes": path.stat().st_size,
        "published_md5": PUBLISHED_MD5,
        "observed_md5": md5,
        "observed_sha256": sha,
        "full_source_md5_verified": True,
        "license": "CC0-1.0",
        "protocol_sha256": protocol_hash,
        "participants": participants,
        "per_leg_cap": cap,
        "stride_budget_per_person_condition": budget,
        "interpolation_neighbor_strides_per_leg": cap // 2,
        "source_minimum_finite_count_per_leg": minimum,
        "selected_stride_curves": int(np.prod(angles_out.shape[:4])),
        "selected_joint_waveforms": int(np.prod(angles_out.shape[:5])),
        "selected_joint_angle_samples": int(angles_out.size),
        "unit": "degrees",
        "array_axes": [
            "participant",
            "nominal_speed",
            "incline",
            "stride",
            "joint",
            "normalized_phase",
        ],
        "positive_directions": {"ankle": "dorsiflexion", "knee": "flexion"},
        "speed_interpretation": "Source nominal speed labels; protocol uses participant leg-length normalization",
        "source_counts": source_counts,
        "selected_cells": selected_cells,
    }
    (out / "source_manifest.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(
        json.dumps(
            {
                k: v
                for k, v in receipt.items()
                if k not in ("source_counts", "selected_cells")
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--source", type=Path, required=True)
    p.add_argument("--output-dir", type=Path, default=ROOT / "data")
    args = p.parse_args()
    extract(args.source, args.output_dir)

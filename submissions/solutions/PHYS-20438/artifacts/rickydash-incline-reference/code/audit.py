#!/usr/bin/env python3
"""Independent source replay and direct-summation audit; imports no analysis code."""

from __future__ import annotations
import argparse, hashlib, itertools, json, math, time
from pathlib import Path
import h5py
import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def hash_stream(path, algorithm="sha256"):
    h = hashlib.new(algorithm)
    with Path(path).open("rb") as f:
        while b := f.read(8 * 1024 * 1024):
            h.update(b)
    return h.hexdigest()


def run(source_path=None):
    began = time.monotonic()
    a = np.load(ROOT / "data/gait_strides.npz")
    pred = np.load(ROOT / "results/predictions.npz")
    result = json.loads((ROOT / "results/analysis.json").read_text())
    manifest = json.loads((ROOT / "data/source_manifest.json").read_text())
    protocol_hash = hash_stream(ROOT / "protocol.json")
    addendum_hash = hash_stream(ROOT / "protocol_addendum.json")
    assert (
        protocol_hash
        == json.loads((ROOT / "results/protocol_freeze.json").read_text())[
            "protocol_sha256"
        ]
        == result["protocol_sha256"]
        == manifest["protocol_sha256"]
    )
    assert (
        addendum_hash
        == json.loads((ROOT / "results/addendum_freeze.json").read_text())["sha256"]
        == result["addendum_sha256"]
    )
    assert hash_stream(ROOT / "data/gait_strides.npz") == result["data_sha256"]
    x = a["angles_degrees"]
    ev = a["events_frames_and_leg"]
    indices = a["selected_source_indices"]
    people = a["participants"].tolist()
    speeds = a["speed_labels"].tolist()
    slopes = a["inclines_degrees"].tolist()
    P, S, I, K, J, T = x.shape
    cap = K // 2
    assert (P, S, I, J, T) == (10, 1, 5, 2, 150) and K % 4 == 0 and cap >= 5
    assert np.isfinite(x).all()
    assert np.all(ev[:, :, :, :cap, 3] == 1) and np.all(ev[:, :, :, cap:, 3] == 2)
    assert np.all(ev[..., 1] - ev[..., 0] == ev[..., 2])
    assert np.all(np.diff(ev[:, :, :, :cap, 0], axis=3) >= 0)
    assert np.all(np.diff(ev[:, :, :, cap:, 0], axis=3) >= 0)
    source_values = 0
    if source_path is not None:
        assert (
            hash_stream(source_path, "md5")
            == manifest["published_md5"]
            == manifest["observed_md5"]
        )
        assert hash_stream(source_path) == manifest["observed_sha256"]
        with h5py.File(source_path, "r") as raw:
            for row in manifest["selected_cells"]:
                p = people.index(row["participant"])
                s = speeds.index(row["speed_label"])
                i = a["incline_labels"].tolist().index(row["incline_label"])
                group = raw[row["hdf5_base_path"]]
                events = np.asarray(group["events/StrideDetails"][()]).T
                values = np.stack(
                    [
                        group["jointAngles/AnkleAngles"][:, 0, :],
                        group["jointAngles/KneeAngles"][:, 0, :],
                    ],
                    axis=1,
                )
                valid = np.isfinite(values).all(axis=(1, 2)) & np.isfinite(events).all(
                    axis=1
                )
                choice = []
                for leg in (1.0, 2.0):
                    eligible = [
                        k
                        for k in range(len(events))
                        if valid[k] and events[k, 3] == leg
                    ]
                    eligible.sort(key=lambda k: (events[k, 0], k))
                    choice.extend(eligible[:cap])
                np.testing.assert_array_equal(choice, indices[p, s, i])
                np.testing.assert_array_equal(events[choice], ev[p, s, i])
                np.testing.assert_array_equal(values[choice], x[p, s, i])
                assert (
                    hashlib.sha256(values[choice].tobytes(order="C")).hexdigest()
                    == row["selected_angle_sha256_float64_c_order"]
                )
                source_values += values[choice].size
    methods = pred["methods"].tolist()
    targets = pred["target_inclines_degrees"].tolist()
    half = list(range(cap // 2)) + list(range(cap, cap + cap // 2))
    thin = [0, cap]
    full = list(range(K))
    max_reference_error = 0.0
    max_mse_error = 0.0
    max_identity_error = 0.0
    checked = 0
    independent_losses = np.empty_like(pred["mse_degrees_squared"])
    for p in range(P):
        train = [q for q in range(P) if q != p]
        for s in range(S):
            for t, target in enumerate(targets):
                ti = slopes.index(target)
                other = sorted(
                    [k for k in range(I) if k != ti],
                    key=lambda k: (abs(slopes[k] - target), k),
                )[:2]
                left, right = sorted(other, key=lambda k: slopes[k])
                wleft = (slopes[right] - target) / (slopes[right] - slopes[left])
                wright = 1 - wleft
                for m, method in enumerate(methods):
                    if method == "level_speed_matched":
                        sources = [(2, 1.0)]
                        selection = full
                    elif method == "condition_matched":
                        sources = [(ti, 1.0)]
                        selection = full
                    elif method == "opposite_slope_control":
                        sources = [(slopes.index(-target), 1.0)]
                        selection = full
                    elif method == "condition_matched_thin":
                        sources = [(ti, 1.0)]
                        selection = thin
                    else:
                        assert method in ("incline_linear", "incline_linear_thin")
                        sources = [(left, wleft), (right, wright)]
                        selection = half if method == "incline_linear" else thin
                        assert ti not in (left, right)
                    ref = np.empty((J, T))
                    for j in range(J):
                        for phase in range(T):
                            ref[j, phase] = math.fsum(
                                weight
                                * float(x[q, s, ii, k, j, phase])
                                / (len(train) * len(selection))
                                for ii, weight in sources
                                for q in train
                                for k in selection
                            )
                    stored = pred["reference_degrees"][p, s, t, m]
                    max_reference_error = max(
                        max_reference_error, float(abs(ref - stored).max())
                    )
                    np.testing.assert_allclose(ref, stored, atol=3e-12, rtol=0)
                    obs = x[p, s, ti]
                    for j in range(J):
                        loss = math.fsum(
                            (float(obs[k, j, phase]) - float(ref[j, phase])) ** 2
                            for k in range(K)
                            for phase in range(T)
                        ) / (K * T)
                        independent_losses[p, s, t, m, j] = loss
                        difference = abs(
                            loss - float(pred["mse_degrees_squared"][p, s, t, m, j])
                        )
                        max_mse_error = max(max_mse_error, difference)
                        assert difference < 2e-10
                        identity = float(
                            pred["mean_waveform_mse_degrees_squared"][p, s, t, m, j]
                            + pred["within_cell_variance_degrees_squared"][p, s, t, j]
                        )
                        max_identity_error = max(
                            max_identity_error, abs(loss - identity)
                        )
                        assert abs(loss - identity) < 2e-10
                    checked += 1
    splits = json.loads((ROOT / "results/split_and_budget_receipt.json").read_text())
    assert len(splits) == P * S * 4 * len(methods)
    for split in splits:
        assert split["held_out_participant"] not in split["training_participants"]
        assert len(split["training_participants"]) == 9
        if split["method"] in (
            "level_speed_matched",
            "condition_matched",
            "incline_linear",
            "opposite_slope_control",
        ):
            assert split["total_training_leg_strides"] == 9 * K
        if split["method"] == "incline_linear_thin":
            assert split["total_training_leg_strides"] == 36
        if split["method"] == "condition_matched_thin":
            assert split["total_training_leg_strides"] == 18
        if split["method"].startswith("incline_linear"):
            assert split["target_incline_excluded"]
    # Independent primary endpoint and exact finite sign enumeration.
    max_score_error = 0.0
    pvalues = {}
    reductions = {}
    for j, joint in enumerate(["ankle", "knee"]):
        base = []
        candidate = []
        for p in range(P):
            base.append(
                math.sqrt(
                    math.fsum(
                        float(
                            independent_losses[
                                p, s, t, methods.index("level_speed_matched"), j
                            ]
                        )
                        for s in range(S)
                        for t in (1, 2)
                    )
                    / (S * 2)
                )
            )
            candidate.append(
                math.sqrt(
                    math.fsum(
                        float(
                            independent_losses[
                                p, s, t, methods.index("incline_linear"), j
                            ]
                        )
                        for s in range(S)
                        for t in (1, 2)
                    )
                    / (S * 2)
                )
            )
        differences = [u - v for u, v in zip(base, candidate)]
        observed = abs(math.fsum(differences) / P)
        extreme = sum(
            abs(math.fsum(sign * v for sign, v in zip(signs, differences)) / P)
            >= observed - 1e-12
            for signs in itertools.product((-1.0, 1.0), repeat=P)
        )
        pvalues[joint] = extreme / (2**P)
        reductions[joint] = math.fsum(differences) / P
        record = result["paired_vs_level"]["interpolation"][joint]["incline_linear"]
        max_score_error = max(
            max_score_error,
            abs(record["mean_rmse_reduction_degrees"] - reductions[joint]),
        )
        assert abs(record["mean_rmse_reduction_degrees"] - reductions[joint]) < 1e-11
        assert record["enumerated_two_sided_signflip_p"] == pvalues[joint]
    running = 0.0
    for rank, joint in enumerate(sorted(pvalues, key=pvalues.get)):
        running = max(running, (2 - rank) * pvalues[joint])
        assert result["paired_vs_level"]["interpolation"][joint]["incline_linear"][
            "holm_adjusted_primary_p"
        ] == min(1.0, running)
    assert (
        result["unique_source_budgets"]["level_speed_matched"][
            "unique_training_leg_strides_per_participant_all_targets"
        ]
        == S * K
    )
    assert (
        result["unique_source_budgets"]["incline_linear_thin"][
            "unique_training_leg_strides_per_participant_all_targets"
        ]
        == S * 10
    )
    assert (
        result["unique_source_budgets"]["condition_matched_thin"][
            "unique_training_leg_strides_per_participant_all_targets"
        ]
        == S * 8
    )
    receipt = {
        "status": "PASS",
        "problem_id": "PHYS-20438",
        "source_joint_angle_samples_compared": source_values,
        "original_full_file_md5_verified": source_path is not None,
        "reference_templates_independently_rebuilt": checked,
        "joint_predictions_checked": checked * 2,
        "maximum_reference_difference_degrees": max_reference_error,
        "maximum_mse_difference_degrees_squared": max_mse_error,
        "maximum_variance_identity_error_degrees_squared": max_identity_error,
        "maximum_primary_reduction_difference_degrees": max_score_error,
        "primary_reductions_degrees": reductions,
        "enumerated_signflip_p": pvalues,
        "phase_points": T,
        "independent_reporting_units": P,
        "protocol_sha256": protocol_hash,
        "addendum_sha256": addendum_hash,
        "checked_code_sha256": {
            p.name: hash_stream(p) for p in sorted((ROOT / "code").glob("*.py"))
        },
        "elapsed_seconds": time.monotonic() - began,
        "limits": [
            "Independent calculation of this selected dataset; not population or clinical validation",
            "LOPO training sets overlap; sign-flip/bootstrapping results are descriptive and conditional",
            "Retrospective stride normalization supplies phase; no causal real-time test",
            "Equal per-prediction budgets differ from total unique source budgets; thin controls address stride count only",
        ],
    }
    (ROOT / "results/audit_receipt.json").write_text(
        json.dumps(receipt, indent=2) + "\n"
    )
    print(json.dumps(receipt, indent=2), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--source", type=Path)
    a = p.parse_args()
    run(a.source)

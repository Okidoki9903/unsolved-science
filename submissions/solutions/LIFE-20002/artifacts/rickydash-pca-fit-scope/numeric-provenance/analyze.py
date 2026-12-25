"""Reconstruct and audit the supplied PCA coordinates in two frozen resources."""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import math
import platform
from pathlib import Path

import h5py
import numpy as np
import scipy
from scipy.linalg import eigh, orthogonal_procrustes
from scipy.sparse import csr_matrix
from scipy.spatial.distance import pdist
import threadpoolctl
from threadpoolctl import threadpool_limits


STUDIES = {
    "human_immune": {
        "sha256": "ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c",
        "dataset_id": "cxg_immune_cell_atlas_subsample",
    },
    "mouse_pancreatic_islet": {
        "sha256": "a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e",
        "dataset_id": "cxg_mouse_pancreas_atlas_subsample",
    },
}
SOURCE_COMMIT = "11842fab8e01ff50c6a4491a0625b31fccae4bcf"
SOURCE_FILES = {
    "src/processors/pca/script.py": "791be2f601ee6280c888b33537ff652d0344b795c4764103f2dcc46521fcf219",
    "scripts/create_test_resources/cxg_immune_cell_atlas.py":
        "d4dbade99f71199915ae802effea5d32c3eadc81e1cc845e3eb2d17dada6430d",
    "scripts/create_test_resources/cxg_mouse_pancreas_atlas.py":
        "cb7647d92e77add5362c515472c743579f234b40d80133e14943ac2fa02d9571",
}
LEGACY_SOURCE_COMMIT = "3657706a5e74d0100f70721ec1bd72dc252610f6"
LEGACY_PCA_SOURCE_SHA256 = "f9d8c007c5148a3e045e0cc8ef1e3f21345d480d8132f1aab4be2791993a2833"
CONTEMPORANEOUS_SOURCE = {
    "mouse_pre_release_snapshot": {
        "repository": "openproblems-bio/openproblems",
        "commit": "ad99de291d6f669cd8439a493bf8f528966a971a",
        "commit_date": "2024-03-04",
        "path": "src/datasets/processors/pca/script.py",
        "sha256": LEGACY_PCA_SOURCE_SHA256,
    },
    "human_pre_release_snapshot": {
        "repository": "openproblems-bio/openproblems",
        "commit": "bf274d8279e2686df64b75a799c08aa9bf311101",
        "commit_date": "2024-09-08",
        "path": "src/datasets/processors/pca/script.py",
        "sha256": LEGACY_PCA_SOURCE_SHA256,
    },
}
RELEASE_METADATA = {
    "human_immune": {
        "url": "https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad",
        "last_modified": "Wed, 02 Oct 2024 07:48:08 GMT",
        "etag": "ea65cc465a466135f939580fb8575f41",
        "content_length": 2830004,
    },
    "mouse_pancreatic_islet": {
        "url": "https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_mouse_pancreas_atlas/dataset.h5ad",
        "last_modified": "Wed, 06 Mar 2024 10:30:58 GMT",
        "etag": "b4bab34b59c40e951307912e7e086248",
        "content_length": 4772044,
    },
}
MAX_COORDINATE_RESIDUAL = 5e-5
MAX_NORMALIZED_RMS = 5e-6
MAX_ORTHONORMALITY_RESIDUAL = 1e-10
MIN_SUBSPACE_CANONICAL_CORRELATION = 1 - 1e-8
MAX_VARIANCE_RELATIVE_RESIDUAL = 5e-6


def check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_matrix(group: h5py.Group) -> np.ndarray:
    shape = tuple(int(v) for v in group.attrs["shape"])
    return csr_matrix(
        (group["data"][:], group["indices"][:], group["indptr"][:]), shape=shape
    ).toarray().astype(np.float64)


def validate_input_identity(study: str, path: Path) -> None:
    check(path.is_file(), f"{study}: input artifact is missing")
    check(sha256(path) == STUDIES[study]["sha256"], f"{study}: input SHA-256 mismatch")


def validate_input_set(paths: dict[str, Path]) -> None:
    check(set(paths) == set(STUDIES), "Missing or extra study input")
    resolved = [path.resolve() for path in paths.values()]
    check(len(set(resolved)) == len(resolved), "Duplicate study input artifact")
    check(len({STUDIES[name]["sha256"] for name in paths}) == len(paths),
          "Duplicate registered source artifact")


def validate_structure(x: np.ndarray, z: np.ndarray, loadings: np.ndarray, hvg: np.ndarray,
                       enforce_registered_mask: bool = False) -> None:
    check(x.shape == (600, 1500), "Unexpected normalized-expression dimensions")
    check(z.shape == (600, 50), "Unexpected supplied-PCA dimensions")
    check(loadings.shape == (1500, 50), "Unexpected loading dimensions")
    check(hvg.shape == (1500,) and hvg.dtype == np.bool_, "Unexpected HVG mask")
    check(int(hvg.sum()) == 1000, "Changed HVG flag count")
    if enforce_registered_mask:
        check(np.all(loadings[~hvg] == 0), "Excluded feature has a nonzero loading")


def reconstruction_metrics(z: np.ndarray, z_hat: np.ndarray, loadings: np.ndarray,
                           hvg: np.ndarray, enforce: bool = False) -> dict:
    residual = z_hat - z
    rms = float(np.sqrt(np.mean(residual ** 2)))
    normalized_rms = rms / max(1.0, float(np.sqrt(np.mean(z ** 2))))
    max_abs = float(np.max(np.abs(residual)))
    orthogonality = loadings[hvg].T @ loadings[hvg] - np.eye(loadings.shape[1])
    orthogonality_max = float(np.max(np.abs(orthogonality)))
    full_orthogonality = loadings.T @ loadings - np.eye(loadings.shape[1])
    excluded = loadings[~hvg]
    result = {
        "max_absolute_coordinate_residual": max_abs,
        "coordinate_residual_rms": rms,
        "normalized_coordinate_residual_rms": normalized_rms,
        "selected_loading_orthonormality_max_absolute_residual": orthogonality_max,
        "all_feature_loading_orthonormality_max_absolute_residual":
            float(np.max(np.abs(full_orthogonality))),
        "excluded_loading_max_absolute": float(np.max(np.abs(excluded))),
        "excluded_loading_nonzero_entries": int(np.count_nonzero(excluded)),
        "excluded_loading_entries": int(excluded.size),
        "excluded_squared_loading_mass_fraction": float(
            np.sum(excluded ** 2) / np.sum(loadings ** 2)
        ),
    }
    result["coordinate_reconstruction_thresholds_passed"] = bool(
        max_abs <= MAX_COORDINATE_RESIDUAL and normalized_rms <= MAX_NORMALIZED_RMS
    )
    result["registered_hvg_loading_thresholds_passed"] = bool(
        orthogonality_max <= MAX_ORTHONORMALITY_RESIDUAL and
        result["excluded_loading_max_absolute"] == 0
    )
    if enforce:
        validate_reconstruction(result)
    return result


def validate_reconstruction(result: dict) -> None:
    check(result["max_absolute_coordinate_residual"] <= MAX_COORDINATE_RESIDUAL,
          "Changed coordinate or incompatible reconstruction")
    check(result["normalized_coordinate_residual_rms"] <= MAX_NORMALIZED_RMS,
          "Coordinate RMS exceeds the registered threshold")
    check(result["selected_loading_orthonormality_max_absolute_residual"] <=
          MAX_ORTHONORMALITY_RESIDUAL, "Selected loadings are not orthonormal")
    check(result["excluded_loading_max_absolute"] == 0,
          "Excluded feature has a nonzero loading")


def top_components(x_centered: np.ndarray, count: int = 50) -> dict:
    gram = x_centered @ x_centered.T
    n = gram.shape[0]
    values, vectors = eigh(gram, subset_by_index=(n - count - 1, n - 1))
    check(values[0] > 0 and values[1] > values[0],
          "Top-component boundary is nonpositive or degenerate")
    boundary = {
        "excluded_eigenvalue": float(values[0]),
        "smallest_included_eigenvalue": float(values[1]),
        "absolute_gap": float(values[1] - values[0]),
        "relative_gap": float((values[1] - values[0]) / values[1]),
    }
    values = values[1:][::-1]
    vectors = vectors[:, 1:][:, ::-1]
    right = (x_centered.T @ vectors) / np.sqrt(values)
    scores = vectors * np.sqrt(values)
    return {"values": values, "left": vectors, "right": right, "scores": scores,
            "boundary": boundary}


def subspace_metrics(left: np.ndarray, right: np.ndarray) -> dict:
    canonical = np.linalg.svd(left.T @ right, compute_uv=False)
    canonical = np.clip(canonical, 0.0, 1.0)
    angles = np.arccos(canonical)
    return {
        "canonical_correlations": canonical.tolist(),
        "principal_angles_radians": angles.tolist(),
        "principal_angles_degrees": np.degrees(angles).tolist(),
        "minimum_canonical_correlation": float(canonical.min()),
        "maximum_principal_angle_degrees": float(np.degrees(angles).max()),
    }


def relative_residual(observed: np.ndarray, expected: np.ndarray) -> tuple[float, float]:
    delta = np.abs(observed - expected)
    relative = delta / np.maximum(np.abs(expected), np.finfo(np.float64).tiny)
    return float(delta.max()), float(relative.max())


def validate_variance(result: dict) -> None:
    check(registered_variance_thresholds_passed(result),
          "Forged or incompatible PCA variance metadata or score variance")


def registered_variance_thresholds_passed(result: dict) -> bool:
    return bool(
        result["variance_max_relative_residual"] <= MAX_VARIANCE_RELATIVE_RESIDUAL and
        result["variance_ratio_max_relative_residual"] <= MAX_VARIANCE_RELATIVE_RESIDUAL and
        result["supplied_score_variance_max_relative_residual"] <=
        MAX_VARIANCE_RELATIVE_RESIDUAL and
        result["supplied_score_hvg_total_ratio_max_relative_residual"] <=
        MAX_VARIANCE_RELATIVE_RESIDUAL
    )


def validate_summary(summary: dict, computed: dict) -> None:
    check(summary == computed, "Forged summary differs from computed results")


def registered_recipe_passed(reconstruction: dict, loading_subspace: dict,
                             variance: dict) -> bool:
    return bool(
        reconstruction["coordinate_reconstruction_thresholds_passed"] and
        reconstruction["registered_hvg_loading_thresholds_passed"] and
        loading_subspace["registered_threshold_passed"] and
        variance["registered_thresholds_passed"]
    )


def analyze_study(study: str, path: Path) -> tuple[dict, list[dict]]:
    validate_input_identity(study, path)
    with h5py.File(path, "r") as source:
        check(source["uns/dataset_id"].asstr()[()] == STUDIES[study]["dataset_id"],
              f"{study}: dataset ID mismatch")
        x = read_matrix(source["layers/normalized"])
        z = source["obsm/X_pca"][:].astype(np.float64)
        loadings = source["varm/pca_loadings"][:].astype(np.float64)
        hvg = source["var/hvg"][:].astype(bool)
        stored_variance = source["uns/pca_variance/variance"][:].astype(np.float64)
        stored_ratio = source["uns/pca_variance/variance_ratio"][:].astype(np.float64)
    validate_structure(x, z, loadings, hvg)

    centered = x - x.mean(axis=0)
    z_hat = centered @ loadings
    reconstruction = reconstruction_metrics(z, z_hat, loadings, hvg)
    reconstruction["supplied_coordinate_column_mean_max_absolute"] = float(
        np.max(np.abs(z.mean(axis=0)))
    )

    hvg_components = top_components(centered[:, hvg])
    masked_loading_basis, _ = np.linalg.qr(loadings[hvg], mode="reduced")
    loading_subspace = subspace_metrics(masked_loading_basis, hvg_components["right"])
    loading_subspace["registered_threshold_passed"] = bool(
        loading_subspace["minimum_canonical_correlation"] >=
        MIN_SUBSPACE_CANONICAL_CORRELATION
    )

    expected_variance = hvg_components["values"] / (x.shape[0] - 1)
    hvg_total_variance = np.var(x[:, hvg], axis=0, ddof=1).sum()
    expected_ratio = expected_variance / hvg_total_variance
    supplied_score_variance = np.var(z, axis=0, ddof=1)
    supplied_score_ratio_using_hvg_total = supplied_score_variance / hvg_total_variance
    variance_abs, variance_rel = relative_residual(stored_variance, expected_variance)
    ratio_abs, ratio_rel = relative_residual(stored_ratio, expected_ratio)
    score_var_abs, score_var_rel = relative_residual(supplied_score_variance, stored_variance)
    score_ratio_abs, score_ratio_rel = relative_residual(
        supplied_score_ratio_using_hvg_total, stored_ratio
    )
    registered_variance = {
        "variance_max_absolute_residual": variance_abs,
        "variance_max_relative_residual": variance_rel,
        "variance_ratio_max_absolute_residual": ratio_abs,
        "variance_ratio_max_relative_residual": ratio_rel,
        "supplied_score_variance_max_absolute_residual": score_var_abs,
        "supplied_score_variance_max_relative_residual": score_var_rel,
        "supplied_score_hvg_total_ratio_max_absolute_residual": score_ratio_abs,
        "supplied_score_hvg_total_ratio_max_relative_residual": score_ratio_rel,
    }
    registered_variance["registered_thresholds_passed"] = (
        registered_variance_thresholds_passed(registered_variance)
    )

    full_components = top_components(centered)
    full_variance = full_components["values"] / (x.shape[0] - 1)
    full_ratio = full_variance / np.var(x, axis=0, ddof=1).sum()
    labeled_full_var_abs, labeled_full_var_rel = relative_residual(
        stored_variance, full_variance
    )
    labeled_full_ratio_abs, labeled_full_ratio_rel = relative_residual(
        stored_ratio, full_ratio
    )
    swapped_full_var_abs, swapped_full_var_rel = relative_residual(
        stored_ratio, full_variance
    )
    swapped_full_ratio_abs, swapped_full_ratio_rel = relative_residual(
        stored_variance, full_ratio
    )
    post_hoc_legacy = {
        "as_labeled_all_feature_variance_max_absolute_residual": labeled_full_var_abs,
        "as_labeled_all_feature_variance_max_relative_residual": labeled_full_var_rel,
        "as_labeled_all_feature_variance_ratio_max_absolute_residual":
            labeled_full_ratio_abs,
        "as_labeled_all_feature_variance_ratio_max_relative_residual":
            labeled_full_ratio_rel,
        "swapped_all_feature_variance_max_absolute_residual": swapped_full_var_abs,
        "swapped_all_feature_variance_max_relative_residual": swapped_full_var_rel,
        "swapped_all_feature_variance_ratio_max_absolute_residual":
            swapped_full_ratio_abs,
        "swapped_all_feature_variance_ratio_max_relative_residual":
            swapped_full_ratio_rel,
        "swapped_all_feature_thresholds_passed": bool(
            swapped_full_var_rel <= MAX_VARIANCE_RELATIVE_RESIDUAL and
            swapped_full_ratio_rel <= MAX_VARIANCE_RELATIVE_RESIDUAL
        ),
    }
    q_supplied, _ = np.linalg.qr(z - z.mean(axis=0), mode="reduced")
    supplied_vs_full = subspace_metrics(q_supplied, full_components["left"])
    rotation, _ = orthogonal_procrustes(z - z.mean(axis=0), full_components["scores"])
    aligned = (z - z.mean(axis=0)) @ rotation
    supplied_vs_full["orthogonal_procrustes_normalized_rms_residual"] = float(
        np.linalg.norm(aligned - full_components["scores"], ord="fro") /
        np.linalg.norm(z - z.mean(axis=0), ord="fro")
    )
    supplied_vs_full["pairwise_distance_pearson_correlation"] = float(
        np.corrcoef(pdist(z), pdist(full_components["scores"]))[0, 1]
    )
    supplied_vs_full["full_feature_component_boundary"] = full_components["boundary"]

    rows = []
    for index in range(50):
        rows.append({
            "dataset": study,
            "component": index + 1,
            "stored_variance": float(stored_variance[index]),
            "independent_hvg_variance": float(expected_variance[index]),
            "independent_all_feature_variance": float(full_variance[index]),
            "stored_variance_ratio": float(stored_ratio[index]),
            "independent_hvg_variance_ratio": float(expected_ratio[index]),
            "independent_all_feature_variance_ratio": float(full_ratio[index]),
            "loading_canonical_correlation":
                loading_subspace["canonical_correlations"][index],
            "loading_principal_angle_degrees":
                loading_subspace["principal_angles_degrees"][index],
            "supplied_vs_full_canonical_correlation":
                supplied_vs_full["canonical_correlations"][index],
            "supplied_vs_full_principal_angle_degrees":
                supplied_vs_full["principal_angles_degrees"][index],
        })

    result = {
        "input_sha256": STUDIES[study]["sha256"],
        "dimensions": {"cells": 600, "prepared_features": 1500,
                       "hvg_features": 1000, "components": 50},
        "reconstruction": reconstruction,
        "independent_hvg_eigenspace": {
            **loading_subspace,
            "component_boundary": hvg_components["boundary"],
        },
        "registered_hvg_variance_test": registered_variance,
        "post_hoc_legacy_all_feature_and_swapped_fields": post_hoc_legacy,
        "supplied_vs_all_prepared_features": supplied_vs_full,
        "registered_hvg_recipe_thresholds_passed": registered_recipe_passed(
            reconstruction, loading_subspace, registered_variance
        ),
    }
    return result, rows


def summary_rows(results: dict) -> list[dict]:
    rows = []
    for study, result in results["datasets"].items():
        reconstruction = result["reconstruction"]
        hvg_space = result["independent_hvg_eigenspace"]
        variance = result["registered_hvg_variance_test"]
        legacy = result["post_hoc_legacy_all_feature_and_swapped_fields"]
        contrast = result["supplied_vs_all_prepared_features"]
        rows.append({
            "dataset": study,
            "max_coordinate_residual": reconstruction["max_absolute_coordinate_residual"],
            "normalized_rms_residual": reconstruction["normalized_coordinate_residual_rms"],
            "loading_orthonormality_residual":
                reconstruction["selected_loading_orthonormality_max_absolute_residual"],
            "minimum_hvg_canonical_correlation":
                hvg_space["minimum_canonical_correlation"],
            "variance_max_relative_residual": variance["variance_max_relative_residual"],
            "variance_ratio_max_relative_residual":
                variance["variance_ratio_max_relative_residual"],
            "minimum_supplied_vs_full_canonical_correlation":
                contrast["minimum_canonical_correlation"],
            "maximum_supplied_vs_full_angle_degrees":
                contrast["maximum_principal_angle_degrees"],
            "procrustes_normalized_rms_residual":
                contrast["orthogonal_procrustes_normalized_rms_residual"],
            "pairwise_distance_correlation":
                contrast["pairwise_distance_pearson_correlation"],
            "registered_hvg_recipe_passed":
                result["registered_hvg_recipe_thresholds_passed"],
            "swapped_all_feature_legacy_pattern_passed":
                legacy["swapped_all_feature_thresholds_passed"],
        })
    return rows


def csv_text(rows: list[dict]) -> str:
    stream = io.StringIO(newline="")
    writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return stream.getvalue()


def render_outputs(results: dict, component_rows: list[dict]) -> dict[str, str]:
    return {
        "results.json": json.dumps(results, indent=2, sort_keys=True) + "\n",
        "components.csv": csv_text(component_rows),
        "summary.csv": csv_text(summary_rows(results)),
    }


def write_outputs(output: Path, results: dict, component_rows: list[dict]) -> None:
    output.mkdir(parents=True, exist_ok=True)
    for name, content in render_outputs(results, component_rows).items():
        (output / name).write_bytes(content.encode("utf-8"))


def verify_existing_outputs(output: Path, results: dict, component_rows: list[dict]) -> None:
    for name, expected in render_outputs(results, component_rows).items():
        path = output / name
        check(path.is_file(), f"Existing output is missing: {name}")
        check(path.read_bytes() == expected.encode("utf-8"),
              f"Forged or stale existing output: {name}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--human-input", type=Path, required=True)
    parser.add_argument("--mouse-input", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--verify-existing", action="store_true",
                        help="Recompute and compare existing result files without replacing them")
    args = parser.parse_args()
    inputs = {"human_immune": args.human_input,
              "mouse_pancreatic_islet": args.mouse_input}
    validate_input_set(inputs)
    results = {
        "predeclaration_commit": "a16d154ccf9cbb1217dfac0600109b8cc2f836f1",
        "source": {
            "repository": "openproblems-bio/datasets",
            "registered_current_recipe": {"commit": SOURCE_COMMIT, "files": SOURCE_FILES},
            "post_hoc_legacy_pattern": {
                "commit": LEGACY_SOURCE_COMMIT,
                "pca_script_sha256": LEGACY_PCA_SOURCE_SHA256,
                "qualification": (
                    "Algorithmic pattern only; the frozen H5ADs contain no producer commit "
                    "or dependency lock."
                ),
            },
            "contemporaneous_pre_release_snapshots": CONTEMPORANEOUS_SOURCE,
        },
        "release_metadata_from_s3_head": RELEASE_METADATA,
        "software": {"python": platform.python_version(), "h5py": h5py.__version__,
                     "numpy": np.__version__, "scipy": scipy.__version__,
                     "threadpoolctl": threadpoolctl.__version__, "blas_threads": 1},
        "thresholds": {
            "max_coordinate_residual": MAX_COORDINATE_RESIDUAL,
            "max_normalized_rms": MAX_NORMALIZED_RMS,
            "max_loading_orthonormality_residual": MAX_ORTHONORMALITY_RESIDUAL,
            "min_subspace_canonical_correlation": MIN_SUBSPACE_CANONICAL_CORRELATION,
            "max_variance_relative_residual": MAX_VARIANCE_RELATIVE_RESIDUAL,
        },
        "datasets": {},
    }
    rows = []
    # Pin all BLAS-backed eigendecomposition, SVD, QR and matrix-product work.
    # This is effective even when NumPy was imported before this module (as in pytest).
    with threadpool_limits(limits=1, user_api="blas"):
        for study, path in inputs.items():
            results["datasets"][study], component_rows = analyze_study(study, path)
            rows.extend(component_rows)
        if args.verify_existing:
            verify_existing_outputs(args.output, results, rows)
            print("Verified existing results.json, components.csv and summary.csv byte-for-byte")
        else:
            write_outputs(args.output, results, rows)
    print("Verified 1,200 cells, 3,000 prepared features and 100 supplied PCA components")
    print("Tested the registered 1,000-HVG recipe and the post-hoc legacy all-feature pattern")


if __name__ == "__main__":
    main()

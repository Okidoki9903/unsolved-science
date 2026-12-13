"""Mutation tests for the supplied-PCA numeric provenance audit."""

import importlib.util
import csv
import json
from pathlib import Path

import numpy as np
import pytest


HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("numeric_provenance", HERE / "analyze.py")
ANALYZE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ANALYZE)


def valid_arrays():
    x = np.zeros((600, 1500))
    z = np.zeros((600, 50))
    hvg = np.zeros(1500, dtype=bool)
    hvg[:1000] = True
    loadings = np.zeros((1500, 50))
    loadings[:50] = np.eye(50)
    return x, z, loadings, hvg


def valid_reconstruction():
    return {
        "max_absolute_coordinate_residual": 0.0,
        "coordinate_residual_rms": 0.0,
        "normalized_coordinate_residual_rms": 0.0,
        "selected_loading_orthonormality_max_absolute_residual": 0.0,
        "excluded_loading_max_absolute": 0.0,
    }


def test_changed_coordinate_is_rejected():
    _, z, loadings, hvg = valid_arrays()
    z[0, 0] = 1e-3
    with pytest.raises(ValueError, match="Changed coordinate"):
        ANALYZE.reconstruction_metrics(z, np.zeros_like(z), loadings, hvg, enforce=True)


def test_changed_coordinate_fails_aggregate_recipe_gate():
    reconstruction = valid_reconstruction()
    reconstruction["coordinate_reconstruction_thresholds_passed"] = False
    reconstruction["registered_hvg_loading_thresholds_passed"] = True
    subspace = {"registered_threshold_passed": True}
    variance = {"registered_thresholds_passed": True}
    assert not ANALYZE.registered_recipe_passed(reconstruction, subspace, variance)


def test_changed_hvg_flag_is_rejected():
    x, z, loadings, hvg = valid_arrays()
    hvg[999] = False
    with pytest.raises(ValueError, match="Changed HVG flag count"):
        ANALYZE.validate_structure(x, z, loadings, hvg)


def test_nonzero_excluded_loading_is_rejected():
    x, z, loadings, hvg = valid_arrays()
    loadings[-1, 0] = 1e-9
    with pytest.raises(ValueError, match="nonzero loading"):
        ANALYZE.validate_structure(x, z, loadings, hvg, enforce_registered_mask=True)


def test_forged_variance_is_rejected():
    expected = np.array([1.0, 0.5])
    forged = expected.copy()
    forged[0] *= 2
    _, relative = ANALYZE.relative_residual(forged, expected)
    result = {"variance_max_relative_residual": relative,
              "variance_ratio_max_relative_residual": 0.0,
              "supplied_score_variance_max_relative_residual": 0.0,
              "supplied_score_hvg_total_ratio_max_relative_residual": 0.0}
    with pytest.raises(ValueError, match="Forged"):
        ANALYZE.validate_variance(result)


def test_rotated_unequal_variance_scores_fail_registered_variance_gate():
    scores = np.zeros((600, 2))
    scores[0, 0] = 4.0
    scores[1, 1] = 1.0
    stored_variance = np.var(scores, axis=0, ddof=1)
    rotation = np.array([[1.0, -1.0], [1.0, 1.0]]) / np.sqrt(2.0)
    rotated_variance = np.var(scores @ rotation, axis=0, ddof=1)
    _, score_relative = ANALYZE.relative_residual(rotated_variance, stored_variance)
    result = {"variance_max_relative_residual": 0.0,
              "variance_ratio_max_relative_residual": 0.0,
              "supplied_score_variance_max_relative_residual": score_relative,
              "supplied_score_hvg_total_ratio_max_relative_residual": score_relative}
    assert not ANALYZE.registered_variance_thresholds_passed(result)


def test_duplicate_source_artifact_is_rejected(tmp_path):
    path = tmp_path / "input.h5ad"
    path.touch()
    with pytest.raises(ValueError, match="Duplicate study input"):
        ANALYZE.validate_input_set({"human_immune": path,
                                    "mouse_pancreatic_islet": path})


def test_missing_source_artifact_is_rejected(tmp_path):
    missing = tmp_path / "missing.h5ad"
    with pytest.raises(ValueError, match="input artifact is missing"):
        ANALYZE.validate_input_identity("human_immune", missing)


def test_forged_summary_file_is_rejected(tmp_path):
    results_path = HERE / "results.json"
    components_path = HERE / "components.csv"
    if not results_path.exists() or not components_path.exists():
        pytest.skip("Evidence-backed outputs have not been generated")
    results = json.loads(results_path.read_text())
    with components_path.open(newline="") as stream:
        component_rows = list(csv.DictReader(stream))
    ANALYZE.write_outputs(tmp_path, results, component_rows)
    summary = tmp_path / "summary.csv"
    summary.write_text(summary.read_text().replace("False", "True", 1))
    with pytest.raises(ValueError, match="Forged or stale existing output: summary.csv"):
        ANALYZE.verify_existing_outputs(tmp_path, results, component_rows)

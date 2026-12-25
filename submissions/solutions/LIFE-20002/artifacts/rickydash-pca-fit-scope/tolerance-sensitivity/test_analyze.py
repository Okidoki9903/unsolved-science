"""Mutation tests for the Logistic Regression stopping-tolerance sensitivity."""

import gzip
import importlib.util
import json
from pathlib import Path

import numpy as np
import pytest


HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("tolerance", HERE / "analyze.py")
ANALYZE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ANALYZE)


@pytest.mark.parametrize("mutated", [
    {"default_tolerance": 1e-3, "stricter_tolerance": 1e-8},
    {"default_tolerance": 1e-4, "stricter_tolerance": 1e-7},
])
def test_changed_runtime_tolerance_is_rejected(mutated):
    with pytest.raises(ValueError, match="registered tolerances"):
        ANALYZE.validate_registration(ANALYZE.ALGORITHMS, mutated)


def test_classifier_stopping_parameters_are_exact():
    default = ANALYZE.make_classifier("default_tolerance").get_params()
    strict = ANALYZE.make_classifier("stricter_tolerance").get_params()
    assert default["max_iter"] == strict["max_iter"] == 5000
    assert default["tol"] == 1e-4 and strict["tol"] == 1e-8
    assert {key for key in default if default[key] != strict[key]} == {"tol"}


def test_changed_numerical_path_is_rejected():
    with pytest.raises(ValueError, match="numerical paths"):
        ANALYZE.validate_registration(("scipy_gram", "feature_svd"), ANALYZE.TOLERANCES)


def test_unknown_projection_path_is_rejected():
    with pytest.raises(ValueError, match="Unknown numerical path"):
        ANALYZE.projections(np.zeros((3, 2)), np.arange(3), "unknown")


def test_changed_component_grid_is_rejected():
    with pytest.raises(ValueError, match="component-count grid"):
        ANALYZE.COMPONENT.validate_component_grid((10, 20, 50))


def test_wrong_source_hash_is_rejected(tmp_path):
    source = tmp_path / "source.h5ad"
    source.write_bytes(b"wrong")
    with pytest.raises(ValueError, match="SHA-256 mismatch"):
        ANALYZE.FEATURE.validate_source("human_immune", source)


def valid_structure():
    ids = np.array([f"cell_{i}" for i in range(600)])
    x = np.zeros((600, 1500))
    hvg = np.zeros(1500, dtype=bool)
    hvg[:1000] = True
    return ids, x, hvg


def test_changed_hvg_count_is_rejected():
    ids, x, hvg = valid_structure()
    hvg[0] = False
    with pytest.raises(ValueError, match="Changed HVG count"):
        ANALYZE.FEATURE.validate_structure(ids, x, hvg)


def test_duplicate_cell_is_rejected():
    ids, x, hvg = valid_structure()
    ids[1] = ids[0]
    with pytest.raises(ValueError, match="duplicate cell ID"):
        ANALYZE.FEATURE.validate_structure(ids, x, hvg)


def test_incomplete_scipy_anchor_is_rejected(tmp_path, monkeypatch):
    path = tmp_path / "anchor.csv.gz"
    with gzip.open(path, "wt") as stream:
        stream.write("dataset,cell_id\n")
    monkeypatch.setattr(ANALYZE, "SCIPY_ANCHOR_SHA256", ANALYZE.file_sha256(path))
    with pytest.raises(ValueError, match="1,200"):
        ANALYZE.load_scipy_anchor(path)


def test_changed_alternate_anchor_paths_are_rejected(tmp_path, monkeypatch):
    path = tmp_path / "alternate.json"
    path.write_text(json.dumps({"numpy_gram": {}}))
    monkeypatch.setattr(ANALYZE, "ALTERNATE_ANCHOR_SHA256", ANALYZE.file_sha256(path))
    with pytest.raises(ValueError, match="Unexpected alternate anchor paths"):
        ANALYZE.load_alternate_anchor(path)


def test_forged_frozen_label_is_rejected():
    with pytest.raises(ValueError, match="anchor label differs"):
        ANALYZE.validate_anchor_label("A", "B", "fixture")


def test_forged_alternate_changed_cell_set_is_rejected():
    with pytest.raises(ValueError, match="difference set differs"):
        ANALYZE.validate_alternate_difference_set({"cell_a"}, {"cell_b"}, "fixture")


def test_missing_margin_fit_is_rejected():
    batches = np.array(["A", "B"])
    keys = ANALYZE.expected_keys(batches)
    data = {
        "predictions": {key: np.array(["label"]) for key in keys},
        "margins": {key: np.array([0.5]) for key in keys},
        "warnings": {key: False for key in keys},
        "iterations": {key: 10 for key in keys},
    }
    del data["margins"][next(iter(keys))]
    with pytest.raises(ValueError, match="Incomplete margins"):
        ANALYZE.validate_predictions_complete(data, batches)


def test_line_ending_mutation_fails_byte_verification(tmp_path):
    path = tmp_path / "summary.csv"
    path.write_bytes(b"a,b\r\n")
    with pytest.raises(ValueError, match="Forged or stale"):
        ANALYZE.write_or_verify(path, b"a,b\n", True)


def test_prediction_parts_reconstruct_exact_payload(tmp_path):
    payload = bytes(range(256)) * 1000
    names = ANALYZE.write_or_verify_parts(tmp_path / "parts", payload, False)
    assert len(names) == 3
    assert b"".join((tmp_path / "parts" / name).read_bytes() for name in names) == payload
    assert ANALYZE.write_or_verify_parts(tmp_path / "parts", payload, True) == names


def test_prediction_part_mutation_fails_verification(tmp_path):
    payload = b"x" * (ANALYZE.PREDICTION_PART_BYTES + 1)
    names = ANALYZE.write_or_verify_parts(tmp_path / "parts", payload, False)
    (tmp_path / "parts" / names[0]).write_bytes(b"forged")
    with pytest.raises(ValueError, match="Forged or stale"):
        ANALYZE.write_or_verify_parts(tmp_path / "parts", payload, True)

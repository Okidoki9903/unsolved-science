"""Mutation tests for the PCA component-count sensitivity."""

import importlib.util
from pathlib import Path

import pytest


HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("component_count", HERE / "analyze.py")
ANALYZE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ANALYZE)


def test_changed_runtime_component_grid_is_rejected(monkeypatch):
    monkeypatch.setattr(ANALYZE, "COMPONENT_COUNTS", (10, 30, 40, 50))
    with pytest.raises(ValueError, match="component-count grid"):
        ANALYZE.validate_component_grid(ANALYZE.COMPONENT_COUNTS)


def test_wrong_source_hash_is_rejected(tmp_path):
    source = tmp_path / "source.h5ad"
    source.write_bytes(b"wrong")
    with pytest.raises(ValueError, match="SHA-256 mismatch"):
        ANALYZE.FEATURE.validate_source("human_immune", source)


def test_changed_hvg_count_is_rejected():
    ids, x, hvg = valid_structure()
    hvg[0] = False
    with pytest.raises(ValueError, match="Changed HVG count"):
        ANALYZE.FEATURE.validate_structure(ids, x, hvg)


def valid_structure():
    import numpy as np
    ids = np.array([f"cell_{i}" for i in range(600)])
    x = np.zeros((600, 1500))
    hvg = np.zeros(1500, dtype=bool)
    hvg[:1000] = True
    return ids, x, hvg


def test_duplicate_cell_is_rejected():
    ids, x, hvg = valid_structure()
    ids[1] = ids[0]
    with pytest.raises(ValueError, match="duplicate cell ID"):
        ANALYZE.FEATURE.validate_structure(ids, x, hvg)


def test_incomplete_anchor_is_rejected():
    with pytest.raises(ValueError, match="incomplete"):
        ANALYZE.validate_anchor_complete({}, {("study", "cell")})


def test_forged_anchor_prediction_is_rejected():
    with pytest.raises(ValueError, match="anchor prediction differs"):
        ANALYZE.validate_anchor_prediction("A", "B", "fixture")


def test_missing_lower_component_prediction_is_rejected():
    import numpy as np
    batches = np.array(["A", "B"])
    predictions = {
        (batch, panel, count, arm, method): np.array(["label"])
        for batch in batches
        for panel in ANALYZE.PANELS
        for count in ANALYZE.REGISTERED_COMPONENT_COUNTS
        for arm in ANALYZE.ARMS
        for method in ANALYZE.METHODS
    }
    del predictions["A", "all_prepared", 20, "all_cells", "knn"]
    with pytest.raises(ValueError, match="New prediction set is incomplete"):
        ANALYZE.validate_predictions_complete(predictions, batches)


def test_line_ending_mutation_fails_byte_verification(tmp_path):
    path = tmp_path / "summary.csv"
    path.write_bytes(b"a,b\r\n")
    with pytest.raises(ValueError, match="Forged or stale"):
        ANALYZE.write_or_verify(path, b"a,b\n", True)

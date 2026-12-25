"""Mutation tests for the PCA feature-panel sensitivity."""

import importlib.util
from pathlib import Path

import numpy as np
import pytest


HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("feature_panel", HERE / "analyze.py")
ANALYZE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ANALYZE)


def valid_structure():
    ids = np.array([f"cell_{i}" for i in range(600)])
    x = np.zeros((600, 1500))
    hvg = np.zeros(1500, dtype=bool)
    hvg[:1000] = True
    return ids, x, hvg


def test_wrong_source_hash_is_rejected(tmp_path):
    source = tmp_path / "source.h5ad"
    source.write_bytes(b"not the registered source")
    with pytest.raises(ValueError, match="SHA-256 mismatch"):
        ANALYZE.validate_source("human_immune", source)


def test_changed_hvg_count_is_rejected():
    ids, x, hvg = valid_structure()
    hvg[999] = False
    with pytest.raises(ValueError, match="Changed HVG count"):
        ANALYZE.validate_structure(ids, x, hvg)


def test_duplicate_cell_is_rejected():
    ids, x, hvg = valid_structure()
    ids[1] = ids[0]
    with pytest.raises(ValueError, match="duplicate cell ID"):
        ANALYZE.validate_structure(ids, x, hvg)


def test_incomplete_frozen_predictions_are_rejected():
    frozen = {("cell", "all_cells", "knn"): "A"}
    with pytest.raises(ValueError, match="incomplete"):
        ANALYZE.validate_complete_frozen(frozen, {"cell"})


def test_forged_published_prediction_is_rejected():
    with pytest.raises(ValueError, match="Published all-feature prediction differs"):
        ANALYZE.validate_frozen_prediction("A", "B", "fixture")


def test_line_ending_only_mutation_fails_byte_verification(tmp_path):
    path = tmp_path / "summary.csv"
    path.write_bytes(b"a,b\r\n1,2\r\n")
    with pytest.raises(ValueError, match="Forged or stale"):
        ANALYZE.write_or_verify(path, b"a,b\n1,2\n", True)

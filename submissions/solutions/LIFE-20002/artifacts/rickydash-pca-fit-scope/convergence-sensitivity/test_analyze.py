"""Mutation tests for the Logistic Regression iteration-budget sensitivity."""

import importlib.util
from pathlib import Path

import numpy as np
import pytest


HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("convergence", HERE / "analyze.py")
ANALYZE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ANALYZE)


@pytest.mark.parametrize("mutated", [
    {"default": 99, "higher_iteration": 5000},
    {"default": 100, "higher_iteration": 1000},
])
def test_changed_runtime_budget_is_rejected(monkeypatch, mutated):
    monkeypatch.setattr(ANALYZE, "BUDGETS", mutated)
    with pytest.raises(ValueError, match="iteration budgets"):
        ANALYZE.validate_budgets(ANALYZE.BUDGETS)


def test_classifier_budgets_are_exact():
    assert ANALYZE.make_classifier("default").max_iter == 100
    assert ANALYZE.make_classifier("higher_iteration").max_iter == 5000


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


def test_incomplete_anchor_is_rejected():
    with pytest.raises(ValueError, match="anchor is incomplete"):
        ANALYZE.validate_anchor_complete({}, {("study", "cell")})


def test_forged_anchor_prediction_is_rejected():
    with pytest.raises(ValueError, match="anchor differs"):
        ANALYZE.validate_anchor_prediction("A", "B", "fixture")


def test_missing_higher_iteration_prediction_is_rejected():
    batches = np.array(["A", "B"])
    predictions = {
        (batch, panel, count, budget, arm): np.array(["label"])
        for batch in batches
        for panel in ANALYZE.PANELS
        for count in ANALYZE.COMPONENT_COUNTS
        for budget in ANALYZE.REGISTERED_BUDGETS
        for arm in ANALYZE.ARMS
    }
    del predictions["A", "all_prepared", 20, "higher_iteration", "all_cells"]
    with pytest.raises(ValueError, match="prediction set is incomplete"):
        ANALYZE.validate_predictions_complete(predictions, batches)


def test_line_ending_mutation_fails_byte_verification(tmp_path):
    path = tmp_path / "summary.csv"
    path.write_bytes(b"a,b\r\n")
    with pytest.raises(ValueError, match="Forged or stale"):
        ANALYZE.write_or_verify(path, b"a,b\n", True)

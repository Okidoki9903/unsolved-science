"""Synthetic corruption tests for the post-prediction split audit."""

import json
import random
import tempfile
import unittest
from pathlib import Path

import anndata as ad
import pandas as pd

from audit_split import AuditError, audit_split


PARAMETERS = {"protocol": "batch_holdout", "obs_batch": "run_batch",
              "obs_label": "cell_type", "num_test_batches": 2, "seed": 0}


def fixture():
    batches = ["a", "b", "c", "d"] * 3
    labels = ["common", "common", "train-only", "query-only"] * 3
    source = ad.AnnData(
        obs=pd.DataFrame({
            "run_batch": pd.Categorical(batches, categories=["a", "b", "c", "d"]),
            "cell_type": pd.Categorical(labels, categories=["unused", "common", "train-only", "query-only"]),
        }, index=[f"cell-{i}" for i in range(12)]),
        var=pd.DataFrame({"feature_id": [f"feature-{i}" for i in range(5)]},
                         index=[f"gene-{i}" for i in range(5)]),
    )
    selected = random.Random(0).sample(["a", "b", "c", "d"], 2)
    return split(source, selected)


def split(source, selected):
    mask = source.obs["run_batch"].isin(selected)
    train, query = source[~mask].copy(), source[mask].copy()
    return split_by_ids(source, train.obs_names, query.obs_names)


def split_by_ids(source, train_ids, query_ids):
    train, query = source[list(train_ids)].copy(), source[list(query_ids)].copy()
    for obj in (train, query):
        obj.obs.rename(columns={"run_batch": "batch", "cell_type": "label"}, inplace=True)
    solution = query.copy()
    del query.obs["label"]
    return {"input": source, "train": train, "test": query, "solution": solution}


class SplitAuditTests(unittest.TestCase):
    def audit(self, objects, parameters=None):
        with tempfile.TemporaryDirectory() as tmp:
            paths = {name: Path(tmp) / f"{name}.h5ad" for name in objects}
            for name, obj in objects.items():
                obj.write_h5ad(paths[name])
            return audit_split(paths["input"], paths["train"], paths["test"], paths["solution"],
                               PARAMETERS if parameters is None else parameters)

    def test_zero_seed_provenance_and_complete_support(self):
        report = self.audit(fixture())
        json.dumps(report, allow_nan=False)
        self.assertEqual(report["parameters"], PARAMETERS)
        self.assertEqual(report["batches"]["selected_test_batches"], ["d", "b"])
        self.assertEqual(report["batches"]["seed_selection_check"], "passed")
        self.assertEqual(report["cells"]["test"], report["cells"]["solution"])
        self.assertEqual(report["cells"]["input"]["count"], 12)
        self.assertEqual(report["class_support"], [
            {"label": "common", "train": 3, "query": 3},
            {"label": "train-only", "train": 3, "query": 0},
            {"label": "query-only", "train": 0, "query": 3},
        ])
        self.assertEqual(report["unseen_query_labels"], ["query-only"])
        self.assertEqual(report["query_cells_with_unseen_labels"], 3)

    def test_omitted_seed_is_preserved_without_inventing_rng_history(self):
        params = {**PARAMETERS, "seed": None}
        report = self.audit(fixture(), params)
        self.assertIsNone(report["parameters"]["seed"])
        self.assertEqual(report["batches"]["seed_selection_check"], "not_applicable_unseeded")
        self.assertEqual(report["batches"]["selected_test_batches"], ["b", "d"])

    def test_wrong_seed_or_undeclared_protocol_is_rejected(self):
        with self.assertRaisesRegex(AuditError, "declared seed"):
            self.audit(fixture(), {**PARAMETERS, "seed": 123})
        with self.assertRaisesRegex(AuditError, "protocol"):
            self.audit(fixture(), {key: value for key, value in PARAMETERS.items() if key != "protocol"})

    def test_structural_and_label_corruptions_fail(self):
        cases = []
        objects = fixture()
        objects["solution"] = objects["solution"][::-1].copy()
        cases.append(("query/solution order", objects, "solution cell IDs or order"))
        objects = fixture()
        objects["test"] = objects["test"][:, ::-1].copy()
        cases.append(("features", objects, "feature IDs or order"))
        objects = fixture()
        objects["train"].var["feature_id"] = "wrong"
        cases.append(("feature identifiers", objects, "feature_id values or order"))
        objects = fixture()
        objects["train"].obs_names = [objects["test"].obs_names[0], *objects["train"].obs_names[1:]]
        cases.append(("overlap", objects, "cell IDs overlap"))
        objects = fixture()
        objects["test"] = objects["test"][1:].copy()
        objects["solution"] = objects["solution"][1:].copy()
        cases.append(("missing cell", objects, "full input partition"))
        objects = fixture()
        objects["input"].obs_names = ["cell-0", "cell-0", *objects["input"].obs_names[2:]]
        cases.append(("duplicate source IDs", objects, "duplicate cell IDs"))
        for label_field in ("label", "cell_type"):
            objects = fixture()
            objects["test"].obs[label_field] = objects["solution"].obs["label"]
            cases.append((f"retained {label_field}", objects, "retains label column"))
        for name in ("train", "solution"):
            objects = fixture()
            objects[name].obs["label"] = "wrong"
            cases.append((f"wrong {name} labels", objects, "label values differ"))
        objects = fixture()
        objects["test"].obs["batch"] = "wrong"
        cases.append(("forged batch metadata", objects, "batch values differ"))
        for name, objects, error in cases:
            with self.subTest(name=name), self.assertRaisesRegex(AuditError, error):
                self.audit(objects)

    def test_batch_contamination_is_rejected_even_when_cell_partition_is_valid(self):
        source = fixture()["input"]
        # A complete, ordered, nonoverlapping cell split that divides each batch.
        train_ids, query_ids = source.obs_names[:8], source.obs_names[8:]
        objects = split_by_ids(source, train_ids, query_ids)
        with self.assertRaisesRegex(AuditError, "batch values overlap"):
            self.audit(objects, {**PARAMETERS, "seed": None})


if __name__ == "__main__":
    unittest.main()

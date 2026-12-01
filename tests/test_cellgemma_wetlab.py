#!/usr/bin/env python3
"""Unit tests for Block 9: CellGemma cell_response_prediction, wet_lab_ready registry,
/wet-lab/ page, and web/data/wetlab_export.json partner export."""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "scripts"))

import build_community as bc  # noqa: E402
import submission_lib as sl  # noqa: E402

SCHEMA = sl.load_schema("submission.schema.json")
PID = "ARXB-30011"
PINNED_REV = "6212145e0131d3744171739ea5232afc6aaa7c76"
SAMPLE_HASH = "a" * 64


def _cell_pred(**extra) -> dict:
    d = {
        "schema_version": "1.0",
        "problem_id": PID,
        "contribution_type": "cell_response_prediction",
        "github_handle": "cgtestalice",
        "models_or_engines": ["google/cellgemma-e4b"],
        "summary": "Reproducible CellGemma cellular perturbation prediction for antigen restoration.",
        "date": "2026-12-01",
        "cell_response_prediction": {
            "model_id": "google/cellgemma-e4b",
            "model_version": PINNED_REV,
            "weights_sha256": SAMPLE_HASH,
            "license": "Apache-2.0",
            "input": {
                "cell_context": "Human resistant thyroid carcinoma cells (baseline low GPNMB expression)",
                "perturbation": "Small-molecule HDAC/epigenetic sensitizer candidate A (1 uM, 24h)",
                "perturbation_type": "small_molecule",
            },
            "output": {
                "predicted_genes": ["GPNMB", "HLA-A", "B2M"],
                "summary_metric": "Predicted +2.4 log2FC residual upregulation of GPNMB vs. mean-shift baseline.",
            },
            "seed": 42,
            "reproduce_command": "docker run --gpus all ghcr.io/unsolved-science/cellgemma:e4b --rev 6212145e0131 --seed 42",
            "proposed_assay": "Flow cytometry surface GPNMB + CAR T cytotoxicity co-culture at 48h",
            "cost_class": "tier_c_25k_100k_usd",
        },
    }
    d.update(extra)
    return d


class CellGemmaWetLabTests(unittest.TestCase):
    def setUp(self) -> None:
        self.paths: list[pathlib.Path] = []
        self.dirs: list[pathlib.Path] = []

    def tearDown(self) -> None:
        for p in self.paths:
            p.unlink(missing_ok=True)
        for d in sorted(self.dirs, key=lambda x: len(x.parts), reverse=True):
            if d.is_dir() and not any(d.iterdir()):
                d.rmdir()

    def test_schema_accepts_valid_cell_response_prediction_and_rejects_unpinned_hash(self) -> None:
        valid = _cell_pred()
        self.assertEqual(sl.validate_schema(valid, SCHEMA), [])

        bad = _cell_pred()
        bad["cell_response_prediction"]["weights_sha256"] = "not-a-sha256"
        errs = sl.validate_schema(bad, SCHEMA)
        self.assertTrue(errs, "bad weights_sha256 must fail schema")

    def test_cached_reference_sha256_is_verified_and_labeled_not_a_lab_result(self) -> None:
        pdir = sl.SOLUTIONS_DIR / PID
        art_dir = pdir / "artifacts" / "cgtestalice-ref"
        art_dir.mkdir(parents=True, exist_ok=True)
        ref_file = art_dir / "reference_run.json"
        ref_bytes = b'{"model":"google/cellgemma-e4b","seed":42,"gpnmb_lfc":2.4}\n'
        ref_file.write_bytes(ref_bytes)
        good_sha = hashlib.sha256(ref_bytes).hexdigest()

        sub_path = pdir / "cgtestalice-cellgemma-test.json"
        payload = _cell_pred(artifact_file="artifacts/cgtestalice-ref/reference_run.json")
        payload["cell_response_prediction"]["output"]["cached_reference_sha256"] = good_sha
        sub_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        self.paths.extend([sub_path, ref_file])
        self.dirs.extend([art_dir, pdir / "artifacts", pdir])

        res_ok = sl.check_submission(sub_path, lambda _pid: None)
        self.assertTrue(res_ok.ok, res_ok.errors)
        self.assertTrue(
            any("computational prediction, not a lab result" in h.lower() for h in res_ok.human_review),
            res_ok.human_review,
        )

        # Tampering with cached reference hash fails verification.
        payload["cell_response_prediction"]["output"]["cached_reference_sha256"] = "0" * 64
        sub_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        res_bad = sl.check_submission(sub_path, lambda _pid: None)
        self.assertFalse(res_bad.ok)
        self.assertTrue(any("cached_reference_sha256 mismatch" in e for e in res_bad.errors), res_bad.errors)

    def test_wetlab_ready_registry_and_export_have_real_catalog_problems(self) -> None:
        ready = json.loads((ROOT / "web" / "data" / "wetlab_ready.json").read_text(encoding="utf-8"))
        ref = ready["cellgemma_reference"]
        self.assertEqual(ref["model_id"], "google/cellgemma-e4b")
        self.assertEqual(ref["license"], "Apache-2.0")
        self.assertEqual(ref["pinned_revision"], PINNED_REV)
        self.assertIn("huggingface.co/google/cellgemma-e4b", ref["huggingface_url"])

        cat = sl.catalog()
        self.assertGreaterEqual(len(ready["ready_problems"]), 8)
        for item in ready["ready_problems"]:
            self.assertIn(item["problem_id"], cat, item["problem_id"])
            for field in ("target", "assay_type", "cost_class", "reason"):
                self.assertTrue(item.get(field), f"{item['problem_id']} missing {field}")

        # Build empirical track + partner export with a synthetic cell_response_prediction.
        r = sl.Result(path=f"submissions/solutions/{PID}/cgtestalice-pred.json", ok=True, data=_cell_pred())
        emp = bc.empirical_track([r], include_curated_ready=True)
        self.assertGreaterEqual(emp["counts"]["wet_lab_ready"], 8)
        self.assertEqual(emp["counts"]["predictions"], 1)
        self.assertEqual(emp["predictions"][0]["disclaimer"], "Computational prediction, not a lab result.")

        # Never marks a problem formally solved.
        prog = bc.progress_summary([r], [])
        self.assertEqual(prog["solved"], 0)

        exp = bc.wetlab_export([r], emp)
        self.assertGreaterEqual(exp["counts"]["ready_problems"], 8)
        self.assertGreaterEqual(exp["counts"]["cellgemma_fit_problems"], 5)
        self.assertIn("not lab results", exp["disclaimer"].lower())
        opp = next(o for o in exp["opportunities"] if o["problem_id"] == PID)
        self.assertEqual(len(opp["predictions"]), 1)
        self.assertTrue(opp["proposed_assay"])
        self.assertTrue(opp["required_budget_class"])

    def test_wetlab_page_export_and_docs_present(self) -> None:
        self.assertTrue((ROOT / "web" / "wet-lab" / "index.html").is_file())
        self.assertTrue((ROOT / "web" / "data" / "wetlab_export.json").is_file())
        for doc in (ROOT / "web" / "agent.txt", ROOT / "web" / "llms.txt"):
            txt = doc.read_text(encoding="utf-8")
            self.assertIn("cell_response_prediction", txt, str(doc))
            self.assertIn("wetlab_export.json", txt, str(doc))
            self.assertIn("/wet-lab/", txt, str(doc))


if __name__ == "__main__":
    unittest.main(verbosity=2)

#!/usr/bin/env python3
"""Unit tests for Block 2: CellGemma reproducibility kit (no GPU, no Hub download)."""
from __future__ import annotations

import contextlib
import io
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parent.parent
KIT_DIR = ROOT / "scripts" / "cellgemma"
sys.path.insert(0, str(KIT_DIR))
import prompt_utils as pu  # noqa: E402
import run_prediction as rp  # noqa: E402

FIXTURE_PATH = KIT_DIR / "fixtures" / "tiny_fixture.json"


class CellGemmaKitTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.fx = json.loads(FIXTURE_PATH.read_text(encoding="utf-8"))

    def test_prompt_assembly_small_molecule_crispr_cytokine_and_combinatorial(self) -> None:
        # Small molecule
        sm_text = pu.format_perturbation_spec(self.fx["small_molecule"])
        self.assertIn("Drug name: Panobinostat", sm_text)
        self.assertIn("Drug SMILES: Cc1[nH]c2ccccc2c1CCNCc1ccc(/C=C/C(=O)NO)cc1", sm_text)
        self.assertIn("Concentration: 0.5 uM", sm_text)
        prompt = pu.build_prompt(sm_text, self.fx["baseline_genes"], self.fx["mean_global_genes"])
        self.assertTrue(prompt.startswith(pu.PROMPT_INSTRUCTION))
        self.assertIn("Source: ACTB GAPDH EEF1A1 RPLP0 B2M MALAT1", prompt)
        self.assertIn("Mean Global prediction: ACTB GAPDH B2M EEF1A1 RPLP0 MALAT1", prompt)
        self.assertTrue(prompt.endswith("Target: "))

        # CRISPR knockdown
        cr_text = pu.format_perturbation_spec(self.fx["crispr"])
        self.assertTrue(cr_text.startswith("Gene knockdown: MYC is a proto-oncogene"))

        # Cytokine
        cy_text = pu.format_perturbation_spec(self.fx["cytokine"])
        self.assertIn("Cytokine: IFNG", cy_text)
        self.assertIn("interferon gamma", cy_text)

        # Combinatorial: each perturbation written in full, one after another
        combo = pu.format_perturbation_spec({
            "kind": "combinatorial",
            "items": [self.fx["small_molecule"], self.fx["crispr"]],
        })
        self.assertIn("Drug name: Panobinostat", combo)
        self.assertIn("Gene knockdown: MYC", combo)
        self.assertIn("\n\n", combo)

    def test_stage1_parser_accepts_residual_tokens_and_rejects_chat(self) -> None:
        toks = pu.parse_stage1_output(self.fx["canned_stage1_output"])
        self.assertEqual(toks, ["+GPNMB", "+HLA-A", "-MYC", "+CD274", "-MKI67"])
        with self.assertRaises(ValueError):
            pu.parse_stage1_output("Sure! Here are the top genes affected by Panobinostat:")
        with self.assertRaises(ValueError):
            pu.parse_stage1_output("")

    def test_hash_helper_is_deterministic(self) -> None:
        h1 = pu.sha256_file(FIXTURE_PATH)
        h2 = pu.sha256_bytes(FIXTURE_PATH.read_bytes())
        self.assertEqual(len(h1), 64)
        self.assertEqual(h1, h2)

    def test_inference_requires_a_full_revision(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            genes = root / "genes.txt"
            genes.write_text("GENE1\n", encoding="utf-8")
            out = root / "out"
            args = [
                "--weights-dir", td,
                "--baseline-genes-file", str(genes),
                "--mean-global-genes-file", str(genes),
                "--perturbation-kind", "clinical_treatment",
                "--treatment-name", "fixture",
                "--seed", "42",
                "--output-dir", str(out),
            ]
            with (
                mock.patch.object(rp, "compute_weight_hashes", return_value=[]),
                mock.patch.object(rp, "run_local_inference", return_value="+GENE1") as infer,
                contextlib.redirect_stdout(io.StringIO()),
            ):
                for revision in ("main", "stable", pu.OFFICIAL_REVISION[:12], ""):
                    with self.subTest(revision=revision), contextlib.redirect_stderr(io.StringIO()) as err:
                        rc = rp.main([*args, "--revision", revision])
                        self.assertEqual(rc, 2)
                        self.assertIn("full 40-character", err.getvalue())
                        infer.assert_not_called()
                        self.assertFalse(out.exists())

                self.assertEqual(rp.main(args), 0)
                infer.assert_called_once()
                record = json.loads((out / "cell_response_prediction.json").read_text(encoding="utf-8"))
                self.assertEqual(record["revision"], pu.OFFICIAL_REVISION)

    def test_cli_help_prompt_only_and_refusal_without_weights(self) -> None:
        help_res = subprocess.run(
            [sys.executable, str(KIT_DIR / "run_prediction.py"), "--help"],
            capture_output=True,
            text=True,
        )
        self.assertEqual(help_res.returncode, 0, help_res.stderr)
        self.assertIn("--assemble-prompt-only", help_res.stdout)
        self.assertIn("--seed", help_res.stdout)

        with tempfile.TemporaryDirectory() as td:
            tdp = pathlib.Path(td)
            base_f = tdp / "base.txt"
            mean_f = tdp / "mean.txt"
            base_f.write_text(" ".join(self.fx["baseline_genes"]) + "\n", encoding="utf-8")
            mean_f.write_text(" ".join(self.fx["mean_global_genes"]) + "\n", encoding="utf-8")

            # Prompt-only mode succeeds without weights or GPU.
            out_dir = tdp / "out"
            rc_prompt = rp.main([
                "--assemble-prompt-only",
                "--perturbation-kind", "small_molecule",
                "--drug-name", "Panobinostat",
                "--smiles", self.fx["small_molecule"]["smiles"],
                "--dose", "0.5 uM",
                "--baseline-genes-file", str(base_f),
                "--mean-global-genes-file", str(mean_f),
                "--seed", "42",
                "--output-dir", str(out_dir),
            ])
            self.assertEqual(rc_prompt, 0)
            self.assertTrue((out_dir / "prompt.txt").is_file())

            # Full inference without weights exits cleanly with code 2 (not an unhandled crash).
            no_w = subprocess.run(
                [
                    sys.executable,
                    str(KIT_DIR / "run_prediction.py"),
                    "--perturbation-kind", "small_molecule",
                    "--drug-name", "Panobinostat",
                    "--smiles", self.fx["small_molecule"]["smiles"],
                    "--dose", "0.5 uM",
                    "--baseline-genes-file", str(base_f),
                    "--mean-global-genes-file", str(mean_f),
                    "--seed", "42",
                    "--output-dir", str(out_dir),
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(no_w.returncode, 2)
            self.assertIn("--weights-dir", no_w.stderr)
            self.assertIn("huggingface-cli download", no_w.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)

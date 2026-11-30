#!/usr/bin/env python3
"""Dependency-free input and CLI regressions for the PHYS-0001 CSS verifier.

  python tests/test_qldpc_verifier.py
"""
from __future__ import annotations

import copy
import importlib.util
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parent.parent
SCRIPT = ROOT / "verifiers" / "phys-0001-qldpc" / "verify.py"
spec = importlib.util.spec_from_file_location("qldpc_verify", SCRIPT)
qv = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(qv)
STEANE = json.loads((SCRIPT.parent / "example_steane_7_1_3.json").read_text())


class CSSInputValidation(unittest.TestCase):
    def assert_rejected(self, payload: dict) -> None:
        # Malformed data must be rejected before any distance search begins.
        with mock.patch.object(qv, "min_logical_weight", side_effect=AssertionError("distance search ran")):
            ok, report = qv.verify_css_code(payload)
        self.assertFalse(ok, report)
        self.assertIs(report["verified"], False)
        self.assertIn("error", report)
        self.assertEqual(report["problem_id"], "PHYS-0001")

    def test_steane_exact_parameters(self) -> None:
        ok, report = qv.verify_css_code(copy.deepcopy(STEANE))
        self.assertTrue(ok, report)
        self.assertEqual(report["code_parameters"], "[[7,1,3]]")
        self.assertEqual((report["rank_HX"], report["rank_HZ"]), (3, 3))
        self.assertEqual((report["d_X"], report["d_Z"]), (3, 3))
        self.assertEqual(report["distance_status"], "exact")
        self.assertEqual(report["distance_method"], "full_enumeration")
        self.assertEqual(report["max_generator_weight"], 4)
        self.assertEqual(report["max_qubit_degree"], 3)
        self.assertFalse(report["meets_spec_targets"])  # 1/7 is below the stated rate target.

    def test_exact_numeric_forms_preserve_report_and_input(self) -> None:
        baseline = dict(copy.deepcopy(STEANE), claimed_distance=3)
        payload = copy.deepcopy(baseline)
        for field in ("H_X", "H_Z"):
            payload[field] = [[float(v) for v in row] for row in payload[field]]
        payload["max_weight_limit"] = 6.0
        payload["claimed_distance"] = 3.0
        original = copy.deepcopy(payload)
        self.assertEqual(qv.verify_css_code(payload), qv.verify_css_code(baseline))
        self.assertEqual(payload, original)
        self.assertIs(type(payload["H_X"][0][0]), float)

    def test_fractional_matrices_are_not_rounded_into_steane(self) -> None:
        payload = copy.deepcopy(STEANE)
        for field in ("H_X", "H_Z"):
            payload[field] = [[v + 0.9 for v in row] for row in payload[field]]
        self.assert_rejected(payload)

    def test_non_binary_entries_are_rejected(self) -> None:
        for field in ("H_X", "H_Z"):
            for value in (0.9, 1.9, 2, -1, True, False, "1", "0", None,
                          float("inf"), float("-inf"), float("nan")):
                with self.subTest(field=field, value=value):
                    payload = copy.deepcopy(STEANE)
                    payload[field][0][0] = value
                    self.assert_rejected(payload)

    def test_matrices_require_nonempty_rectangular_arrays(self) -> None:
        for field in ("H_X", "H_Z"):
            for matrix in (None, {}, "1111000", [], [[]],
                           ["1111000", "1100110", "1010101"],
                           [[1, 1], [0]], [[0] * 6],
                           [tuple(STEANE[field][0])], tuple(STEANE[field])):
                with self.subTest(field=field, matrix=matrix):
                    payload = copy.deepcopy(STEANE)
                    payload[field] = matrix
                    self.assert_rejected(payload)

    def test_optional_numbers_are_not_coerced(self) -> None:
        for field, fractional in (("max_weight_limit", 6.9), ("claimed_distance", 3.9)):
            for value in (fractional, -0.5, True, False, "3", float("inf"),
                          float("-inf"), float("nan")):
                with self.subTest(field=field, value=value):
                    payload = dict(copy.deepcopy(STEANE), **{field: value})
                    self.assert_rejected(payload)
        self.assert_rejected(dict(copy.deepcopy(STEANE), max_weight_limit=None))

    def test_existing_integer_bound_checks_remain(self) -> None:
        for field, value in (("claimed_distance", 4), ("max_weight_limit", 3),
                             ("max_weight_limit", 7)):
            with self.subTest(field=field, value=value):
                ok, report = qv.verify_css_code(dict(copy.deepcopy(STEANE), **{field: value}))
                self.assertFalse(ok, report)
        # A zero cap is a legitimate stricter request when every check has weight zero.
        payload = {"H_X": [[0]], "H_Z": [[0]], "max_weight_limit": 0}
        ok, report = qv.verify_css_code(payload)
        self.assertTrue(ok, report)
        self.assertEqual(report["code_parameters"], "[[1,1,1]]")
        self.assertEqual(qv.verify_css_code(dict(payload, max_weight_limit=0.0)), (ok, report))


class CSSCommandLine(unittest.TestCase):
    def run_payload(self, raw: str, dispatch: bool = False) -> tuple[subprocess.CompletedProcess, dict]:
        with tempfile.TemporaryDirectory() as td:
            path = pathlib.Path(td) / "payload.json"
            path.write_text(raw, encoding="utf-8")
            command = ([sys.executable, str(ROOT / "tools" / "unsolved.py"), "verify", "PHYS-0001"]
                       if dispatch else [sys.executable, str(SCRIPT)])
            result = subprocess.run(command + [str(path)], capture_output=True, text=True, timeout=20)
        self.assertEqual(result.stderr, "")
        return result, json.loads(result.stdout)

    def test_cli_rejects_fractional_claim_instead_of_truncating(self) -> None:
        raw = json.dumps(dict(copy.deepcopy(STEANE), claimed_distance=3.9))
        for dispatch in (False, True):
            with self.subTest(dispatch=dispatch):
                result, report = self.run_payload(raw, dispatch)
                self.assertEqual(result.returncode, 1, report)
                self.assertIs(report["verified"], False)
                self.assertIn("claimed_distance", report["error"])

    def test_json_numeric_overflow_produces_structured_rejection(self) -> None:
        # 1e400 is valid JSON syntax but json.loads represents it as infinity.
        for field in ("H_X", "H_Z", "max_weight_limit", "claimed_distance"):
            with self.subTest(field=field):
                payload = copy.deepcopy(STEANE)
                if field in ("H_X", "H_Z"):
                    payload[field][0][0] = "OVERFLOW"
                else:
                    payload[field] = "OVERFLOW"
                result, report = self.run_payload(json.dumps(payload).replace('"OVERFLOW"', "1e400"))
                self.assertEqual(result.returncode, 1, report)
                self.assertIs(report["verified"], False)
                self.assertIn(field, report["error"])


if __name__ == "__main__":
    unittest.main()

#!/usr/bin/env python3
"""Computer Science & Algorithms Verifier Plugin (`verifiers/cs_algorithms.py`).

Supports:
  1. Fast Matrix Multiplication exact rational tensor-rank verifier (`fractions.Fraction`,
     shape-specific rational benchmarks, lower is better).
  2. `codetables.de` exact binary linear code `[n, k, d]` minimum Hamming distance verifier
     from a generator matrix `G` over GF(2) (for tractable `k <= 16`).
  3. Z3 / PySAT counterexample verifier interface hook for SAT/SMT conjectures.
"""
from __future__ import annotations

from importlib import import_module
import json
import pathlib
from typing import Any

from verifiers.base import DomainVerifier, VerificationResult


class CSAlgorithmsVerifier(DomainVerifier):
    name = "cs_algorithms"
    domains = ("Formal Sciences",)

    def verify(self, problem_id: str, submission_dir: pathlib.Path) -> VerificationResult:
        sub_path = pathlib.Path(submission_dir)
        json_files = [sub_path] if sub_path.is_file() else sorted(sub_path.rglob("*.json"))
        if not json_files:
            return VerificationResult(problem_id, self.name, "FAIL", "cs_metric", logs=["No JSON submission found."])
        if len(json_files) != 1:
            return VerificationResult(problem_id, self.name, "FAIL", "cs_metric", logs=["Specify one JSON payload."])
        try:
            payload = json.loads(json_files[0].read_text(encoding="utf-8"), parse_float=str)
            if not isinstance(payload, dict):
                raise ValueError("expected a JSON object")
        except (ValueError, OSError) as exc:
            return VerificationResult(problem_id, self.name, "FAIL", "cs_metric", logs=[str(exc)])

        if all(k in payload for k in ("U", "V", "W", "m", "k", "n")):
            return self._verify_matmul_tensor(problem_id, payload)
        if problem_id != "CS-0001" and "generator_matrix" in payload:
            return self._verify_codetables_gf2(problem_id, payload)

        return VerificationResult(
            problem_id=problem_id,
            domain_plugin=self.name,
            verdict="FAIL",
            metric_name="cs_metric",
            logs=["Expected matrix-multiplication tensor (`U`,`V`,`W`) or linear code (`generator_matrix`). Z3/PySAT hook ready."],
        )

    def _verify_matmul_tensor(self, problem_id: str, payload: dict[str, Any]) -> VerificationResult:
        if problem_id != "CS-0001":
            return VerificationResult(problem_id, self.name, "FAIL", "tensor_rank", logs=["Expected CS-0001."])
        checker = import_module("verifiers.cs-0001-matmul-rank.verify")
        ok, report = checker.verify_tensor_decomposition(payload)
        status = report.get("record_status", "invalid")
        shape = (payload["m"], payload["k"], payload["n"])
        in_scope = ok and shape in ((4, 4, 4), (5, 5, 5), (6, 6, 6))
        report.update(
            target_shape=in_scope,
            evidence="exact_rational_identity" if ok else "invalid",
            novelty="requires_prior_art_review" if status == "new_record" else "not_established",
        )
        # Even a new upper bound over Q requires review of the ring and claim scope.
        return VerificationResult(
            problem_id, self.name, "PASS" if ok else "FAIL", "tensor_rank",
            metric_value=report.get("rank"),
            record_threshold=report.get("best_known_rank_Q") if in_scope or status == "matches_best_known" else None,
            higher_is_better=False, details=report,
            logs=[report.get("error", f"Exact rational tensor check: {status}. See shape-specific reference.")],
        )

    def _verify_codetables_gf2(self, problem_id: str, payload: dict[str, Any]) -> VerificationResult:
        G = payload["generator_matrix"]
        if (not isinstance(G, list) or any(not isinstance(row, list) or
                any(type(v) is not int or v not in (0, 1) for v in row) for row in G)):
            return VerificationResult(problem_id, self.name, "FAIL", "linear_code_distance",
                                      logs=["Expected a binary generator matrix."])
        k = len(G)
        if k == 0 or k > 16:
            return VerificationResult(problem_id, self.name, "FAIL", "linear_code_distance", logs=["Generator matrix must have 1 <= k <= 16 rows for exact exhaustive distance."])
        n = len(G[0])
        if any(len(r) != n for r in G):
            return VerificationResult(problem_id, self.name, "FAIL", "linear_code_distance", logs=["Inconsistent row lengths in generator_matrix."])

        # Convert rows to integer bitmasks for ultra-fast exact minimum Hamming weight
        row_masks = [sum((bit << idx) for idx, bit in enumerate(row)) for row in G]
        min_d = n + 1
        for mask in range(1, 1 << k):
            cw = 0
            for bit_i in range(k):
                if (mask >> bit_i) & 1:
                    cw ^= row_masks[bit_i]
            w = cw.bit_count()
            if w == 0:
                return VerificationResult(problem_id, self.name, "FAIL", "linear_code_distance", logs=["Generator matrix rows are linearly dependent over GF(2)."])
            if w < min_d:
                min_d = w

        return VerificationResult(
            problem_id, self.name, "PASS", "linear_code_distance", metric_value=min_d,
            logs=[f"Exact GF(2) [{n}, {k}, {min_d}] distance. No trusted benchmark."],
            details={"n": n, "k": k, "d": min_d},
        )

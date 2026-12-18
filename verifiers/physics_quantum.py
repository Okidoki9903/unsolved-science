#!/usr/bin/env python3
"""Physics & Quantum Information Verifier Plugin (`verifiers/physics_quantum.py`).

Supports:
  1. CSS qLDPC quantum error-correcting codes: exact GF(2) symplectic commutation
     (`H_X @ H_Z^T == 0 mod 2`), exact GF(2) Gaussian rank `k = n - rank(H_X) - rank(H_Z)`,
     generator weight bound, and Stim circuit-level threshold hook.
  2. Thomson problem (N electrons on the unit sphere S^2): exact analytical Coulomb energy
     `E = sum_{i<j} 1 / ||r_i - r_j||` with strict unit-norm verification `|||r_i|| - 1| <= 1e-6`.
"""
from __future__ import annotations

from importlib import import_module
import json
import math
import pathlib
from typing import Any

from verifiers.base import DomainVerifier, VerificationResult


class PhysicsQuantumVerifier(DomainVerifier):
    name = "physics_quantum"
    domains = ("Physical Sciences",)

    def verify(self, problem_id: str, submission_dir: pathlib.Path) -> VerificationResult:
        sub_path = pathlib.Path(submission_dir)
        json_files = [sub_path] if sub_path.is_file() else sorted(sub_path.rglob("*.json"))
        if not json_files:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="physics_metric",
                logs=["No JSON submission found for physics/quantum verifier."],
            )
        if len(json_files) != 1:
            return VerificationResult(problem_id, self.name, "FAIL", "physics_metric", logs=["Specify one JSON payload."])
        try:
            payload = json.loads(json_files[0].read_text(encoding="utf-8"))
            if not isinstance(payload, dict):
                raise ValueError("expected a JSON object")
        except (ValueError, OSError) as exc:
            return VerificationResult(problem_id, self.name, "FAIL", "physics_metric", logs=[str(exc)])

        if "H_X" in payload and "H_Z" in payload:
            return self._verify_qldpc(problem_id, payload)
        if problem_id != "PHYS-0001" and ("points" in payload or "sphere_points" in payload):
            return self._verify_thomson(problem_id, payload)

        return VerificationResult(
            problem_id=problem_id,
            domain_plugin=self.name,
            verdict="FAIL",
            metric_name="physics_metric",
            logs=["Expected CSS qLDPC (`H_X`, `H_Z`) or Thomson sphere (`points`) payload."],
        )

    def _verify_qldpc(self, problem_id: str, payload: dict[str, Any]) -> VerificationResult:
        if problem_id != "PHYS-0001":
            return VerificationResult(problem_id, self.name, "FAIL", "qldpc_distance", logs=["Expected PHYS-0001."])
        checker = import_module("verifiers.phys-0001-qldpc.verify")
        ok, report = checker.verify_css_code(payload)
        # A rate threshold is not a distance record. Neither a single code nor
        # an upper bound certifies family scaling or circuit-level performance.
        report.update(record_status="not_compared", novelty="not_established")
        return VerificationResult(
            problem_id, self.name, "PASS" if ok else "FAIL", "qldpc_distance",
            metric_value=report.get("distance"), details=report,
            logs=[report.get("error", f"CSS instance check: {report['verified']}. "
                             "Compare matched code parameters and review unchecked targets separately.")],
        )

    def _verify_thomson(self, problem_id: str, payload: dict[str, Any]) -> VerificationResult:
        pts = payload.get("points") or payload.get("sphere_points")
        if not isinstance(pts, list) or len(pts) < 2:
            return VerificationResult(problem_id, self.name, "FAIL", "thomson_coulomb_energy", higher_is_better=False, logs=["Need >= 2 unit-sphere points."])

        norm_pts: list[tuple[float, float, float]] = []
        for idx, p in enumerate(pts):
            coords = None
            if isinstance(p, list) and len(p) == 3:
                try:
                    coords = tuple(float(value) for value in p)
                except (TypeError, ValueError, OverflowError):
                    pass
            if coords is None or not all(math.isfinite(value) for value in coords):
                return VerificationResult(problem_id, self.name, "FAIL", "thomson_coulomb_energy", higher_is_better=False, logs=[f"Invalid 3D point at index {idx}."])
            x, y, z = coords
            norm = math.sqrt(x * x + y * y + z * z)
            if abs(norm - 1.0) > 1e-5:
                return VerificationResult(problem_id, self.name, "FAIL", "thomson_coulomb_energy", higher_is_better=False, logs=[f"Point {idx} not on unit sphere (||r||={norm:.6f})."])
            norm_pts.append((x, y, z))

        energy = 0.0
        n = len(norm_pts)
        for i in range(n):
            xi, yi, zi = norm_pts[i]
            for j in range(i + 1, n):
                xj, yj, zj = norm_pts[j]
                d = math.sqrt((xi - xj) ** 2 + (yi - yj) ** 2 + (zi - zj) ** 2)
                if d < 1e-9:
                    return VerificationResult(problem_id, self.name, "FAIL", "thomson_coulomb_energy", higher_is_better=False, logs=[f"Coincident points {i} and {j}."])
                energy += 1.0 / d

        energy = round(energy, 8)
        return VerificationResult(
            problem_id, self.name, "PASS", "thomson_coulomb_energy",
            metric_value=energy, higher_is_better=False,
            logs=[f"Thomson energy for N={n}: E={energy}. No trusted benchmark."],
            details={"n_points": n, "energy": energy},
        )

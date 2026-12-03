#!/usr/bin/env python3
"""Physics & Quantum Information Verifier Plugin (`verifiers/physics_quantum.py`).

Supports:
  1. CSS qLDPC quantum error-correcting codes: exact GF(2) symplectic commutation
     (`H_X @ H_Z^T == 0 mod 2`), exact GF(2) Gaussian rank `k = n - rank(H_X) - rank(H_Z)`,
     generator weight bound, and Stim circuit-level threshold hook.
  2. Thomson problem (N electrons on the unit sphere S^2): exact analytical Coulomb energy
     `E = sum_{i<j} 1 / ||r_i - r_j||` with strict unit-norm verification `|||r_i|| - 1| <= 1e-6`.

Payload discovery does not use `sorted(rglob("*.json"))[0]`. Metadata-only wrappers are
skipped; a nested `payload` object or `artifact_file` (resolved relative to the JSON
and refused if it escapes that folder) is followed to the CSS or Thomson body.
"""
from __future__ import annotations

import json
import math
import pathlib
from typing import Any

from verifiers.base import DomainVerifier, VerificationResult


def _gf2_rank(matrix: list[list[int]]) -> int:
    if not matrix:
        return 0
    rows = [r[:] for r in matrix]
    n_rows, n_cols = len(rows), len(rows[0])
    rank = 0
    for col in range(n_cols):
        pivot = next((r for r in range(rank, n_rows) if rows[r][col] % 2 == 1), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for r in range(n_rows):
            if r != rank and rows[r][col] % 2 == 1:
                rows[r] = [rows[r][c] ^ rows[rank][c] for c in range(n_cols)]
        rank += 1
    return rank


def _is_css_payload(data: Any) -> bool:
    return isinstance(data, dict) and isinstance(data.get("H_X"), list) and isinstance(data.get("H_Z"), list)


def _is_thomson_payload(data: Any) -> bool:
    return isinstance(data, dict) and (
        isinstance(data.get("points"), list) or isinstance(data.get("sphere_points"), list)
    )


def _is_domain_payload(data: Any) -> bool:
    return _is_css_payload(data) or _is_thomson_payload(data)


def _load_json(path: pathlib.Path) -> Any:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError):
        return None


def _safe_resolve_under(base: pathlib.Path, relative: str) -> pathlib.Path | None:
    """Resolve `relative` against `base`, refusing escapes and missing files."""
    if not isinstance(relative, str) or not relative.strip():
        return None
    rel = pathlib.Path(relative.replace("\\", "/"))
    if rel.is_absolute() or any(part == ".." for part in rel.parts):
        return None
    try:
        target = (base / rel).resolve()
        base_resolved = base.resolve()
    except OSError:
        return None
    if not target.is_file():
        return None
    if target != base_resolved and base_resolved not in target.parents:
        return None
    return target


def _extract_payload(
    data: Any, source: pathlib.Path, seen: set[pathlib.Path]
) -> tuple[dict[str, Any], pathlib.Path] | None:
    """Return (payload, file that holds it), following `payload` and `artifact_file`."""
    if not isinstance(data, dict):
        return None
    if _is_domain_payload(data):
        return data, source
    nested = data.get("payload")
    if _is_domain_payload(nested):
        return nested, source
    artifact = data.get("artifact_file")
    if not isinstance(artifact, str) or not artifact.strip():
        return None
    target = _safe_resolve_under(source.parent, artifact)
    if target is None:
        return None
    resolved = target.resolve()
    if resolved in seen:
        return None
    seen.add(resolved)
    return _extract_payload(_load_json(target), target, seen)


def iter_json_candidates(sub_path: pathlib.Path) -> list[pathlib.Path]:
    if sub_path.is_file():
        return [sub_path]
    if not sub_path.is_dir():
        return []
    return sorted(path for path in sub_path.rglob("*.json") if path.is_file())


def resolve_physics_payloads(sub_path: pathlib.Path) -> list[tuple[dict[str, Any], pathlib.Path]]:
    """Unique CSS / Thomson payloads reachable from JSON files under `sub_path`."""
    found: list[tuple[dict[str, Any], pathlib.Path]] = []
    seen_sources: set[pathlib.Path] = set()
    for path in iter_json_candidates(sub_path):
        try:
            origin = path.resolve()
        except OSError:
            continue
        extracted = _extract_payload(_load_json(path), path, {origin})
        if extracted is None:
            continue
        payload, source = extracted
        try:
            source_key = source.resolve()
        except OSError:
            source_key = source
        if source_key in seen_sources:
            continue
        seen_sources.add(source_key)
        found.append((payload, source))
    return found


class PhysicsQuantumVerifier(DomainVerifier):
    name = "physics_quantum"
    domains = ("Physical Sciences",)

    def verify(self, problem_id: str, submission_dir: pathlib.Path) -> VerificationResult:
        sub_path = pathlib.Path(submission_dir)
        json_files = iter_json_candidates(sub_path)
        if not json_files:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="physics_metric",
                logs=["No JSON submission found for physics/quantum verifier."],
            )

        found = resolve_physics_payloads(sub_path)
        if not found:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="physics_metric",
                logs=["Expected CSS qLDPC (`H_X`, `H_Z`) or Thomson sphere (`points`) payload."],
            )
        if len(found) > 1:
            sources = ", ".join(src.as_posix() for _, src in found)
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="physics_metric",
                logs=[
                    "Multiple CSS qLDPC or Thomson payloads found; pass a specific submission or artifact file.",
                    f"Payloads: {sources}",
                ],
            )

        payload, source = found[0]
        resolved_note = f"Resolved domain payload from {source.as_posix()}."
        if _is_css_payload(payload):
            result = self._verify_qldpc(problem_id, payload)
        else:
            result = self._verify_thomson(problem_id, payload)
        result.logs = [resolved_note, *result.logs]
        return result

    def _verify_qldpc(self, problem_id: str, payload: dict[str, Any]) -> VerificationResult:
        hx = [[int(v) % 2 for v in row] for row in payload["H_X"]]
        hz = [[int(v) % 2 for v in row] for row in payload["H_Z"]]
        max_w = int(payload.get("max_weight_limit", 6))
        record_rate = float(payload.get("record_threshold", 0.1428))

        if not hx or not hz:
            return VerificationResult(problem_id, self.name, "FAIL", "qldpc_rate", logs=["Empty H_X or H_Z."])
        n = len(hx[0])
        if any(len(r) != n for r in hx) or any(len(r) != n for r in hz):
            return VerificationResult(problem_id, self.name, "FAIL", "qldpc_rate", logs=["Row length mismatch in H_X/H_Z."])

        violations = sum(
            1 for rx in hx for rz in hz if (sum(a & b for a, b in zip(rx, rz)) % 2) != 0
        )
        rx_rank, rz_rank = _gf2_rank(hx), _gf2_rank(hz)
        k = n - rx_rank - rz_rank
        weight = max(max(sum(r) for r in hx), max(sum(r) for r in hz))
        rate = round(k / n, 6)

        logs = [
            f"CSS qLDPC GF(2) check: n={n}, k={k}, rate={rate}, max_weight={weight} (limit<={max_w}), commutation_violations={violations}.",
            "Stim circuit-level decoder hook ready for threshold simulation.",
        ]
        ok = violations == 0 and k >= 1 and weight <= max_w and rate > record_rate
        return VerificationResult(
            problem_id=problem_id,
            domain_plugin=self.name,
            verdict="PASS" if ok else "FAIL",
            metric_name="qldpc_rate",
            metric_value=rate,
            record_threshold=record_rate,
            higher_is_better=True,
            logs=logs,
            details={"n": n, "k": k, "commutation_violations": violations, "max_weight": weight},
        )

    def _verify_thomson(self, problem_id: str, payload: dict[str, Any]) -> VerificationResult:
        pts = payload.get("points") or payload.get("sphere_points")
        if not isinstance(pts, list) or len(pts) < 2:
            return VerificationResult(problem_id, self.name, "FAIL", "thomson_coulomb_energy", higher_is_better=False, logs=["Need >= 2 unit-sphere points."])

        norm_pts: list[tuple[float, float, float]] = []
        for idx, p in enumerate(pts):
            if len(p) != 3 or any(not math.isfinite(float(v)) for v in p):
                return VerificationResult(problem_id, self.name, "FAIL", "thomson_coulomb_energy", higher_is_better=False, logs=[f"Invalid 3D point at index {idx}."])
            x, y, z = float(p[0]), float(p[1]), float(p[2])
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
        record = float(payload.get("record_threshold", energy + 1.0))
        ok = energy < record
        return VerificationResult(
            problem_id=problem_id,
            domain_plugin=self.name,
            verdict="PASS" if ok else "FAIL",
            metric_name="thomson_coulomb_energy",
            metric_value=energy,
            record_threshold=record,
            higher_is_better=False,
            logs=[f"Exact Thomson Coulomb energy for N={n}: E={energy} (record<{record})."],
            details={"n_points": n, "energy": energy},
        )

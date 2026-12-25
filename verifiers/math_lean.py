#!/usr/bin/env python3
"""Pilot 1 — Full Lean 4 Mathematical Proof Verifier Plugin (`verifiers/math_lean.py`).

Enforces:
  1. Static anti-gaming & soundness scan via `tools/lean_check.py` (zero `sorry`, zero `admit`,
     zero custom `axiom`, zero `native_decide`/`unsafe`/`implemented_by`/`extern`/`opaque`,
     no metaprogramming or IO hooks, no vacuous/tautological statements).
  2. Kernel compilation and independent replay with an axiom allowlist.
  3. Statement and dependency comparison against the pinned challenge with `lake comparator`.
     A passing verdict requires both kernel replay and comparison.
"""
from __future__ import annotations

import os
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import lean_check  # noqa: E402
from verifiers.base import DomainVerifier, VerificationResult  # noqa: E402

CHALLENGES_DIR = ROOT / "formal" / "challenges"


def resolve_trusted_challenge(problem_id: str) -> tuple[pathlib.Path | None, str | None]:
    """Read the canonical challenge from the repository's challenge directory."""
    pid = problem_id.strip().upper()
    path = CHALLENGES_DIR / f"{pid}.lean"
    if not path.is_file():
        return None, None
    return path, path.read_text(encoding="utf-8", errors="replace")


class MathLeanVerifier(DomainVerifier):
    name = "math_lean"
    domains = ("Formal Sciences",)

    def verify(self, problem_id: str, submission_dir: pathlib.Path) -> VerificationResult:
        logs: list[str] = []
        sub_path = pathlib.Path(submission_dir)
        lean_files = [sub_path] if sub_path.is_file() and sub_path.suffix == ".lean" else sorted(sub_path.rglob("*.lean"))
        if not lean_files:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="lean_proof_verified",
                metric_value=0.0,
                record_threshold=0.5,
                higher_is_better=True,
                logs=["No .lean proof file found in submission directory."],
            )

        # Resolve canonical target STRICTLY from trusted repo `formal/challenges/<ID>.lean`
        challenge_path, challenge_src = resolve_trusted_challenge(problem_id)

        all_static_ok = True

        for lf in lean_files:
            lean_res = lean_check.LeanResult(path=str(lf))
            lean_check.static_scan(lf, lean_res)
            if not lean_res.ok or lean_res.errors:
                all_static_ok = False
                for e in lean_res.errors:
                    logs.append(f"[STATIC FAIL] {lf.name}: {e}")
            else:
                logs.append(f"[STATIC OK] {lf.name}: zero sorry/admit/unauthorized axioms/vacuous statements.")

        if not all_static_ok:
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="lean_proof_verified",
                metric_value=0.0,
                record_threshold=0.5,
                higher_is_better=True,
                is_intermediate_or_modified=False,
                logs=logs,
                details={"lean_files": [f.name for f in lean_files], "stage": "static_scan"},
            )

        # Fail-closed #1: Never mark Solved without a pinned trusted `formal/challenges/<ID>.lean`
        if challenge_path is None or challenge_src is None:
            logs.append(
                f"[GOLDEN RULE FAIL-CLOSED] No pinned canonical challenge file "
                f"`formal/challenges/{problem_id.upper()}.lean` exists; cannot mark Solved without "
                "a pinned statement and `lake comparator`."
            )
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="lean_proof_verified",
                metric_value=0.0,
                record_threshold=0.5,
                higher_is_better=True,
                is_intermediate_or_modified=True,
                logs=logs,
                details={
                    "lean_files": [f.name for f in lean_files],
                    "stage": "missing_canonical_challenge",
                    "static_ok": True,
                    "kernel_checked": False,
                    "comparator_checked": False,
                },
            )

        # Fail-closed #2: Require Lean 4 kernel replay + `lake comparator` against pinned challenge
        run_compile = os.environ.get("RUN_LEAN_COMPILE", "1") != "0"
        lake = lean_check.lean_bin()
        if not run_compile or not lake:
            logs.append(
                "[GOLDEN RULE FAIL-CLOSED] Lean 4 kernel replay and `lake comparator` are required "
                f"to verify `{challenge_path.relative_to(ROOT).as_posix()}`."
            )
            return VerificationResult(
                problem_id=problem_id,
                domain_plugin=self.name,
                verdict="FAIL",
                metric_name="lean_proof_verified",
                metric_value=0.0,
                record_threshold=0.5,
                higher_is_better=True,
                is_intermediate_or_modified=True,
                logs=logs,
                details={
                    "lean_files": [f.name for f in lean_files],
                    "stage": "kernel_and_comparator_required",
                    "challenge_file": challenge_path.relative_to(ROOT).as_posix(),
                    "static_ok": True,
                    "kernel_checked": False,
                    "comparator_checked": False,
                },
            )

        for lf in lean_files:
            src = lf.read_text(encoding="utf-8", errors="replace")
            r = lean_check.LeanResult(path=str(lf))
            lean_check.compile_and_audit(
                lf,
                src,
                r,
                lake,
                reference=challenge_src,
                is_reference=False,
            )
            if not r.ok or r.kernel_rechecked is not True:
                if r.ok and r.kernel_rechecked is not True:
                    r.fail("independent kernel recheck did not run")
                logs.extend(f"[KERNEL/COMPARATOR FAIL] {lf.name}: {e}" for e in r.errors)
                return VerificationResult(
                    problem_id=problem_id,
                    domain_plugin=self.name,
                    verdict="FAIL",
                    metric_name="lean_proof_verified",
                    metric_value=0.0,
                    record_threshold=0.5,
                    higher_is_better=True,
                    logs=logs,
                    details={
                        "challenge_file": challenge_path.relative_to(ROOT).as_posix(),
                        "kernel_checked": bool(r.kernel_rechecked),
                        "comparator_checked": True,
                        "compiled": r.compiled,
                        "declarations": r.declarations,
                    },
                )
            logs.append(
                f"[KERNEL+COMPARATOR OK] {lf.name}: compiled={r.compiled}, "
                f"kernel_rechecked={r.kernel_rechecked}, declarations={r.declarations}."
            )

        return VerificationResult(
            problem_id=problem_id,
            domain_plugin=self.name,
            verdict="PASS",
            metric_name="lean_proof_verified",
            metric_value=1.0,
            solution_scope_verified=True,
            record_threshold=0.5,
            higher_is_better=True,
            is_intermediate_or_modified=False,
            logs=logs,
            details={
                "lean_files": [f.name for f in lean_files],
                "challenge_file": challenge_path.relative_to(ROOT).as_posix(),
                "kernel_checked": True,
                "comparator_checked": True,
            },
        )

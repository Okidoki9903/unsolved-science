#!/usr/bin/env python3
"""CI entrypoint for System-1 Triage -> Domain Verifier Dispatch + Read-Only Grader Guard.

Security invariants:
  1. Read-Only Grader Guard: Any PR that modifies both `submissions/` and any grader/triage
     file (`verifiers/`, `triage/`, `.github/workflows/`, `scripts/ci_triage_and_verify.py`)
     is rejected immediately so agents cannot tamper with the grader.
  2. System-1 Decision Gate runs first on every changed submission directory.
  3. Passing submissions are dispatched to their domain verifier under a hard timeout.
  4. Golden Rule: `can_mark_solved` is True ONLY when `verdict == "PASS"`,
     `strictly_beats_record == True`, and `not is_intermediate_or_modified`.
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from verifiers.runner import run_pipeline  # noqa: E402

GRADER_PROTECTED_PREFIXES = (
    "verifiers/",
    "triage/",
    "tools/lean_check.py",
    "tools/cell_response_check.py",
    "scripts/ci_triage_and_verify.py",
    ".github/workflows/",
)


def changed_files(base_ref: str) -> list[str]:
    try:
        out = subprocess.run(
            ["git", "diff", "--name-only", "--diff-filter=AMR", f"{base_ref}...HEAD"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        ).stdout
    except subprocess.CalledProcessError:
        out = subprocess.run(
            ["git", "diff", "--name-only", "--diff-filter=AMR", base_ref, "HEAD"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        ).stdout
    return [line.strip().replace("\\", "/") for line in out.splitlines() if line.strip()]


MAINTAINER_SUBMISSION_EXEMPT_PREFIXES = (
    "submissions/triage/",
)


def check_grader_readonly(files: list[str]) -> list[str]:
    touched_subs = [
        f for f in files
        if f.startswith("submissions/") and not f.startswith(MAINTAINER_SUBMISSION_EXEMPT_PREFIXES)
    ]
    touched_graders = [f for f in files if f.startswith(GRADER_PROTECTED_PREFIXES)]
    if touched_subs and touched_graders:
        return [
            f"GRADER_TAMPERING_BLOCKED: PR modifies submissions ({touched_subs[:3]}) "
            f"and protected verifier/triage code ({touched_graders[:3]}) in the same PR."
        ]
    return []


def declared_lean_proof(manifest: pathlib.Path) -> pathlib.Path | None:
    """Return the declared Lean artifact for a changed solution or milestone."""
    if manifest.is_symlink():
        return None
    try:
        data = json.loads(manifest.read_text(encoding="utf-8"))
        if not isinstance(data, dict) or data.get("contribution_type") not in ("solution", "milestone"):
            return None
        proof = data.get("proof_file")
        if not isinstance(proof, str):
            return None
        path = (manifest.parent / proof).resolve()
    except (OSError, ValueError, RuntimeError):
        return None
    if path.suffix == ".lean" and path.is_relative_to(manifest.parent.resolve() / "artifacts") and path.is_file():
        return path
    return None


def discover_changed_submission_targets(files: list[str]) -> list[tuple[pathlib.Path, pathlib.Path | None]]:
    changed_paths: dict[pathlib.Path, set[pathlib.Path]] = {}
    for rel in files:
        parts = pathlib.PurePosixPath(rel).parts
        if len(parts) < 4 or parts[:2] != ("submissions", "solutions"):
            continue
        sub_dir = ROOT.joinpath(*parts[:3])
        if sub_dir.is_dir():
            changed_paths.setdefault(sub_dir, set()).add(pathlib.Path(*parts[3:]))

    targets = []
    for sub_dir, paths in sorted(changed_paths.items()):
        proofs: set[pathlib.Path] = set()
        remaining = paths.copy()
        resolved_sub_dir = sub_dir.resolve()
        for manifest in sorted(sub_dir.glob("*.json")):
            proof = declared_lean_proof(manifest)
            if proof is None:
                continue
            bundle = pathlib.Path("artifacts") / manifest.stem
            declared_paths = {manifest.relative_to(sub_dir), proof.relative_to(resolved_sub_dir)}
            related = {p for p in paths if p in declared_paths or p.is_relative_to(bundle)}
            if related:
                proofs.add(proof)
                remaining.difference_update(related)
        targets.extend((sub_dir, proof) for proof in sorted(proofs))
        if remaining:
            targets.append((sub_dir, None))
    return targets


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="CI System-1 Triage & Universal Verifier Dispatcher")
    parser.add_argument("--base", default=None, help="Git base ref (e.g. origin/main)")
    parser.add_argument("--timeout", type=int, default=int(os.environ.get("VERIFIER_TIMEOUT_S", "120")))
    args = parser.parse_args(argv)

    if not args.base:
        print("No --base specified; running plugin registry self-check only.")
        from verifiers.registry import PLUGINS
        print(f"Loaded {len(PLUGINS)} domain verifier plugins: {sorted(PLUGINS.keys())}")
        return 0

    files = changed_files(args.base)
    tamper_errs = check_grader_readonly(files)
    if tamper_errs:
        for e in tamper_errs:
            print(e, file=sys.stderr)
        return 1

    targets = discover_changed_submission_targets(files)
    if not targets:
        print("No changed submissions under submissions/solutions/ — triage & verifier dispatch skipped cleanly.")
        return 0

    failed = False
    for sub_dir, lean_proof in targets:
        res = run_pipeline(
            problem_id=sub_dir.name.upper(),
            submission_dir=sub_dir,
            timeout_seconds=args.timeout,
            plugin_override="math_lean" if lean_proof is not None else None,
            verification_path=lean_proof,
        )
        print(json.dumps(res, indent=2, ensure_ascii=False))
        if res["triage"]["verdict"] != "PASS_TO_VERIFIER":
            failed = True
        elif res["verification"] and res["verification"]["verdict"] != "PASS":
            failed = True
        elif (
            res["verification"]
            and res["verification"].get("details", {}).get("status") == "prediction_awaiting_human_review"
        ):
            print(
                f"[INFO] {pid}: valid wet_lab_prediction — prédiction, en attente de revue humaine "
                "(can_mark_solved=false, points_eligible=false)."
            )

    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())

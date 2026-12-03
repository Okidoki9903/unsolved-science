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


def discover_changed_submission_targets(files: list[str]) -> list[tuple[str, pathlib.Path]]:
    targets: dict[str, pathlib.Path] = {}
    for rel in files:
        if not rel.startswith("submissions/solutions/"):
            continue
        parts = rel.split("/")
        if len(parts) >= 3:
            pid = parts[2].upper()
            sub_dir = ROOT / "submissions" / "solutions" / parts[2]
            if sub_dir.exists():
                targets[pid] = sub_dir
    return sorted(targets.items())


DEFERRED_LEAN_STAGES = frozenset({
    "missing_canonical_challenge",
    "kernel_and_comparator_required",
})


def is_deferred_lean_verification(verification: dict | None) -> bool:
    """Return True when `math_lean` passed static checks and preserved fail-closed
    `can_mark_solved=False` / `points_eligible=False`, deferring full kernel/comparator
    verification to `lean-verify.yml` and maintainer review."""
    if not isinstance(verification, dict):
        return False
    if verification.get("domain_plugin") != "math_lean":
        return False
    details = verification.get("details")
    if not isinstance(details, dict):
        return False
    return (
        details.get("static_ok") is True
        and details.get("stage") in DEFERRED_LEAN_STAGES
        and verification.get("can_mark_solved") is False
        and verification.get("points_eligible") is False
    )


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
    for pid, sub_dir in targets:
        res = run_pipeline(problem_id=pid, submission_dir=sub_dir, timeout_seconds=args.timeout)
        print(json.dumps(res, indent=2, ensure_ascii=False))
        if res["triage"]["verdict"] != "PASS_TO_VERIFIER":
            failed = True
        elif res["verification"] and res["verification"]["verdict"] != "PASS":
            if is_deferred_lean_verification(res["verification"]):
                stage = res["verification"]["details"]["stage"]
                print(
                    f"[INFO] {pid}: static Lean checks passed; full verification deferred ({stage}; can_mark_solved=false).",
                    file=sys.stderr,
                )
            else:
                failed = True

    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())

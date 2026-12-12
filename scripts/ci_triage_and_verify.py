#!/usr/bin/env python3
"""CI entrypoint for System-1 Triage -> Domain Verifier Dispatch + Read-Only Grader Guard.

Security invariants:
  1. Read-Only Grader Guard: Any PR that modifies both `submissions/` and any grader/triage
     file (`verifiers/`, `triage/`, `.github/workflows/`, `scripts/ci_triage_and_verify.py`)
     is rejected immediately so agents cannot tamper with the grader.
  2. System-1 Decision Gate runs first on every changed submission directory.
  3. Passing submissions are dispatched to their domain verifier under a hard timeout,
     except reductions, which are reviewed by maintainers.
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


def discover_changed_submission_targets(files: list[str]) -> dict[pathlib.Path, list[pathlib.Path]]:
    targets: dict[pathlib.Path, list[pathlib.Path]] = {}
    for rel in files:
        path = pathlib.Path(rel)
        parts = path.parts
        if len(parts) < 4 or parts[:2] != ("submissions", "solutions"):
            continue
        sub_dir = ROOT.joinpath(*parts[:3])
        if sub_dir.is_dir():
            targets.setdefault(sub_dir, []).append(pathlib.Path(*parts[3:]))
    return targets


def reduction_only(sub_dir: pathlib.Path, paths: list[pathlib.Path]) -> bool:
    metadata_files: set[pathlib.Path] = set()
    for path in paths:
        if len(path.parts) == 1 and path.suffix == ".json":
            metadata_files.add(sub_dir / path)
        elif len(path.parts) >= 3 and path.parts[0] == "artifacts":
            # The directory under artifacts/ shares the submission JSON's stem.
            metadata_files.add(sub_dir / f"{path.parts[1]}.json")
        else:
            return False

    for path in metadata_files:
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return False
        if not isinstance(data, dict) or data.get("contribution_type") != "reduction":
            return False
    return bool(metadata_files)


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
    for sub_dir, paths in sorted(targets.items()):
        res = run_pipeline(
            problem_id=sub_dir.name.upper(),
            submission_dir=sub_dir,
            timeout_seconds=args.timeout,
            human_review_only=reduction_only(sub_dir, paths),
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

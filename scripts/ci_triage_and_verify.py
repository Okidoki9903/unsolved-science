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
import shutil
import subprocess
import tempfile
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


def artifact_roots(value: object) -> set[pathlib.Path]:
    """Include a declared artifact bundle, or an individual legacy flat artifact."""
    roots: set[pathlib.Path] = set()
    if isinstance(value, list):
        for item in value:
            roots.update(artifact_roots(item))
    elif isinstance(value, dict):
        for key, item in value.items():
            if isinstance(item, (dict, list)):
                roots.update(artifact_roots(item))
            elif (key == "paper" or key.endswith("_file")) and isinstance(item, str):
                path = pathlib.Path(item)
                if path.parts[:1] == ("artifacts",):
                    if len(path.parts) < 2 or ".." in path.parts:
                        raise ValueError(f"Invalid artifact reference: {item}")
                    roots.add(pathlib.Path(*path.parts[:2]))
    return roots


def discover_changed_submission_targets(files: list[str], staging: pathlib.Path) -> list[tuple[str, pathlib.Path]]:
    by_problem: dict[str, set[pathlib.Path]] = {}
    for rel in files:
        parts = pathlib.Path(rel).parts
        if len(parts) >= 4 and parts[:2] == ("submissions", "solutions"):
            by_problem.setdefault(parts[2], set()).add(pathlib.Path(*parts[3:]))

    targets = []
    for pid, changed in sorted(by_problem.items()):
        home = ROOT / "submissions" / "solutions" / pid
        entries = sorted(home.glob("*.json"))
        if len(entries) == 1:
            # Older single-entry problems can have auxiliary files in flat layouts.
            targets.append((pid, home))
            continue
        claimed: set[pathlib.Path] = set()
        for entry in entries:
            if entry.is_symlink():
                raise ValueError(f"Submission entry is a symlink: {entry}")
            roots = artifact_roots(json.loads(entry.read_text(encoding="utf-8")))
            roots.add(pathlib.Path("artifacts") / entry.stem)
            affected = {p for p in changed if p == pathlib.Path(entry.name)
                        or any(p == root or root in p.parents for root in roots)}
            if not affected:
                continue
            claimed.update(affected)
            dest = staging / pid / entry.stem
            dest.mkdir(parents=True)
            shutil.copyfile(entry, dest / entry.name)
            for root in sorted(roots):
                source = home / root
                if source.resolve() != home.resolve() / root or source.is_symlink():
                    raise ValueError(f"Unexpected symlink in submission artifacts: {source}")
                if not source.exists():
                    continue
                paths = source.rglob("*") if source.is_dir() else [source]
                for path in paths:
                    if path.is_symlink():
                        raise ValueError(f"Unexpected symlink in submission artifacts: {path}")
                    if path.is_file():
                        target = dest / path.relative_to(home)
                        target.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copyfile(path, target)
            targets.append((pid, dest))
        if unknown := changed - claimed:
            raise ValueError(f"{pid}: cannot assign changed files to a submission: {sorted(map(str, unknown))}")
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

    with tempfile.TemporaryDirectory() as temp:
        try:
            targets = discover_changed_submission_targets(files, pathlib.Path(temp))
        except (ValueError, OSError) as exc:
            print(f"Submission discovery failed: {exc}", file=sys.stderr)
            return 1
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
                failed = True

    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())

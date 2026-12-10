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


def _owner_submission_for_artifact(pid_dir: pathlib.Path, rel: str, *, root: pathlib.Path | None = None) -> pathlib.Path | None:
    """Return the submission JSON in `pid_dir` that references this changed artifact path."""
    parts = rel.replace("\\", "/").split("/")
    # submissions/solutions/<PID>/artifacts/...
    if len(parts) < 5 or parts[3] != "artifacts":
        return None
    art_rel = "/".join(parts[3:])
    base = root or ROOT
    changed = (base / rel).resolve() if (base / rel).exists() else None
    stem = parts[4]
    # Common layout: artifacts/<submission-stem>/file  ->  <submission-stem>.json
    if not stem.endswith(".json"):
        candidate = pid_dir / f"{stem}.json"
        if candidate.is_file():
            return candidate
    for sub in sorted(pid_dir.glob("*.json")):
        try:
            data = json.loads(sub.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError, UnicodeDecodeError):
            continue
        if not isinstance(data, dict):
            continue
        for key in ("artifact_file", "proof_file", "paper"):
            ref = data.get(key)
            if not isinstance(ref, str) or not ref.strip():
                continue
            ref_norm = ref.replace("\\", "/").lstrip("./")
            if art_rel == ref_norm or art_rel.startswith(ref_norm.rstrip("/") + "/"):
                return sub
            if changed is None:
                continue
            try:
                ref_path = (pid_dir / ref).resolve()
            except OSError:
                continue
            if changed == ref_path:
                return sub
            if ref_path.is_dir() and (changed == ref_path or ref_path in changed.parents):
                return sub
    return None


def discover_changed_submission_targets(files: list[str], *, root: pathlib.Path | None = None) -> list[tuple[str, pathlib.Path]]:
    """Map changed files to specific submission entry points, not the whole problem folder.

    Passing `submissions/solutions/<PID>/` to a domain verifier is unsafe: plugins that
    read the first JSON in that directory hit an unrelated older submission (e.g.
    PHYS-0001's `0jz-m1-bb72-12-6.json`). Prefer the changed submission JSON, or the
    submission that owns a changed artifact. Fall back to the changed JSON artifact
    itself only when no owner can be resolved.
    """
    base = root or ROOT
    targets: dict[pathlib.Path, str] = {}
    for rel in files:
        rel = rel.strip().replace("\\", "/")
        if not rel.startswith("submissions/solutions/"):
            continue
        parts = rel.split("/")
        if len(parts) < 4:
            continue
        pid = parts[2].upper()
        pid_dir = base / "submissions" / "solutions" / parts[2]
        entry: pathlib.Path | None = None
        if len(parts) == 4 and parts[3].endswith(".json"):
            entry = base / rel
        elif len(parts) >= 5 and parts[3] == "artifacts":
            entry = _owner_submission_for_artifact(pid_dir, rel, root=base)
            if entry is None and rel.endswith(".json"):
                entry = base / rel
        if entry is not None and entry.exists():
            targets[entry.resolve()] = pid
    return sorted((pid, path) for path, pid in targets.items())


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

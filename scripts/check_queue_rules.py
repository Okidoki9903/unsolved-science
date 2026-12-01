#!/usr/bin/env python3
"""PR queue-rules check (Rule 2: bundle size cap for spec_audit / reduction / dead_end).

Modes:
  python scripts/check_queue_rules.py --base origin/main   (PR diff mode in CI)
  python scripts/check_queue_rules.py path/a.json ...      (explicit files)

Exits 1 when a PR exceeds `.github/queue-rules.json`'s `bundle_max_submissions`
for `spec_audit`, `reduction`, or `dead_end`. Solutions, milestones, wet-lab
predictions, and lab confirmations are not bundle-capped.
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import subprocess
import sys
from collections import Counter
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import queue_rules as qr  # noqa: E402
import submission_lib as sl  # noqa: E402


def changed_files(base: str) -> list[str]:
    try:
        out = subprocess.run(
            ["git", "diff", "--name-only", "--diff-filter=AMR", f"{base}...HEAD"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        ).stdout
    except subprocess.CalledProcessError:
        out = subprocess.run(
            ["git", "diff", "--name-only", "--diff-filter=AMR", base, "HEAD"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        ).stdout
    return [line.strip() for line in out.splitlines() if line.strip()]


def load_submissions(paths: list[pathlib.Path]) -> list[tuple[str, dict[str, Any]]]:
    loaded: list[tuple[str, dict[str, Any]]] = []
    for p in paths:
        if not p.is_file() or not sl.is_submission_file(p):
            continue
        try:
            data = json.loads(p.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError):
            # Malformed JSON is reported by scripts/verify_submissions.py; skip here.
            continue
        if isinstance(data, dict):
            loaded.append((sl.rel(p), data))
    return loaded


def evaluate_paths(
    paths: list[pathlib.Path],
    *,
    rules: dict[str, Any] | None = None,
) -> tuple[bool, str, dict[str, int], dict[str, int]]:
    cfg = rules or qr.load_queue_rules()
    submissions = load_submissions(paths)
    ok, msg, counts = qr.check_bundle_size(submissions, cfg)

    cat = sl.catalog()
    fp_counts: Counter[str] = Counter()
    for _rel, data in submissions:
        if data.get("contribution_type") == "spec_audit":
            prob = cat.get(str(data.get("problem_id") or ""))
            fp_counts[qr.spec_audit_fingerprint(data, prob)] += 1
    return ok, msg, counts, dict(fp_counts)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("files", nargs="*")
    ap.add_argument("--base", help="git ref to diff against (PR mode)")
    ap.add_argument("--config", type=pathlib.Path, default=None, help="override .github/queue-rules.json")
    args = ap.parse_args(argv)

    rules = qr.load_queue_rules(args.config)
    if args.files:
        targets = [pathlib.Path(f).resolve() for f in args.files]
    elif args.base:
        targets = [(ROOT / f).resolve() for f in changed_files(args.base)]
    else:
        print("queue-rules: no --base or files specified; skipping bundle check.")
        return 0

    ok, msg, _counts, fp_counts = evaluate_paths(targets, rules=rules)
    if not ok:
        print(f"[FAIL] queue-rules: {msg}", file=sys.stderr)
        if os.environ.get("GITHUB_ACTIONS"):
            print(f"::error title=Queue rules bundle limit::{msg}")
        return 1

    print(f"[PASS] queue-rules: {msg}")
    if fp_counts:
        top = ", ".join(f"{fp}={n}" for fp, n in sorted(fp_counts.items(), key=lambda kv: (-kv[1], kv[0]))[:5])
        print(f"       spec_audit fingerprints in PR: {top}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

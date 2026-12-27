#!/usr/bin/env python3
"""Fold merged spec audits back into the problem records.

Every spec_audit under submissions/solutions/<ID>/ is listed on its problem
record as `spec_audits` (path, author handle, date), oldest first. Nothing else
on the record changes. The lists are rebuilt from submissions/ on every run, so
the script is offline and idempotent; `--check` exits 1 when the shards are out
of date.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import submission_lib as sl  # noqa: E402

MANIFEST = ROOT / "web" / "data" / "catalog_manifest.json"


def collect_audits(files: list[pathlib.Path]) -> dict[str, list[dict[str, str]]]:
    by_problem: dict[str, list[dict[str, str]]] = {}
    for path in files:
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            print(f"Skipped {sl.rel(path)}: {exc}")
            continue
        if not isinstance(data, dict) or data.get("contribution_type") != "spec_audit":
            continue
        pid, handle, date = (str(data.get(k) or "").strip() for k in ("problem_id", "github_handle", "date"))
        if not (pid and handle and re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", date)):
            print(f"Skipped {sl.rel(path)}: needs problem_id, github_handle and a YYYY-MM-DD date")
            continue
        by_problem.setdefault(pid.upper(), []).append({"path": sl.rel(path), "by": handle, "date": date})
    for entries in by_problem.values():
        entries.sort(key=lambda e: (e["date"], e["path"]))
    return by_problem


def fold(items: list[dict[str, Any]], audits: dict[str, list[dict[str, str]]]) -> int:
    """Apply the audit index to one shard in place; return the number of records changed."""
    changed = 0
    for p in items:
        entries = audits.get(p.get("id"), [])
        if entries == p.get("spec_audits", []):
            continue
        if entries:
            p["spec_audits"] = entries
        else:
            p.pop("spec_audits", None)
        changed += 1
    return changed


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="write nothing; exit 1 if any shard would change")
    args = ap.parse_args()

    audits = collect_audits([p for p in sl.all_submission_files() if p.parent.parent == sl.SOLUTIONS_DIR])
    print(f"{sum(map(len, audits.values()))} spec audit(s) on {len(audits)} problem(s)")
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    shard_paths = [manifest["flagship_path"]] + [s["path"] for s in manifest["shards"]]

    total, seen = 0, set()
    for rel in shard_paths:
        path = ROOT / "web" / rel.lstrip("./")
        items = json.loads(path.read_text(encoding="utf-8"))
        seen.update(p.get("id") for p in items)
        n = fold(items, audits)
        print(f"{sl.rel(path)}: {n} record(s) {'would change' if args.check else 'updated'}")
        total += n
        if n and not args.check:
            path.write_text(json.dumps(items, separators=(",", ":"), ensure_ascii=False), encoding="utf-8")
    for pid in sorted(set(audits) - seen):
        print(f"No catalog record for {pid}: {len(audits[pid])} audit(s) not folded")

    if total and not args.check:
        for shard in manifest["shards"]:
            shard["bytes"] = (ROOT / "web" / shard["path"].lstrip("./")).stat().st_size
        MANIFEST.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    if args.check and total:
        print("Shards are out of date: run python scripts/fold_spec_audits.py")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

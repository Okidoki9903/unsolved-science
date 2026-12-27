#!/usr/bin/env python3
"""Fold merged spec audits back into the problem records.

Every spec_audit under submissions/solutions/<ID>/ is listed on its problem
record as `spec_audits` (path, public credit, date), oldest first. Nothing else
on the record changes. The lists are rebuilt from submissions/ on every run, so
the script is offline and idempotent; `--check` exits 1 when the shards are out
of date.
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import pathlib
import re
import sys
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import submission_lib as sl  # noqa: E402
import build_community as bc  # noqa: E402

MANIFEST = ROOT / "web" / "data" / "catalog_manifest.json"


def collect_audits(files: list[pathlib.Path], *, strict: bool = False) -> dict[str, list[dict[str, str]]]:
    by_problem: dict[str, list[dict[str, str]]] = {}
    excluded, label = bc.load_maintainers()
    if strict and (not excluded or not label):
        raise ValueError("Missing or invalid maintainer registry")
    for path in files:
        try:
            if strict and (path.parent.parent != sl.SOLUTIONS_DIR or path.resolve() != path.absolute()):
                raise ValueError("unexpected submission path")
            data = json.loads(path.read_text(encoding="utf-8"))
            if not isinstance(data, dict):
                raise ValueError("expected a JSON object")
            if data.get("contribution_type") != "spec_audit":
                continue
            if not all(isinstance(data.get(k), str) and data[k].strip()
                       for k in ("problem_id", "github_handle", "date")):
                raise ValueError("missing problem_id, github_handle or date")
            pid, date = data["problem_id"].upper(), data["date"]
            if strict and path.parent.name != pid:
                raise ValueError("audit path does not match its problem")
            if not re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", date) or dt.date.fromisoformat(date).isoformat() != date:
                raise ValueError("invalid calendar date")
            # A string such as "false" is not a verified credit. Reject ambiguous provenance.
            if "attribution_verified" in data and type(data["attribution_verified"]) is not bool:
                raise ValueError("attribution_verified must be a boolean")
            if "pr_author" in data and not (isinstance(data["pr_author"], str) and data["pr_author"].strip()):
                raise ValueError("pr_author must be a non-empty string")
            by, _ = bc.effective_attribution(data)
            entry = {"path": sl.rel(path), "by": label if by.lower() in excluded else by, "date": date}
            if (data.get("triage") or {}).get("status") == "retracted":
                entry["status"] = "retracted"  # Preserve the reference and the recorded decision.
            by_problem.setdefault(pid, []).append(entry)
        except (OSError, ValueError, AttributeError) as exc:
            if strict:
                raise ValueError(f"Cannot index {sl.rel(path)}: {exc}") from exc
            print(f"Skipped {sl.rel(path)}: {exc}")
    for entries in by_problem.values():
        entries.sort(key=lambda e: (e["date"], e["path"]))
    return by_problem


def fold(items: list[dict[str, Any]], audits: dict[str, list[dict[str, str]]]) -> int:
    """Apply the audit index to one shard in place; return the number of records changed."""
    changed = 0
    for p in items:
        entries = audits.get(p.get("id"), [])
        if entries == p.get("spec_audits", []) and (entries or "spec_audits" not in p):
            continue
        if entries:
            p["spec_audits"] = entries
        else:
            p.pop("spec_audits", None)
        changed += 1
    return changed


def sync(*, check: bool, quiet: bool = False) -> int:
    """Validate the complete index before writing. A dry check never touches disk."""
    audits = collect_audits([p for p in sl.all_submission_files() if p.parent.parent == sl.SOLUTIONS_DIR], strict=True)
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    shards = manifest["shards"]
    directory = MANIFEST.parent / "shards"
    paths = [ROOT / "web" / p for p in [manifest["flagship_path"], *(s["path"] for s in shards)]]
    if (MANIFEST.is_symlink() or directory.is_symlink() or paths[0] != directory / "flagship.json"
            or len(set(paths)) != len(paths)
            or set(paths) != set(directory.glob("*.json")) or any(p.is_symlink() for p in paths)):
        raise ValueError("The catalog manifest must list each shard exactly once")
    changes: dict[pathlib.Path, bytes] = {}
    seen: set[str] = set()
    flagship_ids: set[str] = set()
    stale_size = False
    if not quiet:
        print(f"{sum(map(len, audits.values()))} spec audit(s) on {len(audits)} problem(s)")
    for i, path in enumerate(paths):
        raw = path.read_bytes()
        items = json.loads(raw)
        ids = {item["id"] for item in items}
        if len(ids) != len(items):
            raise ValueError(f"Duplicate problem in {path.name}")
        if i:
            shard = shards[i - 1]
            if (seen & ids or len(items) != shard["count"] or path.stem != shard["slug"]
                    or any(p["domain"] != shard["domain"] for p in items)):
                raise ValueError(f"Inconsistent catalog shard: {path.name}")
            seen.update(ids)
        else:
            flagship_ids = ids
        n = fold(items, audits)
        if not quiet:
            print(f"{sl.rel(path)}: {n} record(s) {'would change' if check else 'updated'}")
        if n:
            changes[path] = json.dumps(items, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
        if i:
            size = len(changes.get(path, raw))
            if shard.get("bytes") != size:
                stale_size = True
                shard["bytes"] = size
    if len(seen) != manifest["total_problems"] or (set(audits) | flagship_ids) - seen:
        raise ValueError("Catalog count mismatch or unknown audit/flagship problem")
    if stale_size:
        changes[MANIFEST] = (json.dumps(manifest, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    if check:
        if changes and not quiet:
            print("Catalog audit index or byte counts stale. Run python scripts/fold_spec_audits.py")
        return int(bool(changes))
    for path, content in changes.items():
        path.write_bytes(content)
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="check audit lists and manifest sizes without writing")
    args = ap.parse_args()
    try:
        return sync(check=args.check)
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
        print(f"Invalid audit index: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())

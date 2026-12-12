#!/usr/bin/env python3
"""Route frozen PR snapshots to reviewers. No network, credentials, code execution or repo writes.

Input is JSON Lines, one submission per row. See docs/discovery-queue.md.
All claims and check summaries are untrusted hints, never eligibility evidence.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
import re
import sys
from pathlib import Path, PurePosixPath

LANES = ("validation", "recompute", "statement", "prior_art", "scope", "replication")
SIGNALS = {
    "counterexample": r"\b(counter[- ]?examples?|disprov\w*|refut\w*)\b",
    "bound": r"\b(bounds?|tighter|sharp|improv\w*)\b",
    "reduction": r"\breduct\w*\b",
    "algorithm": r"\b(algorithm\w*|complexity|faster)\b",
    "statement": r"\b(misstat\w*|correction|erratum|ill[- ]posed)\b",
}
MAX_LINE = 2_000_000


def route(row: dict) -> dict:
    number, sha, doc = row["number"], row["headRefOid"], row["doc"]
    if type(number) is not int or number < 1 or not re.fullmatch("[0-9a-f]{40}", sha):
        raise ValueError("expected PR number and full head SHA")
    pid, kind = doc["problem_id"], doc["contribution_type"]
    if not re.fullmatch(r"[A-Z]+-[0-9]+", pid) or not re.fullmatch("[a-z_]{1,64}", kind):
        raise ValueError("invalid problem or type")
    descriptor = PurePosixPath(row["path"])
    if (descriptor.parent != PurePosixPath("submissions/solutions") / pid or descriptor.suffix != ".json"
            or "\\" in row["path"] or str(descriptor) != row["path"]):
        raise ValueError("unexpected descriptor path")
    listed = {f["path"] for f in row["files"]}
    if str(descriptor) not in listed:
        raise ValueError("descriptor absent from snapshot")
    checks = row.get("checks", {})
    novelty = (doc.get("novelty") or {}).get("class", "undeclared")
    if not re.fullmatch("[a-z_]{1,64}", novelty):
        raise ValueError("invalid class")
    claim = " ".join(doc["summary"].split())
    signals = [name for name, pattern in SIGNALS.items() if re.search(pattern, claim, re.I)]
    if novelty in {"new_result", "record_improvement"}:
        signals.append("self_reported_" + novelty)
    evidence, pending = [], ["compare with primary literature", "check scope against the source"]
    blocked = False
    for key in ("proof_file", "artifact_file"):
        ref = doc.get(key)
        if not ref:
            continue
        path = PurePosixPath(ref)
        if (not ref.startswith("artifacts/") or ".." in path.parts or "\\" in ref
                or str(path) != ref or str(descriptor.parent / path) not in listed):
            pending.append("missing or unsafe " + key)
            blocked = True
        else:
            evidence.append("Lean file listed" if key == "proof_file" and path.suffix == ".lean"
                            else key + " listed")
    if doc.get("payload") is not None:
        evidence.append("inline payload declared")
    if not evidence:
        pending.append("locate reproducible evidence")
    if checks.get("validate-and-verify") != "SUCCESS":
        pending.append("resolve or obtain validation check")
        blocked = True
    if checks.get("triage-and-verify") != "SUCCESS":
        pending.append("inspect triage diagnostic")
    if "Lean file listed" in evidence:
        pending.append("review canonical statement, assumptions and kernel logs")
        if checks.get("lean-verify") != "SUCCESS":
            pending.append("resolve or obtain Lean check")
            blocked = True
    if blocked:
        lane = "validation"
    elif novelty in ("reproduction", "known_reformalization"):
        lane = "replication"
    elif "Lean file listed" in evidence:
        lane = "statement"
    elif evidence and ("counterexample" in signals or "bound" in signals or kind == "reduction"):
        lane = "recompute"
    elif novelty in {"new_result", "record_improvement"}:
        lane = "prior_art"
    else:
        lane = "scope"
    return dict(number=number, head=sha, problem=pid, kind=kind, declared=novelty,
                lane=lane, claim=claim[:1200], truncated=len(claim) > 1200,
                signals=signals, evidence=evidence, pending=pending)


def build(lines) -> dict:
    rows, seen, heads = [], set(), {}
    for i, line in enumerate(lines, 1):
        try:
            if len(line) > MAX_LINE:
                raise ValueError("oversized snapshot row")
            raw = json.loads(line)
            item = route(raw)
            key = item["number"], raw["path"]
            if key in seen or heads.setdefault(item["number"], item["head"]) != item["head"]:
                raise ValueError("duplicate or inconsistent snapshot")
            seen.add(key)
            rows.append(item)
        except (KeyError, TypeError, ValueError, AttributeError, RecursionError) as exc:
            raise ValueError(f"invalid or inconsistent snapshot at line {i}") from exc
    rows.sort(key=lambda x: (LANES.index(x["lane"]), x["number"], x["problem"], x["claim"]))
    return {"scope": "Review hints only. Claims and listed files are unverified.",
            "prs": len(heads), "submissions": len(rows),
            "lanes": dict(Counter(r["lane"] for r in rows)), "queue": rows}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path)
    args = parser.parse_args()
    try:
        with args.snapshot.open("rb") as f:
            report = build(iter(lambda: f.readline(MAX_LINE + 1), b""))
    except (OSError, ValueError) as exc:
        print(str(exc) if isinstance(exc, ValueError) else "cannot open snapshot", file=sys.stderr)
        return 2
    print(json.dumps(report, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())

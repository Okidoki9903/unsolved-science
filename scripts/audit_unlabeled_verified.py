#!/usr/bin/env python3
"""Audit machine-checked /verified entries missing an explicit novelty_class (`unlabeled`).

Read-only diagnostic tool: never modifies scoring, `web/data/*`, or contributor files.

Usage:
  python scripts/audit_unlabeled_verified.py --summary
  python scripts/audit_unlabeled_verified.py --summary --check-cards ARXC-30050 FORM-21075 FORM-21939
  python scripts/audit_unlabeled_verified.py --json
  python scripts/audit_unlabeled_verified.py --draft-overlay
  python scripts/audit_unlabeled_verified.py --fail-on-unlabeled
"""
from __future__ import annotations

import argparse
import json
import pathlib
import sys
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import build_community as bc  # noqa: E402


def collect_audit(check_cards: list[str] | None = None) -> dict[str, Any]:
    showcase = bc.verified_showcase()
    entries = showcase["entries"]
    unlabeled = [e for e in entries if e.get("novelty_class") == "unlabeled"]

    cards_report: dict[str, list[dict[str, Any]]] = {}
    missing_cards: list[str] = []
    for pid in (check_cards or []):
        pid_u = pid.upper()
        matched = [
            {
                "submission_path": e["submission_path"],
                "kind": e["kind"],
                "handle": e["handle"],
                "date": e["date"],
                "novelty_class": e.get("novelty_class"),
                "evidence_level": e.get("evidence_level"),
                "tier": e.get("tier"),
            }
            for e in entries
            if e["problem_id"].upper() == pid_u
        ]
        cards_report[pid_u] = matched
        if not matched:
            missing_cards.append(pid_u)

    return {
        "generated_at": showcase.get("generated_at"),
        "updated_at": showcase.get("updated_at"),
        "latest_submission_date": showcase.get("latest_submission_date"),
        "counts": showcase["counts"],
        "novelty_split": showcase["novelty_split"],
        "unlabeled_count": len(unlabeled),
        "unlabeled_entries": [
            {
                "problem_id": e["problem_id"],
                "submission_path": e["submission_path"],
                "kind": e["kind"],
                "handle": e["handle"],
                "date": e["date"],
                "evidence_level": e.get("evidence_level"),
                "summary": (e.get("summary") or "")[:160],
            }
            for e in unlabeled
        ],
        "checked_cards": cards_report,
        "missing_cards": missing_cards,
    }


def draft_overlay_entries(unlabeled_entries: list[dict[str, Any]]) -> list[dict[str, Any]]:
    return [
        {
            "submission_path": e["submission_path"],
            "class": "TODO_REVIEW_CLASS",
            "reason": f"TODO: manual novelty audit for {e['problem_id']} ({e['kind']}, {e['date']}).",
            "source": "Manual maintainer audit",
            "reviewer": "maintainers",
            "date": "YYYY-MM-DD",
        }
        for e in unlabeled_entries
    ]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Audit unlabeled machine-checked /verified entries.")
    ap.add_argument("--summary", action="store_true", help="Print human-readable summary")
    ap.add_argument("--json", action="store_true", help="Print full JSON audit report")
    ap.add_argument("--draft-overlay", action="store_true", help="Print draft novelty_overrides.json skeletons")
    ap.add_argument("--fail-on-unlabeled", action="store_true", help="Exit 1 if any verified entry is unlabeled")
    ap.add_argument("--check-cards", nargs="*", default=[], help="Verify specific problem IDs remain present in /verified")
    args = ap.parse_args(argv)

    report = collect_audit(check_cards=args.check_cards)

    if args.draft_overlay:
        print(json.dumps({"overrides_draft": draft_overlay_entries(report["unlabeled_entries"])}, indent=2, ensure_ascii=False))
        return 0

    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        c = report["counts"]
        ns = report["novelty_split"]
        print(
            f"Verified showcase: {c['total']} entries ({c['lean4']} Lean 4, {c['machine']} machine) "
            f"across {c['problems']} problems | latest_submission_date={report['latest_submission_date']} "
            f"| generated_at={report['generated_at']}"
        )
        print(
            f"Novelty split: new_or_record={ns['new_or_record']}, "
            f"rechecked_or_known={ns['rechecked_or_known']}, unlabeled={ns['unlabeled']}"
        )
        if report["unlabeled_entries"]:
            print(f"Unlabeled machine-checked entries ({len(report['unlabeled_entries'])}):")
            for row in report["unlabeled_entries"]:
                print(f"  - {row['problem_id']} [{row['kind']}] {row['submission_path']} ({row['date']})")
        if report["checked_cards"]:
            print("Key card checks:")
            for pid, rows in report["checked_cards"].items():
                if not rows:
                    print(f"  [MISSING] {pid}")
                else:
                    for r in rows:
                        print(
                            f"  [OK] {pid}: {r['submission_path']} "
                            f"(kind={r['kind']}, novelty={r['novelty_class']}, tier={r['tier']})"
                        )

    if report["missing_cards"]:
        print(f"ERROR: Missing expected card(s) in verified showcase: {report['missing_cards']}", file=sys.stderr)
        return 1
    if args.fail_on_unlabeled and report["unlabeled_count"] > 0:
        print(
            f"ERROR: {report['unlabeled_count']} machine-checked entry/entries still have novelty_class='unlabeled'. "
            "Review and classify them in submissions/triage/novelty_overrides.json.",
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

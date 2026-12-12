#!/usr/bin/env python3
"""Validate self-contained signed items in isolation and hold valid ones for review.

No git mutation, remote branch creation, acceptance or scoring happens here.
Offline: python scripts/ingest_submissions.py --input-file pending.json --dry-run
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import pathlib
import re
import tempfile
import sys
import urllib.error
import urllib.request
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import claim_guard  # noqa: E402
import submission_lib as sl  # noqa: E402
from unsolved import VERIFIER_MAP  # noqa: E402

USER = re.compile(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?")
PROBLEM = re.compile(r"[A-Z]{2,10}-[0-9]{1,8}")
ITEM_ID = re.compile(r"[a-fA-F0-9-]{8,64}")


def _default_verifier_for(pid: str) -> pathlib.Path | None:
    script = VERIFIER_MAP.get(pid.upper())
    return script if script and script.is_file() else None


def _http_json(
    url: str,
    *,
    token: str,
    method: str = "GET",
    body: dict[str, Any] | None = None,
    timeout: int = 30,
) -> dict[str, Any]:
    data = json.dumps(body, ensure_ascii=False).encode("utf-8") if body is not None else None
    headers = {
        "Authorization": f"Bearer {token}",
        "User-Agent": "unsolved-ingest/1.0",
        "Accept": "application/json",
    }
    if data is not None:
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8")
    data = json.loads(raw)
    if not isinstance(data, dict):
        raise ValueError("expected a Worker response object")
    return data


def fetch_pending(api_url: str, token: str, limit: int = 50) -> list[dict[str, Any]]:
    base = api_url.rstrip("/")
    res = _http_json(f"{base}/internal/pending?limit={limit}", token=token, method="GET")
    items = res.get("submissions")
    if (not isinstance(items, list) or not all(isinstance(item, dict) for item in items)
            or type(res.get("count")) is not int or res["count"] != len(items)):
        raise ValueError("incomplete pending page")
    return items


def post_resolve(api_url: str, token: str, updates: list[dict[str, Any]]) -> dict[str, Any]:
    if not updates:
        return {"ok": True, "updated": 0}
    base = api_url.rstrip("/")
    return _http_json(
        f"{base}/internal/resolve",
        token=token,
        method="POST",
        body={"updates": updates},
    )


def _existing_payload_hashes(repo_root: pathlib.Path) -> set[str]:
    hashes: set[str] = set()
    sub_root = repo_root / "submissions"
    for area in ("solutions", "graveyard"):
        base = sub_root / area
        if not base.is_dir():
            continue
        for p in base.rglob("*.json"):
            if "artifacts" in p.parts:
                continue
            try:
                data = json.loads(p.read_text(encoding="utf-8"))
                if isinstance(data, dict) and data.get("payload") is not None:
                    hashes.add(sl.sha256_hex(sl.canonical_json(data["payload"])))
            except (OSError, UnicodeDecodeError, json.JSONDecodeError):
                continue
    return hashes


def normalize_submission_record(item: dict[str, Any]) -> tuple[dict[str, Any] | None, str | None, str | None]:
    """Build a schema-conformant submission dict from a queued API item.

    Returns (submission_dict, area, error_message).
    """
    github_user = str(item.get("github_user") or "").strip()
    problem_id = str(item.get("problem_id") or "").strip().upper()
    raw_payload = item.get("payload")
    if not USER.fullmatch(github_user) or not PROBLEM.fullmatch(problem_id) or not isinstance(raw_payload, dict):
        return None, None, "Malformed queued submission (missing github_user, problem_id, or payload object)"

    doc = dict(raw_payload)
    # Prevent handle or problem_id spoofing inside the payload
    declared_handle = doc.get("github_handle")
    if declared_handle is not None and str(declared_handle).strip().lower() != github_user.lower():
        return (
            None,
            None,
            f"payload.github_handle ({declared_handle!r}) does not match SSH-authenticated github_user ({github_user!r})",
        )
    declared_pid = doc.get("problem_id")
    if declared_pid is not None and str(declared_pid).strip().upper() != problem_id:
        return (
            None,
            None,
            f"payload.problem_id ({declared_pid!r}) does not match envelope problem_id ({problem_id!r})",
        )

    doc["github_handle"] = github_user
    doc["problem_id"] = problem_id
    doc.setdefault("schema_version", "1.0")
    created_at = str(item.get("created_at") or "")
    default_date = created_at[:10] if re.match(r"^\d{4}-\d{2}-\d{2}", created_at) else dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d")
    # Enforce novelty and impact rules as of receipt, including backdated payloads.
    doc["date"] = default_date
    doc.pop("slug", None)

    # Disallow unbundled file path references in JSON-only API submissions
    for file_key in ("artifact_file", "proof_file"):
        if file_key in doc:
            return (
                None,
                None,
                f"API submissions are self-contained JSON and cannot reference external {file_key!r}; open a pull request for multi-file artifacts",
            )

    area = "graveyard" if doc.get("contribution_type") == "dead_end" else "solutions"
    return doc, area, None


def review_plan(item: dict[str, Any], doc: dict[str, Any], area: str) -> dict[str, str]:
    """Deterministic draft identity. The caller must validate the envelope first."""
    sid = item["submission_id"]
    user, pid = doc["github_handle"], doc["problem_id"]
    if (area not in {"solutions", "graveyard"} or not ITEM_ID.fullmatch(sid)
            or not USER.fullmatch(user) or not PROBLEM.fullmatch(pid)):
        raise ValueError("invalid draft identity")
    key = sl.sha256_hex(sid.encode("utf-8"))
    return {
        "submission_id": sid, "github_user": user, "problem_id": pid,
        "branch": f"ingest/{key}",
        "path": f"submissions/{area}/{pid}/{user.lower()}-api-{key[:24]}.json",
        "document_sha256": sl.sha256_hex(sl.canonical_json(doc)),
        "coauthor": f"Co-authored-by: {user} <{user}@users.noreply.github.com>",
    }


def stage_draft(plan: dict[str, str], document: dict[str, Any], host) -> str:
    """Offline protocol experiment. No production host is wired to this function.

    The host must ensure immutable content on create and deduplicate by branch.
    A PR URL records review progress only. Never infer a scientific decision here.
    """
    area = "graveyard" if document.get("contribution_type") == "dead_end" else "solutions"
    expected = review_plan(plan, document, area)
    if any(plan.get(key) != value for key, value in expected.items()):
        raise ValueError("review plan does not match the validated document")
    branch = plan["branch"]
    existing = host.branch_digest(branch)
    if existing is None:
        host.create_branch(expected, sl.canonical_json(document))
    if host.branch_digest(branch) != plan["document_sha256"]:
        raise ValueError("review branch content differs")
    return host.find_pr(branch) or host.create_draft(expected)


def process_batch(
    items: list[dict[str, Any]],
    *,
    repo_root: pathlib.Path = ROOT,
    verifier_for=None,
    dry_run: bool = False,
) -> dict[str, Any]:
    """Never write a contributor path into the checkout or authorize a merge."""
    vfn = verifier_for or _default_verifier_for
    hashes = _existing_payload_hashes(repo_root)
    existing = claim_guard.load_existing(
        (p.relative_to(repo_root).as_posix(), p)
        for p in (repo_root / "submissions" / "solutions").glob("*/*.json")
    )
    seen: set[str] = set()
    reviews, rejected, updates = [], [], []
    for item in items:
        sid = item.get("submission_id")
        if not isinstance(sid, str) or not ITEM_ID.fullmatch(sid):
            raise ValueError("invalid queue identifier")
        if sid in seen:
            continue
        seen.add(sid)
        doc, area, error = normalize_submission_record(item)
        if doc and area and not error:
            plan = review_plan(item, doc, area)
            with tempfile.TemporaryDirectory() as tmp:
                root = pathlib.Path(tmp)
                dest = root / plan["path"]
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(sl.canonical_json(doc))
                result = sl.check_submission(dest, vfn, submission_root=root / "submissions")
            # A verifier outage must leave the item pending for a later retry.
            if any("timed out" in e or "exit 124" in e for e in result.errors):
                raise RuntimeError("verifier timeout; no decisions published")
            if result.ok and result.payload_sha256 in hashes and result.contribution_type in sl.MACHINE_CHECKED_TYPES:
                result.fail("payload is identical to an existing submission (duplicate claim)")
            if result.ok and area == "solutions":
                errors, notes = claim_guard.check(plan["path"], doc, existing)
                for issue in errors:
                    result.fail(issue)
                result.human_review.extend(notes)
            if result.ok:
                if result.payload_sha256:
                    hashes.add(result.payload_sha256)
                # An earlier held claim is not a merged result. Recheck against
                # main at review time, including concurrent and competing claims.
                reviews.append({**plan, "status": "needs_review", "type": result.contribution_type,
                                "review": result.human_review, "machine_checked": result.machine_verified})
                updates.append({"submission_id": sid, "status": "needs_review"})
                continue
            error = " | ".join(result.errors)
        rejected.append({"submission_id": sid, "status": "rejected", "reason": error or "Invalid input"})
        # Do not publish exception details, local paths or submitted content.
        updates.append({"submission_id": sid, "status": "rejected",
                        "reason": "Validation failed. Check identity, schema, novelty, evidence and prior claims."})
    return {
        "processed": len(seen), "accepted_count": 0, "commit_sha": None,
        "review_count": len(reviews), "reviews": reviews,
        "rejected_count": len(rejected), "rejected": rejected,
        "updates": [] if dry_run else updates,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Validate SSH-signed submissions for manual review.")
    parser.add_argument("--api-url", default=os.environ.get("INGEST_API_URL", ""), help="Worker base URL")
    parser.add_argument("--limit", type=int, default=50, help="Max pending items per batch (default 50)")
    parser.add_argument("--input-file", help="Offline JSON file containing pending submissions (skips HTTP fetch)")
    parser.add_argument("--report-file", help="Optional path to write JSON batch report")
    parser.add_argument("--dry-run", action="store_true", help="Verify without publishing queue updates")
    args = parser.parse_args(argv)

    token = os.environ.get("INGEST_API_TOKEN", "") if not args.input_file else ""
    if args.input_file:
        raw = json.loads(pathlib.Path(args.input_file).read_text(encoding="utf-8"))
        items = raw["submissions"] if isinstance(raw, dict) and "submissions" in raw else raw
        if not isinstance(items, list):
            print("ERROR: --input-file must contain a JSON array or {'submissions': [...]}", file=sys.stderr)
            return 2
    else:
        if not args.api_url or not token:
            print("[SKIP] INGEST_API_URL or INGEST_API_TOKEN not set; nothing to ingest.")
            return 0
        try:
            items = fetch_pending(args.api_url, token, limit=args.limit)
        except (urllib.error.URLError, TimeoutError, ValueError):
            print("ERROR: failed to fetch pending submissions. Retry later.", file=sys.stderr)
            return 1

    if not items:
        print("No pending submissions to ingest.")
        return 0

    summary = process_batch(items, repo_root=ROOT, dry_run=args.dry_run or bool(args.input_file))
    print(f"Processed {summary['processed']}, review {summary['review_count']}, "
          f"rejected {summary['rejected_count']}, accepted 0.")

    if args.report_file:
        pathlib.Path(args.report_file).write_text(
            json.dumps(summary, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
            newline="\n",
        )

    if not args.dry_run and not args.input_file and summary["updates"]:
        try:
            response = post_resolve(args.api_url, token, summary["updates"])
            if (response.get("ok") is not True or type(response.get("updated")) is not int
                    or response["updated"] != len(summary["updates"])):
                print("Queue changed or incompatible Worker. Re-fetch pending items.", file=sys.stderr)
                return 1
        except (urllib.error.URLError, TimeoutError, ValueError):
            print("ERROR: status update unconfirmed. Re-fetch pending items.", file=sys.stderr)
            return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())

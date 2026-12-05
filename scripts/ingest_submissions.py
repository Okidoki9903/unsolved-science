#!/usr/bin/env python3
"""Batch verifier and grouped committer for SSH-signed API submissions.

Fetches `pending` submissions from the Cloudflare Worker (`submit-api`),
runs each one through the existing repository submission validator and
registered problem verifier (`tools/submission_lib.py` + `VERIFIER_MAP`),
commits all passing submissions in ONE grouped commit with a
`Co-authored-by:` trailer per distinct author, and marks failing items
`rejected` with exact failure reasons.

Usage:
  # Production / GitHub Actions (.github/workflows/ingest.yml):
  INGEST_API_URL=https://submit.unsolvedscience.org \
  INGEST_API_TOKEN=... \
    python scripts/ingest_submissions.py --commit --push

  # Offline / local dry-run test from a JSON file:
  python scripts/ingest_submissions.py --input-file pending.json --dry-run
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import pathlib
import re
import subprocess
import sys
import urllib.error
import urllib.request
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import submission_lib as sl  # noqa: E402
from unsolved import VERIFIER_MAP  # noqa: E402

SLUG_CLEAN_RE = re.compile(r"[^a-z0-9]+")
COMMITTER_NAME = "Unsolved Maintainer"
COMMITTER_EMAIL = "maintainers@unsolved.science"


def _slugify(text: str, fallback: str) -> str:
    slug = SLUG_CLEAN_RE.sub("-", text.lower()).strip("-")[:48]
    return slug or fallback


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
    return json.loads(raw) if raw.strip() else {}


def fetch_pending(api_url: str, token: str, limit: int = 50) -> list[dict[str, Any]]:
    base = api_url.rstrip("/")
    res = _http_json(f"{base}/internal/pending?limit={limit}", token=token, method="GET")
    items = res.get("submissions")
    return items if isinstance(items, list) else []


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
    if not github_user or not problem_id or not isinstance(raw_payload, dict):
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
    doc.setdefault("date", default_date)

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


def build_commit_message(accepted: list[dict[str, Any]]) -> str:
    pids = sorted({a["problem_id"] for a in accepted})
    pid_preview = ", ".join(pids[:5]) + ("..." if len(pids) > 5 else "")
    subject = f"Ingest {len(accepted)} SSH-signed submission(s): {pid_preview}"
    lines = [
        subject,
        "",
        "Batch-verified submissions received via the SSH-signed submissions API:",
    ]
    for a in accepted:
        lines.append(f"- {a['problem_id']} ({a['github_user']}): {a['rel_path']} [id={a['submission_id']}]")
    lines.append("")
    authors = sorted({a["github_user"] for a in accepted}, key=str.lower)
    for user in authors:
        lines.append(f"Co-authored-by: {user} <{user}@users.noreply.github.com>")
    return "\n".join(lines) + "\n"


def _git(repo_root: pathlib.Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", *args],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def process_batch(
    items: list[dict[str, Any]],
    *,
    repo_root: pathlib.Path = ROOT,
    verifier_for=None,
    commit: bool = False,
    push: bool = False,
    dry_run: bool = False,
) -> dict[str, Any]:
    """Validate every pending submission, commit passing ones in ONE grouped commit, and return status updates."""
    vfn = verifier_for or _default_verifier_for
    seen_payload_hashes = _existing_payload_hashes(repo_root)

    accepted: list[dict[str, Any]] = []
    rejected: list[dict[str, Any]] = []
    created_paths: list[pathlib.Path] = []
    created_dirs: list[pathlib.Path] = []

    for item in items:
        sid = str(item.get("submission_id") or "")
        github_user = str(item.get("github_user") or "")
        problem_id = str(item.get("problem_id") or "").upper()

        doc, area, norm_err = normalize_submission_record(item)
        if norm_err or doc is None or area is None:
            rejected.append({"submission_id": sid, "status": "rejected", "reason": norm_err or "Normalization failed"})
            continue

        slug_hint = str(doc.get("slug") or _slugify(str(doc.get("summary") or "api"), "api"))
        short_id = re.sub(r"[^a-z0-9]", "", sid.lower())[:8] or "00000000"
        slug = _slugify(f"{slug_hint}-{short_id}", f"api-{short_id}")
        filename = f"{github_user.lower()}-{slug}.json"
        dest_dir = repo_root / "submissions" / area / problem_id
        dir_existed = dest_dir.exists()
        dest_dir.mkdir(parents=True, exist_ok=True)
        dest_path = dest_dir / filename

        # Remove helper-only keys if present
        doc_to_write = {k: v for k, v in doc.items() if k != "slug"}
        dest_path.write_text(
            json.dumps(doc_to_write, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
            newline="\n",
        )

        res = sl.check_submission(dest_path, vfn, run_verifiers=True)
        if res.ok and res.payload_sha256 and res.contribution_type in sl.MACHINE_CHECKED_TYPES:
            if res.payload_sha256 in seen_payload_hashes:
                res.fail("payload is identical to an existing submission (duplicate claim)")

        if not res.ok:
            dest_path.unlink(missing_ok=True)
            if not dir_existed and dest_dir.exists() and not any(dest_dir.iterdir()):
                dest_dir.rmdir()
            reason = "; ".join(res.errors) or "Verification failed"
            rejected.append({"submission_id": sid, "status": "rejected", "reason": reason[:1000]})
            continue

        if res.payload_sha256:
            seen_payload_hashes.add(res.payload_sha256)
        created_paths.append(dest_path)
        if not dir_existed:
            created_dirs.append(dest_dir)
        accepted.append(
            {
                "submission_id": sid,
                "github_user": github_user,
                "problem_id": problem_id,
                "rel_path": dest_path.relative_to(repo_root).as_posix(),
            }
        )

    commit_sha: str | None = None
    if dry_run:
        # Leave working tree untouched on dry-run
        for p in created_paths:
            p.unlink(missing_ok=True)
        for d in reversed(created_dirs):
            if d.exists() and not any(d.iterdir()):
                d.rmdir()
    elif commit and accepted:
        rel_files = [a["rel_path"] for a in accepted]
        _git(repo_root, "add", "--", *rel_files)
        msg = build_commit_message(accepted)
        _git(
            repo_root,
            "-c", f"user.name={COMMITTER_NAME}",
            "-c", f"user.email={COMMITTER_EMAIL}",
            "commit", "-m", msg,
        )
        commit_sha = _git(repo_root, "rev-parse", "HEAD")
        if push:
            _git(repo_root, "push", "origin", "HEAD")

    updates: list[dict[str, Any]] = []
    for a in accepted:
        updates.append(
            {
                "submission_id": a["submission_id"],
                "status": "accepted",
                "commit_sha": commit_sha,
                "reason": None,
            }
        )
    updates.extend(rejected)

    return {
        "processed": len(items),
        "accepted_count": len(accepted),
        "rejected_count": len(rejected),
        "commit_sha": commit_sha,
        "accepted": accepted,
        "rejected": rejected,
        "updates": updates,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Batch-verify and commit SSH-signed submissions.")
    parser.add_argument("--api-url", default=os.environ.get("INGEST_API_URL", ""), help="Worker base URL")
    parser.add_argument("--api-token", default=os.environ.get("INGEST_API_TOKEN", ""), help="Internal Bearer token")
    parser.add_argument("--limit", type=int, default=50, help="Max pending items per batch (default 50)")
    parser.add_argument("--input-file", help="Offline JSON file containing pending submissions (skips HTTP fetch)")
    parser.add_argument("--report-file", help="Optional path to write JSON batch report")
    parser.add_argument("--commit", action="store_true", help="Create one grouped git commit for accepted submissions")
    parser.add_argument("--push", action="store_true", help="Push the grouped commit to origin HEAD")
    parser.add_argument("--dry-run", action="store_true", help="Verify only; do not keep files, commit, or resolve")
    args = parser.parse_args(argv)

    if args.input_file:
        raw = json.loads(pathlib.Path(args.input_file).read_text(encoding="utf-8"))
        items = raw["submissions"] if isinstance(raw, dict) and "submissions" in raw else raw
        if not isinstance(items, list):
            print("ERROR: --input-file must contain a JSON array or {'submissions': [...]}", file=sys.stderr)
            return 2
    else:
        if not args.api_url or not args.api_token:
            print("[SKIP] INGEST_API_URL or INGEST_API_TOKEN not set; nothing to ingest.")
            return 0
        try:
            items = fetch_pending(args.api_url, args.api_token, limit=args.limit)
        except (urllib.error.URLError, json.JSONDecodeError) as exc:
            print(f"ERROR: failed to fetch pending submissions: {exc}", file=sys.stderr)
            return 1

    if not items:
        print("No pending submissions to ingest.")
        return 0

    summary = process_batch(
        items,
        repo_root=ROOT,
        commit=args.commit,
        push=args.push,
        dry_run=args.dry_run,
    )
    print(
        f"Ingest batch complete: processed={summary['processed']} "
        f"accepted={summary['accepted_count']} rejected={summary['rejected_count']} "
        f"commit={summary['commit_sha'] or 'none'}"
    )
    for r in summary["rejected"]:
        print(f"  [REJECTED] {r['submission_id']}: {r['reason']}")

    if args.report_file:
        pathlib.Path(args.report_file).write_text(
            json.dumps(summary, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
            newline="\n",
        )

    if not args.dry_run and not args.input_file and summary["updates"]:
        try:
            post_resolve(args.api_url, args.api_token, summary["updates"])
        except urllib.error.URLError as exc:
            print(f"ERROR: failed to report status updates to API: {exc}", file=sys.stderr)
            return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())

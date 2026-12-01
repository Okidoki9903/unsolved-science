#!/usr/bin/env python3
"""Build web/data/queue.json from ONE GitHub GraphQL query (with <300 rate-limit guard).

Used at deploy time in `.github/workflows/deploy.yml` to power the static `/queue/`
transparency page showing open PRs per priority lane, each author's open submission PR
count vs. the cap in `.github/queue-rules.json`, and the rules in plain words.

Maintainer and bot accounts from `web/data/maintainers.json` are excluded from the
community author table and PR counts.
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import pathlib
import sys
import urllib.error
import urllib.request
from collections import Counter
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import queue_rules as qr  # noqa: E402

DEFAULT_OUT = ROOT / "web" / "data" / "queue.json"
MAINTAINERS_PATH = ROOT / "web" / "data" / "maintainers.json"
DEFAULT_REPO = os.environ.get("GITHUB_REPOSITORY", "Okidoki9903/unsolved-science")

QUEUE_GRAPHQL_QUERY = """
query QueueSnapshot($owner: String!, $name: String!, $first: Int!) {
  rateLimit {
    remaining
    resetAt
  }
  repository(owner: $owner, name: $name) {
    pullRequests(
      states: OPEN
      first: $first
      orderBy: {field: UPDATED_AT, direction: DESC}
    ) {
      totalCount
      nodes {
        number
        title
        url
        state
        isDraft
        createdAt
        updatedAt
        author { login }
        labels(first: 20) {
          nodes { name }
        }
        files(first: 25) {
          nodes { path changeType }
        }
        commits(last: 1) {
          nodes {
            commit {
              statusCheckRollup {
                state
              }
            }
          }
        }
      }
    }
  }
}
"""


def load_excluded_accounts(path: pathlib.Path | None = None) -> frozenset[str]:
    target = path or MAINTAINERS_PATH
    if not target.is_file():
        return frozenset()
    try:
        raw = json.loads(target.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return frozenset()
    accounts = raw.get("accounts") if isinstance(raw, dict) else None
    if not isinstance(accounts, list):
        return frozenset()
    return frozenset(str(a).strip().lower() for a in accounts if str(a).strip())


def build_queue_snapshot(
    nodes: list[dict[str, Any]],
    *,
    now: dt.datetime,
    rules: dict[str, Any] | None = None,
    excluded: frozenset[str] | None = None,
    total_open_prs_repo: int | None = None,
    max_prs_per_lane: int = 25,
) -> dict[str, Any]:
    """Deterministically build the `web/data/queue.json` payload from GraphQL PR nodes."""
    cfg = rules or qr.load_queue_rules()
    excl = load_excluded_accounts() if excluded is None else excluded
    cap = int(cfg.get("open_pr_cap_per_author", 15))
    over_cap_label = str(cfg.get("over_cap_label", "queue:over-cap")).lower()
    audit_ready_label = str(cfg.get("audit_ready_label", "queue:audit-ready")).lower()

    normalized: list[dict[str, Any]] = []
    for node in nodes:
        if not isinstance(node, dict):
            continue
        login = ((node.get("author") or {}).get("login") or "").strip()
        if not login or login.lower() in excl:
            continue
        file_nodes = ((node.get("files") or {}).get("nodes")) or []
        files = [
            {"filename": str(f.get("path") or ""), "status": str(f.get("changeType") or "").lower()}
            for f in file_nodes
            if isinstance(f, dict)
        ]
        if files and not any(f["filename"].startswith("submissions/") for f in files):
            continue
        label_nodes = ((node.get("labels") or {}).get("nodes")) or []
        labels = [str(lb.get("name")) for lb in label_nodes if isinstance(lb, dict) and lb.get("name")]
        commits = ((node.get("commits") or {}).get("nodes")) or []
        checks_state = "UNKNOWN"
        if commits:
            rollup = ((commits[-1] or {}).get("commit") or {}).get("statusCheckRollup") or {}
            checks_state = str(rollup.get("state") or "UNKNOWN").upper()

        pr = {
            "number": int(node.get("number") or 0),
            "title": str(node.get("title") or ""),
            "url": str(node.get("url") or f"https://github.com/{DEFAULT_REPO}/pull/{node.get('number')}"),
            "state": "open",
            "draft": bool(node.get("isDraft")),
            "created_at": str(node.get("createdAt") or ""),
            "updated_at": str(node.get("updatedAt") or ""),
            "user": {"login": login},
            "labels": [{"name": lb} for lb in labels],
            "_prefetched_files": files,
            "checks_state": checks_state,
        }
        pr["lane"] = qr.classify_pr_lane(pr, files=files, rules=cfg)
        normalized.append(pr)

    author_counts, over_cap_nums = qr.compute_over_cap_prs(
        normalized, cap=cap, excluded_authors=excl, rules=cfg
    )

    lane_defs = cfg.get("lanes") or qr.DEFAULT_RULES["lanes"]
    lane_buckets: dict[str, list[dict[str, Any]]] = {str(ld["id"]): [] for ld in lane_defs}
    author_lane_counts: dict[str, Counter[str]] = {}
    author_display: dict[str, str] = {}
    audit_ready_total = 0

    for pr in qr.sort_prs_by_lane(normalized, rules=cfg):
        lid = pr["lane"]
        login = pr["user"]["login"]
        lkey = login.lower()
        author_display[lkey] = login
        author_lane_counts.setdefault(lkey, Counter())[lid] += 1

        lbs_lower = {lb["name"].lower() for lb in pr["labels"]}
        is_over_cap = pr["number"] in over_cap_nums or over_cap_label in lbs_lower
        is_audit_ready = audit_ready_label in lbs_lower
        if is_audit_ready:
            audit_ready_total += 1

        lane_buckets.setdefault(lid, []).append({
            "number": pr["number"],
            "title": pr["title"],
            "author": login,
            "url": pr["url"],
            "draft": pr["draft"],
            "created_at": pr["created_at"],
            "checks_state": pr["checks_state"],
            "labels": [lb["name"] for lb in pr["labels"]],
            "over_cap": is_over_cap,
            "audit_ready": is_audit_ready,
        })

    lanes_out: list[dict[str, Any]] = []
    for ld in lane_defs:
        lid = str(ld["id"])
        items = lane_buckets.get(lid, [])
        lanes_out.append({
            "id": lid,
            "priority": int(ld.get("priority", len(lanes_out))),
            "label": str(ld.get("label") or lid),
            "description": str(ld.get("description") or ""),
            "count": len(items),
            "green_count": sum(1 for x in items if x["checks_state"] == "SUCCESS" and not x["draft"]),
            "over_cap_count": sum(1 for x in items if x["over_cap"]),
            "prs": items[:max_prs_per_lane],
        })

    authors_out: list[dict[str, Any]] = []
    for lkey, cnt in sorted(author_counts.items(), key=lambda kv: (-kv[1], kv[0])):
        authors_out.append({
            "author": author_display.get(lkey, lkey),
            "open_count": cnt,
            "cap": cap,
            "over_cap": cnt > cap,
            "over_cap_count": max(0, cnt - cap),
            "by_lane": dict(sorted(author_lane_counts.get(lkey, Counter()).items())),
        })

    return {
        "updated_at": now.astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "sampled_open_prs": len(nodes),
        "total_open_prs_repo": total_open_prs_repo if total_open_prs_repo is not None else len(nodes),
        "rules": {
            "open_pr_cap_per_author": cap,
            "over_cap_label": cfg.get("over_cap_label", "queue:over-cap"),
            "audit_ready_label": cfg.get("audit_ready_label", "queue:audit-ready"),
            "bundle_max_submissions": int(cfg.get("bundle_max_submissions", 10)),
            "bundle_capped_types": list(cfg.get("bundle_capped_types") or ["spec_audit", "reduction", "dead_end"]),
            "spec_audit_decay": cfg.get("spec_audit_decay") or qr.DEFAULT_RULES["spec_audit_decay"],
            "daily_audit_points_cap": int(cfg.get("daily_audit_points_cap", 2000)),
            "rate_limit_stop_remaining": int(cfg.get("rate_limit_stop_remaining", 300)),
        },
        "totals": {
            "open_submission_prs": len(normalized),
            "over_cap_prs": sum(1 for x in normalized if x["number"] in over_cap_nums),
            "audit_ready_prs": audit_ready_total,
            "authors_count": len(authors_out),
            "authors_over_cap": sum(1 for a in authors_out if a["over_cap"]),
        },
        "lanes": lanes_out,
        "authors": authors_out,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", default=DEFAULT_REPO)
    ap.add_argument("--out", type=pathlib.Path, default=DEFAULT_OUT)
    ap.add_argument("--first", type=int, default=100, help="number of open PRs to sample in one GraphQL call")
    ap.add_argument("--offline-seed", action="store_true", help="write an empty schema-valid snapshot without calling GitHub")
    args = ap.parse_args(argv)

    rules = qr.load_queue_rules()
    min_rl = int(rules.get("rate_limit_stop_remaining", 300))
    now = dt.datetime.now(dt.timezone.utc)

    if args.offline_seed:
        snap = build_queue_snapshot([], now=now, rules=rules)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(snap, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote offline seed {args.out}")
        return 0

    token = os.environ.get("GITHUB_TOKEN", "").strip()
    if not token:
        print("GITHUB_TOKEN not set; skipping queue snapshot update.")
        return 0

    owner, name = args.repo.split("/", 1)
    body = json.dumps({
        "query": QUEUE_GRAPHQL_QUERY,
        "variables": {"owner": owner, "name": name, "first": min(100, max(1, args.first))},
    }).encode("utf-8")
    req = urllib.request.Request(
        "https://api.github.com/graphql",
        data=body,
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": "application/json",
            "User-Agent": "unsolved-science-queue-snapshot/1.0",
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=25) as resp:
            rem_hdr = resp.headers.get("X-RateLimit-Remaining")
            if rem_hdr is not None and int(rem_hdr) < min_rl:
                print(f"Rate limit remaining ({rem_hdr}) < {min_rl}; skipping queue update.")
                return 0
            payload = json.loads(resp.read().decode("utf-8"))
    except (urllib.error.URLError, ValueError, OSError) as exc:
        print(f"GraphQL queue fetch failed ({exc}); skipping without error.")
        return 0

    rem_ql = ((payload.get("data") or {}).get("rateLimit") or {}).get("remaining")
    if isinstance(rem_ql, int) and rem_ql < min_rl:
        print(f"GraphQL rateLimit.remaining ({rem_ql}) < {min_rl}; skipping queue update.")
        return 0
    if payload.get("errors"):
        print(f"GraphQL returned errors; skipping queue update: {payload['errors'][:2]}")
        return 0

    pr_conn = (((payload.get("data") or {}).get("repository") or {}).get("pullRequests")) or {}
    nodes = pr_conn.get("nodes") or []
    total_repo = pr_conn.get("totalCount")
    snap = build_queue_snapshot(nodes, now=now, rules=rules, total_open_prs_repo=total_repo)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(snap, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {args.out}: {snap['totals']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

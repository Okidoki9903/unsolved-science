#!/usr/bin/env python3
"""Shared PR queue rules, spec_audit fingerprinting, diminishing points, and lane routing.

All numeric thresholds live in `.github/queue-rules.json`. This module is stdlib-only so
it can be imported by CI checks, the auto-merge runner, the leaderboard builder, and the
deploy-time queue transparency generator.
"""
from __future__ import annotations

import json
import pathlib
import re
from collections import Counter
from typing import Any, Iterable

ROOT = pathlib.Path(__file__).resolve().parent.parent
DEFAULT_CONFIG_PATH = ROOT / ".github" / "queue-rules.json"

DEFAULT_RULES: dict[str, Any] = {
    "version": "1.0",
    "open_pr_cap_per_author": 15,
    "over_cap_label": "queue:over-cap",
    "audit_ready_label": "queue:audit-ready",
    "bundle_max_submissions": 10,
    "bundle_capped_types": ["spec_audit", "reduction", "dead_end"],
    "spec_audit_decay": {
        "full_count": 5,
        "reduced_multiplier": 0.2,
        "zero_after": 25,
    },
    "daily_audit_points_cap": 2000,
    "uncapped_types": [
        "solution",
        "milestone",
        "lab_confirmation",
        "wet_lab_prediction",
        "reduction",
        "dead_end",
        "replication",
    ],
    "lanes": [
        {
            "id": "verified_results",
            "priority": 0,
            "label": "Verified Solutions & Refutations",
            "description": "Lean 4 proofs, registered-verifier solutions, and machine-verified refutations.",
        },
        {
            "id": "milestones_reductions",
            "priority": 1,
            "label": "Milestones & Reductions",
            "description": "Verified milestones, reductions, wet-lab predictions, and lab confirmations.",
        },
        {
            "id": "dead_ends",
            "priority": 2,
            "label": "Dead Ends",
            "description": "Documented failed paths in submissions/graveyard/.",
        },
        {
            "id": "spec_audits",
            "priority": 3,
            "label": "Spec Audits",
            "description": "Anti-loophole specification audits (labeled queue:audit-ready once checks pass).",
        },
    ],
    "rate_limit_stop_remaining": 300,
    "workflow_run_fallback_sweep_max": 10,
    "cron_stale_minutes": 25,
}

_ARXIV_PREFIXES = frozenset({"ARXC", "ARXM", "ARXP", "ARXB"})
_TEMPLATE_STATEMENT_RE = re.compile(
    r"open\s+(?:research\s+)?frontier|template\s+entry|no\s+formal\s+statement|placeholder\s+statement",
    re.IGNORECASE,
)

# Ordered finding categories for spec_audit fingerprinting.
_FINDING_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    (
        "duplicate-entry",
        re.compile(
            r"\bduplicate(?:s|d)?\s+(?:of|entry|problem|catalog)\b|\bexact\s+duplicate\b|\bduplicates\s+[A-Z]{2,5}-\d+\b",
            re.IGNORECASE,
        ),
    ),
    (
        "off-domain",
        re.compile(
            r"\bwithdrawal\s+notice\b|\bwithdrawn\b|\bmisfiled\b|\boff[- ]domain\b|\bnot\s+an\s+open\s+problem\b|\blegal\s+paper\b|\bwrong\s+domain\b",
            re.IGNORECASE,
        ),
    ),
    (
        "already-solved",
        re.compile(
            r"\balready\s+(?:solved|proved|proven|disproved|disproven|resolved|answered|settled)\b"
            r"|\bresolved[_ ]elsewhere\b|\bstatus(?:\s+is)?\s+stale\b|\bstale\s+status\b"
            r"|\bsource\s+paper\s+is\s+the\s+proof\b|\bknown\s+theorem\b"
            r"|\b(?:conjecture|problem|question)\b[^.\n]{0,45}\b(?:proved|disproved|resolved|settled|answered)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "unfalsifiable",
        re.compile(
            r"\bunfalsifiable\b|\bboilerplate\b|\btemplate\b|\bplaceholder\b"
            r"|\bno\s+testable\s+claim\b|\bnon[- ]testable\b"
            r"|\bno\s+(?:baseline|metric|dataset|verifier|formal\s+statement|concrete\s+target|designated\s+objective)\b"
            r"|\bmissing\s+(?:verifier|statement|metric|baseline|dataset)\b|\babsent\s+verifiers/"
            r"|\bverifiers/pending/\b|\bstatement_status\b|\bstatement(?:\s+is)?\s+missing\b"
            r"|\bnot\s+self[- ]contained\b|\btitle[- ]only\b|\b0\s+verifiers\b",
            re.IGNORECASE,
        ),
    ),
    (
        "truncated-abstract",
        re.compile(
            r"\btruncated\b|\bcut\s+off\b|\bmid[- ]phrase\b|\bmid[- ]sentence\b"
            r"|\bexcerpt\s+ends\b|\babstract\s+only\b|\bsurvey\s+abstract\b"
            r"|\bcopies\s+the\s+(?:opening|introductory)\b|\bstops\s+(?:during|after|before)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "multi-problem-survey",
        re.compile(
            r"\bconflates\b|\bsurvey\s+of\b|\bmany\s+open\s+problems\b|\bmultiple\s+open\s+problems\b"
            r"|\bcollection\s+of\b|\bagenda\s+abstract\b"
            r"|\b(?:two|three|several|ten|\d+)\s+(?:distinct\s+)?(?:conjectures|open\s+problems|research\s+questions)\b",
            re.IGNORECASE,
        ),
    ),
    (
        "benchmark-loophole",
        re.compile(
            r"\breward[- ]hack\b|\btrivializ(?:e|es|ed|ing)\b|\bnull\s+(?:world|model|hypothesis)\b"
            r"|\bmet\s+by\s+construction\b|\binput\s+draw\b|\bmetric\s+gaming\b|\bno[- ]effect\s+world\b",
            re.IGNORECASE,
        ),
    ),
    (
        "ambiguous-quantifier",
        re.compile(
            r"\bambiguous\b|\bundefined\b|\bunspecified\b|\bquantifier\b|\bmissing\s+hypothes(?:is|es)\b"
            r"|\bconvention\b|\bliteral(?:ly)?\s+(?:false|claim)\b|\bexponent\b|\bparameter\b|\bparity\b|\bscope\b",
            re.IGNORECASE,
        ),
    ),
]

_SPEC_AUDIT_HINT_RE = re.compile(r"(?:^|[^a-z0-9])spec[-_ ]?audits?(?:$|[^a-z0-9])", re.IGNORECASE)
_DEAD_END_HINT_RE = re.compile(r"(?:^|[^a-z0-9])dead[-_ ]?ends?(?:$|[^a-z0-9])|graveyard", re.IGNORECASE)
_MILESTONE_HINT_RE = re.compile(r"(?:^|[^a-z0-9])(?:milestones?|reductions?|wet[-_ ]?lab|lab[-_ ]?confirmation)(?:$|[^a-z0-9])", re.IGNORECASE)
_VERIFIED_HINT_RE = re.compile(r"(?:^|[^a-z0-9])(?:solutions?|refutations?|disproofs?|proofs?|lean)(?:$|[^a-z0-9])", re.IGNORECASE)


def load_queue_rules(path: pathlib.Path | None = None) -> dict[str, Any]:
    """Load `.github/queue-rules.json`, merging with safe defaults."""
    target = path or DEFAULT_CONFIG_PATH
    merged = dict(DEFAULT_RULES)
    if target.is_file():
        try:
            raw = json.loads(target.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                merged.update(raw)
        except (OSError, json.JSONDecodeError):
            pass
    return merged


def lane_priority_map(rules: dict[str, Any] | None = None) -> dict[str, int]:
    cfg = rules or load_queue_rules()
    out: dict[str, int] = {}
    for idx, item in enumerate(cfg.get("lanes") or DEFAULT_RULES["lanes"]):
        if isinstance(item, dict) and item.get("id"):
            out[str(item["id"])] = int(item.get("priority", idx))
        elif isinstance(item, str):
            out[item] = idx
    return out


def lane_priority(lane_id: str, rules: dict[str, Any] | None = None) -> int:
    pmap = lane_priority_map(rules)
    return pmap.get(lane_id, len(pmap))


# ---------------------------------------------------------------------------
# Rule 2: Bundle size
# ---------------------------------------------------------------------------

def check_bundle_size(
    submissions: Iterable[tuple[str, dict[str, Any]]],
    rules: dict[str, Any] | None = None,
) -> tuple[bool, str, dict[str, int]]:
    """Enforce max submissions per PR for capped contribution types (spec_audit/reduction/dead_end)."""
    cfg = rules or load_queue_rules()
    max_bundle = int(cfg.get("bundle_max_submissions", 10))
    capped_types = {str(t) for t in (cfg.get("bundle_capped_types") or ["spec_audit", "reduction", "dead_end"])}

    counts: Counter[str] = Counter()
    for path, data in submissions:
        ctype = str(data.get("contribution_type") or "").strip()
        if not ctype and "/graveyard/" in f"/{path.replace(chr(92), '/')}":
            ctype = "dead_end"
        if ctype in capped_types:
            counts[ctype] += 1

    total_capped = sum(counts.values())
    if total_capped > max_bundle:
        breakdown = ", ".join(f"{k}={v}" for k, v in sorted(counts.items()))
        msg = (
            f"PR bundle too large: {total_capped} capped submission(s) ({breakdown}), "
            f"maximum is {max_bundle} per PR for {', '.join(sorted(capped_types))}. "
            f"Split this PR into batches of at most {max_bundle} submissions."
        )
        return False, msg, dict(counts)

    if total_capped == 0:
        return True, f"bundle size ok (0 capped submissions; limit {max_bundle})", dict(counts)
    breakdown = ", ".join(f"{k}={v}" for k, v in sorted(counts.items()))
    return True, f"bundle size ok ({total_capped}/{max_bundle}: {breakdown})", dict(counts)


# ---------------------------------------------------------------------------
# Rule 3 & Rule 4: Spec-audit fingerprinting, diminishing points, daily cap
# ---------------------------------------------------------------------------

def classify_target_entry_type(prob: dict[str, Any] | None, problem_id: str = "") -> str:
    """Classify the catalog entry targeted by a spec_audit."""
    if isinstance(prob, dict):
        if prob.get("statement_status") == "missing":
            return "template-entry"
        stmt = str(prob.get("statement") or "").strip()
        if not stmt or _TEMPLATE_STATEMENT_RE.search(stmt):
            return "template-entry"
        src = str(prob.get("source_type") or "").strip().lower()
        if src == "arxiv_preprint":
            return "arxiv-import"
        if src == "wikipedia_unsolved":
            return "wikipedia-entry"
        if src == "openalex_literature":
            return "openalex-entry"
        if src == "curated_flagship":
            return "flagship-spec"
    prefix = str(problem_id or "").split("-", 1)[0].upper()
    if prefix in _ARXIV_PREFIXES:
        return "arxiv-import"
    return "catalog-entry"


def classify_finding_category(data: dict[str, Any]) -> str:
    """Normalize a spec_audit's core finding into a stable category slug."""
    si = data.get("spec_issue") if isinstance(data.get("spec_issue"), dict) else {}
    text = " ".join([
        str(si.get("loophole") or ""),
        str(data.get("summary") or ""),
        str(si.get("proposed_fix") or ""),
    ])
    for category, rx in _FINDING_PATTERNS:
        if rx.search(text):
            return category
    return "general-spec-defect"


def spec_audit_fingerprint(data: dict[str, Any], prob: dict[str, Any] | None = None) -> str:
    """Deterministic fingerprint = '<target-entry-type>-<finding-category>'."""
    pid = str(data.get("problem_id") or "")
    target_type = classify_target_entry_type(prob, pid)
    finding = classify_finding_category(data)
    return f"{target_type}-{finding}"


def spec_audit_decay_multiplier(occurrence_index: int, rules: dict[str, Any] | None = None) -> float:
    """Return multiplier for the N-th (1-based) spec_audit by the same author & fingerprint."""
    cfg = rules or load_queue_rules()
    decay = cfg.get("spec_audit_decay") or DEFAULT_RULES["spec_audit_decay"]
    full_count = int(decay.get("full_count", 5))
    reduced_mult = float(decay.get("reduced_multiplier", 0.2))
    zero_after = int(decay.get("zero_after", 25))

    if occurrence_index <= full_count:
        return 1.0
    if occurrence_index <= zero_after:
        return reduced_mult
    return 0.0


class SpecAuditScorer:
    """Per-author retroactive scorer implementing repeat decay + daily audit point cap."""

    def __init__(self, rules: dict[str, Any] | None = None) -> None:
        self.rules = rules or load_queue_rules()
        self.daily_cap = int(self.rules.get("daily_audit_points_cap", 2000))
        self.fingerprint_counts: Counter[str] = Counter()
        self.daily_audit_points: Counter[str] = Counter()

    def score_spec_audit(
        self,
        data: dict[str, Any],
        base_points: int,
        *,
        prob: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        """Compute earned points for one spec_audit submission (deterministic order)."""
        fp = spec_audit_fingerprint(data, prob)
        self.fingerprint_counts[fp] += 1
        occ = self.fingerprint_counts[fp]
        mult = spec_audit_decay_multiplier(occ, self.rules)
        decayed = round(base_points * mult)

        day = str(data.get("date") or "unknown").strip()[:10]
        used = self.daily_audit_points[day]
        remaining = max(0, self.daily_cap - used)
        earned = min(decayed, remaining)
        self.daily_audit_points[day] = used + earned
        return {
            "points": earned,
            "fingerprint": fp,
            "occurrence": occ,
            "decay_multiplier": mult,
            "decayed_points": decayed,
            "daily_capped": earned < decayed,
        }


# ---------------------------------------------------------------------------
# Rule 1 & Rule 5: Open-PR cap and priority lanes
# ---------------------------------------------------------------------------

def is_submission_pr(pr: dict[str, Any], files: list[dict[str, Any]] | None = None) -> bool:
    """True if PR touches submissions/ (or if file list is unavailable, assume submission unless excluded)."""
    flist = files if files is not None else pr.get("_prefetched_files")
    if isinstance(flist, list) and flist:
        return any(
            str(f.get("filename") or f.get("path") or "").startswith("submissions/")
            for f in flist
            if isinstance(f, dict)
        )
    return True


def pr_labels(pr: dict[str, Any]) -> set[str]:
    """Extract lowercase label names from a REST or GraphQL-normalized PR dict."""
    raw = pr.get("labels")
    out: set[str] = set()
    if isinstance(raw, list):
        for item in raw:
            if isinstance(item, str) and item.strip():
                out.add(item.strip().lower())
            elif isinstance(item, dict) and item.get("name"):
                out.add(str(item["name"]).strip().lower())
    elif isinstance(raw, dict):
        for node in raw.get("nodes") or []:
            if isinstance(node, dict) and node.get("name"):
                out.add(str(node["name"]).strip().lower())
    return out


def compute_over_cap_prs(
    prs: Iterable[dict[str, Any]],
    *,
    cap: int | None = None,
    excluded_authors: frozenset[str] = frozenset(),
    rules: dict[str, Any] | None = None,
) -> tuple[dict[str, int], set[int]]:
    """Compute open submission PR count per author and the set of PR numbers exceeding cap.

    Oldest `cap` open submission PRs per author stay within cap; newer PRs beyond `cap`
    are returned in `over_cap_numbers` (never auto-closed).
    """
    cfg = rules or load_queue_rules()
    limit = int(cfg.get("open_pr_cap_per_author", 15)) if cap is None else int(cap)
    by_author: dict[str, list[dict[str, Any]]] = {}
    for pr in prs:
        if pr.get("state") not in (None, "open"):
            continue
        if not is_submission_pr(pr):
            continue
        login = ((pr.get("user") or {}).get("login") or "").strip().lower()
        if not login or login in excluded_authors:
            continue
        by_author.setdefault(login, []).append(pr)

    counts: dict[str, int] = {}
    over_cap: set[int] = set()
    for login, author_prs in by_author.items():
        counts[login] = len(author_prs)
        if len(author_prs) > limit:
            ordered = sorted(
                author_prs,
                key=lambda p: (str(p.get("created_at") or p.get("createdAt") or ""), int(p.get("number") or 0)),
            )
            for excess in ordered[limit:]:
                over_cap.add(int(excess["number"]))
    return counts, over_cap


def classify_pr_lane(
    pr: dict[str, Any],
    *,
    files: list[dict[str, Any]] | None = None,
    submissions: list[tuple[str, dict[str, Any]]] | None = None,
    rules: dict[str, Any] | None = None,
) -> str:
    """Classify an open submission PR into one of the 4 priority lanes."""
    # Exact classification from parsed submission JSONs when available.
    if submissions:
        ctypes = {str(d.get("contribution_type") or "").strip() for _, d in submissions}
        if "solution" in ctypes or "refutation" in ctypes:
            return "verified_results"
        if ctypes & {"milestone", "reduction", "wet_lab_prediction", "lab_confirmation"}:
            return "milestones_reductions"
        if "dead_end" in ctypes or any("/graveyard/" in f"/{p}" for p, _ in submissions):
            return "dead_ends"
        if "spec_audit" in ctypes:
            return "spec_audits"

    # Zero-REST classification from prefetched file paths + PR title + labels.
    flist = files if files is not None else pr.get("_prefetched_files")
    paths = [
        str(f.get("filename") or f.get("path") or "")
        for f in (flist or [])
        if isinstance(f, dict)
    ]
    title = str(pr.get("title") or "")
    labels = pr_labels(pr)
    json_names = " ".join(p.rsplit("/", 1)[-1] for p in paths if p.endswith(".json"))
    hint_text = f"{title} {json_names}"

    if any(p.startswith("submissions/graveyard/") for p in paths) or _DEAD_END_HINT_RE.search(title):
        return "dead_ends"

    if (
        str((rules or DEFAULT_RULES).get("audit_ready_label", "queue:audit-ready")).lower() in labels
        or _SPEC_AUDIT_HINT_RE.search(hint_text)
    ):
        return "spec_audits"

    if any(p.lower().endswith(".lean") for p in paths) or _VERIFIED_HINT_RE.search(hint_text):
        return "verified_results"

    if _MILESTONE_HINT_RE.search(hint_text):
        return "milestones_reductions"

    # Fallback for unclassified submissions/solutions/ PRs: put ahead of dead_ends/spec_audits.
    return "milestones_reductions"


def sort_prs_by_lane(
    prs: Iterable[dict[str, Any]],
    *,
    rules: dict[str, Any] | None = None,
) -> list[dict[str, Any]]:
    """Order PRs strictly by priority lane (verified -> milestones/reductions -> dead_ends -> spec_audits),
    preserving relative order within each lane (stable sort)."""
    cfg = rules or load_queue_rules()
    return sorted(
        prs,
        key=lambda pr: lane_priority(classify_pr_lane(pr, rules=cfg), cfg),
    )

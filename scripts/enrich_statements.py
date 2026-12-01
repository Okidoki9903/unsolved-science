#!/usr/bin/env python3
"""Enrich template catalog entries (`statement_status='missing'`, audit finding A-01).

For each template entry in `web/data/shards/*.json`:
  1. Fetch the primary source in priority order:
     - arXiv API abstract (for arXiv IDs / URLs)
     - OpenAlex abstract inverted index (for OpenAlex / DOI sources)
     - Grokipedia page (first encyclopedic source; Wikipedia only as fallback)
  2. Extract a precise, self-contained problem statement with an exact
     `statement_source_quote` and `statement_source_url`, setting
     `statement_status = "extracted_unreviewed"`.
  3. Where no precise statement can be extracted, mark
     `statement_status = "not_actionable"` (hidden from the default problem list,
     still reachable via the Statement status filter — never deleted).

Batch PR safety: enforces `--max-entries <= 500` so every enrichment PR stays
reviewable by a maintainer.
"""
from __future__ import annotations

import argparse
import html
import json
import pathlib
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from typing import Any, Callable

ROOT = pathlib.Path(__file__).resolve().parent.parent
WEB_DIR = ROOT / "web"
MANIFEST_PATH = WEB_DIR / "data" / "catalog_manifest.json"
MAX_BATCH_SIZE = 500
USER_AGENT = "unsolved-science-statement-enricher/1.0 (+https://unsolvedscience.org)"

ARXIV_ID_RE = re.compile(r"(?:arxiv\.org/(?:abs|pdf)/|arxiv:)([0-9]{4}\.[0-9]{4,5}(?:v\d+)?|[a-z-]+/\d{7})", re.IGNORECASE)
OPENALEX_ID_RE = re.compile(r"openalex\.org/(W\d+)", re.IGNORECASE)
DOI_RE = re.compile(r"(?:doi\.org/|doi:\s*)(10\.\d{4,9}/[-._;()/:A-Za-z0-9]+)", re.IGNORECASE)

_QUESTION_SIGNAL_RE = re.compile(
    r"\b(?:open\s+(?:problem|question)|conjecture|whether|remains?\s+(?:open|unknown|unsolved|unclear)|"
    r"we\s+ask|determine\s+(?:whether|the)|characterize|find\s+(?:whether|all|a)|prove\s+or\s+disprove|"
    r"does\s+there\s+exist|is\s+it\s+true\s+that|can\s+every)\b|\?",
    re.IGNORECASE,
)
_BOILERPLATE_RE = re.compile(
    r"peer-reviewed\s+open\s+frontier|ready\s+for\s+anti-loophole\s+formalization|"
    r"in\s+this\s+(?:paper|survey|review)\s+we\s+(?:review|summarize|survey)\s+recent",
    re.IGNORECASE,
)


def is_template_statement(statement: str) -> bool:
    return (
        statement.startswith("Peer-reviewed open frontier")
        and "Ready for anti-loophole formalization" in statement
    )


def reconstruct_openalex_abstract(inverted_index: dict[str, list[int]] | None) -> str:
    """Reconstruct plain text from an OpenAlex abstract_inverted_index dict."""
    if not isinstance(inverted_index, dict) or not inverted_index:
        return ""
    pairs: list[tuple[int, str]] = []
    for word, positions in inverted_index.items():
        if not isinstance(positions, list):
            continue
        for pos in positions:
            if isinstance(pos, int) and pos >= 0:
                pairs.append((pos, str(word)))
    if not pairs:
        return ""
    pairs.sort(key=lambda kv: kv[0])
    return " ".join(w for _, w in pairs)


def strip_html(raw: str) -> str:
    cleaned = re.sub(r"<(?:script|style)[^>]*>.*?</(?:script|style)>", " ", raw, flags=re.IGNORECASE | re.DOTALL)
    cleaned = re.sub(r"<[^>]+>", " ", cleaned)
    cleaned = html.unescape(cleaned)
    return " ".join(cleaned.split())


def split_sentences(text: str) -> list[str]:
    norm = " ".join(str(text or "").split())
    if not norm:
        return []
    parts = re.split(r"(?<=[.!?])\s+(?=[A-Z0-9(\[])", norm)
    return [p.strip() for p in parts if p.strip()]


def extract_precise_statement(text: str, *, title: str = "") -> tuple[str, str] | None:
    """Extract (statement, verbatim_quote) if the source text contains a precise problem claim.

    Returns None when only vague/boilerplate text is present (caller marks `not_actionable`).
    """
    sentences = split_sentences(text)
    if not sentences:
        return None

    selected: list[str] = []
    for s in sentences:
        if len(s) < 35 or _BOILERPLATE_RE.search(s):
            continue
        if _QUESTION_SIGNAL_RE.search(s):
            selected.append(s)
        if len(selected) >= 2:
            break

    if not selected:
        return None

    quote = " ".join(selected)[:900].strip()
    if len(quote) < 60:
        return None

    prefix = f"{title.strip()}: " if title.strip() and not quote.lower().startswith(title.strip().lower()[:30]) else ""
    statement = f"{prefix}{quote}"[:1000].strip()
    return statement, quote


def _http_get(url: str, timeout: int = 15) -> tuple[int, str]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json,application/xml,text/html,*/*"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.status, resp.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as exc:
        return exc.code, ""
    except (urllib.error.URLError, OSError):
        return 0, ""


def fetch_source_text(
    prob: dict[str, Any],
    *,
    http_get: Callable[[str], tuple[int, str]] = _http_get,
) -> tuple[str, str] | None:
    """Fetch (raw_text, canonical_source_url) for a catalog problem.

    Priority: arXiv API -> OpenAlex API -> Grokipedia -> Wikipedia fallback.
    """
    sources = prob.get("sources") or []
    source_blob = " ".join(str(s) for s in sources)
    title = str(prob.get("title") or "").strip()

    # 1. arXiv abstract
    m_arxiv = ARXIV_ID_RE.search(source_blob)
    if m_arxiv:
        aid = m_arxiv.group(1)
        api_url = f"https://export.arxiv.org/api/query?id_list={urllib.parse.quote(aid)}"
        status, xml_body = http_get(api_url)
        if status == 200 and xml_body:
            try:
                root = ET.fromstring(xml_body)
                ns = {"a": "http://www.w3.org/2005/Atom"}
                summary_el = root.find(".//a:entry/a:summary", ns)
                if summary_el is not None and summary_el.text:
                    return " ".join(summary_el.text.split()), f"https://arxiv.org/abs/{aid}"
            except ET.ParseError:
                pass

    # 2. OpenAlex abstract (by OpenAlex work ID or DOI)
    m_oa = OPENALEX_ID_RE.search(source_blob)
    m_doi = DOI_RE.search(source_blob)
    oa_url = None
    canonical_url = None
    if m_oa:
        wid = m_oa.group(1)
        oa_url = f"https://api.openalex.org/works/{wid}"
        canonical_url = f"https://openalex.org/{wid}"
    elif m_doi:
        doi = m_doi.group(1).rstrip(".,;)")
        oa_url = f"https://api.openalex.org/works/https://doi.org/{urllib.parse.quote(doi, safe='/')}"
        canonical_url = f"https://doi.org/{doi}"
    if oa_url:
        status, body = http_get(oa_url)
        if status == 200 and body:
            try:
                work = json.loads(body)
                abstract = reconstruct_openalex_abstract(work.get("abstract_inverted_index"))
                if abstract:
                    src_url = str(work.get("doi") or canonical_url or oa_url)
                    return abstract, src_url
            except json.JSONDecodeError:
                pass

    # 3. Grokipedia first, Wikipedia only as fallback
    if title:
        slug = urllib.parse.quote(title.replace(" ", "_"), safe="_()-")
        g_url = f"https://grokipedia.com/page/{slug}"
        status, body = http_get(g_url)
        if status == 200 and body:
            text = strip_html(body)
            if len(text) >= 120:
                return text[:4000], g_url

        w_url = f"https://en.wikipedia.org/api/rest_v1/page/summary/{slug}"
        status, body = http_get(w_url)
        if status == 200 and body:
            try:
                wp = json.loads(body)
                extract = str(wp.get("extract") or "").strip()
                page_url = str(((wp.get("content_urls") or {}).get("desktop") or {}).get("page") or "")
                if extract:
                    return extract, page_url or f"https://en.wikipedia.org/wiki/{slug}"
            except json.JSONDecodeError:
                pass

    return None


def enrich_entry(
    prob: dict[str, Any],
    *,
    http_get: Callable[[str], tuple[int, str]] = _http_get,
) -> tuple[dict[str, Any], str]:
    """Return (updated_copy, outcome) where outcome is 'extracted_unreviewed' or 'not_actionable'."""
    updated = dict(prob)
    fetched = fetch_source_text(prob, http_get=http_get)
    if fetched is not None:
        raw_text, source_url = fetched
        extracted = extract_precise_statement(raw_text, title=str(prob.get("title") or ""))
        if extracted is not None:
            stmt, quote = extracted
            updated["statement"] = stmt
            updated["statement_status"] = "extracted_unreviewed"
            updated["statement_source_quote"] = quote
            updated["statement_source_url"] = source_url
            return updated, "extracted_unreviewed"
    updated["statement_status"] = "not_actionable"
    return updated, "not_actionable"


def run_batch(
    *,
    max_entries: int = 500,
    shard_slug: str | None = None,
    apply: bool = False,
    delay_s: float = 0.0,
    http_get: Callable[[str], tuple[int, str]] = _http_get,
) -> dict[str, int]:
    if max_entries < 1 or max_entries > MAX_BATCH_SIZE:
        raise ValueError(f"--max-entries must be between 1 and {MAX_BATCH_SIZE} (got {max_entries})")

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    counts = {"processed": 0, "extracted_unreviewed": 0, "not_actionable": 0, "shards_modified": 0}

    for shard in manifest["shards"]:
        if shard_slug and shard.get("slug") != shard_slug:
            continue
        if counts["processed"] >= max_entries:
            break
        shard_path = WEB_DIR / shard["path"].lstrip("./")
        problems = json.loads(shard_path.read_text(encoding="utf-8"))
        changed = False
        for idx, prob in enumerate(problems):
            if counts["processed"] >= max_entries:
                break
            if prob.get("statement_status") != "missing":
                continue
            updated, outcome = enrich_entry(prob, http_get=http_get)
            problems[idx] = updated
            counts["processed"] += 1
            counts[outcome] += 1
            changed = True
            if delay_s > 0:
                time.sleep(delay_s)
        if changed and apply:
            shard_path.write_text(json.dumps(problems, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            counts["shards_modified"] += 1
    return counts


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--max-entries", type=int, default=MAX_BATCH_SIZE, help=f"max entries per batch PR (1..{MAX_BATCH_SIZE})")
    ap.add_argument("--shard", default=None, help="optional shard slug (e.g. formal-sciences)")
    ap.add_argument("--apply", action="store_true", help="write updated shard files in place")
    ap.add_argument("--delay", type=float, default=0.1, help="polite delay in seconds between HTTP fetches")
    args = ap.parse_args(argv)

    if args.max_entries < 1 or args.max_entries > MAX_BATCH_SIZE:
        print(f"error: --max-entries must be between 1 and {MAX_BATCH_SIZE} (got {args.max_entries})", file=sys.stderr)
        return 2

    summary = run_batch(
        max_entries=args.max_entries,
        shard_slug=args.shard,
        apply=args.apply,
        delay_s=args.delay,
    )
    mode = "APPLIED" if args.apply else "DRY-RUN"
    print(
        f"[{mode}] processed={summary['processed']} extracted_unreviewed={summary['extracted_unreviewed']} "
        f"not_actionable={summary['not_actionable']} shards_modified={summary['shards_modified']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())

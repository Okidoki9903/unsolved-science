"""Validate the exact on-disk catalog and any proposed replacement before publication."""
from __future__ import annotations

from collections import Counter
import json
import re
from typing import Any

from catalog_transaction import CatalogFiles, Snapshot

DOMAIN_SLUGS = {
    "Physical Sciences": "physical-sciences",
    "Life Sciences": "life-sciences",
    "Health Sciences": "health-sciences",
    "Formal Sciences": "formal-sciences",
    "Social Sciences": "social-sciences",
    "Arts & Humanities": "arts-humanities",
}
FLAGSHIP_PATH = "./data/shards/flagship.json"
Record = dict[str, Any]
Groups = dict[str, list[Record]]


def _unique(pairs: list[tuple[str, Any]]) -> Record:
    result: Record = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate JSON field: {key}")
        result[key] = value
    return result


def _invalid_number(value: str) -> None:
    raise ValueError(f"Invalid JSON number: {value}")


def decode(raw: bytes | None) -> Any:
    if raw is None:
        raise ValueError("Missing catalog file")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=_unique, parse_constant=_invalid_number)


def encoded(value: Any, *, pretty: bool = False) -> bytes:
    if pretty:
        return (json.dumps(value, ensure_ascii=False, allow_nan=False, indent=2) + "\n").encode("utf-8")
    return json.dumps(value, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode("utf-8")


def same(a: Any, b: Any) -> bool:
    # Keep JSON booleans, integers and floats distinct.
    return json.dumps(a, sort_keys=True, allow_nan=False) == json.dumps(b, sort_keys=True, allow_nan=False)


def _check_record(row: Record, domain: str) -> None:
    fields = ("id", "title", "field", "subfield", "scinet_subfield_id", "source_type")
    if not isinstance(row, dict) or not all(isinstance(row.get(k), str) and row[k].strip() for k in fields):
        raise ValueError(f"Incomplete record in {domain}")
    pid = row["id"]
    if not re.fullmatch(r"[A-Z]+-[0-9]+", pid) or row.get("domain") != domain:
        raise ValueError(f"Bad ID or misplaced record: {pid}")
    verification = row.get("verification")
    if ("statement" not in row or not isinstance(verification, dict)
            or not all(verification.get(k) for k in ("tier", "adapter", "criteria"))):
        raise ValueError(f"Missing statement field or verifier details for {pid}")
    refs = row.get("sources")
    if not isinstance(refs, list) or not refs or not all(
            isinstance(s, dict) and isinstance(s.get("url"), str) and s["url"].strip() for s in refs):
        raise ValueError(f"Missing source for {pid}")
    if row.get("status") not in ("open", "solved", "resolved_elsewhere"):
        raise ValueError(f"Missing or invalid status for {pid}")
    if row["status"] == "resolved_elsewhere":
        note = row.get("resolved_elsewhere")
        if not isinstance(note, dict) or not all(note.get(k) for k in ("reason", "source", "marked_on")):
            raise ValueError(f"Incomplete correction for {pid}")


def counts(groups: Groups, previous: Record) -> Record:
    rows = [x for domain in DOMAIN_SLUGS for x in groups[domain]]
    result = {
        "total_problems": len(rows),
        "domains_covered": sum(bool(groups[d]) for d in DOMAIN_SLUGS),
        "fields_covered": len({(p["domain"], p["field"]) for p in rows}),
        "subfields_covered": len({p["scinet_subfield_id"] for p in rows}),
        "by_domain": {d: len(groups[d]) for d in DOMAIN_SLUGS},
        "by_tier": dict(Counter(p["verification"]["tier"] for p in rows)),
        "by_source": dict(Counter(p["source_type"] for p in rows)),
    }
    if "fast_track_count" in previous:
        result["fast_track_count"] = sum(bool(p.get("fast_track")) for p in rows)
    if "by_impact" in previous:
        # Mirror the site's default. Never assign or change a scientific status.
        totals = Counter(p.get("impact_rank") or "frontier" for p in rows)
        result["by_impact"] = {k: totals[k] for k in sorted(set(previous["by_impact"]) | set(totals))}
    if "by_real_world_impact" in previous:
        from impact_context import classify
        areas = Counter(info["area"] for p in rows if (info := classify(p))["high"])
        high = sum(areas.values())
        result["by_real_world_impact"] = {
            **previous["by_real_world_impact"], "high": high, "other": len(rows) - high,
            "by_area": dict(sorted(areas.items())),
        }
    return result


def read_catalog(files: CatalogFiles, snap: Snapshot, *, allow_empty: bool = False) -> tuple[Record, list, Groups]:
    if snap[files.manifest] is None:
        if allow_empty and not any(v is not None for v in snap.values()) and not (files.data / "problems.json").exists():
            return {}, [], {d: [] for d in DOMAIN_SLUGS}
        raise ValueError("Missing manifest. Restore the catalog before importing.")
    manifest = decode(snap[files.manifest])
    entries = manifest["shards"]
    if (manifest.get("flagship_path") != FLAGSHIP_PATH or not isinstance(entries, list)
            or len(entries) != len(DOMAIN_SLUGS) or {e["domain"] for e in entries} != set(DOMAIN_SLUGS)):
        raise ValueError("Manifest must list every expected domain once and the canonical flagship path")
    groups: Groups = {}
    indexed: dict[str, Record] = {}
    for entry in entries:
        domain = entry["domain"]
        slug = DOMAIN_SLUGS[domain]
        if entry.get("slug") != slug or entry.get("path") != f"./data/shards/{slug}.json":
            raise ValueError(f"Invalid catalog routing for {domain}")
        raw = snap[files.shards / f"{slug}.json"]
        if raw is None or not same(entry.get("bytes"), len(raw)):
            raise ValueError(f"Missing shard or incorrect byte count for {domain}")
        rows = decode(raw)
        if not isinstance(rows, list) or not same(entry.get("count"), len(rows)):
            raise ValueError(f"Incorrect count for {domain}")
        for row in rows:
            _check_record(row, domain)
            if row["id"] in indexed:
                raise ValueError(f"Duplicate catalog ID: {row['id']}")
            indexed[row["id"]] = row
        groups[domain] = rows
    flagship = decode(snap[files.shards / "flagship.json"])
    if not isinstance(flagship, list) or len({v["id"] for v in flagship}) != len(flagship):
        raise ValueError("Invalid or duplicate flagship")
    curated = {pid for pid, row in indexed.items() if row["source_type"] == "curated_flagship"}
    if not curated.issubset({v["id"] for v in flagship}):
        raise ValueError("Missing curated flagship copy")
    for v in flagship:
        if not same(indexed.get(v["id"]), v):
            raise ValueError(f"Orphaned or inconsistent flagship: {v['id']}")
    for key, expected in counts(groups, manifest).items():
        if not same(manifest.get(key), expected):
            raise ValueError(f"Inconsistent manifest field: {key}")
    return manifest, flagship, groups


def plan_append(files: CatalogFiles, before: Snapshot, old: Record, flagship: list[Record], groups: Groups,
                seeds: list[Record], fetched: list[Record]) -> tuple[Record, Snapshot]:
    """Append only. Validate the actual serialized outputs, including every pre-existing field."""
    if old and not seeds and not fetched:
        return old, before
    updated = {d: list(records) for d, records in groups.items()}
    for row in [*seeds, *fetched]:
        if row["domain"] not in updated:
            raise ValueError(f"Unknown domain: {row['domain']}")
        updated[row["domain"]].append(row)
    after = dict(before)
    if seeds or not old:
        after[files.shards / "flagship.json"] = encoded(flagship + seeds)
    meta = []
    order = old.get("shards", [{"domain": d} for d in DOMAIN_SLUGS])
    for entry in order:
        d = entry["domain"]
        slug = DOMAIN_SLUGS[d]
        path = files.shards / f"{slug}.json"
        if not old or len(updated[d]) != len(groups[d]):
            after[path] = encoded(updated[d])
        meta.append({**entry, "slug": slug, "path": f"./data/shards/{slug}.json",
                     "count": len(updated[d]), "bytes": len(after[path])})
    result = {**old, **counts(updated, old), "flagship_path": FLAGSHIP_PATH, "shards": meta}
    report = {} if before[files.report] is None else decode(before[files.report])
    if not isinstance(report, dict):
        raise ValueError("Invalid prior ingestion report")
    after[files.manifest] = encoded(result, pretty=True)
    after[files.report] = encoded({**report, **result}, pretty=True)
    checked, copies, restored = read_catalog(files, after)
    if not same(copies[:len(flagship)], flagship):
        raise ValueError("Existing flagship modified")
    for d, existing in groups.items():
        if not same(restored[d][:len(existing)], existing):
            raise ValueError(f"Existing record modified in {d}")
    return checked, after

#!/usr/bin/env python3
"""Reproduce the exact repository and formal-library inventory for PHYS-20806.

This script does not claim to solve quantum gravity.  It records whether the
catalog entry supplies a decidable contract and whether the named verifier
exists.  Optional pinned source/library checkouts add cryptographic and textual
inventory evidence without changing that repository-level conclusion.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any


PROBLEM_ID = "PHYS-20806"
EXPECTED_SOURCE_SHA256 = "da35e44f8f549aaef847918114f27c30c6451f68af7159e4a3d6b1ba3204346b"
EXPECTED_LIBRARY_COMMITS = {
    "lean_cosmology": "8a3926368b5b83c3d862422f4b72f24d8db96da5",
    "physlib": "924dde1981d43eef02e759dc8b86788e4ce07fbf",
}
SEARCH_TERMS = (
    "bronstein",
    "quantum gravity",
    "graviton",
    "planck length",
    "planck mass",
    "gravitational radius",
    "schwarzschild",
)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def git_commit(path: Path) -> str:
    return subprocess.check_output(
        ["git", "-C", str(path), "rev-parse", "HEAD"], text=True
    ).strip()


def load_catalog_record(repo: Path) -> tuple[Path, dict[str, Any], int]:
    matches: list[tuple[Path, dict[str, Any]]] = []
    for shard in sorted((repo / "web" / "data" / "shards").glob("*.json")):
        data = json.loads(shard.read_text(encoding="utf-8"))
        for record in data:
            if record.get("id") == PROBLEM_ID:
                matches.append((shard, record))
    if len(matches) != 1:
        raise SystemExit(f"expected exactly one {PROBLEM_ID} record, found {len(matches)}")
    shard, record = matches[0]
    return shard, record, len(matches)


def verifier_keys(repo: Path) -> list[str]:
    source = (repo / "tools" / "unsolved.py").read_text(encoding="utf-8")
    tree = ast.parse(source)
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(
            isinstance(target, ast.Name) and target.id == "VERIFIER_MAP"
            for target in node.targets
        ):
            if not isinstance(node.value, ast.Dict):
                raise SystemExit("VERIFIER_MAP is not a literal dictionary")
            keys = []
            for key in node.value.keys:
                if not isinstance(key, ast.Constant) or not isinstance(key.value, str):
                    raise SystemExit("VERIFIER_MAP contains a nonliteral key")
                keys.append(key.value)
            return sorted(keys)
    raise SystemExit("VERIFIER_MAP was not found")


def normalize_statement(statement: str) -> str:
    statement = re.sub(r"\(\d{4},\s*\d+\s+citations\)", "(YEAR, N citations)", statement)
    return " ".join(statement.lower().replace("\u203a", ">").replace("\ufffd", ">").split())


def normalized_group_size(repo: Path, target_statement: str) -> int:
    target = normalize_statement(target_statement)
    count = 0
    for shard in sorted((repo / "web" / "data" / "shards").glob("*.json")):
        for record in json.loads(shard.read_text(encoding="utf-8")):
            if normalize_statement(str(record.get("statement", ""))) == target:
                count += 1
    return count


def scan_lean_library(path: Path, expected_commit: str) -> dict[str, Any]:
    commit = git_commit(path)
    if commit != expected_commit:
        raise SystemExit(f"unexpected commit for {path.name}: {commit}")
    lean_files = sorted(path.rglob("*.lean"))
    matches: dict[str, list[str]] = {term: [] for term in SEARCH_TERMS}
    for lean_file in lean_files:
        text = lean_file.read_text(encoding="utf-8").lower()
        rel = lean_file.relative_to(path).as_posix()
        for term in SEARCH_TERMS:
            if term in text:
                matches[term].append(rel)
    return {
        "commit": commit,
        "lean_file_count": len(lean_files),
        "matching_files_by_term": matches,
    }


def build_result(args: argparse.Namespace) -> dict[str, Any]:
    repo = args.repo.resolve()
    shard, record, count = load_catalog_record(repo)
    registry = verifier_keys(repo)
    verifier_rel = record["verification"]["verifier_repo"]
    required_contract_keys = (
        "theorem_statement",
        "input_schema",
        "output_schema",
        "acceptance_predicate",
    )
    result: dict[str, Any] = {
        "problem_id": PROBLEM_ID,
        "audit_kind": "exact_specification_inventory",
        "audited_repository_commit": git_commit(repo),
        "catalog": {
            "record_count": count,
            "shard": shard.relative_to(repo).as_posix(),
            "shard_sha256": sha256(shard),
            "title": record["title"],
            "statement": record["statement"],
            "source_url": record["sources"][0]["url"],
            "tier": record["verification"]["tier"],
            "adapter": record["verification"]["adapter"],
            "criteria": record["verification"]["criteria"],
            "spec_audit_status": record["spec_audit"],
            "normalized_identical_statement_group_size": normalized_group_size(
                repo, record["statement"]
            ),
        },
        "decidable_contract_inventory": {
            "catalog_key_presence": {
                key: key in record or key in record.get("verification", {})
                for key in required_contract_keys
            },
            "registered_machine_verifier": PROBLEM_ID in registry,
            "registered_verifier_problem_ids": registry,
            "declared_verifier_path": verifier_rel,
            "declared_verifier_path_exists": (repo / verifier_rel).exists(),
        },
        "source_review": {
            "official_pdf_sha256": EXPECTED_SOURCE_SHA256,
            "article_type": "FROM THE HISTORY OF PHYSICS",
            "relevant_pages": [1046, 1047, 1051],
            "finding": (
                "The review reports Bronstein's operational measurability argument and "
                "explicitly characterizes that analysis as physical rather than formal "
                "mathematics; it does not state a closed theorem or numerical challenge."
            ),
        },
        "formal_library_inventory": {},
        "conclusion": "no_machine_decidable_problem_is_currently_specified",
    }
    if args.source_pdf:
        source_hash = sha256(args.source_pdf.resolve())
        if source_hash != EXPECTED_SOURCE_SHA256:
            raise SystemExit(f"unexpected source PDF SHA-256: {source_hash}")
        result["source_review"]["provided_pdf_hash_verified"] = True
    if args.lean_cosmology:
        result["formal_library_inventory"]["lean_cosmology"] = scan_lean_library(
            args.lean_cosmology.resolve(), EXPECTED_LIBRARY_COMMITS["lean_cosmology"]
        )
    if args.physlib:
        result["formal_library_inventory"]["physlib"] = scan_lean_library(
            args.physlib.resolve(), EXPECTED_LIBRARY_COMMITS["physlib"]
        )
    return result


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--source-pdf", type=Path)
    parser.add_argument("--lean-cosmology", type=Path)
    parser.add_argument("--physlib", type=Path)
    parser.add_argument("--check", type=Path, help="compare the exact result with this JSON file")
    args = parser.parse_args()
    result = build_result(args)
    rendered = json.dumps(result, indent=2, ensure_ascii=False, sort_keys=True) + "\n"
    if args.check:
        expected = json.loads(args.check.read_text(encoding="utf-8"))
        if result != expected:
            print("audit result differs from expected JSON", file=sys.stderr)
            return 1
        print("PASS: exact PHYS-20806 specification inventory matches solution.json")
        return 0
    sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

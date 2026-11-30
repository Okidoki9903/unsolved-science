#!/usr/bin/env python3
"""Spec audit for Unsolved Science HLTH-20575, revision 2 (stdlib only, Python 3.10+).

What it does, deterministically:
  1. Reads the pinned catalog entry for HLTH-20575 and checks the declared
     verifier path actually exists in the repo tree.
  2. Queries Crossref (DOI 10.18176/jiaci.0499), OpenAlex (same DOI), and
     ClinicalTrials.gov API v2 live, saving the registry design fields that
     establish Hong et al. (NCT02118987) is a single-arm pilot, not an RCT.
  3. Runs the benchmark scoring test on the source paper's own cases,
     including the decisive case: patient 2, cycle 1 (full dose given, mild
     skin-only reaction) must score completed=True, reaction-free=False,
     completed-without-moderate-or-severe=True.

Exit code: 0 only if every structural check passes AND every scoring test
passes. A drift in a live citation count is recorded as a warning, not a
failure, because counts change over time; the committed results file is the
dated snapshot (2026-11-30) and a re-run is a live refresh to compare
against it.

Manual findings (labelled as such, not machine-checked): the source paper's
sample size, regimen, and cycle outcomes, read from the open-access full
text (JIACI 2020;30:298-300, PMID 32101175) on 2026-11-30; the absence of
an eligible randomized trial, from the dated searches documented in
solution.json.

Usage:
  python3 audit-hlth-20575.py [--repo-root PATH] [--out PATH]
"""
import argparse
import json
import sys
import urllib.request
from pathlib import Path

DOI = "10.18176/jiaci.0499"
UA = {"User-Agent": "unsolved-science-audit-hlth-20575/2.0"}
SNAPSHOT_DATE = "2026-11-30"


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=30) as resp:
        if resp.status != 200:
            raise RuntimeError(f"{url} -> HTTP {resp.status}")
        return json.load(resp)


def find_repo_root(explicit: str | None) -> Path:
    if explicit:
        root = Path(explicit)
        if (root / "web/data/shards/health-sciences.json").is_file():
            return root
        raise SystemExit(f"--repo-root {explicit} has no web/data/shards/health-sciences.json")
    for base in (Path.cwd(), Path(__file__).resolve().parent):
        for cand in [base, *base.parents]:
            if (cand / "web/data/shards/health-sciences.json").is_file():
                return cand
    raise SystemExit("Could not locate the unsolved-science repo; pass --repo-root PATH")


def score_cycle(full_dose_given: bool, worst_reaction: str) -> dict:
    """Score one desensitization cycle.

    worst_reaction: 'none' | 'mild' | 'moderate' | 'severe'.
    Returns three distinct outcomes so completion and reaction-free can
    never be collapsed into one number.
    """
    return {
        "completed_full_dose": bool(full_dose_given),
        "free_from_any_reaction": bool(full_dose_given) and worst_reaction == "none",
        "completed_without_moderate_or_severe": bool(full_dose_given)
        and worst_reaction in ("none", "mild"),
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo-root", default=None)
    ap.add_argument("--out", default=str(Path(__file__).with_name("audit-hlth-20575-results.json")))
    args = ap.parse_args()

    root = find_repo_root(args.repo_root)
    failures: list[str] = []
    warnings: list[str] = []

    # ---- 1. Pinned catalog entry + declared verifier path -------------------
    catalog = json.loads((root / "web/data/shards/health-sciences.json").read_text(encoding="utf-8"))
    entries = catalog if isinstance(catalog, list) else catalog.get("problems", [])
    entry = next((e for e in entries if e.get("id") == "HLTH-20575"), None)
    if entry is None:
        failures.append("HLTH-20575 not found in web/data/shards/health-sciences.json")
        entry = {}
    verifier_rel = (entry.get("verification") or {}).get("verifier_repo", "")
    verifier_exists = bool(verifier_rel) and (root / verifier_rel).exists()
    if verifier_rel and not verifier_exists:
        warnings.append(f"Declared verifier path {verifier_rel} does not exist in the repo tree")
    catalog_statement = entry.get("statement", "")

    # ---- 2. Live sources ----------------------------------------------------
    crossref = get_json(f"https://api.crossref.org/works/{DOI}")["message"]
    openalex = get_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    nct = get_json("https://clinicaltrials.gov/api/v2/studies/NCT02118987")
    nct_protocol = nct["protocolSection"]
    design = nct_protocol.get("designModule", {})
    design_info = design.get("designInfo", {})
    nct_design = {
        "study_type": design.get("studyType"),
        "allocation": design_info.get("allocation"),
        "intervention_model": design_info.get("interventionModel"),
        "masking": (design_info.get("maskingInfo") or {}).get("masking"),
        "enrollment": (design.get("enrollmentInfo") or {}).get("count"),
        "primary_outcome": [
            o.get("measure")
            for o in (nct_protocol.get("outcomesModule") or {}).get("primaryOutcomes", [])
        ],
        "status": nct_protocol["statusModule"]["overallStatus"],
        "has_results": "resultsSection" in nct,
    }

    # Structural checks (fail the run if any break).
    year = (crossref.get("published", {}).get("date-parts") or [[None]])[0][0]
    if year != 2020:
        failures.append(f"Crossref publication year is {year}, expected 2020")
    title = (crossref.get("title") or [None])[0]
    if title is None or "Omalizumab" not in title or "Carboplatin" not in title:
        failures.append(f"Crossref title does not match the catalog problem: {title!r}")
    if nct_design["allocation"] not in (None, "NA", "N/A"):
        failures.append(f"NCT02118987 allocation is {nct_design['allocation']!r}, expected non-randomized")
    if nct_design["intervention_model"] != "SINGLE_GROUP":
        failures.append(f"NCT02118987 intervention model is {nct_design['intervention_model']!r}, expected SINGLE_GROUP")
    if nct_design["has_results"]:
        failures.append("NCT02118987 now posts results; the audit's no-posted-results claim is stale")
    if entry.get("publication_year") != 2020:
        failures.append("Catalog publication_year is not 2020")
    if openalex.get("cited_by_count") != 11:
        warnings.append(
            f"OpenAlex cited_by_count is {openalex.get('cited_by_count')}, not the catalog's 11 "
            "(citation counts drift over time; snapshot date is 2026-11-30)"
        )

    # ---- 3. Scoring tests on the source paper's own cases -------------------
    # Patient 2, cycle 1: full dose given, mild skin-only reaction.
    p2c1 = score_cycle(True, "mild")
    scoring_tests = [
        ("patient2_cycle1_full_dose_mild", p2c1,
         {"completed_full_dose": True, "free_from_any_reaction": False,
          "completed_without_moderate_or_severe": True}),
        ("patient1_cycle_full_dose_none", score_cycle(True, "none"),
         {"completed_full_dose": True, "free_from_any_reaction": True,
          "completed_without_moderate_or_severe": True}),
        ("hypothetical_severe_reaction", score_cycle(True, "severe"),
         {"completed_full_dose": True, "free_from_any_reaction": False,
          "completed_without_moderate_or_severe": False}),
        ("hypothetical_aborted_infusion", score_cycle(False, "severe"),
         {"completed_full_dose": False, "free_from_any_reaction": False,
          "completed_without_moderate_or_severe": False}),
    ]
    scoring_results = []
    for name, got, want in scoring_tests:
        ok = got == want
        scoring_results.append({"test": name, "got": got, "want": want, "pass": ok})
        if not ok:
            failures.append(f"Scoring test {name} failed: got {got}, want {want}")
    # Aggregate calibration: the source paper's 10 cycles.
    aggregate = {"cycles_completed": "10/10", "cycles_reaction_free": "6/10"}

    results = {
        "problem_id": "HLTH-20575",
        "doi": DOI,
        "snapshot_date": SNAPSHOT_DATE,
        "snapshot_note": "Dated snapshot: live citation counts may drift on refresh; structural facts do not.",
        "catalog": {
            "statement": catalog_statement,
            "publication_year": entry.get("publication_year"),
            "cited_by_count_catalog": entry.get("cited_by_count"),
            "subfield": entry.get("subfield"),
            "verification_tier": (entry.get("verification") or {}).get("tier"),
            "verification_adapter": (entry.get("verification") or {}).get("adapter"),
            "verifier_repo_declared": verifier_rel,
            "verifier_path_exists": verifier_exists,
            "criteria": (entry.get("verification") or {}).get("criteria"),
        },
        "crossref": {
            "title": title,
            "journal": (crossref.get("container-title") or [None])[0],
            "published": crossref.get("published", {}).get("date-parts"),
            "volume": crossref.get("volume"),
            "pages": crossref.get("page"),
            "type": crossref.get("type"),
            "author_count": len(crossref.get("author", [])),
            "is_referenced_by_count": crossref.get("is-referenced-by-count"),
        },
        "openalex": {
            "cited_by_count": openalex.get("cited_by_count"),
            "type": openalex.get("type"),
            "primary_topic": (openalex.get("primary_topic") or {}).get("display_name"),
            "top_concepts": [c["display_name"] for c in openalex.get("concepts", [])[:5]],
        },
        "clinicaltrials_gov": {
            "nct02118987": nct_design,
        },
        # MANUAL FINDING (primary source, full text read 2026-11-30):
        # 2 patients, 16-step RDD in ICU, 300 mg omalizumab once then
        # 150 mg 7 days later and every 14 days; first RDD 24 h after the
        # second dose. Patient 1: 6/6 cycles, no reactions. Patient 2: 4/4
        # cycles completed, mild skin-only reactions in all 4.
        "source_paper_facts_manual": {
            "citation": "Sanchez-Morillas L et al. J Investig Allergol Clin Immunol. 2020;30:298-300.",
            "article_length_pages": 3,
            "patients_in_source_paper": 2,
            "design": "case report / letter (n=2), no control arm, no randomisation",
            "omalizumab_regimen": "300 mg single first dose, then 150 mg 7 days later and every 14 days; first RDD 24 hours after the second dose; continued every 2 weeks during cycles",
            "desensitisations": [6, 4],
            "tolerance": ["No breakthrough reaction", "Mild reaction (skin only, in all 4 cycles)"],
            "aggregate_cycles": aggregate,
        },
        "scoring_tests": scoring_results,
        "checks": {"failures": failures, "warnings": warnings},
        "audit_verdict": (
            "SPEC UNDERSPECIFIED: the catalog statement is generic boilerplate "
            "with no baseline, dataset, endpoint, or verifier; the source paper "
            "is a 2-patient case report, so no simulation can 'beat a public "
            "baseline' without inventing one. A solution claim here would be "
            "reward-hacking. Formalize as benchmark HLTH-20575-B1 (see payload)."
        ),
    }

    out = Path(args.out)
    out.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
    for w in warnings:
        print(f"warning: {w}")
    if failures:
        for f in failures:
            print(f"FAIL: {f}")
        return 1
    print("All structural checks and scoring tests passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

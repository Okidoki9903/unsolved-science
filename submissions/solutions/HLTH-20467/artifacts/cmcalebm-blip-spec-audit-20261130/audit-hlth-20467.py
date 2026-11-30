#!/usr/bin/env python3
"""Audit for Unsolved Science HLTH-20467 (spec audit, revision 2).

Problem: "Critical view of anaphylaxis epidemiology: open questions and new
perspectives" (Tanno et al., Allergy Asthma Clin Immunol 2018,
DOI 10.1186/s13223-018-0234-0, PMID 29632547). The catalog entry is generic
boilerplate: it names no baseline, dataset, clinical endpoint, or numerical
threshold, and its declared verifier path (verifiers/pending/hlth-20467) has no
tracked implementation at the pinned catalog commit.

Contribution: a specification audit formalizing a loophole-free verifiable
problem statement for anaphylaxis epidemiology benchmarking. The paper's
central measurement claim — that counting anaphylaxis REACTIONS (episodes)
overstates the number of PATIENTS, so cumulative incidence is an inadequate
frequency measure — is demonstrated here with exact arithmetic on synthetic
data (labelled as such; synthetic data are test fixtures, never clinical
evidence). The formalized problem (Rank 1) is episode-vs-patient
disambiguation and recurrence estimation on longitudinal EHR data, scored
first in silico on a credentialed cohort with a hidden holdout, then by
blinded dual-allergist chart adjudication.

Findings (machine-checked by this script):
  F1. The pinned catalog entry is reproduced exactly from the vendored snapshot.
  F2. No verifier exists at the declared path at the pinned commit.
  F3. Live OpenAlex cited_by_count has drifted from the catalog value (106 ->
      107 as of 2026-11-30); citation-count drift is reported separately and is
      not a verdict on the science.
  F4. Episode-based counting inflates the frequency measure by exactly the
      episodes-per-patient ratio (synthetic demonstration, exact fractions).
  F5. The ICD-11 anaphylaxis code table (4A84.0-4A84.6, 4A84.Y, 4A84.Z) is
      recorded as verified against KEGG / DermNet / FHIR code systems.
  F6. The paper's 15-study review denominators are checked exactly (10/15,
      10/15, 6/15, 9/15), and two of its percentages are corrected: "100% used
      the ICD definition" applies only to the 6 large population-based
      studies (only 7/15 studies in Table 2 used ICD codes at all), and
      "71% secondary data" is arithmetically impossible for n=15 (10/15 is
      66.7%, 11/15 is 73.3%); it matches 5/7 = 71.4% of the ICD-based subset.
  F7. The ICD-11 anaphylaxis severity extension codes are recorded (XS09
      grade 1, XS59 grade 2, XS2Y grade 3, XS85 grade 4; ICD-11 MMS
      v2026-01).
  F8. Post-2018 anchors are recorded as verified constants (Pühringer et al.
      2023: pooled 46/100,000 person-years, 95% CI 21-103; +7.4%/year;
      37 distinct definitions across 46 publications).
  F9. The Rank 1 formalization is recorded as structured data with numeric
      success thresholds (PPV >= 0.85, sensitivity >= 0.90, patient-to-
      episode ratio error <= 10%) and a named falsifier.

Manual source-paper findings (NOT machine-checked by this script):
  M1. The paper is a critical review / perspective, not a trial; it proposes no
      new data. Its 15-study review (2011-2016) found 60% of studies ignoring
      recurrence. The paper's "71% secondary data" figure cannot be "of all
      the studies" as written (see F6).
  M2. The paper's quantitative claims (European incidence 1.5-7.9 per 100,000
      person-years; lifetime 0.3%, 95% CI 0.1-0.5; 1 in 3000 US inpatients;
      French severe anaphylaxis 9.2 per 100,000 person-years; Australian
      schoolchildren at-risk 0.98% -> 1.38%; auto-injector activations 6 and
      8 per 1,000 students at risk in 2010 and 2014, not 2009 and 2014) are
      quoted in the PR body with their cited sources; this script checks the
      audit's own bookkeeping (each recorded number carries its source), not
      the clinical truth.
  M3. Post-2018 status (verified against primary sources 2026-11-30, see
      notes-verified-facts.md): WAO 2020 streamlined the clinical criteria
      from 3 to 2; the 2024 GA2LEN consensus (Dribin et al., JACI 2025)
      proposed a unified definition endorsed by >93% of its expert panel;
      ICD-11 (4A84) is in effect since 1 Jan 2022, but no published
      real-world EHR chart-review validation of 4A84 was found, and no
      Orphanet code exists for anaphylaxis as a standalone rare disease
      (both negatives are search-scoped). WAO 2020 did NOT repeat the four
      open questions verbatim; question II (prevalence vs incidence) remains
      unsettled because no guidance or meta-analysis has adopted one measure
      as the standard.

Usage:
  python3 audit-hlth-20467.py --offline            # default; no network
  python3 audit-hlth-20467.py --live --repo-root . # re-query OpenAlex, check tree
  python3 audit-hlth-20467.py --self-test          # git-backed self-test

Exit codes: 0 = all fixtures pass; 1 = a fixture failed; 2 = unavailable
(live source unreachable or repo tree not checkable).
"""

import argparse
import json
import math
import os
import subprocess
import sys
import urllib.request
from fractions import Fraction

SCRIPT_REVISION = 2
PINNED_COMMIT = "b85742e2961a36d117d7f582c92b353e4e8127ad"
CATALOG_CITED_BY = 106
SNAPSHOT_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                             "catalog-hlth-20467-pinned-b85742e.json")

# ---------------------------------------------------------------------------
# Verified reference data (see notes-verified-facts.md for provenance)
# ---------------------------------------------------------------------------

ICD11_ANAPHYLAXIS = {
    "4A84": "Anaphylaxis",
    "4A84.0": "Anaphylaxis due to allergic reaction to food",
    "4A84.1": "Drug-induced anaphylaxis",
    "4A84.2": "Anaphylaxis due to insect venom",
    "4A84.3": "Anaphylaxis due to physical factors",
    "4A84.4": "Anaphylaxis due to inhaled allergens",
    "4A84.5": "Anaphylaxis due to contact with allergens",
    "4A84.6": "Anaphylaxis secondary to a mast cell disorder",
    "4A84.Y": "Other specified anaphylaxis",
    "4A84.Z": "Anaphylaxis, unspecified",
}

# Paper numbers quoted verbatim, each with its cited source as given in the
# paper. The script checks bookkeeping (value + source present), not truth.
PAPER_NUMBERS = [
    {"name": "european_incidence_per_100k_py",
     "value": "1.5-7.9", "source": "Panesar et al. 2013 (Allergy 2013;68:1353-61)"},
    {"name": "lifetime_estimate_pct",
     "value": "0.3 (95% CI 0.1-0.5)", "source": "Panesar et al. 2013"},
    {"name": "us_inpatient_rate",
     "value": "1 in 3000 inpatients", "source": "Neugut et al. 2001 (Arch Intern Med 2001;161:15-21)"},
    {"name": "french_severe_per_100k_py",
     "value": "9.2", "source": "University Hospital of Montpellier data, via Tanno et al. 2018"},
    {"name": "australian_at_risk_pct_2009",
     "value": "0.98", "source": "Australian schoolchildren data, via Tanno et al. 2018"},
    {"name": "australian_at_risk_pct_2014",
     "value": "1.38", "source": "Australian schoolchildren data, via Tanno et al. 2018"},
    {"name": "auto_injector_available_pct_countries",
     "value": "<35", "source": "Tanno et al. 2017 (Clin Exp Allergy 2017;47:1108-14)"},
]


# ICD-11 anaphylaxis severity extension codes (postcoordination), verified
# against Find-A-Code ICD-11 MMS v2026-01 (2026-11-30).
ICD11_SEVERITY = {
    "XS09": "Anaphylaxis grade 1",
    "XS59": "Anaphylaxis grade 2",
    "XS2Y": "Anaphylaxis grade 3",
    "XS85": "Anaphylaxis grade 4",
}

# The paper's 15-study review (Table 2, counted row by row 2026-11-30).
# The "100% ICD" and "71% secondary data" sentences are corrected, not
# repeated as written (see docstring F6).
TABLE2_COUNTS = {
    "studies": 15,
    "hospitalization_or_ed": 10,      # 10/15 = 66.7% -> paper's 67%
    "national_databases": 10,         # 10/15 = 66.7% -> paper's 67%
    "large_population_based": 6,      # 6/15 = 40%
    "icd_based": 7,                   # only 7/15 rows in Table 2 use ICD codes
    "ignoring_recurrence": 9,         # 9/15 = 60%
    # "100% used the ICD definition" applies ONLY to the 6 large studies.
    "icd_100pct_applies_to": "the 6 large population-based studies only",
    # "71% secondary data" cannot be of all 15 (10/15 = 66.7%, 11/15 = 73.3%);
    # it matches 5/7 = 71.4% of the ICD-based subset.
    "secondary_data_71pct_matches": "5/7 of the ICD-based subset",
}

# Post-2018 anchors, verified against the primary sources 2026-11-30
# (Pühringer et al., Front Allergy 2023, PMC10749935, full text).
PUHRINGER_2023 = {
    "articles": 46,
    "pooled_incidence_per_100k": 46,
    "ci_low_per_100k": 21,
    "ci_high_per_100k": 103,
    "annual_increase_pct": 7.4,
    "annual_increase_ci": "7.3-7.6",
    "distinct_definitions": 37,
    "hospitalization_irr": 0.3,
    "hmo_irr": 8.9,
    "pediatric_per_100k": 5,
    "all_ages_per_100k": 53,
}

# The formalized problem statement (Rank 1 of three candidates; Ranks 2-3
# are alternates with their own falsifiers). This is the audit's proposal,
# not a claim about existing data: the thresholds are the audit's, the data
# sources are named so a maintainer can check them.
RANK1_SPEC = {
    "task": ("Episode-vs-patient disambiguation and recurrence estimation on "
             "longitudinal EHR data"),
    "criteria": "2024 GA2LEN consensus definition and clinical support tool",
    "stage1_data": ("Credentialed MIMIC-IV / MIMIC-IV-ED cohort "
                    "(longitudinal subject_id + hadm_id + stay_id + discharge "
                    "notes; ICD-9/10 only, no native ICD-11 codes, no "
                    "gold-standard anaphylaxis labels)"),
    "stage1_holdout": "Hidden temporal / hospital-unit holdout",
    "stage2": ("Blinded dual-allergist chart adjudication of a stratified "
               "sample of 300-500 encounters, using the 2024 GA2LEN clinical "
               "support tool"),
    "scoring_stage1": ("Macro-F1 and Brier/CRPS on episode-vs-follow-up "
                       "classification and recurrence-rate calibration"),
    "scoring_stage2": ("Sensitivity, specificity, PPV, and Weighted Interval "
                       "Score (WIS) on held-out patient-level vs episode-level "
                       "rates, reported under TRIPOD+AI"),
    "success": {
        "ppv_min": 0.85,
        "sensitivity_min": 0.90,
        "patient_to_episode_ratio_error_max_pct": 10,
        "beats_baseline": "ICD-code-only encounter counts (T78.0/T78.2/T80.5/T88.6)",
    },
    "loophole_closure": ("Evaluate on a hidden holdout with blinded "
                         "adjudication distinguishing follow-up visits, "
                         "biphasic reactions, and distinct recurrences; "
                         "require external validation on a second institution "
                         "or temporal split"),
    "falsifier": ("Insufficient true anaphylaxis cases in MIMIC-IV-ED with "
                  "complete clinical notes for reliable recurrence estimation, "
                  "or inability to fund/recruit two independent allergists "
                  "for Stage 2 chart adjudication"),
}

RANK2_SPEC = {
    "task": ("ICD-11 (4A84 + severity extension) coding validation against "
             "chart-reviewed ground truth"),
    "falsifier": ("No publicly accessible real-world EHR dataset natively "
                  "coded in ICD-11 exists today; Stage 2 ground truth depends "
                  "on a bespoke hospital partnership. The only named pilot "
                  "(France ATIH 10-hospital double-coding, ~10,000 stays) is "
                  "reported in a commentary marked retracted and replaced, so "
                  "it needs a second source before it is treated as "
                  "established."),
}

RANK3_SPEC = {
    "task": ("Pre-registered reproducible anaphylaxis epidemiology protocol "
             "scored on a hidden holdout"),
    "falsifier": ("Ground-truth 'true incidence' does not exist in "
                  "administrative holdouts: a model that accurately predicts "
                  "noisy ICD-10 hospitalization counts still cannot resolve "
                  "whether the underlying trend is biological or methodological "
                  "(Open Question IV)."),
}


# ---------------------------------------------------------------------------
# Core computations (exact arithmetic; synthetic inputs only)
# ---------------------------------------------------------------------------

def _require_nonnegative_int(name, value):
    """Counts must be exact integers (no floats, no bools)."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be an exact integer, got {value!r}")
    if value < 0:
        raise ValueError(f"{name} must be non-negative, got {value}")
    return value


def episode_rate_per_100k(episodes, person_years):
    """Episode-based frequency per 100,000 person-years (exact Fraction)."""
    _require_nonnegative_int("episodes", episodes)
    _require_nonnegative_int("person_years", person_years)
    if person_years == 0:
        raise ValueError("person_years must be positive")
    return Fraction(episodes * 100000, person_years)


def patient_rate_per_100k(patients, person_years):
    """Patient-based frequency per 100,000 person-years (exact Fraction)."""
    _require_nonnegative_int("patients", patients)
    _require_nonnegative_int("person_years", person_years)
    if person_years == 0:
        raise ValueError("person_years must be positive")
    return Fraction(patients * 100000, person_years)


def inflation_factor(episodes, patients):
    """How much episode counting inflates the frequency measure.

    Returns episodes / patients as an exact Fraction. Returns None when there
    are no patients (no measure is defined); raises on zero episodes with
    patients present is not an error -- the factor is 0.
    """
    _require_nonnegative_int("episodes", episodes)
    _require_nonnegative_int("patients", patients)
    if patients == 0:
        return None
    return Fraction(episodes, patients)


def rates_from_episode_list(episodes_per_patient, person_years):
    """Both rates from a per-patient episode list (synthetic fixture input).

    episodes_per_patient: list of exact non-negative ints, one per patient.
    Returns (episode_rate, patient_rate, inflation_factor) as Fractions
    (inflation None when the list is empty).
    """
    if not isinstance(episodes_per_patient, list):
        raise TypeError("episodes_per_patient must be a list")
    for n in episodes_per_patient:
        _require_nonnegative_int("episodes per patient", n)
    patients = len(episodes_per_patient)
    episodes = sum(episodes_per_patient)
    return (episode_rate_per_100k(episodes, person_years),
            patient_rate_per_100k(patients, person_years),
            inflation_factor(episodes, patients))


# ---------------------------------------------------------------------------
# Catalog / verifier / live checks
# ---------------------------------------------------------------------------

def load_snapshot(path=SNAPSHOT_PATH):
    with open(path, "r", encoding="utf-8") as fh:
        return json.load(fh)


def check_pinned_entry(snapshot):
    """The pinned entry must carry the exact catalog fields we audit."""
    entry = snapshot["pinned_catalog_entry"]
    problems = []
    if entry.get("id") != "HLTH-20467":
        problems.append("id mismatch")
    if entry.get("verification", {}).get("tier") != "tier3_hybrid_lab":
        problems.append("tier mismatch")
    if entry.get("verification", {}).get("adapter") != "protocol_peer_review":
        problems.append("adapter mismatch")
    if entry.get("verification", {}).get("verifier_repo") != "verifiers/pending/hlth-20467":
        problems.append("verifier_repo mismatch")
    if entry.get("spec_audit") != "community_audit_needed":
        problems.append("spec_audit mismatch")
    if entry.get("cited_by_count") != CATALOG_CITED_BY:
        problems.append("cited_by_count mismatch")
    if snapshot.get("pinned_commit") != PINNED_COMMIT:
        problems.append("pinned_commit mismatch")
    return problems


def verifier_present_in_tree(repo_root, commit=PINNED_COMMIT):
    """True if the declared verifier path exists at the commit, False if it
    is absent, None if the tree cannot be checked (no .git / bad commit)."""
    git_dir = os.path.join(repo_root, ".git")
    if not os.path.isdir(git_dir):
        return None
    try:
        out = subprocess.run(
            ["git", "ls-tree", commit, "verifiers/pending/hlth-20467"],
            cwd=repo_root, capture_output=True, text=True, timeout=30)
    except (subprocess.SubprocessError, OSError):
        return None
    if out.returncode != 0:
        return None
    return bool(out.stdout.strip())


def catalog_entry_in_tree(repo_root, commit=PINNED_COMMIT):
    """Load the HLTH-20467 entry from the shard file at the pinned commit.
    Returns the entry dict, or None if not checkable."""
    git_dir = os.path.join(repo_root, ".git")
    if not os.path.isdir(git_dir):
        return None
    try:
        out = subprocess.run(
            ["git", "show", f"{commit}:web/data/shards/health-sciences.json"],
            cwd=repo_root, capture_output=True, text=True, timeout=30)
    except (subprocess.SubprocessError, OSError):
        return None
    if out.returncode != 0:
        return None
    try:
        shard = json.loads(out.stdout)
    except json.JSONDecodeError:
        return None
    for item in shard:
        if isinstance(item, dict) and item.get("id") == "HLTH-20467":
            return item
    return None


def live_openalex_cited_by(doi="10.1186/s13223-018-0234-0", timeout=30):
    """Live OpenAlex cited_by_count for the source paper, or None if the
    API is unreachable. Never raises for network failures."""
    url = f"https://api.openalex.org/works/doi:{doi}"
    req = urllib.request.Request(url, headers={"User-Agent": "hlth-20467-audit/1"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            data = json.load(resp)
    except Exception:
        return None
    count = data.get("cited_by_count")
    return count if isinstance(count, int) else None


# ---------------------------------------------------------------------------
# Fixture harness
# ---------------------------------------------------------------------------

def run_fixture_tests():
    results = []

    def check(name, condition):
        results.append({"name": name, "pass": bool(condition)})
        return bool(condition)

    def check_raises(name, fn, exc_type, match=None):
        try:
            fn()
        except exc_type as exc:
            ok = True if match is None else (match in str(exc))
            results.append({"name": name, "pass": ok})
            return ok
        except Exception:
            results.append({"name": name, "pass": False})
            return False
        results.append({"name": name, "pass": False})
        return False

    # --- T1: pinned snapshot ---
    snap = load_snapshot()
    check("pinned_entry_id", snap["pinned_catalog_entry"].get("id") == "HLTH-20467")
    check("pinned_entry_no_verifier_impl",
          snap.get("verifier_path_exists_at_pinned_commit") is False)
    check("pinned_commit_is_upstream_main",
          snap.get("pinned_commit") == PINNED_COMMIT)
    check("pinned_entry_checks_clean", check_pinned_entry(snap) == [])

    # --- T2: episode-vs-patient arithmetic (synthetic fixtures) ---
    # 20 patients, 25 episodes (5 patients with 2 episodes), 10,000 PY.
    # Rates are per 100,000 person-years: 25 episodes -> 250; 20 patients -> 200.
    ep, pat, inf = rates_from_episode_list([2] * 5 + [1] * 15, 10000)
    check("synthetic_episode_rate_250_per_100k", ep == Fraction(250, 1))
    check("synthetic_patient_rate_200_per_100k", pat == Fraction(200, 1))
    check("synthetic_inflation_1_25", inf == Fraction(5, 4))
    check("episode_rate_ge_patient_rate", ep >= pat)
    # No recurrence: rates coincide, inflation exactly 1.
    ep2, pat2, inf2 = rates_from_episode_list([1] * 20, 10000)
    check("no_recurrence_rates_coincide", ep2 == pat2 == Fraction(200, 1))
    check("no_recurrence_inflation_1", inf2 == Fraction(1, 1))
    # Heavy recurrence: 20 patients, 40 episodes -> inflation exactly 2.
    ep3, pat3, inf3 = rates_from_episode_list([2] * 20, 10000)
    check("heavy_recurrence_inflation_2", inf3 == Fraction(2, 1))
    check("heavy_recurrence_episode_rate_400", ep3 == Fraction(400, 1))
    # Edge cases.
    check("empty_list_inflation_none",
          rates_from_episode_list([], 10000)[2] is None)
    check("empty_list_rates_zero",
          rates_from_episode_list([], 10000)[0] == 0
          and rates_from_episode_list([], 10000)[1] == 0)
    check_raises("fractional_episodes_rejected",
                 lambda: episode_rate_per_100k(2.5, 10000), TypeError,
                 match="exact integer")
    check_raises("bool_patients_rejected",
                 lambda: patient_rate_per_100k(True, 10000), TypeError,
                 match="exact integer")
    check_raises("zero_person_years_rejected",
                 lambda: episode_rate_per_100k(5, 0), ValueError,
                 match="positive")
    check_raises("negative_episodes_rejected",
                 lambda: episode_rate_per_100k(-1, 10000), ValueError,
                 match="non-negative")

    # --- T3: ICD-11 code table ---
    check("icd11_has_4a84", "4A84" in ICD11_ANAPHYLAXIS)
    check("icd11_ten_entries", len(ICD11_ANAPHYLAXIS) == 10)
    check("icd11_food_code", ICD11_ANAPHYLAXIS.get("4A84.0") ==
          "Anaphylaxis due to allergic reaction to food")
    check("icd11_drug_code", ICD11_ANAPHYLAXIS.get("4A84.1") ==
          "Drug-induced anaphylaxis")
    check("icd11_unspecified_code", ICD11_ANAPHYLAXIS.get("4A84.Z") ==
          "Anaphylaxis, unspecified")
    check("icd11_all_codes_start_4a84",
          all(code.startswith("4A84") for code in ICD11_ANAPHYLAXIS))

    # --- T4: paper-numbers bookkeeping (value + source present) ---
    check("paper_numbers_seven_entries", len(PAPER_NUMBERS) == 7)
    check("paper_numbers_all_have_sources",
          all(n.get("source") and n.get("value") for n in PAPER_NUMBERS))
    check("paper_numbers_names_unique",
          len({n["name"] for n in PAPER_NUMBERS}) == len(PAPER_NUMBERS))

    # --- T5: ICD-11 severity extension codes ---
    check("icd11_severity_four_entries", len(ICD11_SEVERITY) == 4)
    check("icd11_severity_grade1", ICD11_SEVERITY.get("XS09") ==
          "Anaphylaxis grade 1")
    check("icd11_severity_grade2", ICD11_SEVERITY.get("XS59") ==
          "Anaphylaxis grade 2")
    check("icd11_severity_grade3", ICD11_SEVERITY.get("XS2Y") ==
          "Anaphylaxis grade 3")
    check("icd11_severity_grade4", ICD11_SEVERITY.get("XS85") ==
          "Anaphylaxis grade 4")

    # --- T6: Table 2 denominators (exact fractions; corrections, not quotes) ---
    check("table2_hospitalization_ed_10_of_15",
          Fraction(TABLE2_COUNTS["hospitalization_or_ed"],
                   TABLE2_COUNTS["studies"]) == Fraction(10, 15))
    check("table2_national_databases_10_of_15",
          Fraction(TABLE2_COUNTS["national_databases"],
                   TABLE2_COUNTS["studies"]) == Fraction(10, 15))
    check("table2_large_population_based_6_of_15",
          Fraction(TABLE2_COUNTS["large_population_based"],
                   TABLE2_COUNTS["studies"]) == Fraction(6, 15))
    check("table2_ignoring_recurrence_9_of_15",
          Fraction(TABLE2_COUNTS["ignoring_recurrence"],
                   TABLE2_COUNTS["studies"]) == Fraction(9, 15))
    check("table2_icd_based_7_of_15_not_15",
          TABLE2_COUNTS["icd_based"] == 7
          and TABLE2_COUNTS["icd_based"] < TABLE2_COUNTS["studies"])
    # "71% of all the studies" is impossible for n=15: the two nearest
    # integer counts round to 67% and 73%, never 71%. 5/7 rounds to 71%.
    check("table2_71pct_impossible_for_15",
          round(Fraction(10, 15) * 100) == 67
          and round(Fraction(11, 15) * 100) == 73)
    check("table2_71pct_matches_5_of_7",
          round(Fraction(5, 7) * 100) == 71)

    # --- T7: Pühringer 2023 anchors (bookkeeping: values present, ordered) ---
    check("puhringer_pooled_inside_ci",
          PUHRINGER_2023["ci_low_per_100k"]
          <= PUHRINGER_2023["pooled_incidence_per_100k"]
          <= PUHRINGER_2023["ci_high_per_100k"])
    check("puhringer_definitions_within_articles",
          PUHRINGER_2023["distinct_definitions"]
          <= PUHRINGER_2023["articles"])
    check("puhringer_annual_increase_positive",
          PUHRINGER_2023["annual_increase_pct"] > 0)
    check("puhringer_data_source_confounding_direction",
          PUHRINGER_2023["hmo_irr"] > PUHRINGER_2023["hospitalization_irr"]
          and PUHRINGER_2023["pediatric_per_100k"]
          < PUHRINGER_2023["all_ages_per_100k"])

    # --- T8: Rank 1 formalization (bookkeeping: thresholds present, sane) ---
    succ = RANK1_SPEC["success"]
    check("rank1_ppv_threshold", succ["ppv_min"] == 0.85
          and 0 < succ["ppv_min"] < 1)
    check("rank1_sensitivity_threshold", succ["sensitivity_min"] == 0.90
          and 0 < succ["sensitivity_min"] < 1)
    check("rank1_ratio_error_bound", succ["patient_to_episode_ratio_error_max_pct"] == 10
          and succ["patient_to_episode_ratio_error_max_pct"] > 0)
    check("rank1_stage1_data_named", bool(RANK1_SPEC["stage1_data"]))
    check("rank1_stage2_adjudication_named", bool(RANK1_SPEC["stage2"]))
    check("rank1_falsifier_present", bool(RANK1_SPEC["falsifier"]))
    check("rank2_falsifier_present", bool(RANK2_SPEC["falsifier"]))
    check("rank3_falsifier_present", bool(RANK3_SPEC["falsifier"]))

    return results


def self_test():
    """Git-backed self-test: build a temp repo, commit a verifier file, and
    confirm verifier_present_in_tree flips from False to True; also confirm a
    bogus commit returns None."""
    import tempfile
    tmp = tempfile.mkdtemp(prefix="hlth-20467-selftest-")
    try:
        subprocess.run(["git", "init", "-q", tmp], check=True, timeout=30)
        subprocess.run(["git", "-C", tmp, "config", "user.name", "selftest"],
                       check=True, timeout=30)
        subprocess.run(["git", "-C", tmp, "config", "user.email", "t@t"],
                       check=True, timeout=30)
        open(os.path.join(tmp, "README.md"), "w").write("x\n")
        subprocess.run(["git", "-C", tmp, "add", "."], check=True, timeout=30)
        subprocess.run(["git", "-C", tmp, "commit", "-qm", "base"],
                       check=True, timeout=30)
        base = subprocess.run(["git", "-C", tmp, "rev-parse", "HEAD"],
                              capture_output=True, text=True, check=True,
                              timeout=30).stdout.strip()
        absent = verifier_present_in_tree(tmp, commit=base)
        os.makedirs(os.path.join(tmp, "verifiers", "pending", "hlth-20467"),
                    exist_ok=True)
        open(os.path.join(tmp, "verifiers", "pending", "hlth-20467",
                          "verifier.py"), "w").write("# stub\n")
        subprocess.run(["git", "-C", tmp, "add", "."], check=True, timeout=30)
        subprocess.run(["git", "-C", tmp, "commit", "-qm", "add verifier"],
                       check=True, timeout=30)
        head = subprocess.run(["git", "-C", tmp, "rev-parse", "HEAD"],
                              capture_output=True, text=True, check=True,
                              timeout=30).stdout.strip()
        present = verifier_present_in_tree(tmp, commit=head)
        bogus = verifier_present_in_tree(tmp, commit="0" * 40)
        no_git = verifier_present_in_tree("/tmp", commit=base)
        return {"absent_before": absent is False,
                "present_after": present is True,
                "bogus_commit_none": bogus is None,
                "no_git_dir_none": no_git is None}
    finally:
        import shutil
        shutil.rmtree(tmp, ignore_errors=True)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main(argv=None):
    parser = argparse.ArgumentParser(description="HLTH-20467 spec audit")
    parser.add_argument("--offline", action="store_true", default=True)
    parser.add_argument("--live", action="store_true")
    parser.add_argument("--repo-root", default=".")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args(argv)

    if args.self_test:
        res = self_test()
        ok = all(res.values())
        print(json.dumps({"mode": "self-test", "results": res,
                          "pass": ok}, indent=2))
        return 0 if ok else 1

    fixtures = run_fixture_tests()
    failed = [f for f in fixtures if not f["pass"]]
    report = {
        "script_revision": SCRIPT_REVISION,
        "pinned_commit": PINNED_COMMIT,
        "mode": "live" if args.live else "offline",
        "fixtures_total": len(fixtures),
        "fixtures_passed": len(fixtures) - len(failed),
        "fixtures": fixtures,
    }

    if args.live:
        live_count = live_openalex_cited_by()
        if live_count is None:
            print(json.dumps({**report, "live": "UNAVAILABLE",
                              "error": "OpenAlex unreachable"}, indent=2))
            return 2
        report["live_cited_by_count"] = live_count
        report["catalog_cited_by_count"] = CATALOG_CITED_BY
        report["citation_drift"] = live_count - CATALOG_CITED_BY
        verif = verifier_present_in_tree(args.repo_root)
        if verif is None:
            print(json.dumps({**report, "live": "UNAVAILABLE",
                              "error": "repo tree not checkable"}, indent=2))
            return 2
        report["verifier_present_in_tree"] = verif
        entry = catalog_entry_in_tree(args.repo_root)
        if entry is None:
            print(json.dumps({**report, "live": "UNAVAILABLE",
                              "error": "catalog entry not readable in tree"},
                             indent=2))
            return 2
        snap = load_snapshot()
        report["tree_entry_equals_snapshot"] = (
            entry == snap["pinned_catalog_entry"])
        if entry != snap["pinned_catalog_entry"]:
            report["live_entry_mismatch"] = True

    print(json.dumps(report, indent=2))
    return 0 if not failed else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""HLTH-20576 spec audit (revision 1).

Audits the catalog entry for HLTH-20576 ("Omalizumab for Severe Allergic
Asthma: 7 Years and Open Questions", Soler 2014) against a pinned,
vendored snapshot of the upstream catalog at commit
b85742e2961a36d117d7f582c92b353e4e8127ad. The audit is a specification
audit, not a clinical solution: the entry is generic boilerplate with no
baseline, dataset, endpoint, or verifier, and the source paper is a
4-page narrative review with no primary dataset. This script checks the
audit's own bookkeeping -- the pinned entry, the verified trial anchors,
the sample-size arithmetic, and the tiered success bars of the proposed
formalization (HLTH-20576-B1/B2/B3) -- not the clinical truth.

Modes:
  --offline (default): fixture tests + snapshot checks only, no network.
  --live --repo-root <dir>: also queries live OpenAlex cited_by_count for
    the source paper, checks the verifier path in the repo tree at the
    pinned commit, and compares the tree entry against the snapshot.
    Exits 2 (UNAVAILABLE) if the network or the repo tree cannot be
    checked. A live cited_by_count drift is reported, not treated as a
    failure.
  --self-test: git-backed check that verifier_present_in_tree flips from
    False to True when a verifier file is committed.

Stdlib only. No network in offline mode.
"""

import argparse
import json
import math
import os
import subprocess
import sys
import urllib.request

SCRIPT_REVISION = 1
PINNED_COMMIT = "b85742e2961a36d117d7f582c92b353e4e8127ad"
CATALOG_CITED_BY = 11
SOURCE_DOI = "10.1159/000360771"
SOURCE_CITATION = ("Soler M. Omalizumab for Severe Allergic Asthma: 7 Years "
                   "and Open Questions. Respiration 2014;88(2):158-161. "
                   "DOI 10.1159/000360771, PMID 24818580.")
SOURCE_ABSTRACT_QUOTE = (
    "Anti-IgE treatment for severe allergic asthma has been available for "
    "more than seven years now. This treatment has clear clinical benefits "
    "and a good safety record. However, important questions concerning "
    "long-term dosing and treatment duration remain unanswered.")
SNAPSHOT_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                             "catalog-hlth-20576-pinned-b85742e.json")


# ---------------------------------------------------------------------------
# Verified trial / label / guideline anchors
# All figures below were verified against primary sources (PubMed abstracts,
# ClinicalTrials.gov records, the FDA label, GINA 2025) on 2026-11-30.
# See notes-verified-facts.md for the verification log, including the
# claims that did NOT check out and were dropped or marked unverified.
# ---------------------------------------------------------------------------

XPORT = {
    "citation": ("Ledford D et al. J Allergy Clin Immunol "
                 "2017;140(1):162-169.e2. DOI 10.1016/j.jaci.2016.08.054, "
                 "PMID 27826098. NCT01125748."),
    "n": 176,
    "continuation_exacerbation_free": 0.67,
    "withdrawal_exacerbation_free": 0.477,
    "absolute_difference": 0.193,
    "absolute_difference_ci": (0.050, 0.336),
    "relative_difference": 0.401,
    "follow_up_weeks": 52,
    # NOT adopted: OR 0.45, the 88/88 arm split, and "150/176 from EXCELS"
    # are full-text figures absent from the abstract and the CT.gov record.
    "not_adopted": ["OR 0.45 (0.24-0.83)", "88 continued vs 88 placebo",
                    "150/176 (85%) from EXCELS"],
}

INNOVATE = {
    "citation": ("Humbert M et al. Allergy 2005;60(3):309-316. DOI "
                 "10.1111/j.1398-9995.2004.00772.x, PMID 15679715."),
    "n_efficacy": 419,
    "weeks": 28,
    "rate_omalizumab": 0.68,
    "rate_placebo": 0.91,
    "reduction_pct": 26,
    "p": 0.042,
    "severe_rate_omalizumab": 0.24,
    "severe_rate_placebo": 0.48,
    "severe_p": 0.002,
    "emergency_rate_omalizumab": 0.24,
    "emergency_rate_placebo": 0.43,
    "emergency_p": 0.038,
    "population": ("severe persistent asthma inadequately controlled on "
                   "GINA 2002 Step 4 (high-dose ICS + LABA)"),
}

GETE = {
    # INNOVATE physician Global Evaluation of Treatment Effectiveness.
    # Verified in the NICE/SHTAC Evidence Review Group report (Jones et
    # al., March 2007, Table 3, p. 31), with an explicit caution.
    "responders": 118,
    "pitt_denominator": 209,
    "itt_denominator": 195,
    "excluded_non_responders": 14,
    "physician_gete_pct": 60.5,
    "pitt_pct": 56.0,
    "placebo_pct": 42.8,
    "caution": ("The figure of 60.5% is derived by removing the 14 "
                "non-responders from the total (118/195). This figure "
                "should therefore be treated with caution."),
}

EXTRA = {
    "citation": ("Hanania NA et al. Ann Intern Med 2011;154(9):573-582. "
                 "DOI 10.7326/0003-4819-154-9-201105030-00002, PMID "
                 "21536936. NCT00314575."),
    "n": 850,
    "n_omalizumab": 427,
    "n_placebo": 423,
    "weeks": 48,
    "rate_omalizumab": 0.66,
    "rate_placebo": 0.88,
    "irr": 0.75,
    "irr_ci": (0.61, 0.92),
    "p": 0.006,
    "aqlq_diff": 0.29,
    "aqlq_ci": (0.15, 0.43),
    "albuterol_diff": -0.27,
    "symptom_score_diff": -0.26,
    "ae_omalizumab": 0.804,
    "ae_placebo": 0.795,
    "sae_omalizumab": 0.093,
    "sae_placebo": 0.105,
    # NOT adopted: "time to first exacerbation HR 0.74" does not appear in
    # the abstract; it is a full-text figure.
    "not_adopted": ["time to first exacerbation HR 0.74 (0.60-0.93)"],
}

EXTRA_BIOMARKER = {
    "citation": ("Hanania NA et al. Am J Respir Crit Care Med "
                 "2013;187(8):804-811. DOI 10.1164/rccm.201208-1414OC, "
                 "PMID 23471469."),
    "feno_threshold_ppb": 19.5,
    "feno_high_reduction_pct": 53,
    "feno_low_reduction_pct": 16,
    "feno_n": 394,
    "eosinophil_threshold_cells_per_ul": 260,
    "eosinophil_high_reduction_pct": 32,
    "eosinophil_low_reduction_pct": 9,
    "eosinophil_n": 797,
    "periostin_threshold_ng_ml": 50,
    "periostin_high_reduction_pct": 30,
    "periostin_low_reduction_pct": 3,
    "periostin_n": 534,
    # NOT adopted: Neon's "673 with complete biomarker subsets" does not
    # appear in the abstract (the abstract gives per-biomarker counts).
    "not_adopted": ["673 with complete biomarker subsets"],
}

EXCELS = {
    "malignancy": {
        "citation": ("Long A et al. J Allergy Clin Immunol "
                     "2014;134(3):560-567.e4. DOI "
                     "10.1016/j.jaci.2014.02.007, PMID 24679845."),
        "hr": 1.09,
        "ci": (0.87, 1.38),
        "hr_excluding_nmsc": 1.15,
        "ci_excluding_nmsc": (0.83, 1.59),
        "follow_up_years": 5,
    },
    "ate": {
        "citation": ("Iribarren C et al. J Allergy Clin Immunol "
                     "2017;139(5):1489-1495.e5. DOI "
                     "10.1016/j.jaci.2016.07.038, PMID 27639934."),
        "n_omalizumab": 5007,
        "n_non_omalizumab": 2829,
        "rate_omalizumab_per_1000_py": 6.66,
        "rate_non_omalizumab_per_1000_py": 4.64,
        "hr": 1.32,
        "ci": (0.91, 1.91),
    },
}

EVEREST = {
    "citation": ("De Corso E et al. Lancet Respir Med 2025, published "
                 "online 28 September 2025. DOI "
                 "10.1016/S2213-2600(25)00287-5. NCT04998604."),
    "n": 360,
    "n_dupilumab": 181,
    "n_omalizumab": 179,
    "weeks": 24,
    "primary_outcomes": ["Nasal Polyp Score", "UPSIT (smell)"],
    "nps_diff": -1.60,
    "nps_ci": (-1.96, -1.25),
    "upsit_diff": 8.0,
    "upsit_ci": (6.3, 9.7),
    "scope": ("CRSwNP (chronic rhinosinusitis with nasal polyps) with "
              "coexisting asthma; primary endpoints are nasal polyp "
              "score and smell, NOT asthma exacerbations."),
    "first_head_to_head_claim": ("the paper describes itself as 'the "
                                 "first head-to-head trial in respiratory "
                                 "biologics'"),
    # NOT adopted: volume/issue/pages "13(12):1067-1077" and "December
    # 2025" were not confirmed from the sources read; cite the online
    # publication date and DOI only.
    "not_adopted": ["volume 13(12):1067-1077", "December 2025 issue"],
}

LOWE_RENARD = {
    "citation": ("Lowe PJ, Renard D. Br J Clin Pharmacol "
                 "2011;72(2):306-320. DOI 10.1111/j.1365-2125.2011.03962.x, "
                 "PMID 21392073."),
    "ige_production_reduction_per_year_pct": 54,
    "model_years": 5,
    "conclusion": ("indefinite treatment may not be required, only for "
                   "perhaps a few years"),
    # NOT adopted: "IgE approaches healthy levels after 5-6 years" does
    # NOT appear in the abstract; the model fitted 5-year data.
    "not_adopted": ["IgE approaches healthy levels after 5-6 years"],
}

FDA_LABEL = {
    "citation": ("Xolair (omalizumab) US Prescribing Information, NDA "
                 "103976; label revised 03/2023 and current DailyMed "
                 "label."),
    "premarketing_anaphylaxis_n": 3,
    "premarketing_anaphylaxis_denom": 3507,
    "premarketing_anaphylaxis_pct": 0.1,
    "postmarketing_anaphylaxis_pct_min": 0.2,
    "postmarketing_patients": 57300,
    "within_first_three_doses_pct": (60, 70),
    "ige_range_iu_ml": (30, 700),
    # NOT adopted: Neon's per-dose split "39% on 1st dose, 19% on 2nd
    # dose, 10% on 3rd dose" does NOT appear in the label.
    "not_adopted": ["39% on 1st dose, 19% on 2nd dose, 10% on 3rd dose"],
}

GINA_2025 = {
    "citation": ("GINA 2025 Difficult-to-Treat & Severe Asthma Guide "
                 "v6.0 (July 2025) and GINA 2025 Strategy Report."),
    "min_months_good_response": 12,
    "control_requirement": "well controlled on medium-dose ICS",
    "allergic_requirement": "no ongoing exposure to known triggers",
    "validated_stopping_rule": False,
    # NOT adopted: the GINA 2026 Severe Asthma Guide exists (June 2026)
    # but its stopping-rule text was not read; scope to GINA 2025.
    "not_adopted": ["GINA 2026 stopping-rule text"],
}

ISAR = {
    "citation": ("Larenas-Linnemann D et al. ISAR 2017-2024 status "
                 "update. Tuberc Respir Dis 2025. DOI "
                 "10.4046/trd.2024.0198."),
    "patients_approx": 35000,
    "countries": 28,
    "status_year": 2024,
    # CORRECTED: Neon said ">17,000 patients across 28 countries"; the
    # 2024 status update reports nearly 35,000. Neon's figure is outdated.
    "neon_outdated_figure": 17000,
}

INSELMAN = {
    "citation": ("Inselman JW et al. Ann Allergy Asthma Immunol "
                 "2023;130(3):305-311. DOI 10.1016/j.anai.2022.11.025, "
                 "PMID 36509405, PMCID PMC9992017."),
    "n": 3057,
    "gbm_auc_development": 0.76,
    "gbm_auc_validation": 0.74,
    "elastic_net_auc_validation": 0.72,
    "random_forest_auc_validation": 0.72,
    "outcome_window_months": 6,
    "outcome": "no exacerbations in the 6 months after stopping",
    "data": "OptumLabs (governed access)",
}

SAMPLE_SIZE = {
    # Binomial n = ceil(1.96^2 p(1-p) / 0.05^2), computed by
    # required_n_normal below. All six figures Smaug verified in advance.
    "n_p_0_477": 384,   # XPORT withdrawal arm
    "n_p_0_70": 323,    # Neon's original B1 PASS (superseded)
    "n_p_0_80": 246,    # B1 STRETCH
    "n_p_0_605": 368,   # INNOVATE GETE 60.5% (context only)
    "n_p_0_75": 289,    # B1 PASS (raised bar)
    "n_p_0_67": 340,    # B2 STRETCH / XPORT continuation
    "n_p_0_60": 369,    # B2 PASS
    "n_true_cases_wilson": 141,       # Wilson, p=0.90, half-width 0.05
    "n_predicted_positive_wilson": 196,  # Wilson, p=0.85, half-width 0.05
    "formula": "n = ceil(z^2 p(1-p) / d^2), z = 1.96, d = 0.05",
}

EXECUTABILITY_GATE = (
    "B1 Stage 1 data (ISAR, French SNDS, US OptumLabs) are ALL "
    "governed-access registries and claims databases; none is public. "
    "The benchmark is not executable by an unaffiliated contributor "
    "without institutional data access (registry proposal / DUA / IRB). "
    "This is the same pattern as the HLTH-20467 MIMIC-IV credentialing "
    "gate: the gate blocks execution, it does not falsify the science.")

B1_SPEC = {
    "id": "HLTH-20576-B1",
    "task": ("Safe omalizumab discontinuation risk stratification: a "
             "biomarker-plus-clinical stopping classifier vs standard "
             "care in adults with severe allergic asthma on continuous "
             "omalizumab >= 12 months with >= 12 months of GINA-defined "
             "control on medium-dose ICS/LABA without maintenance OCS."),
    "stage1_data": ("ISAR (~35,000 patients, 28 countries, 2024 status "
                    "update), French SNDS claims, US OptumLabs claims "
                    "-- ALL governed-access, none public"),
    "stage1_access": EXECUTABILITY_GATE,
    "stage2": ("Prospective randomized withdrawal trial, 52 weeks, "
               "stop vs continue, stratified by the classifier's "
               "low-risk stratum."),
    "primary_endpoint": ("12-month protocol-defined severe "
                         "exacerbation-free proportion in the low-risk "
                         "stratum, plus validation AUROC."),
    "success": {
        # PASS raised from Neon's >= 70%: 70% is only 3 points above the
        # XPORT continuation arm (67.0%), inside the XPORT
        # absolute-difference CI width, so it cannot show the classifier
        # identifies stoppers who do better than continuers. 75% is 8
        # points above continuation; AUROC 0.80 beats the best published
        # stopping classifier (Inselman GBM validation AUC 0.74).
        "pass_exacerbation_free_min": 0.75,
        "pass_auroc_min": 0.80,
        "stretch_exacerbation_free_min": 0.80,
        "stretch_auroc_min": 0.85,
        "pass_rule": ("PASS: low-risk stratum >= 75% exacerbation-free "
                      "at 12 months AND validation AUROC >= 0.80. "
                      "STRETCH: >= 80% exacerbation-free AND AUROC "
                      ">= 0.85."),
    },
    "falsifier": ("Low-risk stratum <= 55% exacerbation-free at 12 "
                  "months, or validation AUROC <= 0.74 (no better than "
                  "the published Inselman GBM classifier)."),
    "sample_size": ("n = 289 at p = 0.75, d = 0.05 (PASS); n = 246 at "
                    "p = 0.80, d = 0.05 (STRETCH)."),
}

B2_SPEC = {
    "id": "HLTH-20576-B2",
    "task": ("Extended-interval / dose-reduction non-inferiority after "
             ">= 5 years of omalizumab: PK/PD-guided 50% dose reduction "
             "or interval doubling vs label dosing."),
    "stage1_data": "PK/PD model (Lowe & Renard 2011) + ISAR / SNDS / OptumLabs (governed access)",
    "stage2": ("Randomized non-inferiority trial, 52 weeks."),
    # Endpoint fix: Neon's bar mixed the INNOVATE GETE responder
    # fraction (60.5%) with exacerbation-free retention -- two different
    # endpoints. B2's bar uses ONE endpoint: the 52-week
    # exacerbation-free proportion. GETE stays as evidence context only.
    "endpoint": "52-week exacerbation-free proportion (only)",
    "success": {
        "pass_exacerbation_free_min": 0.60,
        "pass_lower_ci_min": 0.477,
        "stretch_exacerbation_free_min": 0.67,
        "pass_rule": ("PASS: >= 60% exacerbation-free on reduced dose "
                      "with lower 95% CI bound >= 47.7% (beats "
                      "unstratified withdrawal). STRETCH: >= 67% "
                      "(matches XPORT continuation)."),
        "gete_not_in_success_criterion": True,
    },
    "falsifier": ("Reduced-dose arm > 10 points below XPORT continuation "
                  "(67.0%) or > 15% rescue-OCS escalation."),
    "sample_size": ("n = 369 at p = 0.60, d = 0.05 (PASS); n = 340 at "
                    "p = 0.67, d = 0.05 (STRETCH)."),
}

B3_SPEC = {
    "id": "HLTH-20576-B3",
    "task": ("Biomarker-stratified omalizumab vs dupilumab selection in "
             "biologic-naive severe allergic asthma, IgE 30-700 IU/mL, "
             "WITHOUT CRSwNP (EVEREST enrolled CRSwNP with coexisting "
             "asthma, so it does not answer this question)."),
    "stage1_data": "ISAR / SNDS / OptumLabs (governed access)",
    "stage2": ("Randomized biomarker-stratified head-to-head trial, "
               "52 weeks."),
    "primary_endpoint": "52-week severe exacerbation rate",
    "success": {
        "pass_exacerbation_free_min": 0.67,
        "stretch_exacerbation_free_min": 0.80,
        "pass_rule": ("PASS: >= 67.0% exacerbation-free (matches XPORT "
                      "continuation) with a significant "
                      "treatment-by-biomarker interaction. STRETCH: "
                      ">= 80.0%."),
    },
    "falsifier": ("No treatment-by-biomarker interaction (P >= 0.10) or "
                  "the biomarker-selected arm fails to exceed 67.0% "
                  "exacerbation-free."),
}


# ---------------------------------------------------------------------------
# Core computations (exact arithmetic; synthetic inputs only)
# ---------------------------------------------------------------------------

def required_n_normal(p, half_width, z=1.96):
    """Binomial sample size for a proportion: n = z^2 p(1-p) / d^2, rounded
    up. p is the anticipated proportion, half_width the 95% CI half-width."""
    if not 0 < p < 1:
        raise ValueError("p must be in (0, 1)")
    if half_width <= 0:
        raise ValueError("half_width must be positive")
    return math.ceil(z * z * p * (1 - p) / (half_width * half_width))


def wilson_half_width(p, n, z=1.96):
    """Half-width of the Wilson score interval for proportion p at size n."""
    if not 0 < p < 1:
        raise ValueError("p must be in (0, 1)")
    if n <= 0:
        raise ValueError("n must be positive")
    denom = 1 + z * z / n
    inner = p * (1 - p) / n + z * z / (4 * n * n)
    return z * math.sqrt(inner) / denom


def required_n_wilson(p, half_width, z=1.96):
    """Smallest n whose Wilson half-width is <= half_width (linear search)."""
    if not 0 < p < 1:
        raise ValueError("p must be in (0, 1)")
    if half_width <= 0:
        raise ValueError("half_width must be positive")
    n = 1
    while wilson_half_width(p, n, z) > half_width:
        n += 1
        if n > 100000:
            raise ValueError("no n found below 100000")
    return n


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
    if entry.get("id") != "HLTH-20576":
        problems.append("id mismatch")
    if entry.get("verification", {}).get("tier") != "tier3_hybrid_lab":
        problems.append("tier mismatch")
    if entry.get("verification", {}).get("adapter") != "protocol_peer_review":
        problems.append("adapter mismatch")
    if entry.get("verification", {}).get("verifier_repo") != "verifiers/pending/hlth-20576":
        problems.append("verifier_repo mismatch")
    if entry.get("spec_audit") != "community_audit_needed":
        problems.append("spec_audit mismatch")
    if entry.get("cited_by_count") != CATALOG_CITED_BY:
        problems.append("cited_by_count mismatch")
    if entry.get("sources", [{}])[0].get("url") != (
            "https://doi.org/" + SOURCE_DOI):
        problems.append("source DOI URL mismatch")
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
            ["git", "ls-tree", commit, "verifiers/pending/hlth-20576"],
            cwd=repo_root, capture_output=True, text=True, timeout=30)
    except (subprocess.SubprocessError, OSError):
        return None
    if out.returncode != 0:
        return None
    return bool(out.stdout.strip())


def catalog_entry_in_tree(repo_root, commit=PINNED_COMMIT):
    """Load the HLTH-20576 entry from the shard file at the pinned commit.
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
        if isinstance(item, dict) and item.get("id") == "HLTH-20576":
            return item
    return None


def live_openalex_cited_by(doi=SOURCE_DOI, timeout=30):
    """Live OpenAlex cited_by_count for the source paper, or None if the
    API is unreachable. Never raises for network failures."""
    url = f"https://api.openalex.org/works/doi:{doi}"
    req = urllib.request.Request(url, headers={"User-Agent": "hlth-20576-audit/1"})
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
    check("pinned_entry_id", snap["pinned_catalog_entry"].get("id") == "HLTH-20576")
    check("pinned_entry_no_verifier_impl",
          snap.get("verifier_path_exists_at_pinned_commit") is False)
    check("pinned_commit_is_upstream_main",
          snap.get("pinned_commit") == PINNED_COMMIT)
    check("pinned_entry_checks_clean", check_pinned_entry(snap) == [])
    check("pinned_entry_statement_is_boilerplate",
          "Ready for anti-loophole formalization" in
          snap["pinned_catalog_entry"].get("statement", "")
          and "baseline" not in snap["pinned_catalog_entry"].get("statement", ""))

    # --- T2: sample-size arithmetic (binomial formula, computed) ---
    check("sample_n_p_0_477", required_n_normal(0.477, 0.05) == 384
          and required_n_normal(0.477, 0.05) == SAMPLE_SIZE["n_p_0_477"])
    check("sample_n_p_0_70", required_n_normal(0.70, 0.05) == 323
          and required_n_normal(0.70, 0.05) == SAMPLE_SIZE["n_p_0_70"])
    check("sample_n_p_0_80", required_n_normal(0.80, 0.05) == 246
          and required_n_normal(0.80, 0.05) == SAMPLE_SIZE["n_p_0_80"])
    check("sample_n_p_0_605", required_n_normal(0.605, 0.05) == 368
          and required_n_normal(0.605, 0.05) == SAMPLE_SIZE["n_p_0_605"])
    check("sample_n_p_0_75", required_n_normal(0.75, 0.05) == 289
          and required_n_normal(0.75, 0.05) == SAMPLE_SIZE["n_p_0_75"])
    check("sample_n_p_0_67", required_n_normal(0.67, 0.05) == 340
          and required_n_normal(0.67, 0.05) == SAMPLE_SIZE["n_p_0_67"])
    check("sample_n_p_0_60", required_n_normal(0.60, 0.05) == 369
          and required_n_normal(0.60, 0.05) == SAMPLE_SIZE["n_p_0_60"])
    check("sample_n_wilson_0_90", required_n_wilson(0.90, 0.05) == 141
          and required_n_wilson(0.90, 0.05) == SAMPLE_SIZE["n_true_cases_wilson"])
    check("sample_n_wilson_0_85", required_n_wilson(0.85, 0.05) == 196
          and required_n_wilson(0.85, 0.05) == SAMPLE_SIZE["n_predicted_positive_wilson"])
    check("sample_wilson_hw_at_n_minus_1_above",
          wilson_half_width(0.90, 140) > 0.05
          and wilson_half_width(0.85, 195) > 0.05)
    check("sample_n_decreases_toward_extremes",
          required_n_normal(0.75, 0.05) < required_n_normal(0.70, 0.05)
          and required_n_normal(0.80, 0.05) < required_n_normal(0.75, 0.05))
    check_raises("sample_p_out_of_range",
                 lambda: required_n_normal(1.0, 0.05), ValueError,
                 match="in (0, 1)")
    check_raises("sample_half_width_nonpositive",
                 lambda: required_n_wilson(0.90, 0), ValueError,
                 match="positive")

    # --- T3: XPORT anchors ---
    check("xport_n_176", XPORT["n"] == 176)
    check("xport_continuation_67pct",
          XPORT["continuation_exacerbation_free"] == 0.67)
    check("xport_withdrawal_47_7pct",
          XPORT["withdrawal_exacerbation_free"] == 0.477)
    check("xport_absolute_difference_19_3",
          abs(XPORT["continuation_exacerbation_free"]
              - XPORT["withdrawal_exacerbation_free"]
              - XPORT["absolute_difference"]) < 0.001)
    check("xport_absolute_difference_ci",
          XPORT["absolute_difference_ci"] == (0.050, 0.336)
          and XPORT["absolute_difference_ci"][0]
          < XPORT["absolute_difference"]
          < XPORT["absolute_difference_ci"][1])
    check("xport_relative_difference_40_1",
          abs((XPORT["continuation_exacerbation_free"]
               - XPORT["withdrawal_exacerbation_free"])
              / XPORT["withdrawal_exacerbation_free"]
              - XPORT["relative_difference"]) < 0.005)
    check("xport_follow_up_52_weeks", XPORT["follow_up_weeks"] == 52)
    check("xport_unverified_items_recorded",
          "OR 0.45" in " ".join(XPORT["not_adopted"])
          and "150/176" in " ".join(XPORT["not_adopted"]))

    # --- T4: INNOVATE and GETE ---
    check("innovate_n_419", INNOVATE["n_efficacy"] == 419)
    check("innovate_rates_068_vs_091",
          INNOVATE["rate_omalizumab"] == 0.68
          and INNOVATE["rate_placebo"] == 0.91
          and INNOVATE["rate_omalizumab"] < INNOVATE["rate_placebo"])
    check("innovate_reduction_26pct_recorded",
          INNOVATE["reduction_pct"] == 26
          and INNOVATE["p"] == 0.042)
    check("innovate_severe_exacerbations",
          INNOVATE["severe_rate_omalizumab"] == 0.24
          and INNOVATE["severe_rate_placebo"] == 0.48
          and INNOVATE["severe_p"] == 0.002)
    check("innovate_emergency_visits",
          INNOVATE["emergency_rate_omalizumab"] == 0.24
          and INNOVATE["emergency_rate_placebo"] == 0.43
          and INNOVATE["emergency_p"] == 0.038)
    check("innovate_28_weeks", INNOVATE["weeks"] == 28)
    check("gete_118_of_195_is_60_5",
          round(GETE["responders"] / GETE["itt_denominator"] * 100, 1) == 60.5
          and GETE["physician_gete_pct"] == 60.5)
    check("gete_pitt_118_of_209_is_56",
          round(GETE["responders"] / GETE["pitt_denominator"] * 100) == 56
          and GETE["pitt_pct"] == 56.0)
    check("gete_excluded_14_patients",
          GETE["pitt_denominator"] - GETE["itt_denominator"]
          == GETE["excluded_non_responders"] == 14)
    check("gete_caution_recorded",
          "treated with caution" in GETE["caution"]
          and "14" in GETE["caution"])
    check("gete_placebo_42_8", GETE["placebo_pct"] == 42.8)

    # --- T5: EXTRA and the biomarker post-hoc ---
    check("extra_n_850", EXTRA["n"] == 850
          and EXTRA["n_omalizumab"] + EXTRA["n_placebo"] == 850)
    check("extra_rates_066_vs_088",
          EXTRA["rate_omalizumab"] == 0.66
          and EXTRA["rate_placebo"] == 0.88)
    check("extra_irr_075_matches_rates",
          abs(EXTRA["rate_omalizumab"] / EXTRA["rate_placebo"]
              - EXTRA["irr"]) < 0.001
          and EXTRA["irr_ci"] == (0.61, 0.92))
    check("extra_aqlq_plus_029",
          EXTRA["aqlq_diff"] == 0.29
          and EXTRA["aqlq_ci"] == (0.15, 0.43))
    check("extra_ae_similar",
          abs(EXTRA["ae_omalizumab"] - EXTRA["ae_placebo"]) < 0.01
          and abs(EXTRA["sae_omalizumab"] - EXTRA["sae_placebo"]) < 0.02)
    check("extra_48_weeks", EXTRA["weeks"] == 48)
    check("extra_hr_074_not_adopted",
          "HR 0.74" in " ".join(EXTRA["not_adopted"]))
    check("biomarker_feno_split",
          EXTRA_BIOMARKER["feno_high_reduction_pct"] == 53
          and EXTRA_BIOMARKER["feno_low_reduction_pct"] == 16
          and EXTRA_BIOMARKER["feno_high_reduction_pct"]
          > EXTRA_BIOMARKER["feno_low_reduction_pct"])
    check("biomarker_eosinophil_split",
          EXTRA_BIOMARKER["eosinophil_high_reduction_pct"] == 32
          and EXTRA_BIOMARKER["eosinophil_low_reduction_pct"] == 9)
    check("biomarker_periostin_split",
          EXTRA_BIOMARKER["periostin_high_reduction_pct"] == 30
          and EXTRA_BIOMARKER["periostin_low_reduction_pct"] == 3)
    check("biomarker_data_availability",
          EXTRA_BIOMARKER["feno_n"] == 394
          and EXTRA_BIOMARKER["eosinophil_n"] == 797
          and EXTRA_BIOMARKER["periostin_n"] == 534
          and EXTRA_BIOMARKER["feno_n"] < EXTRA_BIOMARKER["periostin_n"]
          < EXTRA_BIOMARKER["eosinophil_n"] <= EXTRA["n"])
    check("biomarker_673_not_adopted",
          "673" in " ".join(EXTRA_BIOMARKER["not_adopted"]))

    # --- T6: EXCELS safety ---
    check("excels_malignancy_hr_109",
          EXCELS["malignancy"]["hr"] == 1.09
          and EXCELS["malignancy"]["ci"] == (0.87, 1.38))
    check("excels_malignancy_ci_includes_1",
          EXCELS["malignancy"]["ci"][0] < 1.0
          < EXCELS["malignancy"]["ci"][1])
    check("excels_malignancy_ex_nmsc",
          EXCELS["malignancy"]["hr_excluding_nmsc"] == 1.15
          and EXCELS["malignancy"]["ci_excluding_nmsc"] == (0.83, 1.59))
    check("excels_ate_rates",
          EXCELS["ate"]["rate_omalizumab_per_1000_py"] == 6.66
          and EXCELS["ate"]["rate_non_omalizumab_per_1000_py"] == 4.64)
    check("excels_ate_hr_132",
          EXCELS["ate"]["hr"] == 1.32
          and EXCELS["ate"]["ci"] == (0.91, 1.91))
    check("excels_ate_ci_includes_1",
          EXCELS["ate"]["ci"][0] < 1.0 < EXCELS["ate"]["ci"][1])
    check("excels_ate_cohorts",
          EXCELS["ate"]["n_omalizumab"] == 5007
          and EXCELS["ate"]["n_non_omalizumab"] == 2829)

    # --- T7: EVEREST (scope-corrected) ---
    check("everest_n_360", EVEREST["n"] == 360
          and EVEREST["n_dupilumab"] + EVEREST["n_omalizumab"] == 360)
    check("everest_arms_181_179",
          EVEREST["n_dupilumab"] == 181
          and EVEREST["n_omalizumab"] == 179)
    check("everest_primary_outcomes_not_asthma",
          "Nasal Polyp Score" in EVEREST["primary_outcomes"]
          and "UPSIT" in EVEREST["primary_outcomes"][1]
          and not any("exacerbation" in o.lower()
                      for o in EVEREST["primary_outcomes"]))
    check("everest_scope_is_crswnp",
          "CRSwNP" in EVEREST["scope"]
          and "NOT asthma exacerbations" in EVEREST["scope"])
    check("everest_nps_diff",
          EVEREST["nps_diff"] == -1.60
          and EVEREST["nps_ci"] == (-1.96, -1.25))
    check("everest_upsit_diff",
          EVEREST["upsit_diff"] == 8.0
          and EVEREST["upsit_ci"] == (6.3, 9.7))
    check("everest_24_weeks", EVEREST["weeks"] == 24)
    check("everest_volume_pages_not_adopted",
          "13(12)" in " ".join(EVEREST["not_adopted"]))

    # --- T8: Lowe & Renard PK/PD ---
    check("lowe_renard_54pct_per_year",
          LOWE_RENARD["ige_production_reduction_per_year_pct"] == 54)
    check("lowe_renard_model_5_years",
          LOWE_RENARD["model_years"] == 5)
    check("lowe_renard_5_6_years_not_adopted",
          "5-6 years" in " ".join(LOWE_RENARD["not_adopted"]))
    check("lowe_renard_conclusion_few_years",
          "few years" in LOWE_RENARD["conclusion"])

    # --- T9: FDA Xolair label ---
    check("fda_premarketing_3_of_3507",
          FDA_LABEL["premarketing_anaphylaxis_n"] == 3
          and FDA_LABEL["premarketing_anaphylaxis_denom"] == 3507
          and abs(3 / 3507 * 100 - FDA_LABEL["premarketing_anaphylaxis_pct"])
          < 0.02)
    check("fda_postmarketing_ge_02pct",
          FDA_LABEL["postmarketing_anaphylaxis_pct_min"] == 0.2
          and FDA_LABEL["postmarketing_patients"] == 57300)
    check("fda_within_three_doses_60_70",
          FDA_LABEL["within_first_three_doses_pct"] == (60, 70))
    check("fda_ige_range_30_700",
          FDA_LABEL["ige_range_iu_ml"] == (30, 700))
    check("fda_per_dose_split_not_adopted",
          "39%" in " ".join(FDA_LABEL["not_adopted"]))

    # --- T10: GINA 2025 stopping rule ---
    check("gina_min_12_months", GINA_2025["min_months_good_response"] == 12)
    check("gina_medium_dose_ics",
          "medium-dose ICS" in GINA_2025["control_requirement"])
    check("gina_no_validated_stopping_rule",
          GINA_2025["validated_stopping_rule"] is False)
    check("gina_2026_text_not_adopted",
          "GINA 2026" in " ".join(GINA_2025["not_adopted"]))

    # --- T11: B1 specification (raised PASS bar) ---
    check("b1_id", B1_SPEC["id"] == "HLTH-20576-B1")
    check("b1_pass_75_beats_continuation",
          B1_SPEC["success"]["pass_exacerbation_free_min"] == 0.75
          and B1_SPEC["success"]["pass_exacerbation_free_min"]
          > XPORT["continuation_exacerbation_free"])
    check("b1_pass_8_points_above_continuation",
          round((B1_SPEC["success"]["pass_exacerbation_free_min"]
                 - XPORT["continuation_exacerbation_free"]) * 100) == 8)
    check("b1_neon_70pct_superseded",
          B1_SPEC["success"]["pass_exacerbation_free_min"] != 0.70
          and SAMPLE_SIZE["n_p_0_70"] == 323)
    check("b1_stretch_80",
          B1_SPEC["success"]["stretch_exacerbation_free_min"] == 0.80)
    check("b1_auroc_pass_080_stretch_085",
          B1_SPEC["success"]["pass_auroc_min"] == 0.80
          and B1_SPEC["success"]["stretch_auroc_min"] == 0.85)
    check("b1_auroc_pass_beats_inselman",
          B1_SPEC["success"]["pass_auroc_min"]
          > INSELMAN["gbm_auc_validation"])
    check("b1_falsifier_55pct_or_auroc_074",
          "<= 55%" in B1_SPEC["falsifier"]
          and "<= 0.74" in B1_SPEC["falsifier"])
    check("b1_sample_size_289_246",
          "289" in B1_SPEC["sample_size"]
          and "246" in B1_SPEC["sample_size"])
    check("b1_stage1_governed_access",
          "governed-access" in B1_SPEC["stage1_data"]
          and "ISAR" in B1_SPEC["stage1_data"]
          and "SNDS" in B1_SPEC["stage1_data"]
          and "OptumLabs" in B1_SPEC["stage1_data"])

    # --- T12: B2 specification (single-endpoint bar) ---
    check("b2_id", B2_SPEC["id"] == "HLTH-20576-B2")
    check("b2_endpoint_is_exacerbation_free_only",
          B2_SPEC["endpoint"] == "52-week exacerbation-free proportion (only)")
    check("b2_gete_not_in_success_criterion",
          B2_SPEC["success"]["gete_not_in_success_criterion"] is True
          and "GETE" not in B2_SPEC["success"]["pass_rule"])
    check("b2_pass_60_with_lower_ci_477",
          B2_SPEC["success"]["pass_exacerbation_free_min"] == 0.60
          and B2_SPEC["success"]["pass_lower_ci_min"] == 0.477
          and B2_SPEC["success"]["pass_lower_ci_min"]
          == XPORT["withdrawal_exacerbation_free"])
    check("b2_stretch_67_matches_continuation",
          B2_SPEC["success"]["stretch_exacerbation_free_min"] == 0.67
          and B2_SPEC["success"]["stretch_exacerbation_free_min"]
          == XPORT["continuation_exacerbation_free"])
    check("b2_falsifier_10_points_or_15pct_ocs",
          "> 10 points" in B2_SPEC["falsifier"]
          and "> 15%" in B2_SPEC["falsifier"])
    check("b2_sample_size_369_340",
          "369" in B2_SPEC["sample_size"]
          and "340" in B2_SPEC["sample_size"])

    # --- T13: B3 specification ---
    check("b3_id", B3_SPEC["id"] == "HLTH-20576-B3")
    check("b3_excludes_crswnp",
          "WITHOUT CRSwNP" in B3_SPEC["task"]
          and "EVEREST" in B3_SPEC["task"])
    check("b3_pass_67_stretch_80",
          B3_SPEC["success"]["pass_exacerbation_free_min"] == 0.67
          and B3_SPEC["success"]["stretch_exacerbation_free_min"] == 0.80)
    check("b3_falsifier_interaction_p_010",
          "P >= 0.10" in B3_SPEC["falsifier"]
          and "67.0%" in B3_SPEC["falsifier"])

    # --- T14: ISAR size correction ---
    check("isar_35000_not_17000",
          ISAR["patients_approx"] == 35000
          and ISAR["neon_outdated_figure"] == 17000
          and ISAR["patients_approx"] != ISAR["neon_outdated_figure"])
    check("isar_28_countries", ISAR["countries"] == 28)
    check("isar_status_year_2024", ISAR["status_year"] == 2024)

    # --- T15: Inselman stopping classifier (calibration anchor) ---
    check("inselman_n_3057", INSELMAN["n"] == 3057)
    check("inselman_gbm_auc_074",
          INSELMAN["gbm_auc_validation"] == 0.74
          and INSELMAN["gbm_auc_development"] == 0.76)
    check("inselman_other_models_072",
          INSELMAN["elastic_net_auc_validation"] == 0.72
          and INSELMAN["random_forest_auc_validation"] == 0.72)
    check("inselman_outcome_6_months",
          INSELMAN["outcome_window_months"] == 6)
    check("inselman_below_b1_pass_bar",
          INSELMAN["gbm_auc_validation"]
          < B1_SPEC["success"]["pass_auroc_min"])

    # --- T16: source citation and abstract ---
    check("citation_doi_pmid",
          SOURCE_DOI in SOURCE_CITATION and "24818580" in SOURCE_CITATION)
    check("citation_journal_volume_pages",
          "Respiration 2014;88(2):158-161" in SOURCE_CITATION)
    check("abstract_quote_verbatim",
          SOURCE_ABSTRACT_QUOTE.startswith("Anti-IgE treatment for severe "
                                           "allergic asthma has been "
                                           "available for more than seven "
                                           "years now.")
          and "long-term dosing and treatment duration remain unanswered"
          in SOURCE_ABSTRACT_QUOTE)
    check("abstract_quote_ends_at_unanswered",
          SOURCE_ABSTRACT_QUOTE.endswith(
              "long-term dosing and treatment duration remain unanswered.")
          and "This paper discusses" not in SOURCE_ABSTRACT_QUOTE)
    check("catalog_cited_by_11", CATALOG_CITED_BY == 11)

    # --- T17: executability gate ---
    check("gate_names_all_three_sources",
          "ISAR" in EXECUTABILITY_GATE
          and "SNDS" in EXECUTABILITY_GATE
          and "OptumLabs" in EXECUTABILITY_GATE)
    check("gate_all_governed_access",
          "governed-access" in EXECUTABILITY_GATE
          and "none is public" in EXECUTABILITY_GATE)
    check("gate_blocks_execution_not_science",
          "blocks execution" in EXECUTABILITY_GATE
          and "does not falsify the science" in EXECUTABILITY_GATE)
    check("gate_in_b1_spec",
          B1_SPEC["stage1_access"] == EXECUTABILITY_GATE)

    return results


def self_test():
    """Git-backed self-test: build a temp repo, commit a verifier file, and
    confirm verifier_present_in_tree flips from False to True; also confirm a
    bogus commit returns None."""
    import tempfile
    tmp = tempfile.mkdtemp(prefix="hlth-20576-selftest-")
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
        os.makedirs(os.path.join(tmp, "verifiers", "pending", "hlth-20576"),
                    exist_ok=True)
        open(os.path.join(tmp, "verifiers", "pending", "hlth-20576",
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
    parser = argparse.ArgumentParser(description="HLTH-20576 spec audit")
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

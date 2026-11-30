#!/usr/bin/env python3
"""Audit for Unsolved Science HLTH-20467 (spec audit, revision 4).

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
  F10. The source-paper citation is corrected: Allergy Asthma Clin Immunol
      2018;14:12, not 14:7 (PubMed esummary for PMID 29632547 returns
      volume 14, pages 12; corrected 2026-11-30 in PR #1991 revision 2).
  F11. The published NLP baseline is recorded: Carrell et al. 2023 (Am J
      Epidemiol 2023;192:283-295, DOI 10.1093/aje/kwac182) achieved
      externally validated PPV 78% and sensitivity 56% (development 79% /
      66%) on 516 patients at two Northwest US institutions, 2015-2019.
      The B1 thresholds (PPV >= 0.85, sensitivity >= 0.90) are justified
      as beating that externally validated baseline, not as arbitrary
      numbers; submissions must beat both the ICD-code-only baseline and
      report against the Carrell baseline.
  F12. The Stage 2 sample size is justified by the binomial formula
      n = z^2 p(1-p) / d^2 (z = 1.96, d = 0.05): 139 true cases to
      estimate sensitivity 0.90, 196 predicted positives to estimate PPV
      0.85 (Wilson: 141 and 196). The sample must contain at least 150
      confirmed true cases and at least 200 predicted-positive cases; 300
      encounters is a floor, sized up until those minimums are met.
  F13. MIMIC-IV is a single-center dataset (Beth Israel Deaconess Medical
      Center, Boston); hospital-observed recurrence must not be equated
      with population-wide recurrence, and external validation on a second
      institution is a required Stage 2 element. Scientific falsifiers
      are separated from logistical feasibility gates, which block
      execution without falsifying the science.
  F14. The published ICD-code baseline is split into coded-conditional and
      all-ED figures: Carrell et al. 2023 sampled only ICD-coded visits
      (external PPV 78%, sensitivity 56% conditional on coded visits),
      while Hazlehurst, Carrell et al. 2024 (Am J Epidemiol 2024;193:1494-
      1496, DOI 10.1093/aje/kwae063) estimated all-ED ICD-10-CM sensitivity
      at 62% (95% CI 53-71) and PPV 66% (29/44 chart-reviewed coded events
      validated), with ~40 genuine uncoded events estimated in 100,634 ED
      encounters — so ~38% of true ED anaphylaxis events are uncoded.
      Williamson et al. 2026 (medRxiv preprint, DOI 10.64898/2026.06.09.
      26355005) extends this line to weakly-supervised NLP phenotyping
      (best AUC 0.931 at KPWA; PPV 0.52-0.77, sensitivity 0.78-1.00).
  F15. MIMIC-IV-ED note availability is split into Track 1A and Track 1B:
      MIMIC-IV-Note discharge summaries exist only for hospitalizations
      (keyed by hadm_id); 203,016 of 425,087 ED stays in MIMIC-IV-ED v2.2
      have a linked hospital admission, so ~222,071 treat-and-release
      stays have no discharge summary at all. Track 1A (admitted
      ED-to-inpatient, discharge summaries) carries admission-severity
      selection bias; Track 1B (treat-and-release) uses structured triage
      text, vitals, and Pyxis epinephrine dispensing only. Temporal
      holdouts use MIMIC-IV's 3-year anchor_year_group buckets, not exact
      calendar years (dates are shifted).
  F16. Stage 2 estimation must use inverse-probability weighting (IPW /
      Horvitz-Thompson) over explicit stratum quotas (ICD-coded vs uncoded
      high-risk candidates) with patient-clustered (subject_id) bootstrap
      95% CIs; unweighted metrics on a stratified sample are biased, and
      within-patient clustering inflates variance by DEFF = 1 + (mbar-1)
      * rho. Correction of rev 2: Carrell's ~65% confirmation rate holds
      only inside ICD-coded visits, so "300 encounters yield ~195
      confirmed cases" is wrong for the broader candidate pool; the
      minimums (150 true cases, 200 predicted positives) are met by
      sizing up per stratum, not by assuming a confirmation rate.
  F17. The ICD-only baseline covers both ICD-9-CM (995.0, 995.60-995.69,
      999.41, 999.42, 999.49 — verified against the CDC ICD-9-CM FY12
      tabular addenda) and ICD-10-CM (T78.0, T78.2, T80.5, T88.6),
      reported both raw and filtered to ICD-10-CM initial-encounter (A)
      7th-character codes, so submissions do not beat a strawman.
  F18. Stage 2 adjudication is blinded: the dual allergists must be
      blinded to both model outputs and billing ICD codes (preventing
      incorporation bias), with a third board-certified allergist
      adjudicating disagreements.
  F19. The scientific falsifier is tightened from "better than chance" to
      a clinical reliability floor: blinded dual-allergist inter-rater
      agreement below Cohen's kappa < 0.60 (or Gwet's AC1 < 0.65) on
      retrospective EHR charts using the 2024 GA2LEN clinical support
      tool, or episode-vs-follow-up linkage failing to beat the A-filtered
      ICD-9/10 baseline. The GA2LEN citation is completed: Dribin et al.,
      J Allergy Clin Immunol 2025;156(2):406-417.e6 (Crossref-verified).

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

SCRIPT_REVISION = 4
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

# Source-paper citation, corrected 2026-11-30 (PR #1991 revision 2):
# Allergy Asthma Clin Immunol 2018;14:12, NOT 14:7. PubMed esummary for
# PMID 29632547 returns volume 14, pages 12.
SOURCE_CITATION = (
    "Tanno LK et al. Critical view of anaphylaxis epidemiology: open "
    "questions and new perspectives. Allergy Asthma Clin Immunol. "
    "2018;14:12. DOI 10.1186/s13223-018-0234-0. PMID 29632547. "
    "PMCID PMC5883526."
)

# Published NLP+ML baseline for anaphylaxis identification (verified
# against the Oxford Academic article page 2026-11-30: abstract figures
# and DOI 10.1093/aje/kwac182 read directly from the page).
CARRELL_2023 = {
    "authors": "Carrell DS et al.",
    "title": ("Improving Methods of Identifying Anaphylaxis for Medical "
              "Product Safety Surveillance Using Natural Language Processing "
              "and Machine Learning"),
    "journal": "Am J Epidemiol",
    "year": 2023,
    "volume": 192,
    "issue": 2,
    "pages": "283-295",
    "doi": "10.1093/aje/kwac182",
    "n_patients": 516,
    "sites": ("2 integrated health-care institutions in the Northwest US "
              "(Kaiser Permanente Washington: development; Kaiser "
              "Permanente Northwest: external validation)"),
    "years": "2015-2019",
    "development_events": 239,
    "development_confirmed": 154,   # 154/239 = 64% met adjudication criteria
    "validation_events": 277,
    "validation_confirmed": 180,     # 180/277 = 65% met adjudication criteria
    "development_ppv": 0.79,
    "development_sensitivity": 0.66,
    "external_ppv": 0.78,
    "external_sensitivity": 0.56,
}

# All-ED ICD-code performance (verified against the Oxford Academic full
# text 2026-11-30: Am J Epidemiol 2024;193(10):1494-1496, DOI
# 10.1093/aje/kwae063, PMID 38751242). Setting: Kaiser Permanente Northwest
# ED encounters, 2018. A 10% random sample (9,995 of 99,904 eligible
# encounters, 9,272 patients) yielded 103 records for review and 6 validated
# uncoded events; 4 of the 6 would be missed by code-based algorithms (2
# would likely have been detected). Extrapolated: ~40 genuine uncoded events
# (95% CI 11-103) in 100,634 ED encounters; 100 coded encounters, 44
# chart-reviewed in the prior study, 29 validated (PPV 66%); estimated
# genuine coded events 66; sensitivity 66/(66+40) = 62% (95% CI 53-71).
HAZLEHURST_2024 = {
    "authors": "Hazlehurst B, Carrell DS et al.",
    "title": ("Finding uncoded anaphylaxis in electronic health records to "
              "estimate the sensitivity of International Classification of "
              "Diseases, Tenth Revision, Clinical Modification codes"),
    "journal": "Am J Epidemiol",
    "year": 2024,
    "volume": 193,
    "issue": 10,
    "pages": "1494-1496",
    "doi": "10.1093/aje/kwae063",
    "pmid": 38751242,
    "site": "Kaiser Permanente Northwest (KPNW), ED encounters 2018",
    "ed_encounters_total": 100634,
    "sample_encounters": 9995,
    "sample_patients": 9272,
    "reviewed": 103,
    "validated_uncoded": 6,
    "missed_by_codes": 4,
    "estimated_uncoded_total": 40,
    "estimated_uncoded_ci": "11-103",
    "coded_encounters": 100,
    "coded_reviewed": 44,
    "coded_validated": 29,
    "ppv": 0.66,
    "estimated_coded_genuine": 66,
    "sensitivity": 0.62,
    "sensitivity_ci": "53-71",
}

# Weakly-supervised NLP phenotyping preprint (verified via the medRxiv API
# and PubMed esummary 2026-11-30: abstract read in full from the API).
# Two systems (Kaiser Permanente Washington and Vanderbilt); best AUC 0.931
# for an NLP-based silver-label model at KPWA; PPV 0.52-0.77 and sensitivity
# 0.78-1.00 at the F1-maximizing threshold depending on model and site.
# Note: clinical text at KPWA was available only for outpatient encounters
# and secure messaging.
WILLIAMSON_2026 = {
    "authors": "Williamson BD et al.",
    "title": ("Identifying anaphylaxis using weakly-supervised prediction "
              "models and natural language processing"),
    "journal": "medRxiv (preprint)",
    "year": 2026,
    "doi": "10.64898/2026.06.09.26355005",
    "pmid": 42369512,
    "posted": "2026-06-17",
    "version": 1,
    "sites": ("Kaiser Permanente Washington (KPWA) and Vanderbilt "
              "University Medical Center (VUMC)"),
    "best_auc_kpwa": 0.931,
    "ppv_range": "0.52-0.77",
    "sensitivity_range": "0.78-1.00",
}

# MIMIC-IV-ED note availability (verified 2026-11-30). MIMIC-IV-Note's
# discharge table holds discharge summaries for hospitalizations only
# (MIMIC docs: "Discharge summaries for hospitalizations", keyed by
# hadm_id); treat-and-release ED stays have no discharge summary. ED stay
# counts (MIMIC-IV-ED v2.2, edstays = 425,087 rows, MIMIC docs): 203,016
# stays have a linked hospital admission (Brown CODIAC MIMIC-IV
# documentation; independently, a 2026 analysis of MIMIC-IV-ED v2.2
# reports the same count), so 425,087 - 203,016 = 222,071 stays have no
# linked admission. Note: the ED disposition field records 158,010 stays
# as ADMITTED, a different and narrower count than the hadm_id linkage;
# the linkage count is the operative one for discharge-summary
# availability. Temporal splits use anchor_year_group (3-year buckets in
# the patients table), not exact calendar years (dates are shifted).
MIMIC_ED_NOTES = {
    "ed_stays_total": 425087,
    "linked_hospital_admission": 203016,
    "no_linked_admission": 222071,
    "disposition_admitted": 158010,
    "note_source": ("MIMIC-IV-Note discharge table: discharge summaries for "
                    "hospitalizations only, keyed by hadm_id"),
    "track_1a": ("Admitted ED-to-inpatient stays with discharge summaries; "
                 "admission-severity selection bias must be reported"),
    "track_1b": ("Treat-and-release ED stays: structured triage chief "
                 "complaints, vitals, and Pyxis epinephrine dispensing only; "
                 "no free-text ED provider notes"),
    "temporal_holdout_unit": "anchor_year_group (3-year buckets)",
}

# ICD-9-CM anaphylaxis codes (verified against the CDC ICD-9-CM FY12
# tabular addenda and index, 2026-11-30): 995.0 anaphylactic reaction or
# shock; 995.60-995.69 anaphylactic reaction due to food (unspecified,
# peanuts, crustaceans, fruits/vegetables, tree nuts/seeds, fish, food
# additives, milk products, eggs, other specified food); 999.41 due to
# administration of blood/blood products, 999.42 due to vaccination,
# 999.49 due to other serum. 1 + 10 + 3 = 14 codes.
ICD9_ANAPHYLAXIS_CODES = [
    "995.0",
    "995.60", "995.61", "995.62", "995.63", "995.64",
    "995.65", "995.66", "995.67", "995.68", "995.69",
    "999.41", "999.42", "999.49",
]

# ICD-10-CM anaphylaxis codes (as in the rev 1/2 baseline).
ICD10_ANAPHYLAXIS_CODES = ["T78.0", "T78.2", "T80.5", "T88.6"]

# The ICD-only comparator: both code systems (MIMIC-IV spans the 2015
# ICD-9 to ICD-10 transition), reported both raw and filtered to ICD-10-CM
# initial-encounter (7th character "A") codes.
ICD_BASELINE = {
    "icd9_codes": ICD9_ANAPHYLAXIS_CODES,
    "icd10_codes": ICD10_ANAPHYLAXIS_CODES,
    "seventh_character_filter": "A (initial encounter)",
    "reported": "raw counts and A-filtered counts, both",
}

# Stage 2 adjudication protocol (blinding prevents incorporation bias).
ADJUDICATION = {
    "reviewers": "two board-certified allergists",
    "blinded_to": ["model outputs", "billing ICD codes"],
    "tie_breaker": "third board-certified allergist",
    "tool": "2024 GA2LEN clinical support tool",
    "kappa_threshold": 0.60,
    "gwet_ac1_threshold": 0.65,
    "kappa_rule": ("Cohen's kappa < 0.60 (or Gwet's AC1 < 0.65) on blinded "
                   "retrospective EHR charts falsifies the benchmark"),
}

# Stage 2 sample sizing (binomial formula
# n = z^2 p(1-p) / d^2, z = 1.96, d = 0.05; Wilson values computed by
# required_n_wilson below). The 300-encounter floor is sized up until the
# minimums are met; it is not a guarantee.
SAMPLE_SIZE = {
    "sensitivity_target": 0.90,
    "ppv_target": 0.85,
    "half_width": 0.05,
    "z": 1.96,
    "formula": "n = z^2 p(1-p) / d^2 (normal approximation to the binomial)",
    "n_true_cases_normal": 139,
    "n_predicted_positive_normal": 196,
    "n_true_cases_wilson": 141,
    "n_predicted_positive_wilson": 196,
    "min_confirmed_true_cases": 150,
    "min_predicted_positive_cases": 200,
    "stage2_encounters_floor": 300,
    "stage2_encounters_ceiling": 500,
    # Correction of rev 2 (2026-11-30, PR #1991 revision 3): Carrell's ~65%
    # confirmation rate (154/239 = 64% development, 180/277 = 65%
    # validation) applies ONLY inside ICD-coded visits. It does NOT apply
    # to the broader candidate pool (which adds uncoded allergic-reaction
    # and epinephrine visits, where the confirmation rate is unknown and
    # lower). Rev 2's "300 encounters yield ~195 confirmed cases" is
    # therefore wrong and is retracted here: the minimums are met by
    # explicit per-stratum quotas and sizing up, not by assuming a rate.
    "confirmation_rate": "154/239 = 64% (development), 180/277 = 65% (validation), Carrell et al. 2023",
    "confirmation_rate_scope": ("Carrell's ~65% confirmation rate applies "
                                "ONLY inside ICD-coded visits, not to the "
                                "broader candidate pool; rev 2's '300 "
                                "encounters yield ~195 confirmed cases' is "
                                "corrected and retracted"),
    "stratum_quotas_required": True,
    "estimators": ("IPW / Horvitz-Thompson with patient-clustered "
                   "(subject_id) bootstrap 95% CIs"),
    "deff_formula": "DEFF = 1 + (mbar - 1) * rho",
}

# The formalized problem statement (Rank 1 of three candidates; Ranks 2-3
# are alternates with their own falsifiers). This is the audit's proposal,
# not a claim about existing data: the thresholds are the audit's, the data
# sources are named so a maintainer can check them.
RANK1_SPEC = {
    "task": ("Episode-vs-patient disambiguation and recurrence estimation on "
             "longitudinal EHR data, over both ICD-coded anaphylaxis "
             "encounters and uncoded high-risk candidates (allergic-reaction "
             "codes, epinephrine administration/orders, triage chief "
             "complaints, vitals, and clinical notes where available)"),
    "criteria": "2024 GA2LEN consensus definition and clinical support tool",
    "stage1_data": ("Credentialed MIMIC-IV / MIMIC-IV-ED / MIMIC-IV-Note "
                    "cohort (longitudinal subject_id + hadm_id + stay_id; "
                    "ICD-9/10 only, no native ICD-11 codes, no "
                    "gold-standard anaphylaxis labels), split into Track 1A "
                    "(admitted ED-to-inpatient stays with MIMIC-IV-Note "
                    "discharge summaries; admission-severity selection bias "
                    "must be reported) and Track 1B (treat-and-release ED "
                    "stays: structured triage text, vitals, and Pyxis "
                    "epinephrine dispensing only; no free-text ED provider "
                    "notes). MIMIC-IV is a single-center dataset (Beth "
                    "Israel Deaconess Medical Center, Boston)"),
    "tracks": {
        "1A": MIMIC_ED_NOTES["track_1a"],
        "1B": MIMIC_ED_NOTES["track_1b"],
    },
    "single_center_limitation": ("MIMIC-IV is a single-center dataset "
                                 "(Beth Israel Deaconess Medical Center, "
                                 "Boston). Hospital-observed recurrence must "
                                 "NOT be equated with population-wide "
                                 "recurrence; external validation on a second "
                                 "institution is a required Stage 2 element, "
                                 "not optional"),
    "stage1_holdout": ("Split by anchor_year_group (3-year buckets, e.g. "
                       "train 2011-2016, hold out 2017-2019) and hospital "
                       "unit, grouped strictly by subject_id (zero patient "
                       "leakage)"),
    "stage2": ("Blinded dual-allergist chart adjudication of a stratified "
               "sample of 300-500 encounters (floor 300; explicit stratum "
               "quotas for ICD-coded vs uncoded high-risk candidates, sized "
               "up per stratum until at least 150 confirmed true cases and "
               "at least 200 predicted-positive cases are in hand), using "
               "the 2024 GA2LEN clinical support tool. Reviewers are "
               "blinded to model outputs and billing ICD codes; a third "
               "board-certified allergist resolves disagreements"),
    "estimation": ("IPW / Horvitz-Thompson estimators over the sampling "
                   "strata with patient-clustered (subject_id) bootstrap "
                   "95% CIs; unweighted metrics on a stratified sample are "
                   "biased. Within-patient clustering inflates variance by "
                   "DEFF = 1 + (mbar - 1) * rho"),
    "scoring_stage1": ("Macro-F1 and Brier/CRPS on episode-vs-follow-up "
                       "classification and recurrence-rate calibration, "
                       "stratified by Track 1A and Track 1B"),
    "scoring_stage2": ("IPW-adjusted sensitivity, specificity, PPV, and "
                       "Weighted Interval Score (WIS) with patient-clustered "
                       "bootstrap 95% CIs on held-out patient-level vs "
                       "episode-level rates, reported under TRIPOD+AI. Both "
                       "overall (coded + uncoded) and ICD-coded-conditional "
                       "metrics must be reported"),
    "success": {
        "ppv_min": 0.85,
        "sensitivity_min": 0.90,
        "patient_to_episode_ratio_error_max_pct": 10,
        "beats_baseline": ("ICD-9/10 baseline (ICD-9-CM 995.0, "
                           "995.60-995.69, 999.41, 999.42, 999.49; ICD-10-CM "
                           "T78.0/T78.2/T80.5/T88.6), reported raw and "
                           "filtered to ICD-10-CM initial-encounter (A) codes"),
        "beats_a_filtered_baseline": ("The A-filtered ICD-9/10 baseline: "
                                      "the lower 95% cluster-bootstrap CI "
                                      "bounds of the IPW point estimates must "
                                      "strictly exceed it"),
        "beats_nlp_baseline": ("Carrell et al. 2023 NLP+ML (external PPV "
                               "0.78, sensitivity 0.56, conditional on "
                               "ICD-coded visits); the B1 thresholds are set "
                               "above the best published externally "
                               "validated NLP baseline, not arbitrarily"),
        "report_against": ("Direct head-to-head metrics against Carrell et "
                           "al. 2023 (ICD-coded conditional external PPV "
                           "78% / sensitivity 56%) and Hazlehurst et al. "
                           "2024 (all-ED ICD-10-CM sensitivity 62% / PPV "
                           "66%)"),
        "pass_rule": ("The IPW point estimate must achieve PPV >= 0.85, "
                      "sensitivity >= 0.90, and <= 10% relative error in the "
                      "patient-to-episode ratio, with lower 95% "
                      "cluster-bootstrap CI bounds strictly exceeding the "
                      "A-filtered ICD-9/10 baseline"),
    },
    "icd_baseline": ICD_BASELINE,
    "adjudication": ADJUDICATION,
    "loophole_closure": ("Evaluate on a hidden holdout with blinded "
                         "adjudication distinguishing follow-up visits, "
                         "biphasic reactions, and distinct recurrences; "
                         "require a mandatory uncoded-candidate stratum with "
                         "IPW scoring, blinded dual-allergist adjudication "
                         "with a third-reviewer tie-break, and external "
                         "validation on a second institution (a required "
                         "Stage 2 element, not optional) or a temporal "
                         "split. A pipeline that samples only ICD-coded "
                         "encounters (missing ~38% of true ED cases), "
                         "deduplicates by exact subject_id + a fixed-day "
                         "window without verifying whether a repeat visit is "
                         "a follow-up/prescription refill vs a new reaction, "
                         "or overfits to BIDMC templates does not pass"),
    "scientific_falsifiers": [
        ("Blinded dual-allergist inter-rater agreement below Cohen's kappa "
         "< 0.60 (or Gwet's AC1 < 0.65) on retrospective EHR charts using "
         "the 2024 GA2LEN clinical support tool, demonstrating the criteria "
         "cannot be reliably operationalized from routine EHR documentation"),
        ("Episode-vs-follow-up linkage fails to beat the A-filtered "
         "ICD-9/10 baseline on the Stage 2 hidden holdout"),
    ],
    "logistical_gates": [
        ("Insufficient true anaphylaxis cases in MIMIC-IV-ED with complete "
         "clinical notes for reliable recurrence estimation"),
        ("No two independent allergists available for Stage 2 chart "
         "adjudication (plus a third for tie-breaks)"),
        ("No external institution with full ED free-text notes available "
         "for Stage 2"),
    ],
    "logistical_note": ("Logistical gates block the benchmark's execution; "
                        "they do not falsify the science. Only the "
                        "scientific falsifiers can invalidate the benchmark."),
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


def ipw_total(strata):
    """Horvitz-Thompson total from stratified sampling.

    strata: list of dicts with exact integer population size N, sampled
    count n, and observed positives y in the stratum. Returns the estimated
    population total sum(N_h * y_h / n_h) as an exact Fraction. An
    unweighted (naive) total over the sampled records is biased when
    sampling fractions differ across strata; IPW corrects it.
    """
    total = Fraction(0, 1)
    for s in strata:
        N = _require_nonnegative_int("stratum N", s["N"])
        n = _require_nonnegative_int("stratum n", s["n"])
        y = _require_nonnegative_int("stratum y", s["y"])
        if n == 0:
            raise ValueError("stratum n must be positive")
        if y > n:
            raise ValueError("stratum y cannot exceed n")
        total += Fraction(N * y, n)
    return total


def design_effect(mean_cluster_size, rho):
    """Variance inflation from within-patient clustering:
    DEFF = 1 + (mbar - 1) * rho. mbar >= 1, rho in [0, 1]."""
    if mean_cluster_size < 1:
        raise ValueError("mean cluster size must be >= 1")
    if not 0 <= rho <= 1:
        raise ValueError("rho must be in [0, 1]")
    return 1 + (mean_cluster_size - 1) * rho


def effective_n(n, deff):
    """Cluster-adjusted effective sample size: n / DEFF."""
    if n <= 0:
        raise ValueError("n must be positive")
    if deff <= 0:
        raise ValueError("DEFF must be positive")
    return n / deff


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
    check("rank1_scientific_falsifiers_present",
          isinstance(RANK1_SPEC["scientific_falsifiers"], list)
          and len(RANK1_SPEC["scientific_falsifiers"]) >= 2)
    check("rank1_logistical_gates_present",
          isinstance(RANK1_SPEC["logistical_gates"], list)
          and len(RANK1_SPEC["logistical_gates"]) >= 2)
    check("rank1_logistical_note_present",
          "do not falsify" in RANK1_SPEC["logistical_note"])
    check("rank2_falsifier_present", bool(RANK2_SPEC["falsifier"]))
    check("rank3_falsifier_present", bool(RANK3_SPEC["falsifier"]))

    # --- T9: source-paper citation corrected (14:12, not 14:7) ---
    check("citation_is_14_12", "14:12" in SOURCE_CITATION)
    check("citation_not_14_7", "14:7" not in SOURCE_CITATION)
    check("citation_doi_pmid_present",
          "10.1186/s13223-018-0234-0" in SOURCE_CITATION
          and "29632547" in SOURCE_CITATION)

    # --- T10: Carrell et al. 2023 NLP baseline (bookkeeping + threshold anchor) ---
    check("carrell_doi", CARRELL_2023["doi"] == "10.1093/aje/kwac182")
    check("carrell_n_patients_516",
          CARRELL_2023["n_patients"] == 516
          and CARRELL_2023["development_events"]
          + CARRELL_2023["validation_events"] == 516)
    check("carrell_confirmation_rates",
          round(CARRELL_2023["development_confirmed"]
                / CARRELL_2023["development_events"] * 100) == 64
          and round(CARRELL_2023["validation_confirmed"]
                    / CARRELL_2023["validation_events"] * 100) == 65)
    check("carrell_external_ppv_sens",
          CARRELL_2023["external_ppv"] == 0.78
          and CARRELL_2023["external_sensitivity"] == 0.56)
    check("carrell_development_ppv_sens",
          CARRELL_2023["development_ppv"] == 0.79
          and CARRELL_2023["development_sensitivity"] == 0.66)
    check("carrell_external_below_development",
          CARRELL_2023["external_ppv"]
          <= CARRELL_2023["development_ppv"]
          and CARRELL_2023["external_sensitivity"]
          <= CARRELL_2023["development_sensitivity"])
    check("rank1_thresholds_beat_carrell",
          succ["ppv_min"] > CARRELL_2023["external_ppv"]
          and succ["sensitivity_min"]
          > CARRELL_2023["external_sensitivity"])
    check("rank1_nlp_baseline_recorded",
          "Carrell" in succ["beats_nlp_baseline"])

    # --- T11: Stage 2 sample-size arithmetic (binomial formula, computed) ---
    check("sample_n_true_cases_normal",
          required_n_normal(0.90, 0.05) == 139
          and required_n_normal(0.90, 0.05)
          == SAMPLE_SIZE["n_true_cases_normal"])
    check("sample_n_predicted_positive_normal",
          required_n_normal(0.85, 0.05) == 196
          and required_n_normal(0.85, 0.05)
          == SAMPLE_SIZE["n_predicted_positive_normal"])
    check("sample_n_true_cases_wilson",
          required_n_wilson(0.90, 0.05) == 141
          and required_n_wilson(0.90, 0.05)
          == SAMPLE_SIZE["n_true_cases_wilson"])
    check("sample_n_predicted_positive_wilson",
          required_n_wilson(0.85, 0.05) == 196
          and required_n_wilson(0.85, 0.05)
          == SAMPLE_SIZE["n_predicted_positive_wilson"])
    check("sample_wilson_hw_at_n_minus_1_above",
          wilson_half_width(0.90, 140) > 0.05
          and wilson_half_width(0.85, 195) > 0.05)
    check("sample_minimums_above_requirements",
          SAMPLE_SIZE["min_confirmed_true_cases"]
          > SAMPLE_SIZE["n_true_cases_wilson"]
          and SAMPLE_SIZE["min_predicted_positive_cases"]
          > SAMPLE_SIZE["n_predicted_positive_wilson"])
    check("sample_floor_below_ceiling",
          SAMPLE_SIZE["stage2_encounters_floor"]
          < SAMPLE_SIZE["stage2_encounters_ceiling"])
    # Rev 3 correction: Carrell's ~65% confirmation rate applies ONLY
    # inside ICD-coded visits. The rev 2 fixture asserting "300 encounters
    # at 65% cover the 150-case minimum" encoded a wrong assumption and is
    # removed; the minimums are met by per-stratum quotas and sizing up.
    check("sample_confirmation_rate_scope_corrected",
          "ONLY inside ICD-coded visits"
          in SAMPLE_SIZE["confirmation_rate_scope"]
          and "corrected and retracted"
          in SAMPLE_SIZE["confirmation_rate_scope"])
    check("sample_stratum_quotas_required",
          SAMPLE_SIZE["stratum_quotas_required"] is True)
    check("sample_estimators_ipw",
          "IPW" in SAMPLE_SIZE["estimators"]
          and "subject_id" in SAMPLE_SIZE["estimators"])
    check_raises("sample_p_out_of_range",
                 lambda: required_n_normal(1.0, 0.05), ValueError,
                 match="in (0, 1)")
    check_raises("sample_half_width_nonpositive",
                 lambda: required_n_wilson(0.90, 0), ValueError,
                 match="positive")

    # --- T12: single-center limitation ---
    check("single_center_limitation_present",
          "single-center" in RANK1_SPEC["single_center_limitation"])
    check("single_center_site_named",
          "Beth Israel Deaconess" in RANK1_SPEC["single_center_limitation"])
    check("single_center_no_population_equation",
          "must NOT be equated" in RANK1_SPEC["single_center_limitation"])
    check("single_center_external_required",
          "required Stage 2 element" in RANK1_SPEC["single_center_limitation"]
          and "required Stage 2 element" in RANK1_SPEC["loophole_closure"])

    # --- T13: falsifier split (scientific vs logistical) ---
    check("falsifiers_scientific_mention_notes",
          any("adjudication" in f or "operationalized" in f
              for f in RANK1_SPEC["scientific_falsifiers"]))
    check("falsifiers_scientific_mention_baseline",
          any("ICD-code-only" in f or "A-filtered" in f
              for f in RANK1_SPEC["scientific_falsifiers"]))
    check("gates_logistical_mention_cases",
          any("cases" in g for g in RANK1_SPEC["logistical_gates"]))
    check("gates_logistical_mention_allergists",
          any("allergists" in g for g in RANK1_SPEC["logistical_gates"]))

    # --- T14: Hazlehurst et al. 2024 all-ED ICD-code performance ---
    # 66 genuine coded events / (66 coded + 40 uncoded) = 62% sensitivity;
    # 29/44 chart-reviewed coded events validated = 66% PPV; 40/106 = 38%
    # of true ED events uncoded.
    check("hazlehurst_doi", HAZLEHURST_2024["doi"] == "10.1093/aje/kwae063")
    check("hazlehurst_pmid", HAZLEHURST_2024["pmid"] == 38751242)
    check("hazlehurst_citation", HAZLEHURST_2024["volume"] == 193
          and HAZLEHURST_2024["issue"] == 10
          and HAZLEHURST_2024["pages"] == "1494-1496")
    check("hazlehurst_sensitivity_62pct",
          Fraction(HAZLEHURST_2024["estimated_coded_genuine"],
                   HAZLEHURST_2024["estimated_coded_genuine"]
                   + HAZLEHURST_2024["estimated_uncoded_total"])
          == Fraction(66, 106)
          and round(66 / 106 * 100) == 62
          and HAZLEHURST_2024["sensitivity"] == 0.62)
    check("hazlehurst_sensitivity_ci",
          HAZLEHURST_2024["sensitivity_ci"] == "53-71")
    check("hazlehurst_ppv_66pct",
          Fraction(HAZLEHURST_2024["coded_validated"],
                   HAZLEHURST_2024["coded_reviewed"])
          == Fraction(29, 44)
          and round(29 / 44 * 100) == 66
          and HAZLEHURST_2024["ppv"] == 0.66)
    check("hazlehurst_uncoded_share_38pct",
          round(HAZLEHURST_2024["estimated_uncoded_total"]
                / (HAZLEHURST_2024["estimated_coded_genuine"]
                   + HAZLEHURST_2024["estimated_uncoded_total"]) * 100)
          == 38)
    check("hazlehurst_sample_10pct",
          HAZLEHURST_2024["sample_encounters"] == 9995
          and HAZLEHURST_2024["ed_encounters_total"] == 100634)
    check("hazlehurst_carrell_conditional_vs_all_ed",
          CARRELL_2023["external_sensitivity"]
          != HAZLEHURST_2024["sensitivity"]
          and "conditional" in RANK1_SPEC["success"]["beats_nlp_baseline"])
    check("williamson_2026_preprint",
          WILLIAMSON_2026["doi"] == "10.64898/2026.06.09.26355005"
          and WILLIAMSON_2026["pmid"] == 42369512
          and WILLIAMSON_2026["posted"] == "2026-06-17"
          and WILLIAMSON_2026["version"] == 1)
    check("williamson_2026_auc",
          WILLIAMSON_2026["best_auc_kpwa"] == 0.931)

    # --- T15: MIMIC-IV-ED note-availability split (Track 1A / 1B) ---
    check("mimic_ed_total_425087",
          MIMIC_ED_NOTES["ed_stays_total"] == 425087)
    check("mimic_ed_linked_plus_unlinked_is_total",
          MIMIC_ED_NOTES["linked_hospital_admission"]
          + MIMIC_ED_NOTES["no_linked_admission"]
          == MIMIC_ED_NOTES["ed_stays_total"])
    check("mimic_ed_linked_203016",
          MIMIC_ED_NOTES["linked_hospital_admission"] == 203016)
    check("mimic_ed_unlinked_majority",
          MIMIC_ED_NOTES["no_linked_admission"]
          > MIMIC_ED_NOTES["ed_stays_total"] // 2)
    check("mimic_ed_disposition_narrower_than_linkage",
          MIMIC_ED_NOTES["disposition_admitted"]
          < MIMIC_ED_NOTES["linked_hospital_admission"])
    check("mimic_ed_notes_hospitalizations_only",
          "hospitalizations only" in MIMIC_ED_NOTES["note_source"]
          and "hadm_id" in MIMIC_ED_NOTES["note_source"])
    check("tracks_1a_1b_recorded",
          "discharge summaries" in RANK1_SPEC["tracks"]["1A"]
          and "Pyxis" in RANK1_SPEC["tracks"]["1B"]
          and "no free-text ED provider notes"
          in RANK1_SPEC["tracks"]["1B"])
    check("holdout_anchor_year_group",
          "anchor_year_group" in RANK1_SPEC["stage1_holdout"]
          and "subject_id" in RANK1_SPEC["stage1_holdout"])

    # --- T16: IPW estimation and patient clustering ---
    # Two-stratum synthetic example: coded stratum N=1000, n=100, y=65;
    # uncoded stratum N=9000, n=100, y=5. HT total = 650 + 450 = 1100,
    # while the naive unweighted total (70) is far below it.
    check("ipw_total_two_strata",
          ipw_total([{"N": 1000, "n": 100, "y": 65},
                     {"N": 9000, "n": 100, "y": 5}])
          == Fraction(1100, 1))
    check("ipw_total_beats_naive",
          ipw_total([{"N": 1000, "n": 100, "y": 65},
                     {"N": 9000, "n": 100, "y": 5}])
          != 65 + 5)
    check("ipw_total_single_stratum",
          ipw_total([{"N": 500, "n": 50, "y": 10}]) == Fraction(100, 1))
    check_raises("ipw_y_exceeds_n",
                 lambda: ipw_total([{"N": 100, "n": 10, "y": 11}]),
                 ValueError, match="cannot exceed")
    check_raises("ipw_n_zero",
                 lambda: ipw_total([{"N": 100, "n": 0, "y": 0}]),
                 ValueError, match="positive")
    check("deff_no_clustering", design_effect(1, 0.5) == 1.0)
    check("deff_two_per_patient_rho_half",
          design_effect(2, 0.5) == 1.5)
    check("deff_five_per_patient_rho_quarter",
          design_effect(5, 0.25) == 2.0)
    check("effective_n_halved_at_deff_2",
          effective_n(300, 2.0) == 150.0)
    check_raises("deff_rho_out_of_range",
                 lambda: design_effect(2, 1.5), ValueError,
                 match="in [0, 1]")
    check("estimation_requires_ipw",
          "IPW" in RANK1_SPEC["estimation"]
          and "subject_id" in RANK1_SPEC["estimation"]
          and "DEFF" in RANK1_SPEC["estimation"])
    check("scoring_stage2_ipw_and_cluster_bootstrap",
          "IPW-adjusted" in RANK1_SPEC["scoring_stage2"]
          and "clustered bootstrap" in RANK1_SPEC["scoring_stage2"]
          and "coded-conditional" in RANK1_SPEC["scoring_stage2"])

    # --- T17: full ICD-9/10 baseline with 7th-character A filter ---
    check("icd9_fourteen_codes", len(ICD9_ANAPHYLAXIS_CODES) == 14)
    check("icd9_includes_995_0", "995.0" in ICD9_ANAPHYLAXIS_CODES)
    check("icd9_food_range_complete",
          all(f"995.{i}" in ICD9_ANAPHYLAXIS_CODES
              for i in ("60", "61", "62", "63", "64",
                        "65", "66", "67", "68", "69")))
    check("icd9_serum_codes",
          all(c in ICD9_ANAPHYLAXIS_CODES
              for c in ("999.41", "999.42", "999.49")))
    check("icd10_four_codes", ICD10_ANAPHYLAXIS_CODES ==
          ["T78.0", "T78.2", "T80.5", "T88.6"])
    check("icd_baseline_a_filter",
          ICD_BASELINE["seventh_character_filter"].startswith("A")
          and ICD_BASELINE["reported"]
          == "raw counts and A-filtered counts, both")
    check("icd_baseline_in_spec",
          RANK1_SPEC["icd_baseline"] is ICD_BASELINE
          and "995.0" in RANK1_SPEC["success"]["beats_baseline"])
    check("pass_rule_lower_ci_exceeds_a_filtered",
          "lower 95% cluster-bootstrap CI bounds strictly exceeding"
          in RANK1_SPEC["success"]["pass_rule"]
          and "A-filtered" in RANK1_SPEC["success"]["pass_rule"])
    check("report_against_both_baselines",
          "Carrell" in RANK1_SPEC["success"]["report_against"]
          and "Hazlehurst" in RANK1_SPEC["success"]["report_against"])

    # --- T18: blinded adjudication and the kappa falsifier ---
    check("adjudication_blinded_to_model_and_codes",
          ADJUDICATION["blinded_to"]
          == ["model outputs", "billing ICD codes"])
    check("adjudication_tie_breaker",
          ADJUDICATION["tie_breaker"] == "third board-certified allergist")
    check("kappa_threshold_060",
          ADJUDICATION["kappa_threshold"] == 0.60)
    check("gwet_ac1_threshold_065",
          ADJUDICATION["gwet_ac1_threshold"] == 0.65)
    check("falsifier_kappa_in_spec",
          any("kappa" in f and "< 0.60" in f
              for f in RANK1_SPEC["scientific_falsifiers"]))
    check("falsifier_gwet_in_spec",
          any("AC1 < 0.65" in f
              for f in RANK1_SPEC["scientific_falsifiers"]))
    check("falsifier_a_filtered_baseline_in_spec",
          any("A-filtered" in f
              for f in RANK1_SPEC["scientific_falsifiers"]))
    check("falsifier_no_better_than_chance_removed",
          not any("better than chance" in f
                  for f in RANK1_SPEC["scientific_falsifiers"]))
    check("adjudication_in_spec",
          RANK1_SPEC["adjudication"] is ADJUDICATION
          and "third" in RANK1_SPEC["stage2"])
    check("gates_include_external_notes_and_tie_breaker",
          any("free-text notes" in g
              for g in RANK1_SPEC["logistical_gates"])
          and any("tie-breaker" in g or "tie-breaks" in g
                  for g in RANK1_SPEC["logistical_gates"]))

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

#!/usr/bin/env python3
"""Audit for Unsolved Science HLTH-20467 (spec audit, revision 6).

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
  F9. The Rank 1 formalization is recorded as structured data with a
      tiered success bar (pass = beat Carrell et al. 2023's externally
      validated 78% PPV / 56% sensitivity and the A-filtered ICD-9/10
      baseline; stretch = PPV >= 0.85, sensitivity >= 0.90, patient-to-
      episode ratio error <= 10%) and a named falsifier.
  F10. The source-paper citation is corrected: Allergy Asthma Clin Immunol
      2018;14:12, not 14:7 (PubMed esummary for PMID 29632547 returns
      volume 14, pages 12; corrected 2026-11-30 in PR #1991 revision 2).
  F11. The published NLP baseline is recorded: Carrell et al. 2023 (Am J
      Epidemiol 2023;192:283-295, DOI 10.1093/aje/kwac182) achieved
      externally validated PPV 78% and sensitivity 56% (development 79% /
      66%) on 516 patients at two Northwest US institutions, 2015-2019.
      The B1 pass bar is to beat that externally validated baseline
      (PPV > 0.78, sensitivity > 0.56), with PPV >= 0.85 and sensitivity
      >= 0.90 as a stretch goal above the Williamson 2026 frontier;
      submissions must beat both the ICD-code-only baseline and report
      against the Carrell baseline.
  F12. The Stage 2 sample size is justified by the binomial formula
      n = z^2 p(1-p) / d^2 (z = 1.96, d = 0.05): 139 true cases to
      estimate sensitivity 0.90, 196 predicted positives to estimate PPV
      0.85 (Wilson: 141 and 196). The sample must contain at least 150
      confirmed true cases and at least 200 predicted-positive cases; 300
      patients is a floor, sized up until those minimums are met. The
      n values are computed at the stretch targets (0.90/0.85); the
      precision requirements for the tiered pass bar are re-computed when
      the bar is re-set after the coverage audit and pilot.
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
  F20. Stage 2 samples patients, not encounters: the sampling unit is the
      patient (subject_id cluster), with encounters nested within sampled
      patients, so longitudinal episode linkage is actually verifiable and
      within-patient clustering is handled by design (DEFF), not only by
      analysis.
  F21. Sensitivity is candidate-pool-conditional: the target population is
      the pre-registered candidate pool, and a mandatory residual stratum
      samples patients outside the pool at a low rate to estimate pool
      misses. This resolves the IPW positivity assumption — every true case
      in the target population has a nonzero inclusion probability — and
      the residual stratum exposes how many true cases the pool misses.
      The benchmark (not the submitter) fixes the pre-registered pool and
      defines the residual stratum, so a submitter cannot cherry-pick a
      narrow pool that flatters the pool-conditional figure. (Revision 6:
      the stratum is mandatory, not optional, and patient-level, not
      encounter-level — an optional stratum cannot bound pool misses.)
  F22. The patient-to-episode ratio criterion cannot pass vacuously: it is
      not evaluable when the holdout contains zero recurrences, and it
      requires at least 10 recurrent patients (patients with >= 2
      episodes) to be evaluable at all.
  F23. Stage 2 comparisons use paired patient-clustered bootstrap
      differences (submission vs baseline, resampled by subject_id), not
      independent-interval comparisons, so the comparison accounts for the
      same patients being scored by both systems.
  F24. The ICD-9 comparator adds pre-FY2012 999.4 ("Anaphylactic shock due
      to serum", inactive after the FY12 addenda of October 1, 2011, which
      added 999.41/999.42/999.49); the ICD-10 comparator uses explicit
      7th-character patterns (T78.0[0-9]X[A/D/S], T78.2XX[A/D/S],
      T80.5[1,2,9]X[A/D/S], T88.6XX[A/D/S]) with
      A = initial, D = subsequent, S = sequela. (Revision 6: exact patterns,
      not "xx" notation.)
  F25. Rank 2's scientific falsifier (no public ICD-11-native EHR dataset)
      is separated from its logistical gate (the France ATIH pilot needs a
      second source); anchor_year_group is a patient-entry cohort split
      (a patient-level field in the patients table, one row per
      subject_id); Stage 1 scores against silver labels (ICD codes, not
      adjudicated gold labels); the 0.85/0.90 targets are a stretch goal
      above the Williamson 2026 frontier (F1-optimal PPV 0.52-0.77,
      sensitivity 0.78-1.00 — no model reached 0.85 and 0.90 together),
      with the inter-rater ceiling stated qualitatively (no numeric kappa
      ceiling is asserted). (Revision 6: Rank 2's falsifier is replaced —
      see F27 — because "no public dataset exists" is a logistical gate,
      not a falsifier.)
  F26. Revision 5 aligns the success criterion to a tiered bar (pass =
      beat Carrell 78%/56% and the A-filtered ICD-9/10 baseline; stretch
      = 0.85/0.90), states that the benchmark fixes the candidate pool,
      and fixes four PR-body defects (a broken "Prior revisions below"
      pointer, a named outreach target in a public PR, the PR/script
      numbering, and repeated change lists across sections).
  F27. Revision 6 (Neon's review of rev 4, MINOR REVISION): corrects the
      rev 4 cluster-design arithmetic (DEFF applies to the total encounter
      count: 300 patients x 2 encounters = 600 encounters, so n_eff =
      600 / 1.5 = 400, not 200) and states the unit of analysis explicitly
      (PPV/sensitivity scored at the EPISODE level, 72-hour
      encounter-overlap matching, pi_i HT weights; encounter-level metrics
      also reported; the 150/200 minimums counted at the episode level);
      makes the residual stratum mandatory and patient-level; replaces the
      unpaired CI-bounds success test with the paired-difference test (95%
      patient-clustered bootstrap CI of the paired difference vs the
      A-filtered baseline strictly above 0 for PPV/sensitivity, strictly
      below 0 for ratio error); pins Stage 1 versions (MIMIC-IV v2.2 +
      MIMIC-IV-ED v2.2 2011-2019 + MIMIC-IV-Note v2.2; v3.x adds 2020-2022
      without matching ED coverage), trains 2008-2016 / holds out
      2017-2019, restricts unit stratification to Track 1A, and notes the
      Oct 1, 2015 ICD-9 to ICD-10 transition inside the training window;
      replaces Rank 2's falsifier with adjudicator agreement on 4A84
      subcodes/severity postcoordination below kappa < 0.60 or NLP failing
      to beat the WHO crosswalk (the no-public-dataset point and the ATIH
      pilot become logistical gates); states the ratio formula explicitly
      (R = N_patients / N_episodes); and records Hazlehurst 2024's 62% ED
      sensitivity as an upper bound (0 missed cases assumed outside the 103
      reviewed records).
  F28. Revision 7 (external review of the rev 6 PR body): corrects the
      ATIH pilot's PMC source from 'marked retracted and replaced' to a
      replacement commentary (PMC12208713, replacing retracted qxaf037);
      all other changes are PR-body presentation (summary/count fixes,
      the 1/24 example grounded in the Success criterion,
      verification-tier reclassification and deduplication, an AnaBench
      version-label alignment, an encounter-level n_eff clarification,
      a tightened positivity statement, and formatting fixes).
  F29. Revision 9 (2026-11-30): corrects the ATIH misattribution. The
      France ATIH pilot is a general PMSI MCO double-coding pilot (12
      mixed facilities — 4 CHU, 6 CH, 1 ESPIC, 1 EBL — across 8 regions,
      each committing 500-1,000 doubly coded stays; collection from
      September 15, 2025), not an anaphylaxis-specific pilot; Boussat et
      al.'s "10 major university hospitals, ~10,000 stays" were
      pre-selection estimates from the original December 2024 call. The
      pilot is dropped from Rank 2's logistical gate, which now states
      only that no public anaphylaxis-specific ICD-11 dataset exists.
      Primary sources: ATIH pilot page and call for applications (both
      read 2026-11-30).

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
import random
import subprocess
import sys
import urllib.request
from fractions import Fraction

SCRIPT_REVISION = 9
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
# The 62% is an UPPER BOUND: the denominator assumes 0 missed cases
# outside the 103 reviewed records (6 validated uncoded events found in
# the 10% sample, extrapolated to ~40); any unreviewed miss lowers the
# true sensitivity, so 62% cannot be exceeded on this design.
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
    "sensitivity_is_upper_bound": True,
    "sensitivity_upper_bound_note": ("62% is an upper bound: it assumes 0 "
                                     "missed cases outside the 103 reviewed "
                                     "records"),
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
    # Numeric frontier bounds (parsed from the abstract ranges above) for
    # target calibration: no model reached 0.85 PPV and 0.90 sensitivity
    # together at the F1-maximizing threshold.
    "ppv_low": 0.52,
    "ppv_high": 0.77,
    "sensitivity_low": 0.78,
    "sensitivity_high": 1.00,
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
    # anchor_year_group is a patient-level field in the patients table (one
    # row per subject_id: "information that is consistent for the lifetime
    # of a patient", MIMIC-IV patients-table docs). Splitting by it groups
    # PATIENTS by entry cohort — a patient-entry cohort split, not an
    # encounter-level temporal split.
    "anchor_year_group_patient_level": (
        "anchor_year_group is a patient-level field in the patients table "
        "(one row per subject_id); splitting by it groups patients by "
        "entry cohort, not encounters by calendar date"),
    # Stage 1 labels are silver labels: ICD codes used as labels, not
    # adjudicated gold-standard labels (MIMIC-IV has no gold-standard
    # GA2LEN chart-reviewed anaphylaxis labels).
    "stage1_labels": "silver labels (ICD codes as labels, not adjudicated gold labels)",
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

# Pre-FY2012 ICD-9-CM code (verified against the CDC ICD-9-CM FY12 tabular
# addenda, 2026-11-30): 999.4 "Anaphylactic shock due to serum" was the
# serum-reaction code before FY2012. The FY12 addenda (effective October 1,
# 2011) added 999.41 (blood/blood products), 999.42 (vaccination), and
# 999.49 (other serum) and made 999.4 inactive. MIMIC-IV (2008-2019) spans
# the change, so the comparator must include 999.4 for pre-Oct-2011
# encounters. 1 (pre-FY2012) + 14 (FY2012+) = 15 codes across the full
# MIMIC period.
ICD9_PRE_FY2012_CODES = ["999.4"]

# ICD-10-CM anaphylaxis codes (as in the rev 1/2 baseline).
ICD10_ANAPHYLAXIS_CODES = ["T78.0", "T78.2", "T80.5", "T88.6"]

# ICD-10-CM 7th-character patterns for the anaphylaxis families (verified
# 2026-11-30; exact patterns, not "xx" notation). T78.0 takes a 5th digit
# 0-9 plus placeholder X (T78.0[0-9]X); T78.2 and T88.6 take literal XX
# (T78.2XX, T88.6XX); T80.5 takes 5th digit 1, 2, or 9 plus X
# (T80.51 blood/blood products, T80.52 vaccination, T80.59 other serum).
# 7th character A = initial encounter, D = subsequent encounter,
# S = sequela. E.g. T80.51XA, T78.2XXA.
ICD10_SEVENTH_CHARACTER_STEMS = ["T78.0[0-9]X[A/D/S]", "T78.2XX[A/D/S]",
                                 "T80.5[1,2,9]X[A/D/S]", "T88.6XX[A/D/S]"]
ICD10_SEVENTH_CHARACTERS = {
    "A": "initial encounter",
    "D": "subsequent encounter",
    "S": "sequela",
}

# The ICD-only comparator: both code systems (MIMIC-IV spans the 2015
# ICD-9 to ICD-10 transition), reported both raw and filtered to ICD-10-CM
# initial-encounter (7th character "A") codes. The ICD-9 list covers the
# FY2012+ period; 999.4 covers the pre-FY2012 period.
ICD_BASELINE = {
    "icd9_codes": ICD9_ANAPHYLAXIS_CODES,
    "icd9_pre_fy2012_codes": ICD9_PRE_FY2012_CODES,
    "icd9_codes_all_periods":
        ICD9_PRE_FY2012_CODES + ICD9_ANAPHYLAXIS_CODES,
    "icd10_codes": ICD10_ANAPHYLAXIS_CODES,
    "icd10_seventh_character_stems": ICD10_SEVENTH_CHARACTER_STEMS,
    "seventh_characters": ICD10_SEVENTH_CHARACTERS,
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
    # Sizing is computed at the stretch targets (0.90 sensitivity, 0.85
    # PPV); the precision requirements for the tiered pass bar are
    # re-computed when the bar is re-set after the coverage audit/pilot.
    "stretch_sensitivity_target": 0.90,
    "stretch_ppv_target": 0.85,
    "half_width": 0.05,
    "z": 1.96,
    "formula": "n = z^2 p(1-p) / d^2 (normal approximation to the binomial)",
    "n_true_cases_normal": 139,
    "n_predicted_positive_normal": 196,
    "n_true_cases_wilson": 141,
    "n_predicted_positive_wilson": 196,
    "min_confirmed_true_cases": 150,
    "min_predicted_positive_cases": 200,
    # Revision 4 (2026-11-30, PR #1991 revision 4): the Stage 2 sample is
    # counted in PATIENTS, not encounters. The sampling unit is the patient
    # (subject_id cluster); encounters are nested within sampled patients.
    # The 300-500 figure therefore denotes patients; the encounter count
    # follows from the patients sampled. Revision 6 (2026-11-30, PR #1991
    # revision 6): the minimums (150 true cases, 200 predicted positives)
    # are counted at the EPISODE level, and PPV/sensitivity are scored at
    # the episode level (see scoring_unit below).
    "stage2_patients_floor": 300,
    "stage2_patients_ceiling": 500,
    # Unit of analysis (Revision 6): PPV and sensitivity are scored at the
    # EPISODE level — predicted vs adjudicated acute episodes matched by
    # encounter overlap within the 72-hour episode window — with
    # patient-level inclusion probabilities pi_i used in the
    # Horvitz-Thompson cluster estimator; encounter-level metrics are also
    # reported. Patient-level PPV/sensitivity cannot evaluate
    # episode-vs-follow-up linkage, so the episode level is the scored unit.
    "scoring_unit": ("episode level: PPV and sensitivity scored on acute "
                     "episodes matched by encounter overlap within the "
                     "72-hour episode window; patient-level inclusion "
                     "probabilities pi_i in the Horvitz-Thompson estimator; "
                     "encounter-level metrics also reported"),
    # Sensitivity is candidate-pool-conditional: the target population is
    # the pre-registered candidate pool. The residual stratum samples
    # PATIENTS outside the pool at a low rate to estimate pool misses;
    # without it, cases outside the pool would have inclusion probability
    # zero and the IPW positivity assumption would fail. Revision 5
    # (2026-11-30, PR #1991 revision 5): the benchmark — not the
    # submitter — fixes the pre-registered pool and defines the residual
    # stratum, so a submitter cannot cherry-pick a narrow pool. Revision 6:
    # the residual stratum is MANDATORY, not optional — a run omitting it
    # cannot bound pool misses — and it is sampled at the patient level,
    # consistent with Stage 2's patient-level cluster sampling.
    "sampling_unit": "patient (subject_id cluster); encounters nested within sampled patients",
    "candidate_pool": ("pre-registered before sampling and fixed by the "
                       "benchmark, not chosen by the submitter; sensitivity "
                       "is candidate-pool-conditional"),
    "residual_stratum": ("residual stratum: MANDATORY low-rate sample of "
                         "PATIENTS outside the candidate pool, defined by "
                         "the benchmark, estimating pool misses "
                         "(positivity); a run omitting it cannot bound pool "
                         "misses"),
    # The patient-to-episode ratio criterion is not evaluable below this
    # many recurrent patients (patients with >= 2 episodes); with zero
    # recurrences it cannot pass vacuously.
    "ratio_metric_min_recurrent_patients": 10,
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
    "stage1_data": ("Credentialed MIMIC-IV v2.2 / MIMIC-IV-ED v2.2 "
                    "(2011-2019) / MIMIC-IV-Note v2.2 cohort (MIMIC-IV v2.2 "
                    "spans 2008-2019; MIMIC-IV v3.x adds 2020-2022 without "
                    "matching ED v2.2 coverage; longitudinal subject_id + "
                    "hadm_id + stay_id; ICD-9/10 only, no native ICD-11 "
                    "codes, no gold-standard anaphylaxis labels), split into "
                    "Track 1A (admitted ED-to-inpatient stays with "
                    "MIMIC-IV-Note discharge summaries; admission-severity "
                    "selection bias must be reported) and Track 1B "
                    "(treat-and-release ED stays: structured triage text, "
                    "vitals, and Pyxis epinephrine dispensing only; no "
                    "free-text ED provider notes). MIMIC-IV is a "
                    "single-center dataset (Beth Israel Deaconess Medical "
                    "Center, Boston)"),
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
                       "train 2008-2016, hold out 2017-2019) and hospital "
                       "unit (inpatient unit stratification applies only to "
                       "Track 1A, using the index-admission unit; Track 1B "
                       "treat-and-release stays have no inpatient unit), "
                       "grouped strictly by subject_id (zero patient "
                       "leakage). anchor_year_group is a patient-level field "
                       "in the patients table (one row per subject_id), so "
                       "this is a patient-entry cohort split, not an "
                       "encounter-level temporal split. The October 1, 2015 "
                       "ICD-9 to ICD-10 transition falls inside the training "
                       "window, so Stage 1 holdout performance partly "
                       "reflects ICD-9/10 label-schema shift"),
    "stage2": ("Blinded dual-allergist chart adjudication of a stratified "
               "sample of 300-500 patients (floor 300 patients; the sampling "
               "unit is the patient (subject_id cluster), with encounters "
               "nested within sampled patients; explicit stratum quotas for "
               "ICD-coded vs uncoded high-risk candidates, sized up per "
               "stratum until at least 150 confirmed true episodes and at "
               "least 200 predicted-positive episodes are in hand), using "
               "the 2024 GA2LEN clinical support tool. Sensitivity is "
               "candidate-pool-conditional: the target population is the "
               "pre-registered candidate pool, fixed by the benchmark (not "
               "chosen by the submitter), and a mandatory residual stratum "
               "defined by the benchmark samples patients outside the pool "
               "at a low rate to estimate pool misses; a run omitting it "
               "cannot bound pool misses. Reviewers are blinded to model "
               "outputs and billing ICD codes; a third board-certified "
               "allergist resolves disagreements"),
    "estimation": ("IPW / Horvitz-Thompson estimators over the sampling "
                   "strata with patient-clustered (subject_id) bootstrap "
                   "95% CIs; unweighted metrics on a stratified sample are "
                   "biased. Within-patient clustering inflates variance by "
                   "DEFF = 1 + (mbar - 1) * rho. PPV and sensitivity are "
                   "scored at the episode level (predicted vs adjudicated "
                   "acute episodes matched by encounter overlap within the "
                   "72-hour episode window), with patient-level inclusion "
                   "probabilities pi_i in the Horvitz-Thompson estimator; "
                   "encounter-level metrics are also reported. Sensitivity is "
                   "candidate-pool-conditional on the pre-registered "
                   "candidate pool, fixed by the benchmark (mandatory "
                   "patient-level residual stratum estimates pool misses, "
                   "preserving IPW positivity). Stage 2 comparisons use "
                   "paired patient-clustered bootstrap differences "
                   "(submission vs baseline, resampled by subject_id)"),
    "scoring_stage1": ("Macro-F1 and Brier/CRPS on episode-vs-follow-up "
                       "classification and recurrence-rate calibration "
                       "against silver labels (ICD codes as labels, not "
                       "adjudicated gold labels), stratified by Track 1A "
                       "and Track 1B"),
    "scoring_stage2": ("IPW-adjusted sensitivity, specificity, PPV, and "
                       "Weighted Interval Score (WIS) with paired "
                       "patient-clustered bootstrap differences and 95% CIs "
                       "on held-out episode-level rates (PPV and sensitivity "
                       "scored at the episode level: predicted vs adjudicated "
                       "acute episodes matched by encounter overlap within "
                       "the 72-hour episode window; encounter-level metrics "
                       "also reported), reported under TRIPOD+AI. Sensitivity "
                       "is candidate-pool-conditional. Both overall (coded + "
                       "uncoded) and ICD-coded-conditional metrics must be "
                       "reported"),
    "success": {
        # Revision 5 (2026-11-30, PR #1991 revision 5): the success
        # criterion is tiered. PASS beats the best published externally
        # validated NLP baseline (Carrell 2023: 78% PPV / 56% sensitivity)
        # and the A-filtered ICD-9/10 baseline. STRETCH is PPV >= 0.85 and
        # sensitivity >= 0.90 — above the Williamson 2026 frontier maximum
        # and likely unrealistic. The sample-size arithmetic is computed at
        # the stretch targets (see SAMPLE_SIZE).
        "pass_ppv_min": 0.78,
        "pass_sensitivity_min": 0.56,
        "stretch_ppv_min": 0.85,
        "stretch_sensitivity_min": 0.90,
        "patient_to_episode_ratio_error_max_pct": 10,
        "ratio_metric_min_recurrent_patients": 10,
        "ratio_metric_rule": ("The patient-to-episode ratio criterion is "
                              "not evaluable when the holdout contains zero "
                              "recurrences, and requires at least 10 "
                              "recurrent patients (patients with >= 2 "
                              "episodes) to be evaluable at all; a ratio "
                              "criterion that cannot be evaluated cannot "
                              "pass vacuously. The ratio is R = N_patients / "
                              "N_episodes and the relative error is "
                              "|R_hat - R| / R (e.g. observed 20 patients / "
                              "25 episodes vs predicted 20 / 24 gives "
                              "|5/6 - 4/5| / (4/5) = 1/24)"),
        "target_calibration": ("Thresholds are calibrated against the 2026 "
                               "NLP frontier (Williamson et al. 2026: "
                               "F1-optimal PPV 0.52-0.77, sensitivity "
                               "0.78-1.00 — no model reached 0.85 PPV and "
                               "0.90 sensitivity together): the stretch "
                               "targets (PPV >= 0.85, sensitivity >= 0.90) "
                               "sit above the frontier maximum, while the "
                               "pass bar (beat Carrell 78%/56%) sits inside "
                               "the frontier range. Adjudicator agreement "
                               "imposes a further ceiling on achievable "
                               "sensitivity/PPV; that ceiling is stated "
                               "qualitatively here (no numeric kappa ceiling "
                               "is asserted) and is bounded below by the "
                               "kappa < 0.60 falsifier"),
        "beats_baseline": ("ICD-9/10 baseline (ICD-9-CM 995.0, "
                           "995.60-995.69, 999.4 pre-FY2012, 999.41, 999.42, "
                           "999.49; ICD-10-CM "
                           "T78.0/T78.2/T80.5/T88.6, with 7th-character "
                           "patterns T78.0[0-9]X[A/D/S], T78.2XX[A/D/S], "
                           "T80.5[1,2,9]X[A/D/S], T88.6XX[A/D/S]), reported "
                           "raw and filtered to ICD-10-CM initial-encounter "
                           "(A) codes"),
        "beats_a_filtered_baseline": ("The A-filtered ICD-9/10 baseline: "
                                      "the 95% patient-clustered bootstrap CI "
                                      "of the paired difference (submission "
                                      "minus baseline) must be strictly above "
                                      "0 for PPV and candidate-pool-conditional "
                                      "sensitivity, and strictly below 0 for "
                                      "patient-to-episode ratio error"),
        "beats_nlp_baseline": ("Carrell et al. 2023 NLP+ML (external PPV "
                               "0.78, sensitivity 0.56, conditional on "
                               "ICD-coded visits); the B1 pass bar is to "
                               "beat this externally validated baseline, "
                               "with PPV >= 0.85 and sensitivity >= 0.90 as "
                               "a stretch goal above the Williamson 2026 "
                               "frontier"),
        "report_against": ("Direct head-to-head metrics against Carrell et "
                           "al. 2023 (ICD-coded conditional external PPV "
                           "78% / sensitivity 56%) and Hazlehurst et al. "
                           "2024 (all-ED ICD-10-CM sensitivity 62% / PPV "
                           "66%)"),
        "pass_rule": ("PASS: the IPW point estimates beat Carrell et al. "
                      "2023 (PPV > 0.78, sensitivity > 0.56), with the 95% "
                      "patient-clustered bootstrap CI of the paired "
                      "difference vs the A-filtered ICD-9/10 baseline "
                      "strictly above 0 for PPV and candidate-pool-conditional "
                      "sensitivity and strictly below 0 for patient-to-episode "
                      "ratio error, and <= 10% "
                      "relative error in the patient-to-episode ratio when "
                      "the ratio criterion is evaluable (>= 10 recurrent "
                      "patients; with zero recurrences it is not evaluable "
                      "and cannot pass vacuously). STRETCH: PPV >= 0.85 and "
                      "sensitivity >= 0.90, with the paired-difference CI "
                      "likewise above 0. Stage 2 comparisons use paired "
                      "patient-clustered bootstrap differences (submission "
                      "vs baseline, resampled by subject_id)"),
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

# Revision 9 (2026-11-30): corrected ATIH pilot facts, verified against
# primary sources (ATIH pilot page and call for applications, both read
# 2026-11-30). The pilot is a general PMSI MCO double-coding pilot, NOT
# an anaphylaxis-specific pilot, and is dropped from Rank 2's gate.
ATIH_PILOT_CORRECTION = {
    "facilities_selected": 12,
    "facility_mix": {"CHU": 4, "CH": 6, "ESPIC": 1, "EBL": 1},
    "regions": 8,
    "stays_per_facility_min": 500,
    "stays_per_facility_max": 1000,
    "collection_start": "2025-09-15",
    "scope": "general PMSI MCO double-coding (medicine, surgery, obstetrics)",
    "anaphylaxis_specific": False,
    "boussat_figures_are_pre_selection_estimates": True,
}

RANK2_SPEC = {
    "task": ("ICD-11 (4A84 + severity extension) coding validation against "
             "chart-reviewed ground truth"),
    # Revision 6 (2026-11-30): the rev 4/5 "scientific falsifier" (no
    # public ICD-11-native dataset exists) is a data-availability blocker,
    # not a falsifier — gates block execution, they do not falsify the
    # science. The scientific falsifier is now adjudicator agreement on
    # 4A84 subcodes/severity postcoordination, or NLP failing to beat the
    # automated WHO crosswalk. The falsifier field is kept as the
    # scientific falsifier for backward compatibility.
    # Revision 9 (2026-11-30): the France ATIH pilot is dropped from the
    # logistical gate — it is a general PMSI MCO double-coding pilot, not
    # an anaphylaxis-specific pilot, so it cannot serve as Rank 2's data
    # source. The gate now states only that no public anaphylaxis-specific
    # ICD-11 dataset exists.
    "falsifier": ("Blinded dual-adjudicator inter-rater agreement on "
                  "ICD-11 4A84 subcodes and severity postcoordination falls "
                  "below kappa < 0.60 on retrospective EHR charts, or "
                  "free-text NLP pipelines fail to beat the automated WHO "
                  "ICD-10-to-ICD-11 crosswalk on chart-reviewed ground "
                  "truth."),
    "scientific_falsifier": ("Blinded dual-adjudicator inter-rater "
                             "agreement on ICD-11 4A84 subcodes and severity "
                             "postcoordination falls below kappa < 0.60 on "
                             "retrospective EHR charts, or free-text NLP "
                             "pipelines fail to beat the automated WHO "
                             "ICD-10-to-ICD-11 crosswalk on chart-reviewed "
                             "ground truth."),
    "logistical_gate": ("No publicly accessible real-world EHR dataset "
                        "natively coded in ICD-11 exists today (only 14 "
                        "countries report ICD-11 data; major academic "
                        "systems are still piloting through ~2030), and no "
                        "public anaphylaxis-specific ICD-11 dataset exists, "
                        "so Stage 2 ground truth depends on a bespoke "
                        "hospital partnership."),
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


def ratio_metric_evaluable(n_recurrent_patients, min_recurrent=10):
    """Whether the patient-to-episode ratio criterion can be evaluated.

    The ratio is degenerate when the holdout contains no recurrences:
    with zero recurrent patients the observed ratio is exactly 1 and any
    prediction of 1 scores zero error, so the criterion would pass
    vacuously. It is evaluable only with at least min_recurrent patients
    having >= 2 episodes (default 10). Returns False (not evaluable) rather
    than a pass/fail verdict when the floor is not met.
    """
    _require_nonnegative_int("n_recurrent_patients", n_recurrent_patients)
    _require_nonnegative_int("min_recurrent", min_recurrent)
    if min_recurrent <= 0:
        raise ValueError("min_recurrent must be positive")
    return n_recurrent_patients >= min_recurrent


def patient_to_episode_ratio_error(observed_patients, observed_episodes,
                                   predicted_patients, predicted_episodes):
    """Relative error of the patient-to-episode ratio (exact Fraction).

    Ratio = patients / episodes. Error = |predicted - observed| / observed.
    Caller must check ratio_metric_evaluable first: this function computes
    the arithmetic even for a degenerate (zero-recurrence) holdout, where
    the error is 0 by construction and must not be read as a pass.
    """
    for name, value in (("observed_patients", observed_patients),
                        ("observed_episodes", observed_episodes),
                        ("predicted_patients", predicted_patients),
                        ("predicted_episodes", predicted_episodes)):
        _require_nonnegative_int(name, value)
    if observed_episodes == 0 or predicted_episodes == 0:
        raise ValueError("episodes must be positive")
    if observed_patients > observed_episodes:
        raise ValueError("patients cannot exceed episodes")
    if predicted_patients > predicted_episodes:
        raise ValueError("patients cannot exceed episodes")
    observed = Fraction(observed_patients, observed_episodes)
    predicted = Fraction(predicted_patients, predicted_episodes)
    return abs(predicted - observed) / observed


def pool_conditional_sensitivity(tp_in_pool, cases_in_pool):
    """Sensitivity conditional on the pre-registered candidate pool.

    TP / cases, both counted inside the pool only. Sensitivity over ALL
    true cases is a different estimand and is not identified without the
    residual stratum, because cases outside the pool have inclusion
    probability zero (IPW positivity). Returns an exact Fraction.
    """
    _require_nonnegative_int("tp_in_pool", tp_in_pool)
    _require_nonnegative_int("cases_in_pool", cases_in_pool)
    if cases_in_pool == 0:
        raise ValueError("cases_in_pool must be positive")
    if tp_in_pool > cases_in_pool:
        raise ValueError("tp_in_pool cannot exceed cases_in_pool")
    return Fraction(tp_in_pool, cases_in_pool)


def paired_patient_difference(pairs):
    """Mean paired difference at the patient level (exact Fraction).

    pairs: list of (submission_correct, baseline_correct) booleans, one per
    sampled patient. Returns mean(submission - baseline). The paired
    difference equals the difference of the two per-patient rates, but it
    is computed from the pairs so the comparison accounts for the same
    patients being scored by both systems.
    """
    if not isinstance(pairs, list) or not pairs:
        raise ValueError("pairs must be a non-empty list")
    diffs = []
    for pair in pairs:
        if (not isinstance(pair, tuple) or len(pair) != 2
                or not all(isinstance(x, bool) for x in pair)):
            raise TypeError("each pair must be a tuple of two booleans")
        diffs.append(int(pair[0]) - int(pair[1]))
    return Fraction(sum(diffs), len(diffs))


def cluster_bootstrap_ci(patient_values, stat, n_boot=1000, seed=20261130,
                         alpha=0.05):
    """Deterministic patient-clustered bootstrap CI for a statistic.

    patient_values: list of per-patient values (one value per sampled
    patient, i.e. the resampling unit is the patient). stat: callable taking
    a list of values and returning a number. Resamples patients with
    replacement using a fixed seed, so the result is reproducible.
    Returns (lower, point_estimate, upper) as floats. The CI is a property
    of the resampling design, not a claim about any real dataset.
    """
    if not isinstance(patient_values, list) or not patient_values:
        raise ValueError("patient_values must be a non-empty list")
    if n_boot <= 0:
        raise ValueError("n_boot must be positive")
    if not 0 < alpha < 1:
        raise ValueError("alpha must be in (0, 1)")
    rng = random.Random(seed)
    n = len(patient_values)
    point = float(stat(patient_values))
    replicates = sorted(float(stat(rng.choices(patient_values, k=n)))
                        for _ in range(n_boot))
    lo_idx = int((alpha / 2) * n_boot)
    hi_idx = min(int((1 - alpha / 2) * n_boot), n_boot - 1)
    return (replicates[lo_idx], point, replicates[hi_idx])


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
    # Revision 5: the bar is tiered. STRETCH is 0.85/0.90; PASS beats
    # Carrell (0.78/0.56) and the A-filtered ICD baseline.
    succ = RANK1_SPEC["success"]
    check("rank1_stretch_ppv_threshold",
          succ["stretch_ppv_min"] == 0.85
          and 0 < succ["stretch_ppv_min"] < 1)
    check("rank1_stretch_sensitivity_threshold",
          succ["stretch_sensitivity_min"] == 0.90
          and 0 < succ["stretch_sensitivity_min"] < 1)
    check("rank1_pass_ppv_threshold", succ["pass_ppv_min"] == 0.78
          and 0 < succ["pass_ppv_min"] < 1)
    check("rank1_pass_sensitivity_threshold",
          succ["pass_sensitivity_min"] == 0.56
          and 0 < succ["pass_sensitivity_min"] < 1)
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
    # Revision 5: the pass bar IS Carrell's externally validated figures
    # (beat them to pass); the stretch targets sit above them.
    check("rank1_pass_bar_equals_carrell",
          succ["pass_ppv_min"] == CARRELL_2023["external_ppv"]
          and succ["pass_sensitivity_min"]
          == CARRELL_2023["external_sensitivity"])
    check("rank1_stretch_exceeds_carrell",
          succ["stretch_ppv_min"] > CARRELL_2023["external_ppv"]
          and succ["stretch_sensitivity_min"]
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
          SAMPLE_SIZE["stage2_patients_floor"]
          < SAMPLE_SIZE["stage2_patients_ceiling"])
    check("sample_floor_is_patients_not_encounters",
          SAMPLE_SIZE["stage2_patients_floor"] == 300
          and "patient" in SAMPLE_SIZE["sampling_unit"]
          and "subject_id" in SAMPLE_SIZE["sampling_unit"])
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
    check("pass_rule_paired_ci_above_zero",
          "paired difference" in RANK1_SPEC["success"]["pass_rule"]
          and "strictly above 0" in RANK1_SPEC["success"]["pass_rule"]
          and "strictly below 0" in RANK1_SPEC["success"]["pass_rule"]
          and "A-filtered" in RANK1_SPEC["success"]["pass_rule"])
    check("pass_rule_no_unpaired_ci_bounds",
          "lower 95% cluster-bootstrap CI bounds strictly exceeding"
          not in RANK1_SPEC["success"]["pass_rule"])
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

    # --- T19: Stage 2 patient-level (subject_id) cluster sampling ---
    # Revision 4: the sampling unit is the patient, not the encounter.
    # Encounters are nested within sampled patients, so longitudinal
    # episode linkage is verifiable and clustering is handled by design.
    check("stage2_sampling_unit_is_patient",
          "patient" in SAMPLE_SIZE["sampling_unit"]
          and "subject_id" in SAMPLE_SIZE["sampling_unit"]
          and "nested" in SAMPLE_SIZE["sampling_unit"])
    check("stage2_text_samples_patients",
          "300-500 patients" in RANK1_SPEC["stage2"]
          and "subject_id cluster" in RANK1_SPEC["stage2"]
          and "nested within sampled patients" in RANK1_SPEC["stage2"])
    check("stage2_text_no_encounter_sampling_unit",
          "300-500 encounters" not in RANK1_SPEC["stage2"])
    check("stage2_patient_floor_ceiling",
          SAMPLE_SIZE["stage2_patients_floor"] == 300
          and SAMPLE_SIZE["stage2_patients_ceiling"] == 500)
    check("stage2_minimums_counted_at_episode_level",
          SAMPLE_SIZE["min_confirmed_true_cases"] == 150
          and SAMPLE_SIZE["min_predicted_positive_cases"] == 200
          and "episode level" in SAMPLE_SIZE["scoring_unit"])
    # Cluster design check (Revision 6 corrects a Revision 4 arithmetic
    # error): DEFF = 1 + (mbar - 1) * rho applies to the TOTAL encounter
    # count, not the cluster count. 300 patients at 2 encounters per
    # patient give N = 600 encounters; at rho = 0.5, DEFF = 1.5, so
    # n_eff = 600 / 1.5 = 400 effective encounters — never fewer than the
    # 300 independent patient clusters. Rev 4 asserted 300 / 1.5 = 200,
    # which divided the cluster count by DEFF instead of the encounter
    # count.
    check("stage2_effective_n_under_clustering",
          design_effect(2, 0.5) == 1.5
          and effective_n(600, design_effect(2, 0.5)) == 400.0
          and effective_n(600, 1.5) >= 300)
    check("stage2_effective_n_never_below_clusters",
          effective_n(600, design_effect(2, 0.5)) >= 300
          and effective_n(300, 1.0) == 300.0)
    check("stage2_estimation_names_clustering",
          "subject_id" in RANK1_SPEC["estimation"]
          and "DEFF" in RANK1_SPEC["estimation"])

    # --- T20: candidate-pool-conditional sensitivity + residual stratum ---
    # Revision 4: sensitivity is conditional on the pre-registered pool.
    # The residual stratum estimates pool misses, preserving IPW positivity.
    check("pool_conditional_sensitivity_90pct",
          pool_conditional_sensitivity(90, 100) == Fraction(9, 10))
    check("pool_conditional_sensitivity_zero",
          pool_conditional_sensitivity(0, 100) == Fraction(0, 1))
    check_raises("pool_conditional_sensitivity_empty_pool",
                 lambda: pool_conditional_sensitivity(0, 0), ValueError,
                 match="positive")
    check_raises("pool_conditional_sensitivity_tp_exceeds_cases",
                 lambda: pool_conditional_sensitivity(101, 100), ValueError,
                 match="cannot exceed")
    # Residual stratum: N=10000 outside-pool encounters, n=100 sampled,
    # y=2 true cases found -> IPW total 200 missed cases.
    check("residual_stratum_ipw_total_200",
          ipw_total([{"N": 10000, "n": 100, "y": 2}]) == Fraction(200, 1))
    # Overall sensitivity (90 TP over 100 pool cases + 200 missed) is 0.30,
    # far below the pool-conditional 0.90: the pool-conditional figure alone
    # would overstate population sensitivity when the pool misses cases.
    check("overall_sensitivity_below_pool_conditional",
          Fraction(90, 100 + 200) < pool_conditional_sensitivity(90, 100)
          and Fraction(90, 300) == Fraction(3, 10))
    check("candidate_pool_preregistered",
          "pre-registered" in SAMPLE_SIZE["candidate_pool"]
          and "candidate-pool-conditional" in SAMPLE_SIZE["candidate_pool"])
    # Revision 5: the benchmark fixes the pool; the submitter cannot
    # cherry-pick a narrow pool that flatters the pool-conditional figure.
    check("candidate_pool_fixed_by_benchmark",
          "fixed by the benchmark" in SAMPLE_SIZE["candidate_pool"]
          and "not chosen by the submitter" in SAMPLE_SIZE["candidate_pool"]
          and "fixed by the benchmark" in RANK1_SPEC["stage2"]
          and "fixed by the benchmark" in RANK1_SPEC["estimation"])
    # Revision 6: the residual stratum is MANDATORY and sampled at the
    # PATIENT level (patients outside the pool), consistent with Stage 2's
    # patient-level cluster sampling. An optional, encounter-level stratum
    # cannot bound pool misses and re-opens the positivity violation.
    check("residual_stratum_defined_by_benchmark",
          "defined by the benchmark" in SAMPLE_SIZE["residual_stratum"])
    check("residual_stratum_mandatory_not_optional",
          "MANDATORY" in SAMPLE_SIZE["residual_stratum"]
          and "optional" not in SAMPLE_SIZE["residual_stratum"].lower())
    check("residual_stratum_patient_level",
          "PATIENTS outside" in SAMPLE_SIZE["residual_stratum"]
          and "encounters outside" not in SAMPLE_SIZE["residual_stratum"])
    check("residual_stratum_recorded",
          "residual stratum" in SAMPLE_SIZE["residual_stratum"]
          and "positivity" in SAMPLE_SIZE["residual_stratum"]
          and "cannot bound pool misses"
          in SAMPLE_SIZE["residual_stratum"])
    check("residual_stratum_mandatory_in_stage2",
          "mandatory residual stratum" in RANK1_SPEC["stage2"]
          and "patients outside the pool" in RANK1_SPEC["stage2"]
          and "cannot bound pool misses" in RANK1_SPEC["stage2"])
    check("pool_conditional_in_spec",
          "candidate-pool-conditional" in RANK1_SPEC["stage2"]
          and "candidate-pool-conditional" in RANK1_SPEC["estimation"]
          and "residual stratum" in RANK1_SPEC["stage2"])

    # --- T21: zero-recurrence ratio-metric closure ---
    # Revision 4: the ratio criterion cannot pass vacuously. It is not
    # evaluable below 10 recurrent patients, and never with zero recurrences.
    check("ratio_not_evaluable_zero_recurrence",
          ratio_metric_evaluable(0) is False)
    check("ratio_not_evaluable_below_floor",
          ratio_metric_evaluable(9) is False)
    check("ratio_evaluable_at_floor",
          ratio_metric_evaluable(10) is True)
    check("ratio_evaluable_above_floor",
          ratio_metric_evaluable(25) is True)
    check_raises("ratio_evaluable_negative_rejected",
                 lambda: ratio_metric_evaluable(-1), ValueError,
                 match="non-negative")
    # Exact relative error: observed 20 patients / 25 episodes (ratio 4/5),
    # predicted 20 / 24 (ratio 5/6): |5/6 - 4/5| / (4/5) = 1/24.
    check("ratio_relative_error_1_over_24",
          patient_to_episode_ratio_error(20, 25, 20, 24)
          == Fraction(1, 24))
    check("ratio_relative_error_zero_when_ratios_match",
          patient_to_episode_ratio_error(20, 25, 16, 20)
          == Fraction(0, 1))
    # Degenerate holdout: 20 patients / 20 episodes gives error 0 by
    # construction — but the criterion is not evaluable, so the 0 is never
    # read as a pass.
    check("ratio_zero_recurrence_error_zero_but_not_evaluable",
          patient_to_episode_ratio_error(20, 20, 20, 20) == Fraction(0, 1)
          and ratio_metric_evaluable(0) is False)
    check_raises("ratio_zero_episodes_rejected",
                 lambda: patient_to_episode_ratio_error(0, 0, 0, 0),
                 ValueError, match="positive")
    check_raises("ratio_patients_exceed_episodes",
                 lambda: patient_to_episode_ratio_error(26, 25, 20, 24),
                 ValueError, match="cannot exceed")
    check("ratio_rule_in_spec",
          "not evaluable" in RANK1_SPEC["success"]["ratio_metric_rule"]
          and "10" in RANK1_SPEC["success"]["ratio_metric_rule"]
          and "cannot pass vacuously"
          in RANK1_SPEC["success"]["ratio_metric_rule"])
    check("ratio_rule_in_pass_rule",
          "not evaluable" in RANK1_SPEC["success"]["pass_rule"]
          and ">= 10" in RANK1_SPEC["success"]["pass_rule"])

    # --- T22: paired patient-clustered bootstrap differences ---
    # Revision 4: Stage 2 comparisons use paired differences (submission vs
    # baseline) at the patient level, bootstrapped by patient clusters.
    check("paired_difference_one_half",
          paired_patient_difference([(True, False), (True, True),
                                     (False, False), (True, False)])
          == Fraction(1, 2))
    check("paired_difference_equals_rate_difference",
          paired_patient_difference([(True, False), (True, True),
                                     (False, False), (True, False)])
          == Fraction(3, 4) - Fraction(1, 4))
    check("paired_difference_zero_when_tied",
          paired_patient_difference([(True, True), (False, False)])
          == Fraction(0, 1))
    check("paired_difference_negative",
          paired_patient_difference([(False, True), (False, True)])
          == Fraction(-1, 1))
    check_raises("paired_difference_empty_rejected",
                 lambda: paired_patient_difference([]), ValueError,
                 match="non-empty")
    check_raises("paired_difference_non_bool_rejected",
                 lambda: paired_patient_difference([(1, 0)]), TypeError,
                 match="booleans")
    # Deterministic cluster bootstrap on synthetic per-patient paired
    # differences [1, 0, 0, 1] (mean 0.5): the CI contains the point
    # estimate, is non-degenerate, and is reproducible for a fixed seed.
    _lo, _pt, _hi = cluster_bootstrap_ci(
        [1, 0, 0, 1], lambda vals: sum(vals) / len(vals),
        n_boot=500, seed=20261130)
    check("cluster_bootstrap_ci_contains_point",
          _lo <= _pt <= _hi and _pt == 0.5)
    check("cluster_bootstrap_ci_nondegenerate", _hi > _lo)
    check("cluster_bootstrap_ci_deterministic",
          cluster_bootstrap_ci([1, 0, 0, 1],
                               lambda vals: sum(vals) / len(vals),
                               n_boot=500, seed=20261130)
          == (_lo, _pt, _hi))
    # A larger sample (100 patients, same mean 0.5) has a much narrower CI:
    # width below 0.3, while the 4-patient CI is wide.
    _lo2, _pt2, _hi2 = cluster_bootstrap_ci(
        [1, 0, 0, 1] * 25, lambda vals: sum(vals) / len(vals),
        n_boot=500, seed=20261130)
    check("cluster_bootstrap_ci_narrows_with_n",
          _pt2 == 0.5 and (_hi2 - _lo2) < 0.3 < (_hi - _lo))
    check_raises("cluster_bootstrap_empty_rejected",
                 lambda: cluster_bootstrap_ci([], lambda v: 0), ValueError,
                 match="non-empty")
    check("paired_differences_in_spec",
          "paired" in RANK1_SPEC["scoring_stage2"]
          and "paired" in RANK1_SPEC["success"]["pass_rule"]
          and "bootstrap" in RANK1_SPEC["estimation"])

    # --- T23: pre-FY2012 ICD-9-CM 999.4 and ICD-10-CM 7th-character stems ---
    # Revision 4: the comparator covers the full MIMIC period. 999.4 was
    # the serum-reaction code before the FY12 addenda (effective Oct 1,
    # 2011) added 999.41/999.42/999.49 and made 999.4 inactive.
    check("icd9_pre_fy2012_999_4",
          ICD9_PRE_FY2012_CODES == ["999.4"])
    check("icd9_999_4_not_in_fy2012_list",
          "999.4" not in ICD9_ANAPHYLAXIS_CODES)
    check("icd9_all_periods_fifteen_codes",
          len(ICD_BASELINE["icd9_codes_all_periods"]) == 15
          and len(set(ICD_BASELINE["icd9_codes_all_periods"])) == 15)
    check("icd9_serum_codes_split_by_era",
          all(c in ICD9_ANAPHYLAXIS_CODES
              for c in ("999.41", "999.42", "999.49"))
          and "999.4" in ICD9_PRE_FY2012_CODES)
    check("icd10_stems_four_families",
          ICD10_SEVENTH_CHARACTER_STEMS
          == ["T78.0[0-9]X[A/D/S]", "T78.2XX[A/D/S]",
              "T80.5[1,2,9]X[A/D/S]", "T88.6XX[A/D/S]"])
    check("icd10_stems_match_code_families",
          all(stem[:5] in ICD10_ANAPHYLAXIS_CODES
              for stem in ICD10_SEVENTH_CHARACTER_STEMS))
    check("icd10_stems_exact_patterns_not_xx",
          all(stem.endswith("[A/D/S]")
              for stem in ICD10_SEVENTH_CHARACTER_STEMS)
          and not any(stem in ("T78.0xx", "T78.2xx", "T80.5xx", "T88.6xx")
                      for stem in ICD10_SEVENTH_CHARACTER_STEMS))
    check("icd10_stem_examples_well_formed",
          ICD10_SEVENTH_CHARACTERS["A"] == "initial encounter"
          and len("T80.51XA") == 8 and "T80.51XA".endswith("A")
          and len("T78.2XXA") == 8 and "T78.2XXA".endswith("A"))
    check("icd10_seventh_characters_ads",
          ICD10_SEVENTH_CHARACTERS
          == {"A": "initial encounter",
              "D": "subsequent encounter",
              "S": "sequela"})
    check("icd_baseline_includes_pre_fy2012_and_stems",
          ICD_BASELINE["icd9_pre_fy2012_codes"] == ["999.4"]
          and ICD_BASELINE["icd10_seventh_character_stems"]
          == ICD10_SEVENTH_CHARACTER_STEMS
          and RANK1_SPEC["icd_baseline"] is ICD_BASELINE)
    check("beats_baseline_names_999_4_and_stems",
          "999.4" in RANK1_SPEC["success"]["beats_baseline"]
          and "T78.0[0-9]X[A/D/S]" in RANK1_SPEC["success"]["beats_baseline"]
          and "T80.5[1,2,9]X[A/D/S]"
          in RANK1_SPEC["success"]["beats_baseline"])

    # --- T24: Rank 2 scientific falsifier vs logistical gates ---
    # Revision 6: the rev 4/5 "falsifier" (no public ICD-11-native dataset
    # exists) is a data-availability blocker, not a falsifier — gates block
    # execution, they do not falsify the science. The scientific falsifier
    # is now adjudicator agreement on 4A84 subcodes/severity
    # postcoordination (kappa < 0.60) or NLP failing to beat the automated
    # WHO ICD-10-to-ICD-11 crosswalk. The no-public-dataset point is a
    # logistical gate.
    # Revision 9: the France ATIH pilot is dropped from the gate — it is a
    # general PMSI MCO double-coding pilot, not an anaphylaxis-specific
    # pilot, so it cannot serve as Rank 2's data source. The corrected
    # ATIH facts are recorded in ATIH_PILOT_CORRECTION and checked here.
    check("rank2_falsifier_is_scientific",
          RANK2_SPEC["falsifier"] == RANK2_SPEC["scientific_falsifier"]
          and "kappa < 0.60" in RANK2_SPEC["falsifier"]
          and "4A84" in RANK2_SPEC["falsifier"]
          and "crosswalk" in RANK2_SPEC["falsifier"])
    check("rank2_falsifier_not_a_data_gap",
          "No publicly accessible" not in RANK2_SPEC["falsifier"])
    check("rank2_logistical_gate_is_data_gap_no_atih",
          "No publicly accessible" in RANK2_SPEC["logistical_gate"]
          and "natively coded in ICD-11" in RANK2_SPEC["logistical_gate"]
          and "anaphylaxis-specific" in RANK2_SPEC["logistical_gate"]
          and "ATIH" not in RANK2_SPEC["logistical_gate"]
          and "10-hospital" not in RANK2_SPEC["logistical_gate"]
          and "10,000" not in RANK2_SPEC["logistical_gate"])
    check("rank2_gate_not_in_falsifier",
          "ATIH" not in RANK2_SPEC["scientific_falsifier"]
          and "retracted" not in RANK2_SPEC["scientific_falsifier"])
    check("rank2_gate_corrected_atih_facts",
          ATIH_PILOT_CORRECTION["facilities_selected"] == 12
          and sum(ATIH_PILOT_CORRECTION["facility_mix"].values()) == 12
          and ATIH_PILOT_CORRECTION["facility_mix"]["CHU"] == 4
          and ATIH_PILOT_CORRECTION["facility_mix"]["CH"] == 6
          and ATIH_PILOT_CORRECTION["regions"] == 8
          and ATIH_PILOT_CORRECTION["stays_per_facility_min"] == 500
          and ATIH_PILOT_CORRECTION["stays_per_facility_max"] == 1000
          and ATIH_PILOT_CORRECTION["collection_start"] == "2025-09-15"
          and "general PMSI MCO" in ATIH_PILOT_CORRECTION["scope"]
          and ATIH_PILOT_CORRECTION["anaphylaxis_specific"] is False
          and ATIH_PILOT_CORRECTION[
              "boussat_figures_are_pre_selection_estimates"] is True)
    check("rank2_falsifier_still_present",
          bool(RANK2_SPEC["falsifier"]))

    # --- T25: anchor_year_group cohort split, silver labels, calibration ---
    # Revision 4: anchor_year_group is a patient-level field (patients
    # table, one row per subject_id), so the holdout is a patient-entry
    # cohort split; Stage 1 scores against silver labels; the 0.85/0.90
    # targets are calibrated against the Williamson 2026 frontier.
    check("anchor_year_group_is_patient_level",
          "patient-level" in MIMIC_ED_NOTES["anchor_year_group_patient_level"]
          and "one row per subject_id"
          in MIMIC_ED_NOTES["anchor_year_group_patient_level"])
    check("holdout_is_patient_entry_cohort_split",
          "patient-entry cohort split" in RANK1_SPEC["stage1_holdout"]
          and "not an encounter-level temporal split"
          in RANK1_SPEC["stage1_holdout"])
    check("stage1_scoring_uses_silver_labels",
          "silver labels" in RANK1_SPEC["scoring_stage1"]
          and "not adjudicated gold labels" in RANK1_SPEC["scoring_stage1"])
    check("mimic_notes_silver_labels_recorded",
          "silver labels" in MIMIC_ED_NOTES["stage1_labels"])
    check("calibration_ppv_above_frontier_max",
          RANK1_SPEC["success"]["stretch_ppv_min"]
          > WILLIAMSON_2026["ppv_high"]
          and WILLIAMSON_2026["ppv_high"] == 0.77)
    check("calibration_sensitivity_inside_frontier_range",
          WILLIAMSON_2026["sensitivity_low"]
          <= RANK1_SPEC["success"]["stretch_sensitivity_min"]
          <= WILLIAMSON_2026["sensitivity_high"])
    check("calibration_no_model_reached_both",
          WILLIAMSON_2026["ppv_high"] < 0.85
          and WILLIAMSON_2026["sensitivity_high"] >= 0.90
          and "no model reached 0.85 PPV and 0.90 sensitivity together"
          in RANK1_SPEC["success"]["target_calibration"])
    check("calibration_ceiling_is_qualitative",
          "qualitatively" in RANK1_SPEC["success"]["target_calibration"]
          and "no numeric kappa ceiling is asserted"
          in RANK1_SPEC["success"]["target_calibration"])
    check("calibration_stretch_target_named",
          "stretch target" in RANK1_SPEC["success"]["target_calibration"])
    # Revision 6: Stage 1 versions are pinned (MIMIC-IV v2.2 spans
    # 2008-2019; MIMIC-IV-ED v2.2 spans 2011-2019; MIMIC-IV v3.x adds
    # 2020-2022 without matching ED v2.2 coverage). The holdout trains on
    # 2008-2016 and holds out 2017-2019 (the old 2011-2016 train window
    # omitted 2008-2010 patients); unit stratification applies only to
    # Track 1A; the October 1, 2015 ICD-9 to ICD-10 transition falls inside
    # the training window.
    check("stage1_versions_pinned",
          "MIMIC-IV v2.2" in RANK1_SPEC["stage1_data"]
          and "MIMIC-IV-ED v2.2" in RANK1_SPEC["stage1_data"]
          and "2011-2019" in RANK1_SPEC["stage1_data"]
          and "2020-2022" in RANK1_SPEC["stage1_data"])
    check("holdout_trains_2008_2016",
          "train 2008-2016" in RANK1_SPEC["stage1_holdout"]
          and "hold out 2017-2019" in RANK1_SPEC["stage1_holdout"]
          and "train 2011-2016" not in RANK1_SPEC["stage1_holdout"])
    check("unit_stratification_track_1a_only",
          "only to Track 1A" in RANK1_SPEC["stage1_holdout"]
          and "index-admission unit" in RANK1_SPEC["stage1_holdout"]
          and "no inpatient unit" in RANK1_SPEC["stage1_holdout"])
    check("icd_transition_inside_training_window",
          "October 1, 2015" in RANK1_SPEC["stage1_holdout"]
          and "label-schema shift" in RANK1_SPEC["stage1_holdout"])

    # --- T26: tiered success bar (Revision 5) ---
    # PASS beats Carrell and the A-filtered ICD baseline; STRETCH is
    # 0.85/0.90. The ratio criterion is unchanged (<= 10% error, evaluable
    # only at >= 10 recurrent patients).
    check("tiered_pass_rule_names_pass_and_stretch",
          "PASS:" in RANK1_SPEC["success"]["pass_rule"]
          and "STRETCH:" in RANK1_SPEC["success"]["pass_rule"])
    check("tiered_pass_beats_carrell",
          "0.78" in RANK1_SPEC["success"]["pass_rule"]
          and "0.56" in RANK1_SPEC["success"]["pass_rule"]
          and "Carrell" in RANK1_SPEC["success"]["pass_rule"])
    check("tiered_pass_requires_paired_a_filtered_ci",
          "A-filtered" in RANK1_SPEC["success"]["pass_rule"]
          and "paired difference" in RANK1_SPEC["success"]["pass_rule"]
          and "strictly above 0" in RANK1_SPEC["success"]["pass_rule"]
          and "strictly below 0" in RANK1_SPEC["success"]["pass_rule"])
    check("tiered_pass_no_unpaired_ci_bounds",
          "lower 95% cluster-bootstrap CI bounds strictly exceeding"
          not in RANK1_SPEC["success"]["pass_rule"])
    check("tiered_stretch_in_pass_rule",
          "0.85" in RANK1_SPEC["success"]["pass_rule"]
          and "0.90" in RANK1_SPEC["success"]["pass_rule"])
    check("tiered_pass_below_stretch",
          RANK1_SPEC["success"]["pass_ppv_min"]
          < RANK1_SPEC["success"]["stretch_ppv_min"]
          and RANK1_SPEC["success"]["pass_sensitivity_min"]
          < RANK1_SPEC["success"]["stretch_sensitivity_min"])
    check("tiered_stretch_above_frontier_max",
          RANK1_SPEC["success"]["stretch_ppv_min"]
          > WILLIAMSON_2026["ppv_high"]
          and RANK1_SPEC["success"]["stretch_sensitivity_min"]
          <= WILLIAMSON_2026["sensitivity_high"])
    check("tiered_ratio_criterion_unchanged",
          RANK1_SPEC["success"]["patient_to_episode_ratio_error_max_pct"]
          == 10
          and RANK1_SPEC["success"]["ratio_metric_min_recurrent_patients"]
          == 10)
    check("tiered_sample_size_computed_at_stretch",
          SAMPLE_SIZE["stretch_sensitivity_target"] == 0.90
          and SAMPLE_SIZE["stretch_ppv_target"] == 0.85)

    # --- T27: episode-level scoring unit, ratio formula, Hazlehurst upper
    # bound (Revision 6) ---
    # PPV and sensitivity are scored at the EPISODE level (predicted vs
    # adjudicated acute episodes matched by encounter overlap within the
    # 72-hour episode window), with patient-level inclusion probabilities
    # pi_i in the Horvitz-Thompson estimator; encounter-level metrics are
    # also reported. The ratio error formula is explicit: R = N_patients /
    # N_episodes, relative error |R_hat - R| / R. Hazlehurst 2024's 62% ED
    # sensitivity is an UPPER BOUND (0 missed cases assumed outside the 103
    # reviewed records).
    check("scoring_unit_is_episode_level",
          "episode level" in SAMPLE_SIZE["scoring_unit"]
          and "72-hour episode window" in SAMPLE_SIZE["scoring_unit"]
          and "pi_i" in SAMPLE_SIZE["scoring_unit"])
    check("episode_level_in_estimation",
          "episode level" in RANK1_SPEC["estimation"]
          and "72-hour episode window" in RANK1_SPEC["estimation"]
          and "pi_i" in RANK1_SPEC["estimation"])
    check("episode_level_in_scoring_stage2",
          "episode level" in RANK1_SPEC["scoring_stage2"]
          and "encounter-level metrics" in RANK1_SPEC["scoring_stage2"])
    check("episode_level_in_stage2",
          "150 confirmed true episodes"
          in RANK1_SPEC["stage2"]
          and "200 predicted-positive episodes" in RANK1_SPEC["stage2"])
    check("ratio_formula_explicit",
          "R = N_patients / N_episodes"
          in RANK1_SPEC["success"]["ratio_metric_rule"]
          and "|R_hat - R| / R" in RANK1_SPEC["success"]["ratio_metric_rule"]
          and "1/24" in RANK1_SPEC["success"]["ratio_metric_rule"])
    check("ratio_formula_matches_function",
          patient_to_episode_ratio_error(20, 25, 20, 24)
          == Fraction(1, 24))
    check("hazlehurst_sensitivity_is_upper_bound",
          HAZLEHURST_2024["sensitivity_is_upper_bound"] is True
          and "upper bound" in HAZLEHURST_2024["sensitivity_upper_bound_note"]
          and "103 reviewed" in
          HAZLEHURST_2024["sensitivity_upper_bound_note"])
    check("hazlehurst_sensitivity_arithmetic",
          Fraction(66, 66 + 40) == Fraction(33, 53)
          and abs(float(Fraction(66, 106)) - 0.62) < 0.005)
    check("paired_criterion_in_beats_a_filtered",
          "paired difference" in
          RANK1_SPEC["success"]["beats_a_filtered_baseline"]
          and "strictly above 0" in
          RANK1_SPEC["success"]["beats_a_filtered_baseline"]
          and "strictly below 0" in
          RANK1_SPEC["success"]["beats_a_filtered_baseline"])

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

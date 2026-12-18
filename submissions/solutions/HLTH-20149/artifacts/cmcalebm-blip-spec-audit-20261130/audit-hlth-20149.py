#!/usr/bin/env python3
"""HLTH-20149 spec audit (revision 1).

Audits the catalog entry for HLTH-20149 ("Grand Challenges in Food
Allergy", van Ree 2021) against a pinned, vendored snapshot of the
upstream catalog at commit b85742e2961a36d117d7f582c92b353e4e8127ad. The
audit is a specification audit, not a clinical solution: the entry is
generic boilerplate with no baseline, dataset, endpoint, or verifier,
and the source paper is a single-author editorial ("Grand Challenges"
perspective) with no primary dataset. This script checks the audit's
own bookkeeping -- the pinned entry, the source paper's audited claims,
the verified immunology and trial anchors, the sample-size arithmetic,
and the tiered success bars of the proposed formalization
(HLTH-20149-B1/B2/B3) -- not the clinical truth.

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
CATALOG_CITED_BY = 6
SOURCE_DOI = "10.3389/falgy.2021.668479"
SOURCE_CITATION = ("van Ree R. Grand Challenges in Food Allergy. Front "
                   "Allergy. 2021;2:668479. DOI 10.3389/falgy.2021.668479, "
                   "PMID 35387012, PMCID PMC8974708.")
SNAPSHOT_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                             "catalog-hlth-20149-pinned-b85742e.json")


# ---------------------------------------------------------------------------
# Source paper, read in full (PMC8974708, JATS XML, 2026-11-30)
# van Ree 2021 is a single-author editorial ("Grand Challenges"
# perspective), article-type "editorial" in the JATS metadata, 31
# references, 8 sections: 5 challenge areas + Summary + Author
# Contributions + Conflict of Interest. No primary dataset, no new data.
# ---------------------------------------------------------------------------

VAN_REE = {
    "citation": SOURCE_CITATION,
    "author": "van Ree R (sole author)",
    "article_type": "editorial",
    "journal": "Frontiers in Allergy",
    "volume": 2,
    "article_number": "668479",
    "year": 2021,
    "pmid": 35387012,
    "pmcid": "PMC8974708",
    "references_count": 31,
    "challenge_areas": [
        "origins and prevention (route of sensitization; early introduction)",
        "diagnosis (DBPCFC gold standard; CRD; BAT; predictive models)",
        "treatment (AIT routes; sustained efficacy)",
        "non-IgE food allergies (celiac, EoE, FPIES)",
    ],
    "open_questions": [
        "Why does it work in one and not in another population?",
        "Why is it successful for one food and not for a different one?",
        "How high and how frequent should exposure be?",
        "Which new-borns to select for early introduction?",
        "Which route(s) of administration will prove to be most successful?",
    ],
    # Verbatim load-bearing sentences from the treatment section, read
    # from the PMC full text (PMC8974708).
    "sustained_efficacy_quote": (
        "Although the effect-size for OIT is quite good, sustained "
        "efficacy upon termination of the treatment is the exception "
        "rather than the rule."),
    "route_open_quote": (
        "Which route(s) of administration will prove to be most "
        "successful is still an open question."),
    "children_better_quote": (
        "From currently available data, a picture is emerging that "
        "efficacy is better when treatment is given to children than "
        "to adults."),
    "only_authorized_ait": "OIT for peanut (as of 2021)",
    "gold_standard_diagnosis": "oral food challenge (OFC), preferably double-blind placebo-controlled (DBPCFC)",
}


# ---------------------------------------------------------------------------
# Verified immunology anchors (the two reservoirs).
# SCOPE: Koenig shows MBC2 in peanut allergy / allergic rhinitis
# (SLIT cohort); Asrat shows LLPCs after chronic HDM exposure in mice
# plus IgE+ plasma cells in human allergic bone marrow. Neither paper
# traces milk- or egg-specific clones. Extending both reservoirs to
# persistent cow's milk / hen's egg anaphylaxis is a HYPOTHESIS.
# ---------------------------------------------------------------------------

KOENIG = {
    "citation": ("Koenig JFE et al. Type 2-polarized memory B cells hold "
                 "allergen-specific IgE memory. Sci Transl Med. 2024;16(733):"
                 "eadi0944. DOI 10.1126/scitranslmed.adi0944, PMID 38324637."),
    "population": "CD23^hi IL-4Ralpha^hi CD32^low IgG1/IgG4+ memory B cells (MBC2)",
    "finding": ("MBC2s constitutively transcribe germline IGHE and rapidly "
                "differentiate into IgE plasma cells upon allergen "
                "re-exposure; they generated allergen-specific IgE during "
                "sublingual immunotherapy."),
    "scope": "peanut allergy and allergic rhinitis (SLIT cohort)",
    "milk_egg_transfer": "HYPOTHESIS, not established",
}

ASRAT = {
    "citation": ("Asrat S et al. Chronic allergen exposure drives "
                 "accumulation of long-lived IgE plasma cells in the bone "
                 "marrow, giving rise to serological memory. Sci Immunol. "
                 "2020;5(43):eaav8402. DOI 10.1126/sciimmunol.aav8402, "
                 "PMID 31924685."),
    "finding": ("Chronic allergen exposure generates long-lived IgE+ plasma "
                "cells, derived from sequential class switching of IgG1, "
                "accumulating in the bone marrow and producing IgE capable "
                "of inducing anaphylaxis; IgE+ plasma cells were found in "
                "the bone marrow of human allergic, but not nonallergic, "
                "donors."),
    "mouse_allergen": "house dust mite (HDM)",
    "human_evidence": "IgE+ plasma cells in bone marrow of human allergic donors",
    "milk_egg_transfer": "HYPOTHESIS, not established",
}


# ---------------------------------------------------------------------------
# Verified adjacent-field anchors (depletion / engineered-cell evidence
# borrowed from autoimmunity and pemphigus, NOT from food allergy).
# ---------------------------------------------------------------------------

MULLER_2024 = {
    "citation": ("Muller F et al. CD19 CAR T-Cell Therapy in Autoimmune "
                 "Disease - A Case Series with Follow-up. N Engl J Med. "
                 "2024;390(8):687-700. DOI 10.1056/NEJMoa2308917, PMID "
                 "38381673."),
    "finding": ("Deep CD19 CAR-T B-cell depletion induced durable, "
                "drug-free remission and autoantibody clearance in "
                "refractory SLE, myositis, and systemic sclerosis."),
    "field": "autoimmune disease (NOT food allergy)",
}

CASTLE = {
    "citation": ("Muller F et al. CD19 CAR-T cells for treatment-refractory "
                 "autoimmune diseases: the phase 1/2 CASTLE basket trial. "
                 "Nat Med. 2026;32(3):1142-1151. DOI "
                 "10.1038/s41591-025-04185-6, PMID 41501497."),
    "design": "phase 1/2 basket trial",
    "field": "autoimmune disease (NOT food allergy)",
}

OSTENDORF = {
    "citation": ("Ostendorf L et al. Targeting CD38 with Daratumumab in "
                 "Refractory Systemic Lupus Erythematosus. N Engl J Med. "
                 "2020;383(12):1149-1155. DOI 10.1056/NEJMoa2023325, PMID "
                 "32937047."),
    "finding": ("Anti-CD38 (daratumumab) depleted long-lived plasma cells "
                "and reduced pathogenic autoantibodies in refractory SLE."),
    "field": "autoimmune disease (NOT food allergy)",
}

ELLEBRECHT = {
    "citation": ("Ellebrecht CT et al. Reengineering chimeric antigen "
                 "receptor T cells for targeted therapy of autoimmune "
                 "disease. Science. 2016;353(6295):179-84. DOI "
                 "10.1126/science.aaf6756, PMID 27365313."),
    "finding": ("Desmoglein-3 CAAR-T cells selectively eliminated anti-Dsg3 "
                "B cells via BCR recognition in preclinical pemphigus "
                "vulgaris models."),
    "stage": "preclinical (NOT human)",
}

ORGEL = {
    "citation": ("Orgel KA et al. Exploiting CD22 on antigen-specific B "
                 "cells to prevent allergy to the major peanut allergen "
                 "Ara h 2. J Allergy Clin Immunol. 2017;139(1):366-369.e2. "
                 "DOI 10.1016/j.jaci.2016.06.053, PMID 27554819."),
    "finding": ("Liposomes displaying CD22 ligands alongside Ara h 2 "
                "(Ah2 STALs) induced antigen-specific B-cell tolerance and "
                "blunted Ara h 2-specific IgE and anaphylaxis in mice."),
    "stage": "mouse (NOT human)",
    "allergen": "peanut Ara h 2 (does not automatically transfer to milk or egg)",
}

ERIVES = {
    "citation": ("Erives et al. Towards a best-in-class IgE disruptor for "
                 "food allergy. bioRxiv 2026.11.09.765431. DOI "
                 "10.64898/2026.11.09.765431, posted 2026-11-11."),
    "designs_characterized": 91,
    "designs_active": 20,
    "variants_beating_omalizumab": 3,
    "dose_titration_nm": (25, 400),
    "anchor_affinity_nm": (3.4, 235),
    "stage": "lab-stage only (cell-free biochemical assay); no live-cell, animal, or human data",
    "limitation": ("Stripping bound IgE does not erase allergen-specific "
                   "memory B cells; newly secreted IgE reloads Fc-epsilon-RI."),
}


# ---------------------------------------------------------------------------
# Verified food-allergy trial anchors (what exists today, and what it is not)
# ---------------------------------------------------------------------------

OIT = {
    "burks_2012": {
        "citation": ("Burks AW et al. Oral immunotherapy for treatment of "
                     "egg allergy in children. N Engl J Med. 2012;367:233-43. "
                     "DOI 10.1056/NEJMoa1200435, PMID 22808958."),
        "n_oit": 40,
        "n_placebo": 15,
        "desensitized_pct": 75.0,
        "desensitized_n": "30/40",
        "su_pct": 27.5,
        "su_n": "11/40",
        "su_placebo_pct": 0.0,
        "su_placebo_n": "0/15",
        "su_washout": "4-6 weeks off therapy at 24 months",
    },
    "jones_2016": {
        "citation": ("Jones SM et al. Long-term treatment with egg oral "
                     "immunotherapy enhances sustained unresponsiveness "
                     "that persists after cessation of therapy. J Allergy "
                     "Clin Immunol. 2016;137(4):1117-1127.e10. DOI "
                     "10.1016/j.jaci.2015.12.1316, PMID 26924470, PMCID "
                     "PMC4826859."),
        "n_oit": 40,
        "su_by_year_4_pct": 50.0,
        "su_by_year_4_n": "20/40",
        # CORRECTED: an earlier research-model paste quoted "41% among
        # those treated past 2 years"; the abstract reports 50.0% (20/40)
        # SU by year 4. The 41% figure is not in the abstract.
        "not_adopted": ["41% SU among those treated past 2 years"],
    },
    "kim_2020": {
        "citation": ("Kim EH et al. Induction of sustained unresponsiveness "
                     "after egg oral immunotherapy compared to baked egg "
                     "therapy in children. J Allergy Clin Immunol. 2020;146:"
                     "851-862.e10. DOI 10.1016/j.jaci.2020.05.040, PMID "
                     "32535135."),
        "su_baked_tolerant_pct": 43.5,
        "su_baked_tolerant_n": "10/23",
        "su_baked_tolerant_control_pct": 11.1,
        "su_baked_tolerant_control_n": "3/27",
        "su_baked_reactive_pct": 17.9,
        "su_baked_reactive_n": "7/39",
        "su_washout": "8-10 weeks off therapy",
        "p": 0.009,
    },
    "premo_2025": {
        "citation": ("Lloyd M et al. Probiotic oral immunotherapy for egg "
                     "and milk allergy induces sustained unresponsiveness. "
                     "Pediatr Allergy Immunol. 2025;36:e70222. DOI "
                     "10.1111/pai.70222, PMID 41097819."),
        "design": "open-label (NOT placebo-controlled)",
        "n_egg": 20,
        "n_milk": 20,
        "su_egg_pct": 55,
        "su_egg_n": "11/20",
        "su_milk_pct": 50,
        "su_milk_n": "10/20",
        "su_washout": "8-week dietary exclusion washout",
        "moderate_severe_ae_egg_pct": 45,
        "moderate_severe_ae_milk_pct": 65,
        "completed_per_protocol_egg_pct": 45,
        "completed_per_protocol_milk_pct": 35,
    },
}

OUTMATCH = {
    "stage1": {
        "citation": ("Wood RA et al. Omalizumab for the Treatment of "
                     "Multiple Food Allergies. N Engl J Med. 2024;390:889-899. "
                     "DOI 10.1056/NEJMoa2312382, PMID 38407394. NCT03881696."),
        "milk_tolerated_ge_1000mg_pct": 66,
        "milk_tolerated_n": "25/38",
        "milk_placebo_pct": 10,
        "egg_tolerated_pct": "67-68",
        "egg_placebo_pct": 0,
        "threshold_mg": 1000,
        "weeks": "16-20",
        "fda_approval": "2024-02-16",
        "fda_scope": ("reduce Type I allergic reactions, including "
                      "anaphylaxis, from accidental exposure; ongoing "
                      "management, NOT a cure"),
    },
    "stage2": {
        "citation": ("Treatment of Multifood Allergy With Omalizumab or "
                     "Multiallergen Oral Immunotherapy: A Randomized "
                     "Clinical Trial. JAMA Pediatr. 2026;180:1067-1075. "
                     "DOI 10.1001/jamapediatrics.2026.2910, PMID 42507431. "
                     "NCT03881696."),
        "dose_ladder_mg": [444, 1044, 2044, 4044, 6044, 8044],
        # NOT adopted: the 72% vs 39% (>=444 mg) and 24% vs 10%
        # (>=8,044 mg) response percentages were reported by the research
        # model; the abstract text re-checked confirms the dose ladder
        # but the exact percentages were not re-verified from the abstract.
        "not_adopted": ["72% vs 39% tolerated >=444 mg (all 3 foods)",
                        "24% vs 10% tolerated >=8,044 mg"],
    },
}

REMIBRUTINIB = {
    "citation": "NCT07768371, 52-week Phase 3, Novartis.",
    "status": "RECRUITING (verified live 2026-11-30)",
    "phase": "PHASE3",
    "primary_outcome": ("tolerating a single oral dose of >=1,000 mg milk "
                        "or egg protein (2,044 mg cumulative) without "
                        "dose-limiting symptoms on DBPCFC at Week 24, "
                        "while taking daily remibrutinib"),
    "can_prove": "on-therapy accidental-exposure protection / threshold elevation",
    "cannot_prove": ("sustained unresponsiveness or a cure; BTK inhibition "
                     "is a reversible pharmacologic brake"),
}

LIGELIZUMAB = {
    "nct_phase3": "NCT04984876",
    "nct_extension": "NCT05678959",
    "status": "TERMINATED by sponsor (verified live 2026-11-30)",
    "milk_egg_data": "none published",
}

VIASKIN = {
    "citation": ("Petroni D et al. Varying Doses of Epicutaneous "
                 "Immunotherapy With Viaskin Milk vs Placebo in Children "
                 "With Cow's Milk Allergy. JAMA Pediatr. 2024;178:345-353. "
                 "DOI 10.1001/jamapediatrics.2023.6630, PMID 38407859. "
                 "NCT02223182."),
    "n": 198,
    "ages": "2-17 years",
    "responder_300ug_pct": 49.0,
    "responder_300ug_n": "24/49",
    "responder_placebo_pct": 30.2,
    "responder_placebo_n": "16/53",
    "p_overall": 0.09,
    "responder_ages_2_11_pct": 57.9,
    "responder_ages_2_11_n": "22/38",
    "responder_ages_2_11_placebo_pct": 32.5,
    "p_ages_2_11": 0.04,
    "su_data": "none (no sustained-unresponsiveness or cure data)",
}

ROSTRUM_2026 = {
    "citation": ("International perspective on obtaining disease "
                 "modification with food allergy therapies. J Allergy Clin "
                 "Immunol. 2026;158:1010-1017. PMID 42498123, DOI "
                 "10.1016/j.jaci.2026.07.007."),
    "finding": ("No single universal consensus definition or validated "
                "biomarker for disease modification exists yet."),
}

SAMPLE_SIZE = {
    # Binomial n = ceil(1.96^2 p(1-p) / d^2), computed by
    # required_n_normal below.
    "n_p_0_60_d_0_05": 369,   # B1/B2/B3 PASS proportion at +/-5 points
    "n_p_0_60_d_0_20": 24,    # B1 PASS proportion at +/-20 points
    "n_p_0_60_d_0_25": 15,    # B1 PASS proportion at +/-25 points (the Phase 2a arm size)
    "n_p_0_50_d_0_05": 385,   # B2/B3 50% PASS at +/-5 points
    "n_p_0_80_d_0_05": 246,   # B1 STRETCH 80% at +/-5 points
    "n_p_0_275_d_0_05": 307,  # Burks 2012 SU 27.5% at +/-5 points
    "wilson_hw_p_0_60_n_15": 0.22,  # Wilson 95% half-width, rounded
    "formula": "n = ceil(z^2 p(1-p) / d^2), z = 1.96",
}

MOUSE_GATE = {
    "model": ("Chronic-exposure murine anaphylaxis model (BALB/c or "
              "C3H/HeJ), sensitized to cow's milk beta-lactoglobulin/casein "
              "or hen's egg ovomucoid/ovalbumin over 15 weeks."),
    "arms": 4,
    "allergens": 2,
    "mice_total": (120, 160),
    "mice_per_group": (15, 20),
    "washout_weeks": 16,
    "gate_llpc_reduction_min": 0.90,
    "gate_mbc2_reduction_min": 0.90,
    "gate_ige_rebound": "undetectable allergen-specific IgE rebound during washout",
    "gate_anaphylaxis_protection_min": 0.80,
    "gate_temp_drop_max_c": 1.5,
    "gate_mcp1": "baseline mMCP-1",
    "gate_beats_controls": "outperform both single-depletion controls",
    "duration_months": (10, 12),
}

B1_SPEC = {
    "id": "HLTH-20149-B1",
    "name": "Finite dual-compartment immune reset (Strategy A)",
    "task": ("Finite dual-compartment immune reset for permanent, "
             "off-therapy tolerance in anaphylactic cow's milk and hen's "
             "egg allergy: anti-CD38 to clear bone-marrow IgE LLPCs plus "
             "deep anti-CD19 depletion to clear MBC2s, under mast-cell "
             "protection, followed by IL-4Ralpha-blocked oral tolerance "
             "repopulation, then complete cessation of all therapy."),
    "population": ("Adults 18-45 years with severe persistent cow's milk "
                   "or hen's egg anaphylaxis confirmed by baseline DBPCFC "
                   "reacting to <=100 mg protein. Two allergen cohorts "
                   "(milk, egg), n = 45 per cohort, 15 per arm."),
    "stage1_gate": ("Mouse gate (MOUSE_GATE) must pass before any human "
                    "trial is scored. No human trial of Strategy A for "
                    "food allergy exists today; the Phase 2a design is a "
                    "proposed benchmark, not a running study."),
    "stage2_arms": {
        "arm1_full_reset": ("Omalizumab mast-cell shield (Weeks -4 to 8), "
                            "four weekly anti-CD38 doses (Weeks 0-3), "
                            "finite 4-week CD19xCD3 T-cell engager step-up "
                            "(Weeks 1-4), anti-IL-4Ralpha (Weeks 8-34) "
                            "paired with finite oral milk or egg dosing "
                            "(Weeks 10-34, to 2 g protein/day), then "
                            "complete cessation; strict allergen avoidance "
                            "Months 9-21."),
        "arm2_single_compartment": ("Anti-CD19 depletion plus "
                                     "IL-4Ralpha/OIT without anti-CD38, to "
                                     "test whether LLPC clearance is "
                                     "strictly required."),
        "arm3_standard_active": ("Omalizumab-assisted finite OIT plus "
                                 "anti-IL-4Ralpha with no B-cell or "
                                 "plasma-cell depletion, identical 12-month "
                                 "off-therapy washout."),
    },
    "primary_endpoint": ("Proportion passing a double-blind, "
                         "placebo-controlled full-serving oral food "
                         "challenge (DBPCFC) at Month 21, after 12 full "
                         "months off all drugs and off daily allergen "
                         "dosing."),
    "serving_milk": "240 mL (1 cup) cow's milk, approximately 8 g milk protein",
    "serving_egg": "1 large lightly cooked hen's egg, approximately 6 g egg protein",
    "washout_months": 12,
    "success": {
        # PASS is Neon's falsifier inverted: >=60% pass AND >=35-point
        # margin over Arm 3. STRETCH (>=80%) is author-added, matching
        # the mouse gate's 80% anaphylaxis-protection bar.
        "pass_arm1_min": 0.60,
        "pass_margin_over_arm3_min_points": 35,
        "stretch_arm1_min": 0.80,
        "pass_rule": ("PASS: >=60% of Arm 1 passes the Month 21 "
                      "full-serving DBPCFC AND Arm 1 beats Arm 3 by >=35 "
                      "percentage points. STRETCH: >=80% of Arm 1 passes "
                      "with the same >=35-point margin."),
        "phase2a_precision": ("n = 15 per arm is a proof-of-concept size, "
                              "not a powered estimate: the Wilson 95% "
                              "half-width for p = 0.60 at n = 15 is ~0.22, "
                              "and n = 369 would be needed for +/-5 "
                              "points. Report the point estimate with its "
                              "95% CI; the falsifier is a decision rule, "
                              "not a powered estimate."),
    },
    "safety_bar": {
        "deaths_max": 0,
        "grade_ge3_crs_or_neurotoxicity_max": 0,
        "igg_min_mg_dl_by_month_9": 500,
        "naive_b_cell_repopulation_by_month_9": True,
        "serious_infection_max_pct": 10,
        "rule": ("Safety failure blocks a PASS regardless of efficacy."),
    },
    "falsifier": ("<60% of Arm 1 passes the Month 21 full-serving DBPCFC, "
                  "OR Arm 1 fails to beat Arm 3 by >=35 percentage "
                  "points, OR milk-/egg-specific IgE or MBC2 frequency "
                  "rebounds above 25% of baseline during the 12-month "
                  "washout."),
    "biggest_failure_mode": ("Surviving gut-resident Th2/Tfh13 memory T "
                             "cells re-polarize newly emerging naive B "
                             "cells back into MBC2s once milk or egg is "
                             "eaten off therapy."),
}

B2_SPEC = {
    "id": "HLTH-20149-B2",
    "name": "CD22-STALs plus IL-4Ralpha and CD38 blockade (Strategy C)",
    "task": ("Finite CD22-engaging milk/egg STALs (Siglec-engaging "
             "tolerance-inducing antigenic liposomes co-displaying "
             "high-affinity human CD22 ligands and major milk Bos d 8/5 "
             "or egg Gal d 1/2 proteins) with transient IL-4Ralpha "
             "blockade and a short anti-CD38 pulse, then stop all therapy."),
    "stage1": ("Humanized-immune-system (HIS) mouse engrafted with PBMCs "
               "and bone marrow cells from milk- or egg-anaphylactic "
               "donors, then a randomized Phase 2a human trial (n = 45 per "
               "allergen cohort, same entry criteria as B1)."),
    "stage2_arms": {
        "arm1_full_regimen": ("Anti-IL-4Ralpha (Weeks 0-16), four weekly "
                              "anti-CD38 doses (Weeks 0-3), biweekly IV "
                              "milk- or egg-specific human CD22-STALs "
                              "(Weeks 2-12), then complete cessation and "
                              "strict avoidance Months 4-16."),
        "arm2_antigen_only": ("Identical anti-IL-4Ralpha and anti-CD38 "
                              "plus antigen liposomes lacking the CD22 "
                              "ligand."),
        "arm3_depletion_only": ("Anti-IL-4Ralpha and anti-CD38 plus empty "
                                "CD22-ligand liposomes without allergen."),
    },
    "primary_endpoint": ("Passing the full-serving DBPCFC (240 mL cow's "
                         "milk, ~8 g protein, or 1 large hen's egg, ~6 g "
                         "protein) at Month 16 after a 12-month "
                         "off-therapy washout."),
    "washout_months": 12,
    "success": {
        "pass_arm1_min": 0.50,
        "pass_mbc2_drop_min": 0.90,
        "pass_mbc2_drop_by_week": 16,
        "stretch_arm1_min": 0.60,
        "pass_rule": ("PASS: >=50% of Arm 1 passes the Month 16 "
                      "full-serving DBPCFC AND milk-/egg-specific MBC2s "
                      "drop >=90% by Week 16 vs Arm 2. STRETCH: >=60% "
                      "pass."),
    },
    "safety_bar": {
        "grade_ge3_infusion_anaphylaxis_max_pct": 0,
        "prescreen": "basophil activation test against the nanoparticle formulation",
        "deaths_max": 0,
        "serious_infection_max_pct": 10,
    },
    "falsifier": ("STAL infusion triggers anaphylaxis in >10% of subjects "
                  "despite Fc-epsilon-RI/IL-4Ralpha shielding, OR "
                  "milk-/egg-specific MBC2s fail to drop by >=90% in "
                  "blood/lymph-node sampling by Week 16 compared with "
                  "Arm 2, OR <50% of Arm 1 passes the Month 16 "
                  "full-serving DBPCFC."),
    "biggest_failure_mode": ("Human class-switched MBC2s may resist "
                             "CD22-induced apoptosis, and high-titer "
                             "circulating allergen-specific IgG/IgE could "
                             "opsonize and clear the nanoparticles before "
                             "they reach lymph-node MBC2s."),
}

B3_SPEC = {
    "id": "HLTH-20149-B3",
    "name": "Shielded allergen-bait CAAR-T plus anti-CD38 (Strategy B)",
    "task": ("Strip mast-cell-bound and circulating IgE (short-course "
             "Fc-epsilon-RI-disruptor antibody or omalizumab plus "
             "plasmapheresis), infuse autologous T cells engineered with "
             "a multivalent chimeric autoantibody receptor (CAAR) "
             "displaying conformational B-cell epitopes of major "
             "persistent milk (Bos d 8, Bos d 5) or egg (Gal d 1, Gal d 2) "
             "allergens to kill only allergen-specific MBC2s, paired with "
             "a brief anti-CD38 pulse to eliminate BCR-low bone marrow "
             "IgE LLPCs."),
    "primary_endpoint": ("Passing the full-serving DBPCFC (240 mL cow's "
                         "milk, ~8 g protein, or 1 large hen's egg, ~6 g "
                         "protein) after a 12-month off-therapy washout."),
    "washout_months": 12,
    "success": {
        "pass_arm1_min": 0.50,
        "stretch_arm1_min": 0.60,
        "pass_rule": ("PASS: >=50% passes the full-serving DBPCFC after "
                      "a 12-month off-therapy washout. STRETCH: >=60%."),
    },
    "falsifier": ("<50% passes the full-serving DBPCFC after the 12-month "
                  "washout, OR post-treatment MBC2 repertoire analysis "
                  "shows surviving clones against epitopes not displayed "
                  "on the CAAR (polyclonal epitope escape)."),
    "biggest_failure_mode": ("Polyclonal epitope escape: cow's milk and "
                             "hen's egg allergies target multiple proteins "
                             "and diverse linear and conformational "
                             "epitopes, so any MBC2 clone recognizing an "
                             "unrepresented epitope survives and "
                             "regenerates anaphylactic IgE."),
}

HONEST_SCOPING = {
    "hypothesis_reservoirs": (
        "The milk/egg-specific MBC2 and bone-marrow IgE LLPC reservoirs "
        "are a HYPOTHESIS: Koenig et al. 2024 shows MBC2 in peanut allergy "
        "and allergic rhinitis, Asrat et al. 2020 shows LLPCs after chronic "
        "HDM exposure in mice plus IgE+ plasma cells in human allergic bone "
        "marrow. Direct clonal lineage tracing of milk- and egg-specific "
        "MBC2 and bone-marrow LLPC reservoirs remains incomplete."),
    "no_human_trial": (
        "No human trial of Strategy A for food allergy exists; the Phase "
        "2a design is a proposed benchmark, not a running study."),
    "risks_serious": (
        "The risks are serious (B-cell aplasia, hypogammaglobulinemia, "
        "infection, cytokine release syndrome); the safety bar is part of "
        "the spec, not an afterthought, and a safety failure blocks a "
        "PASS regardless of efficacy."),
    "biggest_failure_mode": B1_SPEC["biggest_failure_mode"],
    "population_tension": (
        "The source paper (van Ree 2021) reports efficacy is better when "
        "treatment is given to children than to adults and that very early "
        "AIT may be the most promising path forward. B1's Phase 2a is "
        "adults 18-45 as a proof-of-concept (adult depletion safety data "
        "exist from autoimmunity); pediatric translation is a separate "
        "benchmark question, not scored here."),
    "source_gap_anchor": (
        "Van Ree 2021, treatment section: sustained efficacy upon "
        "termination of treatment is the exception rather than the rule. "
        "That sentence is the exact gap B1 formalizes."),
}

EXECUTABILITY = (
    "B1 has no Stage 1 data gate of the registry kind: the mouse gate "
    "uses a chronic-exposure murine anaphylaxis model that any equipped "
    "immunology lab can run (no governed-access dataset, no credentialing "
    "gate). The human Stage 2 requires a trial network, GMP cell-therapy "
    "manufacturing for the engager arm, and funding; it is not executable "
    "by an unaffiliated contributor. The gate blocks execution, it does "
    "not falsify the science.")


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
    if entry.get("id") != "HLTH-20149":
        problems.append("id mismatch")
    if entry.get("verification", {}).get("tier") != "tier3_hybrid_lab":
        problems.append("tier mismatch")
    if entry.get("verification", {}).get("adapter") != "protocol_peer_review":
        problems.append("adapter mismatch")
    if entry.get("verification", {}).get("verifier_repo") != "verifiers/pending/hlth-20149":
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
            ["git", "ls-tree", commit, "verifiers/pending/hlth-20149"],
            cwd=repo_root, capture_output=True, text=True, timeout=30)
    except (subprocess.SubprocessError, OSError):
        return None
    if out.returncode != 0:
        return None
    return bool(out.stdout.strip())


def catalog_entry_in_tree(repo_root, commit=PINNED_COMMIT):
    """Load the HLTH-20149 entry from the shard file at the pinned commit.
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
        if isinstance(item, dict) and item.get("id") == "HLTH-20149":
            return item
    return None


def live_openalex_cited_by(doi=SOURCE_DOI, timeout=30):
    """Live OpenAlex cited_by_count for the source paper, or None if the
    API is unreachable. Never raises for network failures."""
    url = f"https://api.openalex.org/works/doi:{doi}"
    req = urllib.request.Request(url, headers={"User-Agent": "hlth-20149-audit/1"})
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
    check("pinned_entry_id", snap["pinned_catalog_entry"].get("id") == "HLTH-20149")
    check("pinned_entry_no_verifier_impl",
          snap.get("verifier_path_exists_at_pinned_commit") is False)
    check("pinned_commit_is_upstream_main",
          snap.get("pinned_commit") == PINNED_COMMIT)
    check("pinned_entry_checks_clean", check_pinned_entry(snap) == [])
    check("pinned_entry_statement_is_boilerplate",
          "Ready for anti-loophole formalization" in
          snap["pinned_catalog_entry"].get("statement", "")
          and "baseline" not in snap["pinned_catalog_entry"].get("statement", ""))

    # --- T2: source paper facts (van Ree 2021, read in full from PMC) ---
    check("van_ree_single_author", VAN_REE["author"] == "van Ree R (sole author)")
    check("van_ree_editorial_type", VAN_REE["article_type"] == "editorial")
    check("van_ree_journal_volume_article",
          VAN_REE["journal"] == "Frontiers in Allergy"
          and VAN_REE["volume"] == 2
          and VAN_REE["article_number"] == "668479")
    check("van_ree_pmid_pmcid",
          VAN_REE["pmid"] == 35387012 and VAN_REE["pmcid"] == "PMC8974708")
    check("van_ree_31_references", VAN_REE["references_count"] == 31)
    check("van_ree_four_challenge_areas",
          len(VAN_REE["challenge_areas"]) == 4
          and "treatment" in VAN_REE["challenge_areas"][2])
    check("van_ree_five_open_questions",
          len(VAN_REE["open_questions"]) == 5
          and "Which new-borns to select" in VAN_REE["open_questions"][3])
    check("van_ree_sustained_efficacy_quote",
          "exception rather than the rule" in VAN_REE["sustained_efficacy_quote"]
          and "sustained efficacy" in VAN_REE["sustained_efficacy_quote"])
    check("van_ree_route_open_quote",
          "still an open question" in VAN_REE["route_open_quote"])
    check("van_ree_children_better_quote",
          "better when treatment is given to children" in VAN_REE["children_better_quote"])
    check("van_ree_only_authorized_ait_peanut",
          VAN_REE["only_authorized_ait"] == "OIT for peanut (as of 2021)")
    check("van_ree_gold_standard_dbpcfc",
          "DBPCFC" in VAN_REE["gold_standard_diagnosis"])
    check("catalog_cited_by_6", CATALOG_CITED_BY == 6)

    # --- T3: sample-size arithmetic (binomial formula, computed) ---
    check("sample_n_p_0_60_d_005", required_n_normal(0.60, 0.05) == 369
          and required_n_normal(0.60, 0.05) == SAMPLE_SIZE["n_p_0_60_d_0_05"])
    check("sample_n_p_0_60_d_020", required_n_normal(0.60, 0.20) == 24
          and required_n_normal(0.60, 0.20) == SAMPLE_SIZE["n_p_0_60_d_0_20"])
    check("sample_n_p_0_60_d_025", required_n_normal(0.60, 0.25) == 15
          and required_n_normal(0.60, 0.25) == SAMPLE_SIZE["n_p_0_60_d_0_25"])
    check("sample_n_p_0_50_d_005", required_n_normal(0.50, 0.05) == 385
          and required_n_normal(0.50, 0.05) == SAMPLE_SIZE["n_p_0_50_d_0_05"])
    check("sample_n_p_0_80_d_005", required_n_normal(0.80, 0.05) == 246
          and required_n_normal(0.80, 0.05) == SAMPLE_SIZE["n_p_0_80_d_0_05"])
    check("sample_n_p_0_275_d_005", required_n_normal(0.275, 0.05) == 307
          and required_n_normal(0.275, 0.05) == SAMPLE_SIZE["n_p_0_275_d_0_05"])
    check("sample_wilson_hw_p_060_n_15_about_022",
          0.20 < wilson_half_width(0.60, 15) < 0.25
          and round(wilson_half_width(0.60, 15), 2) == SAMPLE_SIZE["wilson_hw_p_0_60_n_15"])
    check("sample_wilson_hw_shrinks_with_n",
          wilson_half_width(0.60, 369) < wilson_half_width(0.60, 15)
          and wilson_half_width(0.60, 369) <= 0.05)
    check("sample_n_decreases_toward_extremes",
          required_n_normal(0.60, 0.05) > required_n_normal(0.80, 0.05))
    check_raises("sample_p_out_of_range",
                 lambda: required_n_normal(1.0, 0.05), ValueError,
                 match="in (0, 1)")
    check_raises("sample_half_width_nonpositive",
                 lambda: required_n_wilson(0.60, 0), ValueError,
                 match="positive")

    # --- T4: Koenig MBC2 ---
    check("koenig_pmid_38324637", "38324637" in KOENIG["citation"])
    check("koenig_doi", "10.1126/scitranslmed.adi0944" in KOENIG["citation"])
    check("koenig_journal_year",
          "Sci Transl Med. 2024" in KOENIG["citation"])
    check("koenig_mbc2_phenotype",
          "CD23" in KOENIG["population"] and "IL-4Ralpha" in KOENIG["population"]
          and "CD32" in KOENIG["population"])
    check("koenig_igE_memory_reservoir",
          "germline IGHE" in KOENIG["finding"]
          and "IgE plasma cells" in KOENIG["finding"])
    check("koenig_scope_peanut_rhinitis",
          "peanut" in KOENIG["scope"])
    check("koenig_milk_egg_is_hypothesis",
          KOENIG["milk_egg_transfer"] == "HYPOTHESIS, not established")

    # --- T5: Asrat LLPC ---
    check("asrat_pmid_31924685", "31924685" in ASRAT["citation"])
    check("asrat_doi", "10.1126/sciimmunol.aav8402" in ASRAT["citation"])
    check("asrat_journal_year", "Sci Immunol. 2020" in ASRAT["citation"])
    check("asrat_bone_marrow_llpc",
          "bone marrow" in ASRAT["finding"]
          and "anaphylaxis" in ASRAT["finding"])
    check("asrat_sequential_switch_igg1",
          "IgG1" in ASRAT["finding"])
    check("asrat_mouse_allergen_hdm",
          ASRAT["mouse_allergen"] == "house dust mite (HDM)")
    check("asrat_human_bm_evidence",
          "human allergic" in ASRAT["human_evidence"])
    check("asrat_milk_egg_is_hypothesis",
          ASRAT["milk_egg_transfer"] == "HYPOTHESIS, not established")

    # --- T6: Muller 2024 + CASTLE (CAR-T in autoimmunity) ---
    check("muller_2024_neJM_390_687",
          "N Engl J Med. 2024;390(8):687-700" in MULLER_2024["citation"])
    check("muller_2024_pmid_38381673", "38381673" in MULLER_2024["citation"])
    check("muller_2024_doi", "10.1056/NEJMoa2308917" in MULLER_2024["citation"])
    check("muller_2024_autoimmune_not_food",
          MULLER_2024["field"] == "autoimmune disease (NOT food allergy)")
    check("muller_2024_drug_free_remission",
          "drug-free remission" in MULLER_2024["finding"])
    check("castle_phase_1_2_basket",
          CASTLE["design"] == "phase 1/2 basket trial"
          and "41501497" in CASTLE["citation"])
    check("castle_doi", "10.1038/s41591-025-04185-6" in CASTLE["citation"])
    check("castle_nat_med_2026",
          "Nat Med. 2026;32(3):1142-1151" in CASTLE["citation"])

    # --- T7: Ostendorf daratumumab ---
    check("ostendorf_neJM_383_1149",
          "N Engl J Med. 2020;383(12):1149-1155" in OSTENDORF["citation"])
    check("ostendorf_pmid_32937047", "32937047" in OSTENDORF["citation"])
    check("ostendorf_doi", "10.1056/NEJMoa2023325" in OSTENDORF["citation"])
    check("ostendorf_depletes_plasma_cells",
          "plasma cells" in OSTENDORF["finding"]
          and "daratumumab" in OSTENDORF["finding"].lower())
    check("ostendorf_autoimmune_not_food",
          OSTENDORF["field"] == "autoimmune disease (NOT food allergy)")

    # --- T8: Ellebrecht CAAR-T ---
    check("ellebrecht_science_353_179",
          "Science. 2016;353(6295):179-84" in ELLEBRECHT["citation"])
    check("ellebrecht_pmid_27365313", "27365313" in ELLEBRECHT["citation"])
    check("ellebrecht_doi", "10.1126/science.aaf6756" in ELLEBRECHT["citation"])
    check("ellebrecht_preclinical_only",
          ELLEBRECHT["stage"] == "preclinical (NOT human)")
    check("ellebrecht_dsg3_caar",
          "Dsg3" in ELLEBRECHT["finding"]
          and "BCR" in ELLEBRECHT["finding"])

    # --- T9: Orgel STALs ---
    check("orgel_jaci_139_366",
          "J Allergy Clin Immunol. 2017;139(1):366-369.e2" in ORGEL["citation"])
    check("orgel_pmid_27554819", "27554819" in ORGEL["citation"])
    check("orgel_doi", "10.1016/j.jaci.2016.06.053" in ORGEL["citation"])
    check("orgel_mouse_only", ORGEL["stage"] == "mouse (NOT human)")
    check("orgel_peanut_ara_h2",
          "Ara h 2" in ORGEL["finding"]
          and "peanut" in ORGEL["allergen"])

    # --- T10: Erives IgE disruptor ---
    check("erives_doi", "10.64898/2026.11.09.765431" in ERIVES["citation"])
    check("erives_20_of_91_active",
          ERIVES["designs_active"] == 20
          and ERIVES["designs_characterized"] == 91)
    check("erives_3_variants_beat_omalizumab",
          ERIVES["variants_beating_omalizumab"] == 3)
    check("erives_dose_range_25_400",
          ERIVES["dose_titration_nm"] == (25, 400))
    check("erives_anchor_affinity_range",
          ERIVES["anchor_affinity_nm"] == (3.4, 235))
    check("erives_lab_stage_only",
          "lab-stage only" in ERIVES["stage"]
          and "no live-cell" in ERIVES["stage"])
    check("erives_limitation_memory_b_cells",
          "memory B cells" in ERIVES["limitation"])

    # --- T11: OIT sustained-unresponsiveness anchors ---
    check("burks_27_5_su_11_of_40",
          OIT["burks_2012"]["su_pct"] == 27.5
          and OIT["burks_2012"]["su_n"] == "11/40")
    check("burks_75_desensitized_30_of_40",
          OIT["burks_2012"]["desensitized_pct"] == 75.0
          and OIT["burks_2012"]["desensitized_n"] == "30/40")
    check("burks_placebo_0_of_15",
          OIT["burks_2012"]["su_placebo_pct"] == 0.0
          and OIT["burks_2012"]["su_placebo_n"] == "0/15")
    check("burks_washout_4_6_weeks",
          "4-6 weeks" in OIT["burks_2012"]["su_washout"])
    check("jones_50_su_by_year_4",
          OIT["jones_2016"]["su_by_year_4_pct"] == 50.0
          and OIT["jones_2016"]["su_by_year_4_n"] == "20/40")
    check("jones_41pct_not_adopted",
          "41%" in " ".join(OIT["jones_2016"]["not_adopted"]))
    check("kim_43_5_vs_11_1",
          OIT["kim_2020"]["su_baked_tolerant_pct"] == 43.5
          and OIT["kim_2020"]["su_baked_tolerant_n"] == "10/23"
          and OIT["kim_2020"]["su_baked_tolerant_control_pct"] == 11.1)
    check("kim_baked_reactive_17_9",
          OIT["kim_2020"]["su_baked_reactive_pct"] == 17.9
          and OIT["kim_2020"]["su_baked_reactive_n"] == "7/39")
    check("kim_washout_8_10_weeks",
          "8-10 weeks" in OIT["kim_2020"]["su_washout"])
    check("premo_open_label_not_placebo",
          PREMO_DESIGN_OPEN_LABEL := (OIT["premo_2025"]["design"] == "open-label (NOT placebo-controlled)"))
    check("premo_su_55_egg_50_milk",
          OIT["premo_2025"]["su_egg_pct"] == 55
          and OIT["premo_2025"]["su_egg_n"] == "11/20"
          and OIT["premo_2025"]["su_milk_pct"] == 50
          and OIT["premo_2025"]["su_milk_n"] == "10/20")
    check("premo_n_20_per_arm",
          OIT["premo_2025"]["n_egg"] == 20
          and OIT["premo_2025"]["n_milk"] == 20)
    check("premo_ae_45_65",
          OIT["premo_2025"]["moderate_severe_ae_egg_pct"] == 45
          and OIT["premo_2025"]["moderate_severe_ae_milk_pct"] == 65)
    check("premo_completion_45_35",
          OIT["premo_2025"]["completed_per_protocol_egg_pct"] == 45
          and OIT["premo_2025"]["completed_per_protocol_milk_pct"] == 35)
    check("premo_washout_8_weeks",
          "8-week" in OIT["premo_2025"]["su_washout"])

    # --- T12: OUtMATCH + FDA approval ---
    check("outmatch_stage1_66_milk",
          OUTMATCH["stage1"]["milk_tolerated_ge_1000mg_pct"] == 66
          and OUTMATCH["stage1"]["milk_tolerated_n"] == "25/38")
    check("outmatch_stage1_egg_67_68_vs_0",
          OUTMATCH["stage1"]["egg_tolerated_pct"] == "67-68"
          and OUTMATCH["stage1"]["egg_placebo_pct"] == 0)
    check("outmatch_stage1_threshold_1000mg",
          OUTMATCH["stage1"]["threshold_mg"] == 1000)
    check("outmatch_stage1_pmid_38407394",
          "38407394" in OUTMATCH["stage1"]["citation"])
    check("outmatch_fda_approval_2024_02_16",
          OUTMATCH["stage1"]["fda_approval"] == "2024-02-16")
    check("outmatch_fda_not_a_cure",
          "NOT a cure" in OUTMATCH["stage1"]["fda_scope"])
    check("outmatch_stage2_pmid_42507431",
          "42507431" in OUTMATCH["stage2"]["citation"])
    check("outmatch_stage2_dose_ladder",
          OUTMATCH["stage2"]["dose_ladder_mg"] == [444, 1044, 2044, 4044, 6044, 8044])
    check("outmatch_stage2_pct_not_adopted",
          "72%" in " ".join(OUTMATCH["stage2"]["not_adopted"]))

    # --- T13: remibrutinib / ligelizumab / Viaskin ---
    check("remibrutinib_recruiting_phase3",
          "RECRUITING" in REMIBRUTINIB["status"]
          and REMIBRUTINIB["phase"] == "PHASE3")
    check("remibrutinib_nct07768371",
          "NCT07768371" in REMIBRUTINIB["citation"])
    check("remibrutinib_endpoint_1000mg_week24",
          ">=1,000 mg" in REMIBRUTINIB["primary_outcome"]
          and "Week 24" in REMIBRUTINIB["primary_outcome"])
    check("remibrutinib_cannot_prove_cure",
          "cannot_prove" in REMIBRUTINIB
          and "cure" in REMIBRUTINIB["cannot_prove"])
    check("ligelizumab_terminated",
          "TERMINATED" in LIGELIZUMAB["status"]
          and LIGELIZUMAB["nct_phase3"] == "NCT04984876")
    check("ligelizumab_no_milk_egg_data",
          LIGELIZUMAB["milk_egg_data"] == "none published")
    check("viaskin_responder_49_vs_30",
          VIASKIN["responder_300ug_pct"] == 49.0
          and VIASKIN["responder_placebo_pct"] == 30.2
          and VIASKIN["p_overall"] == 0.09)
    check("viaskin_n_198", VIASKIN["n"] == 198)
    check("viaskin_no_su_data",
          VIASKIN["su_data"] == "none (no sustained-unresponsiveness or cure data)")

    # --- T14: B1 specification ---
    check("b1_id", B1_SPEC["id"] == "HLTH-20149-B1")
    check("b1_population_adults_18_45",
          "18-45" in B1_SPEC["population"]
          and "<=100 mg" in B1_SPEC["population"])
    check("b1_two_cohorts_45_each_15_per_arm",
          "n = 45 per cohort" in B1_SPEC["population"]
          and "15 per arm" in B1_SPEC["population"])
    check("b1_stage1_gate_required",
          "must pass" in B1_SPEC["stage1_gate"]
          and "No human trial" in B1_SPEC["stage1_gate"])
    check("b1_arm1_full_reset_components",
          "anti-CD38" in B1_SPEC["stage2_arms"]["arm1_full_reset"]
          and "CD19xCD3" in B1_SPEC["stage2_arms"]["arm1_full_reset"]
          and "anti-IL-4Ralpha" in B1_SPEC["stage2_arms"]["arm1_full_reset"]
          and "2 g protein/day" in B1_SPEC["stage2_arms"]["arm1_full_reset"])
    check("b1_arm2_tests_llpc_requirement",
          "without anti-CD38" in B1_SPEC["stage2_arms"]["arm2_single_compartment"])
    check("b1_arm3_no_depletion",
          "no B-cell" in B1_SPEC["stage2_arms"]["arm3_standard_active"])
    check("b1_endpoint_month21_full_serving",
          "Month 21" in B1_SPEC["primary_endpoint"]
          and "12 full months off" in B1_SPEC["primary_endpoint"])
    check("b1_serving_milk_8g",
          "240 mL" in B1_SPEC["serving_milk"]
          and "8 g" in B1_SPEC["serving_milk"])
    check("b1_serving_egg_6g",
          "6 g" in B1_SPEC["serving_egg"])
    check("b1_washout_12_months", B1_SPEC["washout_months"] == 12)
    check("b1_pass_60_and_35_margin",
          B1_SPEC["success"]["pass_arm1_min"] == 0.60
          and B1_SPEC["success"]["pass_margin_over_arm3_min_points"] == 35)
    check("b1_stretch_80",
          B1_SPEC["success"]["stretch_arm1_min"] == 0.80)
    check("b1_phase2a_precision_wide_ci",
          "~0.22" in B1_SPEC["success"]["phase2a_precision"]
          and "369" in B1_SPEC["success"]["phase2a_precision"])
    check("b1_safety_bar_zero_deaths_zero_crs",
          B1_SPEC["safety_bar"]["deaths_max"] == 0
          and B1_SPEC["safety_bar"]["grade_ge3_crs_or_neurotoxicity_max"] == 0)
    check("b1_safety_bar_igg_500",
          B1_SPEC["safety_bar"]["igg_min_mg_dl_by_month_9"] == 500)
    check("b1_safety_bar_infection_10pct",
          B1_SPEC["safety_bar"]["serious_infection_max_pct"] == 10)
    check("b1_safety_blocks_pass",
          "blocks a PASS" in B1_SPEC["safety_bar"]["rule"])
    check("b1_falsifier_three_parts",
          "<60%" in B1_SPEC["falsifier"]
          and ">=35" in B1_SPEC["falsifier"]
          and "25%" in B1_SPEC["falsifier"])
    check("b1_failure_mode_th2_tfh13",
          "Th2/Tfh13" in B1_SPEC["biggest_failure_mode"])

    # --- T15: B2 specification ---
    check("b2_id", B2_SPEC["id"] == "HLTH-20149-B2")
    check("b2_his_mouse_first",
          "HIS" in B2_SPEC["stage1"])
    check("b2_endpoint_month16",
          "Month 16" in B2_SPEC["primary_endpoint"])
    check("b2_washout_12_months", B2_SPEC["washout_months"] == 12)
    check("b2_pass_50_and_mbc2_90_by_week16",
          B2_SPEC["success"]["pass_arm1_min"] == 0.50
          and B2_SPEC["success"]["pass_mbc2_drop_min"] == 0.90
          and B2_SPEC["success"]["pass_mbc2_drop_by_week"] == 16)
    check("b2_stretch_60",
          B2_SPEC["success"]["stretch_arm1_min"] == 0.60)
    check("b2_falsifier_three_parts",
          ">10%" in B2_SPEC["falsifier"]
          and ">=90%" in B2_SPEC["falsifier"]
          and "<50%" in B2_SPEC["falsifier"])
    check("b2_safety_zero_infusion_anaphylaxis",
          B2_SPEC["safety_bar"]["grade_ge3_infusion_anaphylaxis_max_pct"] == 0)
    check("b2_failure_mode_cd22_resistance",
          "CD22" in B2_SPEC["biggest_failure_mode"])

    # --- T16: B3 specification ---
    check("b3_id", B3_SPEC["id"] == "HLTH-20149-B3")
    check("b3_caar_epitopes_bos_d_gal_d",
          "Bos d 8" in B3_SPEC["task"]
          and "Gal d 1" in B3_SPEC["task"])
    check("b3_shield_disruptor_plasmapheresis",
          "plasmapheresis" in B3_SPEC["task"])
    check("b3_washout_12_months", B3_SPEC["washout_months"] == 12)
    check("b3_pass_50_stretch_60",
          B3_SPEC["success"]["pass_arm1_min"] == 0.50
          and B3_SPEC["success"]["stretch_arm1_min"] == 0.60)
    check("b3_falsifier_epitope_escape",
          "epitope escape" in B3_SPEC["falsifier"])
    check("b3_failure_mode_polyclonal",
          "Polyclonal" in B3_SPEC["biggest_failure_mode"])

    # --- T17: mouse Stage 1 gate ---
    check("mouse_4_arms_2_allergens",
          MOUSE_GATE["arms"] == 4 and MOUSE_GATE["allergens"] == 2)
    check("mouse_120_160_total_15_20_per_group",
          MOUSE_GATE["mice_total"] == (120, 160)
          and MOUSE_GATE["mice_per_group"] == (15, 20)
          and MOUSE_GATE["mice_total"][0] // (MOUSE_GATE["arms"] * MOUSE_GATE["allergens"]) == 15
          and MOUSE_GATE["mice_total"][1] // (MOUSE_GATE["arms"] * MOUSE_GATE["allergens"]) == 20)
    check("mouse_washout_16_weeks", MOUSE_GATE["washout_weeks"] == 16)
    check("mouse_gate_90pct_llpc_mbc2",
          MOUSE_GATE["gate_llpc_reduction_min"] == 0.90
          and MOUSE_GATE["gate_mbc2_reduction_min"] == 0.90)
    check("mouse_gate_ige_rebound_undetectable",
          "undetectable" in MOUSE_GATE["gate_ige_rebound"])
    check("mouse_gate_80pct_protection",
          MOUSE_GATE["gate_anaphylaxis_protection_min"] == 0.80)
    check("mouse_gate_temp_drop_1_5c",
          MOUSE_GATE["gate_temp_drop_max_c"] == 1.5)
    check("mouse_gate_beats_single_depletion",
          "single-depletion" in MOUSE_GATE["gate_beats_controls"])
    check("mouse_duration_10_12_months",
          MOUSE_GATE["duration_months"] == (10, 12))

    # --- T18: honest scoping ---
    check("scope_hypothesis_reservoirs",
          "HYPOTHESIS" in HONEST_SCOPING["hypothesis_reservoirs"]
          and "lineage tracing" in HONEST_SCOPING["hypothesis_reservoirs"])
    check("scope_no_human_trial",
          "No human trial" in HONEST_SCOPING["no_human_trial"])
    check("scope_risks_serious",
          "serious" in HONEST_SCOPING["risks_serious"]
          and "blocks a PASS" in HONEST_SCOPING["risks_serious"])
    check("scope_failure_mode_kept",
          HONEST_SCOPING["biggest_failure_mode"] == B1_SPEC["biggest_failure_mode"])
    check("scope_population_tension_children",
          "children" in HONEST_SCOPING["population_tension"]
          and "separate" in HONEST_SCOPING["population_tension"])
    check("scope_source_gap_anchor",
          "exception rather than the rule" in HONEST_SCOPING["source_gap_anchor"])

    # --- T19: citation and executability ---
    check("citation_doi_pmid_pmcid",
          SOURCE_DOI in SOURCE_CITATION
          and "35387012" in SOURCE_CITATION
          and "PMC8974708" in SOURCE_CITATION)
    check("citation_journal_volume_article",
          "Front Allergy. 2021;2:668479" in SOURCE_CITATION)
    check("rostrum_2026_no_consensus_definition",
          "42498123" in ROSTRUM_2026["citation"]
          and "No single universal consensus definition" in ROSTRUM_2026["finding"])
    check("executability_mouse_gate_no_registry",
          "no governed-access dataset" in EXECUTABILITY
          and "trial network" in EXECUTABILITY)
    check("executability_blocks_execution_not_science",
          "blocks execution" in EXECUTABILITY
          and "does not falsify the science" in EXECUTABILITY)

    return results


def self_test():
    """Git-backed self-test: build a temp repo, commit a verifier file, and
    confirm verifier_present_in_tree flips from False to True; also confirm a
    bogus commit returns None."""
    import tempfile
    tmp = tempfile.mkdtemp(prefix="hlth-20149-selftest-")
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
        os.makedirs(os.path.join(tmp, "verifiers", "pending", "hlth-20149"),
                    exist_ok=True)
        open(os.path.join(tmp, "verifiers", "pending", "hlth-20149",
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
    parser = argparse.ArgumentParser(description="HLTH-20149 spec audit")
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

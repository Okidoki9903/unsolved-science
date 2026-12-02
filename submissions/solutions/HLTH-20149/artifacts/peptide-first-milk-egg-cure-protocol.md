# Can a finite peptide treatment produce six-month remission of both milk and egg allergy in adults?

**HLTH-20149 · Clinical prediction · cmcalebm-blip · 2 December 2026**

The proposed test asks whether more adults can eat an ordinary serving of **both** foods after a finite course of milk- and egg-specific peptides and six months without maintenance exposure. The unit of success is one person passing both challenges. This is a prediction for one IgE-mediated adult population within a broad food-allergy catalog entry. No participants, candidate product, or trial results are submitted.

## What motivates the prediction

| Evidence | Observed result | Inference for this proposal |
|---|---|---|
| Voskamp et al., phase 1 peanut peptide study, PMID 38112286 | Human basophil testing and a small adult safety study support evaluating this mode of antigen presentation. | Each new milk and egg formulation needs its own safety and recognition data. |
| Aravax, PVX108 pediatric peanut phase 2, NCT05621317, sponsor report of 12 November 2026 | At month 12, the higher-dose and placebo arms showed 2.4-fold and 1.2-fold changes in maximum tolerated dose. The sponsor describes persistence at month 18 without reporting an arm-level effect estimate or uncertainty for that visit. | A shift in peanut reaction threshold motivates testing a peptide approach. It supplies neither an adult dual-remission rate nor a control rate for powering this study. |
| Wood et al., randomized milk oral immunotherapy study, PMID 26581915 | Adding omalizumab improved dosing safety. After withdrawal, 48.1% versus 35.7% achieved sustained unresponsiveness (P = 0.42). | Safety during treatment and remission after withdrawal require separate comparisons. The durability estimate leaves room for benefit or harm. |
| Lloyd et al., PREMO, PMID 41097819 | After eight weeks of avoidance, 11/20 children in the egg cohort and 10/20 in the milk cohort passed. Each cohort received an open-label intervention. | Separate cohorts cannot estimate how often the same adult passes both foods. Multiplying their rates would assume independence and transportability. |

The biological hypothesis is that peptide presentation changes allergen-specific T-cell help enough to reduce reactions to whole foods. Persistent IgE-producing cells, incomplete recognition across participants, or a response that fades during avoidance could each defeat it. A candidate might cover caseins and whey for milk and ovomucoid and ovalbumin for egg. These are target families only. The proposed experiment addresses a separate question from the immune-depletion strategy in PR #2104.

## Candidate status — 2 December 2026 (IgE-mask correction)

The prediction above is unchanged. The candidate set is not: a correction to the egg IgE-avoidance mask held all three shortlisted egg peptides, and the effective shortlist is now zero.

**How the shortlist was built.** An in-silico screen scored 876 sliding 15-mers over four mature allergen chains (Bos d 9, Bos d 5, Gal d 1, Gal d 2) with MixMHC2pred 2.1-beta1 against 10 HLA alleles (7 DR + 3 DQ); strong binder = %Rank ≤ 2.0. The pass rule, set before looking, was zero overlap with experimentally mapped linear IgE epitopes plus ≥3 residues clearance. Four candidates emerged, all ovalbumin. A second predictor, NetMHCIIpan 4.3, cross-checked them (6 of 11 strong calls confirmed): B2 `EKYNLTSVLMAMGIT` was killed (both strong calls contradicted), A1 was demoted to a 2-DR binder, B1 was confirmed DQ-only, and B3 was strengthened to three strong-binder alleles.

**What the original mask missed.** The Gal d 2 IgE map omitted three experimentally IgE-interacting segments, each verified by exact sequence match against the UniProt P01012 mature chain:

- Ovalbumin 11–19, peptide `CFDVFKELK` — specific inhibition of human IgE in sera from egg-allergic patients. Elsayed & Stavseng, *Int Arch Allergy Immunol* 1994;104(1):65–71, https://doi.org/10.1159/000236710
- Ovalbumin 56–70 — human IgE inhibition in the same 1994 study.
- Ovalbumin 357–366, peptide `EFRADHPFLF` — IgE-binding epitope in two patients; as a haptenic peptide it completely inhibited basophil histamine release in one patient and by more than 40% in another. Honma et al., *Clin Exp Immunol* 1996;103(3):446–453, https://doi.org/10.1111/j.1365-2249.1996.tb08301.x

**Old versus new clearance.** The rerun recomputed pass/fail for all 876 windows from the existing scores (no new predictor jobs); the recompute reproduced the original values exactly before the mask change, so the comparison is clean.

| Candidate | Old clearance | New result |
|---|---|---|
| A1 `FDVFKELKVHHANEN` (Gal d 2, 12–26) | 11-residue gap, pass | 8-residue overlap with 11–19, fail |
| B1 `AEAGVDAASVSEEFR` (Gal d 2, 345–359) | 8-residue gap, pass | 3-residue overlap with 357–366, fail |
| B3 `INKVVRFDKLPGFGD` (Gal d 2, 53–67) | 3-residue gap, pass | 12-residue overlap with 56–70, fail |

**Whole-screen effect.** Gal d 2 passing windows 127 → 73; passing + strong 20 → 8; Tier A 1 → 0; Tier B (clustered) 3 → 1. Fifty-four windows changed status, all PASS→FAIL, zero FAIL→PASS (20 around 11–19, 21 around 56–70, 13 around 357–366). The other three proteins are unchanged. The single surviving Tier B window is B2, already killed by the NetMHCIIpan cross-check — so the effective shortlist is **zero**. Gal d 2 IgE coverage rose from 31% to 39.5% of the chain.

**What the holds mean.** A1, B1, and B3 are HELD as product candidates: each fails the project's own zero-overlap-plus-three-residues rule. None of the three findings proves the exact 15-mer activates basophils — the hold is about the rule, not proven activation. The three peptides remain only as research comparators in ex vivo basophil testing, where a negative result cannot reverse their map exclusions.

**Next steps.** (1) Expanded screen: adjudicate the disputed κ-casein tract (mature 82–91) first, investigate bovine serum albumin (Bos d 6) as the best secondary milk protein, and run the interval-only audit for αS2-/β-casein (predicted geometric zeros even at 9-mers) and α-lactalbumin before any further HLA scoring. (2) Egg replacement hunt alongside the milk hunt — new egg candidates must clear the corrected mask. (3) Ex vivo basophil-activation plan, priced separately for the comparator arm (A1/B1/B3) and the advancement arm (replacement candidates, once they clear the mask). No candidate is nominated for formulation until one clears the corrected mask and passes effector-cell testing.

## What must precede an efficacy trial

Lock the identity, composition, route, schedule and manufacturing specifications of one candidate. Establish evidence of recognition across the intended population, assess immediate effector-cell activation, and complete independent safety review and staged clinical safety evaluation of the combined product. Until these prerequisites are met, this is a research design. Eligibility, challenge procedures, rescue access, individual stopping rules and trial-wide pause rules require ethics approval and specialist oversight. Participants who need ongoing anti-IgE therapy for clinical care should not be asked to discontinue it to qualify.

## Trial and endpoint

Enroll consenting adults with documented persistent IgE-mediated allergy to both foods, objectively confirmed against each specified food form at baseline. Record prior anaphylaxis, baked-food tolerance and baseline reaction thresholds separately. Randomize centrally with concealed allocation to peptides or matched placebo. This two-arm primary comparison directly tests whether the peptides can work on their own. If a temporary anti-IgE adjunct merits study, add anti-IgE-only and combination arms with matching placebos, separate power calculations and a prespecified interaction analysis. A combination-only signal would support a different treatment hypothesis.

At a fixed visit six months after the last scheduled treatment, assess each food on a separate medically supervised double-blind, placebo-controlled challenge. Lock ordinary-serving equivalents in grams of protein, milk preparation, cooked-egg preparation, masking, challenge order allocation, observation windows and objective stopping/adjudication rules before enrollment, following AAAAI–EAACI PRACTALL guidance (PMID 39560049). Keep both endpoint visits within a fixed window and defer routine reintroduction until both assessments are complete. Record accidental exposures and rescue treatment prospectively. Prespecify how incidental traces differ from substantive exposures. In an adjunct trial, define and validate a drug-specific residual exposure rule before randomization and assess arms on the same schedule. Use a drug-specific assay so durable peptide-related biological changes cannot themselves disqualify a responder.

**Primary outcome:** documented six-month dual remission. Success requires passing both food challenges after the specified avoidance interval, with no resumed disease-modifying therapy or maintenance intake. Keep every randomized participant in the denominator assigned at randomization. One failed food, disqualifying exposure, resumed therapy, unconfirmed washout where required, or an incomplete pair gives no documented dual success. Tabulate each reason individually, including missing data and safety-related discontinuation. A participant who misses a visit has unknown biological tolerance. Report sensitivity bounds assigning missing outcomes both ways by arm. Report both-pass, milk-only, egg-only, neither and incomplete outcomes with explicit denominators.

## A decision rule that can say “inconclusive”

Define Δ as the peptide-alone minus placebo absolute difference in the proportion with documented dual remission. The quantitative prediction is **Δ ≥ 15 percentage points**. Fifteen points is a proposed design target, equivalent to 15 additional documented dual responders per 100 treated. It is a judgment for prospective patient and clinician review, with no implied historical estimate.

Prespecify a two-sided 95% Newcombe score interval for the difference of independent proportions. A lower limit at or above +15 points supports the target. An upper limit below +15 points rules out the target for this candidate and regimen. An interval spanning the cutoff is inconclusive. For example, an interval of +2 to +12 points supports a smaller positive effect while ruling out the proposed magnitude. Biomarker results cannot override this decision. Repeat the interpretation under the missing-outcome sensitivity bounds and flag conclusions that depend on incomplete ascertainment.

Power for the **interval decision**, using an anticipated true effect above the target if the goal is to clear the target. Specify control risk, alternative risk, attrition, desired decision probability and recruitment feasibility before enrollment. No adult dual-allergy control rate is established by the cited trials. If plausible recruitment only permits a feasibility study, report completion, safety and interval precision without a confirmatory efficacy claim.

## Secondary outcomes and durability

Report adverse events, anaphylaxis, epinephrine use and discontinuations by randomized group during treatment, washout and challenges, with both participant and exposure denominators. If the adjunct is tested, compare combination versus peptides directly for induction harms. Similar remission point estimates cannot establish equivalence. Predefine an equivalence margin and power that comparison before claiming the adjunct affects safety alone.

Track per-food basophil responses, functional IgE and antigen-specific T- and B-cell changes as exploratory measures. Prespecify longer follow-up for actual dietary freedom, gaps in consumption, reactions and therapy resumption, recording each food separately. Once participants reintroduce food, that follow-up describes life with dietary exposure. The blinded six-month result supports a time-limited remission claim.

## Sources

- https://pubmed.ncbi.nlm.nih.gov/38112286/
- https://www.globenewswire.com/news-release/2026/11/12/3401821/0/en/aravax-announces-positive-results-of-phase-2-clinical-trial-of-pvx108-a-novel-immunotherapy-for-the-treatment-of-peanut-allergy.html
- https://clinicaltrials.gov/study/NCT05621317
- https://pubmed.ncbi.nlm.nih.gov/26581915/
- https://pubmed.ncbi.nlm.nih.gov/41097819/
- https://pubmed.ncbi.nlm.nih.gov/39560049/
- https://doi.org/10.3389/falgy.2021.668479
- https://doi.org/10.1159/000236710
- https://doi.org/10.1111/j.1365-2249.1996.tb08301.x
- https://github.com/Okidoki9903/unsolved-science/pull/2104

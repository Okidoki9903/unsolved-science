# Post-Blockade Allergen-Specific IgE Output in Adult Human Cell Cultures

**Faculty feasibility-review draft | Version 5 | December 5, 2026**

Faithful transcription of the December 2026 faculty feasibility-review draft v5 PDF ("Post-Blockade Allergen-Specific IgE Output in Adult Human Cell Cultures"), filed in Revision 29. Shorter and restructured from the revised v4 draft (which was superseded by v5 before filing and was never filed as a revision). No numbers, doses, timelines, or costs were invented. Stage 0 feasibility-review scope only — not donor recruitment, not approval of experimental work.

## Decision requested

Would your laboratory review whether a staged feasibility study can measure allergen-specific IgE accumulation in adult human cell cultures and distinguish a post-blockade difference from detectable residual IL-4Rα inhibition?

The immediate request is a **Stage 0 feasibility review**, not donor recruitment or approval of experimental work. Please advise on the model allergen, IgE calibrator, specimen source, minimum readouts, and practicality of the washout checks. Phase 1 would test analytical performance, culture signal and recovery, and operational washout. Phase 2 would require a separately signed protocol.

## Rationale and limits

Koenig et al. identified type-2-polarized memory B cells associated with allergen-specific IgE memory [R1]. Bruton et al. reported reduced type-2 memory-B-cell phenotype after recall without IL-4/IL-13 signaling in mice and humans; sustained IFN-γ-dependent IgG2c fate diversion was demonstrated in mice [R2]. These findings motivate, but do not validate, a human post-washout assay. Circulating cells do not represent all tissue reservoirs. Neither an output difference nor a restimulation-associated difference establishes cellular origin, new class switching, permanent reprogramming, or clinical tolerance.

## Stage 0 | Host decisions

Lock the model allergen, donor source and eligibility, reagent identity and availability, culture conditions, sample schedule, minimum readouts, and specimen budget before qualification. Ara h 2 is a candidate, not a required default; applicability to milk or egg allergy would require separate validation. Sensitization is not equivalent to clinical allergy. Review primary methods and current literature before making novelty claims.

## Phase 1 | Analytical and culture qualification

Evaluate anti-human-IgE capture with labeled purified allergen detection as a candidate format. Qualify blanks, range, carryover, dilution behavior, total-IgE capture capacity, allergen-label effects, and interference from specific IgG, total IgE, free allergen, residual drug, and relevant matrix additives. Document the human allergen-specific IgE calibrator's identity, concentration assignment, lot, and availability [R3]. Report calibrator-equivalent concentrations unless broader accuracy is established. Determine the native-matrix lower limit of quantification (LLOQ) empirically across independent runs; proposed bias/recovery is 80–120% and CV is at most 20%. Do not convert to clinical units without validated calibration.

For planning, projected concentration in ng/mL is secreting cells × secretion in pg/cell/day × days divided by (1,000 × volume in mL), assuming constant secretion and no loss. Use measured or defensibly sourced inputs; compare with the empirical LLOQ after accounting for dilution and plausible losses. This is a feasibility check, not a predicted donor result.

In 5–6 characterized adult donors, prioritize matched-allergen, unstimulated, and irrelevant-allergen supernatant trajectories, entry and endpoint viable-cell counts, a basic B-cell panel, blanks and spikes, and a separately allocated washout subset. Lock culture replication and sampling before qualification, within the proposed 14–21-day ceiling. Record volume removed and replaced. Reserve ELISpot, extended phenotyping, and feeder comparisons for later; a feeder change requires platform requalification and cannot establish a B-cell-intrinsic effect.

## Washout | Decision matrix

At the prespecified decision time, require both cell-associated occupancy below the qualified detection limit and IL-4-induced pSTAT6 recovery versus sham within a numeric margin locked from assay precision before comparison. Use qualified sham-washed, acutely blocked, and washed controls; document sensitivity, epitope masking, and potential interference from residual soluble drug. The two results establish operational washout only, not zero drug.

| Occupancy | Signaling (pSTAT6) | Decision |
|---|---|---|
| Below detection | Recovered | **PASS** |
| Below detection | Not recovered | **INDETERMINATE** |
| Detectable | Recovered | **INDETERMINATE** |
| Detectable | Not recovered | **WASHOUT NOT DEMONSTRATED** |
| Either readout unevaluable | — | **INDETERMINATE** |

Only a pass permits interpretation of the planned Phase 2 contrast as post-washout. An unstimulated, submaximal, and maximal IL-4 point is a screen, not an EC50/Emax fit.

**Supersession note (Rev 29):** this five-row decision matrix REPLACES the Rev 8 / v4 Tier 3 wording (separate exploratory persistence branches for persistent pSTAT6 suppression, with the mechanism unresolved). The v4 branch routing is superseded, not co-equal: under v5, occupancy below detection + signaling not recovered is INDETERMINATE (not a separate exploratory branch counted in any contrast), occupancy detectable + signaling recovered is INDETERMINATE (not a pass), and only the pass row permits a post-washout interpretation of the Phase 2 contrast.

## Phase 1 | Proceed, revise, or stop

**Analytical qualification:** proceed only with a suitable standard and qualified native-matrix range and interference performance. Revise if a fix is feasible within the one allowed optimization cycle; stop expansion if qualification still fails or a suitable standard cannot be obtained.

**Donor signal and recovery:** require matched-allergen baseline-adjusted accumulation above the native-matrix LLOQ, at least twofold above both controls when quantifiable, and an absolute excess threshold locked from assay error. Prespecify conservative bounds for below-LLOQ controls. Require viable-cell recovery of at least 50% under prespecified withdrawal accounting and adequate absolute B-cell counts for the required readouts. Lock the exact denominator and cohort size before starting.

**Proposed cohort rule for host approval (v5 — supersedes the Rev 8 "≥3 of 5–6 donors" exact-pass-count framing):** proceed on this gate with at least **3 of 5 or 4 of 6** passing both signal and recovery. With **3 of 6, revise rather than proceed**; if no optimization cycle remains, stop expansion. **Below 50%, stop expansion** on the current platform. If a single optimization is authorized, requalify the revised platform on a **fresh, prospectively defined cohort; do not pool results to pass**. Retain **all enrolled donors in the gate denominator**, including donor-level failures due to insufficient cells or unresolved assay failures; log all screened donors separately. Lock any technical rerun rules before testing. These are decision thresholds, not population estimates.

**Washout:** proceed only when both criteria pass. Revise an indeterminate or failed qualification if a correctable problem is identified; stop Phase 2 progression if unresolved. **Specimen sufficiency:** proceed only with a signed, chronologically closed budget. If it does not close, revise the design or specimen source; stop if neither is viable. All gates must pass before requesting Phase 2 approval.

## Phase 2 | Conditional paired estimation pilot

Target 10–12 assay-qualified paired donors for estimation, not efficacy testing. The **default endpoint is post-washout output, not newly elicited recall**. A is a separately allocated first-stimulation reference; B is continuous blockade through the matched endpoint; C is transient blockade followed by qualified washout and restimulation; D is matched sham handling and restimulation. Use equal original culture input for the primary arms. Define all arms on one timeline; A is not a time-matched comparator for later arms.

**Primary endpoint (v5 — supersedes the Rev 8 formulation):** for each donor, estimate C minus D in **change from second-window entry to the prespecified endpoint in native-supernatant, calibrator-equivalent allergen-specific IgE concentration (ng/mL)**, using a **dedicated endpoint culture with no intervening supernatant sampling** and a **separately allocated matched entry sample for each condition**. Lock the exact times before Phase 2; retain serial sampling for separate descriptive cultures, accounting for volume and analyte removed. Do not equate concentration change with secretion rate or cellular origin.

**Supersession note (Rev 29):** the Rev 8 primary endpoint (C vs. D allergen-elicited sIgE, volume-corrected mass, **above the matched no-restimulation continuation**, in donors passing Gate C signaling recovery) is superseded. The no-restimulation continuation is no longer the default endpoint construction: the default is now the dedicated endpoint culture with a separately allocated matched entry sample, and the restimulation-specific design below is the optional route that uses no-restimulation sister cultures. "Post-washout recall" language applies only under that optional design, where the contrast isolates the restimulation-associated increment; otherwise the endpoint and language are strictly "post-washout output".

**Restimulation-specific design (optional, only if the host selects it before enrollment):** include time-matched unstimulated sister cultures for both C and D. Prespecify the contrast as **(C restimulated minus C not restimulated) minus (D restimulated minus D not restimulated)**, using the same baseline-defined outcome. This tests whether blockade history changes the restimulation-associated increment; it does not identify the secreting cells. If the controls cannot be funded or supplied, use the output-only endpoint and language throughout.

Average analytical repeats within each culture, combine independent cultures within each condition according to a locked rule, and calculate one contrast per donor. **Treat below-LLOQ observations as bounded, not zero or LLOQ/2**; propagate bounds through the paired contrast and report the resulting sensitivity range alongside quantifiable pairs. **A missing arm is NOT a below-LLOQ observation:** report the reason and do not fabricate a pair. Report every donor's disposition, the complete screening denominator, donor contrasts, and an interval estimate with its assumptions; prespecify how skewness and incomplete pairs affect interpretation. Do not claim a minimum detectable effect without an estimate of paired variability.

**Secondary readouts:** absolute viable-cell and B-cell recovery, qualified IgG1/IgG4 and IgE concentrations, and descriptive accumulation slopes. Do not report ratios with unquantifiable denominators. Cell-normalized output is exploratory and must not hide treatment-associated cell loss. Orthogonal confirmation supports measurement robustness, not lineage attribution. A null result applies to the tested platform and interval.

## Specimen worksheet | Complete separately for each design

**Layout 1, output only:** budget A and B if retained, paired C/D endpoint cultures and entry samples, required washout controls and readouts, plus reserves. **Layout 2, restimulation-specific:** copy Layout 1 and add separate C/D no-restimulation cultures and all associated sampling, any extra entry allocation, and endpoint needs. An optional endpoint is not funded until the required layout closes.

For each donor and each arm or control, enter: approved specimen source and volume; observed isolation/thaw yield; viable cells seeded per well × independent wells; time point; projected viable cells before withdrawal; destructive withdrawals by assay and repeat; viable cells left; minimum needed at the next time point and final endpoint. Record supernatant volume removed and replaced separately. Use one row per arm and time point, carrying the post-withdrawal balance forward using an explicit recovery assumption. Charge any Day-0 reserve against starting supply. Phase 2 stays on hold until the host fills and signs the selected layout.

**Context only (v5):** the v4 illustrative destructive subtotal was 32 million cells: 6 million for pSTAT6, 2 million for separate occupancy, 16 million for counts/flow, and 8 million for duplicate ELISpot. At assumed 50% recovery that implies 64 million starting cells before omitted controls, repeats, endpoint survivors, and any reserve. **It is not a specimen requirement or an approved blood draw.** The Rev 8 protocol §1.4 per-assay budget is superseded by this two-layout worksheet requirement — no fixed per-assay cell budget is promised until the host fills and signs the selected layout.

## Governance and deliverables

**Stage 0:** identify the responsible investigator, reagent availability and costs, specimen source, institutional and biosafety oversight, applicable ethics/IRB or exemption determinations, and funding. Deliver a signed feasibility memo and proceed/revise/stop decision. Before work, obtain applicable approvals, consent arrangements, and a signed analysis/SOP package. No self-experimentation, clinical exposure, medication changes, or drug administration to participants is proposed.

**Phase 1:** deliver empirical analytical performance, coded culture trajectories, washout results, chronological recovery accounting, a failure log, and a go/no-go memo. A positive result is grounds for replication, not treatment advice.

## Evidence carried forward from v4

- [R1] Koenig et al. *Science Translational Medicine* (2024). DOI: 10.1126/scitranslmed.adi0944.
- [R2] Bruton et al. *Science Immunology* (2026). DOI: 10.1126/sciimmunol.ady2268.
- [R3] Unique allergen-specific human IgE monoclonal antibodies derived from allergic patients. *Frontiers in Allergy* (2023). DOI: 10.3389/falgy.2023.1270326.

These references motivate the study and reagent search; they do not validate the proposed assay or numerical gates.

**Scope note, unchanged from Rev 27/28:** milk + egg remains the HLTH-20149 proof case; the model allergen (Der p 1, Bet v 1, or Ara h 2) is the platform qualification path, not a replacement, and a model-allergen result alone does not advance the dual hypothesis. Ara h 2 is a candidate, not a required default; applicability to milk or egg allergy would require separate validation. Sensitization is not equivalent to clinical allergy. Stage 0 feasibility-review scope only. The same proposal is also published standalone at https://cmcalebm-blip.github.io/post-blockade-ige-recall-proposal/ (repo cmcalebm-blip/post-blockade-ige-recall-proposal), where the v5 PDF lives at the stable path `proposal.pdf` and the page always shows the latest iteration.

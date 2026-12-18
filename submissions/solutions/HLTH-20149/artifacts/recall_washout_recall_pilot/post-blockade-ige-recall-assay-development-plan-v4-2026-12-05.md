# Post-Blockade IgE Recall Assay-Development Plan — v4 (Bounded Feasibility Plan)

**Project:** HLTH-20149 — permanent, treatment-free milk and egg allergy tolerance
**Title (source PDF):** Feasibility of Measuring Post-Blockade Allergen-Specific IgE Output in Adult Human Cultures — A Bounded Assay-Development Plan to Qualify an Ex Vivo Platform for Testing Post-Washout IL-4Rα Blockade Effects
**Source:** Faculty review draft v4, December 2026, 4 pages (PDF: `Post_Blockade_IgE_Recall_Assay_Development_Plan_v4.pdf`). Transcribed into this file on 5 December 2026 as PR #4007 Revision 28. This markdown file is a faithful transcription of the PDF; where the PDF text extraction was ambiguous, the ambiguity is flagged in place rather than silently resolved. No numbers, doses, timelines, or costs have been added.
**Status:** Faculty-review draft — NOT yet sent to, quoted by, or approved by any lab or core. Approval scope in the source plan is Phase 1 only (Gates A–C: analytical qualification, culture signal, and washout verification, anchored to a single model allergen).
**Relationship to Revision 27 / v3:** This v4 plan is a revision of the v3 generalizable assay-development plan filed in Revision 27 (`post-blockade-ige-recall-assay-development-plan-v3-2026-12-05.md`). It keeps v3's model-allergen anchor (Der p 1 / Bet v 1 / Ara h 2) and its 13 references, unchanged. **Every change below supersedes the corresponding v3 wording; the v3 wording is NOT co-equal with v4.** The changes are: (1) kinetics downgraded from "kinetic slope forensics" to strictly descriptive evidence (§2, §3.2); (2) Tier 3 de-overclaimed and branched — the v3 mechanistic "hysteresis split" (receptor rewiring vs intracellular brake) is replaced with unresolved-mechanism wording, selected-point pSTAT6 comparisons, and a separate exploratory persistence branch (§3.3); (3) sIgG1/sIgG4 decoupled from mouse IgG2c — no mirroring claim, absolute concentrations and ratios reported separately as exploratory outputs (§2, §3.1, §5); (4) the feeder boundary fixed — feeder supplementation is a separate assay variant requiring its own qualification, not a B-cell-intrinsic test (§4); (5) a concurrent no-restimulation control added for C and D histories, with the "post-washout IgE output" vs "post-washout recall" terminology rule (§5); (6) Phase 1 restructured into three bounded Gates A–C (§3, §4); (7) provisional novelty and feasibility framing, exact pass counts, and donor qualification independent of the Phase 2 treatment contrast (§1, §4, §5); (8) mentor questions updated to Gates A–C (§6). The pilot protocol is advanced to Revision 8 on the strength of those changes only. The peptide trial anti-IgE arm design is NOT changed by this revision.

> **Read first.** Laboratory work on donated blood cells only. No participant receives an experimental product, undergoes a food challenge, or changes any medication. The core handles consent, ethics review, recruitment, and specimens.

> **Scope reconciliation — read this first (carried forward from Rev 27, unchanged in substance):** PR #4007 / HLTH-20149 remains a **milk + egg** prediction, and milk + egg remains the proof case for the Cure Project. This plan's model allergen (Der p 1, Bet v 1, or Ara h 2) is a **generalizable companion platform**, not a replacement of milk/egg: it is the mentor-chosen fastest-qualification path for proving the assay, framed across IgE-mediated allergic diseases (asthma, atopic dermatitis, allergic rhinitis, food allergy) as a broadly applicable tool for testing disease-modifying durability across type-2 biologics, with claims restricted strictly to circulating PBMC recall. **A model-allergen result does not by itself advance the milk + egg dual hypothesis** — the dual-food Stage 1 requirement in the Rev 8 protocol (measurable recall for BOTH milk and egg; both-foods GO criterion) is unchanged. A model-allergen Phase 1 qualification is a platform milestone; the milk/egg proof case still has to be run in milk/egg donors before any milk/egg claim is made.

---

## 1. Biological premise, provisional novelty, and historical feasibility warning

Across IgE-mediated allergic diseases (allergic asthma, atopic dermatitis, allergic rhinitis, and food allergy), human IgE memory is linked to type-2-polarized memory B cells (MBC2; CD23+ IL-4Rα+ IgG1+) poised to regenerate allergen-specific IgE upon recall [1, 2], operating alongside long-lived IgE plasma cells in bone marrow and secondary lymphoid tissues [3, 4].

In January 2026, Bruton et al. [5] demonstrated that blocking IL-4/IL-13 signaling during allergen recall diminishes the type-2 MBC phenotype in mice and humans, and in mice durably redirects memory toward an IFN-γ-dependent IgG2c fate that persists beyond the intervention.

**Provisional novelty gap:** Whether transient IL-4Rα blockade leaves a measurable, persistent post-washout alteration in allergen-elicited IgE output in qualified adult human PBMC cultures once pharmacologic blockade has ended remains to be established (pending full-text/supplement novelty verification across related studies). This project tests only circulating human PBMC output — not marrow-resident plasma cells or clinical remission.

**Substantive feasibility warning:** A 1995 human in vitro study found that while IL-4 plus anti-CD40 increased total IgE, allergen-specific IgE output was unaltered by IL-4, anti-CD40, or anti-IL-4, suggesting culture output can be dominated by pre-existing committed secretors [6]. Demonstrating reproducible, allergen-dependent specific IgE accumulation above baseline is therefore a mandatory Phase 1 gate before testing any blockade contrast.

**Defensible objective and approval scope:** Develop and qualify a human culture platform to test whether transient IL-4Rα blockade is followed by altered allergen-elicited IgE output after operationally verified washout. This plan requests approval solely for **Phase 1 (Gates A–C: Analytical Qualification, Culture Signal, and Washout Verification)** anchored to a single high-prevalence, reagent-rich **model allergen** (e.g., *Der p 1*, *Bet v 1*, or *Ara h 2*, selected by host-lab donor and reagent availability). Progression to Phase 2 paired blockade/washout testing is contingent on passing Gates A–C. Tetramer development, broad mechanistic flow panels, feeder-assisted localization, and clinical remission claims are deferred.

---

## 2. Measurement-to-claim table (strict claim boundaries)

Phase 1 aims for assay qualification, not lineage proof or mechanistic attribution. Table 1 locks the exact claim permitted for each readout.

| Observation / Readout | Claim It Can Support | Claim It Cannot Establish Alone |
|---|---|---|
| Allergen-specific IgE in supernatant (matched > unstim & irrel; carryover subtracted; volume-corrected) | Allergen-dependent increase in measured specific IgE accumulation over culture baseline. | Memory B-cell origin, de novo class switching, or newly generated plasma cells [6]. |
| Temporal IgE kinetics (exploratory serial sampling; handling of nonpositive early slopes prespecified) | Supportive descriptive evidence of delayed activation-associated secretion. | Precursor lineage attribution, de novo class switching, or exponential trajectory proof. |
| Allergen-specific IgG1 and IgG4 (exploratory accompanying outputs; absolute values & ratios reported separately) | Descriptive profile of accompanying non-IgE subclass concentrations in the same culture. | Class-switch redirection or human equivalence to mouse IFN-γ/IgG2c fate [5]. |
| Allergen-specific IgE-secreting cells (ELISpot; deferred until Gate B passes) | Increased frequency of cells actively secreting allergen-specific IgE during assay window. | When those cells committed to IgE, or whether they arose from IgG+ memory precursors. |
| Treatment-insensitive B-cell backbone flow (Live/Dead, CD19, CD20, CD27, IgD, IgG/IgA) | Viable B-cell and switched-memory recovery independent of IL-4Rα-regulated markers. | Precursor–descendant identity or antigen-specific clone survival. |

**Supersession note (Rev 28):** The kinetics row above **supersedes** v3's "Kinetic Slope Ratio" row (Late-to-Early slope ratio distinguishing pre-committed secretors from delayed exponential recall) — kinetics are now strictly descriptive, with prespecified handling of nonpositive or below-LLOQ early slopes, and cannot support lineage attribution. The IgG1/IgG4 row above **supersedes** v3's "Paired sIgG1/sIgG4 Ratio" row (sIgG4:sIgE shift mirroring mouse IgG2c redirection) — absolute subclass concentrations and ratios are reported separately as exploratory accompanying outputs, with NO class-switch redirection or human-equivalence-to-mouse-IgG2c claim. The v3 rows are NOT co-equal with these.

---

## 3. Phase 1 staged gates (analytical, culture, and washout qualification)

Phase 1 is structured into three sequential, bounded gates (A–C) to prevent committing donors to serial-blockade testing before analytical sensitivity, culture signal, and washout interpretability are established. This **supersedes** v3's single Phase 1 gate list (§6 of v3).

### 3.1 Gate A: Analytical qualification in culture matrix (not serum)

In antigen-coated ELISAs, allergen-specific IgG can mask IgE [8]. While capture-based IgE ELISAs have methodological precedent in allergic sera [8, 9], serum validation does not establish quantitative sensitivity at lower culture-supernatant concentrations. Gate A must qualify the capture format directly in culture matrix:

- **Capture-based IgE ELISA, primary format:** Immobilize anti-human IgE capture antibody, wash away IgG and non-IgE immunoglobulins, and probe bound IgE with labeled purified model allergen (e.g., *Der p 1*, *Bet v 1*, or *Ara h 2*) [8, 9].
- **Culture-matrix validation:** Establish LLOQ, intra-assay precision (duplicate CV ≤20%), spike recovery (80%–120%), dilution linearity, and interference testing against both excess allergen-specific IgG **and free allergen present in stimulated supernatants**.
- **Mass balance and exploratory subclasses:** Define endpoints as volume-corrected cumulative mass (accounting for serial supernatant withdrawal and medium replacement). Measure allergen-specific IgG1 and IgG4 as exploratory accompanying outputs; report absolute concentrations and ratios separately without equating ratio shifts to class-switch redirection.

### 3.2 Gate B: Reproducible allergen-dependent culture signal and recovery

Before Phase 1 Run 1, lock the complete stimulation protocol with the host lab (medium, cell density, helper signals, positive-control stimulation, and harvest timing). Separate **analytical ELISA duplicates** from **independent biological culture replicates**, and report **viability (% live)** separately from **viable input recovery and viable CD19+ B-cell recovery**. Keep temporal kinetics strictly descriptive, with prespecified rules for nonpositive or below-LLOQ early slopes. Defer allergen tetramers and broad mechanistic flow panels unless already validated in the host lab; retain a treatment-insensitive B-cell backbone (CD19, CD20, CD27, IgD) so marker downregulation (CD23, IL-4Rα) is never confused with cell loss [10, 11].

### 3.3 Gate C: Operational washout verification and separate analysis branches

Clinical dupilumab occupancy data [13] do not validate an ex vivo washout. Because the compact washout panel uses three IL-4 conditions (unstimulated, submaximal, maximal), it supports **selected-point signaling comparisons** — not fitted EC50/Emax curves. Combining occupancy, surface IL-4Rα staining, and intracellular pSTAT6 after fixation/permeabilization is a Gate C **compatibility objective**, not a pre-validated efficiency. Table 2 locks defensible interpretations and resolves the Phase 2 branch split:

| Gate C Washout Observation (selected-point IL-4) | Defensible Interpretation | Phase 2 Routing |
|---|---|---|
| Undetectable occupancy + restored selected-point pSTAT6 | Operational washout supported within assay sensitivity and prespecified margins. | Eligible (within prespecified margin) for clean Phase 2 post-washout primary contrast. |
| Undetectable occupancy + reduced surface IL-4Rα MFI and reduced pSTAT6 | Persistent signaling alteration associated with lower measured receptor abundance; mechanism unresolved. | Analyzed as a separate exploratory persistence branch — not counted as clean blockade-free recall. |
| Undetectable occupancy + normal surface IL-4Rα MFI and reduced pSTAT6 | Persistent signaling alteration not explained by measured surface receptor abundance; mechanism unresolved. | Analyzed as a separate exploratory persistence branch. |

**Supersession note (Rev 28):** This Gate C **supersedes** v3's Tier 3 "hysteresis split" (§4 of v3), which assigned mechanisms — low IL-4Rα MFI + low pSTAT6 = receptor-level transcriptional rewiring; normal IL-4Rα MFI + low pSTAT6 = intracellular brake (e.g., STAT1/SOCS1 dominance). In v4 both persistent-suppression patterns are **mechanism unresolved** and routed to a separate exploratory persistence branch, NOT counted as clean blockade-free recall. The v3 Tier 3 EC50/Emax language is likewise superseded: the three IL-4 points support selected-point comparisons only, not fitted curves. The v3 hysteresis split is NOT co-equal with this Gate C.

(Transcription flag: the source PDF's §3.3 table text extraction interleaves the table cells, so the three rows above are reproduced as the substantive observation / interpretation / routing triples as printed, without inventing additional rows or values. The host core should confirm the table from the original PDF before locking Gate C.)

---

## 4. Specimen allocation and feasibility criteria (Phase 1)

Table 3 outlines a stage-by-stage specimen budget from a standard adult blood draw (~80–100 mL whole blood, ~80–120 × 10⁶ PBMCs, or leukopak/cryopreserved vials), separating core Phase 1 assays from deferred optional assays. A complete donor-level cell ledger (accounting for culture replicates, destructive sampling, and expected losses) will be locked with the host lab prior to Run 1.

| Measurement | Destructive? | Cell Input | Conditions & Replicate Structure | Qualification Target |
|---|---|---|---|---|
| Capture sIgE ELISA + Exploratory sIgG1/sIgG4 (volume-corrected mass) | No (supernatant) | 150–200 µL/well | Gate B: matched, unstim, irrel, pos ctrl (independent culture replicates; analytical duplicates). | Zero cell loss; CV ≤20%; above culture-matrix LLOQ. |
| Gate C Washout: Occupancy + Surface IL-4Rα + Selected-Point pSTAT6 | Yes (fixed flow) | 0.5–1.0 × 10⁶ PBMCs per condition | End of washout (C & D) × 3 IL-4 points (unstim, sub-max, max) after panel compatibility check. | ≥5,000 viable CD19+ events/point. |
| Absolute Counts + Treatment-Insensitive Backbone Flow | Yes (cell aliquot) | 1.0–2.0 × 10⁶ PBMCs | Baseline, Recall 2 entry, and harvest (reporting % viability & viable B-cell recovery separately). | ≥50% viable input recovery; separate B-cell recovery floor. |
| IgE ELISpot + Acid-Wash/iIgE / Tetramers (Deferred) | Yes (endpoint) | 0.5–1.0 × 10⁶ PBMCs/well | Added only after Gates A–B pass and host-lab method readiness is confirmed. | Duplicate ELISpot wells; ≥2 × 10⁶ viable cells/arm. |

**Phase 1 Go/No-Go gates and explicit stopping rule (5–6 adult donors):**

- **Signal and specificity:** Matched-allergen sIgE accumulation ≥2-fold above both unstimulated and irrelevant-allergen controls, above validated culture-matrix LLOQ after Day-0 carryover subtraction, with verified positive-control responsiveness.
- **Viability, recovery, and feeder-variant boundary:** Report % viability and viable input/B-cell recovery separately across the full planned culture + rest duration (capped at ≤14–21 days). If static culture recovery fails the ≥50% floor, any autologous feeder-cell supplementation is treated as a **separate assay variant requiring its own qualification** (not a B-cell-intrinsic test, since unstimulated PBMCs introduce fresh B cells). **Supersession note (Rev 28):** this **supersedes** v3's feeder-reserve wording (§5–§6 of v3), under which thawing the Day-0 autologous feeder reserve at Recall 2 entry was an optimization cycle "to prevent T-cell/monocyte decay from confounding B-cell memory" and to "test B-cell-intrinsic memory." In v4, feeder supplementation cannot test B-cell-intrinsic memory, because the thawed unstimulated PBMCs introduce fresh B cells.
- **Exact pass count and donor-level reporting:** Because 5–6 donors guide feasibility rather than precisely estimating a population rate, report exact pass counts (e.g., ≥3 of 5 or ≥3 of 6 qualified high-sIgE donors passing Gates B–C), full donor-level data, and screening denominators. If fewer than half pass after one prespecified optimization cycle, halt expansion to Phase 2 and publish the feasibility boundary.

---

## 5. Phase 2 feasibility cohort, concurrent control, and estimand hierarchy

Only after Gates A–C pass does Phase 2 evaluate a **feasibility cohort** of 10–12 assay-qualified adult donors — emphasizing paired effect estimates, uncertainty, qualification selection, and LLOQ censoring rules rather than a definitive efficacy test. Donor qualification must be strictly **independent of the treatment contrast** (pre-unblinding qualification criteria applied before evaluating C vs. D).

**Four paired arms + mandatory concurrent no-restimulation control:** Compare **A** (baseline Recall 1), **B** (continuous IL-4Rα blockade), **C** (temporary blockade at Recall 1 → validated washout → Recall 2), and **D** (matched sham washout). Because a pre-restimulation supernatant sample only measures prior accumulation and cannot predict continuing Recall 1 secretion, key prior-treatment histories (C and D) will include a **matched continuation culture without Recall 2 allergen** alongside Recall 2 restimulation. This separates ongoing secretion from newly elicited Recall 2 output (without this contrast, results are reported strictly as "post-washout IgE output" rather than "post-washout recall").

**Terminology rule (Rev 28, new in v4):** "Post-washout recall" may be used ONLY where the matched no-restimulation continuation control is present. Without that control, the only permitted term is "post-washout IgE output."

1. **Primary Estimand:** Paired donor-level difference (C vs. D) in allergen-elicited sIgE accumulation (volume-corrected mass from equal original PBMC inputs, above matched no-restimulation continuation) in donors passing Gate C signaling recovery.
2. **Secondary Description:** Viability (%), viable CD19+/switched-memory B-cell recovery at Recall 2 entry, exploratory sIgG1/sIgG4 absolute concentrations and ratios (reported separately), endogenous IFN-γ context, and separate reporting of any Gate C persistent-signaling-alteration branch.
3. **Exploratory Normalized Output:** IgE output normalized to treatment-insensitive recovered B-cell counts (recognizing that equalizing cell numbers before Recall 2 or performing reciprocal B-cell/T-cell recombination to localize cellular compartments are separate follow-up experiments).

**Supersession note (Rev 28):** The primary estimand above **supersedes** v3's §7 primary (paired C-vs-D sIgE accumulation at a prespecified Recall 2 harvest window, with no no-restimulation control) — the v4 primary is allergen-elicited sIgE **above the matched no-restimulation continuation**, in donors passing Gate C signaling recovery. Secondary (2) above **supersedes** v3's §7 secondary — the Late-to-Early kinetic slope ratio is REMOVED from secondary (kinetics are descriptive only, §2), and the sIgG1/sIgG4 readouts are now exploratory accompanying outputs reported separately, NOT a secondary test of isotype fate-diversion. The v3 §7 hierarchy is NOT co-equal with this one. Rev 26's Claim 3 (lineage/fate alteration as a downstream hypothesis Phase 2 alone cannot establish) is unchanged in substance: it is pursued only if a C < D reduction survives cell-count and kinetic controls, via reciprocal B-cell / helper-T-cell recombination and clonal tracking.

**IFN-γ scope (carried forward from v3 §8, unchanged):** Endogenous IFN-γ concentrations will be measured to characterize the signaling context and generate hypotheses about negative results; because no validated human threshold exists, a null C vs. D result is interpreted simply as "no persistent reduction detected under the tested conditions." Only if a C < D reduction survives cell-count and kinetic controls would downstream reciprocal B-cell / helper-T-cell recombination be pursued to localize the cellular compartment.

---

## 6. Concrete questions for the faculty mentor (approval of Phase 1 Gates A–C only)

1. **Model allergen and culture system:** Among high-prevalence model allergens (*Der p 1*, *Bet v 1*, *Ara h 2*), which purified allergen, existing adult donor biobank, and locked PBMC stimulation protocol (medium, helper signals, positive control) gives the fastest path through Gates A–B?
2. **Capture IgE ELISA in culture matrix:** Does your lab or core have a capture-based IgE ELISA (or bead assay) where we can run Gate A (culture-matrix LLOQ, IgG competition, and free-allergen interference)?
3. **Gate C washout compatibility:** Can we validate combined occupancy, surface IL-4Rα, and selected-point pSTAT6 flow compatibility in 1–2 pilot donors before committing the full Phase 1 cohort?
4. **Bounded Go/No-Go sign-off:** Would you endorse Phase 1 (Gates A–C in 5–6 adult donors, with explicit stopping rules and deferred mechanistic panels) as a bounded student assay-development project?

---

## 7. Selected primary literature (as cited in the source PDF — 13 references)

1. Koenig JFE, Knudsen NPH, Phelps A, et al. Type 2-polarized memory B cells hold allergen-specific IgE memory. *Sci Transl Med*. 2024;16(733):eadi0944. PMID: 38324637.
2. Hoh RA, Joshi SA, Lee JY, et al. Allergen-specific IgG+ memory B cells are temporally linked to IgE memory responses. *J Allergy Clin Immunol*. 2020; PMC7860973.
3. Asrat S, Kaur N, Liu X, et al. Chronic allergen exposure drives accumulation of long-lived IgE plasma cells in the bone marrow. *Sci Immunol*. 2020; PMID: 31924685.
4. Long-lived IgE plasma cells persist in secondary lymphoid tissues. *Immunity*. 2025; S1074-7613(25)00460-1. — Verified in Rev 25 as Ding et al., *Immunity* 2025;58(11):2704–2716.e4, PMID: 41192430, DOI: 10.1016/j.immuni.2025.10.006. The source PDF cites only the PII; the PMID/DOI were verified against PubMed/Cell Press on 5 December 2026.
5. Bruton K, Phelps A, Ariaz A, et al. Pathogenic IgE-fated memory B cell responses retain functional plasticity. *Sci Immunol*. 2026;11(115):eady2268. PMID: 41481696.
6. Allergen-specific IgE production of committed B cells from allergic patients in vitro (discrepancy between IL-4/anti-CD40 total IgE and allergen-specific IgE). 1995; PMID: 7543502. — As cited in the source PDF; journal/volume not stated in the source PDF and not added here.
7. Wu YL, et al. Intrinsic transcriptional heterogeneity in B cells controls early class switching to IgE (germline ε transcription). *J Exp Med*. 2017;214(1):183–196. — Verified in Rev 25 as PMID: 27994069, PMCID: PMC5206502, DOI: 10.1084/jem.20161056.
8. Isotype-specific detection of serum immunoglobulins against allergens (IgG competition in solid-phase IgE assays). PMC8713595.
9. Enhanced sensitivity of capture IgE-ELISA reducing IgG interference (serum validation precedent). PMC6472038.
10. Dupilumab treatment decreases MBC2s, correlating with reduced IgE in pediatric atopic dermatitis. *J Allergy Clin Immunol*. 2024; PMID: 39038586.
11. Ota M, et al. IgG memory B cells expressing IL4R and FCER2 are associated with atopic diseases. *Allergy*. 2023; DOI: 10.1111/all.15601. — **Attribution flag (carried forward from Rev 25):** verified as Aranda CJ et al., *Allergy* 2023;78(3):752–766, PMID: 36445014, PMCID: PMC9991991. The first author is Aranda, not Ota (Ota is a co-author); the source PDF's "Ota M, et al." attribution is reproduced above as printed and corrected here.
12. Selb R, Eckl-Dorna J, Twaroch TE, et al. Different modes of IgE binding to CD23 (distinguishing bound IgE–allergen complexes). PMC6606442.
13. Early and long-term effects of dupilumab on receptor occupancy and IL-4-induced pSTAT6 in circulating T and B cells. *J Invest Dermatol*. 2021; S0022-202X(21)00152-4. — Verified in Rev 25 as Bakker DS et al., *J Invest Dermatol*. 2021;141(8):1943–1953.e13, DOI: 10.1016/j.jid.2021.01.022 (PII S0022-202X(21)00152-4).

**Verification note (5 December 2026):** The 13 references above are the same list verified as resolving (PubMed/PMC/DOI) in Rev 25 and carried forward unchanged in v3 and v4. Bruton 2021 (PMID 33338539) is NOT in this v4 PDF's list — it was added in the Rev 26 preliminary proposal and remains in the PR record only where Rev 26 cites it (protocol §1 benchmark, §8; JSON references). No new references are added to the JSON in Revision 28. The full 13-reference list lives here, in this artifact. The prediction card is unchanged by this revision.

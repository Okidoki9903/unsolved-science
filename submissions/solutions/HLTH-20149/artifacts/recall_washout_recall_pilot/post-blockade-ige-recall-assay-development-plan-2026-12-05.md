# Post-Blockade IgE Recall Assay-Development Plan

**Project:** HLTH-20149 — permanent, treatment-free milk and egg allergy tolerance
**Title (source PDF):** Feasibility of Measuring Post-Blockade Allergen-Specific IgE Recall in Adult Human Cultures — An Executable Assay-Development Plan Testing Post-Withdrawal Durability of IL-4Rα Blockade in Persistent Food Allergy
**Source:** Faculty review draft, December 2026, 4 pages (PDF: `Post_Blockade_IgE_Recall_Assay_Development_Plan.pdf`). Transcribed into this file on 5 December 2026 as PR #4007 Revision 25. This markdown file is a faithful transcription of the PDF; where the PDF text extraction was ambiguous, the ambiguity is flagged in place rather than silently resolved. No numbers, doses, timelines, or costs have been added.
**Status:** Faculty-review draft — NOT yet sent to, quoted by, or approved by any lab or core. Approval scope in the source plan is Phase 1 only (assay development and analytical qualification in a single food).
**Relationship to the Rev 4 pilot protocol:** This plan is a single-food assay-qualification companion to the dual-food recall–washout–recall pilot protocol (`recall-washout-recall-pilot-protocol-2026-12-02.md`, now Revision 5). The Rev 5 protocol states explicitly where this plan's single-food Phase 1 is the fastest qualification path and where the dual-food Stage 1 requirement still stands. The peptide trial anti-IgE arm design is NOT changed by this revision.

> **Read first.** Laboratory work on donated blood cells only. No participant receives an experimental product, undergoes a food challenge, or changes any medication. The core handles consent, ethics review, recruitment, and specimens.

---

## 1. The specific novelty gap and biological premise

Human IgE memory in persistent food allergy is linked to type-2-polarized memory B cells (MBC2; CD23+ IL-4Rα+ IgG1+) poised to regenerate allergen-specific IgE upon recall [1, 2], operating alongside long-lived IgE plasma cells identified in bone marrow and secondary lymphoid tissues [3, 4].

In January 2026, Bruton et al. [5] demonstrated that blocking IL-4/IL-13 signaling during allergen recall diminishes the type-2 MBC phenotype in mice and humans, and in mice durably redirects memory toward an IFN-γ-dependent IgG2c fate that persists beyond the intervention.

**What is novel here:** While Bruton et al. established human type-2 phenotype modulation and mouse post-withdrawal durability, it remains untested whether transient IL-4Rα blockade during allergen recall leaves a measurable, persistent post-washout reduction in functional allergen-specific IgE output in qualified adult human cultures (milk or egg allergy) once pharmacologic blockade has ended and cellular/analytical confounds are controlled.

**Key literature discrepancy addressed by this plan:** An older human in vitro study reported that IL-4 plus anti-CD40 markedly increased total IgE while allergen-specific IgE did not show the same induction, suggesting that allergen-specific output in culture can be dominated by pre-existing committed secretors rather than newly recruited memory cells [6]. Because bulk IgE switching and allergen-specific secretion behave differently, Phase 1 is explicitly designed to separate pre-existing carryover/secretion from allergen-stimulated output and restrict every claim strictly to what the selected measurements can establish.

This proposal tests only circulating human PBMC recall — not tissue- or marrow-resident plasma cells or clinical remission. Separate peptide-engineering work and clinical remission claims are excluded.

---

## 2. Measurement-to-claim table (separating qualification from lineage proof)

Table 1 locks the exact claim permitted for each readout. Phase 1 aims for assay qualification (reproducible allergen-dependent IgE accumulation accompanied by compatible cellular changes), not definitive memory-origin attribution. Proving precursor–descendant lineage from memory B cells would require later sorted-population or depletion/reconstitution experiments.

| Observation / Readout | Claim It Can Support | Claim It Cannot Establish Alone |
|---|---|---|
| Allergen-specific IgE increases in supernatant (matched allergen > unstimulated & irrelevant allergen; carryover subtracted) | Allergen-dependent increase in measured specific IgE accumulation over culture baseline. | Memory B-cell origin, de novo class switching, or newly generated plasma cells (could reflect boosted output from pre-committed secretors [6]). |
| Allergen-specific IgE-secreting cells (ELISpot) increase over baseline | Increased frequency of cells actively secreting allergen-specific IgE during assay window. | When those cells committed to the IgE lineage, or whether they arose from IgG+ memory precursors. |
| Compatible B-cell / memory phenotype detected in culture | Candidate precursor population is present and quantifiable under assay conditions. | Precursor–descendant identity (that those specific cells generated the measured IgE). |
| Switching-associated molecular signal (e.g., germline ε transcript, if added later) | Class-switch transcription/machinery is engaged [7]. | Completed recombination or functional allergen-specific IgE secretion by the relevant lineage. |

---

## 3. Analytical validation plan (eliminating artifactual treatment effects)

Two analytical artifacts could manufacture a false-positive reduction in IgE or MBC2 counts precisely when the hypothesized treatment effect occurs. Both must be validated before interpreting any Phase 2 blockade contrast.

### 3.1 IgE assay architecture and IgG competition validation

In antigen-coated ELISA formats, allergen-specific IgG can compete with IgE for solid-phase antigen binding, artifactually lowering measured IgE [8]. Because IL-4Rα blockade may alter the IgG/IgE ratio, an antigen-coated ELISA could report lower IgE even when true IgE concentration is unchanged. To eliminate this confound:

- **Capture-based IgE ELISA, primary format:** Immobilize anti-human IgE capture antibody first, wash away IgG and non-IgE immunoglobulins, then probe bound IgE with labeled purified allergen (e.g., Bos d 8 / Bos d 9 or Gal d 1) [8, 9].
- **Matrix spike-recovery and interference testing:** Validate spike recovery (target 80%–120%) of known allergen-specific IgE across representative untreated and treated culture supernatants, verify dilution linearity, and confirm that added physiological/excess allergen-specific IgG does not create an apparent IgE drop.
- **Orthogonal confirmation and carryover subtraction:** Measure Day 0 / post-washout cell-free baseline supernatant to subtract carryover IgE; confirm any promising Phase 2 hit using an orthogonal platform (e.g., IgE ELISpot or bead-based capture immunoassay).

### 3.2 Separating lineage identity from treatment-sensitive markers and bound IgE

Dupilumab reduces phenotypically defined MBC2 frequency in clinical studies [10], and MBC2 gating relies on type-2 surface markers (CD23, IL-4Rα) directly regulated by IL-4Rα signaling [11]. Counting "fewer MBC2s" could therefore reflect marker downregulation rather than cell loss. Furthermore, human B cells can display surface IgE passively via CD23-bound IgE–allergen complexes [12]. Flow cytometry panels must therefore separate lineage identity from treatment-sensitive state markers and from passively bound IgE:

- **Lineage and memory identity (treatment-insensitive backbone):** Live/Dead, CD19, CD20, CD27, IgD, IgG/IgA — enumerating total viable B cells and switched memory B cells independently of CD23/IL-4Rα.
- **Allergen specificity:** Dual-fluorochrome allergen tetramers/probes gated within the backbone lineage, with allergen-binding B cells reported as MFI and % positive within allergen-binding B cells.
- **Phenotypic state markers:** CD23 and IL-4Rα reported strictly as state markers, never equated with physical clone survival.
- **True IgE expression vs. passively bound IgE:** Acid-wash stripping or blocking of CD23-bound IgE paired with intracellular IgE staining to distinguish genuine IgE-expressing/secreting cells from passively armed B cells [12].

(Transcription flag: the source PDF states the panel separates "five layers"; the PDF text extraction interleaves the layer headings, so the layers are reproduced here as the four substantive distinctions above without inventing a fifth. The host core should confirm the fifth layer from the original PDF before locking the panel.)

---

## 4. Operational washout framework (system-scoped claims)

Clinical dupilumab occupancy data [13] do not validate an ex vivo washout. Because "functional washout" is a property of the specific assay system (cytokine concentration, cell subset, timing, endpoint) rather than an absolute property of the drug, washout validation is tiered into three progressively stronger operational claims — avoiding absolute wording such as "cannot inhibit IL-4 signaling":

| Washout Evidence Tier | Operational Verification | Permitted Interpretation |
|---|---|---|
| Tier 1: Occupancy Floor | Cell-associated anti-IL-4Rα / receptor occupancy on CD19+ B cells below assay detection limit (with documented sensitivity floor). | No residual blockade detectable by the selected occupancy assay (acknowledging instrument detection limits). |
| Tier 2: Proximal Signaling | Graded IL-4-induced pSTAT6 EC50/Emax in CD19+ B cells within a prespecified margin of sham-washed cells. | No residual inhibition exceeding the prespecified margin in the selected proximal signaling assay. |
| Tier 3: Divergent State Flag | Occupancy below Tier 1 floor, but B-cell pSTAT6 remains reduced beyond margin. | Flagged as a potential drug-independent change in receptor abundance or signaling competence — investigated separately rather than auto-passed or auto-rejected. |

---

## 5. Specimen budget and sample-allocation plan (per donor)

A serial-recall design with four conditions (A–D), washout verification, and cellular controls is a sample-allocation problem before it is a statistical problem. Table 2 budgets each assay by destructiveness, cell requirement, time points, and minimum recovery to confirm feasibility from a standard adult blood draw (~80–100 mL whole blood, yielding ~80–120 × 10⁶ PBMCs, or leukopak/cryopreserved vials).

| Measurement | Destructive? | Cell Input / Target | Conditions & Time Points | Replicates & Min Recovery |
|---|---|---|---|---|
| Capture sIgE ELISA (+ Day 0 carryover) | No (supernatant aliquot) | Cell-free supernatant (100–200 µL/well — see unit flag below) | Phase 1: 3 stims (matched, unstim, irrel) × 2–3 time pts. Phase 2: A–D × 2 time pts. | Duplicate assay wells per biological condition; zero cell loss. |
| Washout Occupancy + Graded IL-4 pSTAT6 | Yes (fixed flow) | 0.5–1.0 × 10⁶ PBMCs per dose point (CD19+ gated) | End of washout (C & D) × 3 IL-4 concentrations (unstim, sub-max, max). | Single well/dose in pilot; ≥5,000 viable CD19+ events/point. |
| Absolute Counts + Backbone/State Flow | Yes (cell aliquot) | 1.0–2.0 × 10⁶ PBMCs (counting beads + lineage/state/iIgE) | Recall 2 entry (pre-stim) and Recall 2 harvest (A–D). | 1 aliquot/condition/time pt; ≥50% viable PBMC recovery vs. start. |
| Proliferation (CellTrace) + IgE ELISpot | Yes (endpoint) | 0.5–1.0 × 10⁶ PBMCs/well (ELISpot in duplicate) | Recall 2 harvest (2 time points if cell yield permits; else primary harvest). | Duplicate ELISpot wells; ≥2 × 10⁶ viable cells remaining per arm. |

**Unit flag (transcription note, not a source change):** The source PDF text as extracted reads "100–200 mL/well" for the capture sIgE ELISA supernatant aliquot. That unit is reproduced here as µL on the presumption that mL is a typesetting/extraction error for a cell-culture well, but the source PDF's printed unit was not independently verified — the host core must confirm the aliquot volume before locking the protocol. Do not treat the µL figure as a verified source value.

---

## 6. Quantitative feasibility criteria and stopping rules (Phase 1 gate)

Phase 1 will test an initial qualification set (e.g., 5–6 adult donors with confirmed clinical history and elevated serum sIgE to the chosen single food). Before spending additional donor samples on Phase 2, the platform must satisfy prespecified quantitative feasibility gates (exact numeric floors finalized with the host core prior to run 1):

- **Signal and specificity floor:** Matched-allergen sIgE accumulation ≥2-fold above both unstimulated background and irrelevant-allergen control, and above the validated assay LLOQ after subtracting Day 0 carryover.
- **Precision and survival:** Intra-assay duplicate CV ≤20%; viable PBMC recovery ≥50% through the full planned culture + rest duration (capped at a practical maximum, e.g., ≤14–21 days total across both recalls).
- **Donor success rate and explicit stopping rule:** Track the full screening denominator. If fewer than 50% of qualified high-sIgE adult donors meet the signal and recovery criteria after one prespecified optimization cycle, **halt expansion to Phase 2** and report the assay-feasibility boundary rather than cherry-picking rare responders.

**Reconciliation flags vs. the Rev 4 pilot protocol (see Rev 5 protocol for the adopted position):**
- **Donor count:** This plan's Phase 1 qualification set is 5–6 single-food donors; the Rev 4 protocol's Stage 0 proposed 3–5 dual-allergic donors (single-food donors allowed if dual-allergic donors are scarce). Rev 5 keeps both: 5–6 donors is the single-food qualification set, 3–5 is the dual-food Stage 0 set.
- **Culture duration:** This plan caps the full culture + rest duration at a practical maximum of ≤14–21 days; the Rev 4 protocol states the two-recall-plus-washout sequence spans roughly 16–24 days. The two ranges overlap but are not identical — the host core must prespecify and lock one duration before the pilot starts; neither figure is treated as settled in Rev 5.

---

## 7. Prespecified estimand hierarchy (Phase 2, if Phase 1 passes)

Because total culture output and cell-normalized output answer different scientific questions, Phase 2 locks a strict three-tier hierarchy rather than calling both "primary":

1. **Primary Estimand:** Paired donor-level difference (C vs. D) in allergen-specific IgE accumulation from *equal original PBMC inputs* at a prespecified Recall 2 harvest window (donor as unit of analysis; technical wells averaged).
2. **Secondary Description:** Absolute viable cell recovery, CD19+ / switched-memory B-cell abundance at Recall 2 entry, proliferation, and IgE-ASC frequency across arms — quantifying how treatment altered population composition.
3. **Exploratory Normalized Output:** IgE output normalized to clearly defined, treatment-insensitive recovered B-cell populations (recognizing that equalizing cell numbers before Recall 2 is a separate follow-up experiment).

---

## 8. Phase 2 serial-recall conditions, operational boundaries, and IFN-γ scope

Only after Phase 1 (assay qualification + IgG-interference validation) and washout validation pass does Phase 2 compare four paired within-donor conditions in the single chosen allergen (feasibility cohort: 10–12 assay-qualified adult donors, with pre-unblinding qualification exclusions, LLOQ rules, blinded sample coding, and separate reporting of assay failure vs. biological nonresponse): **A** (baseline recall 1), **B** (continuous IL-4Rα blockade), **C** (temporary blockade at recall 1 → validated washout → recall 2), and **D** (matched sham washout).

**Defining Recall 2 entry state:** Before restimulation, cultures undergo a prespecified post-recall-1 rest interval and medium exchange; supernatant sampled immediately prior to Recall 2 allergen addition establishes the ongoing-secretion baseline so newly elicited Recall 2 output is separated from residual Recall 1 secretion.

Endogenous **IFN-γ** concentrations will be measured to *characterize the signaling context and generate hypotheses about negative results*; because no validated human threshold exists, a null C vs. D result is interpreted simply as "no persistent reduction detected under the tested conditions." Only if a C < D reduction survives cell-count and kinetic controls would downstream reciprocal B-cell / helper-T-cell recombination be pursued to localize the cellular compartment.

---

## 9. Concrete questions for the faculty mentor (approval of Phase 1 only)

1. **Single allergen and reagents:** Between cow's milk (Bos d 8/9) and hen's egg (Gal d 1), which purified allergen and adult donor pool gives the fastest path to Phase 1 qualification?
2. **Capture IgE ELISA setup:** Does your lab or core have a capture-based IgE ELISA (or bead assay) where we can immediately run the IgG-competition spike-recovery test?
3. **PBMC cell budget:** Given the ~80–100 mL blood draw budget in Table 2, should Phase 1 prioritize supernatant sIgE + backbone flow first and add ELISpot only after signal-to-background passes?
4. **Go/No-Go sign-off:** Would you endorse Phase 1 (5–6 adult donors, capture-ELISA validation + washout floor) as a bounded student assay-development project under your mentorship or an affiliated immunology lab?

---

## 10. Selected primary literature (as cited in the source PDF)

1. Koenig JFE, Knudsen NPH, Phelps A, et al. Type 2-polarized memory B cells hold allergen-specific IgE memory. *Sci Transl Med*. 2024;16(733):eadi0944. PMID: 38324637.
2. Hoh RA, Joshi SA, Lee JY, et al. Allergen-specific IgG+ memory B cells are temporally linked to IgE memory responses. *J Allergy Clin Immunol*. 2020; PMC7860973.
3. Asrat S, Kaur N, Liu X, et al. Chronic allergen exposure drives accumulation of long-lived IgE plasma cells in the bone marrow. *Sci Immunol*. 2020; PMID: 31924685.
4. Long-lived IgE plasma cells persist in secondary lymphoid tissues. *Immunity*. 2025; S1074-7613(25)00460-1. — Verified for this filing as Ding et al., *Immunity* 2025;58(11):2704–2716.e4, PMID: 41192430, DOI: 10.1016/j.immuni.2025.10.006. The source PDF cites only the PII; the PMID/DOI were verified against PubMed/Cell Press on 5 December 2026.
5. Bruton K, Phelps A, Ariaz A, et al. Pathogenic IgE-fated memory B cell responses retain functional plasticity. *Sci Immunol*. 2026;11(115):eady2268. PMID: 41481696.
6. Allergen-specific IgE production of committed B cells from allergic patients in vitro (discrepancy between IL-4/anti-CD40 total IgE and allergen-specific IgE). 1995; PMID: 7543502. — As cited in the source PDF; journal/volume not stated in the source PDF and not added here.
7. Wu YL, et al. Intrinsic transcriptional heterogeneity in B cells controls early class switching to IgE (germline ε transcription). *J Exp Med*. 2017;214(1):183–196. — Verified for this filing as PMID: 27994069, PMCID: PMC5206502, DOI: 10.1084/jem.20161056.
8. Isotype-specific detection of serum immunoglobulins against allergens (IgG competition in solid-phase IgE assays). PMC8713595.
9. Enhanced sensitivity of capture IgE-ELISA reducing IgG interference. PMC6472038.
10. Dupilumab treatment decreases MBC2s, correlating with reduced IgE in pediatric atopic dermatitis. *J Allergy Clin Immunol*. 2024; PMID: 39038586.
11. Ota M, et al. IgG memory B cells expressing IL4R and FCER2 are associated with atopic diseases. *Allergy*. 2023; DOI: 10.1111/all.15601. — **Attribution flag:** verified for this filing as Aranda CJ et al., *Allergy* 2023;78(3):752–766, PMID: 36445014, PMCID: PMC9991991. The first author is Aranda, not Ota (Ota is a co-author); the source PDF's "Ota M, et al." attribution is reproduced above as printed and corrected here.
12. Selb R, Eckl-Dorna J, Twaroch TE, et al. Different modes of IgE binding to CD23 (distinguishing bound IgE–allergen complexes). PMC6606442.
13. Early and long-term effects of dupilumab on receptor occupancy and IL-4-induced pSTAT6 in circulating T and B cells. *J Invest Dermatol*. 2021; S0022-202X(21)00152-4. — Verified for this filing as Bakker DS et al., *J Invest Dermatol*. 2021;141(8):1943–1953.e13, DOI: 10.1016/j.jid.2021.01.022 (PII S0022-202X(21)00152-4).

**Verification note (5 December 2026):** All 13 references above were checked as resolving (PubMed/PMC/DOI) before filing. The JSON submission's reference list is capped at 20 entries by the repo schema, so only the four most load-bearing new references from this list were swapped into the JSON in Revision 25 (PMC8713595, PMC6472038, PMID 39038586, PMID 36445014); the full 13-reference list lives here, in this artifact, and the swapped-out JSON entries remain cited in-text in the peptide protocol. The prediction card is unchanged by this revision.

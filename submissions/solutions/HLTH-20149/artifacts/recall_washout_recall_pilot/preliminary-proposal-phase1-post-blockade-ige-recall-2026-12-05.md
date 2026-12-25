# Preliminary Research Proposal — Phase 1 Assay-Development Framework: Post-Blockade IgE Recall in Adult Human Cultures

**Project:** HLTH-20149 — permanent, treatment-free milk and egg allergy tolerance
**Title (source PDF):** Feasibility of Measuring Post-Blockade Allergen-Specific IgE Recall in Adult Human Cultures — A Preliminary Research Proposal & Phase 1 Assay-Development Framework for Faculty Mentorship
**Source:** Faculty mentor draft, December 2026, 4 pages (PDF: `Preliminary_Proposal_Phase1_Post_Blockade_IgE_Recall.pdf`). Transcribed into this file on 5 December 2026 as PR #4007 Revision 26. This markdown file is a faithful transcription of the PDF; where the PDF text extraction was ambiguous, the ambiguity is flagged in place rather than silently resolved. No numbers, doses, timelines, or costs have been added.
**Status:** Preliminary proposal / faculty-mentor draft — NOT yet sent to, quoted by, or approved by any lab or core. Approval scope in the source proposal is Phase 1 only (assay development and analytical qualification in a single food).
**Relationship to Revision 25:** This proposal is a revision of the assay-development plan filed in Revision 25 (`post-blockade-ige-recall-assay-development-plan-2026-12-05.md`). Sections carried forward substantively unchanged from Rev 25 are noted as such below and are NOT duplicated here as if new: the measurement-to-claim table (§2), the analytical validation plan (§3: capture-IgE ELISA, IgG-competition spike recovery 80%–120%, backbone/state flow separation), the three-tier washout framework (§4), the specimen budget (§5), and the quantitative feasibility gates and stopping rules (§6: matched sIgE ≥2-fold, duplicate CV ≤20%, viable PBMC recovery ≥50%, <50% donor success after one optimization cycle = halt Phase 2). What is NEW or REVISED in this proposal: the §1 foundational benchmark (Bruton 2021 + Bruton 2026, Table 1), the 8-day recall anchor, the revised three-claim estimand hierarchy (§7, superseding the Rev 25 hierarchy), the explicit Phase 2 exploratory wording (§8), and mentor questions 1 and 4 (§9). The pilot protocol is advanced to Revision 6 on the strength of those changes only. The peptide trial anti-IgE arm design is NOT changed by this revision.

> **Read first.** Laboratory work on donated blood cells only. No participant receives an experimental product, undergoes a food challenge, or changes any medication. The core handles consent, ethics review, recruitment, and specimens.

---

## 1. Foundational benchmark (Bruton 2021 & 2026) and the specific novelty gap

Human IgE memory in persistent food allergy is linked to type-2-polarized memory B cells (MBC2; CD23+ IL-4Rα+ IgG1+) [1, 2], operating alongside long-lived IgE plasma cells in bone marrow and secondary lymphoid tissues [3, 4]. Two foundational studies from the Jordana/Bruton group establish both the biological premise and the exact gap this proposal tests (Table 1).

| Study | Published Human PBMC Method & Finding | What Remains Untested (Our Novelty Gap) |
|---|---|---|
| Bruton et al. (2021) *J Allergy Clin Immunol*; PMID 33338539 [5] | Peanut-allergic human PBMCs stimulated with peanut ± anti-IL-4Rα (supernatant sIgE, IgE ELISpot, IGHE qPCR, 38-plex cytokines, scRNA-seq). Blockade aborted on-drug IgE production and skewed cytokines away from Th2 — but pathogenic Th2A cells expanded and maintained their phenotype. | Did not test post-washout human serial recall after removing anti-IL-4Rα (post-treatment durability was shown only in mice). Surviving pathogenic Th2A cells raise the real risk that human IgE rebounds once blockade ends. |
| Bruton et al. (2026) *Sci Immunol*; PMID 41481696 [6] | Peanut-allergic human PBMCs (n=3) stimulated with crude peanut extract for 8 days ± anti-IL-4Rα (gated CD19+ IgD− IgM− CD38lo-med). Blockade abolished CD23+ IL-4Rα+ MBC2 phenotype and lowered *Fcer2*/*Il4r* transcripts. | Sustained IFN-γ-dependent IgG2c redirection and IgE abrogation after 9-week antibody clearance were shown only in mice. Does an 8-day human recall under transient blockade leave persistent functional IgE suppression after washout in adult milk/egg PBMCs? |

**Verification note (5 December 2026):** Bruton 2021 was checked against PubMed/ScienceDirect before filing: Bruton K, Spill P, Vohra S, et al., *J Allergy Clin Immunol*. 2021;147(4):1381–1392, PMID 33338539, DOI 10.1016/j.jaci.2020.11.042. The abstract confirms the human PBMC findings as transcribed above — blockade aborted on-drug IgE production and skewed cytokines away from a dominant type-2 signature, while TH2A cells expanded with peanut stimulation and maintained their pathogenic phenotype in spite of IL-4Rα blockade; in mice, anti-IL-4Rα provided long-lasting suppression of the IgE recall response beyond antibody treatment and fully protected against anaphylaxis. The 8-day human figure in Bruton 2026 (n=3, crude peanut extract) is as stated in the source PDF; the 50 µg/mL dose figure that was unverified in Revision 4 is not stated in this proposal either.

**Historical literature discrepancy:** An older human in vitro study found that IL-4 plus anti-CD40 increased total IgE markedly while allergen-specific IgE did not show the same induction, suggesting that allergen-specific output in culture can be dominated by pre-existing committed secretors [7]. Phase 1 therefore anchors its initial culture window on Bruton's 8-day allergen-recall platform (adapted with the host mentor to purified milk or egg allergen without artificial IL-4/anti-CD40 overdrive) while locking strict measurement-to-claim rules.

This proposal tests only circulating human PBMC recall — not tissue- or marrow-resident plasma cells or clinical remission. Separate peptide-engineering work and clinical remission claims are excluded.

---

## 2. Measurement-to-claim table (carried forward from Revision 25, substantively unchanged)

Table 1 of the Rev 25 plan locks the exact claim permitted for each readout. Phase 1 aims for assay qualification (reproducible allergen-dependent IgE accumulation accompanied by compatible cellular changes), not definitive memory-origin attribution. Proving precursor–descendant lineage from memory B cells would require later sorted-population or depletion/reconstitution experiments.

| Observation / Readout | Claim It Can Support | Claim It Cannot Establish Alone |
|---|---|---|
| Allergen-specific IgE increases in supernatant (matched allergen > unstimulated & irrelevant allergen; carryover subtracted) | Allergen-dependent increase in measured specific IgE accumulation over culture baseline. | Memory B-cell origin, de novo class switching, or newly generated plasma cells (could reflect boosted output from pre-committed secretors [7]). |
| Allergen-specific IgE-secreting cells (ELISpot) increase over baseline | Increased frequency of cells actively secreting allergen-specific IgE during assay window. | When those cells committed to the IgE lineage, or whether they arose from IgG+ memory precursors. |
| Compatible B-cell / memory phenotype detected in culture | Candidate precursor population is present and quantifiable under assay conditions. | Precursor–descendant identity (that those specific cells generated the measured IgE). |
| Switching-associated molecular signal (e.g., germline ε transcript, if added later) | Class-switch transcription/machinery is engaged [8]. | Completed recombination or functional allergen-specific IgE secretion by the relevant lineage. |

---

## 3. Analytical validation plan (carried forward from Revision 25, substantively unchanged)

Two analytical artifacts could manufacture a false-positive reduction in IgE or MBC2 counts precisely when the hypothesized treatment effect occurs. Both must be validated in Phase 1 before interpreting any Phase 2 blockade contrast.

### 3.1 IgE assay architecture and IgG competition validation

In antigen-coated ELISA formats, allergen-specific IgG can compete with IgE for solid-phase antigen binding, artifactually lowering measured IgE [9]. Because IL-4Rα blockade may alter the IgG/IgE ratio, an antigen-coated ELISA could report lower IgE even when true IgE concentration is unchanged. To eliminate this confound:

- **Capture-based IgE ELISA, primary format:** Immobilize anti-human IgE capture antibody first, wash away IgG and non-IgE immunoglobulins, then probe bound IgE with labeled purified allergen (e.g., Bos d 8 / Bos d 9 or Gal d 1) [9, 10].
- **Matrix spike-recovery and interference testing:** Validate spike recovery (target 80%–120%) of known allergen-specific IgE across representative untreated and treated culture supernatants, verify dilution linearity, and confirm that added physiological/excess allergen-specific IgG does not create an apparent IgE drop.
- **Orthogonal confirmation and carryover subtraction:** Measure Day 0 / post-washout cell-free baseline supernatant to subtract carryover IgE; confirm any promising Phase 2 hit using an orthogonal platform (e.g., IgE ELISpot or bead-based capture immunoassay).

### 3.2 Separating lineage identity from treatment-sensitive markers and bound IgE

Dupilumab reduces phenotypically defined MBC2 frequency in clinical studies [11] and promotes IL-4Rα endocytosis and CD23 downregulation [6, 12]. Counting "fewer MBC2s" could therefore reflect marker downregulation rather than cell loss. Furthermore, human B cells can display surface IgE passively via CD23-bound IgE–allergen complexes [13]. Flow cytometry panels must therefore separate lineage identity from treatment-sensitive state markers and from passively bound IgE:

- **Lineage and memory identity (treatment-insensitive backbone):** Live/Dead, CD19, CD20, CD27, IgD, IgG/IgA — enumerating total viable B cells and switched memory B cells independently of CD23/IL-4Rα.
- **Allergen specificity:** Dual-fluorochrome allergen tetramers/probes gated within the backbone lineage, with allergen-binding B cells reported as MFI and % positive within allergen-binding B cells.
- **Phenotypic state markers:** CD23 and IL-4Rα reported strictly as state markers, never equated with physical clone survival.
- **True IgE expression vs. passively bound IgE:** Acid-wash stripping or blocking of CD23-bound IgE paired with intracellular IgE staining to distinguish genuine IgE-expressing/secreting cells from passively armed B cells [13].

(Transcription flag, carried forward from Rev 25: the source PDF states the panel separates "five layers"; the PDF text extraction interleaves the layer headings, so the layers are reproduced here as the four substantive distinctions above without inventing a fifth. The host core should confirm the fifth layer from the original PDF before locking the panel.)

---

## 4. Operational washout framework (carried forward from Revision 25, substantively unchanged)

Clinical dupilumab occupancy data [14] do not validate an ex vivo washout. Because "functional washout" is a property of the specific assay system (cytokine concentration, cell subset, timing, endpoint) rather than an absolute property of the drug, washout validation is tiered into three progressively stronger operational claims — avoiding absolute wording such as "cannot inhibit IL-4 signaling":

| Washout Evidence Tier | Operational Verification | Permitted Interpretation |
|---|---|---|
| Tier 1: Occupancy Floor | Cell-associated anti-IL-4Rα / receptor occupancy on CD19+ B cells below assay detection limit (with documented sensitivity floor). | No residual blockade detectable by the selected occupancy assay (acknowledging instrument detection limits). |
| Tier 2: Proximal Signaling | Graded IL-4-induced pSTAT6 EC50/Emax in CD19+ B cells within a prespecified margin of sham-washed cells. | No residual inhibition exceeding the prespecified margin in the selected proximal signaling assay. |
| Tier 3: Divergent State Flag | Occupancy below Tier 1 floor, but B-cell pSTAT6 remains reduced beyond margin. | Flagged as a potential drug-independent change in receptor abundance or signaling competence — investigated separately rather than auto-passed or auto-rejected. |

---

## 5. Specimen budget and sample-allocation plan, per donor (carried forward from Revision 25, with the Phase 1 recall window now stated as the 8-day recall)

A serial-recall design with four conditions (A–D), washout verification, and cellular controls is a sample-allocation problem before it is a statistical problem. Table 2 budgets each assay by destructiveness, cell requirement, time points, and minimum recovery to confirm feasibility from a standard adult blood draw (~80–100 mL whole blood, yielding ~80–120 × 10⁶ PBMCs, or leukopak/cryopreserved vials).

| Measurement | Destructive? | Cell Input / Target | Conditions & Time Points | Replicates & Min Recovery |
|---|---|---|---|---|
| Capture sIgE ELISA (+ Day 0 carryover) | No (supernatant aliquot) | Cell-free supernatant (100–200 µL/well — see unit flag below) | Phase 1 (8-day recall): 3 stims × 2–3 time pts. Phase 2: A–D × 2 time pts. | Duplicate assay wells per biological condition; zero cell loss. |
| Washout Occupancy + Graded IL-4 pSTAT6 | Yes (fixed flow) | 0.5–1.0 × 10⁶ PBMCs per dose point (CD19+ gated) | End of washout (C & D) × 3 IL-4 concentrations (unstim, sub-max, max). | Single well/dose in pilot; ≥5,000 viable CD19+ events/point. |
| Absolute Counts + Backbone/State Flow | Yes (cell aliquot) | 1.0–2.0 × 10⁶ PBMCs (counting beads + lineage/state/iIgE) | Recall 2 entry (pre-stim) and Recall 2 harvest (A–D). | 1 aliquot/condition/time pt; ≥50% viable PBMC recovery vs. start. |
| Proliferation (CellTrace) + IgE ELISpot | Yes (endpoint) | 0.5–1.0 × 10⁶ PBMCs/well (ELISpot in duplicate) | Recall 2 harvest (2 time points if cell yield permits; else primary harvest). | Duplicate ELISpot wells; ≥2 × 10⁶ viable cells remaining per arm. |

**Unit flag (transcription note, carried forward from Rev 25, not a source change):** The source PDF text as extracted reads "100–200 mL/well" for the capture sIgE ELISA supernatant aliquot. That unit is reproduced here as µL on the presumption that mL is a typesetting/extraction error for a cell-culture well, but the source PDF's printed unit was not independently verified — the host core must confirm the aliquot volume before locking the protocol. Do not treat the µL figure as a verified source value.

---

## 6. Quantitative feasibility criteria and stopping rules (Phase 1 gate — carried forward from Revision 25, substantively unchanged)

Phase 1 tests an initial exploratory qualification set (5–6 adult donors with confirmed clinical history and elevated serum sIgE to the chosen single food). Before advancing to Phase 2, the platform must satisfy prespecified quantitative feasibility gates (exact SOP parameters — allergen dose, media, rest interval — finalized with the host mentor prior to run 1):

- **Signal and specificity floor:** Matched-allergen sIgE accumulation ≥2-fold above both unstimulated background and irrelevant-allergen control, and above the validated assay LLOQ after subtracting Day 0 carryover.
- **Precision and survival:** Intra-assay duplicate CV ≤20%; viable PBMC recovery ≥50% through the full planned culture + rest duration (capped at a practical maximum, e.g., ≤14–21 days total across both recalls).
- **Donor success rate and explicit stopping rule:** Track the full screening denominator. If fewer than 50% of qualified high-sIgE adult donors meet signal and recovery criteria after one prespecified optimization cycle, **halt expansion to Phase 2** and report the assay-feasibility boundary rather than cherry-picking rare responders.

**Reconciliation flags vs. the pilot protocol (carried forward from Rev 25; see Rev 6 protocol for the adopted position):**
- **Donor count:** This proposal's Phase 1 qualification set is 5–6 single-food donors; the protocol's Stage 0 proposed 3–5 dual-allergic donors (single-food donors allowed if dual-allergic donors are scarce). Rev 5/6 keep both: 5–6 donors is the single-food qualification set, 3–5 is the dual-food Stage 0 set.
- **Culture duration:** This proposal caps the full culture + rest duration at a practical maximum of ≤14–21 days; the Rev 4 protocol states the two-recall-plus-washout sequence spans roughly 16–24 days. The two ranges overlap but are not identical — the host core must prespecify and lock one duration before the pilot starts; neither figure is treated as settled. **New in Rev 26:** the initial recall window itself is now anchored on Bruton's 8-day allergen-recall platform (§1), which is a recall-window anchor, not a resolution of the total two-recall-plus-washout duration flag — the ≤14–21 vs 16–24 day flag remains open.

---

## 7. Three distinct scientific claims and prespecified estimand hierarchy — REVISED in this proposal; supersedes the Revision 25 hierarchy

To prevent reduced total IgE from being misread as memory-cell reprogramming, Phase 2 explicitly separates three non-equivalent scientific claims into a locked hierarchy. **This §7 supersedes the Rev 25 estimand hierarchy** (primary = paired C-vs-D sIgE from equal original PBMC inputs; secondary description = population composition; exploratory = normalized output). The Rev 25 hierarchy is NOT co-equal with this one — it is replaced by the three claims below, which make the distinction explicit: total-output suppression (Claim 1) is the primary estimand; per-surviving-B-cell suppression (Claim 2) is secondary/exploratory; lineage/fate alteration (Claim 3) is a downstream hypothesis that Phase 2 alone cannot establish.

1. **Primary Estimand — Persistent suppression of total IgE output:** Paired donor-level difference (C vs. D) in allergen-specific IgE accumulation from *equal original PBMC inputs* at a prespecified Recall 2 harvest window (donor as unit of analysis; technical wells averaged).
2. **Secondary / Exploratory — Persistent suppression of IgE output per surviving relevant B cell:** Absolute viable cell recovery, CD19+ / switched-memory B-cell abundance at Recall 2 entry, proliferation, and IgE-ASC frequency — plus exploratory IgE output normalized to treatment-insensitive recovered B-cell populations.
3. **Downstream Hypothesis (Not Established by Phase 2 Alone) — Alteration of memory-cell lineage or fate:** Pursued only if a reproducible post-washout reduction survives population-composition and kinetic controls (e.g., via reciprocal B-cell / helper-T-cell recombination and clonal tracking).

---

## 8. Phase 2 exploratory design, Recall 2 entry state, and IFN-γ scope

Only after Phase 1 (assay qualification + IgG-interference validation) and washout validation pass does Phase 2 compare four paired within-donor conditions in the single chosen allergen (exploratory cohort: 10–12 assay-qualified adult donors, with pre-unblinding qualification exclusions, LLOQ rules, blinded sample coding, and separate reporting of assay failure vs. biological nonresponse): **A** (baseline 8-day recall 1), **B** (continuous IL-4Rα blockade), **C** (temporary blockade at recall 1 → validated washout → recall 2), and **D** (matched sham washout). This sample size is exploratory — intended to determine whether the effect warrants confirmatory study.

**Defining Recall 2 entry state and IFN-γ context:** Before restimulation, cultures undergo a mentor-defined post-recall-1 rest interval and medium exchange; supernatant sampled immediately prior to Recall 2 allergen addition establishes the ongoing-secretion baseline. Endogenous **IFN-γ** concentrations will be measured to *characterize the signaling context and generate hypotheses about negative results*; because no validated human threshold exists, a null C vs. D result is interpreted simply as "no persistent reduction detected under the tested conditions." Neither a positive nor a negative PBMC result establishes clinical remission or elimination of tissue- or bone-marrow-resident plasma cells [3, 4].

---

## 9. Concrete questions for the faculty mentor (Phase 1 co-design)

1. **Single allergen and culture SOP:** Between cow's milk (Bos d 8/9) and hen's egg (Gal d 1), which purified allergen and adult donor pool gives the fastest path to adapting Bruton's 8-day PBMC recall protocol for Phase 1?
2. **Capture IgE ELISA setup:** Does your lab or core have a capture-based IgE ELISA (or bead assay) where we can immediately run the IgG-competition spike-recovery test?
3. **PBMC cell budget:** Given the ~80–100 mL blood draw budget in Table 2, should Phase 1 prioritize supernatant sIgE + backbone flow first and add ELISpot only after signal-to-background passes?
4. **Go/No-Go sign-off:** Would you mentor Phase 1 (5–6 adult donors, capture-ELISA validation + washout floor) as a bounded student assay-development project?

---

## 10. Selected primary literature (as cited in the source PDF — 14 references; Bruton 2021 added as ref 5, renumbering the Rev 25 list)

1. Koenig JFE, Knudsen NPH, Phelps A, et al. Type 2-polarized memory B cells hold allergen-specific IgE memory. *Sci Transl Med*. 2024;16(733):eadi0944. PMID: 38324637.
2. Hoh RA, Joshi SA, Lee JY, et al. Allergen-specific IgG+ memory B cells are temporally linked to IgE memory responses. *J Allergy Clin Immunol*. 2020; PMC7860973.
3. Asrat S, Kaur N, Liu X, et al. Chronic allergen exposure drives accumulation of long-lived IgE plasma cells in the bone marrow. *Sci Immunol*. 2020; PMID: 31924685.
4. Long-lived IgE plasma cells persist in secondary lymphoid tissues. *Immunity*. 2025; S1074-7613(25)00460-1. — Verified in Rev 25 as Ding et al., *Immunity* 2025;58(11):2704–2716.e4, PMID: 41192430, DOI: 10.1016/j.immuni.2025.10.006. The source PDF cites only the PII; the PMID/DOI were verified against PubMed/Cell Press on 5 December 2026.
5. Bruton K, Spill P, Vohra S, et al. Interrupting reactivation of immunologic memory diverts the allergic response and prevents anaphylaxis. *J Allergy Clin Immunol*. 2021;147(4):1381–1392. PMID: 33338539. — **New in this proposal.** Verified against PubMed/ScienceDirect on 5 December 2026 (see §1 verification note).
6. Bruton K, Phelps A, Ariaz A, et al. Pathogenic IgE-fated memory B cell responses retain functional plasticity. *Sci Immunol*. 2026;11(115):eady2268. PMID: 41481696 (preprint: bioRxiv 2023.11.28.567094v2).
7. Allergen-specific IgE production of committed B cells from allergic patients in vitro (discrepancy between IL-4/anti-CD40 total IgE and allergen-specific IgE). 1995; PMID: 7543502. — As cited in the source PDF; journal/volume not stated in the source PDF and not added here.
8. Wu YL, et al. Intrinsic transcriptional heterogeneity in B cells controls early class switching to IgE (germline ε transcription). *J Exp Med*. 2017;214(1):183–196. — Verified in Rev 25 as PMID: 27994069, PMCID: PMC5206502, DOI: 10.1084/jem.20161056.
9. Isotype-specific detection of serum immunoglobulins against allergens (IgG competition in solid-phase IgE assays). PMC8713595.
10. Enhanced sensitivity of capture IgE-ELISA reducing IgG interference. PMC6472038.
11. Dupilumab treatment decreases MBC2s, correlating with reduced IgE in pediatric atopic dermatitis. *J Allergy Clin Immunol*. 2024; PMID: 39038586.
12. Ota M, et al. IgG memory B cells expressing IL4R and FCER2 are associated with atopic diseases. *Allergy*. 2023; DOI: 10.1111/all.15601. — **Attribution flag (carried forward from Rev 25):** verified as Aranda CJ et al., *Allergy* 2023;78(3):752–766, PMID: 36445014, PMCID: PMC9991991. The first author is Aranda, not Ota (Ota is a co-author); the source PDF's "Ota M, et al." attribution is reproduced above as printed and corrected here.
13. Selb R, Eckl-Dorna J, Twaroch TE, et al. Different modes of IgE binding to CD23 (distinguishing bound IgE–allergen complexes). PMC6606442.
14. Early and long-term effects of dupilumab on receptor occupancy and IL-4-induced pSTAT6 in circulating T and B cells. *J Invest Dermatol*. 2021; S0022-202X(21)00152-4. — Verified in Rev 25 as Bakker DS et al., *J Invest Dermatol*. 2021;141(8):1943–1953.e13, DOI: 10.1016/j.jid.2021.01.022 (PII S0022-202X(21)00152-4).

**Verification note (5 December 2026):** All 14 references above were checked as resolving (PubMed/PMC/DOI) before filing, except ref 7, whose journal/volume the source PDF does not state (carried forward as cited). The JSON submission's reference list is capped at 20 entries by the repo schema, so only Bruton 2021 (PMID 33338539) was added to the JSON in Revision 26, swapped for the least load-bearing entry (see the PR body); the full 14-reference list lives here, in this artifact. The prediction card is unchanged by this revision.

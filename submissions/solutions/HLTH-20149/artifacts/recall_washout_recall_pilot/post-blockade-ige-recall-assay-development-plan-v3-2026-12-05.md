# Post-Blockade IgE Recall Assay-Development Plan — v3 (Generalizable Platform)

**Project:** HLTH-20149 — permanent, treatment-free milk and egg allergy tolerance
**Title (source PDF):** Feasibility of Measuring Post-Blockade Allergen-Specific IgE Recall in Adult Human Cultures — A Generalizable Ex Vivo Assay-Development Plan Testing Post-Withdrawal Durability of IL-4Rα Blockade in Human IgE-Mediated Allergic Disease
**Source:** Faculty review draft, December 2026, 4 pages (PDF: `Post_Blockade_IgE_Recall_Assay_Development_Plan_v3.pdf`). Transcribed into this file on 5 December 2026 as PR #4007 Revision 27. This markdown file is a faithful transcription of the PDF; where the PDF text extraction was ambiguous, the ambiguity is flagged in place rather than silently resolved. No numbers, doses, timelines, or costs have been added.
**Status:** Faculty-review draft — NOT yet sent to, quoted by, or approved by any lab or core. Approval scope in the source plan is Phase 1 only (assay development and analytical qualification anchored to a single model allergen).
**Relationship to Revision 25 / 26:** This v3 plan is a revision of the assay-development plan filed in Revision 25 (`post-blockade-ige-recall-assay-development-plan-2026-12-05.md`) and the preliminary proposal filed in Revision 26 (`preliminary-proposal-phase1-post-blockade-ige-recall-2026-12-05.md`). Its content is otherwise the SAME as the v2 draft of this plan (kinetic slope forensics, paired sIgG1/sIgG4, Tier 3 hysteresis split, Day-0 feeder reserve, 150–200 µL/well, ≤14–21 day cap, §7 estimand hierarchy) — v2 itself was cancelled before filing and is not in the PR record. What is NEW in v3, and the only big change vs v2: **generalization to a model allergen** (§1, §9 Q1 below). Everything else is carried forward from Rev 25/26 and is NOT duplicated here as if new where it is unchanged; the new or revised elements are: the model-allergen anchor (§1, §9 Q1), kinetic slope forensics (§2, §3.1, §5, §6), paired sIgG1/sIgG4 fate-diversion readouts (§2, §3.1, §5, §7), the Tier 3 hysteresis split (§4, superseding the Rev 25/26 divergent-state flag), the Day-0 autologous feeder reserve (§5, §6), the resolved supernatant volume (150–200 µL/well, §5) and the resolved total-duration cap (≤14–21 days, §6), and the §7 estimand hierarchy as restated in this plan (see the reconciliation note in §7). The pilot protocol is advanced to Revision 7 on the strength of those changes only. The peptide trial anti-IgE arm design is NOT changed by this revision.

> **Read first.** Laboratory work on donated blood cells only. No participant receives an experimental product, undergoes a food challenge, or changes any medication. The core handles consent, ethics review, recruitment, and specimens.

> **Scope reconciliation — read this first (Rev 27):** PR #4007 / HLTH-20149 remains a **milk + egg** prediction, and milk + egg remains the proof case for the Cure Project. This v3 plan's model allergen (Der p 1, Bet v 1, or Ara h 2) is a **generalizable companion platform**, not a replacement of milk/egg: it is the mentor-chosen fastest-qualification path for proving the assay, framed across IgE-mediated allergic diseases (asthma, atopic dermatitis, allergic rhinitis, food allergy) as a broadly applicable tool for testing disease-modifying durability across type-2 biologics, with claims restricted strictly to circulating PBMC recall. **A model-allergen result does not by itself advance the milk + egg dual hypothesis** — the dual-food Stage 1 requirement in the Rev 7 protocol (measurable recall for BOTH milk and egg; both-foods GO criterion) is unchanged. A model-allergen Phase 1 qualification is a platform milestone; the milk/egg proof case still has to be run in milk/egg donors before any milk/egg claim is made.

---

## 1. The specific novelty gap and biological premise

Across IgE-mediated allergic diseases (allergic asthma, atopic dermatitis, allergic rhinitis, and food allergy), durable human IgE memory is linked to type-2-polarized memory B cells (MBC2; CD23+ IL-4Rα+ IgG1+) poised to regenerate allergen-specific IgE upon recall [1, 2], operating alongside long-lived IgE plasma cells in bone marrow and secondary lymphoid tissues [3, 4].

In January 2026, Bruton et al. [5] demonstrated that blocking IL-4/IL-13 signaling during allergen recall diminishes the type-2 MBC phenotype in mice and humans, and in mice durably redirects memory toward an IFN-γ-dependent IgG2c fate that persists beyond the intervention.

**What is novel here:** While Bruton et al. established human type-2 phenotype modulation and mouse post-withdrawal durability, it remains untested whether transient IL-4Rα blockade during allergen recall leaves a measurable, persistent post-washout reduction in functional allergen-specific IgE output — or a reciprocal shift toward non-IgE isotypes (sIgG1/sIgG4) — in qualified adult human cultures once pharmacologic blockade has ended and analytical confounds are controlled. Building this platform around a high-prevalence model allergen creates a broadly applicable tool for testing disease-modifying durability across type-2 biologics, while restricting claims strictly to circulating human PBMC recall.

**Key literature discrepancy addressed by this plan:** An older human in vitro study reported that IL-4 plus anti-CD40 markedly increased total IgE while allergen-specific IgE did not show the same induction, suggesting that allergen-specific output in culture can be dominated by pre-existing committed secretors rather than newly recruited memory cells [6]. Phase 1 addresses this directly without destructive cell sorting by pairing Day-0 carryover subtraction with **kinetic slope forensics** (comparing early Day 1–3 secretion vs. late Day 5–10 inflection).

This proposal tests only circulating human PBMC recall — not marrow-resident plasma cells or clinical remission. Separate peptide-engineering work and clinical remission claims are excluded.

---

## 2. Measurement-to-claim table (separating qualification from lineage proof)

Phase 1 aims for assay qualification (reproducible allergen-dependent IgE accumulation accompanied by compatible cellular and kinetic signatures), not definitive memory-origin attribution. Table 1 locks the exact claim permitted for each readout.

| Observation / Readout | Claim It Can Support | Claim It Cannot Establish Alone |
|---|---|---|
| Allergen-specific IgE in supernatant (matched > unstim & irrel; carryover subtracted) | Allergen-dependent increase in measured specific IgE accumulation over culture baseline. | Memory B-cell origin, de novo class switching, or newly generated plasma cells [6]. |
| Kinetic Slope Ratio (Late Day 5–10 vs. Early Day 1–3 d[sIgE]/dt; zero extra cells) | Distinguishes immediate linear secretion (pre-committed secretors) from delayed exponential recall. | Direct clonal lineage proof (requires sorted-population or BCR sequencing follow-up). |
| Paired sIgG1/sIgG4 Ratio (from same supernatant aliquot; zero extra cells) | Captures human isotype fate-diversion (sIgG4:sIgE shift) mirroring mouse IgG2c redirection [5]. | Clinical tolerance or in vivo blocking-antibody protection. |
| Allergen-specific IgE-secreting cells (ELISpot) over baseline | Increased frequency of cells actively secreting allergen-specific IgE during assay window. | When those cells committed to IgE, or whether they arose from IgG+ memory precursors. |
| Compatible B-cell / memory phenotype detected in culture | Candidate precursor population is present and quantifiable under assay conditions. | Precursor–descendant identity (that those specific cells generated the measured IgE). |

---

## 3. Analytical validation plan (eliminating artifactual treatment effects)

Two analytical artifacts could manufacture a false-positive reduction in IgE or MBC2 counts precisely when the hypothesized treatment effect occurs. Both must be validated before interpreting any Phase 2 blockade contrast.

### 3.1 IgE assay architecture, IgG competition, and zero-cell fate-diversion readouts

In antigen-coated ELISA formats, allergen-specific IgG can compete with IgE for solid-phase antigen binding, artifactually lowering measured IgE [8]. Because IL-4Rα blockade may alter the IgG/IgE ratio, an antigen-coated ELISA could report lower IgE even when true IgE concentration is unchanged. To eliminate this confound and maximize signal per well:

- **Capture-based IgE ELISA, primary format:** Immobilize anti-human IgE capture antibody first, wash away IgG and non-IgE immunoglobulins, then probe bound IgE with labeled purified model allergen (e.g., Der p 1, Bet v 1, or Ara h 2) [8, 9].
- **Matrix spike-recovery and interference testing:** Validate spike recovery (target 80%–120%) of known allergen-specific IgE across representative untreated and treated supernatants, verify dilution linearity, and confirm that added physiological/excess allergen-specific IgG does not create an apparent IgE drop.
- **Kinetic forensics and paired sIgG1/sIgG4:** Sample supernatant at Days 0, 2–3, and 7–10 to subtract Day-0 carryover, compute the Late-to-Early sIgE slope ratio (separating pre-committed secretors from delayed recall), and reserve a 50 µL aliquot for paired sIgG1/sIgG4 quantification so fate-diversion is captured even if pre-committed IgE secretors add baseline noise.
- **Orthogonal confirmation:** Confirm any promising Phase 2 hit using an orthogonal platform (IgE ELISpot or bead-based capture immunoassay).

### 3.2 Separating lineage identity from treatment-sensitive markers and bound IgE

Dupilumab reduces phenotypically defined MBC2 frequency in clinical studies [10], and MBC2 gating relies on type-2 surface markers (CD23, IL-4Rα) directly regulated by IL-4Rα signaling [11]. Counting "fewer MBC2s" could therefore reflect marker downregulation rather than cell loss. Furthermore, human B cells can display surface IgE passively via CD23-bound IgE–allergen complexes [12]. Flow cytometry panels must therefore separate lineage identity from treatment-sensitive state markers and from passively bound IgE:

- **Lineage and memory backbone (treatment-insensitive):** Live/Dead, CD19, CD20, CD27, IgD, IgG/IgA — enumerating total viable B cells and switched memory B cells independently of CD23/IL-4Rα.
- **Allergen specificity:** Dual-fluorochrome allergen tetramers/probes gated within the backbone lineage, with allergen-binding B cells reported as MFI and % positive within allergen-binding B cells.
- **Phenotypic state markers:** CD23 and IL-4Rα reported strictly as state markers (MFI and % positive), never equated with physical clone survival.
- **True IgE expression vs. passively bound IgE:** Acid-wash stripping or blocking of CD23-bound IgE paired with intracellular IgE staining to distinguish genuine IgE-expressing/secreting cells from passively armed B cells [12].

(Transcription flag, carried forward from Rev 25: the source PDF states the panel separates "three layers" here — the PDF text extraction interleaves the layer headings, so the layers are reproduced above as the substantive distinctions without inventing a layer count. The host core should confirm the layer structure from the original PDF before locking the panel. Rev 25's "five layers" flag referred to the earlier PDF's extraction; v3's extraction lists three layers.)

---

## 4. Operational washout framework (turning Tier 3 into a mechanistic signal)

Clinical dupilumab occupancy data [13] do not validate an ex vivo washout. Because "functional washout" is a property of the specific assay system (cytokine concentration, cell subset, timing, endpoint) rather than an absolute property of the drug, washout verification is tiered into three operational claims.

**Tier 3 — supersession note (Rev 27):** In this v3 plan, Tier 3 is REWORKED as a hysteresis split (below). It **supersedes** the Rev 25/26 Tier 3 "divergent state flag" (flagged as a potential drug-independent change in receptor abundance or signaling competence — investigated separately rather than auto-passed or auto-rejected). The v3 split turns that flag into a mechanistic readout by co-measuring surface IL-4Rα MFI inside the exact same fixed-flow pSTAT6 tube (zero extra cells). The Rev 25/26 Tier 3 is NOT co-equal with this one.

| Washout Evidence Tier | Operational Verification | Permitted Interpretation / Mechanistic Split |
|---|---|---|
| Tier 1: Occupancy Floor | Cell-associated anti-IL-4Rα / receptor occupancy on CD19+ B cells below assay detection limit (documented sensitivity floor). | No residual blockade detectable by the selected occupancy assay. |
| Tier 2: Proximal Signaling | Graded IL-4-induced pSTAT6 EC50/Emax in CD19+ B cells within prespecified margin of sham-washed cells. | No residual inhibition exceeding prespecified margin in proximal signaling. |
| Tier 3: Hysteresis Split (zero extra cells) | Occupancy below Tier 1 floor, but B-cell pSTAT6 remains reduced. Co-measured surface IL-4Rα MFI splits mechanism. | Low IL-4Rα MFI + low pSTAT6: receptor-level transcriptional rewiring. Normal IL-4Rα MFI + low pSTAT6: intracellular brake (e.g., STAT1/SOCS1 dominance). |

---

## 5. Specimen budget and sample-allocation plan (per donor)

A serial-recall design with four conditions (A–D), washout verification, and cellular controls is a sample-allocation problem before it is a statistical problem. Table 2 budgets each assay from a standard adult blood draw (~80–100 mL whole blood, yielding ~80–120 × 10⁶ PBMCs, or leukopak/cryopreserved vials), reserving a small Day-0 autologous feeder aliquot as a prespecified viability contingency.

| Measurement | Destructive? | Cell Input / Target | Conditions & Time Points | Replicates & Min Recovery |
|---|---|---|---|---|
| Capture sIgE ELISA + Paired sIgG1/sIgG4 (+ Day 0 & kinetic pts) | No (supernatant) | Cell-free supernatant (150–200 µL/well) | Phase 1: 3 stims × 3 time pts (D0, D2–3, D7–10). Phase 2: A–D × 2–3 pts. | Duplicate assay wells; zero cell loss. |
| Washout Occupancy + Graded IL-4 pSTAT6 + Surface IL-4Rα MFI | Yes (fixed flow) | 0.5–1.0 × 10⁶ PBMCs per dose point (CD19+ gated) | End of washout (C & D) × 3 IL-4 doses (unstim, sub-max, max). | Single well/dose in pilot; ≥5,000 viable CD19+ events/pt. |
| Absolute Counts + Backbone/State Flow (iIgE) | Yes (cell aliquot) | 1.0–2.0 × 10⁶ PBMCs (counting beads + panel) | Recall 2 entry (pre-stim) and Recall 2 harvest (A–D). | 1 aliquot/cond/time pt; ≥50% viable PBMC recovery. |
| Proliferation (CellTrace) + IgE ELISpot | Yes (endpoint) | 0.5–1.0 × 10⁶ PBMCs/well (ELISpot duplicate) | Recall 2 harvest (primary harvest; 2nd pt if yield permits). | Duplicate ELISpot wells; ≥2 × 10⁶ viable cells/arm. |
| Day-0 Autologous Feeder Reserve (Contingency) | Cryopreserved at D0 | 10–15 × 10⁶ unstimulated PBMCs (frozen) | Used only if static 14–21 d culture fails ≥50% viability gate. | Resets T/APC microenvironment at Recall 2; tests B-cell-intrinsic memory. |

**Resolved flag (Rev 27):** The supernatant aliquot is stated in this v3 PDF as **150–200 µL/well**. This RESOLVES the Rev 25/26 unit flag (the earlier PDFs' extracted "100–200 mL/well", transcribed as µL on presumption, unverified). The 150–200 µL figure is as printed in the v3 source PDF.

---

## 6. Quantitative feasibility criteria and stopping rules (Phase 1 gate)

Phase 1 will test an initial qualification set (5–6 adult donors with confirmed clinical history and elevated serum sIgE to the chosen model allergen). Before spending additional donor samples on Phase 2, the platform must satisfy prespecified quantitative feasibility gates:

- **Signal and specificity floor:** Matched-allergen sIgE accumulation ≥2-fold above both unstimulated background and irrelevant-allergen control, and above the validated assay LLOQ after subtracting Day-0 carryover.
- **Precision and survival:** Intra-assay duplicate CV ≤20%; viable PBMC recovery ≥50% through the full planned culture + rest duration (capped at ≤14–21 days total across both recalls). If static culture viability falls below 50% in pilot runs, one prespecified optimization cycle will test thawing the **Day-0 autologous feeder reserve** at Recall 2 entry to prevent T-cell/monocyte decay from confounding B-cell memory.
- **Donor success rate and explicit stopping rule:** Track the full screening denominator. If fewer than 50% of qualified high-sIgE adult donors meet the signal and recovery criteria after one prespecified optimization cycle, **halt expansion to Phase 2** and report the assay-feasibility boundary rather than cherry-picking rare responders.

**Resolved flag (Rev 27):** The total culture + rest duration is capped in this v3 PDF at **≤14–21 days**. This RESOLVES the Rev 25/26 total-duration flag (companion plan ≤14–21 days vs Rev 4 protocol roughly 16–24 days) — the v3 cap is now the locked value adopted in the Rev 7 protocol. The 8-day figure from Rev 26 is a recall-window anchor only, not a total-duration figure.

---

## 7. Prespecified estimand hierarchy (Phase 2, if Phase 1 passes)

Because total culture output, isotype redirection, and cell-normalized output answer different scientific questions, Phase 2 locks a strict three-tier hierarchy:

1. **Primary Estimand:** Paired donor-level difference (C vs. D) in allergen-specific IgE accumulation from equal original PBMC inputs at a prespecified Recall 2 harvest window (donor as unit of analysis; technical wells averaged).
2. **Secondary Description:** (a) Paired supernatant **sIgG4:sIgE and sIgG1:sIgE ratio shifts** (testing whether blockade diverts recall toward non-IgE isotypes), (b) Late-to-Early sIgE kinetic slope ratio, and (c) absolute viable cell recovery, CD19+/switched-memory B-cell abundance at Recall 2 entry, proliferation, and IgE-ASC frequency.
3. **Exploratory Normalized Output:** IgE output normalized to treatment-insensitive recovered B-cell populations (recognizing that equalizing cell numbers before Recall 2 is a separate follow-up experiment).

**Reconciliation vs. the Rev 26 three-claim hierarchy (Rev 27, stated explicitly):** This §7 hierarchy **governs the assay plan** and maps onto Rev 26's three-claim version as follows — the primary estimand is the SAME in both (persistent suppression of total IgE output, paired C vs. D, equal original PBMC inputs). What Rev 26 called Claim 2 (secondary/exploratory: suppression per surviving relevant B cell) is now split in this §7: the per-cell / composition readouts sit in Secondary (c) alongside the two NEW secondary readouts — the sIgG4:sIgE and sIgG1:sIgE ratio shifts (a) and the Late-to-Early kinetic slope ratio (b) — while normalized output is Exploratory (3). Rev 26's Claim 3 (lineage/fate alteration as a downstream hypothesis Phase 2 alone cannot establish) is UNCHANGED in substance: it is pursued only if a C < D reduction (or significant sIgG4:sIgE shift) survives cell-count and kinetic controls, via reciprocal B-cell / helper-T-cell recombination and clonal tracking. The Rev 25 hierarchy (primary C-vs-D; secondary = population composition only; exploratory = normalized output) remains superseded. The Rev 6 protocol's §5 is updated to this §7 hierarchy; the two are not left co-equal.

---

## 8. Phase 2 serial-recall conditions, operational boundaries, and IFN-γ scope

Only after Phase 1 (assay qualification + IgG-interference validation) and washout validation pass does Phase 2 compare four paired within-donor conditions in the selected model allergen (feasibility cohort: 10–12 assay-qualified adult donors, with pre-unblinding qualification exclusions, LLOQ rules, blinded sample coding, and separate reporting of assay failure vs. biological nonresponse): **A** (baseline recall 1), **B** (continuous IL-4Rα blockade), **C** (temporary blockade at recall 1 → validated washout → recall 2), and **D** (matched sham washout).

**Defining Recall 2 entry state:** Before restimulation, cultures undergo a prespecified post-recall-1 rest interval and medium exchange; supernatant sampled immediately prior to Recall 2 allergen addition establishes the ongoing-secretion baseline so newly elicited Recall 2 output is separated from residual Recall 1 secretion.

Endogenous **IFN-γ** concentrations will be measured to characterize the signaling context and generate hypotheses about negative results; because no validated human threshold exists, a null C vs. D result is interpreted simply as "no persistent reduction detected under the tested conditions." Only if a C < D reduction (or significant sIgG4:sIgE shift) survives cell-count and kinetic controls would downstream reciprocal B-cell / helper-T-cell recombination be pursued to localize the cellular compartment.

---

## 9. Concrete questions for the faculty mentor (approval of Phase 1 only)

1. **Model allergen and donor access:** Among high-prevalence model allergens (e.g., house dust mite *Der p 1*, birch *Bet v 1*, or peanut *Ara h 2*), which purified allergen and existing adult donor biobank gives the fastest path to Phase 1 qualification?
2. **Capture IgE ELISA setup:** Does your lab or core have a capture-based IgE ELISA (or bead assay) where we can immediately run the IgG-competition spike-recovery test and paired sIgG1/sIgG4 aliquot?
3. **PBMC cell budget and feeder reserve:** Given the ~80–100 mL blood draw budget in Table 2, should Phase 1 prioritize supernatant kinetics + backbone/pSTAT6 flow first, freeze the 10–15M Day-0 feeder contingency, and add ELISpot only after signal-to-background passes?
4. **Go/No-Go sign-off:** Would you endorse Phase 1 (5–6 adult donors, capture-ELISA validation + washout floor) as a bounded student assay-development project under your mentorship or an affiliated immunology lab?

---

## 10. Selected primary literature (as cited in the source PDF — 13 references)

1. Koenig JFE, Knudsen NPH, Phelps A, et al. Type 2-polarized memory B cells hold allergen-specific IgE memory. *Sci Transl Med*. 2024;16(733):eadi0944. PMID: 38324637.
2. Hoh RA, Joshi SA, Lee JY, et al. Allergen-specific IgG+ memory B cells are temporally linked to IgE memory responses. *J Allergy Clin Immunol*. 2020; PMC7860973.
3. Asrat S, Kaur N, Liu X, et al. Chronic allergen exposure drives accumulation of long-lived IgE plasma cells in the bone marrow. *Sci Immunol*. 2020; PMID: 31924685.
4. Long-lived IgE plasma cells persist in secondary lymphoid tissues. *Immunity*. 2025; S1074-7613(25)00460-1. — Verified in Rev 25 as Ding et al., *Immunity* 2025;58(11):2704–2716.e4, PMID: 41192430, DOI: 10.1016/j.immuni.2025.10.006. The source PDF cites only the PII; the PMID/DOI were verified against PubMed/Cell Press on 5 December 2026.
5. Bruton K, Phelps A, Ariaz A, et al. Pathogenic IgE-fated memory B cell responses retain functional plasticity. *Sci Immunol*. 2026;11(115):eady2268. PMID: 41481696.
6. Allergen-specific IgE production of committed B cells from allergic patients in vitro (discrepancy between IL-4/anti-CD40 total IgE and allergen-specific IgE). 1995; PMID: 7543502. — As cited in the source PDF; journal/volume not stated in the source PDF and not added here.
7. Wu YL, et al. Intrinsic transcriptional heterogeneity in B cells controls early class switching to IgE (germline ε transcription). *J Exp Med*. 2017;214(1):183–196. — Verified in Rev 25 as PMID: 27994069, PMCID: PMC5206502, DOI: 10.1084/jem.20161056.
8. Isotype-specific detection of serum immunoglobulins against allergens (IgG competition in solid-phase IgE assays). PMC8713595.
9. Enhanced sensitivity of capture IgE-ELISA reducing IgG interference. PMC6472038.
10. Dupilumab treatment decreases MBC2s, correlating with reduced IgE in pediatric atopic dermatitis. *J Allergy Clin Immunol*. 2024; PMID: 39038586.
11. Ota M, et al. IgG memory B cells expressing IL4R and FCER2 are associated with atopic diseases. *Allergy*. 2023; DOI: 10.1111/all.15601. — **Attribution flag (carried forward from Rev 25):** verified as Aranda CJ et al., *Allergy* 2023;78(3):752–766, PMID: 36445014, PMCID: PMC9991991. The first author is Aranda, not Ota (Ota is a co-author); the source PDF's "Ota M, et al." attribution is reproduced above as printed and corrected here.
12. Selb R, Eckl-Dorna J, Twaroch TE, et al. Different modes of IgE binding to CD23 (distinguishing bound IgE–allergen complexes). PMC6606442.
13. Early and long-term effects of dupilumab on receptor occupancy and IL-4-induced pSTAT6 in circulating T and B cells. *J Invest Dermatol*. 2021; S0022-202X(21)00152-4. — Verified in Rev 25 as Bakker DS et al., *J Invest Dermatol*. 2021;141(8):1943–1953.e13, DOI: 10.1016/j.jid.2021.01.022 (PII S0022-202X(21)00152-4).

**Verification note (5 December 2026):** The 13 references above are the same list verified as resolving (PubMed/PMC/DOI) in Rev 25, except that Bruton 2021 (PMID 33338539) is NOT in this v3 PDF's list — it was added in the Rev 26 preliminary proposal and remains in the PR record only where Rev 26 cites it (protocol §1 benchmark, §8; JSON references). No new references are added to the JSON in Revision 27. The full 13-reference list lives here, in this artifact. The prediction card is unchanged by this revision.

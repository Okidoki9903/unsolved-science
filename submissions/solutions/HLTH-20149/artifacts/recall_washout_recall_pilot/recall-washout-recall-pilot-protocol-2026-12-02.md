# Recall–Washout–Recall Pilot: step-by-step protocol

**Project:** HLTH-20149 — permanent, treatment-free milk and egg allergy tolerance
**Experiment:** Paired ex vivo test of whether adult milk- and egg-specific memory B cells regain the ability to make IgE after IL-4Rα blockade is withdrawn
**Status:** Protocol draft for an academic allergy/immunology core — NOT yet sent, quoted, or approved
**Date:** December 2, 2026
**Revision 3 (Dec 2, 2026):** Red-team fixes before first PI contact — fixed the viability contradiction (failed viability = inconclusive everywhere, never a NO-GO); added newly-produced-IgE validation (pre-culture wash + baseline subtraction); IgE normalized per viable memory B cell so reduced proliferation cannot mimic reprogramming; T-cell mechanism scope limited to the mixed-PBMC system; prespecified observation window; separate analytical vs biological thresholds; Stage 0 may use single-food donors; peripheral-blood and plasma-cell limitations stated; IFN-γ/type-1 markers added as secondary readouts (Bruton's fate divergence was IFN-γ-dependent); milestone architecture 00–05 added.

> **Read first.** This is laboratory work on donated blood cells. No participant receives an experimental product, undergoes a food challenge, or changes any medication for this pilot. The core handles consent, ethics review, recruitment, and specimens. The sponsor owns the question, the analysis plan, and the funding.
>
> **What this experiment can and cannot show.** A clean result is evidence for an ex vivo mechanism — that IL-4Rα blockade during recall can durably reprogram allergic memory in a dish. It is NOT permission to dose anyone, challenge anyone, or claim a cure. A negative result (IgE rebounds after washout) is equally informative: it kills the dual-reprogramming hypothesis on these data and saves the cost of chasing it.
>
> **Numbers marked PROPOSED are design choices for the core to confirm or replace before the protocol locks.** Do not treat them as literature values.

---

## 0. Question, hypothesis, endpoints

**Question:** After IL-4Rα blockade during an allergen recall, do adult milk- and egg-specific memory B cells stay reprogrammed once the drug is gone — or do they go back to making IgE?

**Hypothesis (to be tested, not assumed):** Blockade during first recall redirects IgE-fated memory B cells (MBC2) away from IgE production, and the change persists after verified drug removal — so newly produced allergen-specific IgE on second recall stays low without ongoing drug.

**Primary endpoint (per food, separately for milk and egg):** Newly produced allergen-specific IgE in culture supernatant on second recall, in the blockade-then-washout condition, compared with the untreated-recall condition from the same donor.

**Secondary/exploratory endpoints:**
- Allergen-specific IgG subclass production (IgG4, total IgG) on second recall.
- Memory B-cell phenotype by flow cytometry (including the CD23-high / IL-4Rα-high / CD32-low MBC2 phenotype described by Koenig et al. 2024).
- IFN-γ and type-1 response markers on recall. Bruton et al. 2026 found the fate divergence toward a type-1-like response was IFN-γ-dependent — blocking IL-4Rα alone may not supply all conditions for a durable fate change. If the type-1 signal is absent, that is a mechanistic finding to report, not a failed assay.
- Viability and polyclonal control responses (to distinguish true reprogramming from dead or globally unresponsive cells).
- Banked samples for antibody-clone tracking, analyzed before any GO is declared (see §5.6).

**Success requires BOTH foods.** A result in milk only, or egg only, does not advance the dual-reprogramming hypothesis.

---

## 0.5 Milestone architecture

The pilot is one step in a sequence, not the whole cure hypothesis. Each milestone is independently valuable; do not commit to the next until the current one passes.

- **00 — Novelty audit (before any lab work):** Ask the original investigators whether the human post-withdrawal question is already answered or underway. This is the highest-information, lowest-cost step. If they already have the data, contribute to their work instead of duplicating it.
- **01 — Assay feasibility (Stage 0):** Can consented human specimens give a reliable, interpretable recall readout?
- **02 — Post-withdrawal persistence (Conditions C vs D):** Does the functional change remain after pharmacological activity has ended?
- **03 — Mechanism discrimination (clone tracking, proliferation controls, T-cell scope):** Is it altered memory, or selective loss, impaired expansion, or indirect immune effects?
- **04 — Independent replication:** Reproducibility in an independent cohort, including adults allergic to both foods.
- **05 — Clinical translation:** Remaining biological barriers before any regulated human intervention. Out of scope for this pilot.

**Gate 0. Do not proceed past this stage unless every item passes.**

### 1.1 Donors for qualification
- PROPOSED: 3–5 adults (18+) with specialist-documented persistent IgE-mediated allergy to BOTH milk and egg, each with a documented positive supervised food challenge on record. Do not request new challenges or medication withdrawal to fill the study.
- **If dual-allergic donors are scarce, Stage 0 may proceed with single-food-allergic donors (milk-only or egg-only).** Qualification only needs a reliable recall readout; it does not need the dual-allergic cohort. The full pilot (Milestone 02) still requires dual-allergic donors.
- Where feasible, include single-food-allergic donors (milk-only, egg-only) to check specificity, and milk/egg-tolerant donors to establish background.
- Record baked-milk / baked-egg tolerance status, current anti-IgE or immunotherapy use, and any other relevant assay modifiers. Results affected by such modifiers must not count as negative evidence.

### 1.2 Demonstrate measurable recall
- From each donor's peripheral blood mononuclear cells (PBMCs), the core must demonstrate **measurable, repeatable milk- and egg-specific IgE recall in untreated cultures** — separately for each food.
- Repeatability: run untreated recall in replicate wells/cultures and report the variability (coefficient of variation or equivalent). This variability becomes the prespecified threshold the washout result must beat (see §5).
- **Validate that the endpoint is newly produced antibody.** Pre-existing IgE carried over from the donor's blood can contaminate the readout. Prespecify a pre-culture wash to remove carryover IgE and a baseline supernatant measurement, and report IgE produced during culture (post-wash supernatant minus baseline) — or an IgE secretion assay per the core's standard. An endpoint that cannot distinguish new production from carryover cannot support any conclusion.
- **Stop rule:** If untreated recall is not measurable for BOTH foods, STOP. The assay cannot answer the question. Do not proceed to the full pilot, do not re-interpret a failed assay as a negative result.

### 1.3 Lock the assay parameters (core to determine and prespecify)
- Recall stimulus: allergen preparation (e.g., whole milk protein extract, egg white protein extract), dose/concentration, and culture duration. Determine from qualification runs; lock before the pilot starts.
- Blockade agent: anti-IL-4Rα antibody (clinical dupilumab or research-grade equivalent — core to specify). Concentration and exposure duration determined from qualification runs and the Bruton et al. 2026 recall-blockade design; lock before the pilot starts.
- IgE readout method (e.g., ELISA / ImmunoCAP on culture supernatant), including detection limit, quantitation floor, and positive/negative controls. Report continuous values alongside any calls.
- Washout verification method (see §3.3) — must be demonstrated to work in qualification runs before the pilot starts.

---

## 2. Donors and specimens (full pilot)

- **Main cohort (PROPOSED):** 10–12 evaluable adults meeting the Stage 0 dual-allergy criteria. Final number set with the core after qualification (power depends on the assay variability measured in Stage 0).
- **Controls:** single-food-allergic donors and tolerant donors, as in Stage 0, numbers set with the core.
- **Specimens:** Peripheral blood draw(s) only, per the core's ethics-approved protocol. No new food challenges. No medication changes for the study.
- **Evaluability:** A donor counts only if eligibility and specimens are verified, reference and specimen QC pass, and control responses are interpretable. Report all screened and excluded donors with reasons — not just the complete cases.
- **Blinding:** Samples coded; the core runs the assay blinded to condition wherever feasible. Unblinding only after the prespecified analysis.

---

## 3. The four conditions (within each donor, per food)

Run milk and egg as **separate recall series** from the same donor's cells. Every donor gets all four conditions, from the same blood draw, so each donor is their own control. All four arms are processed in parallel on the same day, with the same reagents and the same wash procedure wherever it applies.

### Condition A — Untreated recall (baseline)
1. Culture PBMCs with allergen (milk OR egg) and no blockade.
2. Measure newly produced allergen-specific IgE (primary readout) plus secondary readouts (§0).
3. This is the reference the other two conditions are compared against.

### Condition B — Continuous blockade (on-drug control)
1. Culture PBMCs with allergen + IL-4Rα blockade present throughout recall.
2. Measure the same readouts.
3. Purpose: confirms the drug can suppress IgE production in this assay at all. If B does not suppress versus A, the assay or dose is wrong — stop and troubleshoot, do not interpret C.

### Condition C — Blockade, then washout, then recall (the test)
1. **First recall:** culture PBMCs with allergen + IL-4Rα blockade (same as B).
2. **Washout:** remove the drug by the core's validated wash procedure (repeated washes / medium exchange per the locked protocol).
3. **Verify the washout (§3.3).** Do not proceed to second recall until verification passes.
4. **Second recall:** re-stimulate the same cells with allergen and NO drug present.
5. Measure newly produced allergen-specific IgE plus secondary readouts.
6. Purpose: the only condition that tests durability. If IgE stays low here, that is reprogramming. If it rebounds, that is suppression only.
7. **Observation window (prespecified):** the time between washout and second recall is set by the core in Stage 0 and locked before the pilot. Claims are limited to that window — a result at one time point is not a claim about permanence. A later third recall is a follow-up experiment, not part of this pilot.

### Condition D — Sham washout (untreated recall, wash, second recall)
1. **First recall:** culture PBMCs with allergen and NO blockade (same as A).
2. **Washout:** apply the exact same wash procedure as in Condition C, minus the drug.
3. **Second recall:** re-stimulate the same cells with allergen and NO drug present.
4. Measure newly produced allergen-specific IgE plus secondary readouts.
5. Purpose: the control that makes Condition C interpretable. If IgE also drops on second recall here, the drop is recall fatigue or the wash procedure itself — not reprogramming. Condition C only counts if it beats Condition D, not just Condition A.

### 3.3 Washout verification (mandatory — the result is meaningless without it)
The core must prove, in qualification runs and in the pilot, that the drug is actually gone before second recall. **Both** of the following are required in every counted donor — not one or the other:
- **Direct:** residual anti-IL-4Rα antibody in washed cells/supernatant below the assay's detection limit (e.g., drug-specific ELISA), with the detection limit itself prespecified in Stage 0.
- **Functional:** IL-4Rα signaling recovery — e.g., IL-4-induced STAT6 phosphorylation or CD23 upregulation returns to the untreated level (within a prespecified margin set from Stage 0 data) in an aliquot of the washed cells.
- **Spike-in check (Stage 0 and each run):** add a known amount of drug to a control aliquot and confirm the detection assay sees it. A detection assay that cannot see spiked drug proves nothing when it reports zero.
- Record the verification result for every donor. Any donor whose washout cannot be verified by BOTH methods is **inconclusive, not negative** — exclude from the primary analysis and report separately.
- Prespecify how the core will rule out drug carryover, low viability, and generalized failure to respond as alternative explanations for any low IgE reading. A low IgE value with failed washout verification is a failed experiment, not a positive result.

---

## 4. Controls (every run)

| Control | Purpose |
|---|---|
| Vehicle (no allergen, no drug) | Background IgE production |
| Allergen only (Condition A) | Baseline recall |
| Allergen + blockade (Condition B) | On-drug suppression check |
| Blockade without allergen | Does the drug alone change baseline IgE or viability? |
| Sham washout (Condition D) | Rules out recall fatigue and wash-procedure effects |
| Irrelevant / non-allergenic protein | Specificity of the IgE readout |
| Polyclonal positive control (e.g., anti-IgE or mitogen, per core standard) | Cells are alive and capable of responding |
| Viability stain / cell counts at each stage | Distinguish reprogramming from cell death |
| Absolute memory B-cell counts per condition | Distinguish fate change from selective loss of responsive clones |
| Tolerant-donor cells with allergen | Background / non-allergic response level |

Failed or discordant controls = **indeterminate**, not negative. Report them.

---

## 5. Analysis plan (prespecified before unblinding)

1. **Unit of analysis is the donor, not the replicate well.** Average technical replicates within a donor first; run statistics across donors.
2. **Primary comparison (per food):** Condition C (post-washout second recall) vs Condition D (sham-washout second recall), newly produced allergen-specific IgE. Condition D — not Condition A — is the comparator, because both arms went through a first recall, a wash, and a second recall; the only difference is whether drug was present in the first recall. Report the per-donor difference and the group summary with continuous values. Condition A (first-recall baseline) is reported alongside for context.
3. **Normalize for cell number:** report IgE per viable memory B cell (e.g., per 10³ viable allergen-specific MBCs) alongside raw IgE. Reduced proliferation can mimic reprogramming — fewer cells making the same IgE each is not a fate change. A result that disappears after normalization is not reprogramming.
4. **Two separate thresholds (prespecified in Stage 0):** the **analytical threshold** (assay detection/quantitation floor and replicate variability) and the **biological threshold** (the prespecified % suppression vs Condition D that counts as a real effect). The biological threshold must exceed the analytical threshold by a prespecified margin. Technical variability alone never determines biological success.
5. **Both foods required.** The hypothesis advances only if the threshold is met for milk AND egg.
6. **Viability/competence check:** Suppression counts only in donors whose viability and polyclonal control responses are preserved. Donors failing these are **inconclusive, not negative** — everywhere in this protocol. A failed assay is never a negative finding, and it never justifies a NO-GO on the hypothesis; it justifies stopping expenditure on that assay until it is fixed.
7. **Mechanism scope:** the mixed-PBMC system cannot distinguish B-cell-intrinsic reprogramming from T-cell-mediated effects. Do not claim a B-cell-intrinsic mechanism from this pilot. If the core can run a T-cell-depleted comparison arm, prespecify it; otherwise the conclusion is limited to the PBMC system as a whole.
8. **Clone tracking (required before any GO):** Banked samples from every donor are analyzed for antibody-clone tracking (method specified by the core in Stage 0 — e.g., single-cell BCR sequencing or bulk IgH repertoire). The question it answers: did the same clones change fate, or did the responsive clones simply die or fail to expand? **A GO cannot be declared until clone tracking shows fate change rather than selective loss.** If the functional result is positive but clone tracking cannot distinguish the two, the result stays inconclusive.
7. **Report everything:** all donors, all conditions, all controls, all exclusions with reasons, raw values, and the analysis code. Negative and inconclusive results are reported, not buried.

---

## 6. Go / no-go criteria

**GO to an independent replication cohort ONLY if ALL of the following hold:**
- [ ] Post-washout suppression exceeds the prespecified assay-variability threshold,
- [ ] versus the sham-washout arm (Condition D), not just versus untreated first recall,
- [ ] for BOTH milk and egg,
- [ ] reproducibly across donors (not one donor),
- [ ] with preserved viability and control responses,
- [ ] with washout verified by BOTH methods in every counted donor,
- [ ] and with clone tracking showing the same clones changed fate rather than selective loss of responsive clones.

**NO-GO (do not advance the dual-reprogramming hypothesis on these data) if ANY of the following hold:**
- IgE rebounds after withdrawal despite clear on-drug suppression (Condition B suppresses, Condition C does not) — this is suppression, not reprogramming.
- The sham-washout arm (Condition D) drops as much as Condition C — this is recall fatigue or a wash effect, not reprogramming.
- Clone tracking shows the responsive clones died or failed to expand rather than changing fate.
- The result holds for only one food.

**INCONCLUSIVE (not negative) if:** a control fails, washout cannot be verified, or untreated recall is unmeasurable. Fix the assay or stop — do not call it a negative result.

**Even a clean GO** is evidence for an ex vivo mechanism only. It does not authorize dosing, challenging, or treating anyone. The next step after GO is an independent replication cohort, then — only then — discussion of what an in vivo test would require.

---

## 7. Ethics, oversight, and deliverables

- The core's institutional ethics board (IRB) approves the protocol, consent, recruitment, and specimen handling. The sponsor does not recruit or handle specimens directly.
- Consent covers: blood draw(s), ex vivo use of cells, data sharing in de-identified form, and banking of leftover samples for clone tracking if the donor agrees.
- No personal medical information is disclosed to the sponsor beyond what the core reports in de-identified, aggregate form.
- **Deliverables from the core (required):** locked protocol version, ethics approval reference, donor-level de-identified dataset (raw IgE values, viability, controls, washout verification per donor), analysis code or equivalent record, and a go/no-go memo against §6.
- **Timeline and cost:** quoted by the core after feasibility review. No figures are prespecified here.

---

## 8. Key references (for the core)

- Bruton et al., *Science Immunology* 2026, PMID 41481696 — IL-4/IL-13 blockade during recall redirects IgE-fated memory B cells to long-lived IgG2c+ memory in mice; human type-2 phenotype diminished. (Durable fate switch = mouse result.)
- Koenig et al., *Science Translational Medicine* 2024, PMID 38324637 — type-2-polarized memory B cells (CD23-high / IL-4Rα-high / CD32-low) hold allergen-specific IgE memory.
- Wood et al., *New England Journal of Medicine* 2024 (OUtMATCH Stage 1), PMC11193494 — on-treatment omalizumab thresholds: milk 27/41, egg 34/51 at a single 1,000 mg dose. Joint dual-success rate undetermined by published margins (0–100% for a hypothetical 20-person dual-allergic cohort).
- NCT06369467 (Regeneron linvoseltamab + dupilumab, Phase 1) — short-term plasma-cell depletion on top of chronic dupilumab; asks whether depletion + ongoing drug changes biology. This pilot asks the question the trial does not: does the change persist once the drug is gone?
- HLTH-20149 PR #4007 (rev 21–22) — full project record, including the endpoint audit and the Bos d 6 array pause.

---

## 9. What stays OUT of this protocol

- No food challenges, no dosing, no self-experimentation.
- No peptide administration (the native-peptide route is on HOLD under the PR's mask rule; this pilot uses IL-4Rα blockade as the intervention and native allergen only as an ex vivo recall probe).
- No claim that ex vivo suppression equals clinical tolerance.
- **Long-lived plasma cells are a separate research problem.** This pilot tests memory B-cell recall; it does not address the IgE-producing plasma-cell reservoir, which would continue producing IgE even if memory were fully reprogrammed. The two directions may ultimately complement each other; whether both are necessary is a hypothesis, not a finding.
- **Tissue-resident memory is not sampled.** Conclusions are limited to circulating memory B cells in peripheral blood. Tissue-resident allergic memory may behave differently, and this pilot says nothing about it.
- **Novelty is provisional.** No published study was found resolving the human post-withdrawal question for both milk and egg in persistently allergic adults — but a complete novelty determination requires the full Bruton paper and supplementary methods, unpublished work, and direct communication with the investigators (Milestone 00). If the question is already answered or underway, this protocol is superseded.

# Evidence — HLTH-20488: metformin reduces surface PD-L1 on multiple myeloma cells

## Problem

HLTH-20488 — "Mechanisms of Immune Evasion in Multiple Myeloma: Open Questions
and Therapeutic Opportunities" (Cancers 2021, 13:3213,
DOI 10.3390/cancers13133213; catalog source OpenAlex, opened and read directly).
Multiple myeloma (MM) is the second most common hematologic malignancy and
remains incurable; malignant plasma cells evade immune control in the bone
marrow niche, in part through the PD-1/PD-L1 checkpoint. The review notes a
striking gap: **targeting the PD-1/PD-L1 axis in MM patients never
demonstrated a significant clinical benefit, despite PD-L1 overexpression on
MM cells**. This prediction tests a different intervention on the same axis —
lowering the tumor cells' own PD-L1 protein, rather than blocking the
receptor — using a cheap, safe drug whose PD-L1-lowering mechanism is
established in other cancers but has never been tested in MM.

## Prediction

Treatment of human multiple myeloma cell lines RPMI-8226 and U266 with
metformin (5 mM, 24 h) reduces cell-surface PD-L1 (CD274) by at least 30%
versus vehicle control, measured as median fluorescence intensity (MFI) by
flow cytometry on viable cells.

## Grounding numbers (all verified in the cited papers)

### 1. Metformin degrades PD-L1 through AMPK — Cha et al. 2018

Cha et al., Mol Cell 71(4):606–620.e7, DOI 10.1016/j.molcel.2018.07.030
(PMID 30118680; full text read on PMC, PMCID PMC6786495):

- Metformin-activated AMPK directly binds and phosphorylates PD-L1 at
  Ser195 (S195). S195 phosphorylation induces abnormal PD-L1 glycosylation
  (mannose-rich structures only, vs diverse glycans on wild-type PD-L1),
  ER accumulation, and ER-associated degradation (ERAD) via SEL1L/HRD1.
- Metformin (1.25 to 5 mM, 24 h) reduced PD-L1 **dose- and time-dependently**
  in BT-549 and MDA-MB-231 breast cancer cells, with a clear band shift of
  the mature glycosylated PD-L1 band; the mature band is markedly reduced at
  5 mM (Fig 1H). The same reduction was shown in non-small cell lung cancer
  (H1975, H358) and colon cancer (RKO) cells.
- The more specific AMPK activator AICAR also decreased PD-L1; when AMPK
  was pharmacologically (compound C) or genetically (AMPKα KO) inhibited,
  the reduction was abolished (Fig 1I, S1G).
- Functionally, the reduction in **membrane PD-L1 by flow cytometry after
  metformin 5 mM, 24 h (Fig 1J)** led to a substantial decrease in PD-1
  binding (Fig 1K), and knocking out PD-L1 abrogated metformin-induced
  T-cell-mediated killing (Fig 1L).
- In vivo (4T1 mouse breast tumors): metformin increased the CD8+ CTL
  population **2.2 (±0.58)-fold** and granzyme B release **3.45 (±0.81)-fold**,
  and tumor regression occurred only in immunocompetent mice, not SCID mice.
- **The 30% bar is a chosen conservative threshold**: Cha's flow-cytometry
  MFI reduction (Fig 1J) is graphical only, with no printed percentage; the
  bar is set below the visible effect (mature PD-L1 band strongly reduced at
  5 mM; membrane PD-L1 significantly lower by flow; PD-1 binding
  substantially decreased).

### 2. The AMPK step is confirmed in exactly these MM lines — Wang et al. 2018

Wang et al., J Exp Clin Cancer Res 37:63, DOI 10.1186/s13046-018-0731-5:

- Metformin (5 mM and 20 mM, 24 and 48 h) **upregulated phospho-AMPK
  (Thr172)** in RPMI8226 and U266 cells, repressed mTORC1 and mTORC2
  signaling (p-mTOR Ser2448/Ser2481, p-4EBP1, p-p70S6K, p-AKT Ser473), and
  inhibited proliferation via autophagy and G0/G1 arrest — **not apoptosis**.
- siRNA knockdown of AMPKα1/α2 abolished the growth inhibition: the effect
  is AMPK-dependent in these lines. A NOD-SCID xenograft confirmed
  metformin inhibited tumor growth with AMPK upregulation and mTOR
  downregulation.
- Because metformin at 5 mM causes arrest/autophagy rather than apoptosis
  in these lines, viability should stay high at 24 h; the protocol still
  gates on viable cells and repeats at 2.5 mM if viability falls below 70%.

### 3. The target is present on MM cells, and the assay is established in these lines

- Liu et al., Blood 110(1):296–304, DOI 10.1182/blood-2006-10-051482
  (PMID 17363736): B7-H1 (PD-L1) was expressed in **most MM plasma cells**
  (n = 82; median 23% positive, range 0–92%) but not in cells from MGUS
  patients or healthy donors (median 1%). Expression was increased or
  induced by IFN-γ and TLR ligands. MM plasma cells stimulated with IFN-γ
  inhibited CTL generation, and this was blocked by anti-B7-H1 antibody.
- Iwasa et al., Oncotarget 10:1903–1917, DOI 10.18632/oncotarget.26726
  (PMID 30956773): MM cell lines (including RPMI8226, MM.1S, KMS-11) and
  primary MM cells **expressed PD-L1 on their surface at varying levels**,
  measured by flow cytometry (MFI) — the exact assay this prediction uses.
  IFN-γ dose-dependently increased surface PD-L1 on MM.1S and RPMI8226
  (10 to 1000 U/mL); 100 U/mL for 24 h is the standard induction condition,
  used here as the pre-specified contingency arm and as an optional
  secondary arm.

### 4. Gap verification — genuinely untested in MM

- Targeted searches ("metformin PD-L1 multiple myeloma RPMI-8226 U266";
  "metformin PD-L1 myeloma plasma cells") return metformin's known
  anti-MM activity (proliferation, apoptosis, autophagy, synergy with
  dexamethasone/FTY720) and reviews citing Cha et al. as a general
  mechanism — **no paper measures PD-L1 expression, surface or total,
  after metformin in any MM cell line or primary MM cell**.
- The closest adjacent work is in acute myeloid leukemia: metformin (2 mM,
  3 days) sensitized AML lines (OCI-AML3, HL60, NB4) to cytotoxic
  lymphocytes by increasing NKG2D ligands and ICAM-1 (Sci Rep 2022,
  DOI 10.1038/s41598-022-05470-x) — a different mechanism, a different
  disease, and it did not test PD-L1 in MM.
- A sibling hunt rejected a different PD-L1 angle in MM (Prevotella
  melaninogenica/butyrate + anti-PD-L1/anti-TIGIT in Vk*MYC mice) as a dead
  end; that was a microbiome-plus-checkpoint-blockade combination in a mouse
  model, not metformin lowering tumor PD-L1 in human MM lines. No overlap.

## Honest caveats

- **Conflicting AMPK report.** Zi et al., Cancer Lett 356:443–453,
  DOI 10.1016/j.canlet.2014.09.050, reported that metformin inhibited MM
  proliferation via IGF-1R/PI3K/AKT/mTOR and stated "our results did not
  show AMPK to be activated". Wang et al. 2018 directly contradicts this,
  showing p-AMPK (Thr172) upregulation at 5 mM in RPMI8226 and U266 with
  AMPK-dependent growth inhibition. The two studies used different lines,
  doses and readouts; this prediction tests which account holds for PD-L1,
  and the compound C arm adjudicates the mechanism.
- **Supraphysiological dose.** 5 mM metformin is far above diabetic plasma
  levels (~10–40 µM). This is an in vitro mechanistic test at the dose both
  grounding papers used, not a clinical dosing claim. A positive result
  would motivate testing lower, clinically relevant exposures and AMPK
  activators with better potency, not immediate clinical use.
- **Clinical blockade failed.** PD-1/PD-L1 antibodies never showed
  significant benefit in MM (source review). Lowering tumor PD-L1 protein
  is a different intervention from receptor blockade, and this prediction
  tests only the tumor-cell-intrinsic mechanism — it makes no clinical
  efficacy claim.
- **Baseline PD-L1 varies by line.** Iwasa et al. show baseline surface
  PD-L1 varies across MM lines; one patent document even calls RPMI-8226
  PD-L1 "negligible". The pre-specified IFN-γ-induction contingency handles
  a line whose baseline signal is too low to quantify.
- **The 30% bar is chosen, not measured.** Cha's flow reduction is
  graphical only; 30% sits below the visible effect and below the 2.2-fold
  CTL-population and 3.45-fold granzyme B increases seen in vivo.

## References

1. Problem source review: Cancers 2021, 13:3213 — https://doi.org/10.3390/cancers13133213
2. Cha et al. 2018, Mol Cell 71:606–620.e7 — https://doi.org/10.1016/j.molcel.2018.07.030
3. Wang et al. 2018, J Exp Clin Cancer Res 37:63 — https://doi.org/10.1186/s13046-018-0731-5
4. Liu et al. 2007, Blood 110:296–304 — https://doi.org/10.1182/blood-2006-10-051482
5. Iwasa et al. 2019, Oncotarget 10:1903–1917 — https://doi.org/10.18632/oncotarget.26726
6. Zi et al. 2015, Cancer Lett 356:443–453 (caveat) — https://doi.org/10.1016/j.canlet.2014.09.050

# Evidence — HLTH-20543 wet-lab prediction: salinomycin vs CD44+/ALDH1+ bladder cancer stem cells

## The prediction

In CD44+/ALDH1+ bladder cancer stem cells (T24-derived tumor spheres and
FACS-sorted CD44+ T24 cells), salinomycin at 2 µM or below reduces sphere
formation by ≥50% and depletes the CD44+/ALDH1+ fraction by ≥2-fold versus
vehicle, with an IC50 of at most 2 µM for the CSC-enriched fraction, and the
CSC-enriched fraction is at least 5-fold more sensitive than the bulk T24
population.

## Grounding numbers (all from the cited papers, none invented)

- **Gupta et al., Cell 2009** (DOI 10.1016/j.cell.2009.06.034): high-throughput
  screen of ~16,000 compounds; salinomycin reduced the proportion of breast
  CSCs by **>100-fold relative to paclitaxel**; IC50 ~10-fold lower for
  CSC-enriched HMLEshEcad cells than for control cells; nigericin ~7-fold
  selective in the same screen.
- **Qi et al., Med Res Rev 2022** (DOI 10.1002/med.21870): EC50 of salinomycin
  killing CSC-high glioblastoma cells **~1.25 µM**; IC50 against medulloblastoma
  cells **0.1–2 µM**; effective concentration eliminating CSC-high neuroblastoma
  cells **~1–2 µM** in <48 h; EC50 on CSC-high pancreatic cancer cells ~0.5–2 µM.
  The 2 µM bar in this prediction sits at the top of that published range.
- **Liu et al., Chem Biol Interact 2018** (DOI 10.1016/j.cbi.2018.09.018):
  salinomycin suppressed sphere formation and decreased CD105/ALDH1/CD44
  stemness markers in renal cell carcinoma lines 786-O and ACHN — the closest
  analogue: another urological cancer's CSCs.
- **Chan et al., PNAS 2009** (DOI 10.1073/pnas.0906549106): bladder
  tumor-initiating cells are Lineage−CD44+CK5+CK20−, functionally defined by
  xenograft tumor formation recapitulating the original tumor's heterogeneity.
  This is the CSC definition used in the protocol.
- **Hu Qu et al., Asian Pac J Trop Med 2015** (8:575–578): salinomycin
  suppressed T24 bladder cancer cell proliferation, migration and invasion
  (metastatic lesions in a rat model fell from a mean of 1.59 to 0.6) — bulk
  cells only; no CSC subpopulation was tested.

## Why this pairing, and why it is the problem's own open question

The problem's source review, **Boesch et al., The Oncologist 2016**
(DOI 10.1634/theoncologist.2016-0159), argues that ionophore-antibiotic
susceptibility depends on the CSC definition: side-population/transporter-defined
CSCs (e.g. ovarian, melanoma) evade salinomycin via ABCB1/ABCG2 efflux, while
CD44-defined CSCs (breast, brain) should be more sensitive because drug
transporters are not necessarily co-expressed. Bladder CSCs are CD44+/ALDH1+
defined, so the review's own reasoning predicts sensitivity — but no one has
tested it.

## Verification that the test is genuinely unreported

Searched (2026-11-30): "salinomycin bladder cancer stem cells", "salinomycin
bladder cancer cells IC50", "salinomycin urothelial carcinoma stem-like cells
tumor-initiating", "salinomycin bladder cancer stem sphere formation CD44
ALDH1", plus checks of cervical, thyroid, renal and head-and-neck CSCs.
Findings: salinomycin has been tested in bulk bladder T24 cells only (Hu Qu
2015; a 2025 KDM1A/UPR paper, also bulk T24). Cervical CSCs (2022, salinomycin
nanoparticles), renal CSCs (Liu 2018), HNSCC CSCs (Kuo 2012) and thyroid bulk
cells (Alqahtani 2020, medullary carcinoma) are all already tested, so those
pairings were rejected. No paper, review table, or abstract reports salinomycin
against CD44+/ALDH1+ bladder cancer stem cells, sphere formation, or the
CD44+/ALDH1+ fraction in any bladder model.

## Caveats (stated, not hidden)

- The review's own resistance mechanism is the main risk to the prediction:
  if the bladder CSC fraction expresses high ABCB1/ABCG2, efflux could protect
  it and the prediction fails — that is exactly what makes the test falsifiable
  and informative.
- The 5-fold selectivity bar is half the ~10-fold IC50 selectivity Gupta et
  al. measured for breast CSCs vs non-CSCs: a deliberately conservative bar.
- Salinomycin's systemic toxicity (neuronal/mucosal at high doses) is a
  clinical concern, not a confounder for this in-vitro test; the protocol
  includes normal urothelial SV-HUC-1 cells as a toxicity control.

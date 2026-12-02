# Evidence — HLTH-20176 wet-lab prediction: ganoderic acid K in MCF-7

## Problem
HLTH-20176 — "Medicinal Mushroom Science: History, Current Status, Future Trends, and
Unsolved Problems" (Wasser, Int J Med Mushrooms 2010, DOI 10.1615/intjmedmushr.v12.i1.10).
Problem link: https://unsolvedscience.org/problems/HLTH-20176
Verified free at build time: not in `origin/main` submissions, no open PR for HLTH-20176
(only SOC-20176, a different problem, has an open PR).

## Prediction
Purified ganoderic acid K (GAK; C32H46O9, CAS 104700-95-0) from *Ganoderma lucidum*
inhibits proliferation of the human breast adenocarcinoma line MCF-7 with an IC50 of at
most 25 µM after 48 h of exposure (MTT assay).

## Grounding numbers (all verified in the cited papers)
- Yue et al., Phytomedicine 2010, 17(8-9):606-13, DOI 10.1016/j.phymed.2009.12.013
  (PMID 20092987): five purified ganoderic acids, 48 h treatment of HeLa human cervical
  carcinoma cells, IC50 values GAF 19.5 ± 0.6 µM, **GAK 15.1 ± 0.5 µM**, GAB 20.3 ± 0.4 µM,
  GAD 17.3 ± 0.3 µM, GAAM1 19.8 ± 0.7 µM. GAK is the most potent of the five.
  The same paper reports the five acids alter proteins involved in cell proliferation /
  cell death, oxidative stress, calcium signalling and ER stress (2-DE + MALDI-TOF MS/MS).
- The 25 µM bar is ~1.7-fold above the measured HeLa IC50 — a conservative bar for a
  different carcinoma line, and it is falsifiable: an IC50 above 25 µM, or no
  dose-dependence, refutes the prediction.
- Wasser 2010 (problem source) and Wasser 2011, Appl Microbiol Biotechnol 89:1323-32,
  DOI 10.1007/s00253-010-3067-4, document the antitumor scope of medicinal-mushroom
  triterpenoids; ganoderic acids are the best-characterised cytotoxic triterpenoids of
  *G. lucidum*.

## Gap verification — genuinely untested
Targeted searches performed 2026-11-30 (all via web search, results inspected):
- `"ganoderic acid K" MCF-7 breast cancer` — no report of purified GAK tested against
  MCF-7. Hits were reviews of *G. lucidum* in general and P-glycoprotein work in
  MCF-7/ADR with other lanostane derivatives, not purified GAK proliferation data.
- `"ganoderic acid K" A549 OR PC-3 OR SW480 OR SGC-7901` — no report of purified GAK
  tested against any of those lines either; the only purified-GAK proliferation data
  found anywhere is the HeLa study above.
- `"ganoderic acid T" A549` — showed A549 is already tested for the *related* acid
  GA-T (NTU thesis: GA-T induces autophagy and blocks TGF-β-induced EMT in A549, and
  suppresses A549 xenografts), so A549 was rejected as the target line for GA-T;
  the prediction therefore uses GAK, not GA-T, and MCF-7, not A549.
- Crude *G. lucidum* methanolic extract has been tested in MCF-7 (IC50 209.6 µg/mL;
  Table 4, Int J Mol Sci 2022, PMC9408863) — but that is a crude extract, a different
  material from purified ganoderic acid K, so the purified-compound test in MCF-7
  remains unreported.

## Caveats (stated honestly)
- Single-model anchor: the bar rests on one published cell line (HeLa). The 25 µM bar
  allows ~1.7-fold of slack for line-to-line variation; if MCF-7 is intrinsically less
  sensitive than HeLa, the prediction can fail even though GAK is genuinely cytotoxic.
- GAK is also reported as an angiotensin-converting enzyme inhibitor (vendor data);
  that activity is unrelated to the proliferation readout and is not part of the claim.
- The benchchem secondary literature contains inconsistent units for some ganoderic
  acids (e.g. GA-A/GA-DM values quoted in µg/mL in the hundreds); no numbers from
  those secondary tables are used here — every number above is from the primary
  peer-reviewed papers cited.

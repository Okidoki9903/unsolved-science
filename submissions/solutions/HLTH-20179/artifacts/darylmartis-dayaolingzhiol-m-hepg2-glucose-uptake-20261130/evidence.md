# Evidence — HLTH-20179 wet-lab prediction: (+)-dayaolingzhiol M in insulin-resistant HepG2 cells

## Problem
HLTH-20179 — "Medicinal Mushrooms for Glycemic Control in Diabetes Mellitus: History,
Current Status, Future Perspectives, and Unsolved Problems (Review)" (2011, 194 citations).
Problem link: https://unsolvedscience.org/problems/HLTH-20179
Problem source as recorded in the repo catalog: DOI 10.1615/intjmedmushr.v13.i5.10.
Caveat: the publisher page for that DOI could not be opened (Begell House access wall,
"Access Denied") — the source is cited as recorded in the catalog, contents not
independently verified. The prediction itself does not depend on that review; it is
grounded in the two primary papers below.
Verified free at build time: not in `origin/main` submissions, no open PR for HLTH-20179.

## Prediction
Purified (+)-dayaolingzhiol M (compound 5, C21H28O6, from *Ganoderma lucidum*;
absolute configuration 9S) at 20 µM increases insulin-stimulated glucose uptake by at
least 1.5-fold in insulin-resistant human HepG2 hepatocytes after 24 h
(2-deoxyglucose/glucose-oxidase assay), with no cytotoxicity at that dose
(viability ≥ 80% of control by CCK-8).

## Grounding numbers (all verified in the cited papers)
- Zhang et al., Front Chem 2021, 9:772740, DOI 10.3389/fchem.2021.772740
  (PMID 34805099; PMCID PMC8595597): five pairs of meroterpenoid enantiomers
  (dayaolingzhiols I–M, compounds 1–5) isolated from *G. lucidum* fruiting bodies.
  (+)-5 (dayaolingzhiol M, C21H28O6, 9S) at 20 µM activated p-Akt and p-AMPK
  phosphorylation and improved glucose uptake dose-dependently in insulin-resistant
  C2C12 myotubes (insulin resistance induced by 100 nM insulin for 24 h). No
  cytotoxicity at 20 µM by CCK-8 (only (+)-4 and (–)-4 showed any cytotoxicity).
  (+)-4 (dayaolingzhiol L) inhibited MDA-MB-231 migration dose-dependently at
  10, 20 and 30 µM in the wound-healing assay, with weak effect on viability at
  20 µM — a different compound and a different assay from this prediction.
- Yu et al., ACS Omega 2021, 6(44):29804–29813, DOI 10.1021/acsomega.1c04244:
  FYGL-3 and FYGL-3-P (proteoglycan fractions of *G. lucidum*) significantly
  enhanced insulin-provoked glucose uptake in insulin-resistant HepG2 cells at
  100 µg/mL (glucose oxidase method). This establishes the insulin-resistant HepG2
  model as a responsive liver model for *Ganoderma* actives acting through the
  same Akt/AMPK insulin-signalling pathway that (+)-5 activates in muscle cells.
- The 1.5-fold bar is a chosen conservative threshold, not a published number:
  the C2C12 effect of (+)-5 was reported as a dose-dependent, significant
  improvement with the exact Figure 6D fold-change shown graphically only. The bar
  sits below a "significant" effect at the same 20 µM dose in the sister model.

## Gap verification — genuinely untested
Targeted searches performed 2026-11-30 (all via web search, results inspected):
- `"dayaolingzhiol" HepG2` / `"dayaolingzhiol" "3T3-L1"` — no report of any
  dayaolingzhiol tested in HepG2 or 3T3-L1 cells. Hits were unrelated glucose-uptake
  papers (dihydromyricetin in 3T3-L1, daphnetin in HepG2).
- `"dayaolingzhiol M" OR "(+)-5" Ganoderma insulin resistant cells` — only the
  Zhang 2021 paper itself (C2C12 + MDA-MB-231), the Tang et al. 2026 review of
  fungal meroterpenoids (Chem Biodivers, DOI 10.1002/cbdv.71889) citing Zhang 2021
  for exactly those two assays, and total-synthesis papers using dayaolingzhiol M
  as a precursor.
- `"dayaolingzhiol" BT-549 OR Hs578T OR "MDA-MB-468"` — no dayaolingzhiol tested in
  any TNBC line other than MDA-MB-231 (the review notes only that *different*
  G. cochlear meroterpenoids, compounds 153/156, inhibited BT549 migration).
- FYGL, the other *Ganoderma* glucose-uptake active, was checked and rejected as
  the predicted compound: it is already tested in HepG2 (Yu 2021), L6 myoblasts
  (Yang 2018, Food Funct, DOI 10.1039/C7FO01489A) and palmitate-induced C2C12
  myotubes (ACS Omega 2023, 8:30359–30373) — no untested model remains.

## Risk / honest boundary
- (+)-5 is a newly described natural product (2021) isolated in milligram quantities
  (1.3 mg from 30 kg fruiting bodies; enriched from *G. cochlear* for the
  enantiomers); a testing lab would need to re-isolate or synthesise it. This is a
  material-availability caveat, not a falsification of the prediction.
- The mechanism (Akt/AMPK activation) was shown in muscle cells; the liver-cell
  prediction assumes the same pathway operates in HepG2, which the FYGL HepG2
  precedent supports but does not prove for this compound.

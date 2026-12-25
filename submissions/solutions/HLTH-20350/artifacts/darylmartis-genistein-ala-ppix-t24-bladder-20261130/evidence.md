# Evidence — HLTH-20350: genistein enhances ALA-mediated PpIX accumulation in T24 bladder cancer cells

## Problem
HLTH-20350 — "Unsolved Problems in 5-aminolevulinic Acid Based Photodynamic Diagnosis:
Quantification of Fluorescence and Molecular Mechanism of Porphyrin Accumulation"
(Kajimoto & Kuroiwa 2011, J Japan Soc Laser Surg Med 32(2):143–148,
DOI 10.2530/jslsm.32.143; catalog source OpenAlex W2570786287).
The review states two unsolved problems of 5-ALA photodynamic diagnosis (PDD):
(1) fluorescence intensity is judged subjectively by eye, and
(2) the mechanism of porphyrin (protoporphyrin IX, PpIX) accumulation in tumor
tissue "has not been well established". This prediction tests one mechanism of
that accumulation — ABCG2-mediated PpIX efflux plus heme-synthesis enzyme
levels — in the cancer type where ALA-PDD is most established clinically
(bladder), in a cell line where the combination has never been tested.

## Prediction
Pretreatment of human bladder transitional cell carcinoma T24 cells with the
soy phytoestrogen genistein (50 µM, 48 h) followed by 5-aminolevulinic acid
(ALA, 0.5 mmol/L, 4 h) increases intracellular protoporphyrin IX (PpIX)
fluorescence at least 2-fold versus ALA alone, measured by flow cytometry
(excitation 488 nm, emission 650 nm) on viable cells.

## Grounding numbers (all verified in the cited papers)

### 1. Genistein raises ALA-mediated PpIX in ABCG2-expressing cancer cells
Fujita et al. 2016, Cancer Res 76(7):1837–1846, DOI 10.1158/0008-5472.CAN-15-1484
(read in full on the AACR site):
- A549 human lung adenocarcinoma cells express high endogenous ABCG2; U937
  histiocytic lymphoma cells express little. ALA-mediated PpIX accumulation
  was significantly lower in A549 than in U937.
- Genistein (5–50 µM) increased ALA-mediated PpIX accumulation in A549 in a
  dose- and time-dependent manner, **~2-fold**, similar to the specific ABCG2
  inhibitor Ko143 (1 µM). Neither Ko143 nor genistein promoted PpIX
  accumulation in low-ABCG2 U937 cells — the effect tracks ABCG2.
- ABCG2 knockdown (siRNA) abolished the genistein/Ko143 effect; ABCG2
  overexpression in HEK cells (ST-HEK) made ALA fail to raise PpIX, and
  genistein/Ko143 restored it. Mechanism 1: genistein functionally represses
  ABCG2-mediated PpIX efflux.
- **48-h genistein pretreatment (50 µM) raised ALA-mediated PpIX 3.7-fold in
  A549**, and significantly in five further ABCG2-expressing lines: H1299
  (lung), T98G (glioblastoma), MDA-MB-231 (breast), MeWo (melanoma), DLD-1
  (colorectal). Mechanism 2: long-term genistein upregulated heme-synthesis
  genes ALAD, PBGD, UROS, UROD, CPOX and PPOX, accelerating the rate of PpIX
  synthesis.
- In vivo: systemic genistein preconditioning (10 mg/kg/day i.p., 3 days)
  raised PpIX accumulation **1.8-fold** in an A549 xenograft; PpIX peaked
  4 h after ALA administration. ALA-PDT cell death increased 1.8-fold with
  genistein pretreatment in A549.
- The 2-fold bar in this prediction is the **low end** of the published
  range (2-fold acute in A549; 3.7-fold with 48-h pretreatment; 1.8-fold
  in vivo).

### 2. Genistein + ALA has been tested in other cancers — but never in bladder
- Glioma: genistein (with SnPP and deferoxamine) increased 5-ALA-induced
  PpIX fluorescence in U87MG, U87wtEGFR and U87vIII glioblastoma lines
  (Front Surg 2019, 6:41, DOI 10.3389/fsurg.2019.00041); Ko143 and lapatinib
  (ABCG2 inhibitors) enhanced ALA-PpIX several-fold in glioma lines H4,
  SW1088, U-87 and IDH1-mutant cells (Biochem Pharmacol 2022, 200:115031,
  DOI 10.1016/j.bcp.2022.115031).
- Renal cell carcinoma: Ko143 significantly increased intracellular PpIX in
  RCC lines with ABCG2 activity (786-O, 769-P, A-704, Caki-1, Caki-2);
  lapatinib was strongest (J Photochem Photobiol B 2020, 211:112017,
  DOI 10.1016/j.jphotobiol.2020.112017).
- Lung: genistein ~2-fold (acute) and 3.7-fold (48-h pretreatment) in A549
  (Fujita et al. 2016, above).
- **Bladder: no test exists.** Fujita et al. purchased T24 cells for their
  study (listed in Methods alongside A549, HEK293T, T98G, MDA-MB-231, MeWo,
  DLD-1, H1299) but T24 appears in no genistein result — the reported
  genistein lines are A549, H1299, T98G, MDA-MB-231, MeWo and DLD-1 only.
  Targeted searches for genistein + 5-aminolevulinic acid + bladder/T24/RT4/
  5637 return only genistein-alone studies in T24 (below) and ALA-PDT
  studies without genistein. This is notable because ALA-PDD is a standard
  bladder-cancer diagnostic: in 875 patients / 1,713 procedures, ALA-PDD
  detected 92.0% of tumor lesions vs 76.3% for white-light endoscopy
  (Stepp et al. 2007, Urology 69:260–264, DOI 10.1016/j.urology.2006.10.015).

### 3. T24 expresses the mechanistic target, ABCG2
- Ning et al. 2009 (J Int Med Res 37:621–630, DOI 10.1177/147323000903700304):
  side-population (SP) cells isolated from T24 express the ABCG2 protein;
  SP cells are more proliferative, colony-forming and chemo-/radioresistant
  than non-SP cells, attributed to ABCG2.
- Yang et al. 2014 (Biochim Biophys Acta 1842:2073–2086,
  DOI 10.1016/j.bbadis.2014.07.007): SP cells from T24 and UM-UC-3 bladder
  lines have higher ABCG2 (and MDR1) mRNA than bulk or non-SP cells, and
  are resistant to gemcitabine, mitomycin and cisplatin.

## Honest caveats (stated in the submission)
1. **Bulk-T24 ABCG2 is lower than A549's.** In T24, ABCG2 is enriched mainly
   in the side-population subfraction, not uniformly high across the bulk
   population as in A549. The efflux-blocking arm of the mechanism may
   therefore be weaker in bulk T24 than in A549. The prediction also rests
   on mechanism 2 — genistein's upregulation of heme-synthesis enzymes
   (ALAD, PBGD, UROS, UROD, CPOX, PPOX) — which does not depend on ABCG2
   level. The Ko143 positive control in the protocol distinguishes the two:
   if Ko143 + ALA fails to raise PpIX in T24, the efflux arm is void in
   this line.
2. **Genistein alone is cytotoxic to T24.** Park et al. 2019 (Antioxidants
   8:327, DOI 10.3390/antiox8090327): genistein induces G2/M arrest and
   caspase-dependent apoptosis in T24 via ROS-dependent PI3K/Akt inhibition.
   The protocol therefore measures PpIX per viable cell (flow-cytometry
   gating on viable cells) and falls back to 25 µM genistein if viability
   at 50 µM drops below 50% — 25 µM is still within the effective 5–50 µM
   range in A549. (Fujita et al. also saw 25–50 µM genistein inhibit A549
   growth over 48 h, yet the cells remained assayable.)
3. **The 4-h ALA exposure** matches the time of peak PpIX accumulation after
   ALA administration in Fujita et al.'s xenograft experiment; the in-vitro
   ALA duration in that paper is not stated explicitly in the text, so 4 h
   is the protocol's chosen exposure, not a quoted value.
4. The problem's source review is from 2011 and frames coproporphyrinogen
   oxidase (CPOX) as a candidate key enzyme for porphyrin accumulation;
   genistein upregulates CPOX among other heme-synthesis genes, which is
   consistent with, but does not prove, that hypothesis.

## Why this is a genuine prediction, not a re-run
Same compound (genistein) and same readout (ALA-PpIX fluorescence) as
Fujita et al. 2016, but a new, clinically central model (human bladder
cancer T24) in which the combination has never been tested, with a numeric
bar (≥2-fold) set at the low end of the published effect range, a
mechanistic positive control (Ko143), and a pre-stated fallback dose.

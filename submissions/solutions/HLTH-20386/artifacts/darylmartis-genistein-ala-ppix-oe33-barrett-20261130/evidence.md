# Evidence — HLTH-20386: genistein enhances ALA-mediated PpIX accumulation in OE33 Barrett's adenocarcinoma cells

## Problem

HLTH-20386 — "PDT for Barrett's esophagus: Status and unsolved problems"
(Photodiagnosis and Photodynamic Therapy 2005, DOI 10.1016/s1572-1000(05)00032-3;
catalog source OpenAlex). Photodynamic therapy (PDT) with 5-aminolevulinic
acid (ALA) is an established endoscopic treatment for Barrett's dysplasia and
early adenocarcinoma, but its tumor selectivity is weak: the photosensitizer
protoporphyrin IX (PpIX) accumulates only slightly more in carcinoma than in
normal esophageal mucosa, so bulky tumors are not eradicated. This prediction
tests a published PpIX-boosting mechanism — genistein repression of
ABCG2-mediated PpIX efflux plus upregulation of heme-synthesis enzymes — in
the Barrett's adenocarcinoma cell line where the combination has never been
tested.

## Prediction

Pretreatment of human esophageal adenocarcinoma OE33 cells with the soy
phytoestrogen genistein (50 µM, 48 h) followed by 5-aminolevulinic acid (ALA,
0.5 mmol/L, 4 h) increases intracellular protoporphyrin IX (PpIX) fluorescence
at least 2-fold versus ALA alone, measured by flow cytometry (excitation
488 nm, emission 650 nm) on viable cells.

## Grounding numbers (all verified in the cited papers)

### 1. Genistein raises ALA-mediated PpIX in ABCG2-expressing cancer cells

Fujita et al. 2016, Cancer Res 76(7):1837–1846,
DOI 10.1158/0008-5472.CAN-15-1484 (abstract verified on the AACR site):

- A549 human lung adenocarcinoma cells express high endogenous ABCG2; U937
  histiocytic lymphoma cells express little. ALA-mediated PpIX accumulation
  was significantly lower in A549 than in U937.
- Genistein (5–50 µM) increased ALA-mediated PpIX accumulation in A549 in a
  dose- and time-dependent manner, **~2-fold**, similar to the specific ABCG2
  inhibitor Ko143 (1 µM). Neither Ko143 nor genistein promoted PpIX
  accumulation in low-ABCG2 U937 cells — the effect tracks ABCG2.
- ABCG2 knockdown (siRNA) abolished the genistein/Ko143 effect; ABCG2
  overexpression in HEK cells made ALA fail to raise PpIX, and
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

### 2. OE33 expresses the mechanistic target, ABCG2, and is a Barrett's adenocarcinoma line

- Jiménez et al. 2017 (Front Pharmacol 8:321,
  DOI 10.3389/fphar.2017.00321): the OE33 cell line was established from an
  adenocarcinoma of the lower esophagus arising in Barrett's esophagus.
  OE33 (and OE19) express ABCG2 mRNA; OE33 cells surviving 5-fluorouracil
  exposure exhibited increased ABCG2 expression alongside the cancer-stem
  marker CD24 and increased resistance to apoptosis.
- A review of ABC transporters in esophageal cancer (Int J Mol Sci 2018,
  19:868) likewise records ABCG2 dysregulation in 5-fluorouracil-resistant
  OE33/OE19 models and ABCG2 upregulation in esophageal side-population
  cells.

### 3. OE33 is a validated ALA-PDT model — but the PpIX booster tested there works by a different mechanism

- Gillissen et al. 2021 (BMC Cancer 21:971,
  DOI 10.1186/s12885-021-08667-x): OE33 cells treated with ALA (150 µM) +
  LED light accumulate PpIX and die by ALA-PDT. Pretreatment with alectinib
  (10 µM, 24 h) increased PpIX-specific fluorescence and concomitantly cell
  death in OE33 (and in MDA-MB-231, MKN28, SW480, H460, H1299). Alectinib
  acts by inhibiting ferrochelatase (FECH), the enzyme that converts PpIX
  to heme — a **different mechanism** from genistein's ABCG2 repression plus
  heme-synthesis upregulation. This shows the OE33 ALA-PDT system is
  responsive to PpIX boosting, while leaving the genistein mechanism
  untested in this line.
- An earlier abstract (Gastroenterology 2000, 118:A39) likewise showed
  5-ALA photoradiation kills OE33 cells dose-dependently (IC50 32 µM),
  confirming OE33 as an ALA-PDT-responsive line.

### 4. The clinical gap this prediction addresses

- ALA-PDT in 12 patients with Barrett's adenocarcinoma (J Photochem
  Photobiol B 1999; PII S1011-1344(99)00129-3): quantitative fluorescence
  photometry showed PpIX in carcinoma was only **1.4×** that in normal
  esophageal mucosa, and higher ALA doses raised PpIX in all tissues
  without improving the tumor:normal differential. One carcinoma-in-situ
  was eradicated, but **the tumor bulk in the other carcinomas was not
  significantly reduced**. A PpIX booster that acts selectively in tumor
  cells — as genistein does via ABCG2, which is overexpressed in resistant
  tumor fractions — is exactly what this weak differential calls for.
- Gossner et al. 1999 (Cancer 86:1921–1928, PMID 10570414): in 27 patients
  with high-grade dysplasia / early esophageal carcinoma, ALA-PDT
  eradicated high-grade dysplasia in all patients but eliminated mucosal
  cancer in only 10 of 19 cases — again, efficacy limited to thin,
  superficial lesions.

### 5. Genistein + ALA has been tested in other cancers — but never in any esophageal line

- Lung: genistein ~2-fold (acute) and 3.7-fold (48-h pretreatment) in A549
  (Fujita et al. 2016, above).
- Glioma: genistein (with SnPP and deferoxamine) increased 5-ALA-induced
  PpIX fluorescence in U87MG, U87wtEGFR and U87vIII glioblastoma lines
  (Front Surg 2019, 6:41, DOI 10.3389/fsurg.2019.00041); Ko143 and
  lapatinib enhanced ALA-PpIX several-fold in glioma lines H4, SW1088,
  U-87 and IDH1-mutant cells (Biochem Pharmacol 2022, 200:115031,
  DOI 10.1016/j.bcp.2022.115031).
- Renal cell carcinoma: Ko143 significantly increased intracellular PpIX
  in RCC lines with ABCG2 activity (786-O, 769-P, A-704, Caki-1, Caki-2)
  (J Photochem Photobiol B 2020, 211:112017,
  DOI 10.1016/j.jphotobiol.2020.112017).
- Bladder: genistein + ALA predicted (not yet tested) in T24 cells in a
  sibling submission for HLTH-20350 — a different problem and cell line.
- **Esophagus: no test exists.** Targeted searches for genistein +
  5-aminolevulinic acid + esophageal/Barrett/OE33/OE19 return only
  genistein-alone studies in esophageal squamous lines (below) and ALA-PDT
  studies without genistein.

## Verification that the test is genuinely unreported

Searched (2026-11-30):

- "genistein 5-aminolevulinic acid protoporphyrin esophageal Barrett
  adenocarcinoma photodynamic" — returns ALA-PDT clinical work in
  Barrett's (no genistein), ALA-PpIX work in CP-A/CP-B metaplasia/dysplasia
  lines (no genistein), and no genistein + ALA esophageal paper.
- "OE33 cells 5-aminolevulinic acid protoporphyrin IX photodynamic
  therapy in vitro" — returns Gillissen et al. 2021 (alectinib, not
  genistein) and the 2000 hypericin/5-ALA abstract (no genistein).
- "OE33 ABCG2 expression side population" — returns Jiménez et al. 2017
  and the ABC-transporter review; ABCG2 is expressed in OE33.
- "genistein OE33 esophageal adenocarcinoma cell viability growth
  inhibition" — returns Gao et al. 2020 (below) in squamous lines only;
  no genistein study in OE33 or any esophageal adenocarcinoma line.
- "Fujita 2016 genistein protoporphyrin IX ABCG2 A549 3.7-fold" — AACR
  abstract confirms the ~2-fold and 3.7-fold figures.

## Honest caveats

- Bulk-OE33 ABCG2 expression is lower than A549's high endogenous ABCG2
  (detectable mRNA; upregulated in 5-FU-surviving fractions), so the
  efflux arm of the mechanism may be weaker in OE33 than in A549. The
  prediction also rests on genistein's second mechanism — upregulation of
  heme-synthesis enzymes (ALAD, PBGD, UROS, UROD, CPOX, PPOX) — which does
  not depend on ABCG2 levels. The Ko143 positive control in the protocol
  tests the efflux arm directly.
- Genistein alone is cytotoxic to esophageal cancer cells: Gao et al.
  2020 (Aging 12:6240–6259, DOI 10.18632/aging.103019) found genistein
  inhibited proliferation of esophageal squamous lines Eca-109, EC9706
  and CaES-17 with 48-h IC50s of 5, 15 and 12 µM, while sparing normal
  Het-1A esophageal epithelial cells (IC50 125 µM). OE33 (adenocarcinoma)
  was not tested, and 50 µM genistein for 48 h may reduce OE33 viability
  substantially — hence PpIX is measured per viable cell by flow
  cytometry, with a 25 µM repeat if viability falls below 50% (the
  falsification criterion covers this).
- Alectinib already boosts PpIX in OE33 (Gillissen et al. 2021), so the
  OE33 ALA-PDT system is known to be boostable; this prediction tests a
  different, clinically available dietary compound acting by a different
  mechanism, not the existence of PpIX boosting in OE33 as such.
- The problem's source review (DOI 10.1016/s1572-1000(05)00032-3) is
  cited as recorded in the repo catalog; the DOI page could not be opened
  in this session, contents not independently verified.

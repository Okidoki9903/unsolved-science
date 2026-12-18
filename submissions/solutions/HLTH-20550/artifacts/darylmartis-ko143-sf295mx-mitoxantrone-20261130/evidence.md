# Evidence note — HLTH-20550 wet-lab prediction (Ko143 reverses mitoxantrone resistance in SF295/MX500 glioblastoma)

## What was already shown

- Allen et al., Mol Cancer Ther 2002, 1:417-425 (PMID 12477054):
  Ko143, a tetracyclic analogue of the fungal toxin fumitremorgin C,
  is a potent and selective ABCG2 (BCRP) inhibitor. EC90 for reversal
  of Bcrp1-mediated drug resistance in mouse MEF3.8/Bcrp1 cells:
  23 +/- 2 nM (mitoxantrone), 26 +/- 5 nM (topotecan). In human
  IGROV1/T8 ovarian carcinoma cells (topotecan-selected, high BCRP;
  mitoxantrone IC50 125 nM, resistance factor 28 vs parental IGROV1):
  25 nM Ko143 cut the mitoxantrone IC50 to 11 nM (11.4-fold reversal,
  RF 2.4) and 200 nM Ko143 cut it to 2.2 nM (57-fold reversal, RF 0.5);
  topotecan IC50 fell from 370 nM to 45 nM at 25 nM Ko143 and to
  20 nM at 200 nM Ko143. Parental IGROV1 and MEF3.8 cells were
  unaffected (RF ~1). Ko143 was non-toxic in vitro at useful
  concentrations (cytotoxic IC50 19-34 uM across human lines tested)
  and >200-fold selective over P-glycoprotein and MRP1.
- Rao et al., Cancer Genet Cytogenet 2005, 160:126-133 (DOI
  10.1016/j.cancergencyto.2004.12.013): SF295 human glioblastoma cells
  selected with increasing mitoxantrone generated the SF295 MX50,
  MX100, MX250 and MX500 sublines (maintained at 50-500 nM
  mitoxantrone). All sublines overexpress ABCG2 mRNA and protein;
  ABCG2 gene amplification was confirmed in all sublines by Southern
  blot (double-minute chromosomes at MX50/MX100, homogeneously
  staining regions at MX250/MX500); efflux of BODIPY-prazosin
  confirmed a functional transporter.
- Robey et al., Biochim Biophys Acta 2001, 1512:171-182: FTC-inhibitable
  mitoxantrone efflux was already detectable in unselected parental
  SF295 cells, i.e. the ABCG2 mechanism is present in this line before
  selection and is then amplified by it.
- The HLTH-20550 source review (Int J Mol Sci 2025, DOI
  10.3390/ijms26136119) compiles the structural basis: inhibitors bind
  the central cavity and lock ABCG2 in the inward-facing state,
  blocking ATP binding/hydrolysis — the mechanism Ko143 exploits.

## What has NOT been reported (the gap this prediction fills)

No Ko143 test of any kind has been reported in SF295 cells or any
SF295/MX subline. Searches for "SF295" + "Ko143" return no relevant
hits. The closest Ko143 glioblastoma work used different cells and
different drugs: Lustig et al., Anticancer Res 2022, 42:723-730 used
patient-derived GBM9/GBM146 glioblastoma stem cells with temozolomide
(the resistant phenotype there had 0.6-fold LOWER BCRP, i.e. P-gp
driven, not ABCG2 driven); Gaber et al., J Photochem Photobiol B
2018, 178:182-191 used U251 cells for chlorin-e6 photodynamic
therapy, not mitoxantrone cytotoxicity reversal. Fumitremorgin C (the
parent compound, not Ko143) was used only in efflux assays on
unselected parental SF295 cells (Robey 2001), never for cytotoxicity
reversal in the MX sublines. Ko143 reversal has been shown in
MCF-7/MX, S1-M1-80, H460/MX20, IGROV1/T8, MEF3.8/Bcrp1 and
transfected lines — SF295/MX is the documented ABCG2-amplified
resistant line where it has never been tried.

## Why the prediction is reasonable (and why the bars are 10-fold / 3-fold)

- The molecular target is the same transporter (ABCG2), amplified and
  functional in SF295/MX500, and the drug is the same ABCG2 substrate
  (mitoxantrone) Ko143 was characterized against.
- The bars are conservative against the published anchor: at 200 nM
  Ko143 the prediction asks only >=10-fold reversal, ~6x below the
  57-fold seen in IGROV1/T8 at the same dose; at 25 nM it asks only
  >=3-fold, ~4x below the 11.4-fold seen at that dose. The prediction
  asks only that the effect survive the move to a second human line,
  not that it beat the published number.
- Ko143 at 200 nM is ~100x below its cytotoxic IC50 (19-34 uM), so
  the reversal cannot be explained by Ko143 toxicity.

## What would change the verdict

- A published Ko143 cytotoxicity-reversal test in any SF295/MX
  subline would make this prediction moot (already tested, not a
  prediction). None was found as of 2026-11-30.
- The protocol records the ABCG2 R482 codon: R482T/G gain-of-function
  variants alter ABCG2 substrate specificity, so a variant result
  would need to be reported alongside the reversal numbers rather
  than silently pooled with wild-type data.

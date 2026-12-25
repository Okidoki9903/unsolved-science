# Evidence — HLTH-20464: gandotinib (LY2784544) selectively kills CDH1-deficient diffuse gastric cancer cells

## Problem

HLTH-20464 — "E-cadherin dysfunction in gastric cancer — Cellular consequences,
clinical applications and open questions" (Carneiro, Fernandes & Figueiredo et
al., FEBS Letters 2012, DOI 10.1016/j.febslet.2012.07.045; catalog source
OpenAlex — the publisher page returned 403 in this session, so the DOI is cited
as recorded in the repo catalog). E-cadherin, encoded by CDH1, is a tumor
suppressor whose loss is the hallmark of diffuse gastric cancer (DGC) and
lobular breast cancer; because the protein is absent, it cannot be targeted
directly. This prediction tests a published synthetic-lethal vulnerability —
JAK2 inhibition — in the actual CDH1-mutant diffuse gastric cancer cells where
it has never been tested.

## Prediction

Gandotinib (LY2784544), a selective JAK2 inhibitor, at 1.25 µM for 48 h
selectively reduces viability of CDH1-deficient diffuse gastric cancer cells:
mean viability of KATO III and MKN45 is at most 70% of DMSO vehicle control,
while mean viability of CDH1-wild-type, E-cadherin-expressing MKN74 and
NCI-N87 is at least 85% of vehicle; phospho-STAT5 (Y694) is reduced by at
least 50% in all four lines at 1.25 µM, confirming target engagement.

## Grounding numbers (all verified in the cited papers)

### 1. Gandotinib is synthetic lethal in E-cadherin-deficient cells

Telford et al. 2015, Mol Cancer Ther 14(5):1213–1223,
DOI 10.1158/1535-7163.MCT-14-1092 (full text read on the AACR site):

- Genome-wide siRNA screen plus a 4,057-compound known-drug screen in
  isogenic MCF10A breast cells with and without CDH1 expression. JAK2 emerged
  from the siRNA screen as a synthetic-lethal hit, and the JAK inhibitor
  LY2784544 (gandotinib) was validated as a specific antagonist.
- xCELLigence time course: at 0.32, 0.63 and 1.25 µM, LY2784544 reduced
  CDH1−/− cell number by **15%, 29% and 51%** at 48 h, versus **0%, 11% and
  10%** in parental MCF10A cells. Nuclei counting confirmed a significant
  synthetic-lethal effect at 1.25 µM (**P = 0.005**) and 0.63 µM (P = 0.03).
- 11-point EC50 (48 h, CellTiter-Glo): MCF10A **5.64 µM** vs CDH1−/−
  **4.70 µM**, ratio 0.83.
- A second, structurally distinct JAK2 inhibitor, AG490, showed a similar
  synthetic-lethal response in the same assay.
- The 1.25 µM dose and the ≤70% / ≥85% bars in this prediction sit well
  inside the observed split (49% vs 90% viability in the isogenic pair).

### 2. Gandotinib is a potent, selective JAK2 inhibitor with human exposure data

Ma et al. 2013, Blood Cancer J 3:e109, DOI 10.1038/bcj.2013.6
(PMID 23584399, PMCID PMC3641321):

- LY2784544 is an orally bioavailable, ATP-competitive JAK2 inhibitor:
  biochemical JAK2 **IC50 3 nM**, 8- and 20-fold selective over JAK1 and JAK3;
  inhibited JAK2V617F-driven STAT5 phosphorylation (IC50 20 nM) and
  proliferation of Ba/F3-JAK2V617F cells (IC50 55 nM) versus 1,309 nM in
  IL-3-stimulated wild-type-JAK2 Ba/F3 cells (~24-fold cellular selectivity).
- In vivo, oral gandotinib inhibited STAT5 phosphorylation in ascitic tumor
  cells (TED50 12.7 mg/kg) and reduced tumor burden in a JAK2V617F-driven
  myeloproliferative model (TED50 13.7 mg/kg twice daily).
- Berdeja et al. 2018, Leuk Res 71:82–88,
  DOI 10.1016/j.leukres.2018.06.014: gandotinib reached a phase 2 study in
  patients with myeloproliferative neoplasms (NCT01594723). It has never been
  developed for, or tested in, any gastric cancer.

### 3. The test lines are genuinely CDH1-deficient; the comparators are genuinely CDH1-proficient

Oda et al. 1994, Proc Natl Acad Sci USA 91:1858–1862,
DOI 10.1073/pnas.91.5.1858:

- KATO III (signet-ring cell carcinoma): CDH1 frameshift mutations from
  insertions, markedly reduced mRNA and protein, plus loss of the wild-type
  allele — two-hit inactivation.
- MKN45 (poorly differentiated adenocarcinoma): 12-bp in-frame CDH1 deletion
  with loss of the wild-type allele — two-hit inactivation (an 18-bp deletion
  at the exon 6–intron 6 boundary was reported in the same line by Ascano et
  al. 2001).
- MKN74 (intestinal-type) expresses CDH1 mRNA and protein (Korga et al.
  2019, Food Nutr Res 63:3449, DOI 10.29219/fnr.v63.3449, shows CDH1 levels
  modulable in MKN74); NCI-N87 is an intestinal-type, E-cadherin-expressing
  line used as the CDH1-proficient arm of the ruxolitinib gastric-cancer study
  below.

### 4. Genuinely untested — and the adjacent test that is not this test

- Targeted searches for gandotinib / LY2784544 + gastric cancer return
  nothing: no preclinical test in any gastric cancer cell line, xenograft or
  organoid, and no clinical test in gastric cancer. Its entire clinical
  development is in myeloproliferative neoplasms.
- No JAK inhibitor of any kind has been tested for CDH1-selective killing in
  diffuse gastric cancer. The closest test is Yao et al. 2025,
  Immunopharmacol Immunotoxicol 47(2):263–271,
  DOI 10.1080/08923973.2025.2470344: ruxolitinib (a different JAK1/2
  inhibitor) in CDH1-proficient lines N87 and AGS, addressing
  chemoresistance via JAK/STAT3 suppression and mitochondrial dysfunction —
  not CDH1 selectivity, and not in any CDH1-deficient line.
- What IS already tested in CDH1-deficient gastric cancer, and therefore
  deliberately not predicted here: ROS1 inhibition (synthetic lethal in
  CDH1-deficient cancers; crizotinib/entrectinib in trials) and the
  FAK + ROS1 inhibitor combination, which Gao et al. 2023 (Int J Biol Sci
  19:2711–2724, DOI 10.7150/ijbs.81918) showed synergistic in CDH1-deficient
  gastric and breast models. JAK2 inhibition is a different, untested target
  in this setting. Aurora kinase inhibitors (alisertib, danusertib) were also
  synthetic-lethal hits in Telford's screen but have already been tested in
  gastric cancer cells (AGS, SNU-1, MKN45, NCI-N87), so they are not
  predicted here either.

## Honest caveats stated in the prediction

- The EC50 differential in Telford's isogenic pair was modest (5.64 vs
  4.70 µM, ratio 0.83); the striking effect was in the time course at
  sub-EC50 doses (51% vs 10% reduction at 1.25 µM). Telford et al. themselves
  warn that "it remains to be determined whether any of the observed drug
  sensitivities in CDH1−/− cells will be robust to the genetic dysregulation
  of advanced tumors" — this experiment is exactly that test, and the bars
  are set below the observed isogenic split, not above it.
- MKN45 expresses a mutant E-cadherin protein (in-frame deletion) rather
  than complete loss; KATO III, with markedly reduced protein, is the
  cleaner test. The prediction requires the effect in both lines, but if
  MKN45 alone fails while KATO III passes, the interpretation is that the
  effect tracks complete loss, not any CDH1 mutation.
- AGS was deliberately NOT used as a comparator: although CDH1 wild-type,
  AGS does not express functional E-cadherin (promoter hypermethylation), so
  it would be a false "proficient" control.
- Gandotinib has off-target activity (FLT3 IC50 4 nM, FGFR2 32 nM, TYK2
  44 nM; Ma et al. 2013), so a positive result alone does not prove the
  mechanism is JAK2. The AG490 secondary arm and the pSTAT5 target-engagement
  guard are included for exactly this reason; if AG490 fails while
  gandotinib passes, the mechanism is ambiguous even if the viability split
  holds.
- This is an in vitro viability prediction only. No claim is made about
  in vivo efficacy, chemoprevention in hereditary diffuse gastric cancer
  carriers, or clinical benefit; Telford et al. note the chemoprevention
  application is speculative.

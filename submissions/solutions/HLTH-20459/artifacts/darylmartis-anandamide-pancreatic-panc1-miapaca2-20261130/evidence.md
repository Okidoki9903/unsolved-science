# Evidence note — HLTH-20459 wet-lab prediction (anandamide inhibits proliferation of human pancreatic cancer cells)

## The problem

HLTH-20459 — "Metabolism of the Endocannabinoid Anandamide: Open Questions
after 25 Years" (Maccarrone, *Front. Mol. Neurosci.* 2017, 10:166,
DOI 10.3389/fnmol.2017.00166). The review covers anandamide (AEA)
biosynthesis, hydrolysis (FAAH), oxidation, storage and trafficking —
the machinery that controls endogenous AEA content and hence its
biological activity — and flags the translation of AEA-based drugs into
novel therapeutics as an open question.

## What was already shown

- De Petrocellis et al., *PNAS* 1998, 95:8375–8380 (PMID 9653194):
  AEA dose-dependently inhibited proliferation of human breast cancer
  cells MCF-7 (IC50 0.5 uM, 83% maximal inhibition at 5 uM) and EFM-19
  (IC50 1.5 ± 0.3 uM, 92% maximal inhibition at 10 uM); T-47D (IC50
  1.9 uM) and BT-474 (IC50 6 uM) were also sensitive. The effect was
  cytostatic (S-phase reduction), not toxic or apoptotic, and was
  blocked by the CB1 antagonist SR141716A.
- Melck et al., *Endocrinology* 2000, 141:118–126
  (DOI 10.1210/endo.141.1.7239): AEA (and 2-AG) inhibited
  prolactin-induced proliferation of human prostate cancer DU-145 cells
  with IC50 0.1–0.3 uM, via CB1, down-regulating the long form of the
  prolactin receptor; NGF-induced breast cancer cell proliferation was
  inhibited with IC50 50–600 nM.
- Patsos et al., *Gut* 2005, 54:1741–1750 (DOI 10.1136/gut.2005.073403):
  AEA inhibited growth of human colorectal carcinoma HT29 and HCA7/C29
  (moderate/high COX-2 expressors) but had little effect on the very
  low COX-2 expressor SW480; cell death was partially rescued by the
  COX-2 inhibitor NS398, and FAAH inhibition potentiated it.
- Anti-proliferative effects of AEA in human hepatocellular carcinoma
  cells, *Oncol. Lett.* 2012 (DOI 10.3892/ol.2012.751): AEA inhibited
  proliferation of Huh7 cells with IC50 0.11 uM, with G1 arrest and
  apoptosis (CDK4 down, p21 and Bak up).
- Carracedo et al., *Cancer Res.* 2006, 66:6748–6755 (PMID 16818650):
  cannabinoid receptors are expressed in human pancreatic tumor cell
  lines and tumor biopsies at much higher levels than in normal
  pancreatic tissue. Δ9-THC induced apoptosis in MiaPaCa2 and Panc1
  cells via the CB2 receptor and de novo ceramide-dependent up-regulation
  of the stress protein p8 and ER-stress genes ATF-4 and TRB3, and
  reduced tumor growth in two animal models of pancreatic cancer.
- Donadelli et al., *Cell Death Dis.* 2011, 2:e152 (PMID 21525939):
  the synthetic CB1 agonist ACPA and CB2 agonist GW405833 inhibited
  growth of six pancreatic adenocarcinoma lines (Panc1, MiaPaCa2,
  PaCa3, PaCa44, CFPAC1, T3M4); gemcitabine induced CB1 mRNA ~4-fold
  and CB2 mRNA ~7-fold in Panc1 cells, and potentiated the cannabinoid
  effect 5- to 10-fold in gemcitabine-resistant lines. Normal
  fibroblasts were not sensitized.
- Donadelli et al., *Cell Death Dis.* 2013, 4:e664
  (DOI 10.1038/cddis.2013.151): ACPA and GW405833 inhibited energetic
  metabolism and induced AMPK-dependent autophagy in Panc1 cells.

## What has NOT been reported (the gap this prediction fills)

No published study has tested anandamide itself in any pancreatic
cancer cell line. Targeted searches confirm the pancreatic-cancer
cannabinoid literature uses only other ligands: Δ9-THC (Carracedo
2006), CBD (Ferro et al. 2018, via GPR55), and the synthetic CB1/CB2
agonists ACPA and GW405833 (Donadelli 2011, 2013). The 2021 narrative
review "Cannabinoids in the landscape of cancer" (*J. Cancer Res.
Clin. Oncol.* 147:2507–2534, DOI 10.1007/s00432-021-03710-7) lists no
anandamide row for pancreatic adenocarcinoma. AEA has been tested in
breast, prostate, colorectal, hepatocellular, gastric, melanoma,
endometrial, cervical, glioma, lymphoma/leukemia and bladder cancer
cells — pancreatic cancer is the conspicuous missing family, despite
PDAC cells overexpressing CB1/CB2 relative to normal pancreas.

## Why the prediction is reasonable (and why the bar is 10 uM)

- The molecular targets are present: Panc-1 and MIA PaCa-2 express CB1
  and CB2 (Carracedo 2006; Donadelli 2011), and CB-receptor activation
  in exactly these two lines already inhibits growth and induces
  apoptosis/autophagy — the only untested step is whether the
  endogenous ligand AEA does the same.
- The 10 uM bar is conservative against the published anchors: AEA
  IC50s in human cancer lines span 0.11 uM (Huh7) to 6 uM (BT-474),
  with MCF-7 at 0.5 uM and DU-145 at 0.1–0.3 uM. The bar sits ~1.7x
  above the highest published AEA IC50, the same margin used by the
  earlier wet-lab predictions in this series.
- SR141716A (1 uM) and SR144528 (1 uM) are the standard selective
  CB1/CB2 antagonists used throughout this literature (De Petrocellis
  1998; Melck 2000); URB597 (1 uM) is the standard FAAH inhibitor, and
  FAAH inhibition potentiated AEA-induced cell death in colorectal
  carcinoma (Patsos 2005), so the potentiation arm tests the known
  hydrolysis limitation of AEA.

## Honest caveat — FAAH and the gastric outlier

- AEA is rapidly hydrolyzed by FAAH, so its effective potency depends
  on the FAAH activity of the target line. One gastric-cancer study
  (Dong et al., *PLoS ONE* 2014, DOI 10.1371/journal.pone.0100436)
  needed 50–100 uM AEA for significant growth inhibition in AGS/N87
  cells, far above the 0.1–6 uM range elsewhere. If Panc-1/MIA PaCa-2
  express high FAAH, AEA alone may underperform the 10 uM bar — which
  is why the protocol includes the URB597 co-treatment arm: potentiation
  by URB597 would show the mechanism is right and hydrolysis is the
  limiter, but the prediction as stated is on AEA alone and would still
  be refuted.
- AEA's antiproliferative mechanism varies by line (CB1-mediated
  cytostasis in breast, COX-2-mediated non-apoptotic death in
  colorectal, CB2/ceramide apoptosis in pancreatic THC work). The
  prediction does not commit to a single mechanism — only to the
  CB1/CB2 dependence (antagonist attenuation) and the IC50 bar.

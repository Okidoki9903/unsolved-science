# Evidence — HLTH-20486 wet-lab prediction: AZD-8055 vs HCoV-229E

## Problem
HLTH-20486 — "An Open Question: Is It Rational to Inhibit the mTor-Dependent Pathway as COVID-19 Therapy?" (Terrazzano et al., Front. Pharmacol. 2020, 11:856, DOI 10.3389/fphar.2020.00856, PMID 32574238, PMCID PMC7273850).
Problem link: https://unsolvedscience.org/problems/HLTH-20486

## Prediction (one sentence)
AZD-8055, a dual ATP-competitive inhibitor of mTORC1 and mTORC2, at 100 nM reduces infectious progeny (TCID50 per mL) of human coronavirus 229E (HCoV-229E, ATCC VR-740, alphacoronavirus) by at least 50% relative to vehicle control in MRC-5 human lung fibroblasts (ATCC CCL-171) at 48 hours post-infection, with cell viability at least 80% at that dose.

## Grounding numbers (all read from the cited papers, none invented)

### Huynh et al. 2021, Sci Rep 11:24442, DOI 10.1038/s41598-021-03814-7, PMID 34952911, PMCID PMC8709853
Huynh, Levitz, Huang & Kahn tested mTOR inhibition against RSV and the betacoronavirus HCoV-OC43 (ATCC VR-1558) in A549 cells (ATCC CCL-185):
- **OC43, AZD-8055:** at 100 nM, AZD-8055 **nearly abolished HCoV-OC43 spike S protein synthesis** (Fig. 7A,B; n = 3). Inhibition of both Akt and S6K1 phosphorylation correlated with the near-abolishment of S protein synthesis.
- **OC43, Torin-1:** at 100 nM, Torin-1 likewise nearly abolished OC43 spike S synthesis (Fig. 7C,D). Torkinib (PP242) did the same at 1 µM (Fig. 7E,F).
- **OC43 RNA and progeny:** near-complete inhibition of viral protein S correlated with reduced RNA expression across many viral genes (NS2, HE, S, E, M, N, ORF1ab; Fig. 7G–M), and **generation of infectious progeny virus was diminished** (TCID50, Fig. 7N; n = 2).
- **Assay used:** A549 cells infected with OC43 for 1.5 h, then treated with mTOR inhibitors at varying concentrations; protein (MOI 1) and viral RNA (MOI 0.3) read at 24 h post-infection.
- **Why AZD-8055 and not rapamycin:** in the same paper, rapamycin (sirolimus), an mTORC1-specific inhibitor, **increased** RSV viral protein synthesis and generation of infectious progeny virus (Fig. 1; maximal effect 1–10 nM; replicated across RSV subgroups A and B). Knockdown of either Raptor (mTORC1) or Rictor (mTORC2) alone also increased RSV protein synthesis; only inhibiting **both** complexes (double knockdown, or AZD-8055) decreased progeny virus. The paper's conclusion is that mTORC1-only inhibition is pro-viral for RSV while dual-complex inhibition is antiviral. This prediction therefore uses the dual inhibitor AZD-8055, not a rapalog.

### Terrazzano et al. 2020 (problem source), Front. Pharmacol. 11:856, DOI 10.3389/fphar.2020.00856, PMID 32574238
- The opinion proposes everolimus (a rapalog, mTORC1-only) as a COVID-19 therapy on immunological grounds (Treg expansion, cytokine-storm control) and on the basis that everolimus "has surprisingly been associated with the reduction of viral replication of CMV, BKV, and HCV post-transplantation" and "has been described to effectively inhibit *in vitro* CMV replication in infected cells" (Tan et al. 2019).
- The authors admit they "do not have an answer" — the hypothesis was untested for SARS-CoV-2 at the time. The prediction here does not test their everolimus/COVID-19 claim directly (that space is now heavily tested, see Caveats); it tests the adjacent, still-open mechanistic claim that dual mTOR-kinase inhibition blocks coronavirus replication, in the one human coronavirus genus where it has never been tried.

### Pasquereau et al. 2021, Viruses 13:354, DOI 10.3390/v13020354
- Screened seven approved drugs against HCoV-229E in MRC-5 cells. **Rapamycin was among the seven tested but was "highly cytotoxic and did not warrant further testing"** — so no efficacy number for any mTOR inhibitor against 229E exists.
- The same paper reports that rapamycin "was reported to reduce MERS-CoV infection by over 60% in vitro" (citing Kindrachuk et al. 2015), i.e. an mTOR inhibitor does suppress a betacoronavirus by >60% in cell culture.
- Resveratrol (the hit) reduced 229E titer 80% with EC50 4.6 µM, CC50 210 µM (selectivity index 45.65) — showing the MRC-5/229E titer assay has the dynamic range to detect a ≥50% reduction.

### Piacentini et al. 2023, Front. Microbiol. 14:1206951, DOI 10.3389/fmicb.2023.1206951
- Nitazoxanide inhibited HCoV-229E, HCoV-NL63 and HCoV-OC43 in cell culture with IC50 0.05–0.15 µg/mL. The 229E assay: human lung MRC-5 cells infected at MOI 0.1 TCID50/cell, drug added after the virus adsorption period, virus yield measured — the same cell line, MOI and post-adsorption dosing this prediction uses. No mTOR inhibitor appears in that study.

### Pandemics 2026 review, DOI 10.3390/pandemics1020011 ("mTOR Signaling as a Central Regulator of Coronavirus Replication")
- Table 1: dual ATP-competitive mTOR inhibitors (Torin-1, Torin-2, PP242) "suppress PEDV replication by up to 90% in Vero E6 models". PEDV (porcine epidemic diarrhea virus) is an **alphacoronavirus**, like 229E — the only published evidence that dual mTOR inhibition works in the alpha genus, and it supports the cross-genus transfer this prediction tests.
- The same review's table records that classical rapalogs (rapamycin, everolimus) "potently reduce MERS-CoV and SARS-CoV-2 replication in cell culture".

### Cells 2020 review table, PMCID PMC7408018
- Effect of autophagy inducers on coronavirus replication in cell culture: everolimus inhibited MERS-CoV; rapamycin inhibited MERS-CoV, MHV, TGEV and PEDV. SARS-CoV (SARS-CoV-1) and HCoV-229E do **not** appear as inhibited by any mTOR inhibitor in that table.

## Gap verification (genuinely untested)
- Targeted searches for "AZD-8055" / "AZD8055" with "229E" / "NL63" / "OC43" / "coronavirus" return only the Huynh et al. 2021 paper (OC43 only) and unrelated items — no AZD-8055 test against 229E anywhere.
- Targeted searches for "Torin-1" / "dual mTOR" inhibitor with "229E" / "MRC-5" return only the Huynh et al. paper (OC43 only).
- The only mTOR inhibitor ever tested against 229E is rapamycin (Pasquereau et al. 2021), and it was excluded for cytotoxicity before any efficacy measurement — so there is no efficacy datum for any mTOR inhibitor against 229E.
- HCoV-229E (ATCC VR-740) is a BSL-2 virus propagated in MRC-5 (ATCC CCL-171); harvest 26–50 h post-adsorption per ATCC; the 48 h readout sits inside that window and the 35 °C incubation matches ATCC guidance for this strain.

## Why the bar is set where it is
- ≥50% reduction in infectious progeny (TCID50) at 100 nM sits far below the observed effect in OC43, where 100 nM AZD-8055 "nearly abolished" spike protein synthesis and diminished progeny. It requires a real, substantial antiviral effect while allowing for genus-to-genus variation (alpha vs beta) and cell-line differences (MRC-5 vs A549).
- The parallel OC43 positive control in A549 (must reach ≥50% at 100 nM in the same run) guards against a dead drug batch or assay failure being misread as a refutation, and reproduces the published Huynh et al. result.
- The ≥80% viability gate guards against the Pasquereau confound (rapamycin's cytotoxicity in MRC-5); if AZD-8055 is cytotoxic in MRC-5 at 100 nM, the run is invalid, not a refutation.

## Caveats (stated honestly)
- **Direction of mTORC1-only inhibition is virus-dependent.** Rapamycin increased RSV replication (Huynh et al. 2021) and rapalogs were later shown to promote SARS-CoV-2 entry by degrading IFITM2/IFITM3 via microautophagy (Shi et al., J. Clin. Invest. 2022, https://www.jci.org/articles/view/160766). Everolimus showed no inhibitory effect against SARS-CoV-2 in a CPE reduction assay (Front. Transplant. 2022, DOI 10.3389/ti.2022.10369). Those are all rapalogs (mTORC1-only, allosteric) against RSV or SARS-CoV-2 — not dual ATP-competitive inhibitors against 229E — which is exactly why this prediction specifies AZD-8055 and a different virus, and why the OC43 positive control is required in the same run.
- **Genus transfer is the point, and the risk.** 229E is an alphacoronavirus; OC43, MERS-CoV and SARS-CoV-2 are betacoronaviruses. The PEDV result (alphacoronavirus suppressed up to 90% by dual inhibitors) is the main cross-genus support, but PEDV is porcine and was tested in Vero E6, not human cells.
- **AZD-8055 is not a clinical drug** (development discontinued); a positive result would be a mechanistic proof-of-concept for host-directed dual mTOR inhibition, not a treatment claim. The problem source's everolimus/COVID-19 clinical hypothesis is not what is being tested here.
- **229E grows slowly in MRC-5** (ATCC harvest window 26–50 h; full CPE takes days). The 48 h TCID50 readout is chosen inside the ATCC window; if 48 h titers are near the detection limit, the lab should report that rather than force a number.

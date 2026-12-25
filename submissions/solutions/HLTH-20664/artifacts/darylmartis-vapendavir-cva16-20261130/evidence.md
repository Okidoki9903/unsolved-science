# Evidence — HLTH-20664 wet-lab prediction: vapendavir vs coxsackievirus A16

## Problem
HLTH-20664 — "Open questions in enterovirus uncoating" (J Virol 2026, DOI 10.1128/jvi.01966-25).
Problem link: https://unsolvedscience.org/problems/HLTH-20664

The review's open question is how enteroviruses release their genome into the cytosol (genome-translocation vs particle-escape models). It notes that each VP1 protein carries a hydrophobic pocket holding a lipid "pocket factor" (typically sphingosine), and that **the pocket is the target of drugs that stabilize the virion and prevent uncoating** — i.e. capsid binders block exactly the step the review cannot resolve. It also notes that some enteroviruses (some EV-D68 genotypes, rhinovirus types 3 and 14) do not incorporate a pocket factor at all. This prediction tests a pocket binder against the one major hand-foot-and-mouth virus where it has never been tried.

## Prediction (one sentence)
Vapendavir (BTA798), a VP1 hydrophobic-pocket capsid binder, inhibits replication of coxsackievirus A16 (CVA16, prototype strain G-10) in human rhabdomyosarcoma (RD) cells with EC50 ≤ 2 µM in a multicycle CPE-reduction assay, with CC50 ≥ 20 µM in uninfected RD cells (selectivity index ≥ 10).

## Grounding numbers (all read from the cited papers, none invented)

### Tijsma et al. 2014, Antimicrob Agents Chemother 58:6990–6992, DOI 10.1128/AAC.03328-14
Vapendavir and the protease inhibitor SG85 were tested against a panel of **21 EV-A71 strains/isolates representative of genogroups A, B and C**, in a cell-based multicycle CPE-reduction assay with MTS readout:
- **Vapendavir vs EV-A71: average EC50 0.7 µM across all 21 isolates.** Genogroup means: A 0.842 ± 0.325 µM, B2 0.671 ± 0.321 µM, B5 0.498 ± 0.236 µM, C2 0.957 ± 0.074 µM, C4 0.739 ± 0.248 µM. Per strain, at least 3 independently obtained EC50s were used.
- Pirodavir (vapendavir's analogue) averaged EC50 0.5 µM against the same panel; SG85 0.039–0.200 µM; rupintrivir 0.003–0.012 µM.
- **Pleconaril was completely devoid of anti-EV-A71 activity (EC50 > 262 µM)** — yet the same pleconaril batch was validated against coxsackievirus A9 (EC50 0.027 µM) and poliovirus type 3 Sabin (0.341 µM). Docking showed pleconaril, unlike vapendavir and pirodavir, cannot reach far enough into the EV71 pocket to anchor (via Asp112/Ile113). This is the key precedent that pocket-binder activity is virus-specific, not a class guarantee — see Caveats.
- The paper explicitly states vapendavir "should be further explored for the treatment of EV71 infections" and that the 21-isolate panel "may serve as a reference when developing yet-novel inhibitors."

### De Colibus et al. 2015, PLoS Pathog 11:e1005165, DOI 10.1371/journal.ppat.1005165, PMCID PMC4613828
- **Crystal structure of CVA16 in complex with the capsid binder GPP3 at 2.75 Å (PDB 5abj).** GPP3 replaces the natural pocket factor (modelled as sphingosine) in the VP1 hydrophobic pocket, with only a ~0.2 Å shift in the backbone of the pocket-lining residues.
- In silico docking (QMPLD) showed the next-generation binders NLD and ALD dock into the same CVA16 pocket, hydrogen-bonding Gln202 and Asp112 — the same anchor residues that matter in EV71.
- The paper's meta-analysis concludes these are "potent inhibitors of a panel of enteroviruses with potentially interesting pharmacological properties." This is the structural proof that CVA16's VP1 pocket is druggable by pocket-factor displacers of the same class as vapendavir.

### Kelly et al. 2015, Antiviral Res 124:77–82, DOI 10.1016/j.antiviral.2015.10.006
- **GPP3, NLD and ALD all showed anti-CVA16 activity** (as well as anti-EV71 activity). GPP3's IC50 in this series was 25 pM.
- Serial passage of CVA16 under GPP3 selected a mutation at **VP1 residue 113 (L113F)** — inside the pocket, the same residue whose mutation (I113M) conferred resistance in EV71 — confirming these compounds act through the CVA16 VP1 pocket.
- Resistance mutations carried large fitness costs (reduced thermostability) and reverted rapidly to wild type in the absence of inhibitor.

### Lanko et al. 2021, Antiviral Res 195:105177, DOI 10.1016/j.antiviral.2021.105177, PMID 34517053, PMCID PMC8593553
- Vapendavir resistance-selection panel: hRV2, hRV14, EV-D68 (CU70) and poliovirus 1 Sabin — **no CVA16, no EV-A71** in the panel. Resistance mutations mapped to the VP1 pocket (C199R/Y in hRV14; I194F in PV1; M252L and A156T in EV-D68).
- Assay method used here as the protocol template: cells seeded in 96-well plates, compound serial dilutions added, infection at MOI 0.01, incubation until full CPE in the virus control (3 days for enteroviruses in this study), MTS viability readout, EC50 by curve fitting.

### Rhoden et al., Antimicrob Agents Chemother (EV-D68 panel), PMCID PMC4649146
- 15 compounds tested against four EV-D68 strains (three 2014 outbreak strains + 1962 prototype Fermon) in RD cells, CPE-inhibition assay.
- **Pocapavir and vapendavir were inactive against all four EV-D68 strains (EC50 > 10 µM).** Pleconaril inhibited Fermon at 0.38 ± 0.01 µM but the 2014 strains only at 4.44–6.11 µM. Rupintrivir and V-7404 were highly active (EC50 0.0015–0.0051 µM).
- This is the honest counter-evidence: vapendavir fails outright against a virus whose pocket differs (some EV-D68 genotypes lack a pocket factor entirely, per the HLTH-20664 review). CVA16, unlike those EV-D68 strains, **does** carry a sphingosine pocket factor (De Colibus 2015) — which is the mechanistic reason to expect activity here rather than there.

### Yang et al. 2018, Emerg Microbes Infect (chebulagic acid / punicalagin vs CVA16), PMCID PMC6156566
- The tannins chebulagic acid and punicalagin "efficiently disrupt the CVA16 infection of human rhabdomyosarcoma cells" at micromolar concentrations without apparent cytotoxicity, targeting the CVA16 entry phase by inactivating cell-free particles and docking near the VP1 pocket entrance.
- Establishes RD cells as the standard CVA16 antiviral assay line and that capsid-targeting compounds can block CVA16 infection — with different chemistry, not a pocket binder.

## Gap verification (genuinely untested)
- Targeted searches for "vapendavir" / "BTA798" / "BTA-798" with "CVA16" / "coxsackievirus A16" return no primary test — only reviews listing the three clinical-stage capsid inhibitors (pleconaril, pocapavir, vapendavir) in general terms, and papers on other compounds (GPP3/NLD/ALD, auraptene, tannins).
- Vapendavir's published virus panels, assembled from the papers above: EV-A71 (21 isolates, Tijsma 2014); EV-D68 (4 strains, Rhoden; CU70, Lanko 2021); poliovirus 1 Sabin (Lanko 2021); hRV2 and hRV14 (Lanko 2021); rhinoviruses in clinical trials (Feil et al. 2012, cited in Lanko 2021). **CVA16 appears in none of them.**
- The 2026 Korsten et al. organoid paper (Antiviral Res, PMID 42049139) tested pocapavir — not vapendavir — against EV-A71 and parechovirus 1, again not CVA16.
- CVA16 prototype strain G-10 in RD cells is an established antiviral assay system (e.g. the GW406108X panel, PMCID PMC13589921, reports CVA16 G-10 EC50 1.057 µM in RD cells for that compound).

## Why the bar is set where it is
- EC50 ≤ 2 µM is ~3× the EV-A71 mean (0.7 µM) and ~2× the highest EV-A71 genogroup mean (0.96 µM, C2). It demands a real, substantial antiviral effect while allowing for pocket-shape differences between EV-A71 and CVA16.
- The parallel EV-A71 positive control (must land at EC50 0.3–1.5 µM in the same run) reproduces the published Tijsma 2014 range and guards against a dead drug batch or assay failure being misread as a refutation.
- The CC50 ≥ 20 µM gate (selectivity index ≥ 10 at the bar) guards against a cytotoxicity confound; if vapendavir is cytotoxic in RD cells at 2 µM, the run is invalid, not a refutation.

## Caveats (stated honestly)
- **Pocket-binder activity is virus-specific, and this prediction can fail.** Pleconaril is inactive against EV-A71 (>262 µM) yet potent against CV-A9 (0.027 µM); vapendavir is potent against EV-A71 (0.7 µM) yet inactive against all four EV-D68 strains (>10 µM). The CVA16 pocket differs from EV-A71's in residue detail even though the pocket factor and the Asp112/Ile113 anchor region are conserved. A negative result would be informative, not a surprise.
- **Receptor and uncoating-cue differences.** CVA16 uses SCARB2 and PSGL-1 as receptors; EV-A71 uses SCARB2. Uncoating cues differ across enteroviruses, and the HLTH-20664 review itself stresses that genome release has never been directly observed. Vapendavir acts by stabilizing the capsid against the uncoating transition, so a difference in uncoating trigger could in principle change its efficacy — that is part of what the test probes.
- **CVA16 is usually mild.** Unlike EV-A71 it rarely causes severe disease, so a positive result is a proof-of-concept for pocket-binder breadth across Enterovirus A, not a clinical claim. No human or animal efficacy is claimed; this is a single in-vitro CPE assay.
- **Vapendavir's clinical development is for rhinovirus** (Phase IIb in asthma/COPD, NCT02367313); it is not an approved drug, and resistance emerges readily in vitro for this class (Lanko et al. 2021) — a positive EC50 would not by itself make it a treatment candidate.

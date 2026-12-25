# Evidence — HLTH-20236 wet-lab prediction: trequinsin on cryopreserved–thawed human sperm

## Problem
HLTH-20236 — "Drug discovery for male subfertility using high-throughput screening: a new approach to an unsolved problem" (Martins da Silva et al., Hum Reprod 2017;32(5):974–984, DOI 10.1093/humrep/dex055).
Problem link: https://unsolvedscience.org/problems/HLTH-20236

## Prediction (one sentence)
In cryopreserved–thawed human sperm from healthy donors, 10 µM trequinsin hydrochloride added after thawing increases hyperactivated motility to ≥1.5× the paired vehicle control at 20 min and the 1 cm Kremer-test penetration index into viscous medium to ≥1.5, each in ≥60% of samples (n ≥ 10 independent donors).

## Grounding numbers (all read from the cited papers, none invented)

### McBrinn et al. 2019, Br J Pharmacol 176(23):4521–4536, DOI 10.1111/bph.14814, PMID 31368510, PMCID PMC6932944 (open access; read in full)
Trequinsin hydrochloride is a commercially available, ultrapotent PDE3 inhibitor (Tocris), selected from a 223-compound chemogenomics library screen for raising intracellular calcium in human sperm:
- HTS screen (40 µM single concentration): trequinsin elicited 91% of the [Ca2+]i response of 10 µM progesterone, the largest effect of any PDE inhibitor in the library.
- [Ca2+]i potency: concentration-dependent rise, EC50 = 6.4 µM (95% CI 4.1–9.9 µM) in the Flexstation assay; peak EC50 = 3.43 µM (95% CL 2.19–5.82 µM) in capacitated donor cells. Efficacy at 10 µM was equivalent to 3.6 µM progesterone.
- Hyperactivation (CASA; VCL ≥150 µm/s, linearity <50%, ALH ≥7 µm): 10 µM trequinsin significantly increased the hyperactivated fraction in **all** fresh donor samples (80% DGC fraction, capacitating conditions), sustained over 2 h; no change in total or progressive motility in that good-motility fraction. In the poor-motility 40% DGC fraction it significantly increased progressive motility and hyperactivation under capacitating conditions, and progressive motility under non-capacitating conditions.
- Patient samples: hyperactivation increased in **22/25 (88%)** capacitated patient samples (IVF/ICSI/andrology); total/progressive motility unaffected in the majority (18/25); 2 samples unchanged, 1 sample worse on all parameters.
- Kremer penetration test (n = 5 donors, capacitated): trequinsin, progesterone and IBMX all significantly increased penetration at 1 cm; trequinsin and progesterone were significantly better than IBMX at 2 cm. Trequinsin was not significantly different from progesterone at either distance.
- Mechanism (patch clamp): trequinsin potentiated CatSper currents to a degree not significantly different from progesterone, partly inhibited K+ conductance (reversal potential −29.7 ± 6.6 mV control → −17.4 ± 6.7 mV with 10 µM trequinsin), had no effect on intracellular pH, raised cGMP ~4-fold with no significant cAMP elevation, and was cross-desensitised by PGE1 but not progesterone.
- Safety in the assay: trequinsin did not induce premature acrosome reaction in capacitated cells.

### Martins da Silva et al. 2017, Hum Reprod 32(5):974–984, DOI 10.1093/humrep/dex055 (problem source; read in full)
- HTS of 3,242 ion-channel library ligands at 10 µM; 48 confirmed hits raised [Ca2+]i concentration-dependently (pEC50 5.3–5.6).
- Two anonymised hits (compounds A, DDD00104789, pEC50 5.3; and B, DDD00104960, pEC50 5.4) significantly improved functional motility: donor penetration indices A 2.54 (1 cm) / 2.49 (2 cm), B 2.10 / 2.60; patient samples A 2.4 / 3.6, B 2.2 / 3.6 (all P < 0.005 vs control). Progesterone 3.6 µM positive control: donors 2.80 / 3.36, patients 1.6 / 1.9.
- Note: compounds A and B are anonymised DDD codes with no public structures, so they cannot anchor a reproducible prediction — this is why the prediction uses trequinsin (named, commercially available) from the follow-up study instead.

### McLaughlin & Ford 1994, Mol Reprod Dev 37:241–246, DOI 10.1002/mrd.1080370216
Why the bars are set below the fresh-sperm rates — freeze–thaw damages the very pathway trequinsin uses:
- Basal [Ca2+]i: 290 ± 13 nM fresh vs **550 ± 26 nM cryopreserved** (n = 23 ejaculates, P < 0.0001).
- Progesterone 3.18 µM evoked a large rapid [Ca2+]i rise (peak >1 µM) in **all** fresh samples, but **about half the frozen–thawed samples failed to respond**; responders reached peaks similar to fresh.
- Authors' conclusion: cryopreservation raises basal [Ca2+]i and membrane damage may cause loss of the progesterone response. Supporting evidence in another primate: cryopreservation cut CatSper protein ~20% and Hv1 ~23% in cynomolgus macaque sperm, with motility falling from 79.8% to ~47%.

### Post-thaw pharmacology precedent — pentoxifylline (J Assist Reprod Genet 2012;29(7):631–635, DOI 10.1007/s10815-012-9760-8, PMCID PMC3401256)
- 1 mM pentoxifylline (non-specific PDE inhibitor) added to thawed sperm after swim-up significantly increased total motility (P < 0.05), progressive motility (P < 0.001) and rapid progressive motility vs control at 1 h, with significantly higher total/progressive motility still at 2 h (n = 105 clinic patients). This shows a PDE inhibitor added *after* thawing can rescue thawed-sperm motility.
- Boundary: pentoxifylline added *before* freezing did **not** improve post-thaw motility or viability (Braz J Med Biol Res 2007;40:985–992; also Fertil Steril, progesterone/acetyl-L-carnitine pre-freeze, no post-thaw benefit). The prediction is therefore post-thaw addition only.

## Gap verification (genuinely untested)
- Targeted searches for "trequinsin" with "cryopreserved", "frozen", "thawed" and "frozen-thawed sperm" return no hits at all. A full-literature search for "trequinsin" + sperm returns only the McBrinn 2019 paper, the 2024 Sperm Toolbox listing (PLOS ONE, DOI 10.1371/journal.pone.0297666 — trequinsin listed as "increases hyperactivated sperm; increases penetration into viscous media") and reviews citing McBrinn 2019. No clinical trial, no animal-sperm study, no cryopreserved-sperm study.
- Trequinsin is the only named, commercially available compound from the Dundee HTS programme with quantitative fresh-sperm hyperactivation and penetration data; the 2017 hits A/B are anonymised codes.

## Why the bars are set where they are
- **≥60% responder rate** (vs 100% of fresh donors, 88% of fresh patients for hyperactivation): allows for the ~50% of thawed samples that lose the CatSper/progesterone response after freeze–thaw (McLaughlin & Ford 1994). If trequinsin's PDE3/cGMP arm survives freezing better than its CatSper arm, the rate could exceed 60%; if CatSper loss dominates, it fails — that is exactly what the prediction tests.
- **≥1.5× hyperactivation / penetration index ≥1.5**: well below the published fresh-sperm penetration indices for CatSper agonists (compounds A/B 2.1–2.6 in donors, 2.2–3.6 in patients; progesterone 2.80 at 1 cm in donors). Trequinsin was not significantly different from progesterone on penetration, so 1.5 is a conservative bar for the thawed setting.
- **10 µM dose**: the exact dose used for all functional work in McBrinn 2019 (bell-shaped HA dose–response; ≥30 µM had no effect on HA, so more is not better).

## Caveats
- Cryopreservation raises basal [Ca2+]i and damages membranes; if the CatSper response is lost in a given sample, trequinsin may fail there even though its PDE3/cGMP action is intact. The 60% bar (not 88–100%) prices this in, but a cohort of poor freezers could still refute the prediction — that would be informative, not a design flaw.
- Trequinsin also partly inhibits K+ conductance; whether that helps or hinders thawed sperm (whose membrane potential is already disturbed by freezing) is unknown.
- The prediction uses healthy donor sperm; patient sperm (the eventual clinical target) may respond differently, as 3/25 fresh patient samples did not improve on hyperactivation.
- No premature acrosome reaction was seen in fresh capacitated cells, but acrosome status post-thaw should be monitored (the protocol includes a viability check; an acrosome-reaction readout is recommended as an additional endpoint).

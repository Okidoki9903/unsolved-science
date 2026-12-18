# Evidence — HLTH-20759 wet-lab prediction: CAP on UM-SCC-22B

## Problem
HLTH-20759 — "Open Questions in Cold Atmospheric Plasma Treatment in Head and Neck Cancer: A Systematic Review" (Perrotti et al., Int J Mol Sci 2022, 23:10238, DOI 10.3390/ijms231810238).
Problem link: https://unsolvedscience.org/problems/HLTH-20759

## Prediction (one sentence)
Direct cold atmospheric plasma (CAP) with the MiniFlatPlaSter surface-microdischarge device (air plasma, 7 kV, 6.75 kHz, 17.5 mm electrode–cell distance), exactly as in Brunner et al. 2022, reduces viability of HPV-negative hypopharyngeal SCC UM-SCC-22B cells to ≤70% of untreated control after 120 s exposure (MTT, 24 h), and to ≤55% after 180 s, with DNA damage (alkaline comet assay, % tail DNA) significantly increased versus control after 60 s.

## Grounding numbers (all read from the cited papers, none invented)

### Brunner et al. 2022, Head Face Med 18:21, DOI 10.1186/s13005-022-00322-5, PMID 35768853
MiniFlatPlaSter SMD device, air plasma, 7 kV pulse voltage, 6.75 kHz, electrode–cell distance 17.5 ± 0.5 mm, closed-volume well conditions; CAP 30/60/90/120/180 s; MTT 24 h after treatment, controls = 100% (n = 15 measurements per treatment time per line):
- Viable cells after 120 s CAP (trypan blue): Cal 27 86.6%, FaDu 63.9%, OSC-19 47.0%.
- MTT: FaDu and OSC-19 similar at 60 s (75.2% vs 69.0%) and 90 s (52.1% vs 48.2%). IC50 (50% viability) reached at 90 s (OSC-19) and 120 s (FaDu). Cal 27 weakest: 53.1% viable at 180 s, never below 50%.
- DNA damage (alkaline comet assay, % tail DNA): first significant increase after 60 s in all three lines (p ≤ 0.0366). At 90 s: FaDu 14.78%, OSC-19 9.63%, Cal 27 6.74%. At 120/180 s FaDu 17.94%/20.48% (highest of the three).
- Apoptosis (Annexin V/PI, 24 h): significant increase after 120 s (Cal 27), 90 s (FaDu), 180 s (OSC-19).
- Cisplatin 2.5 µM alone: viability 83.9% (Cal 27), 83.0% (FaDu), 93.0% (OSC-19). CAP + 2.5 µM cisplatin concurrent was additive in all lines (e.g. FaDu 120 s + cisplatin = 25.1% viable) and restored cisplatin sensitivity in chemo-resistant Cal 27.

### Perrotti et al. 2022 systematic review (problem source), DOI 10.3390/ijms231810238
24 studies (2012–2021); 19 in vitro studies on 21 HNSCC lines: AMC-HN6, Ho-1-u-1, CAL-27, HNO-97, HSC-3, HSC-4, OSC-19, SAS, SCC-15, SCC-25, SCC-4, HSC-2, SCC-QLL1, SCC-1483, FaDu, SNU-1041, JHU-022, JHU-029, SNU-899, SNU-1076, Detroit-562, AMC-HN-9. UM-SCC-22B is not among them. General finding: dose-time-dependent viability reduction, cancer cells more sensitive than normal cells (normal oral keratinocytes/fibroblasts largely unaffected); p53 status modulates the response (SCC-25, wild-type p53, showed sub-G1 arrest; p53-mutant SCC-15, SCC-1483, MSK QLL1 did not in that assay).

### Supporting: CAP on HSC2/HSC3/FaDu (2025, PMID 40744292)
Air-jet CAP 30 and 60 s; 60 s gave the highest proliferation inhibition in all three lines (p < 0.001), with HSC2 highest at 24 h and HSC3/FaDu time-dependent (24 < 48 < 72 h); minimal effect on healthy gingival fibroblasts. Independent confirmation that 60 s is already strongly active.

## Target line — UM-SCC-22B
- Origin: metastasis in a cervical lymph node of a previously untreated hypopharynx carcinoma (T2N1M0), female patient (chemosensitivity panel, PMID table 1; also HNSCC cell-line panel, PMC7372097).
- HPV status: Negative (HNSCC cell-line panel, PMC7372097, Table 1: UM-SCC-22B, hypopharynx, T2N1, HPV Negative).
- Cisplatin sensitivity: highly sensitive — IC20 0.05 µM in the FA/BRCA functional-genomics screen (Mol Cancer Ther 2017;16:540), vs 1.0 µM for UM-SCC-11B. This is why no cisplatin combination arm is predicted: 2.5 µM cisplatin would dominate the readout.

## Gap verification (genuinely untested)
- Targeted searches for "UM-SCC-22B" with "cold atmospheric plasma", "CAP", "non-thermal plasma" return only chemosensitivity (cisplatin/carboplatin/5-FU etc.), radiation-response and imaging work — no plasma treatment of this line.
- Same check for UM-SCC-1 (backup candidate): also untested with CAP, but UM-SCC-22B was preferred because it is hypopharyngeal (same site as FaDu, one of the grounded lines) and its cisplatin sensitivity is documented.
- The 2022 systematic review's tested-line list (21 lines, above) does not include UM-SCC-22B.

## Why the bars are set where they are
- 120 s ≤70%: sits near the middle of the published 120 s range (47.0% OSC-19 – 86.6% Cal 27), i.e. it requires UM-SCC-22B to respond about as well as the average published HNSCC line, not as well as the best.
- 180 s ≤55%: sits just above the most CAP-resistant published line (Cal 27, 53.1% at 180 s) — the bar is essentially "at least as sensitive as the most resistant line tested".
- 60 s DNA damage: the weakest published claim — every tested line showed a first significant increase at 60 s.

## Caveats
- CAP dose is device-dependent: the prediction therefore names the exact device and parameters (MiniFlatPlaSter, air, 7 kV, 6.75 kHz, 17.5 mm, closed volume) rather than "CAP" in general. A different device would not test this prediction.
- Cell-line heterogeneity is real: Cal 27 shows a line can be substantially more resistant (86.6% at 120 s). The bars are set mid-range, not at the low end, to account for this.
- UM-SCC-22B is TP53-mutant (per the HNSCC panel characterization); the review notes p53-mutant lines showed no sub-G1 arrest in one assay, but viability reduction and DNA damage were still observed in p53-mutant lines (SCC-15, SCC-1483) in the same review — the prediction rests on viability and DNA damage, not on cell-cycle arrest.
- A 2023 correction to Brunner et al. exists (DOI 10.1186/s13005-023-00386-x); it does not alter the numbers used here.

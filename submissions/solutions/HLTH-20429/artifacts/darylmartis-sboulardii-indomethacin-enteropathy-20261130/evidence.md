# Evidence — HLTH-20429 wet-lab prediction: Saccharomyces boulardii CNCM I-745 vs indomethacin-induced small intestinal enteropathy in rats

## Problem
HLTH-20429 — "Unsolved problems of enteropathy induced by nonsteroidal anti-inflammatory drugs" (Murav'ev & Lebedeva 2009, Russian-language paper, OpenAlex W2411408947, as recorded in the repo catalog — the paper is closed-access and in Russian, so its contents were not independently verified; the prediction is grounded in the primary literature below, not in that review).
Problem link: https://unsolvedscience.org/problems/HLTH-20429

## Prediction (one sentence)
Preventive oral *Saccharomyces boulardii* CNCM I-745 (3 g/kg twice daily, starting 14 days before indomethacin) reduces indomethacin-induced small intestinal lesion area in male Wistar rats by ≥30% versus indomethacin alone at 24 h, with ileal myeloperoxidase (MPO) ≥30% lower than indomethacin alone.

## Grounding numbers (all read from the cited papers, none invented)

### D'Antongiovanni et al. 2023, Br J Pharmacol 180:3215–3233, DOI 10.1111/bph.16200
*S. boulardii* CNCM I-745 (Biocodex strain) vs **diclofenac**-induced enteropathy in 40-week-old male Wistar rats (diclofenac 4 mg/kg twice daily, intragastric, 14 days; yeast 3 g/kg twice daily by oral gavage, preventive = 14 days before + 14 days with diclofenac, or curative = 14 days with diclofenac):
- Diclofenac raised ileal MPO to **5.52 ± 0.78 vs control 2.24 ± 0.58 ng/mg tissue**; TNF **25.55 ± 2.47 vs 13.74 ± 2.81 pg/mg**; IL-1β **11.34 ± 2.44 vs 1.18 ± 0.37 pg/mg**; malondialdehyde (MDA) **4.83 ± 0.50 vs 2.15 ± 0.22 µmol/mg**; blood haemoglobin fell to **13.7 ± 0.44 vs 17.06 ± 0.17 g/dL**.
- *S. boulardii* in **both** protocols significantly decreased type 1–3 ileal lesions, MPO, MDA and faecal calprotectin, and restored haemoglobin. The preventive protocol additionally significantly reduced IL-1β, TLR2/4, MyD88 and NF-κB expression and restored the butyrate transporter MCT1.
- What it did **not** do: TNF levels were unchanged by the yeast in either protocol, and occludin expression was unchanged — so TNF is explicitly **not** a predicted endpoint here.

### Indomethacin rat model — J Clin Biochem Nutr 2015, 56(1), PMC4306663
Single-dose indomethacin (10 mg/kg, p.o.) in male Wistar rats produces small intestinal mucosal injury with total lesion area **175.6 ± 19.2 mm² at 24 h**. In the same model, the mucosal protectant rebamipide reduced lesion area dose-dependently by **41% (30 mg/kg, p.o.) and 51% (100 mg/kg, p.o.)**, both p < 0.01. This is the model and the positive-control benchmark the prediction uses.

### Girard et al. 2010, Pharmacology 85:188–193
*S. boulardii* was gastroprotective in a rat model of **ibuprofen**-induced gastric ulcer — the yeast has already shown NSAID-GI protection against a second NSAID, but in the stomach, not the small intestine, and against ibuprofen, not indomethacin.

### Gap verification (genuinely untested)
- Targeted searches for "Saccharomyces boulardii" with "indomethacin" + intestinal/enteropathy/small intestine return only: the diclofenac rat study above, the ibuprofen gastric-ulcer study, and the VSL#3 human indomethacin trial (a bacterial mixture, not this yeast). No published test of *S. boulardii* CNCM I-745 — or any *S. boulardii* strain — against indomethacin-induced **small intestinal** injury in any species.
- A 2026 review of the field (Pharmaceuticals 2026, 19(7):1045, DOI 10.3390/ph19071045) tabulates the preclinical evidence for *S. boulardii* CNCM I-745 in NSAID enteropathy as "Rat (diclofenac)" only, and lists the other tested probiotics in the indomethacin model as bacterial strains (*L. casei* CRL431, *L. paracasei* CNCM I-1518, *L. casei* Shirota) — the yeast has never been run in the indomethacin model.

## Why the bar is set where it is
- ≥30% lesion-area reduction sits below the 41–51% achieved by rebamipide in this exact indomethacin model, and below the significant (but figure-only, unquantified in text) lesion reduction the yeast achieved in the diclofenac model: it requires a real, substantial effect while allowing for the acute single-dose indomethacin model being harsher than 14-day diclofenac.
- The ≥30% MPO bar is the biochemical twin: diclofenac raised ileal MPO ~2.5-fold and the yeast significantly lowered it, so a 30% cut is a conservative translation of a demonstrated effect to the indomethacin model.
- The rebamipide positive-control arm (must reproduce ≥40% lesion reduction, vs 51% published) guards against a failed indomethacin induction being misread as a refutation.

## Caveats
- The prediction is **preventive-protocol only**: in the diclofenac model the curative protocol did not reduce IL-1β or TLR2, so a curative-only test would be a different, weaker prediction.
- The yeast's proposed mechanism (improved butyrate uptake via MCT1, microbiota remodelling) may act over days, while the indomethacin model is acute (24 h) — if the mechanism is too slow for the acute window, the prediction fails, and that is exactly what the test decides.
- TNF is excluded as an endpoint because the yeast did not lower it in the diclofenac model; a TNF rise in the indomethacin arm would not refute the prediction.
- Funding note (stated in D'Antongiovanni et al.): the diclofenac study was funded by Biocodex, maker of the CNCM I-745 strain. This does not change the published numbers, which are the peer-reviewed results the bar is built on.
- The problem's source paper (Murav'ev & Lebedeva 2009) is in Russian and closed-access; it is cited as recorded in the repo catalog, contents not independently verified.

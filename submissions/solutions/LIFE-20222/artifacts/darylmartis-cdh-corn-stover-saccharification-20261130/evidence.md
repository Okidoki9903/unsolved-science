# Evidence — LIFE-20222 wet-lab prediction: cellobiose dehydrogenase boosts corn-stover saccharification

## Problem
LIFE-20222 — "Cellobiose dehydrogenase - an unsolved problem in fungal wood degradation" (1996, OpenAlex W7133043069, as recorded in the repo catalog — the OpenAlex page confirms the title, year 1996, and keywords including cellobiose dehydrogenase, *Phanerochaete chrysosporium*, white-rot fungi and extracellular enzymes; the full text is closed-access and was not opened, so the source is cited as recorded).
Problem link: https://unsolvedscience.org/problems/LIFE-20222

## Prediction (one sentence)
Adding purified cellobiose dehydrogenase from *Phanerochaete chrysosporium* (PcCDH) to a minimal *Trichoderma reesei* cellulase cocktail increases the glucose-equivalent yield from dilute-acid-pretreated corn stover by at least 15% at 72 h (50 °C, pH 5.0) versus the identical cocktail without CDH.

## Why this pairing
CDH is the white-rot fungus's own oxidative partner enzyme: it oxidizes cellobiose to cellobionic acid, relieving the cellobiose product inhibition that throttles cellobiohydrolases, and it feeds electrons (and H2O2) to lytic polysaccharide monooxygenases (LPMOs). The 2024 ACS study put CDH into a minimal cellulase cocktail and tested it on four feedstocks — wheat straw, miscanthus, pine, poplar — and found up to +27% glucose-equivalent yield (miscanthus). Corn stover, the standard US biofuel feedstock and the most abundant agricultural residue, was not among them. This prediction is the transfer of the CDH-supplementation result to the one major feedstock it was never tested on.

## Grounding numbers (all read from the cited papers, none invented)

### ACS Sustainable Chemistry & Engineering 2024, 12:8128–8138, DOI 10.1021/acssuschemeng.4c00851
- Minimal cocktail reconstituted from the main *T. reesei* cellulases; impact of adding two LPMOs and one CDH tested on wheat straw, miscanthus, pine, poplar.
- "The addition of LPMOs or LPMO/CDH showed little to no increase in glucose equivalent yields" — but "the sole addition of CDH caused an increase of up to 27% (on miscanthus)".
- "CDH supplementation allowed tuning of the stream of degradation products toward cellobionic acid while maintaining equivalent yields or increasing the overall conversion yields in a biomass-dependent manner."
- Feedstocks tested: wheat straw, miscanthus, pine, poplar. Corn stover was NOT tested.

### Phillips et al. 2011, ACS Chemical Biology 6:1399–1406, DOI 10.1021/cb200351y
- Deletion of *cdh-1* (the major CDH of *Neurospora crassa*) "reduced cellulase activity substantially"; adding purified CDH from *Myceliophthora thermophila* to the Δ*cdh-1* secretome (0.004 mg/mL CDH per 0.05 mg/mL secretome protein, i.e. 8% of protein) gave "a 1.6- to 2.0-fold stimulation in cellulase activity".
- CDH "enhances cellulose degradation by coupling the oxidation of cellobiose to the reductive activation of copper-dependent polysaccharide monooxygenases (PMOs)".
- Honest counter-signal, stated in the abstract: "Addition of cellobiose dehydrogenase to a mixture of purified cellulases showed no stimulatory effect" — the stimulation required the secretome (LPMO-containing) context.

### Zhang et al. 2016, Frontiers in Microbiology 7:620, DOI 10.3389/fmicb.2016.00620
- *P. chrysosporium* CDH heterologously expressed in *Pichia pastoris*; supplementing the purified CDH into *T. reesei* cellulase "increased the cellulase activities. Especially β-glucosidase activity was increased by 30–100% varying at different time points" — the cellobiose-relief mechanism, measured directly.
- Expressing the *cdh* gene in *T. reesei* also increased filter-paper activity, CMCase and β-glucosidase in vivo.

### Rational-design study, Journal of Agricultural and Food Chemistry, DOI 10.1021/acs.jafc.4c05991
- *Pycnoporus sanguineus* CDH (PsCDH) added to a multienzyme straw-degradation system "increased the cellulose degradation rate by 1.84-fold"; an engineered mutant (T1, C286Y/A461H/F464R) had 2.7-fold higher CDH activity and further increased lignocellulose degradation.
- Supports the direction of the effect in a straw system; the straw type is not specified in the abstract read, and it used a different CDH, so it grounds direction, not the corn-stover number.

### Kracher et al. 2020, FEBS Journal 287:897–908, DOI 10.1111/febs.15067, PMID 31532909
- Engineered CDH with increased oxidase activity was "about 30 times more efficient in driving the LPMO reaction due to its 27 time increased production of H2O2 acting as a cosubstrate for LPMO" — mechanistic support that CDH feeds LPMOs.

## Gap verification (genuinely untested)
- Quoted searches for "cellobiose dehydrogenase" with "corn stover" / "maize stover" return no CDH-supplementation saccharification study: the hits are generic corn-stover pretreatment/saccharification papers (ionic-liquid, dilute-acid, steam explosion) and a *Ganoderma* transcriptomics study on corn straw — none adds CDH to a cellulase cocktail on corn stover.
- The ACS 2024 study's feedstock list is explicit: wheat straw, miscanthus, pine, poplar.
- LIFE-20222 is free: not in `origin/main` submissions (ID extracted from ls-tree paths), no open PR by any author touches it, and no other running agent had picked it.

## Why the bar is set where it is
- 15% is just over half the +27% CDH-alone gain on miscanthus — the low end of the published range, allowing for the biomass dependence the ACS paper explicitly reports (little/no gain on some feedstocks).
- The 30–100% β-glucosidase boost (Zhang et al. 2016) and the 1.6–2.0-fold secretome stimulation (Phillips et al. 2011) both sit far above the 15% bar; the bar is set by the most conservative directly comparable number, the ACS cocktail study.
- Corn stover is a grass like miscanthus and wheat straw (both tested), so the transfer is chemically plausible — but its lignin/hemicellulose composition differs, so the gain may be small or zero, which is exactly what the prediction tests.

## Honest caveats
- The ACS paper's headline is explicitly biomass-dependent: LPMO or LPMO/CDH gave little/no increase on some feedstocks, and the +27% was the best case (miscanthus). A null result on corn stover would be consistent with that paper, not a contradiction of it.
- Phillips et al. found CDH added to purified cellulases alone gave no stimulation — the effect needs the oxidative (LPMO) context or the cellobiose-relief route. The protocol therefore uses the ACS design (minimal *T. reesei* cellulase cocktail, no added LPMO, CDH as the sole addition) and requires cellobionic acid to be detected in the CDH arm as an activity check; if no cellobionic acid appears, the run is invalid rather than refuting.
- The ACS paper's exact CDH loading and pretreatment conditions are behind a paywall (only the abstract was read); the protocol fixes CDH at 5% of total enzyme protein — inside the 8% ratio (0.004 mg/mL CDH per 0.05 mg/mL secretome protein) at which Phillips et al. measured 1.6–2.0-fold stimulation — and total enzyme loading at 10 mg protein/g glucan (a standard saccharification loading; an engineered-cellulase study used 10 mg/g substrate). The exact dose must be pre-registered before the run.

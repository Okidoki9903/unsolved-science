# Evidence — HLTH-20247 wet-lab prediction: LDB B-30892 CFS vs C. difficile R20291 adhesion

## Problem
HLTH-20247 — "Prevention of Clostridium difficile Infection and Associated Diarrhea: An Unsolved Problem" (Principi et al., Microorganisms 2020, 8(11):1640, DOI 10.3390/microorganisms8111640, PMID 33114040).
Problem link: https://unsolvedscience.org/problems/HLTH-20247

## Prediction (one sentence)
Cell-free supernatant (CFS) from *Lactobacillus delbrueckii* ssp. *bulgaricus* B-30892 reduces adhesion of hypervirulent *Clostridioides difficile* R20291 (PCR-ribotype 027, BI/NAP1) to confluent Caco-2 monolayers by ≥50% relative to untreated control, in the adhesion assay of Banerjee et al. 2009 (MOI 100:1, 1:1 RCM–CFS, 2 h, 37 °C, 7% CO2, Giemsa-stained counts).

## Grounding numbers (all read from the cited papers, none invented)

### Banerjee et al. 2009, Gut Pathog 1:8, DOI 10.1186/1757-4749-1-8, PMID 19397787, PMCID PMC2680912
*L. delbrueckii* ssp. *bulgaricus* B-30892 (LDB B-30892, LacPro Industries) vs *C. difficile* ATCC 9689 (CD-9689) on human enterocyte-like Caco-2 cells (HTB-37):
- Adhesion: CFS from LDB B-30892 reduced adhesion of CD-9689 to the Caco-2 monolayer by **81%**, significantly (P < 0.01) higher than all other probiotic organisms tested (six other lactobacilli: LB-1–LB-6, including other *L. delbrueckii* ssp. *bulgaricus*, *L. acidophilus* and *L. casei* strains — none as efficient).
- Adhesion assay: Caco-2 seeded 1.1 × 10⁴ cells/mL on Lab-Tek II chamber slides, 14 days to post-confluence at 37 °C, 7% CO2; CD-9689 at MOI 100:1 suspended in 1:1 RCM–lactobacillus CFS; control 1:1 RCM–fresh MRS; 2 h at 37 °C, 7% CO2; wash 4× PBS, ethanol fix, Giemsa stain, ×1000; counts at 4–5 random fields, ≥150 Caco-2 cells; 3 experiments in duplicate; Duncan test. Inhibition calculated with untreated adhesion as 100%.
- Cytotoxicity: co-culture CFS non-cytotoxic up to 1:16 dilution; separately grown LDB-CFS inhibited CD-9689 cell-free toxin preparation (CFT) cytotoxicity at CFS:CFT ratios 1:1 through 1:8; live/dead assay: CFT + LDB-CFS 1:1 gave <4% Caco-2 cell death vs majority dead with CFT alone. No other lactobacillus tested detoxified the CFT.
- Growth: neither LDB B-30892 cells nor its CFS inhibited growth or viability of CD-9689 (co-culture on RCM/TSA agar and broth, 48 h) — so the adhesion effect is not a killing artifact.
- Mechanism unknown: authors hypothesize a released bioactive component (e.g. proteolytic cleavage of toxin/receptors, or blocking of adhesion molecules); "the specific mechanism ... remains to be elucidated."

### Stabler et al. 2009, Genome Biol 10:R102, DOI 10.1186/gb-2009-10-9-r102, PMID 19781061
- R20291 is the modern hypervirulent epidemic PCR-ribotype 027 strain (BI by restriction analysis, NAP1 by PFGE, toxinotype III), isolated 2006 as the index case of the Stoke Mandeville (UK) epidemic 027 outbreak; first 027 strain genome-sequenced.
- Compared with historic 027 strain CD196, R20291 carries five additional genetic regions; 027 genomes carry 234 additional genes vs ribotype 012 strain 630, linked to motility, antibiotic resistance and toxicity.
- Patients infected with 027 strains have more severe diarrhea, higher mortality and more recurrences; 027 strains elaborate high titres of toxin A/B, produce binary toxin and sporulate more readily.

### Principi et al. 2020 (problem source), Microorganisms 8(11):1640, DOI 10.3390/microorganisms8111640
- *C. difficile* is the primary cause of healthcare-associated infectious diarrhea (~1% of hospitalized patients; up to 17% mortality in severe cases); incidence and severity rose with the emergence of the highly virulent BI/NAP1/027 strain.
- Probiotics for CDI prevention: benefit concentrated in high-baseline-risk patients (>5% risk: CDI 11.6% vs 3.1%, RR 0.30, 95% CI 0.21–0.42); effect is strain-dependent — *L. acidophilus* + *L. casei* RR 0.21 vs *L. rhamnosus* RR 0.63 (p = 0.03).
- Conclusion: most advanced methods "cannot prevent colonization and development of primary CDI" — strain-specific preclinical evidence for which probiotic blocks colonization is the missing piece this prediction supplies for one strain pair.

## Target strain — R20291
- Hypervirulent epidemic 027 (BI/NAP1) reference strain, genome sequenced (Stabler et al. 2009); the standard laboratory model of epidemic CDI.
- Chosen because it is the clinically important strain whose adhesion has never been tested against this probiotic, and because the problem source singles out BI/NAP1/027 as the driver of rising CDI incidence and severity.

## Gap verification (genuinely untested)
- Targeted searches for "B-30892" with "R20291" / "027" / "Clostridioides difficile" return only the 2009 Banerjee paper (which tested ATCC 9689 only) plus patents citing it — no published test of LDB B-30892 against R20291 in any assay.
- R20291 has been tested with other lactobacilli (e.g. the Bio-K+ combination L. acidophilus CL1285 + L. casei LBC80R + L. rhamnosus CLR2 reduced toxin A/B ≥99% in glucose-rich co-culture, JoVE 2025), but never with B-30892, and never for Caco-2 adhesion with a lactobacillus CFS.
- LDB B-30892's only published *C. difficile* work is Banerjee et al. 2009 (ATCC 9689).

## Why the bar is set where it is
- ≥50% adhesion reduction sits well below the observed 81% against ATCC 9689: it requires the effect to be real and substantial, while allowing for strain-to-strain variation in a hypervirulent strain with different surface properties and higher toxin output.
- The parallel ATCC 9689 positive control (must reach ≥50% in the same run) guards against a dead CFS batch or assay failure being misread as a refutation.
- The growth check guards against the trivial confound (killing rather than anti-adhesion); Banerjee showed no growth inhibition, so a growth effect in R20291 would be a new finding, not the predicted one.

## Caveats
- R20291 exists as two predominant laboratory lineages with substantive phenotypic differences (Anaerobe 2021, 71:102422); the protocol therefore requires recording the stock source/lineage. A lineage difference could shift the number, which is part of why the bar is 50%, not 81%.
- Adhesion in a Caco-2 monolayer is a model of colonization, not clinical CDI prevention; a positive result supports, but does not prove, a prevention claim in patients.
- The bioactive component in LDB-CFS is uncharacterized (Banerjee et al.); the prediction tests the phenotypic effect, not a mechanism.
- Competing interest note (stated in Banerjee et al.): the first author was a paid employee of LacPro Industries and the work was funded by LacPro; the strain is a commercial probiotic. This does not affect the numbers, which are the published, peer-reviewed results.

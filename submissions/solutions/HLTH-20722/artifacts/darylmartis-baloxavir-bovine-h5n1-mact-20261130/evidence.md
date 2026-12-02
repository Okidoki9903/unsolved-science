# Evidence — HLTH-20722 wet-lab prediction: baloxavir acid vs bovine H5N1 in MAC-T bovine mammary epithelial cells

## The prediction

Baloxavir acid (the active form of baloxavir marboxil) inhibits replication
of bovine genotype B3.13 H5N1 influenza virus (A/bovine/Ohio/B24OSU-439/2024,
or A/bovine/Texas/38161/2024) in MAC-T bovine mammary epithelial cells with
EC50 ≤ 10 nM (infectious titer by TCID50 at 48 h post-infection, MOI 0.01),
with infectious titer reduced by at least 90% (at least 1 log10 TCID50/mL)
versus untreated control at 10 nM, and no cytotoxicity at 10 nM (cell
viability at least 80% by resazurin assay in uninfected MAC-T cells).

## Why this pairing, and why it is the problem's own open question

The problem's source study, **Beer et al., Nature 2024**
(DOI 10.1038/s41586-024-08063-y — "H5N1 clade 2.3.4.4b dynamics in
experimentally infected calves and cows"; the repo catalog records the same
study via its OpenAlex entry), showed by intramammary inoculation of
lactating cows that H5N1 B3.13 replication is **restricted to the mammary
gland**: infectious virus was recovered only from milk and udder samples,
with peak milk titers above 10^9 TCID50/mL, severe mastitis, and milk yield
down by more than 90%, while nasal, conjunctival, rectal, urine and blood
samples stayed negative. The udder — not the respiratory tract — is the
primary replication site in cattle. Yet every antiviral-susceptibility
measurement on bovine H5N1 to date was made in MDCK (dog kidney) cells or
in mice. No antiviral has ever been tested in the cell type where the virus
actually replicates in cattle. This prediction closes exactly that gap: it
tests the most potent available anti-influenza drug in the udder cell type.

## Grounding numbers (all from the cited papers, none invented)

- **Jones et al., Nat Microbiol 2025** (DOI 10.1038/s41564-025-01961-5):
  baloxavir acid (BXA) IC50 of **0.41 nM** against the bovine H5N1 milk
  inoculum A/bovine/Ohio/B24OSU-439/2024 (≤1.4-fold change vs the
  A(H5N1) 2.3.4.4b median, i.e. normal inhibition); oseltamivir IC50 was
  2.24 nM against the same inoculum. In mice lethally challenged with
  H5N1-contaminated cow milk, baloxavir gave 100% survival after ocular
  exposure, 50–75% after nasal exposure, and 0–25% after oral exposure —
  efficacy is route-dependent in vivo, which is why this prediction is
  strictly in vitro (see caveats).
- **FDA Xofluza (baloxavir marboxil) label** (DailyMed, accessed 2026-11-30):
  in an MDCK-cell virus titer reduction assay, the EC90 of baloxavir
  against avian subtypes A/H5N1 and A/H7N9 was **0.80 to 3.16 nM**; median
  EC50 values were 0.73 nM (H1N1) and 0.83 nM (H3N2) in plaque reduction
  assays.
- **St. Jude CEIRR antiviral susceptibility testing, May 2024** (St. Jude
  Children's Research Hospital CEIRR report): four bovine H5N1 isolates
  from Texas dairy farms were phenotypically susceptible to baloxavir acid
  (IRINA assay in MDCK cells) at **sub-nanomolar concentrations**; no
  established markers of reduced baloxavir susceptibility were found in
  202 bovine B3.13 NA/PA sequences.
- **Fabrizio et al., Nat Commun 2025, 16:6771**
  (DOI 10.1038/s41467-025-61757-3): bovine B3.13 viruses "remain susceptible
  to FDA-approved antivirals"; oseltamivir IC50s of bovine viruses were
  slightly lower than those of contemporary avian 2.3.4.4b viruses. All
  antiviral testing in this study was in MDCK cells, primary human bronchial
  epithelial cells, mice and ferrets — not in bovine mammary cells.
- **HKU, Emerg Microbes Infect 2026, 15(1)**
  (DOI 10.1080/22221751.2026.2645843): among four antivirals tested in vitro
  against five H5N1 strains including bovine H5N1 (baloxavir acid,
  oseltamivir carboxylate, EIDD-1931, ribavirin), the EC50 of baloxavir acid
  was the lowest; baloxavir-based combinations were more potent than
  monotherapy in vitro and in mice.
- **Xiong et al., Emerg Microbes Infect 2025, 14(1):2505649**
  (DOI 10.1080/22221751.2025.2505649; PMID 40353570): clade 2.3.4.4b H5N1
  strain 571/H5N1 "demonstrated high replication efficiency in
  bovine-derived cells, particularly in bovine mammary epithelial (MAC-T)
  cells". MAC-T is therefore the established in vitro model of the udder
  for this virus.
- **Beer et al., Nature 2024** (DOI 10.1038/s41586-024-08063-y): see above —
  udder-restricted replication, peak milk titers >10^9 TCID50/mL.

The 10 nM bar is ~24× the 0.41 nM IC50 measured against a bovine isolate
and ~3× above the highest published MDCK EC90 (3.16 nM), allowing for a
cell-type shift in drug uptake, efflux, or polymerase activity between
kidney (MDCK) and mammary (MAC-T) epithelium. Baloxavir's target — the
cap-dependent endonuclease of the viral PA protein — is virus-encoded, not
host-encoded, so potency should largely carry across cell types; the 3×
margin covers the plausible host-cell contribution.

## Verification that the test is genuinely unreported

Searched (2026-11-30): "H5N1 bovine mammary epithelial cells antiviral
baloxavir oseltamivir tested", "baloxavir OR oseltamivir MAC-T cells
antiviral", "antiviral bovine mammary influenza drug susceptibility
epithelial cells", and "MAC-T OR bovine mammary epithelial H5N1 influenza
infection replication". Results: antiviral susceptibility of bovine H5N1
was tested only in MDCK cells (St. Jude CEIRR 2024; Fabrizio et al. 2025;
FDA label data), in primary human bronchial epithelial cells (Fabrizio et
al. 2025), and in mice/ferrets (Jones et al. 2025; HKU 2026). MAC-T
replication studies (Xiong et al. 2025; the cellular-tropism study of
B3.13/D1.1/B3.2 genotypes in Calu-3 and MAC-T cells; the Nature
Communications polymerase-adaptation study using a bovine minireplicon in
MAC-T cells) measured replication kinetics, immune-gene expression, and
polymerase activity — none tested any antiviral. No hit for baloxavir or
oseltamivir in MAC-T cells exists in the indexed literature.

## Honest caveats, stated in the submission

- **In vitro only — no in vivo claim.** Jones et al. 2025 showed baloxavir
  did not control severe oral-route bovine H5N1 infection in mice (0–25%
  survival at 5 mg/kg), even though the same drug gave 100% survival after
  ocular exposure. A positive result in MAC-T cells would not imply that
  baloxavir clears udder infection in cattle; it would establish intrinsic
  susceptibility in the target cell type, which is the missing datum.
- **MAC-T is an immortalized line, not primary bovine mammary epithelium.**
  Primary bovine mammary epithelial cells would be a stronger follow-up;
  MAC-T is the model the field actually uses for this virus (Xiong et al.
  2025), so it is the right first test.
- **Resistance.** PA I38T/F/M substitutions reduce baloxavir susceptibility
  and emerge in ~2–23% of baloxavir-treated human influenza cases. The
  protocol therefore requires sequencing the working stock to confirm
  wild-type PA before the assay; the prediction tests intrinsic
  susceptibility, not resistance emergence.
- **Containment.** H5N1 is a US HHS select agent; the assay requires
  BSL-3-enhanced containment and select-agent registration. This limits
  which labs can run it, but does not make the prediction unfalsifiable.
- **Strain choice.** The primary strain A/bovine/Ohio/B24OSU-439/2024 is
  the one with a published baloxavir IC50 (0.41 nM, Jones et al. 2025);
  A/bovine/Texas/38161/2024 is an acceptable alternative (phenotyped as
  baloxavir-susceptible at sub-nanomolar concentrations by St. Jude CEIRR).

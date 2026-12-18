# Evidence — LIFE-20163 wet-lab prediction

## Problem
LIFE-20163 — "The role of malic enzyme as the provider of NADPH in oleaginous
microorganisms: a reappraisal and unsolved problems" (Ratledge, Biotechnol Lett
2014, DOI 10.1007/s10529-014-1532-3; the problem's source DOI as recorded in the
repo catalog, opened and verified: it is the review arguing malic enzyme (ME)
supplies NADPH for fatty-acid biosynthesis in oleaginous microorganisms, with
the open question of how universal that role is).
Problem link: https://unsolvedscience.org/problems/LIFE-20163

## Prediction
Overexpression of the native malic enzyme gene (JGI MycoCosm Triol1|285398) in
*Cutaneotrichosporon oleaginosus* ATCC 20509 under the strong constitutive
endogenous GAPDH promoter increases total lipid content by at least 25%
relative to wild type after 96 h of nitrogen-limited glucose cultivation.

## Grounding numbers (all from the cited papers, none invented)

ME overexpression raises lipid content in every oleaginous organism where it
has been tried except *Yarrowia lipolytica* (see caveats):

- Zhang et al. 2007, Microbiology 153:2013–2025, DOI 10.1099/mic.0.2006/002683-0:
  ME overexpression in *Mucor circinelloides* raised lipid content from 12% to
  30% of biomass (2.5-fold); ME activity rose 2–3-fold.
- Li et al. 2013b, Appl Microbiol Biotechnol 97:4927–4936,
  DOI 10.1007/s00253-012-4571-5: *Mucor* ME expressed in *Rhodotorula glutinis*
  raised lipid content from 18.74% to 39.35% of biomass (>2-fold) at 96 h, with
  ME activity doubled.
- Hao et al. 2014, Appl Environ Microbiol 80:2672–2678, DOI 10.1128/AEM.00140-14:
  homologous overexpression of cytosolic malE1 in *Mortierella alpina* raised
  fatty-acid content by 30%.
- Hao et al. 2014, Biotechnol Lett 36:1827–1834, DOI 10.1007/s10529-014-1546-x,
  PMID 24863290: homologous overexpression of mitochondrial malE2 in
  *M. alpina* raised arachidonic acid content by 60% (total fatty acids
  unchanged — desaturation effect, not a total-lipid effect).
- Zhang et al. 2016, Appl Microbiol Biotechnol 100:9393–9405,
  DOI 10.1007/s00253-016-7815-y: ME overexpression in *Rhodosporidium toruloides*
  IFO0880 was one of only two single-gene overexpressions (with stearoyl-CoA
  desaturase) that significantly increased lipid production; best strain
  27.4 g/L lipid batch, 89.4 g/L fed-batch.

The 25% bar sits just below the lowest published total-lipid increase from ME
overexpression (+30%, *M. alpina* malE1).

## Why *C. oleaginosus* is the right untested host

- Its ME gene is present and lipid-associated: Kourist et al. 2015, mBio
  6(4):e00918, DOI 10.1128/mBio.00918-15, PMID 26199329 — genome/transcriptome
  of *Trichosporon oleaginosus* (now *C. oleaginosus*): ME (Triol1|285398) is
  among the top-500 transcripts under nitrogen and phosphate limitation and is
  2-fold upregulated on nitrogen-limited vs xylose medium; the organism
  accumulates up to 70% of dry weight as lipid.
- Genetically tractable: Görner et al. 2016, Green Chem 18:2037–2046,
  DOI 10.1039/C5GC01767J — first *Agrobacterium*-mediated transformation of
  *T. oleaginosus* ATCC 20509, strong heterologous expression from the
  constitutive endogenous GAPDH promoter; and Microb Cell Fact 2023, 22:25,
  DOI 10.1186/s12934-023-02033-1 — first targeted CRISPR/Cas engineering of
  *C. oleaginosus* (wild type: 50 ± 1.5% lipid in MNM + glucose shake flasks
  at 96 h — the baseline for the protocol in the prediction card).
- No ME overexpression study exists in this species. Published overexpression
  work in *C. oleaginosus* covers Δ9/Δ12 desaturases (2023 CRISPR paper),
  ATP-citrate lyase / acetyl-CoA carboxylase / threonine synthase, and the
  PDH-bypass genes — never malic enzyme. Targeted searches for
  "oleaginosus malic enzyme overexpression" and "Trichosporon oleaginosus
  malic enzyme" return only the genome/transcriptome paper and a patent
  application listing malic enzyme generically among many genes for
  *Lipomyces starkeyi* (not *C. oleaginosus*, and a patent, not a test).

## Pairings already tested and rejected

- ME overexpression in *Mucor circinelloides* (Zhang 2007), *Rhodotorula
  glutinis* (Li 2013b), *Mortierella alpina* (Hao 2014, both isoforms),
  *Rhodosporidium toruloides* (Zhang 2016) — all published, all positive.
- ME overexpression in *Lipomyces starkeyi* — reported in a 2015
  University of Wisconsin–Madison PhD dissertation (first metabolic
  engineering in *L. starkeyi*: ME under a highly expressed promoter,
  integrated into the genome; improved lipid accumulation under high-nitrogen
  conditions). The *L. starkeyi* ME gene itself was cloned by Tang et al.
  2010, Mol Biotechnol 45:121–128, DOI 10.1007/s12033-010-9255-8.
- Cold atmospheric plasma in head-and-neck cancer (HLTH-20759) was considered
  and rejected: the source systematic review (Int J Mol Sci 2022,
  DOI 10.3390/ijms231810238) covers 13 different devices with protocols
  varying 2–30 mm distance and 1–300 s exposure and no standardized dose, so
  no clean falsifiable bar could be grounded.

## Caveats (stated honestly)

- *Yarrowia lipolytica* is a genuine negative control: Zhang et al. 2013,
  Biotechnol Lett 35:2091–2098, DOI 10.1007/s10529-013-1302-7 — its ME is
  mitochondrial, lacks NADP+-dependent activity, and does not participate in
  lipid accumulation (overexpression did not raise lipid content). ME is
  therefore not universally rate-limiting; the prediction bets that
  *C. oleaginosus*, whose ME is transcriptionally tied to lipid accumulation,
  behaves like *Mucor*/*Rhodotorula*/*Mortierella*/*Rhodosporidium* rather
  than like *Y. lipolytica*.
- Wild-type *C. oleaginosus* already reaches ~50% lipid in MNM + glucose at
  96 h, so the headroom is smaller than in *Mucor* (12%) or *R. glutinis*
  (18.7%); a 25% relative increase means reaching ~62.5% w/w.
- Desaturase (D9/D12) overexpression in this same organism did not raise
  lipid content in shake flasks (2023 CRISPR paper) — it raised titre only
  via growth in fed-batch. A null result for ME is plausible and would be
  informative (it would show ME is not the NADPH bottleneck here).
- The 25% bar is a chosen conservative threshold just below the lowest
  published total-lipid increase (+30%); the other published effects are
  2–2.5-fold.

## Gap verification

- Problem LIFE-20163: not in `origin/main` submissions, no open PR
  (GitHub code search for LIFE-20163 in the repo returns 0 hits; the one
  issue-search hit, PR #1286, is a bulk spec-audit PR whose files contain
  HLTH-20163, a different problem).
- No published ME-overexpression study in *C. oleaginosus* found via
  targeted web searches (see above).

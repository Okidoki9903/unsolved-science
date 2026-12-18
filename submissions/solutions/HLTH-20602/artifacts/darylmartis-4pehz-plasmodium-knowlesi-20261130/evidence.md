# Evidence note — HLTH-20602 wet-lab prediction (4PEHz in P. knowlesi A1-H.1)

## What was already shown

- Reeksting et al., Biochem J 2013, 449:175-187 (DOI 10.1042/BJ20120925):
  4PEHz (4-phospho-D-erythronhydrazide), a hydrazide analogue of the
  Pdx1 substrate D-erythrose 4-phosphate, inhibited purified PfPdx1 with
  IC50 43 uM and the heteromeric PfPdx1-Pdx2 PLP synthase complex with
  IC50 16 uM. It inhibited cultured P. falciparum intraerythrocytic
  proliferation with IC50 10 uM (the HLTH-20602 source review reports
  10.4 uM). Transgenic parasites overexpressing PfPdx1 and PfPdx2 were
  protected against 4PEHz, showing the PLP synthase complex is the
  direct target in the parasite.
- The HLTH-20602 source review (Front Cell Infect Microbiol 2021, DOI
  10.3389/fcimb.2021.688380) notes the 4PEHz effect persisted in culture
  medium containing 5 uM pyridoxine, i.e. the B6 salvage pathway cannot
  rescue the parasite from PLP-synthase blockade.
- Muller et al., PLoS ONE 2009, 4:e4406: an independent B6-pathway
  targeting strategy (pyridoxyl-amino-acid adducts trapped by PdxK)
  also kills P. falciparum, corroborating that plasmodial vitamin B6
  metabolism is chemically targetable.
- Moon et al., PNAS 2013, 110:531-536 (DOI 10.1073/pnas.1216457110):
  P. knowlesi A1-H.1 adapted to continuous culture in human
  erythrocytes, with a ~27 h erythrocytic cycle; the standard culturable
  model for non-falciparum human malaria.
- Target conservation: P. knowlesi encodes both PLP synthase genes
  (KEGG module pkn_M00916: PDX1, NCBI-GeneID 7321380, KO K06215;
  PDX2, NCBI-GeneID 7320725, KO K08681). The review reports plasmodial
  Pdx1 proteins share ~60% average sequence identity, the dodecameric
  form is the functional state, and Pdx1 structures are solved for
  P. berghei and P. vivax — the R5P-binding active site 4PEHz targets
  is conserved across the genus.

## What has NOT been reported (the gap this prediction fills)

No published test of 4PEHz in any non-falciparum Plasmodium species was
found. Literature searches for "4PEHz" / "erythronhydrazide" return only
the Reeksting 2013 falciparum work, the Reeksting 2013 PhD thesis, and a
4PEHz-treated P. falciparum transcriptomics dataset (E-GEOD-9853). The
only other 4PEHz mention anywhere is as a weak inhibitor of the
Trypanosoma cruzi ribose-5-phosphate isomerase — not an antimalarial
test. P. vivax, the closest relative, cannot be continuously cultured,
which is why the prediction targets P. knowlesi, the culturable
vivax-clade model, rather than vivax itself.

## Why the prediction is reasonable (and why the bar is 20 uM)

- The molecular target is the same PLP synthase complex, conserved
  across Plasmodium, and 4PEHz binds the conserved R5P site of Pdx1.
- The bar (IC50 <= 20 uM) is within 2-fold of the 10 uM falciparum
  proliferation IC50 — conservative for a cross-species transfer: the
  prediction asks only that the effect survive the move to a second
  species, not that it beat the published number.
- The assay is routine: SYBR Green growth assay on the A1-H.1 line,
  one 27 h cycle, chloroquine positive control.

## What would change the verdict

- A published test of 4PEHz (or another Pdx1 inhibitor from the
  Reeksting series) in P. knowlesi, P. vivax or P. berghei would make
  this prediction moot (already tested, not a prediction). None was
  found as of 2026-11-30.

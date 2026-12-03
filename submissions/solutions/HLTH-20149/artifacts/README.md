# HLTH-20149 — corrected APL evidence audit

HOLD. No formulation or human administration.

Inputs: user-supplied Table E2 transcription and subsequent correction (row 8 mature 161–180; 17/23 exact, three label discrepancies). Public PR retrieval showed revision 11, not revision 12. No independent primary supplement/UniProt sequence verification claimed. Row 20 includes one signal residue and 19 mature residues; do not treat it as an all-mature 20-mer. Rows 21–22 are shifted by one residue under the table convention.

A: 31 restriction labels, 26 allele-specific DRB1 labels, 5 unresolved DRB4/DRB5/DQ6 records. No installed predictor executable found and no prediction job completed. All cores, ranks and ambiguity flags remain unknown. NetMHCIIpan 4.3k EL ordinarily reports a peptide-level rank and best core, not ranks for every possible core; obtain genuinely register-specific scoring or experimentally map competing registers before applying the twofold-rank rule. Do not use ranks from isolated 9-mers as if they were equivalent to ranks in their native 20-mer context. Resolve the actual DRB4/DRB5 molecules and DQA1/DQB1 pair from tetramer metadata.

B: raw inclusive interval intersections, no buffer applied. 23/23 positive in the retrieved evidence subset, not a claim of full mask recovery or direct testing of these 20-mers. Bos d 10/11/12 use the rev-11 locked PR intervals; Bos d 5/9 use a partial published overlay. The counts are lower bounds conditional on input alignment. No residue count measures IgE affinity or safety. The 81–94 kappa-casein tract remains locked but does not intersect these four kappa rows.

C/D: no ranked variant. Cocco 2003 (PMID 12897753) reports reduced pooled-serum binding after substitutions, but four of eight short peptides had at least one individual for whom pooled-serum critical residues did not give significant reduction. Cocco 2007 (PMID 17517096) and Han 2008 (PMID 18186809) reinforce patient heterogeneity. Tanabe-style BSA evidence is precedent, not casein substitution evidence. No exact variant effect on the Archila 20-mer, variant HLA rank, TCR cross-recognition or BAT result has been established here.

Falsification: reject advancement for a reproducible candidate-specific activation signal in an evaluable donor, lack of reproducible IgE reduction under the prespecified comparison, loss of relevant HLA presentation or native cross-recognition, or an adverse effector T-cell phenotype. Inconclusive or invalid assays are not passes. Close this defined single-substitution arm if all evidence-eligible candidates fail the prespecified composite gates; missing evidence is a HOLD, not biological falsification of every APL approach. Independent clinical immunology lab oversight required; paired native/variant individual-serum IgE and effector-cell safety assessment before advancement, then HLA/register and native cross-recognition confirmation and functional phenotype assessment. No clinical or formulation inference from negative BAT alone.

Sources:
- Archila 2017: https://pmc.ncbi.nlm.nih.gov/articles/PMC5591766/
- Locked PR: https://github.com/Okidoki9903/unsolved-science/pull/4007
- Protocol: https://raw.githubusercontent.com/cmcalebm-blip/unsolved-science/submit/hlth-20149-cmcalebm-blip-peptide-first-20261202/submissions/solutions/HLTH-20149/artifacts/peptide-first-milk-egg-cure-protocol.md
- Predictor: https://services.healthtech.dtu.dk/services/NetMHCIIpan-4.3/
- IgE mapping: https://pubmed.ncbi.nlm.nih.gov/11174208/ ; https://pubmed.ncbi.nlm.nih.gov/11529896/ ; https://pubmed.ncbi.nlm.nih.gov/11729348/ ; https://pubmed.ncbi.nlm.nih.gov/12373003/ ; https://doi.org/10.1016/j.jaci.2008.06.040 ; https://pubmed.ncbi.nlm.nih.gov/19577281/
- ADFS overlays: https://allergen.nihs.go.jp/ADFS/entry?eid=Bos+d+5 ; https://allergen.nihs.go.jp/ADFS/entry?eid=Bos+d+8
- Mutational studies: https://pubmed.ncbi.nlm.nih.gov/12897753/ ; https://pubmed.ncbi.nlm.nih.gov/17517096/ ; https://pubmed.ncbi.nlm.nih.gov/18186809/

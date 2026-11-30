# Progression on gefitinib is documented, but the exon 21 finding comes from the resected lung tumour

In two constructed worlds, the resected tumour has the reported activating exon 21 mutation, ascites cytology shows adenocarcinoma, and the two-month scan shows progression. In world A, the progressing ascites cells carry the primary tumour's variant. In world B, those cells lack it. Both worlds give the same answer to the clinical progression question and different answers to the variant-attribution question. A genotype from those progressing cells could distinguish the worlds for that compartment. Separately, in a hypothetical binary cohort with exactly 10 resistant and 90 other cases, always predicting the other class gives 90/100 accuracy, 0/10 resistant-class sensitivity and balanced accuracy of 1/2. Neither that cohort composition nor benchmark performance was measured in the case report.

## Proposed acceptance rule

Record the clinical endpoint and molecular attribution separately. For the clinical endpoint, specify the progression rule and assessment window. For variant-specific attribution, record the exact variant, sampled site and evidence linking it to progressing disease, allowing an unknown value. For a prediction benchmark, define the eligible treated cohort, report its observed class counts, and compare resistant-class sensitivity and balanced accuracy with a prespecified baseline on the same held-out cases. A mechanism claim requires evidence beyond a shared variant and progression.

## Exact checks

- `100*(1/10) = 10`
- `(100-10)/100 = 9/10`
- `0/10 = 0`
- `(0/10+90/90)/2 = 1/2`

[Publication](https://doi.org/10.5301/tj.5000317) · [Article record](https://pubmed.ncbi.nlm.nih.gov/25953440/)

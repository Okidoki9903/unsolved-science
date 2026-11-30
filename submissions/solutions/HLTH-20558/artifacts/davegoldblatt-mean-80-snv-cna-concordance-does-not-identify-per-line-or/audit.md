# Mean ~80% SNV/CNA concordance does not identify per-line or subclonal fidelity of lung cancer organoids

Cohort mean (constructed inputs). Cohort X has 10 lines each at 80% concordance. Cohort Y has 6 lines at 100% and 4 at 50%. Both average 80%. Because concordance is capped at 100%, a mean of 80% bounds the share of lines at or below 50% by (100-80)/(100-50) = 2/5, and cohort Y reaches that bound. The source's own remark that some samples are considerably lower than average describes the Y pattern, which the headline figure cannot separate from X.

Assay breadth and denominator (constructed inputs). A tumour has 40 clonal and 10 subclonal exome variants. Line 1 keeps all 50. Line 2, a minor-subclone outgrowth, keeps the 40 clonal and 2 of the 10 subclonal variants: 42/50 = 84% on exome, but 2/10 = 20% of subclonal variants. On a 5-gene clonal driver panel both lines score 5/5. Separately, a line retaining 40 of 50 tumour variants and carrying 10 private ones scores 40/50 = 80% by retention and 40/60 = 67% by union overlap, so the same data yields two different 'concordance' values.

Locator: the paragraph on genomic resemblance of cancer organoids to tumours of origin (PMC9880211), and the table row on loss of intratumour heterogeneity. Scope: the paper is a narrative review; the 80% figure is read here as 'approximately 80%' and is a literature summary, not a pooled estimate. All cohort numbers above are constructed to show non-identifiability, not reported data.

## Proposed acceptance rule

Accept a tumour-recapitulation claim only if it reports: (1) per-line concordance with the minimum and full distribution, not only the mean; (2) the denominator, with retention of tumour variants and union-based overlap given separately; (3) assay breadth (panel or exome); (4) clonal and subclonal strata separately. Panel-only data supports only a clonal-driver retention claim. A subclonal-fidelity claim needs exome-or-wider data with subclonal variants in the denominator.

## Exact checks

- `(6*100+4*50)/10 = 80`
- `(100-80)/(100-50) = 2/5`
- `42/50 = 21/25`
- `2/10 = 1/5`
- `40/60 = 2/3`

[Publication](https://doi.org/10.3389/fphar.2022.1083017) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC9880211/)

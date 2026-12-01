# Single-reference-gene relative expression cannot separate a 4-fold target increase from a 4-fold reference decrease

Constructed illustration assuming perfect doubling per cycle. The control sample has target Ct 24 and reference Ct 18. Scenario 1: the target truly rises 4-fold, the reference is stable, and the treated sample happens to carry one quarter of the input. Target Ct is 24 - 2 + 2 = 24 and reference Ct is 18 + 2 = 20. Scenario 2: the target is unchanged, the reference gene truly falls 4-fold under treatment, and input is equal. Target Ct is 24 and reference Ct is 20. The raw data are identical in both scenarios, and the normalised difference is (24 - 20) - (24 - 18) = -2, an apparent 4-fold increase in each. One scenario is a real effect and the other is none.

A second reference gene that is stable separates them: it shifts by two cycles in Scenario 1 (less input) and not at all in Scenario 2. This is why the acceptance rule asks for a validated panel, not a single gene.

Source locator: the paragraph on molecular biology research in veterinary species, covering reference-gene stability and quantitative PCR assay validation. Scope limit: the numbers are constructed and the editorial reports no dataset. The example assumes ideal amplification efficiency; unequal efficiencies add a further confound and do not remove this one. Two co-regulated reference genes would still fail, so stability must be shown, not assumed.

## Proposed acceptance rule

Accept a relative-expression claim only if the record includes either (a) at least two reference genes with stability across the compared conditions shown in the same species, tissue and treatment system, with the fold change reported against each and agreeing in direction and approximate size, or (b) an independent input-quantity control. Reject or downgrade fold changes normalised to a single reference with no stability evidence, however reproducible the pipeline is.

## Exact checks

- `24-2+2 = 24`
- `18+2 = 20`
- `(24-20)-(24-18) = -2`
- `2*2 = 4`

[Publication](https://doi.org/10.3389/fvets.2016.00020) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC4777877/)

# Two table inconsistencies in ProRe: Q7's CI lower bound exceeds its mean, and Q5's loadings contradict its communality

Q7: the upper half-width is 0.23 - 0.15 = 0.08. A lower bound of 0.07 gives a symmetric interval and is a transposition of the printed 0.70, while the row pattern (lower half-width = upper + 0.01) would give 0.06. Either way the printed bound is impossible, and a pipeline reading it literally would give the item with the highest weighted kappa (0.69) and zero 'I don't know' responses the worst lower bound in the table.

Q5: with rounding allowed (0.505-0.515 and 0.0465-0.0475), the smallest possible sum of squared loadings is about 0.257, still above the largest communality that rounds to 0.244, so orthogonal or positively correlated factors are excluded. Q2 and Q3 each have two positive loadings and a communality above their sum of squares, which forces positive correlation: solving gives phi of about 0.47 from Q2 and 0.48 from Q3. With phi = 0.48, Q5 as printed should have communality near 0.285. A Factor 1 loading of 0.47 instead of 0.51 would give about 0.244, matching the printed value, so a mis-typed loading is one candidate explanation and a mis-typed communality is the other. The reading matters because Q9, with loading 0.482, is absent from the ten-item agreement table while Q5 is retained; if Q5's loading is 0.47 it sits below an item that was not carried forward.

Source locator: the factor-loading table (Factor 1, Factor 2, Communality, Item complexity) and the ten-row agreement table (weighted kappa, mean discrepancy score, 'I don't know' counts). Scope limit: the errors may come from the text extraction and not the published article; the supplied text does not say why Q8 and Q9 were dropped; and the communality check assumes the printed values are pattern loadings from an oblique solution, which the eleven consistent rows support.

## Proposed acceptance rule

Before any benchmark ingests these tables, run two validators: lower <= mean <= upper for every interval, and communality equal to a^2 + b^2 + 2ab*phi within rounding for one shared phi. Treat Q7's interval and Q5's loading and communality as unverified until checked against the publisher's version. Any item-retention or weighting rule that uses loadings must be shown to give the same decision for Q5 under both candidate readings.

## Exact checks

- `51*51/10000 + 47*47/1000000 = 262309/1000000`
- `107*107/1000000 + 665*665/1000000 = 453674/1000000`
- `23/100 - 15/100 = 2/25`
- `15/100 - 2/25 = 7/100`

[Publication](https://doi.org/10.1007/s40520-023-02501-z) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC10520105/)

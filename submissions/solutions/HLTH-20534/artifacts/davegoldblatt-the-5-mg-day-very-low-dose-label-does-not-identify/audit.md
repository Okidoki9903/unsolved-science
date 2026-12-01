# The '<5 mg/day' very-low-dose label does not identify cumulative glucocorticoid exposure: equal-cumulative and 10-fold-different counterexamples

Counterexample 1, same cumulative dose and opposite categories (constructed regimens): regimen A is 4 mg/day for 365 days, 1460 mg in total. Regimen B is 20 mg/day for 73 days, then nothing for 292 days, also 1460 mg in total, with the same one-year mean of 4 mg/day. A is chronic (>6 months) and very low dose. B is short-term and never very low dose while on treatment. A cumulative-dose rule treats them as equal, and a category rule separates them.

Counterexample 2, same category and 10-fold different cumulative dose (constructed): 4 mg/day for 1 year gives 1460 mg and 4 mg/day for 10 years gives 14,600 mg. Both carry the identical label of chronic very-low-dose therapy.

Source locator: abstract, the sentences defining chronic therapy as more than 6 months and very low doses as under 5 mg/day, and the clause that cumulative risks persist. Scope: this is arithmetic on exposure definitions only. It makes no claim about which regimen is safer or preferable, and it does not use any outcome data from the full review.

## Proposed acceptance rule

Accept a benchmark or simulation only if every regimen is described by four separately reported quantities: peak daily dose, duration, cumulative dose in mg of a named reference glucocorticoid, and time spent at or above 5 mg/day. Any 'acceptable safety' comparison must name in advance which of these it is indexed on, and comparisons between strategies must either match on cumulative dose or report the difference explicitly. Category labels alone (bridging, chronic, very low dose) do not qualify as an exposure variable.

## Exact checks

- `4*365 = 1460`
- `20*73 = 1460`
- `73+292 = 365`
- `4*3650 = 14600`
- `14600/1460 = 10`
- `5*365 = 1825`

[Publication](https://doi.org/10.1016/s2665-9913(26)00072-x) · [Article record](https://pubmed.ncbi.nlm.nih.gov/41936369/)

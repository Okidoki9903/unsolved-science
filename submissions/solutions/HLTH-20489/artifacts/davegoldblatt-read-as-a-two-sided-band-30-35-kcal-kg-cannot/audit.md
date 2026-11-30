# Read as a two-sided band, 30-35 kcal/kg cannot be met under two body-weight bases that differ by more than 7/6

Derivation from the source's two numbers, reading 30-35 kcal/kg as a two-sided band (an assumption the published excerpts do not settle): calorie adequacy needs E/35 <= W <= E/30 and protein adequacy needs W < P/1.2. A weight satisfying both exists exactly when E/35 < P/1.2, i.e. P/E > 1.2/35 = 6/175 g/kcal. The calorie window alone has upper-to-lower ratio 35/30 = 7/6, so two weight bases further apart than about 16.7% cannot both be compliant for any intake.

Constructed example (illustrative inputs, not source data): a patient with actual weight 100 kg and reference weight 70 kg (ratio 10/7, above 7/6) eats 2300 kcal and 90 g protein per day. On reference weight this is 2300/70 = 32.9 kcal/kg and 90/70 = 1.29 g/kg, so both targets are met. On actual weight it is 23 kcal/kg and 0.9 g/kg, so both fail; this flip also holds under a floor-only reading, since 23 is below 30. The compliant weight window for this intake is 2300/35 = 65.7 kg up to 75 kg (the protein limit 90/1.2), which contains 70 but not 100. Protein density is 90/2300 = 39.1 g per 1000 kcal, above the 34.3 floor, so the diet's composition is compatible with the targets and the disagreement comes entirely from the denominator.

Source locator: the abstract's statement of the two targets, and the questions-and-paradoxes table rows on nutritional requirements and on obesity and survival. Scope limit: only the published excerpts were checked, and the full text may name a weight basis or clarify whether 35 kcal/kg is a ceiling. The 7/6 incompatibility and the 6/175 density floor hold only under the two-sided reading; the opposite-verdict example holds under both readings. This is a scoring-specification point for benchmarks, not a statement about what any patient should eat.

## Proposed acceptance rule

Accept an adequacy score only if it declares the weight basis (actual, dry, ideal or adjusted) and whether 30-35 kcal/kg is scored as a floor or as a two-sided band, and reports the verdict under each weight basis available. Under the two-sided reading, flag any case where the bases differ by more than 7/6 as basis-determined, not diet-determined, and report protein density P/E against the 6/175 g/kcal floor, which is invariant to the weight basis: joint compliance is possible under some weight if and only if P/E exceeds it. Under the floor-only reading there is no such density floor, and the score should say so.

## Exact checks

- `35/30 = 7/6`
- `(6/5)/35 = 6/175`
- `2300/70 = 230/7`
- `2300/100 = 23`
- `90/70 = 9/7`
- `2300/35 = 460/7`
- `90/(6/5) = 75`
- `100/70 = 10/7`

[Publication](https://doi.org/10.3390/nu9040372) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC5409711/)

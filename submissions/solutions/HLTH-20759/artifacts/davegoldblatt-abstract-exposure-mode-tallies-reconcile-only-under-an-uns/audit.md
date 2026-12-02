# Abstract exposure-mode tallies reconcile only under an unstated counting convention: 21 direct studies cannot be reached from 15 direct in vitro plus 5 clinical

Counts from the supplied text: 24 included studies; 19 preclinical in vitro papers, 3 of which also ran animal experiments; 5 clinical studies; 19 + 5 = 24. The in vitro share 19/24 = 79.17% matches the abstract. In vivo is 3 + 5 = 8, and 8/24 = 33.33%. The abstract prints 33.32%, which is neither the rounded nor the truncated value (the gap is 1/7500). Plasma jet at 54.2% corresponds to 13/24.

Exposure mode: 87.5% of 24 is 21 and 20.8% is 5/24, so at least 21 + 5 - 24 = 2 studies are in both categories. The within-in-vitro figure 78.94% is 15/19 (truncated from 78.947). If 'direct' meant the same thing in both sentences, direct studies would number at most 15 in vitro plus 5 clinical = 20, one short of 21. So at least one preclinical paper is direct under the all-studies count and not under the in vitro count. Possible reasons: the in vitro figure counts direct-only papers; a paper used direct plasma only on animals; or one figure is wrong. The supplied text does not say which.

Constructed counterexample to a single 'direct exposure' baseline: extractor A codes a paper as direct if any arm used direct plasma and, to reach 21, must find at least 16 of the 19 preclinical papers (84.2%). Extractor B copies the printed in vitro figure, 15 of 19 (78.9%). Both reproduce a number printed in the abstract, and they disagree on at least one paper. The disagreement is resolvable from the review's per-study tables, which are not in the supplied text, so this is a reporting gap and not a claim that the tables are wrong.

Source locator: the abstract sentences on exposure mode, in vitro share and in vivo count, read against the results paragraphs giving 24 included studies, 19 in vitro (3 with animal work) and 5 clinical. Scope limit: bookkeeping of abstract-level counts only. The argon count is inferred, not stated. Nothing here bears on the biological effects reported by the included studies.

## Proposed acceptance rule

Require each tally to state its unit (paper or experimental arm), its denominator, and whether a category is counted inclusively (any use) or exclusively (only that mode). For non-exclusive categories require the overlap count. Accept a printed percentage only if it equals the rounded or truncated value of an integer numerator over the stated denominator at the printed precision; under that rule 79.17% (19/24, rounded) and 78.94% (15/19, truncated) pass and 33.32% (8/24) fails. Encode direct and indirect as two binary indicators per study, never as a partition, and fix the intersection from the per-study table before any exposure-mode figure is used as a baseline.

## Exact checks

- `8/24 = 1/3`
- `1/3-3332/10000 = 1/7500`
- `19+5 = 24`
- `21/24 = 7/8`
- `(21+5)-24 = 2`
- `15/19-7894/10000 = 7/95000`
- `21-(15+5) = 1`
- `16/19-15/19 = 1/19`

[Publication](https://doi.org/10.3390/ijms231810238) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC9498988/)

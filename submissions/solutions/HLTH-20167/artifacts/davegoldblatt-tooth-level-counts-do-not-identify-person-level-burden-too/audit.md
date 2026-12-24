# Tooth-level counts do not identify person-level burden: tooth prevalence 1/14 fits person prevalence 1/14 or 1

Constructed counterexample pair, 140 persons with 28 teeth each (3920 teeth). Cohort A: 10 persons have all 28 teeth affected and 130 have none. Cohort B: every one of the 140 persons has exactly 2 affected teeth. Both cohorts have 280 affected teeth, so tooth-level prevalence is 280/3920 = 1/14 in each. The share of persons with any affected tooth is 10/140 = 1/14 in A and 140/140 = 1 in B. A tooth-level summary therefore cannot decide between a burden concentrated in a few people and one spread across everyone, which is the distributional question a disparities analysis asks.

Precision is affected as well. In cohort A the teeth within a person are perfectly concordant (ICC = 1), so the design effect is 1 + (28-1)*1 = 28 and the 3920 teeth carry the information of 3920/28 = 140 independent observations. A test that uses 3920 as its sample size overstates the information by a factor of 28.

Source locator: the epidemiologic-methods paragraph of the supplied abstract-text document, which names repeated observations on teeth or over time as a use case for multilevel modelling. Scope limit: all numbers are constructed to show the non-identifiability. They are not estimates from any study, and the source reports no data of this kind.

## Proposed acceptance rule

For any submission using tooth-, site- or surface-level records: (1) state the unit of analysis and the number of persons; (2) report both person-level and tooth-level estimates; (3) use cluster-aware variance, or report the intraclass correlation and the effective sample size n*m/(1+(m-1)*ICC). Reject a claim whose conclusion holds only when teeth are treated as independent observations.

## Exact checks

- `10*28 = 280`
- `140*2 = 280`
- `280/(140*28) = 1/14`
- `10/140 = 1/14`
- `140/140 = 1`
- `1+(28-1)*1 = 28`
- `3920/28 = 140`

[Publication](https://doi.org/10.3389/froh.2023.1349252) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC10806206/)

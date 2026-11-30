# The 30% overall and 60% normal-karyotype NPM1 rates cap the normal-karyotype share at one half and leave the non-NK rate unidentified

Two constructed cohorts (illustrative, not source data) reproduce both quoted figures exactly and are both admissible under the source's wording. Cohort 1: normal-karyotype share 40%, so the abnormal-karyotype NPM1 rate is (0.30 - 0.60*0.40)/(1 - 0.40) = 10%; NPM1-mutated cases with an abnormal karyotype are 0.10*0.60 = 6% of the cohort, and 80% of NPM1-mutated cases are normal-karyotype. Cohort 2: normal-karyotype share 25%, so the abnormal-karyotype rate is (0.30 - 0.60*0.25)/(1 - 0.25) = 20%; NPM1-mutated cases with an abnormal karyotype are 0.20*0.75 = 15% of the cohort, and 50% of NPM1-mutated cases are normal-karyotype. Any method whose score depends on NPM1-mutated cases with cytogenetic abnormalities, such as risk stratification within that subgroup, is evaluated on one fifth of the NPM1-mutated cases in Cohort 1 and on one half in Cohort 2, although both cohorts match the published marginals. The boundary case (share 50%, abnormal-karyotype rate 0%, every NPM1-mutated case normal-karyotype) also matches the marginals but is excluded by the source's own description of a normal karyotype 'or at least a lack of complex cytogenetic lesions', so admissible cohorts have a share strictly below one half.

The infeasibility side: a constructed generator with normal-karyotype share 55% and the 60% conditional rate yields at least 0.60*0.55 = 33% NPM1-mutated overall before any abnormal-karyotype cases are added, overshooting the 30% figure. The enrichment the abstract calls relative is exactly a factor of 0.60/0.30 = 2 under these figures.

Source locator: the abstract's first sentence and the introduction paragraph on NPM1 in neoplastic disease, which gives the 30% and 60% figures, plus the diagnostic-features paragraph mentioning non-complex cytogenetics. Scope limit: both percentages are approximate in the source and the bound assumes they refer to one population; the cohort shares are constructed and are not estimates of real karyotype frequencies. If the 30% applies to de novo AML and the 60% to all normal-karyotype AML, the bound need not hold, which is itself the reason to require the denominator.

## Proposed acceptance rule

Require any benchmark cohort or prior built from this source to declare the triple (normal-karyotype share, NPM1 rate given normal karyotype, NPM1 rate given abnormal karyotype) and the denominator population (de novo or all AML). Reject configurations where 0.60 times the normal-karyotype share exceeds the stated overall rate. Require results to be reported across the admissible range of the undeclared third parameter, not at a single silent default.

## Exact checks

- `(3/10)/(3/5) = 1/2`
- `(3/10 - (3/5)*(2/5))/(1 - 2/5) = 1/10`
- `(1/10)*(1 - 2/5) = 3/50`
- `(3/5)*(2/5)/(3/10) = 4/5`
- `(3/10 - (3/5)*(1/4))/(1 - 1/4) = 1/5`
- `(1/5)*(1 - 1/4) = 3/20`
- `(3/5)*(1/4)/(3/10) = 1/2`
- `(3/5)*(11/20) = 33/100`

[Publication](https://doi.org/10.1159/000530253) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC10857804/)

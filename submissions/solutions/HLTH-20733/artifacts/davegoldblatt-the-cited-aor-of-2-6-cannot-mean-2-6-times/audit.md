# The cited aOR of 2.6 cannot mean '2.6 times more likely to succeed' unless small-infant success is rare; Levene's test does not check baseline similarity

Source locator: the letter's second point (the weight paragraph citing the under-2-year ward cohort with aOR 2.6) and its data-analysis paragraph. Two constructed reference rates show the gap; neither is a figure from the cited cohort. If success in the under-5 kg group were 1/2, an OR of 2.6 gives success of 13/18 in the heavier group, a risk ratio of 13/9 (about 1.44). If it were 3/4, matching the roughly three-quarters success the letter reports for the index PICU cohort, the heavier group would succeed 39/44 of the time, a risk ratio of 13/11 (about 1.18). Both are consistent with the same aOR of 2.6, and the two readings would lead to different decisions about whether weight is a strong stratifier. Solving the formula for RR = 2 gives p0 = 3/16, so any doubling claim requires small-infant success below 19%.

For the Levene point, two constructed samples show the test and baseline similarity are independent. Groups {1,2,3} and {11,12,13} have identical variances but means 10 units apart, so a homogeneity test passes while the groups clearly differ. Groups {4,5,6} and {0,5,10} have the same mean but different spread, so the test can flag heterogeneity while the group means are equal. The test therefore cannot serve as a baseline-similarity criterion under either reading of the letter's sentence.

Scope: this audits the letter's wording and proposed checks only. The odds-to-risk conversion treats the adjusted OR as if it were crude, so the implied risk ratios are approximations. It does not re-estimate anything in the underlying cohorts, whose full data are not in the supplied text, and makes no claim about clinical use of HFNC.

## Proposed acceptance rule

Accept a weight-effect claim only if it is labelled as an odds ratio or is accompanied by the reference-group success proportion p0, so that RR = OR / (1 + p0*(OR - 1)) and the absolute difference can be computed. Reject '2.6 times more likely' wording unless p0 is reported and the implied RR is stated. Assess baseline comparability with standardized differences per covariate, and treat a variance-homogeneity test only as a choice between pooled and Welch t-tests. Report flow in L/kg/min alongside the absolute cap. The letter states its 1-2 L/kg/min starting range in a sentence about patients younger than 24 months; as arithmetic only, a 30 L/min ceiling would bind a 2 L/kg/min rate above 15 kg and a 1 L/kg/min rate above 30 kg, so the per-kg figure is informative only where the cap does not already determine the flow.

## Exact checks

- `(13/5)/(1+(1/2)*(13/5-1)) = 13/9`
- `(13/5)/(1+(3/4)*(13/5-1)) = 13/11`
- `(13/5)/(1+(3/16)*(13/5-1)) = 2`
- `30/2 = 15`

[Publication](https://doi.org/10.2147/phmt.s344374) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC8627321/)

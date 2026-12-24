# Enrichment-only randomization cannot identify the treatment-by-biomarker interaction that defines a predictive marker

Constructed counterexample (illustrative response counts per 100 patients per cell, not source data). World A, predictive marker: marker-positive treated 60, control 30; marker-negative treated 30, control 30. World B, prognostic marker with the same absolute benefit in both strata: marker-positive treated 60, control 30; marker-negative treated 40, control 10. The additive interaction contrast is (60-30)-(30-30)=30 in A and (60-30)-(40-10)=0 in B. World B is interaction-free on the risk-difference scale only: its risk ratios are 60/30 = 2 and 40/10 = 4, so on the ratio scale the relative benefit is larger in marker-negative patients. On either scale B fails the source's validation pattern, because treatment clearly benefits its marker-negative patients. An enrichment trial observes only the marker-positive row, 60 versus 30, which is identical in both worlds. A treated-arm-only comparison (60 vs 30 in A, 60 vs 40 in B) shows marker-positive patients doing better in both. Neither design can distinguish A from B, so an acceptance decision based on them is arbitrary.

Second constructed case, scale dependence of the source's 'quantitative' category: control 40 (marker-positive) and 20 (marker-negative); treated 60 and 30. Risk differences are 20 and 10, an additive interaction of 10. Risk ratios are 60/40 and 30/20, both 3/2, so there is no multiplicative interaction. The same four cells pass or fail an interaction test depending on the scale. A qualitative interaction (benefit in one stratum, none in the other) cannot be removed by changing scale.

Locator: the introduction paragraph on validating an integral biomarker (the one referring to Figure 1) and the trial-design comparison table (enrichment versus stratified columns). Scope: this is a specification point about what evidence supports the label 'predictive'. The source paragraph itself warns that responsive patients may exist in the biomarker-negative group, and 'the corresponding trial design' can be read as the design used once a marker is already accepted as integral; the audit targets the reading in which marker-positive-only randomization serves as the validation evidence. It does not reanalyse NOVA or any trial and says nothing about any specific marker or therapy.

## Proposed acceptance rule

Accept a 'predictive biomarker validated' claim only if (a) treatment is randomized within both marker-positive and marker-negative strata, (b) the interaction contrast is reported with its interval on a scale declared in advance (risk difference or ratio/hazard ratio), and (c) the claim says whether the interaction is qualitative (no benefit or harm in one stratum) or quantitative. Evidence from marker-positive-only randomization, or from marker-positive versus marker-negative comparisons within a treated arm, is labelled 'efficacy in marker-positive patients' and cannot score as predictive validation.

## Exact checks

- `(60-30)-(30-30) = 30`
- `(60-30)-(40-10) = 0`
- `60/30 = 2`
- `40/10 = 4`
- `60/40 = 30/20`
- `(60-40)-(30-20) = 10`

[Publication](https://doi.org/10.3390/cells8030200) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC6468728/)

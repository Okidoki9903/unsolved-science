# Crude HER2-low vs IHC 0 prognostic gaps can be pure HR-composition artifacts, with direction set by the endpoint

Constructed counterexample A (survival values are illustrative, not from the paper): assume 5-year survival is 90% in HR-positive and 70% in HR-negative disease, identical for HER2-low and IHC 0 within each stratum. With HR-positive shares of 80% for HER2-low and 60% for IHC 0 (both inside the review's ranges and in the direction the review states), crude survival is 0.80*90 + 0.20*70 = 86.0% vs 0.60*90 + 0.40*70 = 82.0%, a 4.0-point apparent advantage with no HER2 effect. Pairing the cross-study extremes (91% vs 34%) gives 88.2% vs 76.8%, an 11.4-point gap; this is a bounding case, because the source does not report those two shares for the same cohort.

Constructed counterexample B (pCR values are illustrative, and the assumption that pCR is higher in HR-negative disease is not stated in the published excerpt): assume pCR is 10% in HR-positive and 40% in HR-negative disease, again identical for HER2-low and IHC 0 within stratum. At the same 80% vs 60% mix, crude pCR is 0.80*10 + 0.20*40 = 16.0% vs 0.60*10 + 0.40*40 = 22.0%, a 6.0-point apparent deficit for HER2-low. The same composition gap and the same null stratum-level truth give a favorable crude sign for one endpoint and an unfavorable one for another. This matches the Table 1 pattern: longer OS in HER2-low overall with no difference when adjusted for HR status (n = 53 833), and lower pCR in HER2-low overall with no difference when stratified by HR status (n = 444).

A reversed composition (for example HER2-low 55%, IHC 0 82%) lies inside the two marginal ranges but contradicts the review's statement that the HR-positive share is higher in HER2-low, so it is not used as a counterexample here.

Source locator: Introduction paragraph on HR-positive proportions in HER2-low vs IHC 0 tumors, and Table 1 (prognostic studies) with its legend for the tick, X and dash marks. Scope limit: this shows crude comparisons are uninterpretable, not that no within-stratum difference exists. One Table 1 row (de novo metastatic cohort, n = 30 929) reports longer OS regardless of HR status, which the stratified rule would still accept.

## Proposed acceptance rule

Accept a HER2-low vs IHC 0 prognostic claim only if (a) it is reported within HR-positive and HR-negative strata separately, or directly standardized to a declared fixed HR mix, and (b) the HR-positive share of each arm is reported. Reject any claim whose sign changes when both arms are re-weighted to a common HR mix. Record the outcome definition (for example which pCR definition) as part of the label, since a Table 1 footnote shows a result depending on it.

## Exact checks

- `91*90+9*70 = 8820`
- `34*90+66*70 = 7680`
- `8820-7680 = 1140`
- `80*90+20*70 = 8600`
- `60*90+40*70 = 8200`
- `8600-8200 = 400`
- `80*10+20*40 = 1600`
- `60*10+40*40 = 2200`
- `2200-1600 = 600`

[Publication](https://doi.org/10.1016/j.esmoop.2024.102989) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC11024577/)

# Iodine–thyroid cancer: a U-shaped risk is invisible to trend and high-vs-low tests, and TSH adjustment changes the estimand

Constructed counterexample pair with three equal strata of 100,000 person-years (deficient, adequate, excess). Dataset U has 30, 12 and 30 cases. Dataset F has 24, 24 and 24. Both total 72 cases. In both, the excess-minus-deficient contrast is 0 and the highest-vs-lowest rate ratio is 1, so a linear trend across the ordered strata is flat. Yet in U each tail has a rate ratio of 30/12 = 5/2 against the adequate stratum, and in F there is no association. A rule that accepts or rejects on trend or extreme-category contrast cannot tell these apart.

Constructed mediator example within dataset U. Suppose TSH-specific rates are the same at every iodine level: 12 per 100,000 with normal TSH and 84 per 100,000 with raised TSH. Suppose also that the excess-iodine stratum has 75,000 person-years at normal TSH (9 cases) and 25,000 at raised TSH (21 cases, 30 in total), while the adequate stratum is all at normal TSH (12 cases). The unadjusted excess-vs-adequate rate ratio is 5/2. Within the normal-TSH layer it is (9/75000)/(12/100000) = 1. A TSH-adjusted analysis reports no association and an unadjusted one reports 2.5-fold, with no contradiction between them. They are the direct and total effects under the pathway the source describes.

Source locator: the thyroid paragraph of the supplied text covering upper-normal TSH, iodine deficiency, non-linearity and the thyroiditis pathway. Scope limit: all counts are constructed. The source gives no rates, and nothing here estimates the true shape or size of the relationship or bears on intake recommendations.

## Proposed acceptance rule

Accept an iodine–thyroid cancer dose-response claim only if it (1) uses at least three ordered exposure categories with the adequate-intake category as reference, or a flexible continuous model with an explicit test of non-linearity; (2) does not rely solely on a linear trend or a highest-vs-lowest contrast; (3) states whether the estimand is the total effect (no TSH adjustment) or the direct effect not through TSH, and reports both where TSH is measured; and (4) reports histotype-specific results where available, since the source ties deficiency to the follicular type.

## Exact checks

- `30+12+30 = 72`
- `24+24+24 = 72`
- `30-30 = 0`
- `30/12 = 5/2`
- `9+21 = 30`
- `(9/75000)/(12/100000) = 1`

[Publication](https://doi.org/10.3389/fendo.2013.00141) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC3792368/)

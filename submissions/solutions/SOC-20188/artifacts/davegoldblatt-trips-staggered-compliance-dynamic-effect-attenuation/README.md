# Under staggered TRIPS compliance, growing effects can make a two-way fixed-effects coefficient smaller than the average treated effect

The abstract reports an increase in basic research on neglected diseases as countries became TRIPS compliant and describes the development of managerial institutions as time-consuming and complex. This motivates examining effects that vary with time since compliance. The abstract supplies neither the study’s estimator nor an estimated effect trajectory.

Construct two equally weighted cohorts observed for three periods. The early cohort becomes compliant in period 2 and the late cohort in period 3. Set untreated potential outcomes to zero throughout. In both datasets, the residualized compliance indicator is (−1/6, 1/3, −1/6) for the early cohort and (1/6, −1/3, 1/6) for the late cohort, with a sum of squares of 1/3. In the constant-effect dataset, outcomes are (0, 1/2, 1/2) and (0, 0, 1/2). The cross-product is 1/6, so the coefficient and the average effect on treated observations both equal 1/2. In the growing-effect dataset, outcomes are (0, 1, 2) and (0, 0, 1). The cross-product is again 1/6, so the coefficient is still 1/2, while the average effect on treated observations is (1 + 2 + 1)/3 = 4/3. Reading the coefficient as the average treated effect is correct in the first dataset and incorrect in the second, despite identical compliance timing and coefficients.

The cohorts, dates, and outcomes are constructed. The result applies to a regression on a single compliance indicator with cohort and period fixed effects under the stated setup. Its relevance to the paper’s estimates depends on the specification used in the full study.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `2*(1/36+1/9+1/36)` | `1/3` | `1/3` |
| `(1/3)*(1/2) - (1/6)*(1/2) + (1/6)*(1/2)` | `1/6` | `1/6` |
| `(1/2+1/2+1/2)/3` | `1/2` | `1/2` |
| `(1/3)*1 - (1/6)*2 + (1/6)*1` | `1/6` | `1/6` |
| `(1/6)/(1/3)` | `1/2` | `1/2` |
| `(1+2+1)/3` | `4/3` | `4/3` |

### Evidence locations

- Author summary search phrase “as countries became TRIPS compliant”.
- Author summary search phrase “time-consuming and complex development of managerial institutions”.

[Catalog source](https://doi.org/10.5465/amj.2015.0641)

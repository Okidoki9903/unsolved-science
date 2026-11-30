# The four stigma determinants pass or fail false-discovery control depending on whether the regression has 6 or 7 tested terms

Source locator: abstract, Methods and Results (n = 61; p-values for age, female sex, illiteracy, Grade 2 disability). Two constructed but realizable specifications are consistent with the abstract. Specification A has six single terms (age, sex, marriage, education, socio-economic status, disability). Specification B enters disability grade as two indicators against a reference grade, which the 'Grade 2' wording suggests, giving seven terms. In both, terms not flagged in the abstract are assumed to have p > 0.05.

Under A, Bonferroni/Holm needs the smallest p to be at most 0.05/6 = 0.00833; 0.009 exceeds it, so no determinant is confirmed family-wise. Benjamini-Hochberg at 5% under A has a rank-4 threshold of 4 x 0.05/6 = 0.0333, which is at least 0.029, so all four are confirmed. Under B the thresholds for ranks 1 to 4 are 0.00714, 0.01429, 0.02143 and 0.02857. Each printed p-value (0.009, 0.017, 0.022, 0.029) exceeds its threshold, and the higher ranks are unreported and assumed non-significant, so none is confirmed. The same four printed p-values and the same rule therefore give opposite decisions depending on one unreported extra term. In an actual refit the p-values themselves would also move with the coding; the point is only that the printed values cannot be adjudicated without knowing m.

Scope limits: p-values are rounded to three decimals, and a true value of 0.0285 for age would just pass the seven-term rank-4 threshold, so unrounded values are required. A significant but unreported term would also change the result, which is why the full coefficient table is needed. This does not show the associations are false, only that their confirmation status is not identified from the abstract. Side checks: the mean of 23.36 is consistent with an integer total of 1425 over 61 respondents (1425/61 = 23.3607). The observed maximum of 35 lies only about 1.27 SD above the mean while the minimum of 4 lies about 2.12 SD below. This asymmetry suggests, but does not establish, a left-skewed distribution on a bounded scale, so residual diagnostics for the linear model would be worth reporting.

## Proposed acceptance rule

Accept a variable as a determinant only if the submission (a) lists every coefficient in the fitted model with its coding and unrounded p-value, (b) pre-declares the error criterion (family-wise or false-discovery, at a stated level) and the family size m, and (c) shows the variable passes at that m. If m is not recoverable from the source, label the four associations 'nominal, multiplicity-unresolved' and do not use them as benchmark ground truth.

## Exact checks

- `(5/100)/6 = 1/120`
- `9/1000 - 1/120 = 1/1500`
- `4*(5/100)/6 - 29/1000 = 13/3000`
- `29/1000 - 4*(5/100)/7 = 3/7000`
- `17/1000 - 2*(5/100)/7 = 19/7000`
- `22/1000 - 3*(5/100)/7 = 1/1750`

[Publication](https://doi.org/10.4103/mjbl.mjbl_24_22)

# Sex-split percentages imply group sizes that contradict the stated sex labels, and the reported means give t of about 2.9 despite 'not significant'

Source locator: abstract, Results (physician sex share, the two sex-split sentences, and the mean number of risk factors named). Denominator reconstruction: 23/58 is 39.7%, the only integer split that rounds to 40% men, leaving 35 women. Scanning k/n for n up to 58, only 9/35 (25.71%) prints as 25.7%. The complementary 1/23 (4.35%) prints as 4.3%, whereas 1/35 is 2.9% and 2/35 is 5.7%. So the low obesity percentage belongs to the 23-person group. The abstract assigns it to women, while its own sex share makes the 23-person group men. For hypertension, 3/23 is 13.04%, but nothing over 35 gives 2.6%, while 1/38 and 1/39 do. So that contrast uses a denominator that matches neither sex group.

Significance check: the Welch standard error squared is 4/58 + 2.56/52 = 1114/9425, so the squared t for a difference of 1.0 is 9425/1114, about 8.46. Taking the least favourable rounding (difference 0.9, SDs 2.05 and 1.65), squared t is still about 6.49 (t about 2.55), above the roughly 3.9 needed for two-sided 5% significance at about 100 degrees of freedom. No rounding of the printed figures makes a mean-based test non-significant.

Scope: this assumes the percentages are per-person proportions among physicians, which the abstract does not define. A rank-based test on count data could give a different p-value than the t recomputation, but the abstract does not name one. Only the abstract was available, so the full-text tables may resolve the labels.

## Proposed acceptance rule

Accept a subgroup percentage only when it is reported as count/denominator and the denominators sum to the analysed cohort (58 physicians, 52 patients). Flag any percentage that no integer count over the stated denominator reproduces to the printed precision. For each comparison, name the test used and require that a recomputation from the reported summary statistics agrees in direction with the stated significance, or that the discrepancy is explained (for example a rank test on skewed counts).

## Exact checks

- `23+35 = 58`
- `1/(4/58+(64/25)/52) = 9425/1114`
- `(81/100)/((1681/400)/58+(1089/400)/52) = 488592/75287`

[Publication](https://doi.org/10.18705/1607-419x-2022-28-6-641-649)

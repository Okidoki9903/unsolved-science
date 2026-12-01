# Reported standard errors fix the analysis unit as patients (12/40 vs 35/50; 4/40 vs 17/50), not the 65 and 51 implants

Calculation: for a proportion p on n subjects the binomial standard error is the square root of p(1-p)/n. With p=0.30, n=40 the variance is 21/4000 = 0.00525, square root 0.0725, matching ±7.25. With p=0.70, n=50 the variance is 21/5000 = 0.0042, square root 0.0648, matching ±6.48. With p=0.10, n=40 the variance is 9/4000, square root 0.0474. With p=0.34, n=50 the variance is 561/125000, square root 0.0670. All four reported ± values are reproduced to the printed precision. Because p(1-p) is the same for 30% and 70%, the two errors differ only through n, so ±7.25 identifies the 30% group as the n=40 non-obese group. This fixes the 'first group' in the plaque sentence as the non-obese controls even though the obese group is listed first elsewhere.

The recovered tables give Pearson chi-square statistics of 28800/2021 (about 14.25) for hyperaemia and 1152/161 (about 7.16) for plaque. These agree in direction and rough magnitude with the small P values printed. I did not determine which test the authors used.

Why the unit matters (constructed example): if a patient with two implants counts as positive when either site is hyperaemic, a group with more multi-implant patients shows a higher patient-level rate at an identical per-implant rate. The mean implants per patient here are 65/50 and 51/40, nearly equal, so this particular bias is probably small, but the abstract gives no classification rule. Source locator: abstract sentences giving group sizes, implant counts and the two ± percentage pairs. Scope limit: only the abstract was supplied. The reconstruction checks internal arithmetic and does not test whether the association with obesity is causal or free of confounding.

## Proposed acceptance rule

Accept any reuse of these figures only if (a) the counts 12/40, 35/50, 4/40 and 17/50 are stated with the group labels obese n=50 and non-obese n=40, (b) the unit of analysis is declared, with a stated rule for patients carrying more than one implant or a cluster-adjusted implant-level analysis on 65 and 51 implants, and (c) the exposure is defined by one explicit criterion and not used interchangeably as obesity, overweight and metabolic disorder. Implant-level rates must not be inferred from the patient-level percentages.

## Exact checks

- `(30/100)*40 = 12`
- `(70/100)*50 = 35`
- `(10/100)*40 = 4`
- `(34/100)*50 = 17`
- `(3/10)*(7/10)/40 = 21/4000`
- `(7/10)*(3/10)/50 = 21/5000`
- `(1/10)*(9/10)/40 = 9/4000`
- `(17/50)*(33/50)/50 = 561/125000`
- `(3/10)*(7/10)/51 = 7/1700`
- `90*(12*15-28*35)*(12*15-28*35)/(40*50*47*43) = 28800/2021`
- `90*(4*33-36*17)*(4*33-36*17)/(40*50*21*69) = 1152/161`

[Publication](https://doi.org/10.26724/2079-8334-2023-4-86-125-128)

# Six 'strong' post-MI VSD risk factors rest on 13 events: back-calculated 95% CIs span about tenfold, four nearly touch 1, and only two survive correction for six tests

Back-calculation: for each factor, z is taken from the two-sided p-value, SE = ln(OR)/z, and the 95% interval is exp(ln OR ± 1.96·SE). The approximate results are as follows. Age over 70: OR 4.66, about 1.5 to 14.3. Female sex: OR 5.73, about 1.7 to 18.8. Anterior infarction: OR 3.86, about 1.06 to 14.0. Single-vessel disease: OR 3.74, about 1.14 to 12.3. BMI under 25: OR 2.98, about 1.05 to 8.5. Left ventricular hypertrophy: OR 3.39, about 1.13 to 10.2. Every interval covers nearly an order of magnitude, and four have lower limits within about 0.15 of the null.

The counts are 13/1835 = 0.71%, as printed, and 1835 − 13 = 1822 non-events. An exact Poisson interval for the incidence is roughly 0.38% to 1.2%, so the point estimate alone cannot establish a decline without a stated comparator. For time to PCI, the Welch standard error is sqrt(2.83²/13 + 4.45²/1822) ≈ 0.79, giving t ≈ 4.1 on about 12 degrees of freedom. The pooled standard error is about 1.24, giving t ≈ 2.7. A rank-based test could still yield P<.001, because the comparison group's SD is nearly equal to its mean, which implies marked skew. The discrepancy is therefore flagged and not asserted as an error.

Locator: the Methods and Results and Conclusions paragraphs of the abstract. Scope: the intervals are Wald reconstructions from rounded odds ratios and p-values and are approximate. The exact cell counts are not given in the supplied text. Nothing here bears on patient management.

## Proposed acceptance rule

Record each factor on the card as an unadjusted univariate association with its interval, and require a declared multiplicity threshold. For six tests this is 0.05/6 ≈ 0.0083, which passes only age over 70 (P = .007) and female sex (P = .004). Accept the 'independent' or 'strong' label only from a pre-specified model with adequate events per covariate. Thirteen events support at most one adjustment variable under a ten-events-per-variable convention. Alternatively, accept it from replication in a separate cohort. Accept a 'declined incidence' claim only with a concurrent or explicitly matched historical denominator.

## Exact checks

- `1835-13 = 1822`
- `(5/100)/6 = 1/120`
- `1/120 - 7/1000 = 1/750`
- `3/100 - 1/120 = 13/600`

[Publication](https://doi.org/10.1016/j.carpath.2010.01.008) · [Article record](https://pubmed.ncbi.nlm.nih.gov/20185340/)

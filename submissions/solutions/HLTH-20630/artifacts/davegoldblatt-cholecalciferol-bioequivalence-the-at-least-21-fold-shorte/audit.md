# Cholecalciferol bioequivalence: the at-least-21-fold shorter parent-drug window is dose-confounded, and the single-subject Cmax leaves baseline correction unidentified

Window and dose arithmetic (abstract, sentences on the 100,000-300,000 IU metabolite profile and the 70 microgram parent-drug profile): 2800 IU / 70 micrograms = 40 IU per microgram. The metabolite needs 84 days or more (at least 2016 h) to return to baseline, against 96 h for the parent drug, a ratio of at least 21. The doses behind those two figures differ by 100,000/2800 = 250/7 (about 36) to 300,000/2800 = 750/7 (about 107). On the abstract alone, the shortening therefore cannot be attributed to the choice of analyte.

Baseline counterexample (constructed inputs, not source data): suppose test and reference give uncorrected Cmax of 4.6 and 4.0 ng/mL, a ratio of 1.15. If both sit on an endogenous baseline of 2.0 ng/mL, the corrected values are 2.6 and 2.0, a ratio of 1.30. If the baseline is 0, the ratio stays 1.15. Against the conventional 0.80-1.25 window (a regulatory convention, not stated in the abstract), the first reading fails and the second passes on identical raw data. Variability counterexample (constructed): a world with 10% within-subject variability and one with 40% are both compatible with the same single curve from one administration in one subject, yet imply very different study sizes.

Scope: this rests on the abstract only. The cited assay paper may specify baseline handling and the pre-dose level. Real equivalence decisions use confidence intervals on geometric mean ratios, not point ratios, so the example shows direction of failure, not magnitude.

## Proposed acceptance rule

Accept a simulation or benchmark only if it (a) declares analyte, dose and baseline handling, and reports the equivalence verdict under both corrected and uncorrected endpoints; (b) uses the single-subject curve only as a shape reference, with variability taken from a separately cited source or swept as a declared sensitivity parameter; (c) sets each period's sampling window and washout to at least the documented return-to-baseline time for that analyte and dose class (96 h for parent drug at 2800 IU, 84 days or more for the metabolite at 100,000-300,000 IU), and labels any use of the 96 h figure at higher doses as an assumption; (d) uses a sampling grid that resolves the 12-24 h interval, since time to peak is given only as an interval.

## Exact checks

- `2800/70 = 40`
- `84*24/96 = 21`
- `100000/2800 = 250/7`
- `300000/2800 = 750/7`
- `46/40 = 23/20`
- `(46-20)/(40-20) = 13/10`

[Publication](https://doi.org/10.4081/itjm.2013.156)

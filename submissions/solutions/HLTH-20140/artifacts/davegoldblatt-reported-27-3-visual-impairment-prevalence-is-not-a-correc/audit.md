# Reported 27.3% visual-impairment prevalence is not a correctly rounded fraction of the 201 analysed (or the 230 enrolled)

Reconstruction: the window for a value printed as 37.3% of 201 is 74.87 to 75.07 subjects, so the count is 75. Likewise 34.3% gives 69 and 28.4% gives 57, and 75+69+57=201, confirming both the denominator and conventional rounding for those items. Applying the same window to 27.3% gives 54.77 to 54.97 subjects, which contains no integer. On 230 the window is 62.68 to 62.91, again empty. The nearest count, 55/201, exceeds 0.2735 and so rounds to 27.4%.

Missing-data bound: if 55 of the 201 analysed were impaired, the prevalence among all 230 enrolled lies between 55/230 (none of the 29 excluded impaired, about 23.9%) and 84/230 (all 29 impaired, about 36.5%). This is a span of 12.6 percentage points before any sampling error. A simple binomial 95% interval on 55/201 is roughly 21% to 34% (approximate, ignoring the cohort's sampling design).

Source locator: Results section of the abstract (analysed n, exclusions, refractive percentages, prevalence). Scope limit: this is a rounding and denominator inconsistency of about 0.1 percentage point plus an unreported-count problem. It does not show the prevalence estimate is materially wrong, and the true count and cut-off may be in the full text, which was not supplied.

## Proposed acceptance rule

Accept the prevalence only with an explicit numerator and denominator that reproduce the stated percentage under a declared rounding rule, plus the acuity cut-off used. Any use as a baseline must carry the missing-data bounds on the enrolled cohort (55/230 to 84/230 if the count is 55) and an interval estimate. A comparison that falls inside those bounds should not be scored as a difference.

## Exact checks

- `75+69+57 = 201`
- `230-29 = 201`
- `55*10000-201*2735 = 265`
- `54*10000-201*2725 = -7725`
- `55+29 = 84`
- `84/230 = 42/115`
- `55/230 = 11/46`

[Publication](https://doi.org/10.7860/jcdr/2020/42998.13441)

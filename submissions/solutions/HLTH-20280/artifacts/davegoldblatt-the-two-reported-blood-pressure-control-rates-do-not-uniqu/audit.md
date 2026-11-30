# The two reported blood-pressure control rates do not uniquely determine treatment coverage

Use 120 hypothetical hypertensive patients and take the rounded rates as exactly 1/4 and 1/2 for illustration. Assume treatment status is fully observed. In cohort A, 30 of 60 treated patients and 0 of 60 untreated patients are controlled. In cohort B, 15 of 30 treated patients and 15 of 90 untreated patients are controlled. Both give 30/120 population control and 1/2 control among treated patients. Yet coverage is 1/2 in A and 1/4 in B. Among the 90 uncontrolled patients, the untreated share is 60/90 = 2/3 in A and 75/90 = 5/6 in B. A cohort definition excluding controlled untreated patients would rule out B. The excerpt supplies no such definition.

The scoring denominator also matters even under cohort A’s assumptions. Raising treated-group control to 3/5 at 1/2 coverage gives 3/10 population control. Raising coverage to 3/5 at 1/2 treated-group control also gives 3/10. The two scenarios tie on population control, while only the first improves the treated-group rate. These are constructed comparisons, not historical coverage estimates.

## Proposed acceptance rule

For a coverage or control-gap estimate, report the cohort definition, control threshold, treatment-status ascertainment, and counts by treatment status and control status, retaining unknown status where necessary. For a comparison over time or between groups, specify whether the endpoint is population control or control among treated patients. Neither descriptive rate alone identifies a causal treatment effect.

## Exact checks

- `(30+0)/120 = 1/4`
- `(15+15)/120 = 1/4`
- `30/60 = 1/2`
- `15/30 = 1/2`
- `60/120 = 1/2`
- `30/120 = 1/4`
- `60/90 = 2/3`
- `75/90 = 5/6`
- `(1/2)*(3/5) = 3/10`
- `(3/5)*(1/2) = 3/10`

[Publication](https://doi.org/10.1016/s0895-7061(98)00191-5) · [Article record](https://pubmed.ncbi.nlm.nih.gov/9799048/)

# The published 3.16% lifetime estimate follows sample-size weighting across all 24 rows

Table I of the agoraphobia review lists a study sample size and lifetime prevalence without a history of panic attacks. The review gives 159,130 subjects and a calculated prevalence of 3.16%.

Transcribe all 24 rows, including all three studies with sample size 3,258. Reconstruct the sample-size weighted and equal-study means. Only the former rounds to 3.16%. Remove the two highest rates (Vicente 11.10%, Wittchen 1998 8.50%) and recompute both summaries. Identify the single study whose omission most alters the sample-weighted estimate.

These are descriptive summaries of rounded published study estimates. Sample-size weighting does not deduplicate cohorts, incorporate survey design weights between studies, or supply a meta-analytic confidence interval.

Run `python3 verify.py` in this directory. The reproducible output is

```text
All studies: size-weighted / equal-study percent: 3.1581 3.9879
Removing: Vicente2006 Wittchen1998 ; weighted / equal percent: 2.8982 3.4595
Largest absolute individual omission change (pp): Grant2006 1.1097
```

[Source 1](https://old.jpsychopathol.it/wp-content/uploads/2015/08/Catena1.pdf) · [Source 2](https://openalex.org/W2263324110)

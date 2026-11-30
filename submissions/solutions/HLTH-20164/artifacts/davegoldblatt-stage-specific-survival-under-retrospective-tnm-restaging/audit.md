# Stage-specific survival under retrospective TNM restaging passes even when depth of invasion is non-prognostic

Constructed cohort A (informative parameter): old stage I has 100 patients, 80 shallow-invasion with 90% survival and 20 deep-invasion with 60%; old stage II has 100 patients with 50%. Old stage survivals are 84% and 50%. Restaging moves the 20 deep cases to stage II: new stage I is 72/80 = 90%, new stage II is 62/120 = 51.7%. Both stage-specific figures rise although no patient's outcome changed (134 survivors of 200 either way). The adjacent-stage gap widens from 34 to 38.3 points.

Constructed cohort B (uninformative parameter): same sizes, but the 20 migrated cases have the same 90% survival as the rest of stage I. Old stage survivals are 90% and 50%; after restaging they are 90% and 68/120 = 56.7%. The 'no stage worse, at least one better' rule still passes, yet the gap shrinks from 40 to 33.3 points, meaning stratification got worse. The per-stage metric accepts both A and B; the gap metric accepts A and rejects B.

Source locator: the biomarker section's paragraph on the latest TNM edition, the two systematic reviews (10 and 13 studies) and the caveat about retrospective restaging. Scope limit: the cohorts are constructed. The demonstration does not estimate how much of the published improvement is migration; it shows only that per-stage survival comparisons cannot distinguish the two cases.

## Proposed acceptance rule

For any claim that a staging revision improves stratification, require all of the following on the same patients: (1) an invariance check that overall cohort survival is identical under both editions; (2) a discrimination measure computed under both editions (adjacent-stage survival gap, or a concordance statistic); (3) acceptance only if discrimination increases. Per-stage survival gains alone are not acceptable evidence. Report how many cases were excluded because depth of invasion or extranodal extension was unavailable.

## Exact checks

- `80*9/10+20*6/10 = 84`
- `(12+50)/120 = 31/60`
- `9/10-31/60 = 23/60`
- `84/100-50/100 = 17/50`
- `(18+50)/120 = 17/30`
- `9/10-17/30 = 1/3`
- `72+12+50 = 134`
- `72+18+50 = 140`

[Publication](https://doi.org/10.3389/froh.2026.1875636) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC13284046/)

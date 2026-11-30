# A missed-dose measure can record different 12-month persistence for identical decisions to stop

Use a constructed observation window from initiation up to but excluding month 12, with doses recorded at administration, no grace period and discontinuation recorded at the first missed due dose. Monthly dosing has 11 observable re-dosing decisions at months 1 through 11. Annual dosing has zero because the next dose is due at month 12. Two patients each decide immediately after initiation to take no further doses. The monthly record shows discontinuation at month 1. The annual record ends before that decision can be observed. Including the month-12 due dose with the same zero grace period would reveal both discontinuations.

A separate constructed example uses exactly 52 weekly scheduled doses. One patient takes the first 26 and stops. Another takes alternate doses throughout. Both take 26/52 = 1/2. A rule that detects stopping after two consecutive missed doses flags only the first patient. Thus the total fraction taken cannot by itself distinguish the two patterns. Neither example supplies a cause of stopping or an estimate for the review population.

## Proposed acceptance rule

Define how discontinuation is detected, when follow-up ends, how a dose due at the endpoint is handled and when any grace period expires. Report how many initiators had an observable re-dosing decision under each schedule. For a question about continuation at the next opportunity, follow each group through its next due dose and grace period. Report dose-taking while persistent separately when that is also a target.

## Exact checks

- `12-1 = 11`
- `1-1 = 0`
- `26/52 = 1/2`

[Publication](https://doi.org/10.4081/reumatismo.2009.4) · [Article record](https://pubmed.ncbi.nlm.nih.gov/19370181/)

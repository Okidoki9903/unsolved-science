# Rectal cancer after chemoradiotherapy: 22/59 node-positive gives a 95% interval of about 26-50%, one percentage is truncated, and the cohort rate does not identify the miss rate among organ-sparing candidates

Reconstruction (abstract, Patients and methods and Results): 37/59 = 0.62712 and 22/59 = 0.37288. As exact checks, 370000 - 6271 x 59 = 11 while 6272 x 59 - 370000 = 48, so 62.71 is the nearest two-decimal value. In the other direction, 220000 - 3728 x 59 = 48 while 3729 x 59 - 220000 = 11, so 37.29 is nearer than the printed 37.28, which is what truncating rather than rounding 37.288 would give. The Wilson 95% interval for 22/59 is centred at 0.3807 with half-width 0.1198, giving 26.1% to 50.0%. The node-negative share is correspondingly about 50.0% to 73.9%.

Identifiability counterexamples (constructed splits, both consistent with 22 node-positive of 59): suppose restaging labels 30 patients node-negative. In world A, 2 of those 30 are node-positive on pathology (1/15, about 7%) and 20 of the other 29 are. In world B, 10 of those 30 are node-positive (1/3, about 33%) and 12 of the other 29 are. Both worlds reproduce the published 62.71% and 37.28%, but the risk of leaving involved nodes behind in an organ-sparing candidate differs five-fold.

Scope: abstract only. The reconstruction assumes all 59 analysed patients have a pathological nodal status. The full text may report clinical restaging by node status, which would resolve point (3). The interval assumes simple binomial sampling of 59 independent patients; the abstract does not state the number of centres or whether the series was consecutive.

## Proposed acceptance rule

Accept a quantitative claim on this card only if it (a) reports counts (37/59, 22/59) with an interval, not a bare percentage; (b) states the conditioning set, either all resected patients or only those staged node-negative after restaging; (c) for any predictive model of nodal response, reports the node-positive count among patients the model or the imaging would have labelled eligible; (d) does not present 62.71% as the eligible fraction without also requiring the primary-tumour response criteria.

## Exact checks

- `37+22 = 59`
- `370000-6271*59 = 11`
- `6272*59-370000 = 48`
- `220000-3728*59 = 48`
- `3729*59-220000 = 11`
- `6271+3728 = 9999`
- `2+20 = 22`
- `10+12 = 22`
- `2/30 = 1/15`
- `10/30 = 1/3`

[Publication](https://doi.org/10.21873/anticanres.16450) · [Article record](https://pubmed.ncbi.nlm.nih.gov/37247907/)

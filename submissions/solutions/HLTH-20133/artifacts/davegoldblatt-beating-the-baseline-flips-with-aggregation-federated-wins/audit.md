# 'Beating the baseline' flips with aggregation: federated wins pooled (88% vs 87%), loses site-averaged (80% vs 83%)

Constructed counterexample. Site A contributes 900 test cases and site B contributes 100. The federated model is correct on 90% at A and 70% at B. The centrally trained comparator is correct on 88% at A and 78% at B. Case-pooled accuracy is (810+70)/1000 = 22/25 = 88% for federated and (792+78)/1000 = 87% for central, so federated wins. Site-averaged accuracy is (90%+70%)/2 = 80% for federated and (88%+78%)/2 = 83% for central, so central wins. The same predictions give opposite acceptance decisions.

The second realizable reading is at the subgroup level. Site B's accuracy falls from 78% to 70% under the model that wins on pooled accuracy. A card that scores only the pooled number would certify this as an improvement, which conflicts with the source's own call for subgroup monitoring during deployment.

Source locator: the data-sharing and federated-learning passage and the data-trustworthiness passage of the supplied text. Scope limit: the numbers are constructed and say nothing about any actual federated study. The point is that the source's "as accurate as" comparison and the card's "beating" criterion are undefined until aggregation and a subgroup floor are fixed.

## Proposed acceptance rule

Before scoring, declare the primary aggregation (case-pooled or site/subgroup-averaged) and an equivalence or superiority margin. Require a per-site and per-subgroup table with counts. Accept "beats baseline" only if the candidate wins under the declared primary aggregation and its worst-site or worst-subgroup performance is not below the baseline's by more than the declared margin. Report the non-primary aggregation as well.

## Exact checks

- `(900*9/10+100*7/10)/1000 = 22/25`
- `(900*88/100+100*78/100)/1000 = 87/100`
- `(9/10+7/10)/2 = 4/5`
- `(88/100+78/100)/2 = 83/100`

[Publication](https://doi.org/10.3389/fmede.2022.1112763)

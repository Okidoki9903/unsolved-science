# 'Beating the public baseline' is unidentifiable because the cited trials use different comparators and different landmark times

Two constructed submissions, both literally compliant with the card. Submission A takes the ipilimumab arm as baseline and reports an absolute RFS difference of 52.4 - 24.1 = 28.3 points at 4 years. Submission B takes a placebo arm as baseline and reports 59.8 - 41.4 = 18.4 points at 3.5 years. The 9.9-point gap between them is not attributable to the agents: the comparators differ (active drug versus placebo), the populations differ (IIIB-C plus resected IV versus IIIA-B-C) and the landmarks differ. Ranking by absolute difference puts A's agent first (28.3 > 18.4); ranking by experimental-arm RFS puts B's first (59.8 > 52.4). Neither ranking is a valid cross-trial comparison, and the card as written accepts both. The third trial (58 - 39 = 19 points at 3 years, BRAF-targeted therapy versus placebo) adds a third non-interchangeable baseline.

The active-comparator baseline also fails an internal check. The text says ipilimumab itself improved RFS over placebo, yet its printed 4-year RFS (24.1%) sits 17.3 points below the placebo arm at 3.5 years (41.4%). Differences in stage mix and landmark could contribute, so this alone is not decisive. More directly, treating the hazard ratio as a constant exponent (experimental survival = control survival raised to the HR), 0.241^0.71 is about 0.36, against a printed 0.524, a gap of about 16 points. Equivalently, the printed pair implies a ratio near 0.45, not 0.71. The same approximation gives 0.414^0.59 = about 0.59 for the pembrolizumab trial (printed 0.598) and 0.39^0.47 = about 0.64 for the targeted-therapy trial (printed 0.58). The approximation is rough, since a hazard ratio summarises the whole follow-up and hazards need not be proportional. It shows that the 52.4 / 24.1 / 0.71 triple needs verification against the trial report; it does not show which number is wrong. A baseline built on 24.1% is therefore doubly unsafe.

Significance rule: the review records an overall-survival comparison with p=0.0006 against a prespecified target of p=0.000019, about 32 times the boundary. Scored at nominal 0.05 it is accepted; scored at the trial's own boundary it is not met. The same text reports another OS comparison as 78% versus 77%, HR 0.87, p=0.315, and calls it underpowered because fewer events than expected occurred, so that null result is not evidence of equivalence either.

Source locator: the paragraph summarising the adjuvant anti-PD-1 trials, the paragraph on dabrafenib plus trametinib, and the paragraph on the absence of a demonstrated survival benefit. Scope limit: an identifiability and scoring finding about the card's acceptance rule and the review's printed figures. It makes no claim about which adjuvant strategy is preferable and offers no treatment guidance.

## Proposed acceptance rule

Require every submission to declare its baseline as a tuple (trial, comparator arm, stage population, outcome definition, landmark time) and to score only against the control arm of that same trial. Reject cross-trial baseline substitution and cross-trial ranking of experimental arms. Require a landmark pair to be verified against the trial's primary report before use whenever it is inconsistent with the hazard ratio printed beside it. Score any claimed effect on an endpoint against the prespecified significance boundary recorded for that trial, not a nominal 0.05: a nominal p below 0.05 that misses the prespecified boundary is scored as not met, and a non-significant result flagged as underpowered is scored as inconclusive, not as equivalence.

## Exact checks

- `524/10-241/10 = 283/10`
- `598/10-414/10 = 184/10`
- `283/10-184/10 = 99/10`
- `58-39 = 19`
- `414/10-241/10 = 173/10`
- `(6/10000)/(19/1000000) = 600/19`

[Publication](https://doi.org/10.5826/dpc.11s1a165s) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC8366307/)

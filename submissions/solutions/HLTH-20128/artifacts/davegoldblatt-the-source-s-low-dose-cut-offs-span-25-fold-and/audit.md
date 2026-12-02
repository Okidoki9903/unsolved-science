# The source's 'low dose' cut-offs span 25-fold and mix dose with dose-rate: the same exposure is low or not low depending on the definition

Range: for low-LET radiation such as X or gamma rays delivered uniformly to the whole body, 1 Gy corresponds to 1 Sv (a standard weighting assumption, not stated in the article), so the listed cut-offs run from 20 mSv to 500 mSv, a ratio of 500/20 = 25. Constructed exposure 1 (illustrative): a 150 mSv cumulative exposure is 'low' under the 200 mSv and 0.5 Gy conventions and 'not low' under the 100 mSv and 20 to 40 mSv conventions. The same study is included in or excluded from a low-dose evidence set depending on a choice the card leaves open.

Dose versus dose-rate, using the figure as printed: at the suggested low dose-rate of 0.1 Gy/min, cumulative dose reaches 0.5 Gy after (1/2)/(1/10) = 5 minutes, 0.1 Gy after 1 minute, and 0.02 Gy after 12 seconds. Constructed exposure 2: 0.05 Gy/min for 20 minutes delivers 1 Gy. It is 'low' under the dose-rate rule, which the source says applies regardless of total dose, yet it exceeds every cumulative cut-off listed, by a factor of 2 over the largest. The dose-rate rule and the cumulative rules are therefore not interchangeable definitions of one class.

Caveat on the printed dose-rate (general knowledge, not verifiable from the excerpt, and the audit did not check the article's cited reference): the widely cited UNSCEAR convention that pairs 20 to 40 and 200 as low-dose values gives the low dose-rate as 0.1 mGy/min, a thousand times lower than the 0.1 Gy/min printed in the article. If that is the intended value, 0.5 Gy is reached after (1/2)/(1/10000) = 5000 minutes, about 3.5 days, instead of 5 minutes. The classification point does not depend on which value is right: a rate-only rule puts no bound on cumulative dose, so for any rate ceiling a long enough exposure exceeds every cumulative cut-off.

Locator: the introduction paragraph on the non-rigid borderline between high, moderate and low doses. Scope: this is a classification-consistency audit of the definitions as the article reports them. It makes no claim about health effects at any dose, and the Gy-to-Sv equivalence is limited to uniform whole-body low-LET exposure.

## Proposed acceptance rule

Require every low-dose claim to state, before analysis, (a) radiation type and the quantity used (absorbed dose in Gy, effective/equivalent dose in Sv, radiant exposure, or SAR), (b) the numeric cut-off and which listed convention it follows, and (c) both cumulative dose and dose-rate for each exposure. Classify an exposure as low only if it satisfies the declared cumulative cut-off. Report dose-rate class as a separate field, never as a substitute. Results must include a sensitivity table across the listed cut-offs (20, 40, 100, 200 mSv, 0.5 Gy).

## Exact checks

- `500/20 = 25`
- `(1/2)/(1/10) = 5`
- `(1/10)/(1/10) = 1`
- `(1/50)/(1/10)*60 = 12`
- `(1/20)*20 = 1`
- `1/(1/2) = 2`
- `(1/2)/(1/10000) = 5000`

[Publication](https://doi.org/10.3389/fpubh.2014.00050) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC4033232/)

# Can the pigeon that flew in front last time predict who turns first?

Front position on six earlier releases predicted the ordering of measured turns on two later flights with a score of **51.25%**, against 50% for an exchangeable ordering. The 95% interval from resampling eight entire flocks was **41.77–60.52%**. The pigeons often turned together. The median peak turn correlation was **0.831**, and 76 of 105 pair observations had no resolved lead at the native 0.2-second spacing. [Original experiment](https://doi.org/10.1098/rsbl.2016.0544) · [Original public GPS records](https://doi.org/10.5061/dryad.508j2)

![Forecasts for each outcome and counts of resolved and unresolved turn delays by flock](results/flight-forecasts.png)

## How much can the records discriminate?

The primary score assigns half credit when a pair's turn delay has a zero or directionally ambiguous peak. One flock counts as one unit, with equal weights for its two test flights and equal weights within each flight. The unresolved observations account for 74.58% of the total weight. Even a ranking selected *after seeing all the test turns* can therefore score at most **62.71%**. Enumerating every possible fixed ranking within each flock shows that this upper bound is attained. If every unresolved pair instead had an unobserved binary order, assigning those orders arbitrarily permits **13.96–88.54%** accuracy for the earlier ranks. That range describes missing timing information. It is separate from the bootstrap interval for the measured score.

Of the 29 pairs with a resolved turn order, the earlier rank got 17 right. Those pairs came from eight test flights in just five of the eight flocks. Equal weighting among the represented flights and flocks gives 59.29%. Selecting this subset removes all pairs from the three flocks without a resolvable delay. The earlier geometry also predicted which bird would occupy the front position on the held-out flights with a score of 51.98%. Both spatial stability and the measurement of timing limit this particular forecasting rule.

| Held-out outcome at 50 m | Eligible pair observations | Zero or directionally tied | Equal-flock score | 95% whole-flock interval | Exact one-sided identity-permutation probability |
| --- | ---: | ---: | ---: | ---: | ---: |
| Signed turn delay, prespecified | 105 | 76 | 51.25% | 41.77–60.52% | 0.367 |
| Unit-heading alignment delay, exploratory | 105 | 74 | 55.68% | 45.31–66.46% | 0.082 |
| Which bird spends more time in front, exploratory | 105 | 0 | 51.98% | 39.48–65.42% | 0.400 |

The heading calculation uses the same intervals, distance threshold and time grid as the turn calculation. It chooses the lag that maximizes the mean dot product of two unit headings. The median peak alignment is 0.995 and its median improvement over zero lag is zero. Only 23 pairs give nonzero delays for both signals. Of those, 22 agree on their direction. The primary turn score is 51.15% at 25 m (101 pairs) and 51.15% at 100 m (106 pairs). Using signed changes in the logger's own compass course gives 52.29% at 50 m.

## Original experiment and forecast

Watts, Nagy, Burt de Perera and Biro released eight flocks of five homing pigeons repeatedly from Bladon, England. Their study examined how a clock shift changed the influence of pigeons carrying unreliable navigational information. In the baseline portion, they also reported a relationship between spatial position and directional delays, using overlapping flights and a different estimator. This reanalysis uses the eight baseline releases before any clock shift. It estimates a geometric rank on releases 1–6 and evaluates it on releases 7–8. The comparison asks whether the earlier rank transfers across separate flights. [Article](https://pmc.ncbi.nlm.nih.gov/articles/PMC5046934/) · [Authors' supplementary methods](https://doi.org/10.6084/m9.figshare.3811116.v1)

The archive contains 309 GPS files from these releases, with 6,311,368 records. A release-to-home leg could be reconstructed in 302 files. All 77 available test tracks were usable. Paired geometry could be calculated for 128 of the test-flight pairings at 50 m, 125 had enough continuous data for a turn lag, and 105 had eligible earlier geometry ranks for both birds. These are repeated observations from 16 flights, not 105 independent flocks. The analysis uses continuous fixed readings, preserves missingness, and restricts locations, speeds and pair distances as specified in the protocol. Training ranks require at least two eligible partners on each of three qualifying flights. For each bird, front-position fractions are averaged first over partners and then over flights. [Archived data and authors' file documentation](https://zenodo.org/records/4943714)

Heading comes from the centered 0.8-second position difference. A turn is the signed change between two such headings 0.8 seconds apart. Pearson correlations of turns are evaluated over 11 displacements from −1.0 to +1.0 seconds. Each displacement uses an identical set of at least 100 central times. Averaging the correlations anchored on each bird makes the sign convention symmetric under swapping the birds. The sampling interval, smoothing and possible GPS errors all matter for subsecond events. A peak lag cannot distinguish a direct response to a neighbor from common navigation cues. Homing flights in this cohort cannot establish timing in other species or predator encounters. The spatial and heading comparisons and the sharp score limits were added after examining the primary results. The original chronological protocol is included.

## Reproduction and checks

The scripts require Python 3.13. The CC0 source archive is 272,270,105 bytes. Its publisher's MD5 is `ab0950ffebd924950632f727cd487c27`, and the extraction script checks SHA-256 before reading any tracks. Every analytical output below can be regenerated from this public download.

```sh
python -m pip install -r requirements.txt
curl -fL 'https://zenodo.org/api/records/4943714/files/Data.zip/content' -o Watts2016.zip
python flights.py Watts2016.zip rerun
python score.py rerun
python diagnostics.py Watts2016.zip rerun
python check.py Watts2016.zip rerun
python figure.py rerun
```

An independent parser rebuilt the timestamps, unit directions, geometric positions and signed turns from the original 77 test files. It checked all 128 geometry estimates, 125 turn lag/peak estimates and the 105 exploratory heading delays. A separate calculation reconstructed early ranks from the training pair table. Exact convolution of the within-flock permutations covered **68,797,071,360,000** joint identity assignments. It reproduced the prespecified Monte Carlo test within sampling error. Each bird keeps the same permuted identity on both later flights. These calculations condition on this cohort and the exchangeability assumption.

Existing catalog work on static starling flock size and on shared-cue ambiguity addresses different measurements. [Starling scaling audit](https://github.com/Okidoki9903/unsolved-science/pull/3613) · [Shared-cue audit](https://github.com/Okidoki9903/unsolved-science/pull/3497)

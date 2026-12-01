# HLTH-0001.M2 · How much serial dependence changes the false-alert conclusion

With the archived alert rule and dates held fixed, **one week of unrestricted dependence is enough to keep the 95% upper bound above 5% in both countries**. The sharp upper bounds in that model are **5.60% in Germany** and **6.88% in the mixed-era U.S. sample**. The latter combines two reporting feeds and assumes a common false-alert probability across them. This analysis uses the same 95 German and 79 U.S. scored negative weeks with zero false alerts. [Archived study and rule](https://github.com/Okidoki9903/unsolved-science/pull/2729)

## Worst-case dependence over nearby calendar weeks

Assume each scored negative week has a common marginal false-alert probability \(p\), and sets of outcomes are independent whenever every pair across the sets is more than \(m\) calendar weeks apart. The joint law may otherwise vary over time. Treat the observed dates as fixed. For the mixed-era U.S. sensitivity, the three distinct windows are modeled as independent segments with the same \(p\).

Starting with the earliest available date, take that date and skip dates at most \(m\) weeks after it. Repeat with the next remaining date. The \(K\) selected outcomes must be jointly independent, so the probability of zero events among all observed weeks is at most \((1-p)^K\). This is sharp. The same procedure partitions the dates into \(K\) clusters, each spanning at most \(m\) weeks. Assign one independent Bernoulli\((p)\) variable to each cluster and make all observations in that cluster equal to it. No two sets required to be independent can then share a variable, and the probability of zero events attains the bound. Thus the largest null probability is known exactly, and the zero-event one-sided 95% upper bound is \(1-0.05^{1/K}\).

| Scope | Zero-event independent-weeks bound | Sharp bound with one week of dependence | Sharp bound with four weeks of dependence |
|---|---:|---:|---:|
| Germany, contemporary | 5.70% | 10.15% (28 dates) | 22.09% (12 dates) |
| Germany, widest window | 3.10% | 5.60% (52 dates) | 12.73% (22 dates) |
| U.S. NHSN, contemporary | 5.50% | 10.15% (28 dates) | 22.09% (12 dates) |
| U.S., mixed eras | 3.72% | 6.88% (42 dates) | 15.33% (18 dates) |

With zero events, a bound below 5% requires at least **59** independent dates under this model. The result handles actual calendar spacing between scored weeks. It concerns a common marginal risk on the scored dates, which can differ from risk on all weeks when label availability, abstention, or data cadence is informative.

## First-order Markov sensitivity

For a different dependence family, let the stationary binary process have marginal risk \(p\) and lag-one correlation \(\rho\ge0\). After observing a zero, the probability of another zero \(d\) transitions later is \(1-p(1-\rho^d)\). Multiply these factors and the initial \(1-p\) for each segment, then invert the resulting zero-event probability at 0.05. Using consecutive scored negatives as the transitions avoids assuming that skipped calendar weeks supply information about decorrelation. The calendar-time sensitivity uses the actual gaps and additionally assumes that gaps can be treated as fixed observation times in the same stationary process. [Two-state Markov model](https://arxiv.org/abs/1102.3613)

| Scope | Upper bound at scored-week \(\rho=0.25\) | At \(\rho=0.50\) | Correlation where bound reaches 5% |
|---|---:|---:|---:|
| Germany, contemporary | 7.56% | 11.18% | Above 5% already at zero |
| Germany, widest window | 4.12% | 6.14% | 0.383 |
| U.S. NHSN, contemporary | 7.28% | 10.78% | Above 5% already at zero |
| U.S., mixed eras | 4.90% | 7.17% | 0.266 |

The calendar-time cutoffs are 0.421 for the widest German window and 0.288 for the U.S. mixed-era sample. The zero-event records give no independent estimate of the false-alert autocorrelation. These conditional sensitivities therefore leave the country-by-country 5% target unestablished. The alert rule and observed outcomes are the same as the archived study.

## Reproduce

Run `python markov_sensitivity.py weekly_alerts.csv replay.json` with the Python standard library. The program checks the Markov formula against direct transition multiplication and validates the spacing calculation against exhaustive subset enumeration on small schedules.

# HLTH-0001.M2 · Held-out alert assessment with serial dependence

The unchanged release-aware rule produced **0 false alerts on 29 scored negative weeks** in 41 additional held-out country-weeks. On the widest held-out windows it produced **0/95 false alerts in Germany** and **0/79 in the United States**. The latter combines two U.S. reporting feeds from different eras.

The one-sided 95% upper bounds using groups of four scored negative weeks were **12.2% for Germany** and **15.3% for the mixed-era U.S.** The contemporary cohorts give **22.1%** and **20.6%**, respectively. The study therefore does not establish a false-alert rate below 5% in either country when weeks can be dependent within groups. Even groups of two weeks leave both wide-scope bounds above 5%.

## New held-out weeks

The rule was fixed before scoring. It evaluates new reports on days 3 through 17, compares current growth to the previous three weeks observed at that origin, and subtracts an allowance for recent growth overestimation. It alerts if the adjusted growth reaches 20%. The target compares the four day-39 totals. Only genuine vintages dated at or before the cutoff can enter the alert or its calibration. The German outcome uses case notification dates, while both U.S. feeds use admission dates. [German RKI releases](https://github.com/robert-koch-institut/COVID-19-Hospitalisierungen_in_Deutschland) · [Contemporary U.S. NHSN archive](https://cmu-delphi.github.io/delphi-epidata/api/v5-signals/nhsn.html) · [Legacy U.S. HHS archive](https://cmu-delphi.github.io/delphi-epidata/api/covidcast-signals/hhs.html)

| Country and additional test | Scheduled | Known labels | Scored | False alerts | New episodes detected |
|---|---:|---:|---:|---:|---:|
| Germany, October 3–17, 2026 | 3 | 3 | 3 | 0/0 | 0/0 |
| U.S. NHSN, October 3–17, 2026 | 3 | 3 | 3 | 0/3 | 0/0 |
| U.S. HHS, April 3–September 25, 2021 | 26 | 26 | 26 | 0/19 | 1/1 |
| U.S. HHS, March 2–April 27, 2024 | 9 | 8 | 7 | 0/7 | 0/0 |

All three new German weeks belonged to a surge that began in August. The rule alerted on each, so those weeks extend the recall check and add no negatives. The 2021 U.S. surge was detected seven days after its first positive Saturday, matching both controls. In the 2024 HHS window one known negative week could not be scored and April 27 lacked a day-39 label. The contemporary U.S. period retains five missing labels and two additional abstentions. October 17 was the last Saturday mature by the November 30 archive cutoff.

Across the widest scopes, the rule detected all **12/12** labeled German episodes and all **4/4** U.S. episodes. That is episode recall among labeled weeks. The U.S. weeks without labels leave potential surges unmeasured.

## Country-level false-alert bounds

| Scope | Observed false alerts | Independent-week 95% upper | 2-week groups | 4-week groups | 8-week groups | 4-week groups with spacing |
|---|---:|---:|---:|---:|---:|---:|
| Germany, contemporary | 0/51 | 5.7% | 11.3% | **22.1% (12 groups)** | 39.3% | 31.2% |
| Germany, all 2024–26 | 0/95 | 3.1% | 6.2% | **12.2% (23 groups)** | 23.8% | 18.1% |
| U.S. NHSN, contemporary | 0/53 | 5.5% | 10.9% | **20.6% (13 groups)** | 39.3% | 31.2% |
| U.S., legacy HHS and contemporary NHSN | 0/79 | 3.7% | 7.6% | **15.3% (18 groups)** | 31.2% | 22.1% |

The contemporary period is April 5, 2025 through October 17, 2026. The wide German scope begins March 2, 2024. The wide U.S. scope adds the two HHS windows in the first table. Each scope uses a single country. The U.S. legacy periods provide a sensitivity across reporting regimes and cannot tighten the NHSN-only estimate.

I kept scored negative weeks in chronological order. Each full group has the same number of scored negatives, and a group is flagged if any of its weeks has a false alert. Groups never cross reporting feeds or distinct evaluation periods. Positive weeks and abstentions can leave calendar gaps between scored negative weeks. The four-week analysis used 92 of 95 German negatives and 72 of 79 U.S. mixed-era negatives. The descriptive weekly rates retain all negatives. The spaced sensitivity requires at least 28 days from the last scored date of one group to the first scored date of the next.

Within a group the four outcomes can be arbitrarily dependent. The group event probability upper-bounds the average weekly probability in that group. I inverted a Chernoff lower tail for the mean of independent group indicators, allowing their event probabilities to differ. For B groups with zero events, the one-sided upper bound is `1 - 0.05^(1/B)`. Dependence across groups and selection of scorable weeks remain limitations. Under a 5% weekly rate with perfectly correlated outcomes within groups, there would still be a **30.7%** chance of observing zero flags in 23 independent groups and a **39.7%** chance in 18. This explains why the observed zeros cannot rule out 5% in this dependence model. [Hoeffding’s bounded-sum inequalities](https://doi.org/10.1080/01621459.1963.10500830)

## Reproducibility and interpretation

The attached bundle recreates the added vintages and scores offline. It preserves all 639 previously published weekly method rows. Three independent legacy HHS queries and two recent NHSN snapshots matched the reconstructed counts and issue dates. I replayed selected origins from cutoff-truncated inputs and checked that all calibration outcomes for the 3,580 scored release rows had matured by the scoring day.

This is an empirical audit of the country-level false-alert criterion. The public site verifier evaluates a six-week WIS fixture and does not validate these archives, alert outcomes, or uncertainty estimates. Other contributions have documented separate issues with the fixture, lack of causal inputs, and detection power. An additional audit found that the dev verifier verdict varies across simulated input triangles for a fixed model and assessed detection on simulated outbreaks. This contribution estimates uncertainty from serial dependence in false-alert outcomes on archived reporting vintages. [Public verifier](https://github.com/Okidoki9903/unsolved-science/blob/main/verifiers/hlth-0001-nowcasting/verify.py) · [Input-triangle audit](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/HLTH-0001/anthoctz-spec-audit-dev-verdict-is-input-draw.json) · [Previous detection-power audit](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/HLTH-0001/ihatesas-m2-detection-power.json)

## Follow-up calendar-week sensitivity

Using the same held-out weeks, a sharp worst-case model allowing dependence between adjacent calendar weeks yields one-sided 95% upper bounds of **5.60% in Germany** and **6.88% in the mixed-era U.S. sample**. The U.S. calculation assumes a common false-alert probability across its reporting eras. The linked follow-up also gives the one- through four-week sensitivities and the exact zero-event argument. [Follow-up report](HLTH-0001-M2-dependence-sensitivity.md) · [Reproduction bundle](HLTH-0001-M2-dependence-sensitivity.zip)

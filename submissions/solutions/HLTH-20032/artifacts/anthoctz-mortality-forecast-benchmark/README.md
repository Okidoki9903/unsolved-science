# HLTH-20032: female cancer mortality forecasting benchmark (proposed milestone)

A machine-checkable sub-problem of HLTH-20032, on real data. It is not a solution to the global burden of
women's cancers. A pass means forecasting skill, not lives saved.

**Task.** Forecast the age-standardised death rate (per 100,000 women, WHO World Standard Population) for
breast (C50), cervix (C53), uterus (C54-C55) and ovary (C56) cancer, by country, 1 to 5 years ahead, as
7 quantiles. Why it matters for HLTH-20032: programme evaluations (screening, HPV vaccination, treatment
access) need a counterfactual "what mortality would have been", and resource planning needs calibrated
projections. The merged HLTH-20032-B1 criteria are point thresholds; a calibrated forecast with intervals
is the baseline against which a claimed fall can be tested.

**Data.** WHO Mortality Database raw ICD-10 files (`morticd10_part1..6.zip`, `mort_pop.zip`,
`mort_country_codes.zip`, cdn.who.int, downloaded 2026-11-30), national level, women only; female
population by 5-year age group from the World Bank API (`SP.POP.xxxx.FE`, UN WPP based) for every country
with a World Bank code, WHO population otherwise (never mixed within a country).
Snapshot: `who_female_cancer_asr.csv`, 10,383 rows, 537 country-site series, 135 countries,
sha256 `023e2875...7b2` (CRLF normalised to LF), rebuilt byte for byte by `build_snapshot.py`.

| WHO input | sha256 |
|---|---|
| morticd10_part1.zip | 593f4ff0c53ece2ed3008c651322b02101bc810704cd994d3da93b44f59a607b |
| morticd10_part2.zip | 89e84551bbe71c5a5c4d688b4cb5208e515de24ea4d188dad3543fb3e5f4c00e |
| morticd10_part3.zip | af2eb7589b4819265a59f727aad975a2b82ba5c9a208eaa74b59b2c42bb0d248 |
| morticd10_part4.zip | 2de453eb53c4c78276cb7a4f52b7165d056fdd7bb1cee4388c08b84dabffb04d |
| morticd10_part5.zip | 6baa52d694e95b1bc5c97c2905ea29e3502e43cc7e6bee8610e4c10862ac0d6f |
| morticd10_part6.zip | cfbb3374a460c71dfb943bef8556396335f5449eccf655adbb4575c5ee6b7197 |
| mort_pop.zip | 948a71a91c0d877e9b762982f21a12519d54b12cbcb46f6a18eae7f51868952d |
| mort_country_codes.zip | 8c410820356fc572845b5281b36f638e044a565f808c4e72efc8fb69b07df6b2 |
| wb_female_pop.json (World Bank API, 2026-11-30) | bd3f3d11fb9cb9bdf3a622ccfa122b96b4fbf3ff98841c0575c1ebf490830fbb |

Checks done on the snapshot: list-101 codes confirmed from the data (1037-1039 have zero male deaths,
1036 about 1 % male); spot values match published levels (France breast 15.9 in 2020, Japan 10.0 in 2019,
UK 15.6 in 2021, USA 13.4 in 2023, Mexico cervix 14.0 in 1998 to 6.0 in 2022).

**Protocol** (full text at the top of `verify_benchmark.py`): rolling origins, every series truncated at the
origin; DEV origins 2006/2008/2010 for development, TEST origins 2013/2015/2017/2019 for pass/fail; blinded
inputs (random ids, random year offset, random scale per series); WIS on log(rate + 0.05); two baselines
(log random walk, log-linear trend on 10 years); the model is compared with the better one on the same cells;
country-cluster bootstrap CI.

**Result of `model_pooled_damped.py`** (damped log-linear trend, slope shrunk towards the site median,
intervals calibrated by an inner backtest on training data only). Model frozen after DEV tuning (9-point
grid on 2 parameters), sha256 `75f57f2b...bb`, before TEST was run for the first time.

| | cells | relative WIS vs best baseline | 95 % CI | 90 % coverage |
|---|---|---|---|---|
| DEV (2006-2010 origins) | 3,115 | 0.832 | 0.780-0.883 | 0.905 |
| TEST (2013-2019 origins) | 5,484 | **0.876** | 0.837-0.913 | 0.878 |
| Rehearsal: frozen on data <= 2019, scored on 2020-2022 | 796 | 0.906 | 0.870-0.943 | 0.841 |

TEST by site: breast 0.857, cervix 0.860, ovary 0.934, uterus 0.857. Best baseline: log-linear trend
(90 % coverage 0.76, i.e. overconfident); random walk is calibrated (0.90) but less accurate.

**Adversarial checks** (`adversarial/`): non-monotone quantiles rejected; copy of the baseline, rel 1.00, fails;
4x overconfident model, rel 1.13 and coverage 0.33, fails; memoriser that re-identifies series from death counts,
rel 0.04, fails on coverage and the 0.60 plausibility floor; **calibrated memoriser, rel 0.40 and coverage 0.88,
passes every other check and is only stopped by the floor, which a cheat can avoid by aiming at 0.8.**
Public retrospective truth cannot be protected, so `retro` never gives leaderboard credit.

**The real hidden holdout: `prospective_forecasts.json`.** 846 forecast cells (282 series, target years
2023-2027) for country-years absent from the WHO release used here, with both baselines' forecasts frozen
alongside, sha256 `9271709a...1bc` (CRLF normalised). When WHO publishes those years, rebuild the snapshot and run
`python verify_benchmark.py score-prospective prospective_forecasts.json <new_snapshot.csv>`.

**Reproduce** (Python 3.10+, standard library, about 1 min):

```
python verify_benchmark.py retro model_pooled_damped.py           # exit 0 = retro pass
python verify_benchmark.py retro adversarial/overconfident.py     # exit 1
python verify_benchmark.py prospective model_pooled_damped.py --out p.json
python build_snapshot.py <dir with the 8 WHO zips> wb_female_pop.json check.csv   # same sha256
```

**Limitations.** Death-registration completeness and ill-defined causes differ by country and are not
corrected (the target is the WHO-reported rate, consistently over time). Only countries with vital
registration are covered: almost no low-income countries, where the burden in HLTH-20032 is highest
(Africa: Botswana, Cape Verde, Mauritius, Seychelles, South Africa and North African countries in the
snapshot, and only Mauritius in the prospective set). Population
denominators come from UN WPP estimates. ICD-10 years only. The skill margin is modest (about 12 % lower
WIS than the trend baseline on TEST). `verify_benchmark.py` is proposed for `verifiers/hlth-20032-.../`;
it is kept inside this submission because contributors may not edit `verifiers/`.

# Sapling ingrowth on persistently mapped forest boundaries in the northeastern United States

Across 352 remeasured forest inventory plots, living saplings entered the inventory at an estimated 55.0 stems per hectare per year on boundary microplots and 48.6 on fully forested reference subplots. The within-plot difference was +6.36 (95% interval −10.20 to +22.84). At least one recruit appeared more frequently on boundary microplots. The difference was +6.72 percentage points (95% interval +1.85 to +11.70). These two measures distinguish how often a microplot recorded recruitment from how many entrants it recorded across the interval.

## Field question and comparison

BIO-10078 asks which processes determine population density. Here the measured process is live entry into the 1.0 to <5.0 inch diameter sapling class. Harris, Pastore and D’Amato explicitly identified partly forested subplots with fully sampled regeneration microplots as a future research opportunity. Their main analysis excluded those subplots. Morreale and colleagues studied forest edges with trees at least 12.7 cm in diameter. We compare saplings below that threshold using the habitat composition mapped by field crews on two visits. [Regeneration study](https://doi.org/10.1002/eap.70288) · [Archived field processing code, version 2](https://doi.org/10.6084/m9.figshare.29341526.v2) · [Earlier forest-edge study](https://doi.org/10.1038/s41467-021-27373-7)

The source is the USDA Forest Inventory and Analysis DataMart for Connecticut, Maine, Massachusetts, New Hampshire, New York, Rhode Island and Vermont. Sources include 42 files published November 30–December 1, 2026, with exact per-file dates and SHA-256 hashes in `sources.json`. The previous visits of included plots occurred in 2012–2020. The final measurements occurred in 2019–2025. [USDA DataMart](https://research.fs.usda.gov/products/dataandtools/fia-datamart) · [FIADB field definitions, version 9.1](https://research.fs.usda.gov/sites/default/files/2023-11/wo-fiadb_user_guide_p2_9-1_final.pdf)

1. Fix the frame, comparison, outcomes and checks before examining tree counts (`design.txt`). Use the latest accessible annual production visit during the endpoint window with a linked earlier measurement, keyed by state, inventory unit, county and plot number. Require production status 1 or 7, the national design 1, four standard subplot positions, the same physical plot, offset microplots at both visits and a positive recorded remeasurement interval. The sample flow was 8,974 candidate plots, 8,595 with a comparable prior visit, and 352 with both habitat classes matched at both visits.
2. Require the whole 6.8-foot-radius microplot in one accessible, naturally regenerated forest condition at both visits. All three recorded treatment fields must exclude artificial regeneration. A boundary subplot contains this forest and known nonforest land on its enclosing 24-foot-radius subplot. A reference subplot contains only that forest. Exclude water, unmapped fractions, other forest conditions and inaccessible land. The same microplot must meet the same classification on both visits. Nonforest area must be strictly positive at each visit for the primary definition. `extract.py` documents fraction precision.
3. Compare microplots that share a current condition ID **and** a previous condition ID within a given plot. Condition labels can change between visits. Keep genuine zero tallies. On the final visit count live stems with recorded diameter ≥1.0 and <5.0 inches and FIA reconciliation code 1. Expand each entrant by its unadjusted trees-per-acre factor times four subplots times 2.47105 acres/hectare, then divide by the plot remeasurement years. The intervals ranged from 4.1 to 11.4 years (median 6.8). Field crews can also use code 1 for trees entering on newly forested land. The fully forested microplot requirement at both endpoints excludes a mapped conversion at those visits.
4. Average each habitat within each matched condition pair. Average condition differences within a physical plot and give each plot one vote. One plot contributed two matched condition pairs. State-stratified resampling with replacement of whole plots (20,000 replicates, seed 10078) gives percentile intervals. They describe sampling variation among these plots under plot independence within state. The state mix remains fixed. The data do not include distances or an adjustment for spatial dependence between plots.

## Effect sizes

| Matched contrast | Plots | Boundary minus full, recruits/ha/year (95% interval) | Difference recording any recruit, percentage points (95% interval) |
| --- | ---: | ---: | ---: |
| All pairs | 352 | +6.36 (−10.20, +22.84) | +6.72 (+1.85, +11.70) |
| At least 10% nonforest at each visit | 252 | +10.17 (−8.36, +28.36) | +7.94 (+2.31, +13.62) |
| Endpoint 2019–2023 | 255 | +10.26 (−7.02, +27.55) | +6.14 (+0.52, +11.70) |
| Endpoint 2024–2025 | 97 | −3.88 (−42.74, +34.34) | +8.25 (−1.89, +18.56) |

The 384 boundary microplots held 178 recruits (91 positive microplots). The 681 full-forest microplots held 270 (109 positive). The equal-plot fractions recording any recruit were 22.49% and 15.77%. Leaving out one state at a time gave mean rate differences from +3.08 to +10.68 recruits/ha/year (see full precision in `metrics.json`). Boundaries already averaged 251 more living saplings/ha at baseline (95% interval −7 to +514). Mean baseline densities were 1,522 and 1,271 saplings/ha.

The rate interval covers both lower and higher recruitment at mapped boundaries. A higher frequency of microplots recording an entrant does not identify an increase in total recruitment. Only plants alive and tallied at the second visit contribute. Growth past 5 inches and deaths before that visit are unobserved by this response. Full-forest subplots can still be close to an edge. Recruitment can covary with initial density, canopy, seed supply, browsing, land use or disturbance within the same forest condition. The observations identify neither a light effect nor density regulation. The matched-plot average has no regional area weights.

## Reproduce

Run from this directory under Python 3.12 with the two pinned packages in `requirements.txt`.

```sh
python analyze.py --out-dir /tmp/fia-matched
python verify_sql.py
```

The first command regenerates `plots.csv` and `metrics.json` from the frozen 1,065 microplot rows. The second rebuilds membership with SQL window functions and joins, retallies both visits, compares every microplot field and recomputes the signed rate contrast. Its default input, `field-snapshot.zip`, contains original data values projected onto the fields used. It keeps every survey and plot record, habitat metadata for every 2019–2025 candidate and its linked visit, and all tree records on the independently selected matched visits. Its explicit tree-visit roster includes visits with zero trees. It stores no coordinates.

```sh
python extract.py /tmp/fia-zips --fetch --out-dir /tmp/fia-extract
python verify_sql.py /tmp/fia-zips
```

These commands repeat the extraction and check against the 42 complete original ZIPs. DataMart updates its download URLs. The downloader rejects revisions with a different hash. For subsequent DataMart editions, the frozen field snapshot and microplot table reproduce the submitted results offline.

## Prospective test

In an independent panel of previously unexamined physical plots, use the frozen matching rule and score whether each microplot records at least one living sapling entrant. Predict a positive, equal-plot frequency difference between the class mapped as boundary at both visits and the fully forested class. A nonpositive estimate refutes that directional panel prediction. Report its interval, both mean rates, all seven states and all zeroes. Use actual future field visits to test this prediction. The historical association has already been measured.

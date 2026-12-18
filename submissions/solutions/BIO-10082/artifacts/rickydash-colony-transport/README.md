# Where charcoal goes when a Florida harvester ant colony moves

Across 20 relocations of *Pogonomyrmex badius* in north Florida, an average of 90.7% of recorded charcoal trips went toward the new nest, compared with 53.0% of dark-worker traffic. Charcoal traveled in much the same direction as seeds and brood. These data quantify how the colony treats charcoal during a move. They leave the function of the charcoal covering the new nest entrance open. [Original field study](https://doi.org/10.1371/journal.pone.0112981)

## Which comparison changes the interpretation?

Each entry is an equal-colony mean. The difference is the charcoal fraction minus the comparator fraction, in percentage points. Intervals are descriptive percentile intervals from 10,000 resamples of entire colonies (seed 10082).

| Comparator and records | Colonies | Charcoal toward new nest | Comparator toward new nest | Difference (95% interval), pp |
| --- | ---: | ---: | ---: | ---: |
| All dark-worker traffic | 20 | 90.66% | 52.97% | +37.69 (+29.51 to +43.55) |
| Dark workers, only two-minute records | 19 | 92.52% | 53.27% | +39.25 (+31.30 to +44.37) |
| Dark workers, counts divided by each record's duration | 20 | 90.88% | 52.95% | +37.93 (+29.82 to +43.62) |
| Dark workers, weighted to match charcoal's observation times | 20 | 90.56% | 55.24% | +35.31 (+28.17 to +40.93) |
| Seeds in records with both cargo types measured | 20 | 90.65% | 93.35% | −2.71 (−4.52 to −0.99) |
| Brood in records with both cargo types measured | 18 | 96.11% | 99.26% | −3.15 (−5.05 to −1.53) |

The worker comparison remains large after allowing for the possibility that charcoal is carried disproportionately at times when workers are moving toward the new nest. For record *r*, multiply its worker fraction toward the new nest by its total charcoal trips. Within each colony, sum these expected counts and divide by all charcoal trips on those same records. This excludes 58 records with no worker traffic in the adjacent count, including 15 charcoal trips. The comparison with other cargo gives a different biological interpretation. Directed transport is a property charcoal shares with ordinary nest contents during relocation. The choice of reference group and the 20-colony denominator matter for claims of a charcoal-specific function.

## Records, missingness and biological scope

Walter R. Tschinkel's Table S1 provides 2,090 repeated observations. The analysis excludes 311 with missing or nonpositive duration and 25 more with incomplete direction counts for workers or charcoal. The 1,754 remaining records contain 6,131 charcoal trips toward the new nest and 205 in reverse. Dark-worker counts are 66,134 and 59,140. Pooling trips would give a charcoal fraction of 96.8% and give the largest movers greater weight. Nineteen of 20 colony contrasts with worker traffic were positive. Omitting any one colony leaves a difference of 37.1–41.0 percentage points. [Original workbook](https://doi.org/10.1371/journal.pone.0112981.s001)

For seeds there are 1,748 records with the added counts present. For brood there are 1,753, and two colonies (52 and 70) had no recorded brood trips in either direction. Both charcoal and brood fractions in that row therefore use the same 18 colonies. The two-minute restriction leaves colony 52 without a worker denominator. The exported table gives recorded counts or, where the method applies weights, the weighted totals. A blank fraction records an undefined denominator.

The study sampled successive worker and cargo observation windows. Individual workers could cross repeatedly, and the number of observations varied across colonies and days. Traffic estimates apply to observed periods during these moves. The original author already described seeds, brood and charcoal as moving overwhelmingly toward new nests. The paired effects, record-matched baseline and cargo comparisons here quantify that observation. The primary worker baseline, duration restriction and rate normalization were selected before computing the colony aggregate. The time-matched and cargo comparisons were added afterward. The broader adaptive question would require a measured consequence of the covering for a colony. Earlier removal and thermal studies provide separate evidence on that question. [Removal study](https://doi.org/10.1111/j.1365-2311.1984.tb00837.x) · [Thermal and reproductive comparisons](https://doi.org/10.1111/j.1365-2311.2006.00845.x)

## Reproduction

Use Python 3.13 and install the two dependencies. The first command below downloads the original XLS when absent and checks its SHA-256. The second calculates the six contrasts by independent SQLite queries and checks each colony's count totals against the exported table.

```sh
python -m pip install -r requirements.txt
python relocation.py cache/table-s1.xls rerun
python check.py cache/table-s1.xls rerun
```

The original workbook was published as Table S1 by Walter R. Tschinkel in 2014 under the article's Creative Commons Attribution license. The package includes derived counts and code. [Data and license](https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0112981)

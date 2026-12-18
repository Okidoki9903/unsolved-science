# PHYS-20393 · Matching daily energy and local ramp magnitudes can miss aggregate ramps

Veers et al. identify interactions across spatial and temporal scales as a challenge for wind energy and grid integration. This stress test checks what a grid-oriented benchmark would miss if it evaluated daily wind energy and each area’s ramp magnitudes separately. It uses the U.S. Energy Information Administration’s reported hourly wind generation for ERCO, SWPP, MISO, PJM, NYIS and ISNE in January–June of 2023 and 2024. [Veers et al.](https://doi.org/10.1126/science.aau2027) · [EIA-930 data guide](https://www.eia.gov/electricity/930-content/about.html)

## Exact control

For each complete UTC day, either retain or reverse the 24 wind generation values of each balancing authority. Reversing one series preserves its 24 hourly values as a multiset, its daily generation, and its 23 absolute changes within that day. It can change the sign and clock time of a change. Summing the six areas at each hour therefore creates different combinations of simultaneous ramps. Enumerating all 32 relative reversal patterns gives the minimum and maximum possible peak aggregate ramp in this control family. The program checks the invariants for each maximizing pattern.

The control is chosen separately per day with the benefit of hindsight. These rearrangements are analytical test fixtures, not forecasts or feasible dispatch trajectories. Changes across UTC midnight are excluded in both cases. The principal analysis uses EIA’s adjusted wind field and retains only days present for every area. The script also reports results using the raw wind field.

| Six-month block | Complete UTC days | Observed p95 daily peak | p95 after minimizing | p95 after maximizing |
| --- | ---: | ---: | ---: | ---: |
| 2023 | 180 | 8,615 MW | 5,917 MW | 9,084 MW |
| 2024 | 181 | 9,507 MW | 6,436 MW | 9,691 MW |

The p95 values are nearest-rank quantiles of daily maxima. The 2024 May 25 observed daily peak was 3,199 MW and rose to 7,201 MW under the maximizing reversal. For a data-quality sensitivity check, the raw SWPP wind entry at 02:00 UTC on 2023 June 13 is 3,589,445 MW and the same file’s adjusted value is 4,263 MW. The raw series has a maximum aggregate ramp above 3.5 million MW, which illustrates why the field choice matters for tail metrics. The adjusted results retain imputed values as supplied by EIA.

## Proposed benchmark adjustment

Define the target footprint and time resolution in advance. Score within-hour coincidence and the distribution of aggregate ramps on held-out common UTC periods. Keep both signed changes and absolute tail errors visible, and disclose data adjustment and exclusion rules. An energy-matching model with the right marginal ramp histogram for every area still needs to match how those changes coincide.

## Reproduce

The two EIA CSVs are verified against pinned SHA-256 hashes at runtime.

```bash
curl -fsSLo eia930-2023-h1.csv https://www.eia.gov/electricity/gridmonitor/sixMonthFiles/EIA930_BALANCE_2023_Jan_Jun.csv
curl -fsSLo eia930-2024-h1.csv https://www.eia.gov/electricity/gridmonitor/sixMonthFiles/EIA930_BALANCE_2024_Jan_Jun.csv
python3 siddsg7-wind-ramp-coincidence.py eia930-2023-h1.csv eia930-2024-h1.csv > wind-replayed.json
diff -u siddsg7-wind-ramp-coincidence-results.json wind-replayed.json
```

# How the choice of dates changes apparent plankton richness

Using exactly the same water samples, two different pairings produced different counts of phytoplankton genera. In the Madison-area lakes, pairing an early-season visit with a late-season visit in the next or preceding year yielded **3.37 additional genera per pooled pair**, an 11.5% increase over pairing the same seasons across years. In Lake Zürich the increase was **0.80 genera**, or 10.3%. The result concerns temporal turnover among observed taxa. Single visits in the same data still contained an average of 21.69 recorded genera in the Wisconsin analysis and 5.20 in Zürich. [Wisconsin field dataset](https://doi.org/10.6073/pasta/bd03330e83fc52a5442bb39e131c95e9) · [Zürich field study](https://doi.org/10.1111/fwb.12416) · [BioTIME archive](https://doi.org/10.1111/geb.70003)

![Each lake's change in richness and relative biomass dissimilarity when sampled seasons are crossed](results/seasonal-pooling.png)

## A four-date comparison with an exact interpretation

In two consecutive years, let $A,B$ be the genera observed early and late in the first year, and $C,D$ the corresponding sets in the second year. The same-season pools are $A\cup C$ and $B\cup D$. The cross-season pools are $A\cup D$ and $B\cup C$. Each survey appears exactly once under each pairing. Both compare the same two years, and the two pairings have exactly the same *mean* time separation, even when sampling dates differ from their targets.

Subtracting the mean same-season union size from the mean cross-season union size gives

$$\Delta=\tfrac12\bigl(|A\cap C|+|B\cap D|-|A\cap D|-|B\cap C|\bigr).$$

Equivalently, give each genus four binary indicators $a,b,c,d$. Its contribution to $\Delta$ is $(a-b)(c-d)/2$. A genus detected in just one season in each year contributes +½ when its observed season repeats and −½ when it reverses. All other detection patterns cancel. The Wisconsin lake-weighted means were **8.22 repeating** and **1.49 reversing** genus patterns per block. The Zürich means were **1.90** and **0.30**. This identity gives the measured change a direct interpretation in both archives.

## Results and their scope

| Field programme | Lake / year-pair blocks | Mean single visit | Same-season union | Cross-season union | Extra genera (whole-block 95% interval) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Madison-area lakes | 23 | 21.69 | 29.31 | 32.68 | +3.37 (+2.21 to +3.96) |
| Lake Zürich | 10 | 5.20 | 7.75 | 8.55 | +0.80 (+0.40 to +1.30) |

All 23 Wisconsin blocks had a positive richness difference. The four-date comparisons covered 12 calendar year pairs in Mendota, 10 in Monona and one in Wingra. The mean differences were 2.25, 3.35 and 4.50 genera, respectively. The prespecified geographic summary gives each lake equal weight, so Wingra's single block receives one third of the weight. Restricting the estimate to the two lakes with at least three blocks gives **+2.80 genera** (2.08–3.56). The Fish Lake records could not supply a complete four-date block. In Zürich, eight blocks had a positive difference and two tied.

With the archive's full standardized taxon labels, the mean increases were 4.00 labels in Wisconsin and 0.85 in Zürich. Restricting the genus set to those contributing at least 1% of the recorded biovolume on each date reduced the differences to **0.99** and **0.50** genera. Shifting the year-pair boundary or changing target dates to May 15 and September 1 preserved the sign of both programme means.

Relative biomass told a different part of the story. Crossing seasons increased mean Bray–Curtis dissimilarity by **0.169** in Wisconsin (whole-block interval 0.086–0.325), compared with **0.016** in Zürich (−0.102 to +0.146). Observed recurrence in a list of genera can coexist with weak or uncertain recurrence in their relative biomass.

## Which observations support the comparison?

The Wisconsin BioTIME 254 export contained 16,021 positive rows across 776 lake-dates in 1995–2020. There were 405 distinct standardized labels, including 91 single-word labels and 38 duplicate lake-date/name rows. The catalogue metadata list 423 source species. The analysis aggregates identical exported labels by date and uses their first token as an operational genus. It uses 92 distinct lake-dates in the primary four-date comparison. Wisconsin field samples were composites through the upper 8 m in Mendota and upper 2 m at the other lakes. [BioTIME study 254](https://biotime.st-andrews.ac.uk/selectStudy.php?study=254) · [Field programme methods](https://lter.limnology.wisc.edu/core-datasets/)

The Zürich BioTIME 426 export contains 2,082 positive records, 64 standardized names, and 388 visits in 1976–2010. It is a sparse, curated whole-water-column series. Ten complete pairs of years supply 40 distinct dates. The conclusions apply to observed archived taxa and the dates meeting the year-pair rule. Historical sampling and identification changes affect the interpretation of lake-wide diversity trends. [BioTIME study 426](https://biotime.st-andrews.ac.uk/selectStudy.php?study=426) · [Primary analysis of identification and time trends](https://doi.org/10.1111/fwb.12416)

The primary rule uses nonoverlapping odd/even year pairs, taking the visit closest to June 1 and August 15 within a 21-day window in each year. Intervals resample entire year pairs jointly across Wisconsin lakes, preserving within-block dependence. Exact two-sided sign-swap probabilities are 0.00049 and 0.0078 for the richness contrasts, conditional on exchangeability of the calendar-block signs. These observations span selected lakes and years. Calendar labels were not experimentally assigned.

Individual time gaps differ under the two pairings even though their average is identical. In Wisconsin the average gap was 362 days for matched pairs, compared with 287 and 438 days for the shorter and longer crossed pairs. Mean Jaccard similarities were 0.477 for matched samples, 0.306 for the shorter cross and 0.340 for the longer cross. The same ordering appeared in Zürich (0.285, 0.161 and 0.228). This additional check gives a comparison with a shorter chronological gap. Seasonal sampling conditions and detection probabilities can still influence recurrence.

Hutchinson's paradox asks how diverse plankton can persist when resource competition would favor exclusion under equilibrium assumptions. The paired calculation gives the temporal pooling contribution for these surveys. Establishing stable coexistence would also require evidence on demographic persistence, environmental variation and competition. [Hutchinson's original paper](https://doi.org/10.1086/282171) · [Catalog contribution on coexistence in periodic models](https://github.com/Okidoki9903/unsolved-science/pull/2827)

## Reproduction

The scripts download the two public BioTIME distributions to a local cache and check their SHA-256 hashes. The separate audit uses time-indexed biomass matrices, binary detection patterns and an exact subset-sum calculation for the sign permutations. It independently verifies all 171 design/block rows and 25,275 individual taxon/block patterns, including the alternative labels and date rules.

```sh
python -m pip install -r requirements.txt
python reproduce.py cache rerun
```

The analyses require Python 3.13. Magnuson, Carpenter and Stanley supplied the Wisconsin series through North Temperate Lakes LTER, under CC BY. Pomati and colleagues supplied the Zürich series, listed by BioTIME under ODC Attribution. Dornelas and colleagues curated the BioTIME 2.0 distributions. This analysis groups their original date records and recalculates the derived measures. The package includes derived block-level results and source links. [BioTIME usage guidance](https://biotime.st-andrews.ac.uk/usageGuidelines.php)

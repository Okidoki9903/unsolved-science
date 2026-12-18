# Does a larger leaf reliably run hotter?

In two field datasets, the larger leaf or larger-leaved species was hotter in fewer than half of the matched comparisons. Even the best possible temperature prediction that increases with area had to miss at least one observation by **0.95°C within individual Costa Rican plants** and **3.85°C within Chinese city and leaf-habit groups**. A separate constant temperature for each group attained both bounds. These results quantify what projected area alone can explain about measured heat load in the sampled conditions.

| Measured outcome | Matched comparison | Larger had higher value | Larger had lower value | Tied | Sharp worst error of a monotone area prediction |
|---|---|---:|---:|---:|---:|
| Leaf temperature above air, Costa Rica | Two leaves of the same plant | 22 | 31 | 1 | 0.95°C |
| Maximum leaf temperature, China | Species in the same city with the same leaf habit | 34 | 44 | 2 | 3.85°C |
| Maximum minus critical temperature, China | Same city and leaf habit | 28 | 52 | 0 | 5.859403°C |

Costa Rican values pool 54 leaves on 18 individual plants from three elevations. The Chinese data cover 40 species–city records representing 35 species in four cities. The maximum-temperature and physiological-threshold measurements in the Chinese workbook are species–city summaries. Counts in each row share leaves or species. [All matched comparisons](results/within-block-pairs.csv)

## Two observations explain each primary bound

On Costa Rican plant MB, a 10.38 cm² leaf was **1.8°C above air temperature** and a 17.27 cm² leaf on the same plant was **0.1°C below air temperature**, four minutes earlier. A prediction that puts the larger leaf at least as hot cannot be within less than half of that 1.9°C reversal for both readings. The same reversal appears at both thermometer positions. Across all 54 pairs, both positions gave higher thermal excess for the larger leaf in 16 pairs and lower excess in 25. In 13 pairs the two positions disagreed or at least one tied. [Costa Rican data](https://doi.org/10.5061/dryad.7pvmcvf25) · [Original field study](https://doi.org/10.1111/btp.13332)

In Nanjing, the deciduous cherry *Prunus lannesiana* had a reported mean leaf area of 56.31 cm² and a maximum leaf temperature of **45.6°C**. The deciduous plane tree recorded as *Platanus acerifolia* had an area of 163.83 cm² and a maximum of **37.9°C**. That 7.7°C reversal forces the 3.85°C error. Their reported thresholds for the onset of photosystem II damage also differ. Relative to those thresholds, the thermal loads differ by 11.718806°C, producing the third bound. [Chinese data](https://doi.org/10.5061/dryad.7pvmcvf23) · [Original heat-wave study](https://doi.org/10.1111/1365-2435.14562)

## How the bounds were checked

Each plant or city–habit group gets its own unrestricted baseline temperature. On top of that, the predictor may use any common nondecreasing function of area. Even allowing a different increasing curve for every group gave the same minimum worst error for the outcomes in the table. For the upper bound, predict the midpoint between the highest and lowest observed temperature in each group. The corresponding observed reversals prove the matching lower bounds. The downloadable certificates include exact rational predictions and the observations that force the answer. [Proof and computational method](method.md) · [Exact certificates](results/sharp-certificates.json)

Removing any one Costa Rican plant left a sharp primary error between 0.85°C and 0.95°C. Removing any one Chinese city left 3.20–3.85°C. Among the 52 Costa Rican pairs measured within five minutes, the larger leaf was hotter in 22, cooler in 29 and tied in one. In the 40 Chinese pairs with at least a twofold difference in area, the corresponding counts were 20, 18 and two. [Group-deletion results](results/cluster-deletions.csv)

Projected area, wind exposure, effective width, water availability, direct radiation, and heat tolerance can all vary among leaves. These field comparisons bound an area-only explanation of observed temperature. Establishing a maximum *viable* leaf area would additionally require controlling those factors and measuring effects on survival or performance. The thermal outcomes complement the existing catalog contributions on sampling of an upper size limit and on grass width thresholds. [Geographic and sampling analysis](https://github.com/Okidoki9903/unsolved-science/pull/3857) · [Grass width analysis](https://github.com/Okidoki9903/unsolved-science/pull/3568)

## Reproduction

The Costa Rican workbook includes 57 leaves. Three on the same plant have no recorded area, leaving 54 complete paired-temperature observations. All 40 city records have the required measurements. The component readings reproduce the published thermal excesses and critical margins exactly. An independent spreadsheet reader, SQL pair counts, and 27 linear programs verify the certificates and group deletions. A fresh download and full replay reproduced all result files byte for byte. [Original protocol](protocol.md) · [Independent checks](results/verification.json)

Install Python 3.11 and the pinned packages, then run these commands in this directory. Both source workbooks and their original data dictionaries are preserved in the source directory under their Dryad CC0 terms.

```sh
python -m pip install -r requirements.txt
python data.py source
python analyze.py source replay
python verify.py source replay
```

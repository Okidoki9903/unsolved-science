# Leaf area changes which grasses cross published thermal width thresholds

Baird et al. compared grass leaf widths with two characteristic dimensions used in earlier leaf energy-balance work. They paired 4.47 cm with an eudicot area example of 30 cm² and 8.16 cm with 100 cm², using the eudicot conversion of area to characteristic dimension. In their 1,752-species grass table, the **width rules flag 36 and 4 species**. Applying the corresponding **area rules to those grass records flags 445 and 114**, respectively. The extra area flags number 409 and 110. These are disagreements with the width criterion on published trait data. Thermal injury remains unmeasured in these comparisons. [Baird et al. (2021), methods and Extended Data Fig. 5](https://doi.org/10.1038/s41586-021-03370-0) · [Author manuscript, pp. 27–28](https://eprints.lancs.ac.uk/id/eprint/153282/1/AuthorAccepted_360088_3_merged_1613557119.pdf#page=27) · [Wright et al. (2017)](https://doi.org/10.1126/science.aal4760)

The article already specifies width for its grass energy-budget tests and analyzes leaf length, width, and area. This audit answers a narrower question about the information lost when area replaces width in an upper-tail analysis. It evaluates the published conversion, gives sharp empirical bounds for recalibrating any monotone area cutoff, and checks pairwise rankings in a separate common-garden trait panel.

## Threshold tradeoffs on the same 1,752 species

The source table's columns `LL` and `LW` are maximum trait values from GrassBase. Its area column `LA` equals length times width exactly in every row at the published decimal precision. Thresholds are inclusive, as in the complement of the paper's restricted sets. All species have positive complete geometry and precipitation fields.

| Grass width threshold | Paired eudicot area threshold | Width positives | Extra area positives | Minimum extra positives at full recall after recalibration | Maximum width positives recovered with zero extra positives |
| --- | --- | ---: | ---: | ---: | ---: |
| 4.47 cm, overheating example | 30 cm² | 36 | 409 | 133 | 9 of 36 |
| 8.16 cm, chilling example | 100 cm² | 4 | 110 | 26 | 0 of 4 |

Both transferred area rules retrieve every width positive here. Their positive counts and error rates are conditional on the published thresholds and table. The thresholds came from model examples under specified physical conditions.

The recalibration bounds are exact over all increasing area-threshold rules on these records. Use the largest area cutoff that preserves full width-positive recall, which equals the smallest area observed among width positives. It is 72 cm² at 4.47 cm and 272.85 cm² at 8.16 cm. With zero extra positives, a threshold must exceed the maximum area among the width negatives, namely 600 cm² and 1,600 cm² in the two comparisons. For example, `Gynerium sagittatum` has the largest area, 1,600 cm², and width 8.0 cm, just below the chilling example cutoff. `Chusquea latifolia` has area 272.85 cm² and width 8.5 cm, above that cutoff. An increasing area rule that flags the latter necessarily flags the former.

Even an arbitrary deterministic rule that maps area straight to the 4.47-cm width label makes at least 13 errors. There are 12 exact area values with both labels. For each area the best possible prediction is its majority label. At 6 cm², the widest and narrowest entries have recorded widths of 1.50 cm and 0.12 cm, a 12.5-fold range. Any point estimate of width using only that area has a worst-case multiplicative error of at least `sqrt(12.5) ≈ 3.536` for those two records. The geometric mean of the extreme widths attains this bound, and the same argument applied to every exact area shows this is the sharp minimax factor on the full table. [Pinned GrassBase and climate table](https://github.com/smuel-tylor/grass-leaf-size-/blob/51408f0ef2d3e3a4254ed2c3a5755c1e6b4755e5/Kew/data.newclimate.csv)

## Ranking controls

Pairs tied in either area or width are excluded from the reversal denominator. Of 1,428,457 strictly comparable global pairs, **183,986** reverse their order between the two dimensions (12.88%). Within C₃ grasses the result is 50,771/388,002, and within C₄ grasses it is 40,225/326,657. A local climate comparison restricts to the same photosynthetic pathway, mean annual temperatures within 2 °C, and wetter-to-drier precipitation ratios at most 1.2. That comparison yields 5,039 reversals in 38,574 strictly comparable pairs (13.06%). These are descriptive pair counts. Neighboring or related species may share evidence.

The largest 176 species by either area or width have 120 in common. In the 27-species common-garden panel grown at UCLA, the three largest by reported area and the three largest by width have **zero overlap**, and 101 of 343 comparable pairs reverse. This is a check in a different trait measurement setting. The common-garden panel has its own species selections and conditions. [Common-garden source and methods](https://eprints.lancs.ac.uk/id/eprint/153282/1/AuthorAccepted_360088_3_merged_1613557119.pdf#page=17) · [Pinned common-garden table](https://github.com/smuel-tylor/grass-leaf-size-/blob/51408f0ef2d3e3a4254ed2c3a5755c1e6b4755e5/LA27/Grasses_27sp_traits.csv)

## Reproduce

The script verifies both source hashes, reads them without modifying them, and uses exact decimal comparisons for dimensions, tied values, and climate matching. It calculates area transfer errors, sharp monotone recalibration bounds, arbitrary area-only label error, and exact ranking metrics. A fresh source download reproduces the JSON byte for byte. An independent SQL calculation with scaled-integer traits agrees on the apparent threshold counts, recalibration minima and pair-order totals. Dynamics, injury and fitness under particular field conditions remain open.

```sh
python3 analyze.py --cache /path/to/grass-data > replay.json
cmp replay.json results.json
```

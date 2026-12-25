# How precisely could a magnetic cue locate a monarch wintering colony?

Two occupied Mexican overwintering sites 59.57 km apart had nearly identical modeled horizontal and vertical magnetic fields in 2014. If a reading can differ from the model by **10 nanotesla (nT)** in this two-component field, even a rule that knows the year and all possible locations can be forced to miss its destination by **29.79 km**. A rule choosing the center of the possible locations attains that worst-case bound over all 129 occupied site-years. The 10 nT value is a sensitivity scenario. The underlying study estimated fields using IGRF-12 and measured colony area in the field. The butterflies’ sensory precision remains unknown from those measurements. [Original biological study](https://doi.org/10.1002/ece3.9498) · [Archived observations and modeled fields](https://doi.org/10.7945/74qa-e577)

## When the locations become distinguishable

The two most similar modeled readings for different occupied sites are separated by $\sqrt{13}$ nT. An uncertainty radius below $\sqrt{13}/2$ nT therefore distinguishes every occupied site in the archive. At that threshold, a pair of sites about 10 km apart becomes ambiguous. At $\sqrt{337}/2$ nT, approximately 9.18 nT, Río de Parras and Las Palomas, La Mesa become ambiguous despite their 59.57 km separation. Even allowing each published field component to have been rounded by half a nanotesla, their two uncertainty disks still overlap at 10 nT. Reconstructing the components from intensity and inclination, or omitting the site with a corrected longitude sign, gives the same 29.79 km result.

| Error allowed in each two-component reading | Best possible worst geographic error with known year |
|---|---:|
| 1 nT | 0 km |
| 2 nT | 5.00 km |
| 10 nT | 29.79 km |
| 50 nT | 31.69 km |
| 200 nT | 52.19 km |

These are worst-case limits among the observed site locations, with the estimated location free to fall between them. Actual accuracy depends on the error distribution and on the cues available. If an independent geographic north reference also provides declination, the 2014 witness pair’s vector separation becomes 103.07 nT. The two-component calculation applies to a compass that can sense total field and inclination without that extra heading reference. [Geometric proof and witness](proof.md)

## How much could a map improve if it tracked regional drift?

A nearest-site rule using the previous year’s uncorrected signatures identified 28 of 122 occupied site-years (23.0%). To test the effect of a regional update, take one known reference site, measure its change since the map was learned, subtract that two-component change from the unknown target’s current field, and search the remaining 11 historical templates. Repeating this exercise for every reference other than the target gives 1,342 comparisons from the same 122 site-years. The same candidate sets with an uncorrected field give 346/1,342 correct. With the update all 1,342 are correct for the nominal model fields. Across the full 14 years the matched results were 12/121 and 112/121.

The perfect one-year result is sensitive to cue uncertainty. With separate 10 nT error allowances on both current readings, the decision margins guarantee 586 of those 1,342 corrected classifications. This number counts guaranteed successes under adversarial error. The reference-site exercise measures spatial coherence of the historical geomagnetic model and shows what information a map update would require. Evidence that a monarch can obtain such an update would require a behavioral test. [Chronological transfer and margins](results/template-transfer.json)

![Worst-case location error under an increasing magnetic uncertainty radius and accuracy of old reference maps](results/magnetic-localization.png)

## Sources and reproduction

Guerra, Parlin and Matter published 12 locations sampled annually from 2004 through 2018. Both independently parsed archive formats carry 180 site-years, including 129 with positive recorded colony area. The CSV stores integer field components in nT. The workbook gives the same values. Both record Cerro Altamirano/Contepec with longitude +100.13. For geographic distances we used 100.13° west, consistent with UNESCO’s entry. The field calculations use the published vectors as supplied. [Data and license](https://doi.org/10.7945/74qa-e577) · [UNESCO coordinates](https://whc.unesco.org/en/list/1290/maps/)

The authors previously tested temporal shifts of single magnetic parameters against colony area and discussed regularly updated maps. This analysis computes the best geographic precision that *any* two-component decoder could achieve on their finite location set, as well as chronological performance of one explicit update rule. The known-year bounds are optimistic because that calculation can use the entire list of positive site-years. The results describe the modeled November fields and the published representative site coordinates. Actual within-site field variation, local magnetic anomalies, sensory precision, and other navigation cues would require additional measurements. [Original paper](https://doi.org/10.1002/ece3.9498)

The original CSV and workbook are supplied under the Open Data Commons Public Domain Dedication and License. To reproduce both analyses and the figure, run the following from the study directory.

```sh
python -m pip install -r requirements.txt
python analyze.py source replay
python figure.py replay
```

The code checks the input columns against both original files, uses exact rational magnetic thresholds, and independently checks 36 cases by intersecting the actual uncertainty disks. The output includes all curve changes, source-row witnesses, cases tied in the chronological classifier, and sensitivity analyses. The Lean file verifies the two-site distance inequality and the rounded 2014 magnetic-coordinate certificate with the catalog’s Lean 4.36.0 environment. [Thresholds and witnesses](results/localization.json) · [Formal certificate](Ambiguity.lean)

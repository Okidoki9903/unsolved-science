# What does a monarch’s righting angle distinguish?

An archived experiment measured the orientation of monarch butterflies as they righted themselves in a vertical plane. Upright was 0°, magnetic north lay at 90°, and magnetic south at 270°. The initial measurement under the field associated with a location beyond the winter destination was available for 27 butterflies; 23 also had a northern-field measurement. Holding out each butterfly, we predicted its initial angle using (a) the mean northern posture of the other butterflies, (b) its reflection across upright, and (c) upright itself. These are circular angles of a body posture. [Original study](https://doi.org/10.1371/journal.pone.0328737) · [Source workbook](https://doi.org/10.7945/1qbt-dm02)

| Prediction | Mean absolute circular error |
|---|---:|
| Persistence of the northern reference | 28.54° |
| Reflection of the northern reference | 39.54° |
| Upright | 29.00° |

The reflected prediction was worse than persistence by 11.00° (paired whole-butterfly bootstrap 95% interval 1.93–22.05°). Upright and persistence differed by 0.46° (−5.96 to 6.13°). Restricting the comparison to the 23 butterflies with all three fields recorded reduced the reflection contrast to 8.87° (−0.65 to 20.01°). The source’s V-test uses upright as its expected angle. Its statistic sums cosines relative to upright, so reflecting all observations between magnetic sides leaves the statistic unchanged. Direction-specific predictions add information about lateral posture that this test alone cannot provide.

![Circular-error comparisons and observation counts](orientation_comparison.png)

The workbook listed 51 butterflies, 27 initial observations and 14 later follow-ups. Its treatment assignments were 12 cold and 11 control, the reverse of the counts in the published prose. Follow-up observations were present for 10 and four animals respectively. The difference in changes in the lateral component between the two observed groups was 0.341 (95% interval −0.265 to 0.974). The experiment used a fixed condition order, and the archive provides no count of attempted trials for each animal. Laboratory posture, attrition and the small number of reference animals limit inference about migratory behavior in flight.

## Reproduction

Use Python 3.13 and the pinned requirements. The entry point retrieves the original workbook directly from the public archive and verifies its SHA-256. It reconstructs the observation table, computes all angular errors and whole-animal intervals, and compares results with a separate implementation that reads the original worksheet XML. For the resampling, every copy of the held-out animal is removed from its own reference mean.

```sh
python -m pip install -r requirements.txt
python reproduce.py cache rerun
```

Shively-Moore, Matter and Guerra provided the original observations. The archive credits Stephen Matter and makes the data available under the Open Data Commons Attribution License. The package supplies new analysis code and aggregate results. [Study](https://doi.org/10.1371/journal.pone.0328737) · [Data and attribution](https://doi.org/10.7945/1qbt-dm02)

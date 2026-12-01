# Measured volcanic flux within extrapolated crater emissions

The review reports about 100 volcanoes with measured CO₂ flux, cumulative measured flux 44 Tg/yr, estimated persistent crater degassing 53–88 Tg/yr, and a separate possible diffuse soil/lake/aquifer contribution of 83–93 Tg/yr. Treating the 44 as comparable to the crater total for the ratio calculation gives 44/88 through 44/53. These endpoints illustrate numerical coverage conditional on pathway and time matching. They neither express the fraction of volcanoes sampled nor constitute a confidence interval.

## Reproduce

Run with Python 3.

```python
print([round(100 * 44 / total, 1) for total in (88, 53)])
```

Output:

```text
[50.0, 83.0]
```

[AGU Centennial Grand Challenge: Volcanoes and Deep Carbon Global CO 2 Emissions From Subaerial Volcanism—Recent Progress and Future Challenges](https://doi.org/10.1029/2019gc008690)

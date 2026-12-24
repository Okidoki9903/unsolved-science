# What a seasonal heat-pump coefficient of performance averages

The source is an overview of heat decarbonisation. In its discussion of air-source heat pumps it says that heating power and coefficient of performance drop sharply as ambient air gets colder, and that heat demand is highest in exactly those conditions. This makes the choice of averaging material for this source: periods with low COP also carry the most delivered heat, so a simple mean of period COPs will overstate the ratio of total heat to total electricity.

The inference is limited to that bookkeeping identity. The COPs and loads in this calculation are hypothetical and do not estimate the performance of any actual system. The cold-weighted case shows the direction of the bias the source's statement implies, not its size.

## Reproduce

Run with Python 3.

```python
# SYNTHETIC illustration: no input value is taken from the source
def aggregate_cop(heat_kwh, cop):
    electricity_kwh = sum(h / c for h, c in zip(heat_kwh, cop))
    return sum(heat_kwh) / electricity_kwh

cop = [2.0, 4.0]  # hypothetical cold-period and mild-period COP
mean_cop = sum(cop) / len(cop)
for label, heat in [('equal heat', [6.0, 6.0]), ('cold-weighted heat', [9.0, 3.0])]:
    print(label, 'aggregate COP', round(aggregate_cop(heat, cop), 3), 'arithmetic mean COP', mean_cop)
```

Output:

```text
equal heat aggregate COP 2.667 arithmetic mean COP 3.0
cold-weighted heat aggregate COP 2.286 arithmetic mean COP 3.0
```

[Grand Challenges in Heat Decarbonisation](https://doi.org/10.3389/fther.2022.940072) · [Accessible full text](https://www.frontiersin.org/articles/10.3389/fther.2022.940072/pdf)

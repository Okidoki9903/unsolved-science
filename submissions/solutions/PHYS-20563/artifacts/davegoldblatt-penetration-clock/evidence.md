# Instantaneous wind penetration does not fix annual energy share

The source notes that the economics and reliability effects of wind grow as penetration levels rise, and that wind's capacity value is low compared with dispatchable plant, falls as wind penetration increases and varies from year to year. They also describe the operational variability of the primary energy source. None of these passages says whether penetration is measured as energy over a period or as a share of load at a given time, so that choice is material to reading the source's penetration-dependent statements.

The calculation shows that one synthetic pair of hours gives three different shares depending on the definition, and that the energy share is the load-weighted one. It gives no annual value, no instantaneous value and no link to the capacity-value range quoted in the source. It should not be presented as a result of the paper.

## Reproduce

Run with Python 3.

```python
# SYNTHETIC two-hour example; not data from the paper.
demand_mw = [1, 3]  # hypothetical load in each 1 h period
wind_mw = [1, 0]    # hypothetical wind output in each 1 h period
shares = [w / d for w, d in zip(wind_mw, demand_mw)]
print('peak period share:', max(shares))
print('unweighted mean of period shares:', sum(shares) / len(shares))
print('two-period energy share (MWh wind / MWh load):', sum(wind_mw) / sum(demand_mw))
```

Output:

```text
peak period share: 1.0
unweighted mean of period shares: 0.5
two-period energy share (MWh wind / MWh load): 0.25
```

[Grand challenges of wind energy science – meeting the needs and services of the power system](https://doi.org/10.5194/wes-9-2087-2024) · [Accessible full text](https://wes.copernicus.org/articles/9/2087/2024/wes-9-2087-2024.pdf)

# A return period versus encounter risk in a nonstationary record

The source reviews statistical hydrology and describes nonstationarity as usually implemented by letting extreme-value distribution parameters vary with time or a physical covariate. It notes that return period estimates depend on the information available, that nonstationarity is hard to detect in short series, and it explicitly takes no position on which framework is more justified. A time-varying parameter makes the annual exceedance probability of a fixed threshold time-dependent, which is why a synthetic varying-probability series is material to this source. The source also treats time-series dependence as its own branch, so the independence assumption must be stated.

The inference is limited. Under independence, encounter risk over a fixed window depends on the set of annual probabilities, almost entirely through their mean. A label taken from the starting year can therefore be badly off under a trend, while a stationary model with the correct window mean reproduces the risk to within about 0.0003 here. The test uses no observed record and does not show that any real series is nonstationary.

## Reproduce

Run with Python 3.

```python
from math import prod
# SYNTHETIC annual exceedance probabilities; years assumed independent
n = 30
risk = lambda ps: 1 - prod(1 - x for x in ps)
lin = [0.01 + 0.02*i/(n-1) for i in range(n)]  # 0.01 -> 0.03
m = sum(lin)/n
r = {'const_0.01': risk([0.01]*n), 'linear': risk(lin), 'reversed': risk(lin[::-1]), 'const_mean': risk([m]*n)}
for k, v in r.items(): print(k, round(v, 4))
print('mean p:', round(m, 4), ' trend-shape effect:', round(r['linear'] - r['const_mean'], 5))
```

Output:

```text
const_0.01 0.2603
linear 0.4548
reversed 0.4548
const_mean 0.4545
mean p: 0.02  trend-shape effect: 0.0003
```

[The legacy of STAHY: milestones, achievements, challenges, and open problems in statistical hydrology](https://doi.org/10.1080/02626667.2024.2385686) · [Accessible full text](https://cris.unibo.it/bitstream/11585/1000974/2/The%20legacy%20of%20STAHY.pdf)

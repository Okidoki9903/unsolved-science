# Minimum and dynamical masses in the massive-binary table

The source tabulates the most massive known binaries, marks the R 145 entry as minimum masses, and then discusses the mass range of the most massive stars as starting from 116 solar masses, alongside a quoted upper mass limit near 150 from cluster studies. The lower-limit flag is therefore material in this source: the same number appears for a second system without that flag, and the true R 145 masses depend on the independently determined orbital inclination.

The tabulated ratio is inclination-independent but only loosely constrained by the stated errors, and that the primary's central value stays below the quoted limit only for inclinations above roughly 67 degrees. No actual mass for R 145 is derived, the 60-degree row is a labelled illustration, and nothing is concluded about whether the quoted limit holds.

## Reproduce

Run with Python 3.

```python
from math import sin, asin, radians, degrees
m1, e1, m2, e2 = 116, 33, 48, 20   # R 145 minimum masses m*sin(i)**3 in Msun, Table 1
print('ratio', round(m1/m2, 2), 'endpoint range', round((m1 - e1)/(m2 + e2), 2), round((m1 + e1)/(m2 - e2), 2))
for i in (90, 60):                 # 60 deg is a SYNTHETIC inclination, not a measurement
    f = sin(radians(i))**3
    print('i', i, 'masses', round(m1/f, 1), round(m2/f, 1), 'ratio', round(m1/m2, 2))
print('i (deg) at which central primary value reaches 150 Msun:', round(degrees(asin((m1/150)**(1/3))), 1))
```

Output:

```text
ratio 2.42 endpoint range 1.22 5.32
i 90 masses 116.0 48.0 ratio 2.42
i 60 masses 178.6 73.9 ratio 2.42
i (deg) at which central primary value reaches 150 Msun: 66.6
```

[Massive Stars: Some open questions and the role of Multi-object spectroscopy](https://doi.org/10.48550/arxiv.1509.07048) · [Accessible full text](https://arxiv.org/pdf/1509.07048)

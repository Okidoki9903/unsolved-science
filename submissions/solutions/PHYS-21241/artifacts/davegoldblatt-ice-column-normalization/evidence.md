# Ice abundances per water molecule versus fractions of an inventory

The review's Table 1 lists the species detected in interstellar ice mantles with abundance ranges normalised to water at 100, and the text describes the table as abundances with respect to H2O. Because the normalisation is to one species and not to the total, turning an entry into a share of the inventory needs a denominator that includes everything else listed. The table makes this material: the upper ends of the other species add up to about 163 per 100 water.

The limited inference is a bracket: within the tabulated species, CO2 lies between about 3.7% and 19.0% of the summed inventory. This is a bookkeeping bound built from range endpoints that the source does not present as occurring together, so it is not a measured composition of any cloud. It also inherits any extraction error in the ranges, which should be checked against the original table.

## Reproduce

Run with Python 3.

```python
# Table 1 ranges relative to H2O = 100, as extracted (basis of the ratio is not stated in the excerpt)
co2 = (10, 25)
others = {'CO': (0, 40), 'CH3OH': (2, 31), 'NH4+': (1, 26), 'CH4': (0.3, 23), 'HCOOH': (1, 16),
          'NH3': (1, 10), 'OCN-': (1, 8), 'H2CO': (0, 7), 'SO2': (0.3, 1.7), 'OCS': (0.04, 0.4)}
lo_sum = sum(v[0] for v in others.values())
hi_sum = sum(v[1] for v in others.values())
print('two-species (SYNTHETIC, as proposed): %.4f..%.4f' % tuple(c / (100 + c) for c in co2))
# FORMAL ENVELOPE: range endpoints come from different sight lines and need not co-occur
print('listed-species envelope: %.4f..%.4f' % (co2[0] / (100 + co2[0] + hi_sum), co2[1] / (100 + co2[1] + lo_sum)))
print('sum of other listed species: %.2f..%.1f per 100 H2O' % (lo_sum, hi_sum))
```

Output:

```text
two-species (SYNTHETIC, as proposed): 0.0909..0.2000
listed-species envelope: 0.0366..0.1899
sum of other listed species: 6.64..163.1 per 100 H2O
```

[Multiscale Perspectives on Solid-Phase Astrochemistry: Laboratory, Computation, and Open Questions](https://doi.org/10.1007/s11214-025-01228-9) · [Accessible full text](https://link.springer.com/content/pdf/10.1007/s11214-025-01228-9.pdf)

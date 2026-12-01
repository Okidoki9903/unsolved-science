# Surface recession and exported calcite at stream sites

The study uses USGS data for 77 streams and finds common calculated recession rates near 1 mm per year. For a check on units and geometry, 1,000 m² of reactive surface receding at 0.001 m per year loses 1 m³/yr. Two reaches can each export that volume while in one all loss is from its bed and in the other it is from its banks. Inferring the same vertical incision from the exports alone would equate these contrasting geometries. This is a mass-balance illustration; the published site-specific rates are not assumed spatially uniform.

## Reproduce

Run with Python 3.

```python
from fractions import Fraction
print(1000 * Fraction(1, 1000), 'cubic metre per year')
```

Output:

```text
1 cubic metre per year
```

[Natural variations in calcite dissolution rates in streams: Controls, implications, and open questions](https://doi.org/10.1002/2015gl063044)

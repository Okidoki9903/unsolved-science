# Converting model silica loads to a water-mass basis

The published study models SiO₂–H₂O over a broad pressure–temperature range and reports 3–57 wt% along these gradients. For 100 kg solution, the endpoint mixtures contain 3 kg silica plus 97 kg water and 57 kg silica plus 43 kg water. The concentration ratio on a solution-mass basis is 19; at fixed water throughput it is approximately 42.86. These are two different mass-balance questions. Real metamorphic fluids with other dissolved components require an explicitly measured water denominator.

## Reproduce

Run with Python 3.

```python
from fractions import Fraction as F
low, high = F(3,97), F(57,43)
print(float(low), float(high), float(high/low))
```

Output:

```text
0.030927835051546393 1.3255813953488371 42.86046511627907
```

[Modelling SiO2 solubility over wide P-T conditions: advances and open problems](https://doi.org/10.3301/rol.2023.36)

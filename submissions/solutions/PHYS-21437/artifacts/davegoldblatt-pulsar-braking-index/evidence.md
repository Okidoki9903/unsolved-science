# An age-independent mixture test for pulsar torque terms

The source assigns braking indices of 1 and 3 to particle wind and magnetic dipole radiation under a constant moment of inertia. It notes that the tabulated indices lie between those values and suggests wind as a contributing torque. That is the specific reason a summed two-term torque is a material hypothetical here. In that construction the index depends only on the instantaneous dipole share of the torque. Each tabulated index therefore maps to a share with half its quoted uncertainty, and values outside 1 to 3 would contradict the construction.

The paper does not fit or report such a mixture. The shares are conditional model quantities, not measurements. The lowest tabulated index has a central value under 1 but is consistent with the bound within its error, so the table excludes nothing. The source's alternatives (changing moment of inertia, field strength or inclination) remain equally open. The two entries for one pulsar could be reconciled in the model only by nearly halving the rotation frequency, which the single tabulated frequency cannot test.

## Reproduce

Run with Python 3.

```python
import math
# Table 1 braking indices, arXiv:1503.09110. SYNTHETIC model, not a result of the paper:
# spin-down torque = wind term (n=1) + dipole term (n=3), constant coefficients and constant I.
# Then n = (a + 3bW^2)/(a + bW^2) = 1 + 2f, with f = dipole share of the torque, so 1 <= n <= 3.
rows = [('J1846-0258 [11]', 2.65, 0.1), ('J1846-0258 [13]', 2.16, 0.13), ('B0531+21', 2.51, 0.01), ('B0540-69', 2.140, 0.009), ('J1833-1034', 1.8569, 0.001), ('B0833-45', 1.4, 0.2), ('J1734-3333', 0.9, 0.2)]
for name, n, s in rows:
    f, z_lo, z_hi = (n - 1) / 2, (n - 1) / s, (3 - n) / s
    verdict = 'EXCLUDED' if min(z_lo, z_hi) < -2 else 'allowed'  # 2-sigma threshold is a labelled choice
    print(name, 'f =', round(f, 4), '+/-', round(s / 2, 4), '| sigma above n=1:', round(z_lo, 1), '| sigma below n=3:', round(z_hi, 1), verdict)
def r(n):
    return (n - 1) / (3 - n)  # dipole-to-wind torque ratio, proportional to W^2
print('frequency ratio needed to link the two J1846 values:', round(math.sqrt(r(2.16) / r(2.65)), 3))
```

Output:

```text
J1846-0258 [11] f = 0.825 +/- 0.05 | sigma above n=1: 16.5 | sigma below n=3: 3.5 allowed
J1846-0258 [13] f = 0.58 +/- 0.065 | sigma above n=1: 8.9 | sigma below n=3: 6.5 allowed
B0531+21 f = 0.755 +/- 0.005 | sigma above n=1: 151.0 | sigma below n=3: 49.0 allowed
B0540-69 f = 0.57 +/- 0.0045 | sigma above n=1: 126.7 | sigma below n=3: 95.6 allowed
J1833-1034 f = 0.4284 +/- 0.0005 | sigma above n=1: 856.9 | sigma below n=3: 1143.1 allowed
B0833-45 f = 0.2 +/- 0.1 | sigma above n=1: 2.0 | sigma below n=3: 8.0 allowed
J1734-3333 f = -0.05 +/- 0.1 | sigma above n=1: -0.5 | sigma below n=3: 10.5 allowed
frequency ratio needed to link the two J1846 values: 0.541
```

[Braking index of isolated pulsars: open questions and ways forward](https://doi.org/10.48550/arxiv.1503.09110) · [Accessible full text](https://arxiv.org/pdf/1503.09110)

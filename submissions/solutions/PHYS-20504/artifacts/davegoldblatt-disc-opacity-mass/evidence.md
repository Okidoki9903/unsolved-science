# An opacity–surface-density ambiguity in disc continuum emission

The source describes radiative transfer as the step that turns a density structure (from dynamical snapshots, hydrostatic equilibrium or a parametric model) into synthetic observables, and says dust temperature follows from radiative equilibrium with the local radiation field. Going from an observed continuum back to a density therefore passes through an assumed opacity, which is the assumption this test isolates.

The limited inference is that, in this idealised slab, one continuum intensity fixes only the optical depth, so a surface density or dust mass needs an independently justified opacity. The numbers are illustrative, not measurements, and the test does not say how large the opacity uncertainty is in any real disc.

## Reproduce

Run with Python 3.

```python
from math import exp, isclose
# SYNTHETIC values, not measurements. kappa in cm^2/g, sigma in g/cm^2.
# Face-on, isothermal, non-scattering slab: I/B = 1 - exp(-kappa*sigma).
cases = [(1.0, 0.2), (0.25, 0.8)]
ratios = []
for kappa, sigma in cases:
    tau = kappa * sigma  # dimensionless optical depth
    ratios.append(1 - exp(-tau))
    print('SYNTHETIC kappa=%g sigma=%g tau=%.3f I/B=%.5f' % (kappa, sigma, tau, ratios[-1]))
assert isclose(ratios[0], ratios[1])
print('surface-density ratio at equal I/B = %.1f' % (cases[1][1] / cases[0][1]))
```

Output:

```text
SYNTHETIC kappa=1 sigma=0.2 tau=0.200 I/B=0.18127
SYNTHETIC kappa=0.25 sigma=0.8 tau=0.200 I/B=0.18127
surface-density ratio at equal I/B = 4.0
```

[Grand Challenges in Protoplanetary Disc Modelling](https://doi.org/10.1017/pasa.2016.45) · [Accessible full text](https://arxiv.org/pdf/1608.01315)

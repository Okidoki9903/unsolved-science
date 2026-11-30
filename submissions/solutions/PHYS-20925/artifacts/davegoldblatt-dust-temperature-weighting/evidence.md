# A two-temperature bias in a dust mass estimate

The source reports that infrared thermal emission from supernova ejecta at early times points to modest condensate masses of about 10^-5 to 10^-3 solar masses, while submillimetre fluxes in the remnant phase indicate about 0.1 to 0.5 solar masses, and it lists several proposed scenarios for the difference. Mass estimates from thermal emission depend on the dust temperature assigned to the emitting grains, which is why a temperature assumption is material here.

The limited inference is that, in this synthetic single-band case, a wrong single-temperature assumption shifts the inferred mass by a factor between about 0.66 and 2.03. That is far smaller than the contrast the source reports and concerns one wavelength at one epoch, so it neither supports nor excludes any of the scenarios the source describes.

## Reproduce

Run with Python 3.

```python
import math
# SYNTHETIC: equal dust masses at 20 K and 40 K, same opacity and distance, optically thin.
c2 = 1.438776877e-2   # hc/k in m K
lam = 500e-6          # m, assumed band (not from the source)
x = c2 / lam          # K
b = lambda T: 1 / math.expm1(x / T)  # Planck factor; prefactor cancels at fixed wavelength
flux = b(20) + b(40)  # per unit component mass; true mass = 2 units
for T_fit in (40, 20):
    print('SYNTHETIC assumed T=%d K: inferred/true mass = %.3f' % (T_fit, flux / (2 * b(T_fit))))
```

Output:

```text
SYNTHETIC assumed T=40 K: inferred/true mass = 0.664
SYNTHETIC assumed T=20 K: inferred/true mass = 2.027
```

[Dust formation in evolved stars and supernovae: new advances and unsolved problems](https://doi.org/10.1017/s1743921316004737) · [Accessible full text](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/ABAA9246DB9AE53A1CEDC2AAA9C8B482/S1743921316004737a.pdf/div-class-title-dust-formation-in-evolved-stars-and-supernovae-new-advances-and-unsolved-problems-div.pdf)

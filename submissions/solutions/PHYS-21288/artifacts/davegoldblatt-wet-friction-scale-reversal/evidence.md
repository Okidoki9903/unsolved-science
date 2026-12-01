# Water changes the sign of a friction contrast across scales

The review's Table 2 lists, for the lunar regolith simulant DNA-1A, an interparticle friction angle of 21 deg dry and 30 deg wet, alongside a low-stress bulk friction angle of 47.9 deg dry and 45.9 deg wet. Comparing tangents instead of degrees is appropriate because the angles sit in very different parts of the tangent curve. On that basis the wet/dry change is about +50% at the contact and about -7% for the bulk sample.

The inference is limited to this: at the single contact force used for the micro-tests, the tabulated contact and bulk responses to water have opposite signs. The source itself says the contact response switches sign at higher normal force and links that to asperity damage, so the pair cannot be read as a scale law or as a matched-stress comparison. No uncertainty is given, so only rounding bounds are computed.

## Reproduce

Run with Python 3.

```python
from math import radians, tan
# Table 2 (DNA-1A) angles in degrees as extracted; h = rounding half-width
rows = {'grain scale, phi_mu at 1 N only': (21.0, 30.0, 0.5),
        'bulk, low-stress range': (47.9, 45.9, 0.05)}
mu = lambda a: tan(radians(a))
for name, (dry, wet, h) in rows.items():
    rel = mu(wet) / mu(dry) - 1
    lo = mu(wet - h) / mu(dry + h) - 1
    hi = mu(wet + h) / mu(dry - h) - 1
    print(name, 'tan_dry=%.4f tan_wet=%.4f rel=%+.4f rounding-only %+.4f..%+.4f' % (mu(dry), mu(wet), rel, lo, hi))
print('Source: grain-scale sign reverses above a 2-3 N threshold; not a matched-stress comparison')
```

Output:

```text
grain scale, phi_mu at 1 N only tan_dry=0.3839 tan_wet=0.5774 rel=+0.5040 rounding-only +0.4363..+0.5755
bulk, low-stress range tan_dry=1.1067 tan_wet=1.0319 rel=-0.0676 rounding-only -0.0708..-0.0643
Source: grain-scale sign reverses above a 2-3 N threshold; not a matched-stress comparison
```

[Does water lubrication affect friction differently for rocks and soils? Evidence and open questions](https://doi.org/10.2478/sgem-2022-0014) · [Accessible full text](https://sciendo.com/pdf/10.2478/sgem-2022-0014)

# Orientation-correcting a slope-wind heat covariance

The source reviews thermally driven slope winds and reports that standard surface-layer similarity often fails over slopes. One of the three attributed causes is a coordinate system not aligned with the gravity vector, and it mentions modelling work in which classic profiles needed simple geometric adjustments. That makes the choice between slope-normal and vertical axes material to how a turbulent flux is reported, which is what the rotation test exercises.

The inference is limited to geometry. On a 10 degree slope, a purely along-slope flux of 100 W/m2 carries a 17.36 W/m2 vertical component. In the second synthetic case, a slope-normal flux of -30 W/m2 corresponds to a vertical flux of only -12.18 W/m2 because of the along-slope contribution. The inputs are not observations, and the test says nothing about the size of along-slope fluxes at any real site or about which frame is preferable.

## Reproduce

Run with Python 3.

```python
from math import radians, sin, cos, hypot
# SYNTHETIC flux vectors (W/m2) and slope angle; s = upslope, n = slope-normal up, z = opposite to gravity
a = radians(10)
for Fs, Fn in [(100.0, 0.0), (100.0, -30.0)]:
    Fx = Fs*cos(a) - Fn*sin(a)
    Fz = Fs*sin(a) + Fn*cos(a)
    assert abs(hypot(Fx, Fz) - hypot(Fs, Fn)) < 1e-9  # rotation preserves magnitude
    print('Fs,Fn =', Fs, Fn, '-> horizontal', round(Fx, 2), 'vertical', round(Fz, 2))
```

Output:

```text
Fs,Fn = 100.0 0.0 -> horizontal 98.48 vertical 17.36
Fs,Fn = 100.0 -30.0 -> horizontal 103.69 vertical -12.18
```

[Understanding Thermally Driven Slope Winds: Recent Advances and Open Questions](https://doi.org/10.1007/s10546-023-00821-1) · [Accessible full text](https://link.springer.com/content/pdf/10.1007/s10546-023-00821-1.pdf)

# Angular sizes of the M 1–92 torus in NOEMA beam units

The source reports NOEMA maps at about half-arcsecond resolution and describes the SO emission as an unresolved central core plus a detached torus of radius 1.5 arcsec and height/width 0.5 arcsec. It compares this with a 3.7 arcsec diameter torus in an [H-K] colour image and a 5.0 arcsec diameter continuum component. It also says that, because the central clump is practically unresolved, its temperature and density are lower limits, which is why the ratio of structure size to beam matters for this source.

The torus radius spans three resolution elements, so the ring is separated from the core, while its height/width equals one resolution element and is therefore not shown to be resolved. The 0.7 arcsec gap between the SO diameter (twice the stated radius) and the [H-K] diameter is 1.4 beams, but the excerpt gives no resolution for the [H-K] image, so no significance is attached. All au figures depend on a distance the excerpt does not supply and are illustrative only.

## Reproduce

Run with Python 3.

```python
# Angular sizes in arcsec from the source; the extract's '1.00 5' is 1.5 arcsec (lost arcsec mark)
beam = 0.5
sizes = {'SO torus radius': 1.5, 'SO torus diameter (2 x radius)': 3.0, 'SO torus height/width': 0.5, '[H-K] torus diameter': 3.7, 'continuum doughnut diameter': 5.0}
for name, a in sizes.items():
    print(name, a, 'arcsec =', round(a / beam, 2), 'beams')
# SYNTHETIC distances: the excerpt does not state the adopted distance. 1 arcsec at 1 pc = 1 au.
for d_pc in (1000, 2000):
    print('SYNTHETIC d_pc =', d_pc, '| beam =', beam * d_pc, 'au')
    for name, a in sizes.items():
        print('   ', name, '=', round(a * d_pc), 'au')
```

Output:

```text
SO torus radius 1.5 arcsec = 3.0 beams
SO torus diameter (2 x radius) 3.0 arcsec = 6.0 beams
SO torus height/width 0.5 arcsec = 1.0 beams
[H-K] torus diameter 3.7 arcsec = 7.4 beams
continuum doughnut diameter 5.0 arcsec = 10.0 beams
SYNTHETIC d_pc = 1000 | beam = 500.0 au
    SO torus radius = 1500 au
    SO torus diameter (2 x radius) = 3000 au
    SO torus height/width = 500 au
    [H-K] torus diameter = 3700 au
    continuum doughnut diameter = 5000 au
SYNTHETIC d_pc = 2000 | beam = 1000.0 au
    SO torus radius = 3000 au
    SO torus diameter (2 x radius) = 6000 au
    SO torus height/width = 1000 au
    [H-K] torus diameter = 7400 au
    continuum doughnut diameter = 10000 au
```

[M 1–92 Revisited: New Findings and Open Questions: New NOEMA Observations of Minkowski’s Footprint](https://doi.org/10.3390/galaxies10020047) · [Accessible full text](https://digital.csic.es/bitstream/10261/269270/1/M%201%e2%80%9392%20Revisited.pdf)

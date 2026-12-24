# A ring arc concealed by azimuthal averaging

The source reviews a scattering approach in which toy models, described by the authors as unrealistic, produce narrow non-circular rings with sharp edges, multiple entangled strands, and structures with strong azimuthal dependence such as arcs. Its figures show radial displacement as a function of polar angle. Azimuthal dependence is therefore the property the source itself singles out for arcs.

Any summary averaged over azimuth assigns the same value to a filled ring and to arcs with the same total content. The first harmonic separates a single arc from a ring but not a two-fold symmetric pair, which needs the second harmonic. The sector values are synthetic and say nothing about the amplitudes in the paper's models, and the test does not bear on braiding.

## Reproduce

Run with Python 3.

```python
import cmath
# SYNTHETIC occupancy per 90-degree sector (arbitrary units); not values from the paper. Arcs only, not braids.
cases = {'uniform ring': [1, 1, 1, 1], 'one 90-deg arc': [4, 0, 0, 0], 'two opposite arcs': [2, 0, 2, 0]}
for name, x in cases.items():
    N = len(x)
    mean = sum(x) / N
    amp = [round(abs(sum(y * cmath.exp(-2j * cmath.pi * m * j / N) for j, y in enumerate(x))) / (N * mean), 6) for m in (1, 2)]
    print(name, '| azimuthal mean', mean, '| |c1|/c0, |c2|/c0 =', amp)
```

Output:

```text
uniform ring | azimuthal mean 1.0 | |c1|/c0, |c2|/c0 = [0.0, 0.0]
one 90-deg arc | azimuthal mean 1.0 | |c1|/c0, |c2|/c0 = [1.0, 1.0]
two opposite arcs | azimuthal mean 1.0 | |c1|/c0, |c2|/c0 = [0.0, 1.0]
```

[Structure in narrow planetary rings: Open questions and recent results](https://doi.org/10.22201/igc.20072902e.2010.2.311) · [Accessible full text](https://www.rmcg.unam.mx/index.php/rmcg/article/download/311/300/348)

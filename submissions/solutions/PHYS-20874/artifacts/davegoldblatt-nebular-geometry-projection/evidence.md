# An unresolved line-of-sight dimension of a planetary nebula

The review lists the true 3D morphology of planetary nebulae first among its unsolved problems. It separately lists the distribution of dust and molecular gas relative to the optical nebulosity, which is why the optically thin, dust-free assumption has to be stated. The excerpt also quotes typical shell expansion speeds, so kinematic information exists, but it gives no velocity law that would convert such data into depth.

The numerical integration shows that, within this pole-on uniform family, the two models are indistinguishable in brightness at the sampled radii although their line-of-sight extent and volume differ by a factor of three. That supports only the narrow statement that one optically thin image does not fix depth for this family. It makes no claim about any observed nebula.

## Reproduce

Run with Python 3.

```python
from math import sqrt
def brightness(a, R, n=30000):
    # midpoint sum of uniform emissivity 1/a along z through x^2+y^2+(z/a)^2 <= 1
    dz = 3.0 * a / n
    s = 0.0
    for i in range(n):
        z = -1.5 * a + (i + 0.5) * dz
        if R * R + (z / a) ** 2 <= 1.0:
            s += dz / a
    return s
radii = (0.0, 0.5, 0.9)
for a in (1, 3):   # SYNTHETIC pole-on prolate models
    I = [brightness(a, R) for R in radii]
    err = max(abs(v - 2 * sqrt(1 - R * R)) for v, R in zip(I, radii))
    print('a =', a, [round(v, 3) for v in I], 'max dev', round(err, 4), 'depth', 2 * a, 'relative volume', a)
```

Output:

```text
a = 1 [2.0, 1.732, 0.872] max dev 0.0001 depth 2 relative volume 1
a = 3 [2.0, 1.732, 0.872] max dev 0.0001 depth 6 relative volume 3
```

[Current Unsolved Problems in Planetary Nebulae Research](https://doi.org/10.3390/galaxies14020030) · [Accessible full text](https://arxiv.org/pdf/2604.22999)

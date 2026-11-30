# Equal profile roughness does not imply equal feature spacing

The source is a roadmap of open questions in surface topography measurement. Its abstract stresses the need to characterise the spatial content of surfaces, asks how a given analysis relates to surface function, and identifies the finite spatial bandwidth of measuring systems as a basic limit on the slopes they can detect. This makes the test specific to the source: a height-only statistic is blind to spatial content, and the slope statistic that does respond to it is exactly the quantity that band-limited sampling degrades.

The inference is limited to ideal single-frequency profiles over whole periods. The amplitude, length and 64-point sampling are illustrative and are not measurements from the article. The central-difference shortfall, which grows from 0.16% to 2.55% as the period count goes from 1 to 4, illustrates a numerical sampling effect. It is not a model of any instrument's transfer function, and no conclusion about real surfaces or functional performance follows from it.

## Reproduce

Run with Python 3.

```python
import math
# SYNTHETIC sine profiles: amplitude, length and sampling are illustrative, not from the source
A, L, N = 0.1, 64.0, 64        # amplitude um, evaluation length um, samples
dx = L / N                     # um

def rms(values):
    return math.sqrt(sum(v * v for v in values) / len(values))

for k in (1, 4):               # whole periods within L
    z = [A * math.sin(2 * math.pi * k * i / N) for i in range(N)]
    slope = [(z[(i + 1) % N] - z[i - 1]) / (2 * dx) for i in range(N)]  # periodic central difference
    analytic = 2 * math.pi * k * A / (L * math.sqrt(2))
    print('periods', k, 'height RMS um', round(rms(z), 5),
          'sampled RMS slope', round(rms(slope), 6), 'analytic RMS slope', round(analytic, 6))
```

Output:

```text
periods 1 height RMS um 0.07071 sampled RMS slope 0.006931 analytic RMS slope 0.006942
periods 4 height RMS um 0.07071 sampled RMS slope 0.02706 analytic RMS slope 0.027768
```

[Open questions in surface topography measurement: a roadmap](https://doi.org/10.1088/2051-672x/3/1/013001)

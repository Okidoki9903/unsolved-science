# Matching the dimensionality of directed-percolation comparisons

The source reviews whether subcritical shear-flow transition falls in the directed-percolation class and tabulates the order-parameter exponent for a quasi-one-dimensional and a spatially extended Taylor–Couette experiment beside the DP values of matching dimension. It also raises the possibility that channel flow passes through a (1+1)D stage and a (2+1)D stage, so whether a measured β can tell the two dimensionalities apart is a question the source itself makes material.

The limited inference is that, at the stated errors, each measured exponent is compatible with the DP value of its own dimension and far from the other. Because the exponent and critical Reynolds number are fitted together and no other exponents are tested here, this checks consistency of one tabulated quantity and does not establish the universality class.

## Reproduce

Run with Python 3.

```python
meas = {'quasi-1D TCF': 0.28, 'TCF': 0.59}       # beta, Table 1
dp = {'(1+1)D DP': 0.276, '(2+1)D DP': 0.583}   # beta, Table 1
err = 0.03                                      # stated error on both measurements
for m, b in meas.items():
    for d, v in dp.items():
        print(m, 'vs', d, 'residual/stated error:', round((b - v)/err, 3))
```

Output:

```text
quasi-1D TCF vs (1+1)D DP residual/stated error: 0.133
quasi-1D TCF vs (2+1)D DP residual/stated error: -10.1
TCF vs (1+1)D DP residual/stated error: 10.467
TCF vs (2+1)D DP residual/stated error: 0.233
```

[Spatio-temporal intermittency and phase transition in the subcritical transition of shear flows: Current status and open problems](https://doi.org/10.1360/sspma-2024-0202) · [Accessible full text](https://www.sciengine.com/doi/pdf/B4295F38F0DC4753BDA73B458B1A35EB)

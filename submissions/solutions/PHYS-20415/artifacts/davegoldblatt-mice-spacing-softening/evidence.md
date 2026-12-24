# MICE particle spacing versus softening length

Fosalba and colleagues list the MICE-GC parameters in Table 1. Dividing the box side by the number of particles per axis gives 0.75 h⁻¹ Mpc. Converting the 50 h⁻¹ kpc softening into the same unit gives 0.050 h⁻¹ Mpc. The ratio is fifteen. The table also provides MICE-IR with the same box and softening and 2,048 particles per axis, for which the corresponding ratio is thirty. Thus doubling the sampling in each dimension can halve the spacing while leaving the softening unchanged. The paper's tests of clustering across runs are needed to establish accuracy for a statistic.

## Reproduce

Run with Python 3.

```python
for n in (4096,2048):
    d=3072/n
    print(n,d,d/.05)
```

Output:

```text
4096 0.75 15.0
2048 1.5 30.0
```

[The MICE grand challenge lightcone simulation – I. Dark matter clustering](https://doi.org/10.1093/mnras/stv138) · [Published full text, section 2 and Table 1](https://academic.oup.com/mnras/article/448/4/2987/956414)

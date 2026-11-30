# Mass cut implied by a twenty-particle MICE halo

Paper II separates poorly resolved from well resolved haloes and reports that resolution can shift the large-scale clustering amplitude of poorly resolved haloes at the several-per-cent level. It also notes that bias depends weakly on mass below a few 10^12, which is where cuts of tens to about a hundred MICE-GC particles fall. The quoted pairing of a mass threshold with particle counts in each run fixes the MICE-GC particle mass from the excerpt itself.

The calculation shows only where the synthetic particle-count cuts sit relative to the approximate M* scale: one below it and two above. It does not show which cut gives converged clustering, and it does not describe the selection used for the published catalogue. Comparisons between runs should be made at fixed physical mass, as the proposal states.

## Reproduce

Run with Python 3.

```python
m_p = 2.93e10   # h^-1 Msun, MICE-GC particle mass (Paper I, as supplied)
print('excerpt check, 1.83e13/625 =', 1.83e13 / 625)
for n in [20, 50, 100]:   # SYNTHETIC particle-count cuts, not used by the paper
    print(n, n * m_p, n * m_p / 1e12)
```

Output:

```text
excerpt check, 1.83e13/625 = 29280000000.0
20 586000000000.0 0.586
50 1465000000000.0 1.465
100 2930000000000.0 2.93
```

[The MICE Grand Challenge lightcone simulation – II. Halo and galaxy catalogues](https://doi.org/10.1093/mnras/stv1708) · [MICE I simulation parameters](https://academic.oup.com/mnras/article/448/4/2987/956414) · [Accessible full text](https://arxiv.org/pdf/1312.2013)

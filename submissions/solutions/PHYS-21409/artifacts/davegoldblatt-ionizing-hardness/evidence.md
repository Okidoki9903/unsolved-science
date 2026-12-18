# A difference in helium-ionizing photon output at matched hydrogen output

The review's Table 2 lists hydrogen-ionizing and He II-ionizing photon rates for selected hot stars, as logarithms, together with a separate lower-case flux column. Two observed Wolf-Rayet stars have identical tabulated hydrogen-ionizing rates but He II-ionizing rates that differ by 7.7 in the logarithm. Forming the He II to H I ratio per star uses only the upper-case rate columns and avoids mixing them with the flux column.

The supported inference is that, as tabulated, stars with the same hydrogen-ionizing output can differ by many orders of magnitude in hard ionizing output. This matches the source's cautious remark that hot Wolf-Rayet stars with comparatively weak winds could in principle supply hard ionizing photons. It does not establish the cause for these two objects, and it does not extend to populations or to the two theoretical model rows in the same table.

## Reproduce

Run with Python 3.

```python
# Table 2 log10 rates as extracted (one decimal): both rows log Q(H I) = 49.5
for name, he in (('BAT99 52 (WC4)', 40.4), ('SMC AB 10 (WN3)', 48.1)):
    print(name, 'Q(He II)/Q(H I) =', 10 ** (he - 49.5))
print('Q(He II) ratio WN3/WC4 =', 10 ** (48.1 - 40.4))
```

Output:

```text
BAT99 52 (WC4) Q(He II)/Q(H I) = 7.943282347242789e-10
SMC AB 10 (WN3) Q(He II)/Q(H I) = 0.03981071705534985
Q(He II) ratio WN3/WC4 = 50118723.36272756
```

[Open Questions in Massive Star Research across Cosmic Scales](https://doi.org/10.1017/s1743921325103670) · [Accessible full text](https://arxiv.org/pdf/2601.00373)

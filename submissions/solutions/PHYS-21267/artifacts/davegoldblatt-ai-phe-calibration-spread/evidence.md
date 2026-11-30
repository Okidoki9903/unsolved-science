# Age and overshooting differences across two AI Phe calibrations

The source fits the Ai Phe binary under two assumptions about surface microscopic diffusion. It reports an age of 4.70 Gyr (minus 0.14, plus 0.13) for the reference scenario and 4.62 Gyr (minus 0.06, plus 0.13) for the alternative. The overshooting parameter has a wide multi-modal distribution peaking near 0.10 in the first case and a sharp one peaking near 0.04 in the second. Its model grid samples beta from 0.00 to 0.28 in steps of 0.005.

The age shift of 0.08 Gyr is smaller than the quoted one-sided uncertainties and the intervals overlap, matching the paper's description of the age as robust. The beta peaks are a dozen grid steps apart, so the difference is not a grid-resolution artefact. This does not show which scenario is right and does not give a combined estimate, in line with the authors' statement that no unambiguous fit was obtained.

## Reproduce

Run with Python 3.

```python
# Published values from the abstract; asymmetric errors were sub/superscripts in the original
ref = (4.70, 0.14, 0.13)  # age Gyr, minus, plus: diffusion allowed to change surface [Fe/H]
alt = (4.62, 0.06, 0.13)  # diffusion effect on surface [Fe/H] assumed cancelled
d_age = ref[0] - alt[0]
lo = max(ref[0] - ref[1], alt[0] - alt[1])
hi = min(ref[0] + ref[2], alt[0] + alt[2])
print('age shift Gyr', round(d_age, 2), '| relative %', round(100 * d_age / ref[0], 1))
print('common interval Gyr', round(lo, 2), round(hi, 2), '| overlap', hi > lo)
b_ref, b_alt, step, b_max = 0.10, 0.04, 0.005, 0.28  # approximate peaks; grid step and range from the text
d_b = b_ref - b_alt
print('beta peak shift', round(d_b, 2), '| grid steps', round(d_b / step), '| fraction of grid range', round(d_b / b_max, 2))
```

Output:

```text
age shift Gyr 0.08 | relative % 1.7
common interval Gyr 4.56 4.75 | overlap True
beta peak shift 0.06 | grid steps 12 | fraction of grid range 0.21
```

[Stellar model calibrations with the Ai Phe binary system: Open questions about the robustness of the fit](https://doi.org/10.1051/0004-6361/202347541) · [Accessible full text](https://arxiv.org/pdf/2309.11837)

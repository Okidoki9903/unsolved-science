# Checking a kesterite efficiency from three reported device metrics

Table 1 of the review compiles open-circuit voltage, fill factor, short-circuit current density and total-area efficiency for kesterite devices with various back contacts. The caption says all four quantities describe the same device, so their product can be tested against the listed efficiency. For the first CZTSSe row the product is 12.62, with a rounding-only range of roughly 12.58 to 12.66, which overlaps the interval implied by a listed 12.6.

The inference is narrow. The four tabulated numbers for this row are mutually consistent if the measurement used 100 mW/cm2, the normalization used for this check; the implied irradiance for an exact 12.6% is about 100.2 mW/cm2. Because efficiency is defined from these quantities, the check cannot show whether the area basis or the measurement was correct. It only detects transcription or extraction faults.

## Reproduce

Run with Python 3.

```python
# Row [7] of Table 1 as extracted: VOC 541 mV, JSC 35.4 mA/cm2, FF 65.9 %, PCE 12.6 % (total area)
P_IN = 100.0  # mW/cm2 -- ASSUMPTION: irradiance is not stated in the excerpt
voc, jsc, ff, pce = 0.541, 35.4, 0.659, 12.6
calc = lambda v, j, f: v * j * f / P_IN * 100  # V * mA/cm2 = mW/cm2 -> percent
mid = calc(voc, jsc, ff)
lo = calc(voc - 0.0005, jsc - 0.05, ff - 0.0005)
hi = calc(voc + 0.0005, jsc + 0.05, ff + 0.0005)
print('recomputed PCE %.3f %% (rounding-only range %.3f..%.3f)' % (mid, lo, hi))
print('overlaps reported 12.55..12.65:', lo <= pce + 0.05 and hi >= pce - 0.05)
print('irradiance implied by exactly 12.6 %%: %.2f mW/cm2' % (voc * jsc * ff / pce * 100))
```

Output:

```text
recomputed PCE 12.621 % (rounding-only range 12.582..12.660)
overlaps reported 12.55..12.65: True
irradiance implied by exactly 12.6 %: 100.16 mW/cm2
```

[Back and front contacts in kesterite solar cells: state-of-the-art and open questions](https://doi.org/10.1088/2515-7655/ab3708) · [Accessible full text](https://iopscience.iop.org/article/10.1088/2515-7655/ab3708/pdf)

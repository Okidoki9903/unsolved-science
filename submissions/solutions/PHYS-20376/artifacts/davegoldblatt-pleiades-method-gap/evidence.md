# Pleiades distances compared within the same cited study

The source lists Pleiades distance determinations by method to argue that basic stellar quantities are less secure than commonly assumed, and it says luminosities and the distances deduced from them are the weakest link because they rest on photometric calibrations and reddening. A magnitude offset is therefore the natural unit for comparing a calibrated-photometry distance with an astrometric one, which makes the modulus conversion specific to this table.

The inference is limited to the two rows as printed: the ranges are disjoint, and any pairing of their endpoints gives an offset between roughly 0.16 and 0.37 mag. Because the table gives no definition of the ranges, the benchmark supports no probability statement and does not extend to PHOT versus HIP in general, since other row pairs in the same table touch or overlap.

## Reproduce

Run with Python 3.

```python
from math import log10
phot = (129, 134)  # pc, PHOT row, Pinsonneault et al. (1998) as tabulated
hip = (113, 120)   # pc, HIP row, same citation
print('min endpoint gap (pc):', phot[0] - hip[1])
print('min modulus offset (mag):', round(5*log10(phot[0]/hip[1]), 3))
print('max modulus offset (mag):', round(5*log10(phot[1]/hip[0]), 3))
```

Output:

```text
min endpoint gap (pc): 9
min modulus offset (mag): 0.157
max modulus offset (mag): 0.37
```

[Shaking the Pot of Modelling Tools: Some Open Problems in the Field](https://doi.org/10.1017/s1743921311026780) · [Accessible full text](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/EC471A7184A91F8D35F0D70855F78CB1/S1743921311026780a.pdf/div-class-title-shaking-the-pot-of-modelling-tools-some-open-problems-in-the-field-div.pdf)

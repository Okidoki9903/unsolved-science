# Surface and root-zone measurements can imply opposite rankings

The source abstract says soil moisture over large areas is estimated by in situ sensors, remote sensing and modelling, and that these data feed hydrological uses such as flood, landslide, precipitation and irrigation work. It gives no profile data, sensing depth or site values. The benchmark is therefore a labelled synthetic check on one thing the abstract makes material: different techniques may not observe the same quantity that a storage-based application needs.

The inference is limited to the stated geometry. With a 50 mm top layer over a 950 mm lower layer, a top-layer advantage of 0.15 m3/m3 is offset by a lower-layer deficit of only about 0.008 m3/m3. Nothing here shows that any real product or site has such profiles, or that any sensor samples exactly 5 cm.

## Reproduce

Run with Python 3.

```python
# SYNTHETIC profiles (not measured sites); layer depths are assumptions, not from the source
d_top, d_deep = 50.0, 950.0  # mm
A = (0.30, 0.10)  # volumetric water content (top, deep), m3/m3
B = (0.15, 0.25)
col = lambda p: d_top*p[0] + d_deep*p[1]  # mm of water
sA, sB, cA, cB = d_top*A[0], d_top*B[0], col(A), col(B)
print('top-layer storage mm:', round(sA, 2), round(sB, 2))
print('1 m column storage mm:', round(cA, 2), round(cB, 2))
print('rank reversal:', (sA > sB) and (cA < cB))
print('break-even deep contrast m3/m3:', round(d_top*(A[0]-B[0])/d_deep, 5))
```

Output:

```text
top-layer storage mm: 15.0 7.5
1 m column storage mm: 110.0 245.0
rank reversal: True
break-even deep contrast m3/m3: 0.00789
```

[Soil Moisture for Hydrological Applications: Open Questions and New Opportunities](https://doi.org/10.3390/w9020140)

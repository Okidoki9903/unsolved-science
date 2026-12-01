# Concentration thresholds change the sea-ice trend metric

The article's headline observations are all stated as September ice extent: a satellite-era decline of more than 11% per decade, years ranked by extent, and comparison with a 1979 to 1999 mean. It also lists observational uncertainty among possible reasons why the model ensemble trend is smaller than observed, and speaks of projected decreases in both mass and extent. Because the cited observations rest on extent, which under the NSIDC definition counts whole cells above a concentration threshold, how that metric responds to concentration changes is material to interpreting them.

The calculation shows that extent and area can diverge in either direction for hypothetical cells: a marginal cell crossing the threshold changes extent with area unchanged, and interior cells opening up reduce area with extent unchanged. It does not say whether, or by how much, the observed decline is affected by the threshold, and it makes no statement about thickness or mass.

## Reproduce

Run with Python 3.

```python
# SYNTHETIC grid cells; not observations. Cell size is hypothetical.
CELL_KM2 = 100
THRESH_PCT = 15  # extent threshold as proposed from the supplied NSIDC definition
def area_extent(conc_pct):
    area = sum(CELL_KM2 * c for c in conc_pct) / 100
    extent = CELL_KM2 * sum(c >= THRESH_PCT for c in conc_pct)
    return area, extent
cases = {'margin crossing': ([16, 90], [14, 92]), 'interior opening': ([90, 90], [50, 50])}
for name, (before, after) in cases.items():
    a0, e0 = area_extent(before)
    a1, e1 = area_extent(after)
    print(name, '| area km^2', a0, '->', a1, '| extent km^2', e0, '->', e1)
```

Output:

```text
margin crossing | area km^2 106.0 -> 106.0 | extent km^2 200 -> 100
interior opening | area km^2 180.0 -> 100.0 | extent km^2 200 -> 200
```

[Arctic sea-ice change: a grand challenge of climate science](https://doi.org/10.3189/002214311796406176) · [NSIDC definitions of sea ice extent and area](https://nsidc.org/learn/parts-cryosphere/sea-ice/quick-facts-about-sea-ice) · [Accessible full text](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/845FA37029045EFA928FE0301C46ADC5/S0022143000213324a.pdf/div-class-title-arctic-sea-ice-change-a-grand-challenge-of-climate-science-div.pdf)

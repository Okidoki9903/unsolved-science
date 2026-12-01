# North Atlantic midwinter storminess changes sign with the wind filter

At 250 hPa over 70–30°W and 25–65°N, January–February area-mean variance of 2–8-day meridional wind was **1.99% lower** than the mean of November and March. On the same ERA5 winds and months, half the mean squared 24-hour wind difference was **6.50% higher**. The calculation uses every complete winter from 2000–01 through 2020–21 in the selected window. Over the same five winters on a second grid, the two changes were −1.31% and +12.69%.

Applying the 24-hour difference **to the bandpassed wind itself** also reverses the sign. Its area-mean squared difference rises 4.76% on the coarser grid, while the variance of precisely that bandpassed wind falls 1.99%. Thus temporal weighting within the filtered signal is sufficient for the reversal in this comparison. Contributions from the shorter-period component add to it in the unfiltered difference.

The result gives a reproducible observational target for GEO-10006, building on the catalog audit that called for a named observable, region, season, and criterion. Earlier work identified different seasonal patterns across diagnostics and sectors, and documented a North Atlantic minimum in years with a strong jet. This comparison holds the reanalysis field, samples, sector, and pressure fixed while changing the measurement. The calculation estimates a seasonal contrast in ERA5 and leaves causal effects of jet intensity, baroclinicity, ocean temperature, and orography open. [Hoskins and Hodges (2019)](https://doi.org/10.1175/JCLI-D-17-0871.1) · [Afargan and Kaspi (2017)](https://doi.org/10.1002/2017GL075136) · [Yang, Li et al. (2021)](https://doi.org/10.1029/2021JD034979)

## Matched diagnostics

The entries are changes from the shoulder mean to the midwinter mean. An area is the cosine-latitude-weighted mean of the box; the peak is the maximum over latitude after a zonal mean within the box. For the climatological changes, monthly diagnostics are calculated first, January–February and November–March pairs are each averaged with equal month weights, and then all selected winters receive equal weight.

| Same grid, sector and winter subset | 2–8-day meridional variance, area | 2–8-day meridional variance, peak | 2–8-day EKE, area | 24-hour meridional difference, area |
| --- | ---: | ---: | ---: | ---: |
| Atlantic 250 hPa, 21 winters | −1.99% | −2.23% | −0.94% | +6.50% |
| Atlantic 250 hPa, first 10 winters | +1.48% | +1.76% | +2.28% | +8.38% |
| Atlantic 250 hPa, last 11 winters | −5.01% | −5.57% | −3.74% | +4.86% |
| Atlantic 250 hPa, 5 matched winters, coarse | −1.07% | −3.71% | +2.92% | +12.55% |
| Atlantic 250 hPa, 5 matched winters, fine | −1.31% | −2.78% | +2.43% | +12.69% |
| Central Pacific 250 hPa, 21 winters | −18.68% | −23.14% | −16.85% | −15.93% |
| Central Pacific 850 hPa, 21 winters | +7.67% | +0.64% | +11.05% | +16.87% |

Three Atlantic winters of 21 change sign when switching between the two area-mean wind measures. In 2001–02 the contrast is −11.89% versus +7.73% on the coarse grid, with −10.71% versus +9.75% on the fine grid. In the central Pacific at 250 hPa, area versus peak aggregation changes the sign of the bandpassed variance contrast in four winters. In 2016–17 the area rises 17.39% and the peak falls 8.62%, using precisely the same filtered variance field. The coarser record shows 18 central Pacific winters with a decrease at 250 hPa and 10 with a decrease at 850 hPa. These counts describe the archived winters.

### Decomposing the Atlantic difference

Write `v = L + B + H`, with `L = LP8(v)`, `B = LP2(v) - LP8(v)`, and `H = v - LP2(v)`. `LP8` and `LP2` are the 8- and 2-day low-pass kernels used to construct the bandpass. For the centered 24-hour difference operator `delta`, the squared difference divided by two is the sum of the three component squares divided by two and the three pairwise products. The identity is checked at every sector-level cell and month before spatial averaging. The components overlap in frequency because the filters are finite, and the cross term accommodates that overlap.

The 21-winter North Atlantic change in half the squared difference is **+10.6684 m²/s²**. Its additive contributions in the same units are:

| Component | Midwinter minus shoulders | Percentage points of total shoulder mean |
| --- | ---: | ---: |
| Difference of bandpassed wind squared over two | +5.8857 | +3.5862 |
| Longer-period component | −1.0428 | −0.6354 |
| Shorter-period component | +6.1029 | +3.7185 |
| Sum of cross terms | −0.2773 | −0.1690 |
| Total | +10.6684 | +6.5003 |

The unweighted bandpassed variance decreases from 125.2750 to 122.7778 m²/s². The variance diagnostic computed after 24-hour differencing of that same bandpassed series increases from 123.6151 to 129.5008 m²/s². For a sinusoid of frequency `f` cycles per day, the differenced square divided by two multiplies its variance by `1 - cos(2 pi f)`. The multiplier is 2 at a two-day period and about 0.293 at eight days. This provides a direct mechanism for disagreement between temporal observables within the nominal passband. The atmospheric sources of those different seasonal changes remain open.

## Source, methods and replay

- **Source and sampling.** WeatherBench 2’s 6-hour ERA5 conservative regrids at 64 × 32 and 128 × 64. The verified time coordinate runs from 1959-01-01 00:00 through 2021-12-31 18:00 UTC. Analysis uses U and V at 250 and 850 hPa, with continuous October 15 through April 16 input for every analyzed winter. The five finer-grid start years are every fourth year from 2001 through 2017. Both grids derive from ERA5 and serve as a resolution sensitivity. [WeatherBench 2 data guide](https://weatherbench2.readthedocs.io/en/latest/data-guide.html) · [ERA5 source paper](https://doi.org/10.1002/qj.3803)
- **Sector geometry.** Grid centers in 25°N inclusive to 65°N exclusive and longitude sectors [160°,200°) central Pacific, [290°,330°) Atlantic, [140°,180°) western Pacific and [180°,220°) eastern Pacific. Longitudes are east-positive from 0° to 360°. The boxes use all included cells. Longitude means weight equally and area means use cosine latitude weights. Within a box the monthly jet diagnostic in `monthly.csv` is the peak of the zonal profile of monthly mean U on those same latitudes.
- **Temporal kernels.** Two symmetric 129-point Lanczos low-pass kernels span 16 days on either side, using cutoffs at 2 and 8 days and individually normalized DC gain. Their difference defines the bandpass. November, January, February and March have full filter support. Per-cell EKE is half the sum of squared bandpassed U and V. The other wind diagnostic is half the squared difference between the observations 12 hours before and after each sample center. Squared quantities are averaged within each month before spatial aggregation. [Duchon (1979)](https://doi.org/10.1175/1520-0450(1979)018%3C1016:LFIOAT%3E2.0.CO;2)
- **Check.** The byte manifest fingerprints 560 source objects, about 6.29 GB in total. The derived CSV contains 832 month-sector-level rows. Direct time-domain convolution and separate spatial aggregation reproduce 84 monthly quantities across the two grids for Atlantic 2001–02 and the coarse central Pacific for 2016–17. The largest observed absolute difference from the FFT implementation was 3.41 × 10⁻¹³ m²/s².

```sh
python -m pip install numpy scipy numcodecs
python analyze.py --cache /path/to/local/era5-cache --output /path/to/results.json
python crosscheck.py --cache /path/to/local/era5-cache --results /path/to/results.json
python summarize.py /path/to/results.json --export /path/to/replayed-tables
```

Compare the replayed manifest and monthly table with `inputs.sha256` and `monthly.csv`. The CSV rounds to eight decimal places. Contains modified Copernicus Climate Change Service information (2000–2021). Neither the European Commission nor ECMWF is responsible for any use that may be made of this information. [Source license](https://storage.googleapis.com/weatherbench2/datasets/era5/LICENSE)

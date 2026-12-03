# Three recovery measures disagree at 1,000–3,000 metres

In the archived UVic model, year 2501 has **1.32 percentage points less aragonite-undersaturated water** in the high-overshoot run than in the low-emissions reference at 1,000–3,000 m. Over the same depth band the overshoot run's mean pH is still **0.0113 lower**, and **31.1% of the band volume** has local pH more than 0.02 lower than the matching reference cell. Thus a band mean and a mineral-saturation threshold can give different answers about the same model recovery.

The comparison answers a specified version of [GEO-10009](https://unsolvedscience.org/problems/#GEO-10009), using Li et al.'s UVic ESCM v2.9 runs for RCP/EXP2.6 and RCP8.5-CDR15. Both release no net CO₂ after their archived switch at the start of 2306. The study reports contrasting surface and whole-ocean responses near year 2300. The results below extend the comparison to global depth bands, cellwise aragonite thresholds, and the late centuries of the archived runs. [Study](https://doi.org/10.1029/2020GL088507) · [Model output](https://doi.org/10.20383/101.0248)

## Differences relative to the contemporaneous low-emissions run

Each model year labels a ten-year averaging window. Atmospheric CO₂ and the model's own global surface pH are also available as annual statistics. The table gives the overshoot run minus the reference. The final column compares absolute fractions of the 1,000–3,000 m band with aragonite saturation below 1.

| Model year | Atmospheric CO₂ (ppm) | Model surface pH | Mean pH at 1,000–3,000 m | Undersaturated volume at 1,000–3,000 m (percentage points) |
| ---: | ---: | ---: | ---: | ---: |
| 2301 | −54.29 | +0.03232 | −0.05251 | +6.97 |
| 2401 | −23.27 | +0.01987 | −0.02631 | +0.60 |
| 2451 | −19.45 | +0.01682 | −0.01760 | −0.78 |
| 2501 | −16.93 | +0.01480 | −0.01133 | −1.32 |
| 2601 | −13.67 | +0.01214 | −0.00361 | −1.69 |
| 2701 | −11.68 | +0.01060 | +0.00101 | −1.99 |
| 3001 | −9.09 | +0.00884 | +0.00758 | −1.95 |

With a tolerance of 0.02 pH units on the deep-band mean, 2451 is the first archived sample after 2301 inside tolerance that remains inside at all later samples. Tightening the tolerance to 0.01 moves this date to 2601. A cellwise criterion requiring at most 5% of the band to have pH more than 0.02 below its matched reference first holds at 2601 and continues to hold at the later sampled dates. The analogous comparison using within one percentage point of the reference undersaturated volume holds in 2401 and 2451 before failing again at 2501. Sample spacing ranges from ten to 100 years. These dates establish the classifications at the available sample times.

At 2501, 1.48% of the band is undersaturated in the reference and saturated in the overshoot run, while 0.15% changes the other way. The two directions account for the net −1.32 percentage points. In the sensitivity calculation, using a different set of carbonate dissociation constants and 50 μmol/kg silicate, the three headline values are −1.29 percentage points, −0.0111 pH, and 29.6% of volume, respectively.

The comparison against the archived 1755 historical snapshot produces a different conclusion. The overshoot run at 3001 remains **0.0853 pH units below** that benchmark at 1,000–3,000 m, with **13.67 percentage points more** undersaturated volume. The low-emissions run remains 0.0929 pH units below the same benchmark in that band. The two paths can converge toward each other while both retain an absolute acidification anomaly.

## Computation

The replay reads 27 archived gridded snapshots and four annual-statistic files. It preserves the model's 100 × 100 horizontal grid, 19 depth layers and 87,307 wet cells per snapshot. Band volume is tracer-cell area multiplied by the overlap between its depth edges and the selected band. Mask, coordinates, cell area and layer boundaries are identical for the matched scenarios. The 42 model wet columns with missing archived surface pH are excluded from the surface pH comparison in both calculations. The independently archived annual model surface mean agrees with the spatial aggregate to within 0.0001 pH units for every matched ten-year window.

Carbonate chemistry below the surface is reconstructed from the archived total alkalinity, dissolved inorganic carbon, phosphate, potential temperature and salinity. The calculation uses TEOS-10 pressure, temperature and density with reference salinity as an approximation to absolute salinity. PyCO2SYS uses the total pH scale and carbonic acid constants option 10 in the main calculation. Silicate is set to zero because the archive provides no silicate input. The sensitivity uses option 14 and 50 μmol/kg silicate at the three specified comparison dates and the historical snapshot. Across the primary scenarios the calculated top-layer pH difference between pathways matches the archived surface pH difference within 0.00024 pH units. The absolute calculated top-layer values have an offset of about 0.009 at the dates highlighted above. The calculations operate on averaged model fields, and the deep diagnostics are specific to this diagnostic implementation and model. [PyCO2SYS](https://doi.org/10.5194/gmd-15-15-2022) · [TEOS-10 Gibbs SeaWater functions](https://www.teos-10.org/pubs/gsw/html/gsw_contents.html)

## Replay

The source archive is CC BY-NC-ND 4.0. The replay downloads unchanged public byte ranges from the source and publishes only aggregate calculations and input checksums. The four annual-file hashes also match the repository's published checksums. A Python 3.12 environment with the pinned packages suffices. The download is approximately 125 MB, and the data server must support HTTP Range reads.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python fetch_uvic.py cache
(cd cache && shasum -a 256 -c ../input-sha256.txt)
OPENBLAS_NUM_THREADS=1 .venv/bin/python analyze_uvic.py cache > actual.json
cmp results.json actual.json
```

The existing catalog audit identifies the missing scenario and recovery endpoint. This replay supplies a reproducible comparison and reports both absolute and relative recovery, including their sensitivity to the threshold and depth band. [Prior catalog audit](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/GEO-10009/0jz-spec-audit-acidification-recovery-path-free.json)

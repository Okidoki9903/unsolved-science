# Do historical boreal forest ring margins coincide with local canopy-height minima?

The survey identified eight ring crossings independently of lidar. In Ontario forest inventory lidar collected in 2018 and 2019, one of the eight had a lower median canopy surface than both adjacent flanks. An alternative registration using the two nearest mapped stations gave zero of eight. This constrains the use of a canopy-height minimum as a field locator at Bean and Thorn North. Vegetation tone, crown spacing, and height describe different properties.

## Statement and prior art

GSC Open File 3708 reports more than 800 rings mapped in northern Abitibi. Its Figure 4 plots 641 digitized rings at regional scale. Figure 5 marks photographs containing at least one ring. Neither figure supplies sampling coordinates for metre-scale comparisons across narrow rims. The inventory describes repeat aerial photographs 26 years apart and a seven-ring field study in Quebec. The later research paper examines tree ages, productivity, mortality and soil profiles. These observations and audit #369's proposed discriminants are prior art. [GSC inventory](https://doi.org/10.4095/210206) · [Quebec field study](https://doi.org/10.1139/b01-022) · [Merged audit](https://github.com/Okidoki9903/unsolved-science/pull/369)

For the two Ontario rings, Brauneder's field archive supplies the historical crossing locations and local habitat descriptions. Its Table 1 and Figures 8 and 9 precede the lidar acquisitions. Publications on these rings examined geochemistry, microbiology and geophysics. We found no published use of the FRI canopy tiles and these eight fixed crossings for the two-flank test. The online project search reported arXiv 403, OpenAlex and Semantic Scholar 429, and Grokipedia 404. The local optional index contained zero entries. Direct literature, source-paper and project searches supplemented those checks. Upstream card, location and author searches identified audit #369. There was no card match in the verified results, milestones or Graveyard feeds, and the project claims check reported the card free. [Field archive](https://ruor.uottawa.ca/handle/10393/23205) · [Geochemical transects](https://doi.org/10.1144/geochem2015-360) · [Thorn North follow-up](https://doi.org/10.1080/01490451.2023.2286505)

## Method

The sampling unit for description is a historical crossing, with four nested in each ring. We used all four crossings per ring and chose their geometry before evaluating canopy effects. The primary contrast subtracts the mean of two flank medians from the archived rim median, all in metres. A strict local minimum requires the rim median to be below each flank separately. The site estimate weights its four crossings equally.

We registered Figures 8 and 9 to their NAD83 UTM zone 17N ticks. In each crossing, four mapped sampling stations with known distances along the transect determine a straight line by least squares. One additional station checks position. The independent location check missed by 0.51–0.81 m across the eight crossings. This measures transcription and local fit. The author's larger boundary uncertainty is about 5 m, rising to 7.5 m at Bean SW and 10 m at Thorn North E. The Bean air photo itself was tied to a Landsat image of unknown absolute accuracy. Surveyed points were better located. The supplementary CSV files identify the printed axes, signed station distances, pixel coordinates and edge limits. Use the native embedded JPEGs in PDF pages 27 and 28 (one-based) to inspect the map pixels. Table 1 is on PDF page 31. Appendices 1 and 2 list the field stations.

The Ontario NAD83 to CSRSv3 grid (EPSG operation 9110) supplies the horizontal shift to the native lidar grids. The tiles identify NAD83(CSRS), with limited realization metadata. We use the original 0.5 m GeoTIFFs. The Bean tiles are from 2019 and the Thorn North tiles from 2018. Each plot spans the reported rim width (18–28 m) along the transect. Two strips, 12–32 m on either side of the line, avoid its central survey corridor. The control plots repeat the footprint 40 m inward and outward on the same transect. Data acquisition, local slope direction, footprint and vicinity are thus shared. Ground substrate and water conditions can still change over this distance. Plot membership uses cell centres. Every plot had 100% valid cells. [Ontario field inventory lidar](https://data.ontario.ca/en/dataset/forest-resources-inventory-leaf-on-lidar) · [Transformation grid](https://cdn.proj.org/ca_nrc_ON83CSv1.tif)

The archive describes black spruce at three Bean crossings and a tamarack–cedar swamp at SW. The soil observations near the reference and flanks at Bean and the Thorn North north–south line are principally clay. On the Thorn North west line the field stations cross sand and clay. The eastern side crosses an esker sector with greater registration uncertainty. Local controls capture the vegetation immediately adjacent to a crossing. They do not establish that rooting-zone moisture, stand history, and species are equal across all three plots.

## Measurements

| Ring and crossing | Inner flank (m) | Rim (m) | Outer flank (m) | Rim minus mean flanks (m) |
| --- | ---: | ---: | ---: | ---: |
| Bean SW | 5.865 | 4.977 | 4.114 | −0.013 |
| Bean NE | 2.677 | 3.174 | 0.590 | +1.540 |
| Bean SE | 2.123 | 1.861 | 1.510 | +0.045 |
| Bean NW | 1.950 | 2.781 | 4.362 | −0.375 |
| Thorn North N | 1.389 | 1.669 | 1.878 | +0.035 |
| Thorn North S | 1.474 | 1.634 | 3.750 | −0.978 |
| Thorn North E | 1.976 | 2.056 | 2.743 | −0.303 |
| Thorn North W | 0.863 | 0.838 | 1.684 | −0.435 |

Bean averaged **+0.299 m** and Thorn North **−0.420 m**. The only strict local minimum, Thorn North W, was just 0.025 m below the inner flank. Shifting the complete comparison by −10, −5, +5 or +10 m along the outward axis gave site contrasts from −0.035 to +0.518 m at Bean and −0.409 to +0.133 m at Thorn North (−0.420 m including the nominal placement). Repeating the full contrast at two off-rim positions 100 m inward and outward gave −0.247 and −0.302 m at Bean, and −0.218 and +0.293 m at Thorn North. Those comparison positions can have their own habitat gradients.

Removing Bean SW gave +0.403 m across the other three crossings. Removing the substrate-transition and less certain west and east crossings at Thorn North gave −0.472 m at the two remaining crossings. The signs of these averages alone do not establish a two-sided minimum. The complete data are in contrasts.csv, including every flank, registration shift, held-out station residual, and pixel denominator.

## Reproduction

Use Python 3.13, GDAL with Zstandard GeoTIFF support, PROJ and the versions in requirements.txt. From this folder, run the commands below. The first command downloads original, checksum-verified source tiles and the transformation grid to a writable cache. The thesis is publicly readable from its repository. Only the measurements transcribed from it are distributed here.

```sh
python3 canopy.py ./cache --fetch --out /tmp/ring-contrasts.csv
cmp contrasts.csv /tmp/ring-contrasts.csv
python3 verify_geometry.py ./cache
python3 verify_geometry.py ./cache --interpolate
```

The second implementation fits the map in closed form and rasterizes OGR polygons on a native GDAL mosaic. It checks 168 medians and their valid and total cell counts. A separate run registers each crossing to its two nearest bracketing stations, including unused stations. That produced +0.309 m at Bean and −0.403 m at Thorn North, with zero crossings below both flanks.

## Limits and prospective test

These two road-accessible, intensively studied rings form a selected sample. The data cover narrow patches at eight positions. Dense pixel sampling adds precision to their description. It supplies no independent replication among rings. No population interval or pixel-level significance test is warranted. Terrain, historic cutting, roads, growth since mapping, and boundary placement can affect the contrasts. LiDAR measures canopy surface height. Tree ages, deaths, stem density, species, water table, radial motion and origin require other observations.

A new leaf-on survey can repeat exactly these fixed footprints, with field control points and an independently calibrated canopy surface. The attached prediction is that fewer than four of the eight crossings will be strict two-flank minima in that survey. The historical lidar provides the reason to test this prediction. Its future outcome is open.

# Spatial overlap between two Iapetus ridge studies

An overlay of the published figures yields **nine common crater IDs** within 10° of Iapetus's equator and 2° in longitude of a colored topographic profile mark from the earlier ridge survey. Eight are between approximately **186°E and 229°E**. The ninth is near **297°E**. This spatial comparison uses a fixed geographic window and measures overlap between the published figures. The 2026 paper applies its own crater selection when testing fracture orientations adjacent to the ridge. [Lopez Garcia et al., Figure 1](https://arxiv.org/abs/1404.2337), [Beddingfield et al., conference Figures 2 and 3](https://www.hou.usra.edu/meetings/lpsc2026/pdf/1325.pdf#page=2), [2026 journal article](https://doi.org/10.1016/j.icarus.2026.117240)

## Matched geography

The 2014 study measured 506 profiles from eight imaging footprints in dark terrain. Its Figure 1 plots recognizable cross sections in six colors and profiles without a discernible shape in white. Three small image footprints are omitted from that map. We extract the colored marks from the author's original PNG, counting raster columns with saturated pixels near the equator. Because several profiles may project onto one column, we use the column locations only as longitude support. The default mask finds **225** columns. Looser and stricter masks find 234 and 214, respectively, and give the same nine crater IDs for the default geographic window. [2014 paper and source figure](https://arxiv.org/html/1404.2337v1)

The 2026 conference report identifies 55 polygonal craters among 595 analyzed, and describes a separate comparison of craters immediately beside the ridge. We transcribed 23 equatorial or boundary markers identified by ID in both conference maps. Figure 2 displays decreasing west longitude along its horizontal axis and latitude vertically, even though the printed axis names are interchanged. Figure 3 uses increasing east longitude and latitude. The replay calibrates each raster separately using its labeled ticks. The points file holds paired pixel readings and the results file gives derived coordinates for both readings. [2026 conference Figures 2 and 3](https://www.hou.usra.edu/meetings/lpsc2026/pdf/1325.pdf#page=2)

With a 2° longitude buffer, the overlap is:

| Latitude band | Figure 2 | Figure 3 | Shared IDs |
| --- | ---: | ---: | ---: |
| ±5° | 1 | 4 | 1 |
| ±10° | 9 | 9 | 9 |
| ±15° | 11 | 11 | 11 |
| ±20° | 16 | 16 | 15 |

At ±10°, tightening the longitude buffer from 2° to 1° removes crater 9 from the Figure 2 result. Adding a quarter-degree interior margin in both dimensions leaves seven IDs that meet the 10° and 2° limits in both figures. Two illustrated markers well away from the matched profile longitudes also have appreciably different plotted latitudes. Crater 7 reads approximately 18.1°S in Figure 2 and 12.9°S in Figure 3. Crater 8 reads approximately 14.3°S and 5.9°S. Their plotted longitudes agree within 2°. These comparisons use raster centers and leave the authoritative coordinates to the underlying crater catalog.

A ridge-wide fracture prevalence estimate would require the effective imaging coverage, the full topographic sample including the omitted footprints and white marks, and the eligible nonpolygonal craters. The overlap here uses all of the colored profile marks visible in the source figure.

## What the published slope table can establish

Lopez Garcia et al. compare steep ridge faces with estimates of the angle of repose. For the triangular class they give north-face absolute slopes with a minimum of 3.8°, a mean of 15.2°, and a maximum of 29.4°. South-face magnitudes have a minimum of 2.7°, a mean of 16.5°, and a maximum of 38.8°. For nonnegative slope magnitude $X$ with reported minimum $m$ and mean $\mu$, the fraction with $X\ge 25^\circ$ is at most $(\mu-m)/(25-m)$. This follows by applying the mean bound to the shifted nonnegative variable $X-m$. The printed central values give upper bounds of **53.8% north** and **61.9% south**. If both margins use the same complete paired profiles, the fraction of profiles whose two faces both reach 25° is at most 53.8%. A pairing or a reliable fraction cannot be recovered from these marginal summary statistics alone. The study's reported approximate fraction from the underlying profiles is a different input. [2014 paper, Table 1 and discussion](https://arxiv.org/html/1404.2337v1)

Two other entries in the archived Table 1 require clarification for a replay of the full table. The crowned south-flank printed mean is +6.3° while the printed maximum is +4.3°. The saddle south-face mean is +14.6° but its printed range is entirely negative. Each mean lies outside its own printed range under the stated sign convention. The calculations above use the internally consistent triangular face entries.

## Reproduction

Run the following with Python and Pillow in the artifact directory.

~~~sh
curl -fsSL https://arxiv.org/src/1404.2337v1 -o ridge-source.tar.gz
python3 analyze.py ridge-source.tar.gz > reproduced.json
diff -u results.json reproduced.json
~~~

The original ridge PNG is SHA-256 checked during replay. The crater source is page 2 of the linked 2026 conference PDF, SHA-256 3fa3e16f68b3f3186b534500d99c4032a37623277848f84c348f70abdaaeb34c. Its embedded Figure 2 is 1,011×526 pixels and Figure 3 is 790×457 pixels. Pixel origins are the upper-left corners. The integer masks and rational axis transformations reproduce the reported membership from the archived point readings.

# Comparing sediment-cover and cover-transition hotspots in a meandering flume

Fernández, Parker and Stark mapped two proxies for potential bedrock abrasion across seven sediment-bearing runs in the Kinoshita flume. Figure 14 uses $p_c(1-p_c)$, where $p_c$ is a local average of alluvial cover. Figure 15 counts exposed-to-covered transitions between images taken 10 seconds apart. The authors discussed mismatches between their maps and used the 0.46 and 0.54 reach-average cover conditions to illustrate why a reach-wide $p_c(1-p_c)$ can conceal differences. This analysis measures how much the mapped hotspots differ at the scale of the embedded map pixels. [Fernández, Parker and Stark (2019), Sections 2.7 and 4.2](https://esurf.copernicus.org/articles/7/949/2019/)

## Exact counts on the published maps

I compared 2,507,782 channel pixels across the seven runs. Each figure has 25 ordered color classes. The table treats classes 20–24 as hotspots in each figure. The last column gives the highest attainable recall of Figure 15 hotspots from a Figure 14 ranking at the same number of pixels, even with ties resolved using the Figure 15 labels.

| Run cover label | Channel pixels | Fig. 14 hotspots | Fig. 15 hotspots | Both | Best same-budget recall |
|---|---:|---:|---:|---:|---:|
| 0.19 | 359,574 | 9,406 | 22,272 | 9,189 | 97.32% |
| 0.27 | 356,791 | 26,202 | 9,523 | 4,504 | 21.09% |
| 0.38 | 356,791 | 41,777 | 6,562 | 3,518 | 23.29% |
| 0.46 | 356,791 | 39,985 | 3,811 | 1,807 | 20.55% |
| 0.54 | 356,596 | 42,809 | 15,582 | 7,311 | 21.06% |
| 0.72 | 358,067 | 52,901 | 13,650 | 6,568 | 20.92% |
| 0.79 | 363,172 | 45,502 | 7,613 | 3,778 | 20.62% |

The 0.46 and 0.54 reach-average labels both give $p_c(1-p_c)=0.2484$. Their transition maps show 3,811 and 15,582 hotspot pixels, respectively, a 4.09-fold difference in runs with almost the same pixel area. Best same-budget recall is at most 23.29% in six of seven runs. The unusually high recall for 0.19 persists across the five tested thresholds, while the other runs stay below 29%. Jaccard overlap and the attainable recall intervals at all five thresholds are in the results file. [Figure 14](https://esurf.copernicus.org/articles/7/949/2019/esurf-7-949-2019-f14-high-res.pdf) · [Figure 15](https://esurf.copernicus.org/articles/7/949/2019/esurf-7-949-2019-f15-high-res.pdf)

Every Figure 15 hotspot belongs to the Figure 9 transient-cover class at the chosen threshold. Among all positive-colored pixels in Figure 15, 20.76%–28.24% belong to one of Figure 9's two persistent classes. These classes allow rare observations in the opposite cover state. Keeping that distinction matters if a benchmark scores the presence of any detected cover transition. [Figure 9](https://esurf.copernicus.org/articles/7/949/2019/esurf-7-949-2019-f09-high-res.pdf) · [Fernández, Parker and Stark (2019), Section 3.3](https://esurf.copernicus.org/articles/7/949/2019/)

## Extraction and scoring

I read the embedded raster objects of Figures 9, 14 and 15 and matched each run using the labeled panel and PDF object names. For each run the three rasters have identical 1,296 × 1,944 alpha masks and pixel indexing. The unmasked pixels use the color palette of the corresponding figure. I read the color bars from bottom to top and assigned each opaque raster pixel to the nearest RGB palette color by squared distance. All assignments were unique and within squared distance 3. I counted the three codes jointly at every aligned channel pixel. No page screenshot or resampling enters the counts.

For equal-budget recall, take the number of Figure 15 hotspots as the pixel budget. Select as many highest-ranking Figure 14 pixels as that budget allows. Bins strictly above the selection cutoff enter in full. If $s$ places are left in the cutoff bin and it contains $h$ hotspots and $n$ non-hotspots, between $\max(0,s-n)$ and $\min(s,h)$ more hotspots are possible. Both bounds are reachable by a choice of ties. The method makes no independence assumptions about adjacent pixels.

Use these maps as a reproducible check of hotspot scoring in GEO-10005, with transition detection and bedrock wear treated as different targets. The article reports a transition proxy constructed from time-lapse images, and this audit uses the plotted color bins. It cannot measure unobserved impacts between frames, recover the unrounded values behind the bins, or estimate abrasion depth. The runs share one flume geometry at one discharge. These counts complement the existing catalog audit of steady-state topography. [Existing GEO-10005 audit](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/GEO-10005/jakeybakeypants-spec-audit-erosion-transport-equifinality.json)

## Replay

Run `python3 replay.py` to regenerate `results.json` from the frozen color-class counts. To recreate the CSV from the paper, download the three figure PDFs above as `fig9.pdf`, `fig14.pdf` and `fig15.pdf` and run `python3 replay.py --project-from-pdf DIRECTORY --projection COPY.csv`. Projection was tested with Python 3.12, pypdf 6.21.4, Pillow 13.0.0 and NumPy 2.3.5. The script verifies the three SHA-256 digests. The count projection is derived from figures licensed CC BY 4.0 by Fernández, Parker and Stark.

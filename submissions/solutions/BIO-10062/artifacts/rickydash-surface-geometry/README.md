# How surface openings scale in modern Paleodictyon traces

In 437 traces photographed at four occupied Aleutian stations, wider patterns had more visible openings, but their numbers generally increased more slowly than an area-based model predicted. After accounting for station and visual shape class, the fitted exponent was **0.88**. Its 95% interval was **0.69–1.07** when groups of 100 consecutive image numbers were resampled within stations. An exponent of one means that doubling width doubles predicted count. An exponent of two means it quadruples. The archive spans 1.20–2.52 cm in width and 7–31 openings. These results constrain models of the photographed surface geometry. The maker of the trace remains unidentified. [Original Aleutian study and data](https://doi.org/10.1038/s41598-023-34050-w)

![Trace-count slopes at four Aleutian stations and held-out error of four geometric predictions](surface-scaling.png)

## Do the same geometry rules work at a new station?

A station’s entire set of traces was held out from each fit. Intercepts were learned from the other three stations for each visual class. The source defined PM1 by an inner hexagonal pattern and PM2 by its irregular arrangement. The archive contained 248 PM1 and 189 PM2 traces. Width was the average of the largest and smallest dimensions. The four stations had 86, 22, 214 and 115 traces, so changing how stations are weighted can change which model scores best.

| Prediction of log opening count | Equal weight per station, RMSE | Equal weight per trace, RMSE |
|---|---:|---:|
| Constant count within each visual class | 0.246 | 0.219 |
| Count proportional to width | 0.232 | 0.225 |
| Count proportional to width squared | 0.314 | 0.326 |
| Exponent learned on the training stations | 0.248 | 0.239 |

The squared-width model exceeded the fitted model’s error by 0.065 natural-log units (95% spatial-block interval 0.039–0.111). The exception was the smallest station, where the squared-width model had the lowest error of the four. Fitted within-station exponents varied from 0.49 to 1.82. The data support several shallower predictions and give limited basis for choosing a universal exponent.

## Finite patterns, width uncertainty and coverage

Counts at the edge of a small lattice can depart from ideal area scaling. For the 248 traces with an inner hexagon, a finite triangular lattice with a central opening gave 0.243 held-out RMSE. Leaving the center empty gave 0.253, compared with 0.292 for pure area scaling, 0.221 for a fitted exponent and 0.194 for a fixed linear rule on the same traces. The two lattice calculations idealize the outside shape and allow one fitted spacing across training stations. Surface openings alone cannot establish the number or connectivity of buried tunnels.

Image measurement error could also flatten a slope. In a separate sensitivity calculation, an underlying slope of two would give the observed 0.88 if independent additive error in log width accounted for 56% of its within-group variance. This corresponds to an error SD of 0.075 log units. The archive supplies no repeat width measurements with which to assess that assumption.

The four occupied stations contained 385 distinct photo numbers, including photos with multiple traces. Across all six surveyed stations the paper reports 5,302 images covering 9,708 m², with zero recorded traces at two stations. The spatial intervals are conditional on the four occupied sites. A separate Clarion–Clipperton survey reported a mean maximum dimension of 45 mm (SD 16, n=841) and counted rows in a subset. The Aleutian dataset measures mean width and total openings, so the two studies do not supply a like-for-like external estimate of the exponent. [Aleutian survey](https://doi.org/10.1038/s41598-023-34050-w) · [Clarion–Clipperton survey](https://doi.org/10.1007/s12526-017-0636-0)

## Reproduction

With Python 3.13 and the pinned requirements, run the following commands. They retrieve three hash-pinned primary files and generate full station-level results, the figure and an independent verification receipt.

```sh
python -m pip install -r requirements.txt
python reproduce.py cache rerun
```

A separate implementation checks the 437 original records, the source’s six Table 2 means at their published truncated precision, finite-lattice fits and all 30,000 attempted bootstrap draws. Fourteen 50-image-block and 25 100-image-block draws omitted an entire station–class combination and were excluded as specified. The main protocol preceded the slope calculations. The width-error scenario was added after seeing the primary fit.

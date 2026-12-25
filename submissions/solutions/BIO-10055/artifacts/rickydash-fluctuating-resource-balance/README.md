# Can one fluctuating resource balance growth in seven freshwater algae?

Gallego and Narwani measured how 21 strains from seven freshwater algal species grew at ten levels of nitrogen, phosphorus and light. In their instantaneous growth model, all persisting species must have enough growth, averaged over the same resource history, to offset daily losses. We tested every group of the seven species against all possible patterns of fluctuation within a specified range. **The maximum compatible groups had three species for nitrogen, three for phosphorus and two for light** when the resource could fall to zero. These counts use the authors’ species-level growth curves and their common loss of 0.013 per day. [Original study](https://doi.org/10.1111/ele.14103) · [Published measurements](https://doi.org/10.5061/dryad.dz08kps0x)

| Resource | Interval from zero to highest tested level | Compatible pairs of 21 | Compatible triples of 35 | Compatible groups of four or more | Largest group if restricted to the measured interval |
|---|---:|---:|---:|---:|---:|
| Nitrogen, µmol L⁻¹ | 0–1,000 | 9 | 2 | 0 | 1 on 5–1,000 |
| Phosphorus, µmol L⁻¹ | 0–50 | 6 | 1 | 0 | 0 on 0.5–50 |
| Light, µmol photons m⁻² s⁻¹ | 0–250 | 6 | 0 | 0 | 2 on 0.25–250 |

All seven species can balance individually on each zero-based interval. On the interval from the lowest to highest tested phosphorus level, every fitted species already grows faster than the stipulated loss even at the lowest level. Actual environmental losses could be higher. We tested the full continuous intervals, including concentrations between assay levels. [All 762 group and interval checks](results/subsets.csv) · [Exact time distributions for compatible pairs](results/pair-witnesses.csv)

## When every pair can balance and the three together cannot

Under nitrogen limitation, some fluctuation pattern can balance each possible pair among *D. armatus*, *P. boryanum* and *S. linearis*. Yet at every positive nitrogen level, a weighted average of the first two species’ fitted growth rates exceeds the third’s by at least **7.9074%**. Averaging over time preserves that inequality. The corresponding light triple is *P. boryanum*, *E. elegans* and *C. microporum*, with a minimum excess of **6.2819%**. The two inequalities hold at every positive resource level, including above the laboratory maximum. [Pointwise proofs and exact fractional coefficients](proof.md) · [Numerical certificates](results/sharp-gaps.json)

![Growth curves relative to the third alga in each incompatible triple. The weighted average remains above one throughout.](results/growth-ratios.png)

At the published loss rate, at least one member of the nitrogen triple must miss growth balance by **0.00049443 per day**, even under the best choice of resource history. For the light triple the corresponding value is **0.00039589 per day**. Both are sharp. Explicit time distributions attain them. Equivalently, independently scaling the species’ fitted growth curves by at most **3.8033%** in either direction for nitrogen, or **3.0453%** for light, first permits exact balance at those thresholds. These percentages measure model sensitivity. [Sharp discrepancy and perturbation proof](proof.md)

## How far must the resource fluctuate?

For each compatible species-level triple, any balancing resource history must reach at least the listed peak in its support and extend at least as low as the listed floor. A distribution supported on precisely those two levels achieves both limits at once. The percentages are its shares of time at the high level.

| Resource | Species | Largest possible floor | Smallest possible peak | Time at peak |
|---|---|---:|---:|---:|
| Nitrogen | *P. boryanum*, *C. microporum*, *Oocystis* sp. | 0.007170 | 773.741 | 1.8460% |
| Nitrogen | *P. boryanum*, *Oocystis* sp., *E. elegans* | 0.001857 | 630.264 | 2.0693% |
| Phosphorus | *D. armatus*, *A. obliquus*, *S. linearis* | 0.002779 | 28.347 | 1.1098% |

Every one of these triples needs resource levels below those directly measured in the growth assays. Its two-level distribution is a constructive demonstration inside the extrapolated Monod model. The field experiment does not establish that the populations experienced those levels or followed those instantaneous responses. [Certified endpoints and weights](results/triple-ranges.json)

## What changes with the strain?

We independently refitted 63 strain–resource curves from **2,443 distinct measured wells**, using each reported well growth rate once. Means of the independently refitted parameters recover all six published-fit pair and triple counts in the main table. Individual strains tell a different biological story. Choosing one measured strain for each of the seven species gave the following counts of possible communities, with the resource permitted to reach zero.

| Resource | One-strain-per-species choices tested | Largest compatible group of two | Of three | Of four |
|---|---:|---:|---:|---:|
| Nitrogen | 192 | 87 | 105 | 0 |
| Phosphorus | 384 | 142 | 214 | 28 |
| Light | 384 | 300 | 84 | 0 |

The 28 phosphorus selections contain three distinct compatible four-strain combinations. For example, the four measured strains *D. armatus* 14, *A. obliquus* 31, *P. boryanum* 23 and *S. linearis* 25 all balance under one distribution. It assigns approximately 97.3754% of its time to zero phosphorus, 1.5074% to 0.355664 µmol L⁻¹ and 1.1172% to 14.358433 µmol L⁻¹. Each of the two incompatible species-average triples also had one individual-strain combination admitting exact balance. A nitrogen fit for *A. obliquus* strain 31 reached the zero half-saturation boundary. The individual-strain nitrogen comparison uses the other strain of this species. The choices reuse observed strains, so these counts carry no sampling-probability interpretation. [Per-well refit results](results/strain-fits.csv) · [Strain combinations](results/strain-sensitivity.json) · [All four-strain certificates](results/four-strain-witnesses.json)

## Model scope and replay

The test addresses a specific version of the plankton diversity paradox. A single, shared resource drives instantaneous Monod growth with fixed traits and a common loss. Passing the test gives a resource history on which those growth rates balance. Whether consumption produces that history, competitors can invade when rare, or losses vary by species requires additional information. Nutrient storage, multiple limiting resources, light–dark physiology and evolution can change the predictions. The published species parameters describe fitted laboratory responses. A species-level threshold computed from the mean parameters also need not equal the authors’ mean of individual strains’ thresholds. [Model and proofs](proof.md) · [Resource fluctuations in competition theory](https://doi.org/10.1086/283553)

Use Python 3.11 and the versions in requirements.txt. The download command verifies both original files against Dryad’s checksums. The analysis uses exact rational arithmetic for the published decimal fits, and for strain parameters after rounding to eight decimal places. It validates every species-level decision by a second route, checks positive distributions against the actual growth equations, and recreates the figure. The three Lean lemmas verify the mixture, averaging and mismatch steps of the sharp exclusion proof. [Formal lemmas](ResourceBalance.lean)

```sh
python -m pip install -r requirements.txt
python fetch.py data
python analyze.py data/DATA.zip replay
```

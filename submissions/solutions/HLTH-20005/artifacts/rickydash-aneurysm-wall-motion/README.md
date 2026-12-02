# How much aneurysm-wall motion can surface outlines reveal?

In a published simulation of a pressurized abdominal aortic aneurysm, **16.09% of the area-weighted squared outer-wall displacement was along the wall**. Even an ideal estimator that picked the best possible outward or inward distance at every point would miss 0.257 mm root-mean-square tissue motion. Total tissue motion was 0.641 mm root-mean-square. These values apply to one finite-element reference simulation based on a patient geometry. [Original dataset](https://doi.org/10.5281/zenodo.15477710) · [Data paper](https://doi.org/10.1016/j.dib.2025.111797)

Tracking the closest point on the deformed surface gave 0.261 mm root-mean-square vector error. A separate mathematical construction shows why matching the outline and even the local area change cannot establish tissue stretch. A disk of radius 5 mm can preserve both exactly while a small region stretches by **11.73%** and every point moves less than **0.298 mm**. The construction represents one admissible motion given those geometric observations. [Proof and example](proof.md)

![Simulated aneurysm outer wall colored by tangential motion, and reference-area distributions of tangential and total motion](wall-motion.png)

## Benchmark

The source model used quadratic hexahedra, fixed end boundaries and a pressure of 13 kPa. I extracted the 4,446 quadratic faces explicitly labeled as the exterior. At each surface location I compared the position of the same material point before and after pressurization. The original study used image registration and provided its labeled motion field to permit controlled verification of alternative methods. [Original kinematic study](https://doi.org/10.1016/j.jbiomech.2024.112484) · [Abaqus exterior face convention](https://docs.software.vt.edu/abaqusv2025/English/SIMACAEELMRefMap/simaelm-r-3delem.htm)

| Result | Full exterior | More than 5 mm from fixed end nodes |
|---|---:|---:|
| Total displacement, root-mean-square | 0.641 mm | 0.664 mm |
| Tangential displacement, root-mean-square | 0.257 mm | 0.266 mm |
| Fraction of squared displacement along the wall | 16.09% | 16.09% |
| 95th percentile of tangential displacement | 0.409 mm | 0.410 mm |
| 95th percentile of largest material stretch | 1.0382 | 1.0386 |

Surface integrals use nine quadrature points per exterior face, weighted by area in the reference state. Four and sixteen points gave tangential fractions of 16.0864% and 16.0865%. A nearest-surface comparison evaluated all 4,446 reference face centers. Refining the deformed surface from 35,568 to 142,272 triangles changed its root-mean-square vector error from 0.265 to 0.261 mm. [Complete benchmark results](results/result.json)

## Independent checks

The separately archived reference displacement field contained 49,530 labeled nodes. Using those vectors and a second interpolation formula gave a tangential fraction of 16.08654%. The maximum difference between the deck-derived nodal displacements and the original field across all nodes was 0.000018 mm. Searching every triangle for 24 test queries reproduced the accelerated nearest distances within 0.00000001 mm. Rigid motions and known affine stretches checked the strain calculation. [Verification results](results/verification.json)

Estimating wall strength or rupture risk requires additional measurements and validation. Image-registration methods that track internal texture also have access to information beyond the two exterior shapes used in this comparison. [Catalog problem’s biomechanics paper](https://doi.org/10.1016/j.jmbbm.2017.08.019)

## Reproduce

Use Python 3.11 and the pinned dependencies. The program uses only the two mesh decks and the labeled displacement field in the release’s ground-truth folder. Jamshidian and colleagues released the source data under CC BY 4.0. The finite checks in Lean use Mathlib v4.36.0. [Versioned source archive](https://zenodo.org/records/15477710)

```sh
python -m pip install -r requirements.txt
python fetch.py data.zip
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python analysis.py data.zip replay
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python verify.py data.zip replay
python twist.py replay
python plot.py data.zip wall-motion.png
lake env lean SurfaceMotion.lean
```

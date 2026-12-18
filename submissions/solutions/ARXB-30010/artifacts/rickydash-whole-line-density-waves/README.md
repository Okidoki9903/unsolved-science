# Can a group of animals travel as a single wave using symmetric perception?

In Wang and Salmaniw’s one-dimensional model, animals diffuse and move toward or away from the density of neighbors they perceive. All three proposed sensing rules can support a localized group on an otherwise uniform background. Every bounded nonconstant wave with well-defined densities far to the left and right has **equal positive background densities and speed zero**. Population expansion between two different densities would require another mechanism. [Original problem 49](https://arxiv.org/abs/2201.09150v3)

## What determines the size of a group

Let $a$ denote background density, $d$ diffusion, $\gamma$ attraction and $R$ sensing range. For all three kernels a group exists when $\lambda=\gamma a/d$ lies sufficiently close to 1 from below. Its excess peak density is approximately $3a(1-\lambda)$. Its width at half that excess scales as $3.5255\ell/\sqrt{1-\lambda}$, where $\ell$ equals $R/\sqrt6$ for uniform detection, $R/\sqrt2$ for Gaussian detection, and $R$ for exponential detection. The proof gives the next correction to the peak for each rule.

For exponential detection the whole existence range is exactly $0<\lambda<1$, with one shape up to translation. For example, at $\lambda=0.5$ the peak is **6.0091 times** background density and the full width at half the excess height is **2.8465 sensing ranges**. At $\lambda=0.9$ the peak is 1.3608 times background and the width is 10.1477 ranges. Under uniform detection, repulsion also supports a *periodic* stationary pattern at period $4R/3$, emerging at $\lambda=-3\pi/2$.

![Density profiles for exponential perception and measured first differences among the three perception rules](results/wave-shapes.png)

In the left panel the dotted line is the ambient density. In the right panel filled points come from full nonlinear numerical solutions, and open points give the limiting values from the proof.

## Evidence and scope

The mathematical argument covers fronts and pulses on the infinite line and the specified periodic branch. The front identity allows nonmonotone transitions and infinite total variation. Five exponential-kernel cases have rigorous interval brackets for the turning points. A separate boundary-value solver and integration of the original convolution check the pulse quadrature. For the small pulses, 12 kernel/parameter combinations were each solved on two meshes and domain sizes. The largest spatial-equation residual divided by $1-\lambda$ was below $4.6\times10^{-9}$. These computations check the formulas for model densities. Measuring animal behavior and determining the stability of the stationary groups are separate empirical and mathematical questions. [Proof and references](proof.md)

RPinho’s earlier catalog submission established a zero-speed principle and computed stationary patterns on a periodic grid. It explicitly left open the existence of fronts with distinct densities, rigorous pulse existence on the whole line, and repulsive uniform detection. The present results address those questions. Lean verifies the final contradiction between the two front balance relations. The analytical PDE, pulse existence, width, and periodic branch proofs are written in the proof file. [Earlier contribution](https://github.com/Okidoki9903/unsolved-science/pull/2236) · [Formal front contradiction](FrontBalance.lean)

## Reproduce

Install the packages in requirements.txt into a Python 3.11 environment and run the commands below from this directory. The source model, exact software versions, reported numbers, and file hashes are recorded in the manifest. All inputs to the numerical computations are the published equations and the parameters in the scripts.

```sh
python -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python check.py replay
```

The output JSON records the rational interval endpoints for the five log peaks, all pulse and wave-train checks, the 27 finite-window front checks, the small-amplitude peak corrections, and the two-grid comparisons. The figure uses those same records. Lean 4.36.0 with the catalog’s mathlib environment checks the formal component.

```sh
python3 tools/lean_check.py --require-compile path/to/FrontBalance.lean
```

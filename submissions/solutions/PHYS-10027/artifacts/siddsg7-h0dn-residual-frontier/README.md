# Minimum residual-preserving shifts in the published Local Distance Network

The published V00 fit gives H₀ = 73.4987536 km s⁻¹ Mpc⁻¹ and χ² = 117.5596817 for 119 effective degrees of freedom. Hold the design, covariance, and **every fitted residual** fixed. To move H₀ to 67.24, the fitted log H₀ coordinate must change by the magnitude-equivalent amount D = 5 log₁₀(73.4987536 / 67.24) = 0.1932613491 mag.

In the full network, all five direct megamaser equations must move by D. The smallest possible largest row shift is D, and seven altered rows suffice, including the two ladder Hubble-flow intercept equations. The minimum largest shift relative to a row's marginal standard error is 1.62325, set by the NGC 5765b direct megamaser equation.

Below, the magnitude cap and count apply to the 250 ladder equations only. The five megamaser equations are outside this cap and count. The target step remains D from the full V00 fit.

| Cap per ladder equation | Minimum changed rows | With all 13 group ties fixed |
|---|---:|---:|
| At least D (0.19326135 mag) | 2 | 2 |
| At least D/2 (0.09663067 mag) and below D | 60 | 60 |
| At least D/3 (0.06442045 mag) and below D/2 | 236 | 237 |
| Below D/3 | Infeasible | Infeasible |

Using the diagonal of the published covariance for marginal-error units, the ladder minimum is 1.43577, or 1.44738 with the group ties fixed. Holding every host-distance equation fixed raises it to 2.92441. Holding both host distances and Hubble-flow intercepts fixed raises it to 3.82190. These are bounds on the largest individual row shift in specified units. The covariance remains correlated and the bounds have no joint probability interpretation.

## Proof and checks

Write the observation model as y = Aβ + residual. An observation shift δ leaves the entire residual unchanged exactly when δ = Av, where v is the parameter shift. The same normal equations hold after the translation. This equivalence also holds with the released pseudoinverse because the fitted normal matrix is invertible. We reproduced its rank-183 covariance, with a 72-dimensional null space, and verified that projecting the design onto that null space gives entries below 4 × 10⁻¹⁵.

Multiplying the intercept and megamaser rows by 5 and changing coordinates for the two family absolute magnitudes and log H₀ turns all 255 rows into signed differences of two potentials, with a ground vertex for rows containing one parameter. Ground has potential 0 and the Hubble vertex has potential D. The script checks each row of this signed-incidence representation. A host distance runs from ground to a host vertex, a calibrator connects a host and its family, and each Hubble-flow intercept connects the family and Hubble vertices. Group ties connect hosts and groups. Each direct megamaser is a distinct ground-to-Hubble edge.

**Largest shift.** For allowed row deviations t times scales sᵢ, every path between ground and Hubble has sum of allowed deviations at least D. This gives the lower bound t ≥ D/L for shortest weighted path length L. Give each vertex the potential t times its distance from ground, clipped at D. This attains that lower bound because the distance function changes by at most sᵢ across edge i. Fixed rows use weight zero. The verifier independently solves all eight boxed linear programs using the design matrix.

**Number of altered rows.** For cap c > 0, let k = ceil(D/c). Clip any feasible potentials to [0,D] and replace each by the ceiling of its value divided by c. The result has integer levels 0 through k with adjacent differences of at most 1. An edge with equal potentials stays equal. Conversely, multiply integer levels by D/k to get a feasible real shift with the same altered rows. Compute the exact minimum on integer levels with k binary threshold nodes per vertex. Hard arcs enforce threshold nesting, differences of at most 1, fixed edges where required, and endpoint levels. Unit arcs count each altered row exactly once. Checked integer flows with equal cut capacities certify the minima. A three-edge ground-to-Hubble path in the ladders proves infeasibility below D/3. The full network has direct one-edge paths.

For each finite count optimum, the script also embeds the witness in the full V00 observations with the required megamaser shifts and reruns the released solver. It recovers H₀ = 67.24. Over those refits the maximum absolute residual difference is 1.2 × 10⁻¹³ in native row coordinates and the largest χ² difference is below 9 × 10⁻¹⁴.

## Scope and related work

V00 compresses the Hubble-flow samples to one intercept equation per indicator. Counts refer to network equations, including derived inputs and group ties. They do not count individual raw observations, independent data points, or astrophysical mechanisms. The offsets are coordinated mathematical sensitivities. The exercise holds the residual vector fixed and does not assess candidate explanations for the Hubble tension.

The H0DN collaboration studies model variants and disjoint subnetworks. Riess and collaborators run a single coherent correction to the supernova Hubble-flow magnitudes and report that 0.236 mag would be needed to reach 67.24 in their test. The present constraint is equality of the *entire* V00 residual vector, with simultaneous offsets optimized over network equations. [H0DN collaboration](https://doi.org/10.1051/0004-6361/202557993) · [Riess et al.](https://doi.org/10.3847/2041-8213/ae9d80)

## Replay

Use Python 3.12 or newer with NumPy, SciPy and pandas. Verified with NumPy 2.5.5, SciPy 1.18.1 and pandas 3.0.0. Run from this directory.

```sh
python3 verify.py
```

The standalone script fetches and hashes the [pinned authors' archive](https://github.com/StefCas789/H0DN/tree/cc0a4b9f36e65470d514f254a3c5cffa463fbd94) and rebuilds the fit. A local download can be supplied with `--archive`. The checked JSON gives the binding paths, integer counts and changed-row lists in the corresponding witnesses. Nothing from the upstream archive is bundled.

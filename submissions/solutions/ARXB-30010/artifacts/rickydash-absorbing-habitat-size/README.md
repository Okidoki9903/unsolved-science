# Does a larger habitat permit a positive equilibrium in this animal-movement model?

**No finite habitat size permits a positive stationary population in the model specified by Open Problem 54.** The model allows animals to diffuse and move toward or away from perceived crowds. Both endpoints absorb animals, and the equation has no birth term. This conclusion holds at every positive diffusion rate, for every sensing radius covered by the question, and for all the interacting species in the authors’ multispecies extension. [Wang and Salmaniw, equations (2.9), (2.10) and Open Problem 54](https://arxiv.org/abs/2201.09150v3)

The short proof uses population flux. At a steady state the net flux must be the same at every point in the habitat. Weighting the population density by a positive factor turns its spatial derivative into that constant flux times another positive factor. The weighted density is zero at both endpoints, so integrating its derivative across the interval forces the flux to be zero. The weighted density is then identically zero. The [mathematical proof](proof.md) handles the corners in the truncated sensing window and also bounds how far a numerical profile can lie from zero for a given stationary residual.

## A growing population behaves differently

Adding logistic growth creates a different model, also analyzed here. For diffusion and crowding coefficients equal to one and a habitat of length π, an arbitrarily small population changes linear stability at a growth rate of one. With attraction strength three and a sensing radius of 0.25, the modified system nevertheless has **positive equilibria for some growth rates below one**. The bifurcating branch initially goes toward lower growth rates. Its slope is negative by an analytic bound, with a numerical value of **−0.35319**. A finite-element solution at low amplitude gave a growth rate of **0.99294**. Existence of this equilibrium leaves its dynamical stability open. [Bifurcation proof and parameter choices](proof.md)

| Result | Verification |
|---|---|
| Zero steady state for the original model | Analytic flux identity, a weak formulation for the clipped top-hat, and a Lean proof of the real-valued flux argument. |
| Positive branch below the linear threshold in the modified model | Simple-eigenvalue bifurcation proof with an explicit rational inequality for the sign. |
| Numerical branch slope | Piecewise-linear finite elements on 32, 64 and 128 cells. The finest-grid difference quotient was −0.35330. |

These statements concern a mathematical movement model. Inferring a critical habitat size for an animal population requires data on birth, death and the actual behavior at its boundaries.

## Reproduce the checks

Use Python 3.11 for the finite-element check. Run the [formal proof](DirichletFlux.lean) with Lean 4.36.0 and Mathlib v4.36.0, as pinned by the Unsolved Science repository. The repository verifier compiled three real-valued theorems, replayed their exported kernel declarations and passed the axiom audit. The reduction from a weak PDE solution to the integrated flux law, the residual bound and the logistic extension are proved in the written argument.

```sh
python -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python check.py replay
lake env lean DirichletFlux.lean
```

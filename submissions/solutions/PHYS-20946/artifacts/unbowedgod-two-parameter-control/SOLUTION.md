# PHYS-20946, Problem 4: optimal control of a hyperbolic equation with two-parameter white noise

Type: **reduction**. The paper poses four problems. This file answers Problem 4 only, so the catalog
ID as a whole is not solved. Problems 1, 2 and 3 are untouched.

## The question, verbatim

L. Shaikhet, *Four unsolved problems in stability and optimal control theory of stochastic systems*,
Academia Letters, June 2021, Article 1307, doi:10.20935/AL1307, Problem 4, pages 5 to 7:

> the simple scalar case of the problem (20), (21)
> ∂²ξ(z)/∂x∂y = u(z, ξ(z)) + ∂²w(z)/∂x∂y, J(u) = E[ ξ²(Z) + ∬_G u²(z, ξ(z)) dxdy ], (22)
> the obtained optimal control has the form
> u₀(z) = E_z D²ζ(x, t; s, y) / E_z D¹ζ(x, y), (23)
> where D¹ζ(x, y) and D²ζ(x, t; s, y) are respectively the first and the second stochastic
> derivatives of the functional ζ(Z) = e^{½(1−ξ²(Z))}, E_z is the conditional expectation. [...]
> the optimal control of the problem (22) has been obtained in the form
> u₀(z) = ( ξ(z) − E_z[ξ(X, y) + ξ(x, Y)] ) / ( 1 + (X − x)(Y − y) ). (24)
> [...] The unsolved problem is: to prove that the both presentations (23) and (24) of the optimal
> control of the problem (22) coincide and to get the optimal control in the explicit form.

Here G = [0,X]×[0,Y], Z = (X,Y), z = (x,y), w is the two-parameter Wiener process, and
ξ(x,0) = α(x), ξ(0,y) = β(y), α(0) = β(0). The same question, word for word, is Problem 7 of
doi:10.3390/math10030474 (PHYS-20879; equations (34), (35), (36) there) and of a 2013 conference
abstract. It is treated only here.

## Answer

Write c = α(X) + β(Y) − α(0) and κ(s,t) = 1 / (1 + (X−s)(Y−t)).

1. **Explicit form** (`explicit_optimal_control`, `optimal_unique`). Among all jointly measurable,
   square integrable controls with u(z) F_z-measurable for a.e. z, the unique optimal control is

   u₀(z) = −[ c/(1+XY) + ∬_{[0,x]×[0,y]} dw(s,t) / (1 + (X−s)(Y−t)) ],

   the optimal value is J* = c²/(1+XY) + ∬_G dxdy/(1+(X−x)(Y−y)), and for every admissible u
   J(u) = J(u₀) + E(ξ_u(Z) − ξ_{u₀}(Z))² + ∬_G E(u − u₀)².

2. **(24) is correct** (`presentation_24`). At every z ∈ G, u₀(z) equals the right side of (24), with
   E_z the conditional expectation given F_z and ξ the optimal trajectory.

3. **(23) does not coincide with (24)** (`formula_23`, `presentation_23_ne`, `presentation_23_ne'`).
   The right side of (23) is computed in closed form. Under the driftless law, used in the derivation
   of (23), it equals 1/m − m/(1+XY−xy), where m = c + w(z) there, and in terms of the state
   m = c + ξ(z) − ξ(x,0) − ξ(0,y) + ξ(0,0). Along the optimal trajectory this is different from
   u₀(z) at every point with x, y > 0: it is not integrable, because m is a nondegenerate Gaussian
   variable. If E_z and ξ(Z) are instead both taken along the optimal trajectory, the ratio is
   1/M − M/(1+V) with M = −u₀(z), and it differs from u₀(z) almost surely.

4. **Why** (`claimed_value_lt`). (23) comes from Shaikhet, Mat. Zametki 31:6 (1982), 933-936. Its
   theorem says: if I = I(ū) is the infimum of the cost over the admissible controls, then
   I = −(2/r²) ln M₀ exp{−(r²/2)Φ}, and ū is given by the ratio that becomes (23). The proof determines
   ū from the condition that Jensen's inequality is an equality. For (22) (r = 1) the number is
   ln(1+XY) + c²/(1+XY). Every admissible control costs strictly more, since ∬_G κ > ln(1+XY) when
   X, Y > 0. So no control satisfies the equality condition from which (23) is derived. The lower
   bound covers controls of the form u(z, ξ(z)), because these are F_z-measurable, so it does not
   matter which of the two classes is meant.

So the first half of the question has a negative answer and the second half a closed form.

For X = Y = 1 and c = 0 the two values are J* = π²/12 ≈ 0.822 and ln 2 ≈ 0.693. (In general
∬_G κ = −Li₂(−XY); this evaluation is not formalized.)

## Correspondence, definition by definition

| Paper | Lean |
|---|---|
| G = [0,X]×[0,Y], order v ≤ z | `lam X Y` = Lebesgue measure restricted to `Icc (0,0) (X,Y)`; `ℝ × ℝ` has the componentwise order |
| flow of σ-algebras F_z | `F : Filtration (ℝ × ℝ) mΩ` (Mathlib, for that order) |
| two-parameter white noise ∂²w/∂x∂y | `WhiteNoise P F X Y`: a linear isometry L²(G) → L²(P), each image N(0, ‖f‖²), F_z-measurable for kernels living on [0,z], independent of F_z for kernels vanishing on [0,z] |
| w(z) | `W.w z` = Wiener integral of the indicator of [0,z] |
| ξ(z) | `state`: α(x) + β(y) − α(0) + ∬_{[0,z]} u + w(z), the integrated form of (22) |
| J(u) | `cost` = E[ ξ²(Z) + ∬_G u² ] |
| admissible controls | `Admissible`: jointly measurable, in L²(G×Ω) (that is, finite running cost), u(z) F_z-measurable for a.e. z |
| E_z | Mathlib's `P[· | F z]` |
| ζ, D¹ζ, D²ζ | `zeta I₀ q = exp((I₀ − q²)/2)`, `deriv (zeta I₀)`, `deriv (deriv (zeta I₀))` at q = ξ(Z). ξ(Z) = c + w(Z) has stochastic derivative 1 at every point of G, so D¹ζ(x,y) = ζ'(ξ(Z)) and D²ζ(x,t;s,y) = ζ''(ξ(Z)) for all arguments |

Remarks.

* The 1982 paper has the infimum I in place of the 1 in ζ = e^{½(1−ξ²)}. Lean proves the formula for
  every constant I₀; it cancels in the ratio.
* The 1982 paper uses φ(z;z) with φ(x,t;s,y) = M{D²ζ(x,t;s,y)/f_z}. Here D²ζ does not depend on its
  arguments, so the placement of t and s plays no role.
* The class of F_z-measurable square integrable controls is the one in Shaikhet's 1987 paper on the
  same necessary-condition method (Teor. Sluch. Prots. 15, 110-116; J. Soviet Math. 53 (1991),
  457-462, which asks for sup_z M|u(z)|² < ∞, a smaller class that still contains u₀). The value (24)
  is itself a conditional expectation given F_z, so it lives in that class.
* `WhiteNoise` is the isonormal form of the two-parameter Wiener process. Building the isometry from
  a Wiener sheet on rectangles is standard and is not formalized.
* **Non-vacuity**: `canonical X Y` (`whiteNoise_exists`) constructs a `WhiteNoise` with its natural filtration (through the
  Kolmogorov extension theorem in Mathlib), so no theorem is about an empty hypothesis bundle.
  `explicit_optimal_control` proves that `Admissible` is inhabited by u₀.
* Not formalized: the variant of (23) with E_z D¹ζ / E_z ζ = −m/(1+XY−xy), from the first line of (11)
  in the 1982 paper. It does not equal u₀ either. Its noise kernel along the optimal trajectory is
  (1 − κ(s,t)(x−s)(y−t))/(1+XY−xy), which equals κ(s,t) only if s(Y−y) + t(X−x) = 0.

## Prior art and searches (30 November 2026)

* Read in full: the Academia Letters paper (text layer, 8 pages), doi:10.3390/math10030474,
  Mat. Zametki 31:6 (1982) 933-936 (page images, Russian), J. Soviet Math. 53 (1991) 457-462, the 2013
  abstract. Not obtained: Teor. Sluch. Prots. 12 (1984) 96-101, the source of (24).
* Later papers by the same author still list the problem as open: doi:10.3390/axioms14060452 (2025)
  states "All these problems still need to be solved" (read in the preprint preprints.org/202505.0659),
  frdint.com/about_a_series.pdf (December 2025) says the same (pages 195-200 and part of the
  reference list read), and doi:10.29328/journal.ijpra.1001147 (2026) states that none of the problems
  has been solved yet (abstract and conclusion read).
* OpenAlex lists 1 citing work for AL1307 and 7 for math10030474. All titles were checked, and the
  abstracts or texts of those by the same author. None treats this problem. Web searches: "linear quadratic optimal control stochastic hyperbolic equation
  two-parameter Wiener process explicit optimal control", "Goursat Darboux Brownian sheet". Work by
  Mansimov and Mastaliyev on stochastic Goursat-Darboux systems (abstracts read) concerns necessary
  conditions and singular controls for bounded controls, not this explicit problem.
* In the repository PHYS-20911 (Concretizzare) treats stability questions of a different list. It
  does not contain this problem.
* The proof is completion of the square. It is elementary once the first-order condition
  u₀(z) = −E_z ξ(Z) is written as a kernel equation. I found no source that does this for (22).

## Scope and what stays open

Problem 4 for the scalar problem (22). The general nonlinear problem (20), (21) is not treated.
Problems 1, 2 and 3 of the paper stay open here. The optimum within the smaller class of pure state
feedbacks u(z, ξ(z)) is not computed. The theorem gives only the lower bound J* for it.

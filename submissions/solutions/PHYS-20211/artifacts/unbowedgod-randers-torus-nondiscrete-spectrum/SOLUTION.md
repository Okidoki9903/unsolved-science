# The critical values of the Finsler Rayleigh quotient need not be discrete

Lean file: `NondiscreteSpectrum.lean` (Lean 4.36.0, Mathlib v4.36.0, axioms `propext`,
`Classical.choice`, `Quot.sound` only).

## The statement in the source

Mo Xiaohuan and Shen Zhongmin, *Recent developments and some open problems in Finsler geometry*,
Chinese Science Bulletin 46 (2001), no. 13, 1059-1061, <https://doi.org/10.1007/BF02900677>.
The body of the paper is pages 1059-1060. Both pages are in the publisher's free preview
(`https://page-one.springer.com/pdf/preview/10.1007/BF02900677`) and were read line by line. The text
ends on p. 1060 with the acknowledgements and the first three references. Page 1061, which the preview
omits, continues the reference list, and that list is shown on the publisher's article page.

Section 2 ("Some analysis problems"), p. 1060, verbatim:

> "Another worth mentioning problem is the nonlinear spectral theory. Given a compact Finsler
> manifold (M, F), we consider
> ε(f) = ∫_M [F\*(df)² dμ] / ∫_M f² dμ,
> where f ∈ H_0^{1,2}(M). ε has a discrete set of critical values (eigenvalues) λ₁ < λ₂ < ⋯. It is
> shown that eigenfunctions f are C^∞ at points where df ≠ 0 and only C^{1,α} at points where
> df = 0 [13]. The eigencone C_i corresponding to λ_i consists of critical points (eigenfunctions)
> of ε and is not a vector space."

Reference [13] is Ge and Shen, *Eigenvalues and eigenfunctions of metric measure manifolds*. The
sentence about the discrete set carries no citation and no proof. The paper lists its "open
problems" as programmes ("study the critical points", "study these mean curvatures") and poses no
numbered question. This submission does not answer an open question of the paper. It refutes the
sentence "ε has a discrete set of critical values (eigenvalues) λ₁ < λ₂ < ⋯", for Finsler metrics
that need not be reversible.

## What is proved

On the 2-torus `ℝ²/(2πℤ)²` put, for a tangent vector `v = (v₁, v₂)` at `(x, y)`,

    F(x, y; v) = √( ((a+1)/2)² v₁² + (a+1)⁴/(16 a³) v₂² ) + ((a-1)/2) v₁,      a = a(x) > 0,
    a(x)² = Φ'² + ½ ( Φ'''/Φ' − (3/2)(Φ''/Φ')² ),        Φ(x) = x + e k(x),
    k(x) = e^{−1/sin x} sin(1/sin x) if sin x > 0,        k(x) = 0 otherwise.

`critical_values_accumulate`: there is `e₀ > 0` such that for every `0 < e ≤ e₀`

* `F` is a Finsler metric: 2π-periodic in both variables, C^∞ off the zero section, positive,
  positively homogeneous, and the Hessian of `F²/2` in the fibre is positive definite;
* its Busemann-Hausdorff density is identically 1;
* `1` is a critical value of ε;
* for every `δ > 0` there is a critical value `λ` of ε with `1 < λ < 1 + δ`.

`not_discrete_spectrum`: for such an `F`, no set `S ⊆ ℝ` that contains these critical values is
discrete, and no such `S` can be listed as a strictly increasing sequence `λ₁ < λ₂ < ⋯`. Taking for
`S` the set of all critical values of ε on `H^{1,2}(M)` gives the negation of the quoted sentence.

```lean
theorem critical_values_accumulate : ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
    IsFinsler (torusMetric fun x => x + e * prof x) ∧
    (∀ z, bhDensity (torusMetric fun x => x + e * prof x) z = 1) ∧
    IsCriticalValue (torusMetric fun x => x + e * prof x) 1 ∧
    ∀ δ : ℝ, 0 < δ → ∃ lam : ℝ, 1 < lam ∧ lam < 1 + δ ∧
      IsCriticalValue (torusMetric fun x => x + e * prof x) lam

theorem not_discrete_spectrum : ∃ F : ℝ × ℝ → ℝ × ℝ → ℝ, IsFinsler F ∧
    ∀ S : Set ℝ, {lam : ℝ | IsCriticalValue F lam} ⊆ S →
      ¬ DiscreteTopology S ∧ ¬ ∃ lam : ℕ → ℝ, StrictMono lam ∧ range lam = S
```

## Lean definitions against the paper

| Paper | Lean |
| --- | --- |
| compact manifold `M` | the torus `ℝ²/(2πℤ)²`; functions on it are functions on `ℝ × ℝ` that are 2π-periodic in both variables (`Periodic2`) |
| Finsler metric ("norm varying smoothly with the base point", p. 1059) | `IsFinsler`: smooth on `{v ≠ 0}`, positive, `F(cv) = cF(v)` for `c ≥ 0`, second derivative of `F²/2` at `v ≠ 0` in every direction `u ≠ 0` is positive |
| `F*`, the norm dual to `F` | `dualNorm F z ξ = sup { ξ(v)/F(z,v) : v ≠ 0 }` |
| `dμ`, "the volume form of (M, F)"; "the canonical volume form … is the (Busemann-Hausdorff) volume form" (section 1) | `bhDensity F z` = area of the Euclidean unit disc / area of `{F(z,·) < 1}` |
| `ε(f)` | `rayleigh F f = energy F f / mass F f`, with `energy = ∫ F*(df)² dμ`, `mass = ∫ f² dμ` over the cell `[0,2π]²` |
| critical value | `IsCriticalValue F λ`: a nonzero C¹ function `f` on the torus with `∫ f dμ = 0`, `ε(f) = λ`, and derivative 0 of `t ↦ ε(f + t v)` at `t = 0` for every C¹ function `v` on the torus |

Two remarks on the last line.

* For a closed manifold some authors read `H_0^{1,2}` as all of `H^{1,2}`, others as the functions
  of mean value zero. The critical points here have mean value zero and are critical for all
  variations, so they count in both readings.
* Lean tests against C¹ variations. These are dense in `H^{1,2}`, `F*²` is C^{1,1} in the fibre, so
  ε is C¹ on `H^{1,2} ∖ {0}` and a C¹ function that is critical for all C¹ variations is critical in
  `H^{1,2}`. This last standard step is not formalized. It is why `not_discrete_spectrum` is stated
  for every `S` that contains the critical values found in Lean.

## Proof

Write `h = (a+1)/(2a)`, `w = (1−a)/(2a)`. The unit ball of `F` is the ellipse with centre `(w, 0)` and
half-axes `h`, `1/h` (`rnorm_lt_one_iff`), so its area is that of the unit disc, and
`F*(ξ, η) = √(h²ξ² + η²/h²) + wξ` (`isGreatest_dual`). In particular `F*(ξ, 0)` is `ξ/a` for
`ξ ≥ 0` and `−ξ` for `ξ ≤ 0`.

For `f = f(x)` the Euler-Lagrange equation is `p' = −λf`, where `f' = a²p` when `p ≥ 0` and `f' = p`
when `p ≤ 0`. So `p'' = −λp` where `p ≤ 0`, and `p'' = −λa²p` where `p ≥ 0`. At `λ = 1` the second
equation has the solutions `sin(Φ(x) − Φ(s))/√Φ'(x)`.

1. Write `λ = 1 + κ`. Start the rising phase at `s` and let the falling phase be exactly the half
   period `π/√λ`. The modified Prüfer angle of the rising phase solves
   `Y' = Φ' + κ(a²/Φ') sin²Y`, `Y(s) = 0`. The solution closes up over one period if
   `Y(s + 2π − π/√λ) = π` (`theta Φ s κ = π`) and the slopes of `p` agree at the turning points
   (`Balanced`). At `κ = 0` this is explicit: `Y(s + π) = π + Φ(s+π) − (Φ(s) + π) = π − e k(s)` for
   `s ∈ [0, 1]`.
2. Two solutions of the angle equation differ by an explicit exponential factor (`ang_sub`). This
   gives the derivative of `s ↦ Y(s + ℓ)` (`hasDerivAt_theta`), and it vanishes exactly when the
   slopes agree.
3. `k` takes negative, positive, negative values at points `a < m < b` arbitrarily close to `0`.
   Maximise `κ` over the compact set `{(s, κ) ∈ [a,b] × [0,1] : Y(s + 2π − π/√(1+κ)) ≤ π}`. The
   maximum has `κ > 0` because of `m`, and `s` is interior because `Y ≥ Φ(·) − Φ(s)`. So `s` is a
   local minimum of the angle, the slopes agree, and `κ ≤ s < b` is small (`exists_balanced`).
4. Gluing the two phases gives a C¹ function `f`, 2π-periodic, satisfying the weak equation
   (`ff_weak`). A quadratic Taylor estimate of `F*²` at `(f', 0)` (`dnorm_expand`) and Fubini give the
   derivative of ε in every direction on the torus (`isCriticalValue_of_balanced`). For `s = 0`,
   `κ = 0` this gives the critical value 1.

Numerical check (not part of the proof): with `e = 0.002` the first two local maxima of `Λ(s)` are at
`s ≈ 1.5708` and `s ≈ 0.1419`, with `λ − 1 ≈ 1.97e-4` and `3.83e-7`. At both, integrating the
asymmetric equation over one period returns the starting data up to 1.1e-7 and 2.6e-9.

## Prior art and searches

Searches (web search; arXiv PDFs read by keyword; OpenAlex was used until it answered 429, then not
again): discreteness of the spectrum of the nonlinear Finsler Laplacian; non-reversible Finsler
eigenvalues accumulating; Ge-Shen discreteness; Binding-Rynne periodic half-linear and p-Laplacian
eigenvalues; Finsler torus or Randers counterexample. No proof or disproof of the quoted sentence
was found.

* Kristály, Shen, Yuan, Zhao, *Nonlinear spectrums of Finsler manifolds* (arXiv:1907.01182, first two
  pages read) treat compact **reversible** Finsler manifolds. They write that the min-max eigenvalues
  "might not be the set of all critical values" of the functional. They do not discuss accumulation.
* Xia, *The eigenvalue problem in Finsler geometry* (2015 survey, keyword search): no statement on
  discreteness of the full set of critical values.
* Binding and Rynne (J. Differential Equations 206 (2004) 280-305, abstract read) study half-eigenvalues
  of periodic Sturm-Liouville problems with positive and negative parts. The equation for the flux `p`
  here is a weighted relative of theirs. Bobkov (arXiv:2604.01138, parts of the introduction read) reports that
  Binding and Rynne (2008) found, for the p-Laplacian with weights or potentials, any finite number of
  eigenvalues outside the Ljusternik-Schnirelman sequence, that Brasco and Franzina proved
  non-discreteness for the sublinear problem `q < p` on two disjoint balls, and that for the
  p-Laplacian itself "neither its discreteness nor even a countability is known". The full papers of
  Binding-Rynne, Brasco-Franzina and Ge-Shen were not read.

So extra eigenvalues in asymmetric periodic problems are a known phenomenon. The example with
accumulation, for the Finsler functional of the source with the Busemann-Hausdorff volume, was not
found in the literature.

## Scope and what stays open

* The metric is not reversible. Positively homogeneous metrics are the convention of the source's
  reference [2] (Bao, Chern, Shen) as described by Shen (*Landsberg curvature, S-curvature and Riemann
  curvature*, MSRI Publ. 50, 2004, section 2: "Minkowski norms are not assumed to be reversible"). The
  2001 paper itself does not repeat the definition. For reversible metrics the question is not touched
  here.
* "ε has a discrete set of critical values" is read as "the set of critical values of ε is discrete and
  is listed by λ₁ < λ₂ < ⋯". Under the weaker reading "there is an infinite increasing sequence of
  critical values" nothing is refuted.
* The manifold is closed. The Dirichlet problem on a compact manifold with boundary (the other use of
  `H_0^{1,2}`) is not covered.
* Nothing is said about the min-max (Ljusternik-Schnirelman, Gromov) eigenvalues, which tend to infinity.
* The metric is C^∞ and not real analytic. Analytic metrics are not covered.
* This is filed as a reduction: a refutation of one published assertion of the source, not an answer to
  an open problem it poses.

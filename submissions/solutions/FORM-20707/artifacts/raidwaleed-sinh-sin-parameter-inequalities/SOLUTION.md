# FORM-20707: Lean 4 formalization of the published answer (WHOLE answer)

**Scope: WHOLE.** The package covers both open problems that the paper solves (Theorems 3.1 and 3.2, i.e.
Items (4) and (2) of Bagul-Chesneau's list), in the full parameter ranges stated there. Nothing of the
paper's two theorems is missing. Items (1) and (3) of Bagul-Chesneau's list are not treated by the paper and
are not formalized here. This is a formalization of a published result, not a new result.

## The problem

Bagul and Chesneau (2019) asked, as quoted in the paper (p. 433):
(2) for x in (0, pi/2) and p in (0, 2]: sin(px)/(px) + p (sin x / x) > 1 + p cos x;
(4) for x in R - {0} and p >= 2: sinh(px)/(px) + p (sinh x / x) > 1 + p cosh x.

## The answer (published)

Both inequalities hold. R. Shinde, C. Chesneau, N. Darkunde, "Solutions of two open problems on inequalities
involving trigonometric and hyperbolic functions", CUBO 26(3) (2024) 431-442, Theorems 3.1 and 3.2,
DOI 10.56754/0719-0646.2603.431 (open access, CC BY-NC 4.0). All credit for the mathematics and the proof
strategy belongs to these authors; the result is published and no novelty is claimed.

## What `Form20707.lean` proves

(`import Mathlib` only; no `sorry`, no extra axioms; `#print axioms` showed only `propext`,
`Classical.choice`, `Quot.sound`. The file contains 15 lemmas/theorems and 4 `example`s.)

- `Form20707.hyperbolic_inequality (p x : ℝ) (hp : 2 ≤ p) (hx : x ≠ 0) :
  1 + p * cosh x < sinh (p * x) / (p * x) + p * (sinh x / x)`: Open Problem (4) / Theorem 3.1, for all
  nonzero real x (the paper proves x > 0; negative x follows by evenness, done in the file).
- `Form20707.trigonometric_inequality (p x : ℝ) (hp0 : 0 < p) (hp : p ≤ 2) (hx : 0 < x) (hx2 : x < π / 2) :
  1 + p * cos x < sin (p * x) / (p * x) + p * (sin x / x)`: Open Problem (2) / Theorem 3.2.
- Supporting lemmas: `pos_of_deriv_pos` (a function vanishing at 0 whose derivative is positive on (0,b)
  is positive on (0,b]), `fH`, `fH1`, `fH2` and `fT`, `fT1`, `fT2` (the paper's f, f', f'' and g, g', g''),
  their `HasDerivAt` lemmas, and the positivity lemmas `fH2_pos`, `fH_pos`, `fT2_pos`, `fT_pos`.
- Four `example`s check that the hypotheses of each main theorem can hold and the conclusion follows:
  hyperbolic with (p, x) = (3, 1) and (2, -1); trigonometric with (p, x) = (1, 1) and (2, 1) (using 1 < π/2).

## Reading choices and differences from the paper

- The paper shows f'' > 0 for the hyperbolic case by power series and Bernoulli's inequality. The Lean proof
  uses a different, series-free argument for the same step: for p >= 2, sinh(px) >= sinh(2x) = 2 sinh x cosh x
  (monotonicity of sinh), and 2 sinh x cosh x - sinh x - x cosh x = sinh x (cosh x - 1) + cosh x (sinh x - x) > 0.
  The overall scheme (f'' > 0 => f' > 0 => f > 0) is the paper's.
- For the trigonometric case the Lean proof follows the paper's identity for g'' and its case split on p <= 1 / p > 1.
- Open Problem (4) is for x in R - {0}; the paper proves x > 0. The file proves all x ≠ 0 (evenness).
- In the trigonometric theorem p > 0 is required (the stated range (0, 2]).

## Limits

The paper's numerical 3-D figures and its remark that Theorem 3.2 might extend to x in (0, pi) (left open by
the authors) are not formalized. Compiled with Lean 4.33.1 / Mathlib (not 4.36); lemma names used
(`Real.sinh_two_mul`, `Real.self_lt_sinh_iff`, `Real.one_lt_cosh`, `lt_div_iff₀`, `strictMonoOn_of_deriv_pos`,
`HasDerivAt.congr_deriv`) are standard but not tested on 4.36.

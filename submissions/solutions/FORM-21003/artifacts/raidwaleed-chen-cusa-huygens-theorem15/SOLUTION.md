# FORM-21003: Lean 4 formalization of Theorem 15 of Chen Shiping (2026), generalized Cusa–Huygens inequality

**Scope: partial.** This package formalizes Theorem 15 and the necessity half of the published
answer. It does **not** formalize Theorem 18 (that the inequality holds for every a ≥ a₀).

This is a formalization of a **published** result. It claims nothing new. The answer and its credit
belong to Chen Shiping (2026). The question is due to L. Zhu.

## The problem (verbatim)

Chen Shiping, *A solution to an open problem for generalized Cusa–Huygens inequality*,
Appl. Anal. Discrete Math. **20** (2026), 384–403, https://doi.org/10.2298/AADM260418028S
(open access, CC BY 4.0; PDF: http://pefmath.etf.rs/vol20num2/AADM-Vol20-No2-384-403.pdf),
pp. 384–385, restating Zhu [Kuang, *Applied Inequalities*, 2010; Zhu, *Proc. 4th National Conf. on
Inequalities*, 2009]:

> (2)  (sin x / x)^a < (2/3) (1 + cos^a x / 2)
>
> [...] The inequality (2) holds for a < 0, and the reverse inequality holds for 0 < a ≤ 4/5.
> Furthermore, an open problem was proposed:
> **What is the largest range of a for which inequality (2) holds?**

Here x ranges over (0, π/2).

## The answer (Chen)

With a₀ = ln(3/2)/ln(π/2) ≈ 0.897876, the paper states on p. 386 that (2) holds on (0, π/2) **if
and only if a < 0 or a ≥ a₀**.

- **Theorem 15** (p. 397): for 4/5 < a < a₀, neither F(a, x) = 2 + cos^a x − 3 (sin x/x)^a > 0
  nor its reverse holds on (0, π/2).
- **Theorem 18** (p. 401): for a ≥ a₀, F(a, x) > 0 on (0, π/2).
- Zhu's prior results cover a < 0 and 0 < a ≤ 4/5. At a = 0 both sides of (2) equal 1.

## What `Form21003.lean` proves (namespace `Form21003`, `import Mathlib` only)

Definitions: `a0 := log (3/2) / log (π/2)`. `CH a x` is inequality (2), written literally with real
powers (`Real.rpow`). `CHrev a x` is its strict reverse. `F a x := 2 + cos x ^ a − 3 (sin x / x) ^ a`.

| Lean theorem | Statement |
|---|---|
| `theorem15` | 4/5 < a < a₀ ⇒ ∃ x ∈ (0, π/2), `CH a x`, and ∃ x ∈ (0, π/2), `CHrev a x`. |
| `theorem15_neither` | 4/5 < a < a₀ ⇒ neither `∀ x ∈ (0, π/2), CH a x` nor `∀ x ∈ (0, π/2), CHrev a x` (Theorem 15 as stated). |
| `theorem15_neither_le` | The same for the non-strict readings (≤) of (2) and of its reverse. |
| `necessity` | (∀ x ∈ (0, π/2), `CH a x`) ⇒ a < 0 ∨ a₀ ≤ a. |
| `CHrev_somewhere` | 0 < a < a₀ ⇒ ∃ x ∈ (0, π/2), `CHrev a x` (the near-π/2 half, on its full range). |
| `CH_somewhere` | 4/5 < a ≤ 1 ⇒ ∃ x ∈ (0, π/2), `CH a x` (the near-0 half). |
| `F_ge` | 0 ≤ a ≤ 1, x > 0, x² ≤ 1/2 ⇒ F(a, x) ≥ x⁴ (a(5a − 4)/60 − x²/5). |
| `four_fifths_lt_a0`, `a0_lt_one` | 4/5 < a₀ < 1. |
| `lemma6` | Lemma 6 of the paper: 89/100 < a₀ < 9/10. |
| `remark_p390_upper_bound_false` | ¬ (a₀ < 0.8967667651): see "A slip in the paper". |
| `CH_iff`, `CHrev_iff` | `CH a x ↔ 0 < F a x`, `CHrev a x ↔ F a x < 0`. |

Helpers: `le_of_hasDerivAt_le` (comparison of functions on [0, ∞) through their derivatives).
Taylor bounds for x ≥ 0: sin x ≤ x; 1 − x²/2 ≤ cos x; x − x³/6 ≤ sin x; cos x ≤ 1 − x²/2 + x⁴/24;
sin x ≤ x − x³/6 + x⁵/120; 1 − x²/2 + x⁴/24 − x⁶/720 ≤ cos x. Exponential bounds for y ≤ 0:
1 + y + y²/2 + y³/6 ≤ e^y ≤ 1 + y + y²/2. Also `main_estimate`, `exists_F_pos`, `exists_F_neg`,
`F_pi_div_two`, `two_thirds_lt` and `continuousAt_F`.

## Not formalized

- **Theorem 18** (sufficiency for a ≥ a₀), with Lemmas 7–14, 16 and 17. Lemma 16 (F(a₀, ·) > 0) is
  tight at both ends of (0, π/2), and its numerical maximum is only about 0.015. The paper proves it
  through univariate polynomial inequalities certified by the computer-algebra command `xprove`
  (BOTTEMA, Maple), some of very high degree (Lemma 11 substitutes order-20 arctan Taylor
  polynomials). A Lean proof would need certified polynomial positivity or interval arithmetic
  without `native_decide`. So the Lean file shows that no a ∈ [0, a₀) is in the range, but it does
  not show that [a₀, ∞) is.
- Zhu's results for a < 0 and for 0 < a ≤ 4/5. They are prior work, and the sources [7, 8] were not
  read.

## Reading choices and differences from the paper's proof

- "Holds" means "holds for every x ∈ (0, π/2)". Theorem 15 is proved in a stronger form: explicit
  points where each strict inequality holds, which refutes both the strict and the non-strict
  universal readings.
- The paper shows F(a, x)/x⁴ → a(5a − 4)/60 as x → 0⁺ by a Taylor expansion with o(x⁴) terms. The
  Lean file proves the explicit one-sided bound `F_ge` instead. It uses the polynomial bounds above
  and log bounds obtained from them through exp. Since `F_ge` assumes a ≤ 1, the near-0 half is
  stated for 4/5 < a ≤ 1, which contains the whole window (4/5, a₀).
- Near π/2 the Lean proof follows the paper. F(a, π/2) = 2 − 3(2/π)^a is negative for 0 < a < a₀, and
  F(a, ·) is continuous at π/2. The value at π/2 uses Mathlib's 0^a = 0 for a ≠ 0, which is the
  one-sided limit the paper takes.

## A slip in the paper

After Lemma 6 (p. 390) the paper states the "more precise bound" 0.8943004098 < a₀ < 0.8967667651.
The upper bound is false: a₀ = 0.8978756…, and `remark_p390_upper_bound_false` proves a₀ > 35/39 >
0.8967667651. Numerically F(0.897, ·) takes negative values near π/2, as it must since 0.897 < a₀.
The paper's proofs use only Lemma 6 (0.89 < a₀ < 0.9), which is correct and is proved here, so the
slip does not affect the results.

## Checks and limits

- Compiled with Lean 4.33.1 and Mathlib v4.33.1 (rev 0df444a):
  `bash .oma/scratch/lean_slot.sh .oma/scratch/us/FORM-21003/Form21003.lean` gives exit 0 with no
  errors and no warnings.
- On a temporary copy, an in-Lean audit called `Lean.collectAxioms` on every one of the 41 constants
  the file adds (35 theorems, 4 definitions and auxiliary declarations). It found only `propext`,
  `Classical.choice` and `Quot.sound`. `#print axioms` on the main theorems agrees.
- No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `#exit` or
  `set_option` appears anywhere in the file, comments included.
- **Not compiled with the site's Lean 4.36.0 / Mathlib v4.36.0.** The proofs use `linarith`,
  `nlinarith`, `positivity`, `norm_num`, `gcongr` and explicit lemma terms; there are no long `simp`
  chains. The parts most exposed to renames are a few named lemmas: `lt_div_iff₀`, `div_lt_iff₀`,
  `le_div_iff₀`, `div_le_iff₀`, `div_lt_one`, `monotoneOn_of_hasDerivWithinAt_nonneg`,
  `HasDerivAt.congr_deriv`, `Real.rpow_def_of_pos`, `Real.continuous_rpow_const`,
  `Metric.eventually_nhds_iff`, `gt_mem_nhds` and `self_mem_Ici`. The last has already changed once:
  the older name `left_mem_Ici` is absent from the local Mathlib. The named arguments
  `hasDerivAt_id' (x := t)` and `hasDerivAt_neg' (x := s)` are also exposed.

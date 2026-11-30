# FORM-20119: Lean 4 formalization of Cheon–Kim's answer on Riordan involutions

**This formalizes a published result. Nothing here is new mathematics.** The answer is due to
Gi-Sang Cheon and Hana Kim, *Simple proofs of open problems about the structure of involutions in
the Riordan group*, Linear Algebra and its Applications 428 (2008), no. 4, 930–940,
doi:[10.1016/j.laa.2007.08.027](https://doi.org/10.1016/j.laa.2007.08.027). The questions are
L. W. Shapiro's (Adv. Appl. Math. 27 (2001) 585–596).

## The problems (verbatim, p. 931 of the paper)

> Q8: Can every Riordan involution be written as BMB^{-1} for some element B in the Riordan group?

> Q9.1: If D = (g(x), f(x)) is Riordan involution, is there a simple condition for g(x) in terms of
> f(x)?

Here D = (g, f) is the Riordan matrix with k-th column g(x)(x f(x))^k, g(0) ≠ 0, f(0) ≠ 0; the
product is (g, f) ∗ (h, ℓ) = (g(x)h(xf(x)), f(x)ℓ(xf(x))) (equation (1)); a Riordan involution is an
element of order 2; M = (1, −1). Full quotes are in `STATEMENT.md`.

## The paper's answer

**Theorem 2.3 (Q9.1).** If D = (g, f) is a Riordan involution, then g(x) = ±exp[Φ(x, xf(x))] for
some antisymmetric Φ(x, z) = −Φ(z, x); conversely, if f(x)f(xf(x)) = 1 and g is of this form,
then D = (g, f) is a Riordan involution. **Theorem 2.5 (Q8)** asserts D = BMB^{-1} with
B = (exp[Φ(x, xf(x))/2], Φ(x, xf(x))/x).

## What `RiordanInvolutions.lean` proves

Setting: `K` any field of characteristic 0; series are `K⟦X⟧`; a Riordan matrix is a pair with
nonzero constant terms (`IsRiordan`); `rmul` is product (1); `rI = (1, 1)`, `rM = (1, -1)`;
`IsRiordanInvolution D` means `IsRiordan D ∧ D * D = I ∧ D ≠ I` (order exactly 2); `Φ` is a
two-variable series (`MvPowerSeries (Fin 2) K`) with `IsAntisymm Φ : Φ(z, x) = -Φ(x, z)`;
`evalAt Φ ω = Φ(x, ω(x))`; `expS A = exp[A]` (the series `exp` with `A` substituted).

* `lemma_2_1`: `(g, f) * (g, f) = I ↔ g(x)g(xf(x)) = 1 ∧ f(x)f(xf(x)) = 1` (Lemma 2.1, (3)–(4)).
* `theorem_2_3`: a Riordan involution `(g, f)` has `g = ε • exp[Φ(x, xf(x))]` with `ε = 1 ∨ ε = -1`
  and `Φ` antisymmetric. `theorem_2_3_of_sq` proves the same from `D * D = I` alone.
* `theorem_2_3_converse`: if `f(x)f(xf(x)) = 1`, `Φ` is antisymmetric and `ε = ±1`, then
  `(ε • exp[Φ(x, xf(x))], f)` is a Riordan matrix whose square is `I`.
  `theorem_2_3_converse_involution`: if moreover it is `≠ I`, it is a Riordan involution.
* Theorem 2.5, which needs care (see below):
  `paper_identity_13` (the paper's computation (13), `D * B = B * M` for its pair `B`, is correct);
  `M_involution` and `formula_7_not_riordan_for_M` (for `D = M` the `B` of (7) has second entry
  `0` for every admissible `Φ`, so it is not a Riordan matrix); `negI_involution` and
  `negI_not_conj_M` (`-I = (-1, 1)` has order 2, and `(-I) * B ≠ B * M` for every Riordan matrix
  `B`); `theorem_2_5_repaired` (`B = (exp[Φ(x, xf(x))/2], (1 - f(x))/2)` is a Riordan matrix with
  `D * B = B * M` when `g = exp[Φ(x, xf(x))]`, `f(0) = -1`); `q8_normalized` (every `D` with
  `D * D = I`, `g(0) = 1`, `f(0) = -1` has a Riordan `B` with `D * B = B * M`).

The proof of Theorem 2.3 is not the paper's (which quotes a handbook lemma, Lemma 2.2): with
`ε = g(0)` and `L = log(ε g)` one gets `L(x) + L(xf(x)) = 0`, and `Φ(x, z) = (L(x) − L(z))/2`.
The file builds the needed exp/log facts (exp[A + B] = exp[A] exp[B], injectivity, existence of
log) from a uniqueness lemma for y' = a y.

## Reading choices

* "Analytic function" is read as formal power series, and "antisymmetric function" as a
  two-variable formal power series. The paper's examples ln|z/x| are not power series; only the
  composite Φ(x, xf(x)) matters, and the forward direction produces a power-series Φ.
* "±" is one constant sign (forced: g(0)² = 1).
* The group is encoded by pairs with product (1), as in the paper's proofs; matrix entries
  [x^n] g (xf)^k are not formalized. Inverses are not constructed, so "D = BMB^{-1}" is stated as
  `D * B = B * M` with `B` a Riordan matrix, which is equivalent in the Riordan group.
* The converse of Theorem 2.3 gives D² = I. The degenerate case f = 1, Φ(x, x) = 0, sign + gives
  D = I, of order 1; hence the extra hypothesis `≠ I` for "order 2".

## Observations on Theorem 2.5 (all formally checked)

Under the paper's own definition (g(0) ≠ 0 allowed to be −1), Theorem 2.5 and the abstract's
"every element of order 2 ... can be written as BMB^{-1}" fail for D = −I: every BMB^{-1} has main
diagonal (1, −1, 1, …). The proof's sign step (8) only gives D = B(−M)B^{-1} when g(0) = −1. The
explicit B of (7) has second entry ℓ with ℓ(0) = [x¹] log g, so it is not a Riordan matrix when
g′(0) = 0, e.g. for D = M. The conclusion holds with the normalisation g(0) = 1, f(0) = −1 and the
repaired B. Q8 is therefore answered positively here only in that normalised form.

## Not formalized

Section 3 (Q8.1: Theorems 3.1, 3.2, 3.4, Lemma 3.3, Corollary 3.5, Examples 1–2), Corollaries 2.4
and 2.6, Lemma 2.2 for general (non-power-series) functions, the group axioms and inverses, and the
fact that every involution with f(0) = 1 equals ±I.

## Limits

Compiled with Lean 4.33.1 and Mathlib v4.33.1 (the local toolchain): zero errors, zero warnings;
every theorem depends only on `propext`, `Classical.choice`, `Quot.sound`. Not tested on the site's
Lean/Mathlib v4.36.0. The proofs use fairly new Mathlib API (`PowerSeries.subst`,
`MvPowerSeries.subst`, `PowerSeries.derivative_subst`, `PowerSeries.coeff_subst'`), which could be
renamed between versions.

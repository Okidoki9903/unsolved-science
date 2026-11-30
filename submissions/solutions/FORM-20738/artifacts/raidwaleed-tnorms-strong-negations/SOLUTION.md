# FORM-20738: Lean 4 formalization of the solution of Jayaram's two problems on t-norms with strong negations

**This is a formalization of a published result. It contains no new mathematics.**

## The problems (verbatim)

B. Jayaram, *T-subnorms with strong associated negation: Some properties*, Fuzzy Sets and Systems 323
(2017) 94–102 (author's post-print, pp. 7–8):

> **Problem 1.** Does there exist any non-nilpotent Archimedean t-subnorm M whose n_M is involutive.
> In other words, is an Archimedean t-subnorm M whose n_M is involutive necessarily left-continuous?
>
> **Problem 2.** Does there exist any Archimedean t-subnorm M whose n_M is involutive but is not
> conditionally cancellative? In other words, is an Archimedean t-subnorm M whose n_M is involutive
> necessarily conditionally cancellative?

Restated by Ghiselli Ricci for t-norms: "Is an Archimedean t-norm T whose n_T is strong necessarily
left-continuous?" and "… necessarily conditionally cancellative?". Here n_T(x) = sup{t ∈ [0,1] : T(x,t) = 0}.

## The answer and credit

**Yes to both.** R. Ghiselli Ricci, *T-norms with strong negations: Solution of two open problems*,
Fuzzy Sets and Systems 332 (2018) 74–77, doi:10.1016/j.fss.2017.04.004, Theorems 3.2 and 4.1. Credit for
the solution belongs to Roberto Ghiselli Ricci. Credit for the problems and for Theorem 2.1 (a t-subnorm
with strong associated negation is a t-norm) belongs to Balasubramaniam Jayaram.

## What `TNormStrongNegation.lean` proves

The file imports only `Mathlib`, has no `sorry`, and uses only `propext`, `Classical.choice` and `Quot.sound`.

| Lean name | Statement |
|---|---|
| `problem1_answer` | An Archimedean t-subnorm whose associated negation is involutive is left-continuous (Problem 1, "in other words" form). |
| `problem2_answer` | Under the same hypotheses it is conditionally cancellative (Problem 2). |
| `theorem_3_2`, `theorem_4_1` | The paper's Theorems 3.2 and 4.1, word for word: a t-norm with strong n_T that is Archimedean is left-continuous, resp. conditionally cancellative. |
| `proposition_3_1` | Proposition 3.1: for a t-norm with strong n_T, left-continuous ⇔ T(x, n_T(x)) = 0 for all x. |
| `theorem_2_1` | Theorem 2.1 (Jayaram): a t-subnorm with strong n_T is a t-norm. |
| `archimedean_strong_tsubnorm` | All three conclusions at once, for t-subnorms. |
| `le_assocNeg_of_eq_zero`, `eq_zero_of_lt_assocNeg`, `eqn1_of_leftContFst` | Proposition 2.2 (i), (ii), (iii). |
| `isStrong_assocNeg_iff` | For a t-subnorm, "n_T is strong" ⇔ "n_T is involutive on [0,1]". |
| `hypotheses_satisfiable` | The Łukasiewicz t-norm is an Archimedean t-norm with strong n_T, so the hypotheses are not vacuous. |

**Definitions** (Section 2 of the paper):

* `IsFuzzyNegation` and `IsStrongNegation`: Definition 2.1.
* `IsTSubnorm`: Definition 2.2, monotone in the product order.
* `IsTNorm`: a t-subnorm with T(x,1) = x.
* `tpow` and `IsArchimedean`: Definition 2.3 (1), with x^[1] = x.
* `IsCondCancellative`: Definition 2.3 (2).
* `assocNeg`: Definition 2.5.
* `IsLeftContinuous`: left-continuity in two variables, i.e. Mathlib's `ContinuousWithinAt` within [0,x]×[0,y] at every (x,y) ∈ [0,1]².
* `IsLeftContinuousFst`: the one-variable form.

## Which proofs follow the paper

* **Theorem 2.1:** Jayaram's proof.
* **Proposition 3.1 (⇐):** the paper's argument. Where the paper uses an increasing sequence, the
  Lean proof uses a uniform bound over all s < x.
* **(⇒) direction:** Proposition 2.2 (iii), by ε–δ.
* **Theorem 3.2 (`eqn1_of_archimedean` and `no_absorb`):** the paper's proof. Its bound x₀ < s_T(x₀)
  is not needed and is omitted.
* **Theorem 4.1: not the paper's proof.** The paper combines Theorem 3.2 with results it cites but does
  not prove (Jayaram's Corollary 6.4, resting on Kolesárová's theorem that left-continuous Archimedean
  t-norms are continuous, and the representation of nilpotent t-norms). The Lean proof is direct:
  1. Suppose T(x,y) = T(x,z) = w > 0 with y < z, and put p = T(z, n_T(y)).
  2. Then p > 0. Take any b strictly between n_T(p) and 1.
  3. Equation (1) gives y < T(z,b), hence T(w,b) = w with b < 1.
  4. The Archimedean property forbids that; this is the same lemma as the last step of the proof of
     Theorem 3.2.
* **Everything is proved for t-subnorms.** The unit law T(x,1) = x is never used, and the t-norm
  statements are corollaries.

## Not formalized

* **Remark 4.1** (an Archimedean t-subnorm with strong n_T is a nilpotent t-norm, isomorphic to
  Łukasiewicz). With it goes the first, "non-nilpotent" formulation of Jayaram's Problem 1, whose
  equivalence with the left-continuity form is Jayaram's Corollary 6.4.
* **Lemma 2.3 in full:** continuity of n_T is not proved, only the strict monotonicity and boundary
  values that are used.
* **Example 5.1** (the nilpotent minimum shows that "Archimedean" cannot be dropped).

## Reading choices and limits

* **Encoding:** binary operations are `T : ℝ → ℝ → ℝ`, and every condition is required only on
  I = [0,1], so values outside I are irrelevant.
* **Left-continuity:** the paper does not define it; the standard two-variable notion is used, and
  proved in that strong form.
* **Conditional cancellativity:** quantified over [0,1], whereas Jayaram's definition uses ]0,1].
  The two are equivalent, because T(x,y) = T(x,z) > 0 forces x, y and z to be positive.
* **Source:** read from the author's post-print (University of Ferrara repository, via an Internet
  Archive copy). Theorem numbers are the post-print's; the publisher's version was not seen.
* **Lean version:** compiled with Lean 4.33.1 / Mathlib v4.33.1, not the site's v4.36.0. The proofs use
  `linarith`, `ring`, `push_cast` and long-standing lemma names.

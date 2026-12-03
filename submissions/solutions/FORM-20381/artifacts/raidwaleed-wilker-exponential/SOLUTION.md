# FORM-20381: Lean 4 formalization of part of Chen–Ge's answer (Wilker-type inequalities)

**Coverage: PARTIAL.** This package formalizes two of the four constants in the published answer:
best c1 = 0 for 0 < a ≤ 1, and the non-existence of c2 for a > 1. It does **not** formalize the
constant 8/45 (0 < a ≤ 1) or the constant 16/π⁴ (a > 1).

## Problem (verbatim, paper p. 60, eq. (5), raised in Kuang, *Applied Inequalities*, 2010)

> for x ∈ (0, π/2), what are the best possible for constants c1 and c2 such that the double
> inequality c1 x^{3a} tan x < (sin x/x)^{2a} + (tan x/x)^a − 2 < c2 x^{3a} tan x holds?

## Published answer and credit

Chen Shiping and Ge Xinyu, *A solution to an open problem for Wilker-type inequalities*,
J. Math. Inequal. 15 (1) (2021), 59–65, doi:10.7153/jmi-2021-15-06. The result is theirs and is
published. Nothing here is new mathematics.

Their Theorem 4:
- For 0 < a ≤ 1, the best constants are c1 = 0 and c2 = 8/45.
- For a > 1, the best c1 is 16/π⁴ and no c2 exists.

## What the Lean file proves (`WilkerExponential.lean`, namespace `ChenGeWilker`)

`W a x := (sin x / x)^(2a) + (tan x / x)^a − 2` uses real powers. `LowerOK a c` and `UpperOK a c`
say that c·x^{3a}·tan x lies strictly below, respectively above, `W a x` for every x ∈ (0, π/2).

| Lean theorem | Statement |
|---|---|
| `chenGe_lemma1` | Lemma 1 as x³ cos x < sin³ x on (0, π/2). |
| `chenGe_lemma1'` | Lemma 1 in the paper's form, 1 < (sin x/x)²·(tan x/x). |
| `wilkerExp_pos` | W a x > 0 for every a > 0 and x ∈ (0, π/2). This is the paper's closing remark: Zhu's Theorem 2 holds for a > 0. |
| `chenGe_c1_zero_best` | **Theorem 4, c1 for 0 < a ≤ 1:** `IsGreatest {c ∣ ∀ a ∈ (0,1], LowerOK a c} 0`. |
| `chenGe_no_c2` | **Theorem 4, c2 for a > 1:** for each a > 1, `¬ ∃ c, UpperOK a c`. |
| `exists_lt_of_lt_one`, `c1_zero_best_of_lt_one` | Per-exponent strengthening (see "Reading choices"): for each fixed a ∈ (0, 1), 0 is the greatest valid lower constant. |

Concrete `example`s at the end check that every hypothesis can hold, for instance x = 1,
a = 1/2 and a = 2. They also instantiate the main theorems at those values.

## Where the proofs differ from the paper

- **Positivity.** The paper derives it from Theorem 3. The Lean proof uses AM–GM instead. With
  A = (sin x/x)^{2a} and B = (tan x/x)^a, Lemma 1 gives A·B = ((sin x/x)²·(tan x/x))^a > 1,
  so A + B > 2.
- **Lemma 1.** The paper proves it with three derivatives. The Lean proof is derivative-free:
  - cos x = 1 − 2 sin²(x/2) and sin y ≥ y − y³/6 give cos x ≤ 1 − x²/2 + x⁴/24 − x⁶/1152.
  - With sin x > x − x³/6, the claim reduces to x⁷(1/24 − 13x²/3456) > 0.
- **Limits.** The paper uses limits (a → 0⁺; x → π/2⁻). The Lean proofs use explicit witnesses
  x = arctan T with T chosen large.

## Not formalized

- **The constant 8/45** for 0 < a ≤ 1: neither the bound nor its sharpness.
- **The constant 16/π⁴** for a > 1: neither the bound nor its sharpness.
- **Theorem 3** (f(a, x) increasing in a), Lemmas 2–4, and the cited Theorem 1 of Sumner, Jagers,
  Vowe and Anglesio. The two missing constants depend on these.

## Reading choices

- **"Best possible for 0 < a ≤ 1" is read uniformly:** one constant valid for every
  a ∈ (0, 1] at once. Read per exponent, the claim c1 = 0 fails at a = 1, where the paper's own
  Theorem 1 gives 16/π⁴. The paper's proof obtains 0 from a → 0⁺, which only supports the
  uniform reading.
- **The per-exponent version is proved for a ∈ (0, 1) only.** This is stronger than the paper's
  statement, and it is labelled as such.
- **The non-existence of c2 holds for each fixed a > 1,** exactly as the paper states it.
- **Strict inequalities** are used, as in (5).

## Limits

- Compiled with Lean 4.33.1 / Mathlib v4.33.1, with no errors or warnings. It has not been tested
  on the site's v4.36.0.
- The proofs use `nlinarith`, `linarith`, `field_simp`, `positivity` and named `Real.rpow_*`
  lemmas. They contain no long `simp` chains and no large numeric powers.
- `#print axioms` on every main theorem gives only [propext, Classical.choice, Quot.sound].

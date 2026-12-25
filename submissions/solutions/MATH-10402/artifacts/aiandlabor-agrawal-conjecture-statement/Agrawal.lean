import Mathlib

/-!
# Agrawal's Conjecture (MATH-10402)

Formalization of Agrawal's conjecture: given coprime positive integers `n` and `r`, if
`(X - 1)^n ≡ X^n - 1 (mod n, X^r - 1)`, then either `n` is prime or `n^2 ≡ 1 (mod r)`.

- **Sources:**
  - Wikipedia, Agrawal's conjecture: <https://en.wikipedia.org/wiki/Agrawal%27s_conjecture>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - DeepMind formal-conjectures, `Wikipedia/AgrawalConjecture.lean`:
    <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/AgrawalConjecture.lean>
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the exact polynomial-congruence statement
  over `(ZMod n)[X]`, proves that every prime `p` satisfies the congruence for all `r`,
  proves that the boundary cases `n = 1` and `r = 1` satisfy the conclusion trivially,
  and checks the composite non-counterexample `(n, r) = (4, 7)`. It does not settle
  `AgrawalConjecture`.
- **Definition:** The double-modulus congruence `(X - 1)^n ≡ X^n - 1 (mod n, X^r - 1)`
  means that `X^r - 1` divides `(X - 1)^n - (X^n - 1)` in the polynomial ring
  `(ZMod n)[X]`, equivalently that `(X - 1)^n - (X^n - 1)` lies in the ideal
  `(n, X^r - 1)` of `ℤ[X]`.
-/

open Polynomial

/-- The polynomial congruence `(X - 1)^n ≡ X^n - 1 (mod n, X^r - 1)`, stated as
divisibility by `X^r - 1` in `(ZMod n)[X]`. -/
def AgrawalCongruence (n r : ℕ) : Prop :=
  (X ^ r - 1 : (ZMod n)[X]) ∣ ((X - 1) ^ n - (X ^ n - 1))

/-- The catalog statement (MATH-10402): for coprime positive integers `n` and `r`, if
`(X - 1)^n ≡ X^n - 1 (mod n, X^r - 1)`, then either `n` is prime or `n^2 ≡ 1 [MOD r]`. -/
def AgrawalConjecture : Prop :=
  ∀ n r : ℕ, 0 < n → 0 < r → Nat.Coprime n r →
    AgrawalCongruence n r → n.Prime ∨ n ^ 2 ≡ 1 [MOD r]

/-- Every prime `p` satisfies `(X - 1)^p = X^p - 1` in `(ZMod p)[X]`, hence satisfies
`AgrawalCongruence p r` for every `r`. -/
theorem agrawalCongruence_of_prime {p : ℕ} (hp : p.Prime) (r : ℕ) :
    AgrawalCongruence p r := by
  have : Fact p.Prime := ⟨hp⟩
  unfold AgrawalCongruence
  have hsub : ((X - 1 : (ZMod p)[X]) ^ p) = X ^ p - 1 := by
    rw [sub_pow_char, one_pow]
  rw [hsub, sub_self]
  exact dvd_zero _

/-- The boundary case `n = 1` satisfies the conclusion trivially for every `r`. -/
theorem agrawal_conclusion_one (r : ℕ) :
    (1 : ℕ).Prime ∨ 1 ^ 2 ≡ 1 [MOD r] :=
  Or.inr (by simp [Nat.ModEq])

/-- The boundary case `r = 1` satisfies the conclusion trivially for every `n`. -/
theorem agrawal_conclusion_mod_one (n : ℕ) :
    n.Prime ∨ n ^ 2 ≡ 1 [MOD 1] :=
  Or.inr (Nat.modEq_one)

/-- For `(n, r) = (4, 7)`, `4` is composite and `4^2 = 16 ≡ 2 ≢ 1 (mod 7)`. -/
theorem not_agrawal_conclusion_four_seven :
    ¬ ((4 : ℕ).Prime ∨ 4 ^ 2 ≡ 1 [MOD 7]) := by
  intro h
  rcases h with hp | hmod
  · exact absurd hp (by decide)
  · revert hmod
    decide

/-- For `(n, r) = (4, 7)`, `(X - 1)^4 - (X^4 - 1) = 2 * X^2 + 2` in `(ZMod 4)[X]` is
nonzero of degree `≤ 2 < 7`, so `X^7 - 1` does not divide it. -/
theorem not_agrawalCongruence_four_seven : ¬ AgrawalCongruence 4 7 := by
  intro hdvd
  rcases hdvd with ⟨q, hq⟩
  have hpoly : ((X - 1 : (ZMod 4)[X]) ^ 4 - (X ^ 4 - 1)) = C 2 * X ^ 2 + C 2 := by
    have h4 : (4 : (ZMod 4)[X]) = 0 := by
      change C (4 : ZMod 4) = 0
      simp [show (4 : ZMod 4) = 0 by decide]
    have h6 : (6 : (ZMod 4)[X]) = C 2 := by
      change C (6 : ZMod 4) = C 2
      simp [show (6 : ZMod 4) = 2 by decide]
    have h2 : (2 : (ZMod 4)[X]) = C 2 := rfl
    calc
      ((X - 1 : (ZMod 4)[X]) ^ 4 - (X ^ 4 - 1))
          = 2 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 := by ring
      _ = C 2 - 0 * X + C 2 * X ^ 2 - 0 * X ^ 3 := by rw [h2, h4, h6]
      _ = C 2 * X ^ 2 + C 2 := by ring
  have hne : ((X - 1 : (ZMod 4)[X]) ^ 4 - (X ^ 4 - 1)) ≠ 0 := by
    intro hz
    have := congrArg (eval (0 : ZMod 4)) hz
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_zero] at this
    revert this
    decide
  have hqne : q ≠ 0 := by
    intro hqz
    rw [hqz, mul_zero] at hq
    exact hne hq
  have hmonic : (X ^ 7 - 1 : (ZMod 4)[X]).Monic := monic_X_pow_sub_C 1 (by norm_num)
  have hdeg_eq : ((X - 1 : (ZMod 4)[X]) ^ 4 - (X ^ 4 - 1)).natDegree =
      (X ^ 7 - 1 : (ZMod 4)[X]).natDegree + q.natDegree := by
    rw [hq, hmonic.natDegree_mul' hqne]
  have hdeg_lhs : ((X - 1 : (ZMod 4)[X]) ^ 4 - (X ^ 4 - 1)).natDegree ≤ 2 := by
    rw [hpoly]
    compute_degree!
  have hdeg_rhs : (X ^ 7 - 1 : (ZMod 4)[X]).natDegree = 7 := by
    compute_degree!
  omega

import Mathlib

/-!
# Schinzel's Hypothesis H (MATH-10422)

Formalization of Schinzel's hypothesis H: for every finite collection of nonconstant
irreducible polynomials over the integers with positive leading coefficients, either
there are infinitely many positive integers `n` for which all the values are prime, or
some fixed divisor `m > 1` divides the product of the values for every `n`.

- **Sources:**
  - Wikipedia, Schinzel's hypothesis H: <https://en.wikipedia.org/wiki/Schinzel%27s_hypothesis_H>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - DeepMind formal-conjectures, `Wikipedia/Schinzel.lean`:
    <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Schinzel.lean>
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the statement and checks small
  examples: `X^2 + 1` and the twin-prime pair `X`, `X + 2` satisfy the hypotheses and
  have no fixed prime divisor, while `(X + 4)(X + 7)` is always even. It does not prove
  `SchinzelHypothesisH`.
- **Definition:** Polynomials are elements of `ℤ[X]`. "Nonconstant irreducible with
  positive leading coefficient" is `1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff`.
  A value is prime only when it is a positive prime, so `f(n)` is required to be
  positive and prime; negative values are not counted as prime. The fixed-divisor
  condition is stated as on Wikipedia: some integer `m > 1` divides
  `∏ fᵢ(n)` for every natural number `n`.
-/

open Polynomial Finset

/-- A polynomial over `ℤ` is nonconstant, irreducible, and has positive leading coefficient. -/
def AdmissiblePolynomial (f : ℤ[X]) : Prop :=
  1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff

/-- `n` makes every polynomial in `fs` take a positive prime value. -/
def SimultaneouslyPrimeAt (fs : Finset ℤ[X]) (n : ℕ) : Prop :=
  ∀ f ∈ fs, 0 < f.eval (n : ℤ) ∧ (f.eval (n : ℤ)).natAbs.Prime

/-- Some integer `m > 1` divides the product of the values at every natural number `n`. -/
def HasFixedDivisor (fs : Finset ℤ[X]) : Prop :=
  ∃ m : ℤ, 1 < m ∧ ∀ n : ℕ, m ∣ ∏ f ∈ fs, f.eval (n : ℤ)

/-- The catalog statement (MATH-10422), Schinzel's hypothesis H. -/
def SchinzelHypothesisH : Prop :=
  ∀ fs : Finset ℤ[X], (∀ f ∈ fs, AdmissiblePolynomial f) →
    {n : ℕ | SimultaneouslyPrimeAt fs n}.Infinite ∨ HasFixedDivisor fs

/-- The fixed-divisor condition is equivalent to the prime form on Wikipedia:
some prime `p` divides at least one value `fᵢ(n)` for every `n`. -/
theorem hasFixedDivisor_iff_prime (fs : Finset ℤ[X]) :
    HasFixedDivisor fs ↔
      ∃ p : ℕ, p.Prime ∧ ∀ n : ℕ, ∃ f ∈ fs, (p : ℤ) ∣ f.eval (n : ℤ) := by
  constructor
  · rintro ⟨m, hm, hdiv⟩
    have hm1 : m.natAbs ≠ 1 := by omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
    refine ⟨p, hp, fun n => ?_⟩
    have hp_m : (p : ℤ) ∣ m := by
      have : (p : ℤ) ∣ (m.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      exact Int.dvd_natAbs.mp this
    have hpdvd : (p : ℤ) ∣ ∏ f ∈ fs, f.eval (n : ℤ) := dvd_trans hp_m (hdiv n)
    have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨f, hf, hfd⟩ := (hpp.dvd_finsetProd_iff _).mp hpdvd
    exact ⟨f, hf, hfd⟩
  · rintro ⟨p, hp, h⟩
    refine ⟨p, by exact_mod_cast hp.one_lt, fun n => ?_⟩
    obtain ⟨f, hf, hdvd⟩ := h n
    exact dvd_trans hdvd (Finset.dvd_prod_of_mem (fun f => f.eval (n : ℤ)) hf)

theorem admissible_X_sq_add_one : AdmissiblePolynomial (X ^ 2 + 1 : ℤ[X]) := by
  refine ⟨?_, ?_, ?_⟩
  · have hd : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    have hne : (X ^ 2 + 1 : ℤ[X]) ≠ 0 := by
      intro h
      have := congrArg (fun f : ℤ[X] => f.eval 0) h
      norm_num at this
    rw [Polynomial.degree_eq_natDegree hne, hd]
    norm_num
  · rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast]
    · have h : (X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom ℚ) = X ^ 2 + 1 := by simp
      rw [h]
      apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      · have hd : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
        rw [hd]
        decide
      · intro x hx
        have hxx : x ^ 2 + 1 = 0 := by simpa [IsRoot] using hx
        nlinarith [sq_nonneg x]
    · exact Polynomial.Monic.isPrimitive (by monicity!)
  · have hm : (X ^ 2 + 1 : ℤ[X]).Monic := by monicity!
    rw [hm.leadingCoeff]
    norm_num

theorem admissible_X : AdmissiblePolynomial (X : ℤ[X]) := by
  refine ⟨?_, Polynomial.irreducible_X, ?_⟩
  · simp
  · simp

theorem admissible_X_add_two : AdmissiblePolynomial (X + 2 : ℤ[X]) := by
  refine ⟨?_, ?_, ?_⟩
  · have hd : (X + 2 : ℤ[X]).natDegree = 1 := by compute_degree!
    have hne : (X + 2 : ℤ[X]) ≠ 0 := by
      intro h
      have := congrArg (fun f : ℤ[X] => f.eval 0) h
      norm_num at this
    rw [Polynomial.degree_eq_natDegree hne, hd]
    norm_num
  · have h := Polynomial.irreducible_C_mul_X_add_C (R := ℤ) (a := 1) (b := 2)
      (by norm_num) isRelPrime_one_left
    simpa using h
  · have hm : (X + 2 : ℤ[X]).Monic := by simpa using Polynomial.monic_X_add_C (2 : ℤ)
    rw [hm.leadingCoeff]
    norm_num

/-- `X^2 + 1` has no fixed prime divisor: at `n = 1` its value is `2`, and at `n = 2`
its value is `5`. -/
theorem not_hasFixedDivisor_X_sq_add_one :
    ¬ HasFixedDivisor ({X ^ 2 + 1} : Finset ℤ[X]) := by
  rw [hasFixedDivisor_iff_prime]
  rintro ⟨p, hp, h⟩
  obtain ⟨f, hf, h1⟩ := h 1
  obtain ⟨g, hg, h2⟩ := h 2
  simp only [Finset.mem_singleton] at hf hg
  subst hf
  subst hg
  have e1 : (X ^ 2 + 1 : ℤ[X]).eval ((1 : ℕ) : ℤ) = 2 := by norm_num
  have e2 : (X ^ 2 + 1 : ℤ[X]).eval ((2 : ℕ) : ℤ) = 5 := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  have hp2 : p ∣ 2 := by exact_mod_cast h1
  have hp5 : p ∣ 5 := by exact_mod_cast h2
  have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  subst hp_eq
  exact absurd hp5 (by decide)

/-- The twin-prime pair `X`, `X + 2` has no fixed prime divisor: at `n = 1` the values are
`1` and `3`, and at `n = 2` they are `2` and `4`. -/
theorem not_hasFixedDivisor_twin :
    ¬ HasFixedDivisor ({X, X + 2} : Finset ℤ[X]) := by
  rw [hasFixedDivisor_iff_prime]
  rintro ⟨p, hp, h⟩
  -- At `n = 1`, `p` divides `1` or `3`.
  obtain ⟨f, hf, h1⟩ := h 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  have hp13 : p ∣ 1 ∨ p ∣ 3 := by
    rcases hf with rfl | rfl
    · left; exact_mod_cast (by simpa using h1 : (p : ℤ) ∣ 1)
    · right; exact_mod_cast (by simpa using h1 : (p : ℤ) ∣ 3)
  rcases hp13 with hd1 | hd3
  · exact hp.not_dvd_one hd1
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hd3
  subst hp3
  -- At `n = 2`, `3` would have to divide `2` or `4`.
  obtain ⟨g, hg, h2⟩ := h 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · have : (3 : ℕ) ∣ 2 := by exact_mod_cast (by have h2s := h2; simp at h2s)
    exact absurd this (by decide)
  · have : (3 : ℕ) ∣ 4 := by exact_mod_cast (by have h2s := h2; simp at h2s)
    exact absurd this (by decide)

/-- `(X + 4)(X + 7)` is always even, so `2` is a fixed divisor of `{X + 4, X + 7}`. -/
theorem hasFixedDivisor_X_add_four_X_add_seven :
    HasFixedDivisor ({X + 4, X + 7} : Finset ℤ[X]) := by
  refine ⟨2, by norm_num, fun n => ?_⟩
  have hne : (X + 4 : ℤ[X]) ≠ X + 7 := by
    intro h
    have := congrArg (fun f : ℤ[X] => f.eval 0) h
    norm_num at this
  rw [Finset.prod_pair hne]
  simp only [eval_add, eval_X, eval_ofNat]
  rcases Nat.even_or_odd n with h | h
  · have : Even ((n : ℤ) + 4) := by
      obtain ⟨k, hk⟩ := h
      exact ⟨k + 2, by omega⟩
    exact dvd_mul_of_dvd_left this.two_dvd _
  · have : Even ((n : ℤ) + 7) := by
      obtain ⟨k, hk⟩ := h
      exact ⟨k + 4, by omega⟩
    exact dvd_mul_of_dvd_right this.two_dvd _

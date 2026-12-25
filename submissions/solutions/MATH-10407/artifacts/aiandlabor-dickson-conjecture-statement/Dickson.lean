import Mathlib

/-!
# Dickson's Conjecture (MATH-10407)

Formalization of Dickson's conjecture: for any finite set of linear forms `a_i + b_i n`
with `a_i : ℤ` and `b_i : ℕ`, `b_i ≥ 1`, either there are infinitely many `n : ℕ` at
which all forms take positive prime values, or there is a prime `p` dividing
`∏ (a_i + b_i n)` for every `n : ℕ`.

- **Sources:**
  - Wikipedia, Dickson's conjecture: <https://en.wikipedia.org/wiki/Dickson%27s_conjecture>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - DeepMind formal-conjectures, `Wikipedia/DicksonConjecture.lean`:
    <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/DicksonConjecture.lean>
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the statement, proves that the product
  congruence-obstruction condition is equivalent to the per-form prime-obstruction
  condition, proves that the twin-prime family `{n, n + 2}` has no congruence
  obstruction, and proves that `{n, n + 1}` (at `p = 2`) and `{n, n + 2, n + 4}` (at
  `p = 3`) are obstructed. It does not prove `DicksonConjecture`.
- **Definition:** Each linear form is a pair `(a, b) : ℤ × ℕ` with `1 ≤ b`, evaluated at
  `n : ℕ` as `a + (b : ℤ) * (n : ℤ)`. A value is counted as prime only when it is
  strictly positive and its `natAbs` is prime.
-/

open Finset

/-- Evaluation of a linear form `(a, b) : ℤ × ℕ` at `n : ℕ`: `a + b * n`. -/
def evalLinearForm (ab : ℤ × ℕ) (n : ℕ) : ℤ :=
  ab.1 + (ab.2 : ℤ) * (n : ℤ)

/-- Every form in `fs` has positive leading coefficient `b ≥ 1`. -/
def AllPositiveSlope (fs : Finset (ℤ × ℕ)) : Prop :=
  ∀ ab ∈ fs, 1 ≤ ab.2

/-- Product-divisibility congruence obstruction: some prime `p` divides the product
`∏ ab ∈ fs, (a + b * n)` for every `n : ℕ`. -/
def HasFixedPrimeDivisor (fs : Finset (ℤ × ℕ)) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∀ n : ℕ, (p : ℤ) ∣ ∏ ab ∈ fs, evalLinearForm ab n

/-- Per-form congruence obstruction: some prime `p` divides at least one form
`a + b * n` for every `n : ℕ`. -/
def HasPrimeObstruction (fs : Finset (ℤ × ℕ)) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∀ n : ℕ, ∃ ab ∈ fs, (p : ℤ) ∣ evalLinearForm ab n

/-- The two congruence-obstruction conditions are equivalent because primes in `ℤ` are
prime elements. -/
theorem hasFixedPrimeDivisor_iff_hasPrimeObstruction (fs : Finset (ℤ × ℕ)) :
    HasFixedPrimeDivisor fs ↔ HasPrimeObstruction fs := by
  constructor
  · rintro ⟨p, hp, hdiv⟩
    refine ⟨p, hp, fun n => ?_⟩
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hd := hdiv n
    clear hdiv
    induction fs using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty] at hd
      exact absurd (isUnit_of_dvd_one hd) hprime.not_isUnit
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha] at hd
      rcases hprime.dvd_or_dvd hd with hda | hds
      · exact ⟨a, Finset.mem_insert_self a s, hda⟩
      · rcases ih hds with ⟨b, hb, hdb⟩
        exact ⟨b, Finset.mem_insert_of_mem hb, hdb⟩
  · rintro ⟨p, hp, hdiv⟩
    refine ⟨p, hp, fun n => ?_⟩
    rcases hdiv n with ⟨ab, hab, hd⟩
    exact dvd_trans hd (Finset.dvd_prod_of_mem _ hab)

/-- The set of `n : ℕ` where every linear form in `fs` takes a positive prime value. -/
def dicksonPrimeIndices (fs : Finset (ℤ × ℕ)) : Set ℕ :=
  {n : ℕ | ∀ ab ∈ fs, 0 < evalLinearForm ab n ∧ (evalLinearForm ab n).natAbs.Prime}

/-- The catalog statement (MATH-10407): Dickson's conjecture. -/
def DicksonConjecture : Prop :=
  ∀ fs : Finset (ℤ × ℕ), AllPositiveSlope fs → ¬ HasPrimeObstruction fs →
    (dicksonPrimeIndices fs).Infinite

/-- The twin-prime family `{n, n + 2}` has no congruence obstruction. -/
theorem twinPrimes_no_obstruction :
    ¬ HasPrimeObstruction ({(0, 1), (2, 1)} : Finset (ℤ × ℕ)) := by
  rintro ⟨p, hp, hdiv⟩
  by_cases hp2 : p = 2
  · subst hp2
    rcases hdiv 1 with ⟨ab, hab, hd⟩
    simp only [mem_insert, mem_singleton] at hab
    rcases hab with rfl | rfl <;>
      · simp only [evalLinearForm] at hd
        norm_num at hd
  · rcases hdiv 1 with ⟨ab, hab, hd⟩
    simp only [mem_insert, mem_singleton] at hab
    rcases hab with rfl | rfl
    · simp only [evalLinearForm] at hd
      have h1 : (p : ℤ) ∣ 1 := by simpa using hd
      have hle : p ≤ 1 := by
        have := Int.natAbs_dvd_natAbs.mpr h1
        simpa using Nat.le_of_dvd (by norm_num) this
      exact absurd hle (by have := hp.two_le; omega)
    · simp only [evalLinearForm] at hd
      have h3 : (p : ℤ) ∣ 3 := by simpa using hd
      have hp3 : p ∣ 3 := by
        have := Int.natAbs_dvd_natAbs.mpr h3
        simpa using this
      have hp_eq : p = 3 := by
        have hle := Nat.le_of_dvd (by norm_num) hp3
        have hge := hp.two_le
        omega
      subst hp_eq
      rcases hdiv 2 with ⟨ab2, hab2, hd2⟩
      simp only [mem_insert, mem_singleton] at hab2
      rcases hab2 with rfl | rfl <;>
        · simp only [evalLinearForm] at hd2
          norm_num at hd2

/-- The consecutive-integers family `{n, n + 1}` is obstructed at `p = 2`. -/
theorem consecutive_obstructed :
    HasPrimeObstruction ({(0, 1), (1, 1)} : Finset (ℤ × ℕ)) := by
  refine ⟨2, by norm_num, fun n => ?_⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨(0, 1), by simp, ?_⟩
    simp only [evalLinearForm]
    use k
    omega
  · refine ⟨(1, 1), by simp, ?_⟩
    simp only [evalLinearForm]
    use k + 1
    omega

/-- The triple `{n, n + 2, n + 4}` is obstructed at `p = 3`. -/
theorem triple_step_two_obstructed :
    HasPrimeObstruction ({(0, 1), (2, 1), (4, 1)} : Finset (ℤ × ℕ)) := by
  refine ⟨3, by norm_num, fun n => ?_⟩
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · refine ⟨(0, 1), by simp, ?_⟩
    simp only [evalLinearForm]
    use (n / 3 : ℕ)
    omega
  · refine ⟨(2, 1), by simp, ?_⟩
    simp only [evalLinearForm]
    use (n / 3 + 1 : ℕ)
    omega
  · refine ⟨(4, 1), by simp, ?_⟩
    simp only [evalLinearForm]
    use (n / 3 + 2 : ℕ)
    omega

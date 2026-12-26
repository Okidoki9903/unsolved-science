import Mathlib

/-!
# Wieferich Primes in Base 47 (MATH-10429)

Formalization of the open problem asking whether there exists any Wieferich prime in base 47,
i.e., a prime `p` satisfying `47^(p - 1) ≡ 1 [MOD p^2]`.

Base 47 is notable as the smallest integer base `a > 1` for which no base-`a` Wieferich prime is
known.

- **Sources:**
  - Wikipedia, Wieferich prime: <https://en.wikipedia.org/wiki/Wieferich_prime>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `IsWieferichPrimeBase47` and
  `ExistsWieferichPrimeBase47`, proves equivalence with the divisibility formulation
  `p^2 ∣ 47^(p - 1) - 1` and proves that `p ≠ 47` is automatic, and verifies that no prime
  `p ≤ 47` is a Wieferich prime in base 47. It does not settle `ExistsWieferichPrimeBase47`.
-/

/-- A natural number `p` is a Wieferich prime in base 47 if `p` is prime and
`47 ^ (p - 1) ≡ 1 [MOD p ^ 2]`. -/
def IsWieferichPrimeBase47 (p : ℕ) : Prop :=
  p.Prime ∧ 47 ^ (p - 1) ≡ 1 [MOD p ^ 2]

/-- Open problem (MATH-10429): does there exist any Wieferich prime in base 47? -/
def ExistsWieferichPrimeBase47 : Prop :=
  ∃ p : ℕ, IsWieferichPrimeBase47 p

/-- Any base-47 Wieferich prime is distinct from 47. -/
theorem isWieferichPrimeBase47_ne_47 {p : ℕ} (hp : IsWieferichPrimeBase47 p) : p ≠ 47 := by
  rintro rfl
  rcases hp with ⟨_, hmod⟩
  have h1 : 47 ^ 2 ∣ 47 ^ 46 := pow_dvd_pow 47 (by norm_num)
  have h2 : 47 ^ 46 % 47 ^ 2 = 0 := Nat.mod_eq_zero_of_dvd h1
  have h3 : 47 ^ 46 % 47 ^ 2 = 1 % 47 ^ 2 := hmod
  rw [h2] at h3
  norm_num at h3

/-- Equivalence between the congruence formulation and the divisibility formulation
`p ^ 2 ∣ 47 ^ (p - 1) - 1`. -/
theorem isWieferichPrimeBase47_iff_dvd (p : ℕ) :
    IsWieferichPrimeBase47 p ↔ p.Prime ∧ p ^ 2 ∣ 47 ^ (p - 1) - 1 := by
  unfold IsWieferichPrimeBase47
  constructor
  · rintro ⟨hp, hmod⟩
    refine ⟨hp, ?_⟩
    have hpos : 1 ≤ 47 ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
    exact (Nat.modEq_iff_dvd' hpos).mp hmod.symm
  · rintro ⟨hp, hdvd⟩
    refine ⟨hp, ?_⟩
    have hpos : 1 ≤ 47 ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
    exact ((Nat.modEq_iff_dvd' hpos).mpr hdvd).symm

/-- Small primes `p ≤ 47` are not Wieferich primes in base 47. -/
theorem not_isWieferichPrimeBase47_2 : ¬ IsWieferichPrimeBase47 2 := by
  unfold IsWieferichPrimeBase47 Nat.ModEq; norm_num
theorem not_isWieferichPrimeBase47_3 : ¬ IsWieferichPrimeBase47 3 := by
  unfold IsWieferichPrimeBase47 Nat.ModEq; norm_num
theorem not_isWieferichPrimeBase47_5 : ¬ IsWieferichPrimeBase47 5 := by
  unfold IsWieferichPrimeBase47 Nat.ModEq; norm_num
theorem not_isWieferichPrimeBase47_7 : ¬ IsWieferichPrimeBase47 7 := by
  unfold IsWieferichPrimeBase47 Nat.ModEq; norm_num
theorem not_isWieferichPrimeBase47_11 : ¬ IsWieferichPrimeBase47 11 := by
  unfold IsWieferichPrimeBase47 Nat.ModEq; norm_num
theorem not_isWieferichPrimeBase47_13 : ¬ IsWieferichPrimeBase47 13 := by
  unfold IsWieferichPrimeBase47 Nat.ModEq; norm_num
theorem not_isWieferichPrimeBase47_17 : ¬ IsWieferichPrimeBase47 17 := by
  unfold IsWieferichPrimeBase47 Nat.ModEq; norm_num
theorem not_isWieferichPrimeBase47_47 : ¬ IsWieferichPrimeBase47 47 :=
  fun h => isWieferichPrimeBase47_ne_47 h rfl

import Mathlib

/-!
# Wieferich Primes (MATH-10450)

Formalization of the open problem asking whether there are infinitely many Wieferich primes,
i.e. primes `p` satisfying `p^2 ∣ 2^(p - 1) - 1` (equivalently `2^(p - 1) ≡ 1 [MOD p^2]`).

- **Sources:**
  - Wikipedia, Wieferich prime: <https://en.wikipedia.org/wiki/Wieferich_prime>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `IsWieferichPrime` and
  `InfinitelyManyWieferichPrimes`, proves equivalence between the divisibility and modular
  congruence formulations, rules out `p = 2, 3, 5, 7`, and verifies that `1093` is a Wieferich
  prime by repeated modular squaring. It does not settle `InfinitelyManyWieferichPrimes`.
-/

/-- A prime `p` is a Wieferich prime if `p^2 ∣ 2^(p - 1) - 1`. -/
def IsWieferichPrime (p : ℕ) : Prop :=
  p.Prime ∧ p ^ 2 ∣ 2 ^ (p - 1) - 1

/-- Open problem (MATH-10450): are there infinitely many Wieferich primes? -/
def InfinitelyManyWieferichPrimes : Prop :=
  Set.Infinite {p : ℕ | IsWieferichPrime p}

/-- Equivalence between the divisibility definition and the congruence
`2^(p - 1) ≡ 1 [MOD p^2]`. -/
theorem isWieferichPrime_iff_modEq (p : ℕ) :
    IsWieferichPrime p ↔ p.Prime ∧ 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  unfold IsWieferichPrime
  have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h1]

/-! ### Small checks and verification of `p = 1093` -/

theorem not_isWieferichPrime_two : ¬ IsWieferichPrime 2 := by
  rw [isWieferichPrime_iff_modEq]
  norm_num [Nat.ModEq]

theorem not_isWieferichPrime_three : ¬ IsWieferichPrime 3 := by
  rw [isWieferichPrime_iff_modEq]
  norm_num [Nat.ModEq]

theorem not_isWieferichPrime_five : ¬ IsWieferichPrime 5 := by
  rw [isWieferichPrime_iff_modEq]
  norm_num [Nat.ModEq]

theorem not_isWieferichPrime_seven : ¬ IsWieferichPrime 7 := by
  rw [isWieferichPrime_iff_modEq]
  norm_num [Nat.ModEq]

/-- The smallest Wieferich prime is `1093` (Meissner, 1913). -/
theorem isWieferichPrime_1093 : IsWieferichPrime 1093 := by
  rw [isWieferichPrime_iff_modEq]
  refine ⟨by norm_num, ?_⟩
  have h14 : 2 ^ 14 ≡ 16384 [MOD 1093 ^ 2] := by norm_num [Nat.ModEq]
  have h28 : 2 ^ 28 ≡ 834080 [MOD 1093 ^ 2] := by
    have h : 2 ^ 28 ≡ 16384 ^ 2 [MOD 1093 ^ 2] := by
      rw [show (28 : ℕ) = 14 * 2 from rfl, pow_mul]
      exact h14.pow 2
    exact h.trans (by norm_num [Nat.ModEq])
  have h84 : 2 ^ 84 ≡ 230431 [MOD 1093 ^ 2] := by
    have h : 2 ^ 84 ≡ 834080 ^ 3 [MOD 1093 ^ 2] := by
      rw [show (84 : ℕ) = 28 * 3 from rfl, pow_mul]
      exact h28.pow 3
    exact h.trans (by norm_num [Nat.ModEq])
  have h252 : 2 ^ 252 ≡ 587321 [MOD 1093 ^ 2] := by
    have h : 2 ^ 252 ≡ 230431 ^ 3 [MOD 1093 ^ 2] := by
      rw [show (252 : ℕ) = 84 * 3 from rfl, pow_mul]
      exact h84.pow 3
    exact h.trans (by norm_num [Nat.ModEq])
  have h504 : 2 ^ 504 ≡ 615483 [MOD 1093 ^ 2] := by
    have h : 2 ^ 504 ≡ 587321 ^ 2 [MOD 1093 ^ 2] := by
      rw [show (504 : ℕ) = 252 * 2 from rfl, pow_mul]
      exact h252.pow 2
    exact h.trans (by norm_num [Nat.ModEq])
  have h1008 : 2 ^ 1008 ≡ 903985 [MOD 1093 ^ 2] := by
    have h : 2 ^ 1008 ≡ 615483 ^ 2 [MOD 1093 ^ 2] := by
      rw [show (1008 : ℕ) = 504 * 2 from rfl, pow_mul]
      exact h504.pow 2
    exact h.trans (by norm_num [Nat.ModEq])
  have h1092 : 2 ^ 1092 ≡ 1 [MOD 1093 ^ 2] := by
    have h : 2 ^ 1092 ≡ 903985 * 230431 [MOD 1093 ^ 2] := by
      rw [show (1092 : ℕ) = 1008 + 84 from rfl, pow_add]
      exact h1008.mul h84
    exact h.trans (by norm_num [Nat.ModEq])
  change 2 ^ (1093 - 1) ≡ 1 [MOD 1093 ^ 2]
  rw [show (1093 - 1 : ℕ) = 1092 from rfl]
  exact h1092

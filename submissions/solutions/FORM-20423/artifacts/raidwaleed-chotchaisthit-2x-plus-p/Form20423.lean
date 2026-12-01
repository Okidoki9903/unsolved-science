import Mathlib

/-!
# FORM-20423: the equation `2^x + p = z^2` for `p = 7, 13, 29, 37, 257` (Burshtein, 2018)

Source: N. Burshtein, "All the Solutions to an Open Problem of S. Chotchaisthit on the Diophantine
Equation 2^x + p^y = z^2 when p are Particular Primes and y = 1", Ann. Pure Appl. Math. 16(1) (2018),
31-35, Lemmas 3.1-3.3.  PARTIAL: for `p = 257` only the case of even `x` is proved (see SOLUTION.md).
-/

namespace Form20423

lemma sq_mod_eight (z : ℕ) : z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := by
  have h : z ^ 2 % 8 = (z % 8) ^ 2 % 8 := Nat.pow_mod z 2 8
  have hlt : z % 8 < 8 := Nat.mod_lt z (by norm_num)
  interval_cases hz : z % 8 <;> simp [h]

lemma two_pow_mod_eight (y : ℕ) : 2 ^ (y + 3) % 8 = 0 := by
  rw [pow_add]
  norm_num [Nat.mul_mod]

/-- Lemma 3.1: the only solution of `2^x + 7 = z^2` in non-negative integers is `x = 1, z = 3`. -/
theorem seven (x z : ℕ) : 2 ^ x + 7 = z ^ 2 ↔ x = 1 ∧ z = 3 := by
  constructor
  · intro h
    rcases Nat.lt_or_ge x 3 with hx | hx
    · interval_cases x
      · have hz : z ≤ 3 := by nlinarith
        interval_cases z <;> omega
      · have hz : z ≤ 3 := by nlinarith
        interval_cases z <;> omega
      · have hz : z ≤ 4 := by nlinarith
        interval_cases z <;> omega
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 3 := ⟨x - 3, by omega⟩
      have h1 := two_pow_mod_eight y
      have h2 := sq_mod_eight z
      omega
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Lemma 3.2 (`p = 13`): `2^x + 13 = z^2` has no solution. -/
theorem thirteen (x z : ℕ) : 2 ^ x + 13 ≠ z ^ 2 := by
  intro h
  rcases Nat.lt_or_ge x 3 with hx | hx
  · interval_cases x <;>
      · have hz : z ≤ 5 := by nlinarith
        interval_cases z <;> omega
  · obtain ⟨y, rfl⟩ : ∃ y, x = y + 3 := ⟨x - 3, by omega⟩
    have h1 := two_pow_mod_eight y
    have h2 := sq_mod_eight z
    omega

/-- Lemma 3.2 (`p = 29`). -/
theorem twentynine (x z : ℕ) : 2 ^ x + 29 ≠ z ^ 2 := by
  intro h
  rcases Nat.lt_or_ge x 3 with hx | hx
  · interval_cases x <;>
      · have hz : z ≤ 6 := by nlinarith
        interval_cases z <;> omega
  · obtain ⟨y, rfl⟩ : ∃ y, x = y + 3 := ⟨x - 3, by omega⟩
    have h1 := two_pow_mod_eight y
    have h2 := sq_mod_eight z
    omega

/-- Lemma 3.2 (`p = 37`). -/
theorem thirtyseven (x z : ℕ) : 2 ^ x + 37 ≠ z ^ 2 := by
  intro h
  rcases Nat.lt_or_ge x 3 with hx | hx
  · interval_cases x <;>
      · have hz : z ≤ 7 := by nlinarith
        interval_cases z <;> omega
  · obtain ⟨y, rfl⟩ : ∃ y, x = y + 3 := ⟨x - 3, by omega⟩
    have h1 := two_pow_mod_eight y
    have h2 := sq_mod_eight z
    omega

/-- Lemma 3.3 (even `x`): `2^(2t) + 257 = z^2` iff `t = 7` and `z = 129`. -/
theorem even_case (t z : ℕ) : 2 ^ (2 * t) + 257 = z ^ 2 ↔ t = 7 ∧ z = 129 := by
  constructor
  · intro h
    have ha : 2 ^ (2 * t) = (2 ^ t) ^ 2 := by rw [pow_mul']
    rw [ha] at h
    set a := 2 ^ t with ha'
    have hza : a < z := by nlinarith
    obtain ⟨d, rfl⟩ : ∃ d, z = a + d := ⟨z - a, by omega⟩
    have hd : d * (2 * a + d) = 257 := by nlinarith
    have hp : Nat.Prime 257 := by norm_num
    have hdv : d ∣ 257 := ⟨2 * a + d, hd.symm⟩
    rcases (Nat.dvd_prime hp).1 hdv with h1 | h1
    · subst h1
      have ha2 : a = 128 := by omega
      have ht : t = 7 := by
        have : (2 : ℕ) ^ t = 2 ^ 7 := by rw [← ha']; omega
        exact Nat.pow_right_injective (le_refl 2) this
      exact ⟨ht, by omega⟩
    · subst h1
      nlinarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- The two known solutions for `p = 257` (Lemma 3.3 (i), (ii)). -/
theorem two_solutions_257 : 2 ^ 14 + 257 = 129 ^ 2 ∧ 2 ^ 5 + 257 = 17 ^ 2 := by
  norm_num

/-- For `p = 257` and `x = 0`: no solution (Remark 3.1). -/
theorem x_zero (z : ℕ) : 2 ^ 0 + 257 ≠ z ^ 2 := by
  intro h
  have hz : z ≤ 17 := by nlinarith
  interval_cases z <;> omega

end Form20423

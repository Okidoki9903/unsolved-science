import Mathlib

/-!
# Lemoine's Conjecture (MATH-10331)

Formalization of Lemoine's conjecture (also known as Levy's conjecture): every odd integer
greater than `5` can be represented as the sum of an odd prime number and an even semiprime.

- **Sources:**
  - Wikipedia, Lemoine's conjecture: <https://en.wikipedia.org/wiki/Lemoine%27s_conjecture>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines even semiprimes `2 * q` (with `q` prime) and
  `LemoineConjecture`, proves that for odd `n > 5` requiring `p` to be an odd prime is
  equivalent to requiring `p` to be any prime (since `n = p + 2 * q` forces `p` to be odd),
  proves that `n = 5` has no such representation (showing why `5 < n` is sharp), and checks
  `n = 7, 9, 11, 13, 15, 17, 19`. It does not settle `LemoineConjecture`.
-/

/-- `m` is an even semiprime if `m = 2 * q` for some prime `q`. -/
def IsEvenSemiprime (m : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ m = 2 * q

/-- Lemoine's conjecture (MATH-10331): every odd integer `n > 5` is the sum of an odd prime `p`
and an even semiprime `m`. -/
def LemoineConjecture : Prop :=
  ∀ n : ℕ, Odd n → 5 < n → ∃ p m : ℕ, p.Prime ∧ Odd p ∧ IsEvenSemiprime m ∧ n = p + m

/-- Dropping the explicit `Odd p` requirement yields an equivalent statement, because `n` is
odd and `2 * q` is even. -/
theorem lemoineConjecture_iff_prime_add_two_mul_prime :
    LemoineConjecture ↔
      ∀ n : ℕ, Odd n → 5 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + 2 * q := by
  constructor
  · intro h n hn h5
    obtain ⟨p, m, hp, -, ⟨q, hq, rfl⟩, hEq⟩ := h n hn h5
    exact ⟨p, q, hp, hq, hEq⟩
  · intro h n hn h5
    obtain ⟨p, q, hp, hq, hEq⟩ := h n hn h5
    have hp_odd : Odd p := by
      rcases hn with ⟨k, hk⟩
      refine ⟨k - q, ?_⟩
      omega
    exact ⟨p, 2 * q, hp, hp_odd, ⟨q, hq, rfl⟩, hEq⟩

/-! ### Sharpness and small checks -/

/-- `n = 5` cannot be written as `p + 2 * q` with `p, q` prime, so `5 < n` is sharp. -/
theorem not_lemoine_5 : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 = p + 2 * q := by
  rintro ⟨p, q, hp, hq, hEq⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  omega

theorem lemoine_7 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 = p + 2 * q :=
  ⟨3, 2, by norm_num, by norm_num, by norm_num⟩

theorem lemoine_9 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 9 = p + 2 * q :=
  ⟨3, 3, by norm_num, by norm_num, by norm_num⟩

theorem lemoine_11 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 = p + 2 * q :=
  ⟨5, 3, by norm_num, by norm_num, by norm_num⟩

theorem lemoine_13 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 = p + 2 * q :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num⟩

theorem lemoine_15 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 15 = p + 2 * q :=
  ⟨5, 5, by norm_num, by norm_num, by norm_num⟩

theorem lemoine_17 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 17 = p + 2 * q :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num⟩

theorem lemoine_19 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 19 = p + 2 * q :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num⟩

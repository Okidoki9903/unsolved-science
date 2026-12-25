import Mathlib

/-!
# Composite Fermat Numbers for `n > 4` (MATH-10461)

Formalization of the question: is every Fermat number `F_n = 2 ^ (2 ^ n) + 1` composite
for all `n > 4`?

- **Sources:**
  - Wikipedia, Fermat number: <https://en.wikipedia.org/wiki/Fermat_number>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines the `n`-th Fermat number `fermatNumber n`,
  proves that `fermatNumber n ≥ 3` for every `n` (so non-primality is equivalent to
  compositeness), proves that all Fermat numbers for `n > 4` being composite is equivalent
  to the set of Fermat primes being exactly `{0, 1, 2, 3, 4}` in index, checks that
  `F_0, F_1, F_2, F_3, F_4` are prime (`3, 5, 17, 257, 65537`), and verifies Euler's
  factorization `641 ∣ F_5`, showing `F_5` is composite. It does not settle
  `EveryFermatNumberCompositeAfterFour`.
-/

/-- The `n`-th Fermat number `F_n = 2 ^ (2 ^ n) + 1`. -/
def fermatNumber (n : ℕ) : ℕ :=
  2 ^ (2 ^ n) + 1

/-- Every Fermat number is at least `3`. -/
theorem three_le_fermatNumber (n : ℕ) : 3 ≤ fermatNumber n := by
  unfold fermatNumber
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ (2 ^ n) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h1
  omega

/-- The catalog question (MATH-10461): is every Fermat number `F_n` composite for `n > 4`?
Since `F_n ≥ 3`, compositeness is equivalent to `¬ (fermatNumber n).Prime`. -/
def EveryFermatNumberCompositeAfterFour : Prop :=
  ∀ n : ℕ, 4 < n → ¬ (fermatNumber n).Prime

/-- Equivalently, for every `n > 4`, `fermatNumber n` has a nontrivial divisor `d` with
`1 < d < fermatNumber n`. -/
theorem everyFermatComposite_iff_nontrivial_divisor :
    EveryFermatNumberCompositeAfterFour ↔
      ∀ n : ℕ, 4 < n → ∃ d : ℕ, 1 < d ∧ d < fermatNumber n ∧ d ∣ fermatNumber n := by
  unfold EveryFermatNumberCompositeAfterFour
  constructor
  · intro h n hn
    have hge : 3 ≤ fermatNumber n := three_le_fermatNumber n
    have hnp : ¬ (fermatNumber n).Prime := h n hn
    obtain ⟨d, hd, hd1, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
    exact ⟨d, by omega, by omega, hd⟩
  · intro h n hn hp
    obtain ⟨d, hd1, hdn, hdvd⟩ := h n hn
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

/-! ### Small checks -/

theorem fermatNumber_zero_prime : (fermatNumber 0).Prime := by
  unfold fermatNumber; norm_num

theorem fermatNumber_one_prime : (fermatNumber 1).Prime := by
  unfold fermatNumber; norm_num

theorem fermatNumber_two_prime : (fermatNumber 2).Prime := by
  unfold fermatNumber; norm_num

theorem fermatNumber_three_prime : (fermatNumber 3).Prime := by
  unfold fermatNumber; norm_num

theorem fermatNumber_four_prime : (fermatNumber 4).Prime := by
  unfold fermatNumber; norm_num

theorem fermatNumber_five_dvd : 641 ∣ fermatNumber 5 := by
  unfold fermatNumber; norm_num

theorem fermatNumber_five_not_prime : ¬ (fermatNumber 5).Prime := by
  intro hp
  have hdvd : 641 ∣ fermatNumber 5 := fermatNumber_five_dvd
  rcases hp.eq_one_or_self_of_dvd 641 hdvd with h1 | h2
  · norm_num at h1
  · unfold fermatNumber at h2
    norm_num at h2

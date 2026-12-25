import Mathlib

/-!
# Lehmer's Totient Problem (MATH-10304)

Formalization of Lehmer's totient problem: if `φ(n)` divides `n - 1`, must `n` be prime?

- **Sources:**
  - Wikipedia, Lehmer's totient problem: <https://en.wikipedia.org/wiki/Lehmer%27s_totient_problem>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `LehmerTotientConjecture` with the necessary
  domain guard `2 ≤ n`, proves that every prime `p` satisfies `Nat.totient p ∣ p - 1` (yielding
  an `↔` characterization equivalent to the conjecture), proves that `n = 0` and `n = 1` both
  satisfy `Nat.totient n ∣ n - 1` in `ℕ` while failing to be prime (showing why `2 ≤ n` is
  essential), and checks small composite numbers `4, 6, 9, 15`. It does not settle
  `LehmerTotientConjecture`.
-/

/-- Lehmer's totient conjecture (MATH-10304): for every integer `n ≥ 2`, if `φ(n) ∣ n - 1`,
then `n` is prime. -/
def LehmerTotientConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → Nat.totient n ∣ n - 1 → n.Prime

/-- Every prime `p` satisfies `φ(p) ∣ p - 1`, since `φ(p) = p - 1`. -/
theorem totient_dvd_sub_one_of_prime {p : ℕ} (hp : p.Prime) : Nat.totient p ∣ p - 1 := by
  rw [Nat.totient_prime hp]

/-- Lehmer's totient conjecture is equivalent to the biconditional `φ(n) ∣ n - 1 ↔ n.Prime`
for all `n ≥ 2`. -/
theorem lehmerTotientConjecture_iff_biconditional :
    LehmerTotientConjecture ↔ ∀ n : ℕ, 2 ≤ n → (Nat.totient n ∣ n - 1 ↔ n.Prime) := by
  constructor
  · intro h n hn
    exact ⟨h n hn, totient_dvd_sub_one_of_prime⟩
  · intro h n hn hdvd
    exact (h n hn).mp hdvd

/-- Equivalently, there is no composite integer `n ≥ 2` with `φ(n) ∣ n - 1`. -/
theorem lehmerTotientConjecture_iff_no_composite :
    LehmerTotientConjecture ↔ ¬ ∃ n : ℕ, 2 ≤ n ∧ ¬ n.Prime ∧ Nat.totient n ∣ n - 1 := by
  unfold LehmerTotientConjecture
  constructor
  · rintro h ⟨n, hn, hnp, hdvd⟩
    exact hnp (h n hn hdvd)
  · intro h n hn hdvd
    by_contra hnp
    exact h ⟨n, hn, hnp, hdvd⟩

/-! ### Domain guard and small checks -/

/-- Without `2 ≤ n`, `n = 1` is a trivial non-prime satisfying `φ(1) ∣ 1 - 1`. -/
theorem totient_one_dvd_zero : Nat.totient 1 ∣ 1 - 1 ∧ ¬ Nat.Prime 1 := by
  constructor
  · simp
  · exact Nat.not_prime_one

/-- Without `2 ≤ n`, `n = 0` is a trivial non-prime satisfying `φ(0) ∣ 0 - 1` in `ℕ`. -/
theorem totient_zero_dvd_zero : Nat.totient 0 ∣ 0 - 1 ∧ ¬ Nat.Prime 0 := by
  constructor
  · simp
  · exact Nat.not_prime_zero

theorem not_totient_dvd_sub_one_4 : ¬ (Nat.totient 4 ∣ 4 - 1) := by decide
theorem not_totient_dvd_sub_one_6 : ¬ (Nat.totient 6 ∣ 6 - 1) := by decide
theorem not_totient_dvd_sub_one_9 : ¬ (Nat.totient 9 ∣ 9 - 1) := by decide
theorem not_totient_dvd_sub_one_15 : ¬ (Nat.totient 15 ∣ 15 - 1) := by decide

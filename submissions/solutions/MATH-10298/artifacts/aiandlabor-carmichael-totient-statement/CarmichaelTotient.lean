import Mathlib

/-!
# Carmichael's Totient Function Conjecture (MATH-10298)

Formalization of Carmichael's totient function conjecture: every value of Euler's totient
function `φ` is attained at least twice, i.e. for every `n ≥ 1` there is `m ≠ n` with
`φ(m) = φ(n)`.

- **Sources:**
  - Wikipedia, Carmichael's totient function conjecture:
    <https://en.wikipedia.org/wiki/Carmichael%27s_totient_function_conjecture>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - DeepMind formal-conjectures, `Wikipedia/CarmichaelTotient.lean`:
    <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/CarmichaelTotient.lean>
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the statement, proves that it is
  equivalent to the formulation "for every `k`, if `k` is a totient value then at least two
  positive integers have totient `k`", proves that every odd `n` has the partner `2 * n`,
  proves that `n = 1` has the partner `2`, and checks the partners of `2, 3, 4, 5, 6`. It
  does not prove `CarmichaelTotientConjecture`.
- **Definition:** The conjecture is quantified over positive `n` only. This matters:
  `φ(0) = 0`, while `φ(m) ≥ 1` for every `m ≥ 1`, so `0` is the unique natural number with
  totient `0` (proved below as `zero_totient_unique`). Dropping `0 < n` would make the
  formal statement false for a trivial reason.
-/

open Nat

/-- `n` has a partner: some `m ≠ n` with `φ(m) = φ(n)`. -/
def HasTotientPartner (n : ℕ) : Prop :=
  ∃ m : ℕ, m ≠ n ∧ m.totient = n.totient

/-- The catalog statement (MATH-10298): every value of Euler's totient function has
multiplicity greater than `1`, stated for positive `n`. -/
def CarmichaelTotientConjecture : Prop :=
  ∀ n : ℕ, 0 < n → HasTotientPartner n

/-- Multiplicity formulation: every totient value `k` of a positive integer is attained by
at least two distinct positive integers. -/
def EveryTotientValueHasMultiplicityGtOne : Prop :=
  ∀ k : ℕ, (∃ n : ℕ, 0 < n ∧ n.totient = k) →
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ n ≠ m ∧ n.totient = k ∧ m.totient = k

/-- The partner formulation and the multiplicity formulation are equivalent. -/
theorem carmichaelTotientConjecture_iff_multiplicity :
    CarmichaelTotientConjecture ↔ EveryTotientValueHasMultiplicityGtOne := by
  constructor
  · intro h k ⟨n, hn, hnk⟩
    obtain ⟨m, hmn, hm⟩ := h n hn
    have hm0 : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      subst this
      rw [Nat.totient_zero] at hm
      have := Nat.totient_pos.mpr hn
      omega
    exact ⟨n, m, hn, hm0, hmn.symm, hnk, hm.trans hnk⟩
  · intro h n hn
    obtain ⟨a, b, _, _, hab, ha, hb⟩ := h n.totient ⟨n, hn, rfl⟩
    by_cases han : a = n
    · subst han
      exact ⟨b, hab.symm, hb⟩
    · exact ⟨a, han, ha⟩

/-- `0` is the unique natural number whose totient is `0`, which is why the conjecture
must be restricted to positive `n`. -/
theorem zero_totient_unique : ∀ m : ℕ, m.totient = (0 : ℕ).totient → m = 0 := by
  intro m hm
  rw [Nat.totient_zero] at hm
  exact Nat.totient_eq_zero.mp hm

/-- Every odd `n` has the partner `2 * n`, since `φ(2 * n) = φ(n)` for odd `n`. -/
theorem hasTotientPartner_of_odd {n : ℕ} (hn : Odd n) : HasTotientPartner n := by
  refine ⟨2 * n, ?_, ?_⟩
  · have := hn.pos
    omega
  · rw [Nat.totient_mul (Nat.coprime_two_left.mpr hn), Nat.totient_two, one_mul]

/-- `n = 1` has the partner `2`. -/
theorem hasTotientPartner_one : HasTotientPartner 1 :=
  hasTotientPartner_of_odd odd_one

/-- `φ(2) = φ(1) = 1`. -/
theorem hasTotientPartner_two : HasTotientPartner 2 :=
  ⟨1, by norm_num, by decide⟩

/-- `3` is odd, so `6` is a partner. -/
theorem hasTotientPartner_three : HasTotientPartner 3 :=
  hasTotientPartner_of_odd (by decide)

/-- `φ(4) = φ(3) = 2`. -/
theorem hasTotientPartner_four : HasTotientPartner 4 :=
  ⟨3, by norm_num, by decide⟩

/-- `5` is odd, so `10` is a partner. -/
theorem hasTotientPartner_five : HasTotientPartner 5 :=
  hasTotientPartner_of_odd (by decide)

/-- `φ(6) = φ(3) = 2`. -/
theorem hasTotientPartner_six : HasTotientPartner 6 :=
  ⟨3, by norm_num, by decide⟩

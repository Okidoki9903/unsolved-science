import Mathlib

/-!
# Amicable Numbers of Opposite Parity (MATH-10314)

Formalization of the question: are there any pairs of amicable numbers which have
opposite parity?

- **Sources:**
  - Wikipedia, Amicable numbers: <https://en.wikipedia.org/wiki/Amicable_numbers>
  - DeepMind formal-conjectures, `Wikipedia/AmicableNumbers.lean`:
    <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/AmicableNumbers.lean>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement, proves that the amicable
  relation is symmetric, proves that the opposite-parity condition `Even a ↔ Odd b` is
  equivalent to "one of `a`, `b` is even and the other is odd", proves that `(220, 284)` is
  an amicable pair of two even numbers, and proves that no amicable pair contains `1`.
  It does not prove or disprove `OppositeParityAmicableExists`.
- **Definition:** `a` and `b` are amicable when they are distinct, positive, and each equals
  the sum of the proper divisors of the other, i.e. `σ(a) = a + b` and `σ(b) = a + b`.
  Distinctness excludes perfect numbers, which would otherwise pair with themselves.
-/

/-- `a` and `b` form an amicable pair: distinct positive integers, each the sum of the
proper divisors of the other. -/
def IsAmicable (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a ≠ b ∧
    ∑ d ∈ a.divisors, d = a + b ∧ ∑ d ∈ b.divisors, d = a + b

/-- The catalog question (MATH-10314): does an amicable pair of opposite parity exist? -/
def OppositeParityAmicableExists : Prop :=
  ∃ a b : ℕ, IsAmicable a b ∧ (Even a ↔ Odd b)

/-- `a` and `b` have opposite parity: one is even and the other is odd. -/
def OppositeParity (a b : ℕ) : Prop :=
  (Even a ∧ Odd b) ∨ (Odd a ∧ Even b)

/-- The condition `Even a ↔ Odd b` says exactly that `a` and `b` have opposite parity. -/
theorem even_iff_odd_iff_oppositeParity (a b : ℕ) :
    (Even a ↔ Odd b) ↔ OppositeParity a b := by
  unfold OppositeParity
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · constructor
    · intro h
      exact absurd (h.mp ha) (Nat.not_odd_iff_even.mpr hb)
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact absurd h (Nat.not_odd_iff_even.mpr hb)
      · exact absurd h (Nat.not_odd_iff_even.mpr ha)
  · exact ⟨fun _ => Or.inl ⟨ha, hb⟩, fun _ => iff_of_true ha hb⟩
  · exact ⟨fun _ => Or.inr ⟨ha, hb⟩, fun _ => iff_of_false (Nat.not_even_iff_odd.mpr ha)
      (Nat.not_odd_iff_even.mpr hb)⟩
  · constructor
    · intro h
      exact absurd (h.mpr hb) (Nat.not_even_iff_odd.mpr ha)
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd h (Nat.not_even_iff_odd.mpr ha)
      · exact absurd h (Nat.not_even_iff_odd.mpr hb)

/-- The amicable relation is symmetric. -/
theorem isAmicable_symm {a b : ℕ} (h : IsAmicable a b) : IsAmicable b a := by
  obtain ⟨ha, hb, hne, h1, h2⟩ := h
  exact ⟨hb, ha, hne.symm, by omega, by omega⟩

/-- The classical amicable pair `(220, 284)`. -/
theorem amicable_220_284 : IsAmicable 220 284 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide, by decide⟩

/-- Both members of `(220, 284)` are even, so this pair does not have opposite parity. -/
theorem amicable_220_284_same_parity : Even 220 ∧ Even 284 ∧ ¬ OppositeParity 220 284 := by
  refine ⟨by decide, by decide, ?_⟩
  rintro (⟨_, h⟩ | ⟨h, _⟩)
  · exact (Nat.not_odd_iff_even.mpr (by decide)) h
  · exact (Nat.not_odd_iff_even.mpr (by decide)) h

/-- No amicable pair contains `1` on the left: the divisor sum of `1` is `1`, so
`σ(1) = 1 + b` forces `b = 0`. -/
theorem not_isAmicable_one_left (b : ℕ) : ¬ IsAmicable 1 b := by
  rintro ⟨_, hb, _, h1, _⟩
  have : ∑ d ∈ Nat.divisors 1, d = 1 := by decide
  omega

/-- No amicable pair contains `1` on the right. -/
theorem not_isAmicable_one_right (a : ℕ) : ¬ IsAmicable a 1 :=
  fun h => not_isAmicable_one_left a (isAmicable_symm h)

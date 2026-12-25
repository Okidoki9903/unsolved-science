import Mathlib

/-!
# Betrothed Numbers of the Same Parity (MATH-10315)

Formalization of the question: are there any pairs of betrothed (quasi-amicable) numbers which
have the same parity?

- **Sources:**
  - Wikipedia, Betrothed numbers: <https://en.wikipedia.org/wiki/Betrothed_numbers>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines proper divisor sum `s(n)`, full divisor sum
  `σ(n)`, betrothed pairs `(a, b)` (positive, distinct, `s(a) = b + 1` and `s(b) = a + 1`),
  and `ExistsSameParityBetrothedPair`. It proves equivalence with the full divisor-sum
  formulation `σ(a) = a + b + 1 ∧ σ(b) = a + b + 1`, symmetry, and equivalence with an ordered
  formulation `a < b`, and checks that `(48, 75)` and `(140, 195)` are betrothed pairs of
  opposite parity. It does not settle `ExistsSameParityBetrothedPair`.
-/

/-- The sum of proper divisors `s(n) = ∑_{d ∣ n, d < n} d`. -/
def properDivisorSum (n : ℕ) : ℕ :=
  (Nat.properDivisors n).sum id

/-- The sum of all positive divisors `σ(n) = ∑_{d ∣ n} d`. -/
def divisorSum (n : ℕ) : ℕ :=
  (Nat.divisors n).sum id

/-- Positive distinct integers `(a, b)` form a betrothed (quasi-amicable) pair if
`s(a) = b + 1` and `s(b) = a + 1`. -/
def IsBetrothedPair (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a ≠ b ∧ properDivisorSum a = b + 1 ∧ properDivisorSum b = a + 1

/-- The catalog question (MATH-10315): does there exist a pair of betrothed numbers having the
same parity? -/
def ExistsSameParityBetrothedPair : Prop :=
  ∃ a b : ℕ, IsBetrothedPair a b ∧ (Even a ↔ Even b)

/-- For `n > 0`, `σ(n) = s(n) + n`. -/
theorem divisorSum_eq_properDivisorSum_add {n : ℕ} (hn : 0 < n) :
    divisorSum n = properDivisorSum n + n := by
  unfold divisorSum properDivisorSum
  have hnot : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
  rw [← Nat.insert_self_properDivisors (Nat.ne_of_gt hn), Finset.sum_insert hnot]
  simp [Nat.add_comm]

/-- Equivalence with the full divisor-sum formulation `σ(a) = σ(b) = a + b + 1`. -/
theorem isBetrothedPair_iff_divisorSum (a b : ℕ) :
    IsBetrothedPair a b ↔
      0 < a ∧ 0 < b ∧ a ≠ b ∧ divisorSum a = a + b + 1 ∧ divisorSum b = a + b + 1 := by
  unfold IsBetrothedPair
  constructor
  · rintro ⟨ha, hb, hne, hsa, hsb⟩
    refine ⟨ha, hb, hne, ?_, ?_⟩
    · rw [divisorSum_eq_properDivisorSum_add ha, hsa]; omega
    · rw [divisorSum_eq_properDivisorSum_add hb, hsb]; omega
  · rintro ⟨ha, hb, hne, hda, hdb⟩
    refine ⟨ha, hb, hne, ?_, ?_⟩
    · have := divisorSum_eq_properDivisorSum_add ha; omega
    · have := divisorSum_eq_properDivisorSum_add hb; omega

/-- `IsBetrothedPair` is symmetric. -/
theorem isBetrothedPair_comm {a b : ℕ} : IsBetrothedPair a b ↔ IsBetrothedPair b a := by
  unfold IsBetrothedPair
  tauto

/-- Equivalence with an ordered formulation `a < b`. -/
theorem existsSameParityBetrothedPair_iff_ordered :
    ExistsSameParityBetrothedPair ↔
      ∃ a b : ℕ, a < b ∧ IsBetrothedPair a b ∧ (Even a ↔ Even b) := by
  constructor
  · rintro ⟨a, b, hab, hpar⟩
    rcases lt_or_gt_of_ne hab.2.2.1 with hlt | hgt
    · exact ⟨a, b, hlt, hab, hpar⟩
    · exact ⟨b, a, hgt, isBetrothedPair_comm.mp hab, hpar.symm⟩
  · rintro ⟨a, b, -, hab, hpar⟩
    exact ⟨a, b, hab, hpar⟩

/-! ### Small checks -/

/-- `(48, 75)` is the smallest betrothed pair, and its members have opposite parity. -/
theorem betrothed_48_75 : IsBetrothedPair 48 75 ∧ ¬ (Even 48 ↔ Even 75) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  decide

/-- `(140, 195)` is the second smallest betrothed pair, also of opposite parity. -/
theorem betrothed_140_195 : IsBetrothedPair 140 195 ∧ ¬ (Even 140 ↔ Even 195) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  decide

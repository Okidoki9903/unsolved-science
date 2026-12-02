import Std

namespace MostProbableClade

/-- A positive denominator and two smaller capped factors propagate the same cap
for the normalized maximum shape probability. -/
theorem propagate_cap (b h : Nat → Rat) (cut : Nat) (a : Rat)
    (ha : 0 ≤ a) (hb : ∀ k, 0 ≤ b k)
    (initial : ∀ n, n ≤ cut → b n ≤ a)
    (den : ∀ n, cut < n → 0 < h n ∧ a ≤ h n)
    (split : ∀ n, cut < n → ∃ i j, i < n ∧ j < n ∧ h n * b n ≤ b i * b j) :
    ∀ n, b n ≤ a := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n ≤ cut
    · exact initial n small
    · have large : cut < n := by omega
      obtain ⟨i,j,hi,hj,hij⟩ := split n large
      obtain ⟨hpos,hcap⟩ := den n large
      have h₁ := Rat.mul_le_mul_of_nonneg_right (ih i hi) (hb j)
      have h₂ := Rat.mul_le_mul_of_nonneg_left (ih j hj) ha
      have h₃ := Rat.mul_le_mul_of_nonneg_right hcap ha
      have prod : h n * b n ≤ h n * a := by grind
      by_cases ok : b n ≤ a
      · exact ok
      · have less : a < b n := by grind
        have bad := Rat.mul_lt_mul_of_pos_left less hpos
        grind

end MostProbableClade

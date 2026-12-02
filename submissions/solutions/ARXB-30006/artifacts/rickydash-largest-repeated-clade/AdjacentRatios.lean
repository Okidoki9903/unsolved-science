import Std

namespace AdjacentRatios

def sumFirst : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n+1, f => sumFirst n f + f n

/-- Only positive deficits below the cutoff must be charged. This bound is
applied to both the lower deficit and the deficit from the upper barrier. -/
theorem prefix_charge (n m : Nat) (p w d : Nat → Rat) (c : Rat)
    (nonneg : ∀ i, 0 ≤ p i)
    (small : ∀ i, i < m → p i ≤ c * w i)
    (large : ∀ i, m ≤ i → d i ≤ 0) :
    sumFirst n (fun i => p i * d i) ≤
      c * sumFirst n (fun i => if i < m then w i * max (d i) 0 else 0) := by
  induction n with
  | zero => simp [sumFirst]
  | succ n ih =>
    simp only [sumFirst]
    by_cases h : n < m
    · simp [h]
      have h₁ := Rat.mul_le_mul_of_nonneg_left (show d n ≤ max (d n) 0 by grind) (nonneg n)
      have h₂ := Rat.mul_le_mul_of_nonneg_right (small n h) (show 0 ≤ max (d n) 0 by grind)
      grind
    · simp [h]
      have hh := Rat.mul_le_mul_of_nonneg_left (large n (by omega)) (nonneg n)
      grind

/-- Componentwise positivity gives the first Bonferroni product bound. -/
private theorem pair_complement (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1-a-b ≤ (1-a)*(1-b) := by
  have hh := Rat.mul_nonneg ha hb
  grind

theorem lower_scalar (x e : Rat) (hx : 0 ≤ x) (small : x ≤ 1/2)
    (he : 0 ≤ e) (cap : e ≤ x/100) :
    1-x ≤ (1-x/4)*(1-e)*(1-3*x/5) := by
  have a : 0 ≤ x/4 := by grind
  have b : 0 ≤ 3*x/5 := by grind
  have h₁ := pair_complement (x/4) e a he
  have h₂ := Rat.mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1-3*x/5 by grind)
  have h₃ := pair_complement (x/4+e) (3*x/5) (by grind) b
  grind

theorem upper_scalar (x e : Rat) (hx : 0 ≤ x) (small : x ≤ 1/2)
    (he : 0 ≤ e) (cap : e ≤ x*x/100) :
    1-3*x ≤ (1-2*x)*(1-x)*(1-e) := by
  have a : (1-2*x)*(1-x) ≤ 1 := by
    have hh := Rat.mul_le_mul_of_nonneg_right
      (show 1-2*x ≤ 1 by grind) (show 0 ≤ 1-x by grind)
    grind
  have b := Rat.mul_le_mul_of_nonneg_right a he
  have square := Rat.mul_nonneg hx hx
  grind

#print axioms prefix_charge
#print axioms lower_scalar
#print axioms upper_scalar

end AdjacentRatios

import Std

namespace SizeSpectrum

/-- The sum of the next l tail probabilities, after exactly u steps. -/
def tailBlock (p : Nat → Rat) (u : Nat) : Nat → Rat
  | 0 => 0
  | l+1 => tailBlock p u l + p (u+l+1)

theorem last_le_block (p : Nat → Rat) (dec : ∀ i j, i ≤ j → p j ≤ p i)
    (u l : Nat) : (l : Rat) * p (u+l) ≤ tailBlock p u l := by
  induction l with
  | zero => simp [tailBlock]
  | succ l ih =>
    have hp := dec (u+l) (u+l+1) (by omega)
    have h := Rat.mul_le_mul_of_nonneg_left hp
      (show (0 : Rat) ≤ (l : Rat) by exact Rat.natCast_nonneg)
    simp only [tailBlock, Rat.natCast_add]
    grind

/-- A uniform bound on conditional residual lifetime controls every multiple
of the block length. The input is a tail sum, not a halving assumption. -/
theorem residual_blocks (p : Nat → Rat) (l : Nat) (hl : 0 < l)
    (dec : ∀ i j, i ≤ j → p j ≤ p i)
    (budget : ∀ u, 2 * tailBlock p u l ≤ (l : Rat) * p u)
    (m : Nat) : (2 : Rat)^m * p (m*l) ≤ p 0 := by
  have step (u : Nat) : 2*p (u+l) ≤ p u := by
    have a := Rat.mul_le_mul_of_nonneg_left (last_le_block p dec u l)
      (show (0 : Rat) ≤ 2 by decide)
    have b := budget u
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hl)
    grind
  induction m with
  | zero => simp
  | succ m ih =>
    have pw : (0 : Rat) ≤ 2^m := Rat.pow_nonneg (by decide)
    have h := Rat.mul_le_mul_of_nonneg_left (step (m*l)) pw
    rw [Nat.succ_mul, Rat.pow_succ]
    grind

#print axioms last_le_block
#print axioms residual_blocks

end SizeSpectrum

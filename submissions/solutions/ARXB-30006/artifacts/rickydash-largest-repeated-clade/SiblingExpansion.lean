import Std

namespace SiblingExpansion

/-- Sum over offsets zero through count - 1. -/
def sumFirst : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFirst n f + f n

theorem sumFirst_congr (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i = g i) : sumFirst n f = sumFirst n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFirst]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumFirst_add (n : Nat) (f g : Nat → Nat) :
    sumFirst n (fun i => f i + g i) = sumFirst n f + sumFirst n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFirst, ih]; omega

/-- Weighting the two predecessors of a binary split gives the same total
multiplicity at every possible new split, including the two endpoints. -/
theorem adjacent_split_weights (n : Nat) (f : Nat → Nat) :
    sumFirst n (fun i => (i + 1) * f (i + 1) + (n - i) * f i)
      = n * sumFirst (n + 1) f := by
  induction n with
  | zero => simp [sumFirst]
  | succ n ih =>
    have shift : sumFirst n (fun i => (i + 1) * f (i + 1) + (n + 1 - i) * f i)
        = sumFirst n (fun i => (i + 1) * f (i + 1) + (n - i) * f i) + sumFirst n f := by
      rw [← sumFirst_add]
      apply sumFirst_congr
      intro i hi
      have e : n + 1 - i = (n - i) + 1 := by omega
      rw [e, Nat.add_mul (n - i) 1 (f i), Nat.one_mul]
      omega
    change sumFirst n _ + ((n + 1) * f (n + 1) + (n + 1 - n) * f n) =
      (n + 1) * (sumFirst (n + 1) f + f (n + 1))
    rw [shift, ih, Nat.mul_add]
    have e : n + 1 - n = 1 := by omega
    rw [e, Nat.one_mul, Nat.add_mul n 1 (sumFirst (n + 1) f), Nat.one_mul]
    simp only [sumFirst]
    omega

#print axioms adjacent_split_weights

end SiblingExpansion

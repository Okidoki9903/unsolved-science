import Std

/- Exact inverse-moment bound for binomial smoothing of a reward sequence. -/
namespace WeightedOccupation

def mean (p : Rat) : Nat → (Nat → Rat) → Rat
  | 0, f => f 0
  | n+1, f => (1-p) * mean p n f + p * mean p n (fun j => f (j+1))

def shift (f : Nat → Rat) (j : Nat) : Rat := f (j+1)
def timesIndex (f : Nat → Rat) (j : Nat) : Rat := (j : Rat) * f j

private theorem mean_add (p : Rat) (n : Nat) (f g : Nat → Rat) :
    mean p n (fun j => f j + g j) = mean p n f + mean p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [mean, ih]; grind

private theorem mean_le_one {p : Rat} (hp : 0 ≤ p) (hq : p ≤ 1) (n : Nat)
    (f : Nat → Rat) (hf : ∀ j, f j ≤ 1) : mean p n f ≤ 1 := by
  induction n generalizing f with
  | zero => exact hf 0
  | succ n ih =>
    have h₁ := Rat.mul_le_mul_of_nonneg_left (ih f hf) (show 0 ≤ 1-p by grind)
    have h₂ := Rat.mul_le_mul_of_nonneg_left (ih (shift f) (fun j => hf (j+1))) hp
    change (1-p) * mean p n f + p * mean p n (shift f) ≤ 1
    grind

/-- The first size-biased binomial identity for an arbitrary rational test function. -/
theorem size_bias (p : Rat) (n : Nat) (f : Nat → Rat) :
    mean p (n+1) (timesIndex f) = ((n+1 : Nat) : Rat) * p * mean p n (shift f) := by
  induction n generalizing f with
  | zero => simp [mean, timesIndex, shift, Rat.zero_add]
  | succ n ih =>
    have expand : shift (timesIndex f) = (fun j => timesIndex (shift f) j + shift f j) := by
      funext j; simp only [shift, timesIndex, Rat.natCast_add, Rat.natCast_ofNat]; grind
    change (1-p) * mean p (n+1) (timesIndex f) + p * mean p (n+1) (shift (timesIndex f)) = _
    rw [expand, mean_add, ih f, ih (shift f)]
    have h : mean p (n+1) (shift f) = (1-p) * mean p n (shift f) +
        p * mean p n (shift (shift f)) := rfl
    rw [h]
    grind

/-- The second factorial size-bias shifts the test by two and removes two trials. -/
theorem pair_size_bias (p : Rat) (n : Nat) (f : Nat → Rat) :
    mean p (n+2) (fun j => ((j : Rat) * ((j : Rat)-1)) * f j) =
      ((n+2 : Nat) : Rat) * ((n+1 : Nat) : Rat) * (p*p) * mean p n (shift (shift f)) := by
  let g := fun j : Nat => ((j : Rat)-1) * f j
  have eq₁ : (fun j : Nat => ((j : Rat) * ((j : Rat)-1)) * f j) = timesIndex g := by
    funext j; simp only [timesIndex, g]; grind
  have eq₂ : shift g = timesIndex (shift f) := by
    funext j; simp only [shift, g, timesIndex, Rat.natCast_add, Rat.natCast_ofNat]; grind
  rw [eq₁, size_bias p (n+1) g, eq₂, size_bias]
  grind

/-- For B ~ Bin(n,p), (n+2)(n+1)p² E[1/((B+2)(B+1))] ≤ 1. -/
theorem inverse_pair_bound {p : Rat} (hp : 0 ≤ p) (hq : p ≤ 1) (n : Nat) :
    ((n+2 : Nat) : Rat) * ((n+1 : Nat) : Rat) * (p*p) *
      mean p n (fun j => (((j : Rat)+2) * ((j : Rat)+1))⁻¹) ≤ 1 := by
  let f := fun j : Nat => ((j : Rat) * ((j : Rat)-1))⁻¹
  have shift_f : shift (shift f) = (fun j : Nat => (((j : Rat)+2) * ((j : Rat)+1))⁻¹) := by
    funext j; simp only [shift, f, Rat.natCast_add, Rat.natCast_ofNat]; grind
  rw [← shift_f, ← pair_size_bias]
  apply mean_le_one hp hq
  intro j
  let z := (j : Rat) * ((j : Rat)-1)
  change z * z⁻¹ ≤ 1
  by_cases h : z = 0
  · simp [h]; decide
  · rw [Rat.mul_inv_cancel z h]; exact Rat.le_refl

end WeightedOccupation

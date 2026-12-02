import Std

namespace FanInflation

/-- The ordinary signed interval with both extreme positions moved outward. -/
def HookedOffset (s x : Int) : Prop :=
  x = -s-1 ∨ (-s+1 ≤ x ∧ x ≤ s-1) ∨ x = s+1

def HookedBand (s center x : Int) : Prop :=
  HookedOffset s (x-center)

theorem offset_sign (s x : Int) :
    HookedOffset s (-x) ↔ HookedOffset s x := by
  unfold HookedOffset
  omega

theorem moved_offsets_keep_residues (s : Int) :
    s+1 = -s+(2*s+1) ∧ -s-1 = s-(2*s+1) := by
  omega

theorem distinct_residue_labels (t x y u v : Int)
    (h : u % t ≠ v % t) : t*x+u ≠ t*y+v := by
  intro collision
  apply h
  simpa [Int.add_emod, Int.mul_emod] using congrArg (fun a : Int => a % t) collision

/-- At the common boundary, the two band memberships are exchanged. -/
theorem adjacent_exchange (s c : Int) (hs : 1 ≤ s) :
    (¬ HookedBand s c (c+s)) ∧
    HookedBand s (c+2*s+1) (c+s) ∧
    HookedBand s c (c+s+1) ∧
    (¬ HookedBand s (c+2*s+1) (c+s+1)) := by
  unfold HookedBand HookedOffset
  omega

theorem adjacent_disjoint (s c x : Int) (hs : 1 ≤ s) :
    ¬ (HookedBand s c x ∧ HookedBand s (c+2*s+1) x) := by
  unfold HookedBand HookedOffset
  omega

/-- There are no missing integers between the two exterior holes. -/
theorem adjacent_union (s c x : Int) (hs : 1 ≤ s) :
    (HookedBand s c x ∨ HookedBand s (c+2*s+1) x) ↔
    x = c-s-1 ∨ (c-s+1 ≤ x ∧ x ≤ c+3*s) ∨ x = c+3*s+2 := by
  unfold HookedBand HookedOffset
  omega

theorem separated_disjoint (s c d x : Int) (hs : 1 ≤ s)
    (hcd : c+2*(2*s+1) ≤ d) :
    ¬ (HookedBand s c x ∧ HookedBand s d x) := by
  unfold HookedBand HookedOffset
  omega

/-- Among possible positive cap labels, only the one at the hook can collide. -/
theorem first_cell_cap (s x : Int) (hs : 1 ≤ s)
    (hx : 1 ≤ x ∧ x ≤ s+1) :
    HookedBand s (2*s+1) x ↔ x = s := by
  unfold HookedBand HookedOffset
  omega

theorem later_cells_clear_cap (s c x : Int) (hs : 1 ≤ s)
    (hc : 2*(2*s+1) ≤ c) (hx : x ≤ s+1) :
    ¬ HookedBand s c x := by
  unfold HookedBand HookedOffset
  omega

theorem top_hole (s last c : Int) (hs : 1 ≤ s)
    (hc : c = last ∨ c+(2*s+1) ≤ last) :
    ¬ HookedBand s c (last+s) := by
  unfold HookedBand HookedOffset
  omega

/-- The three-cell spectrum bounds the number of additional local blocks. -/
theorem tile_cap_bound (s h x y z : Int)
    (hs : y+3*z=s) (hn : x+y+z=2*s+1+h)
    (hx : x≤2*s+1) : h+2*z≤s := by
  omega

/-- The lower and upper AC offset sums in the shifted palette cannot agree. -/
theorem shifted_tile_impossible (s h x : Int) (hs : 1≤s)
    (hh : 0≤h ∧ h≤s) (hx : s+h+1≤x)
    (hSums : x*(3*x-6*h-1)≤2) : False := by
  have hfactor : 2≤3*x-6*h-1 := by omega
  have hprod : 2*x≤(3*x-6*h-1)*x :=
    Int.mul_le_mul_of_nonneg_right hfactor (by omega)
  rw [Int.mul_comm (3*x-6*h-1) x] at hprod
  omega

end FanInflation

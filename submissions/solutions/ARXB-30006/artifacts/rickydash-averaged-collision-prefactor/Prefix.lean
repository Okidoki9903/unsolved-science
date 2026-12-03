import Std

/- Finite rational comparison in Section 2 and the ordered-ring exclusion of
   an atom in Section 3. The limiting statements about measures are in proof.md. -/
namespace CollisionPrefix

private theorem quadratic_mono {p x y : Rat}
    (hp : 0 ≤ p) (hx : 0 ≤ x) (hxy : x ≤ y) :
    2 * p * x + x * x ≤ 2 * p * y + y * y := by
  have hy : 0 ≤ y := Rat.le_trans hx hxy
  have hlin := Rat.mul_le_mul_of_nonneg_left hxy hp
  have hs1 := Rat.mul_le_mul_of_nonneg_left hxy hx
  have hs2 := Rat.mul_le_mul_of_nonneg_right hxy hy
  grind

theorem tail_bounded (tail : Nat → Rat) {p g r : Rat}
    (hp : 0 ≤ p) (hg : 0 < g) (hpg : p ≤ g)
    (hdisc : r ≤ (g-p)*(g-p))
    (start : tail 0 = 0) (nn : ∀ j, 0 ≤ tail j)
    (step : ∀ j, 2*g*tail (j+1) ≤ r+2*p*tail j+tail j*tail j) :
    ∀ j, tail j ≤ g-p := by
  intro j
  induction j with
  | zero => rw [start]; grind
  | succ j ih =>
    have hm := quadratic_mono hp (nn j) ih
    have hnext := step j
    have bound : 2*g*tail (j+1) ≤ 2*g*(g-p) := by grind
    have pos : 0 < 2*g := by grind
    exact Rat.le_of_mul_le_mul_left bound pos

theorem dyadic_escape (v : Nat → Rat) {k factor : Rat}
    (hk : 0 < k) (hf : 1 < factor) (start : k*factor ≤ v 0)
    (step : ∀ j, v j*v j ≤ k*v (j+1)) :
    ∀ j, k * factor^(2^j) ≤ v j := by
  intro j
  induction j with
  | zero => simpa using start
  | succ j ih =>
    have hfn : 0 ≤ factor := by grind
    have hpow : 0 ≤ factor^(2^j) := Rat.pow_nonneg hfn
    have hkn : 0 ≤ k := Rat.le_of_lt hk
    have hleft := Rat.mul_nonneg hkn hpow
    have hv := Rat.le_trans hleft ih
    have h1 := Rat.mul_le_mul_of_nonneg_left ih hleft
    have h2 := Rat.mul_le_mul_of_nonneg_right ih hv
    have h3 := step j
    have squared : k * (k * (factor^(2^j) * factor^(2^j))) ≤ k*v (j+1) := by grind
    have conclude := Rat.le_of_mul_le_mul_left squared hk
    simpa [Nat.pow_succ, Nat.mul_two, Lean.Grind.Semiring.pow_add] using conclude

open Lean.Grind in
theorem no_positive_jump {R : Type u} [CommRing R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    {before weight jump correction alpha : R}
    (jump_pos : 0 < jump) (lower : weight ≤ before) (fraction : alpha < 1)
    (diagonal : correction ≤ alpha * (jump * jump))
    (balance : (before + jump)*(before + jump) =
      before*before + 2*weight*jump + correction) : False := by
  have jump_nn : 0 ≤ jump := by grind
  have monotone := OrderedRing.mul_le_mul_of_nonneg_right lower jump_nn
  have strict := OrderedRing.mul_lt_mul_of_pos_right fraction (OrderedRing.mul_pos jump_pos jump_pos)
  grind

end CollisionPrefix

namespace CollisionFourier
open Lean.Grind

section
variable {R : Type u} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

private theorem square_nonnegative (v : R) : 0 ≤ v * v := by
  by_cases h : 0 ≤ v
  · exact OrderedRing.mul_nonneg h h
  · have hn : 0 ≤ -v := by grind
    have hs := OrderedRing.mul_nonneg hn hn
    grind

/-- The double-angle identity writes the real part of the doubled phase as
    2*x*x-1. Its deficit costs at most four times the single-angle deficit. -/
theorem double_phase_deficit (x : R) : 1 - (2*x*x-1) ≤ 4*(1-x) := by
  have hs := square_nonnegative (1-x)
  grind

/-- Taking the real part of the twisted quadratic recurrence, retaining the
    sign of the imaginary square and bounding the diagonal correction. -/
theorem abel_deficit_lower {p u v gap weight correction loss : R}
    (hg : gap = p-u) (hc : correction ≤ 4*loss)
    (recurrence : 2*weight = p*p-u*u+v*v-correction) :
    2*p*gap-gap*gap-4*loss ≤ 2*weight := by
  have hs := square_nonnegative v
  rw [hg, recurrence]
  grind

/-- A positive fraction of mass on smaller indices forces a strict deficit
    in the maximal possible weighted mean. No division is required. -/
theorem early_mass_gap {mass early fraction low high weight : R}
    (hm : 0 < mass) (hf : 0 < fraction) (hl : low < high)
    (he : fraction*mass ≤ early)
    (bound : weight ≤ low*early+high*(mass-early)) :
    weight ≤ high*mass-(high-low)*(fraction*mass) ∧ weight < high*mass := by
  have hdiff : 0 < high-low := by grind
  have hnn : 0 ≤ high-low := by grind
  have hmul := OrderedRing.mul_le_mul_of_nonneg_left he hnn
  have hstrict := OrderedRing.mul_pos hdiff (OrderedRing.mul_pos hf hm)
  constructor <;> grind

end
end CollisionFourier

namespace CollisionContinuation
open Lean.Grind

section
variable {R : Type u} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- One induction step for the prefix barrier on the maximum shape. -/
theorem max_barrier_step {height bound next : R}
    (hh : 0 < height) (hb : 0 ≤ bound) (small : bound ≤ height)
    (split : height*next ≤ bound*bound) : next ≤ bound := by
  have hm := OrderedRing.mul_le_mul_of_nonneg_right small hb
  by_cases h : bound < next
  · have hs := OrderedRing.mul_lt_mul_of_pos_left h hh
    grind
  · grind

/-- For the radial quadratic bound, the value 2*b is strictly forbidden. -/
theorem forbidden_crossing {b c : R} (hb : 0 < b) (small : 4*c*b < 1) :
    b+c*(2*b)*(2*b) < 2*b := by
  have hs := OrderedRing.mul_lt_mul_of_pos_right small hb
  grind

/-- A nonnegative distance between two fixed points must vanish. -/
theorem contraction_unique {distance factor : R} (hd : 0 ≤ distance) (hf : factor < 1)
    (bound : distance ≤ factor*distance) : distance = 0 := by
  by_cases hp : 0 < distance
  · have hs := OrderedRing.mul_lt_mul_of_pos_right hf hp
    grind
  · grind

end
end CollisionContinuation

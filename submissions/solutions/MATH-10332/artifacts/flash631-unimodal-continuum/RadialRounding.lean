import Std

/-!
# Rounding radii in the minimum overlap problem

The unit here is one radius-grid cell. A radius in cell `i` has coordinate
`i + x` with `0 ≤ x ≤ 1`. Rounding sends it to the left or right endpoint
with probabilities `1-x` and `x`. The two radii are rounded independently.
-/

namespace MinimumOverlap.Radial
open Lean.Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

attribute [local instance] Ring.intCast

def hinge (t : R) := if 0 ≤ t then t else 0

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem hinge_pos {a : R} (h : 0 ≤ a) : hinge a = a := ite_eq_left h
omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
private theorem hinge_neg {a : R} (h : a ≤ 0) : hinge a = 0 := by
  unfold hinge
  split <;> grind

def blend (x a b : R) := (1-x)*a + x*b

/-- Expected value after independent rounding in a pair of cells. -/
def rounded (x y : R) (f : R → R → R) :=
  blend x (blend y (f 0 0) (f 0 1)) (blend y (f 1 0) (f 1 1))

omit [DecidableLE R] in
private theorem blend_mono {x a b c d : R} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hac : a ≤ c) (hbd : b ≤ d) : blend x a b ≤ blend x c d := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left hac (show 0 ≤ 1-x by grind)
  have h' := OrderedRing.mul_le_mul_of_nonneg_left hbd hx
  unfold blend
  grind

private theorem hinge_le_blend {x a b : R} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    hinge (blend x a b) ≤ blend x (hinge a) (hinge b) := by
  have below (z : R) : z ≤ hinge z := by unfold hinge; split <;> grind
  have nonneg (z : R) : 0 ≤ hinge z := by unfold hinge; split <;> grind
  have h := blend_mono hx hx' (below a) (below b)
  have h' := blend_mono hx hx' (nonneg a) (nonneg b)
  have hz : blend x (0:R) 0 = 0 := by unfold blend; grind
  rw [hz] at h'
  unfold hinge at ⊢
  split <;> assumption

private theorem cast_le {i j : Int} (h : i ≤ j) : (i : R) ≤ (j : R) :=
  by
    by_cases hn : (i:R) ≤ (j:R)
    · exact hn
    have ht : (j:R) < (i:R) := by grind
    have := OrderedRing.lt_of_intCast_lt_intCast _ _ ht
    omega

/-- A hinge with an integral breakpoint is affine on each unit interval. -/
private theorem hinge_on_cell (z : Int) (x : R) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    blend x (hinge (z:R)) (hinge ((z:R)+1)) = hinge ((z:R)+x) := by
  by_cases hz : 0 ≤ z
  · have h := cast_le (R:=R) hz
    simp only [Ring.intCast_zero] at h
    rw [hinge_pos h, hinge_pos (by grind), hinge_pos (by grind)]
    unfold blend
    grind
  · have h := cast_le (R:=R) (show z ≤ -1 by omega)
    simp only [Ring.intCast_neg, Ring.intCast_one] at h
    rw [hinge_neg (by grind), hinge_neg (by grind), hinge_neg (by grind)]
    unfold blend
    grind

/-- The sum hinge increases on average under independent rounding. -/
theorem sum_hinge_rounding (z x y : R) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    hinge (z+x+y) ≤ rounded x y (fun a b => hinge (z+a+b)) := by
  have e : blend x (blend y (z+0+0) (z+0+1)) (blend y (z+1+0) (z+1+1)) =
      z+x+y := by unfold blend; grind
  rw [←e]
  exact Std.le_trans (hinge_le_blend hx hx')
    (blend_mono hx hx' (hinge_le_blend hy hy') (hinge_le_blend hy hy'))

/-- At its unique crossing lag the difference hinge loses at most a quarter
    of one cell. The bound is sharp at the two midpoints. -/
private theorem crossing_bound (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4*(x*(1-y)-hinge (x-y)) ≤ 1 := by
  by_cases h : y ≤ x
  · rw [hinge_pos (by grind)]
    have hmul := OrderedRing.mul_le_mul_of_nonneg_right h hy
    have hs := OrderedRing.sq_nonneg (a:=2*y-1)
    grind
  · rw [hinge_neg (by grind)]
    have hmul := OrderedRing.mul_le_mul_of_nonneg_right (show x ≤ y by grind) hx
    have hs := OrderedRing.sq_nonneg (a:=2*x-1)
    grind

/-- Off the crossing lag, rounding preserves the difference hinge exactly. -/
theorem difference_hinge_rounding (z : Int) (x y : R)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    4*(rounded x y (fun a b => hinge ((z:R)+a-b))-hinge ((z:R)+x-y))
      ≤ if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · subst z
    simp only [Ring.intCast_zero]
    have h := crossing_bound x y hx hy
    have e : rounded x y (fun a b => hinge ((0:R)+a-b)) = x*(1-y) := by
      unfold rounded blend
      dsimp only
      rw [hinge_neg (by grind), hinge_neg (by grind),
          hinge_pos (by grind), hinge_neg (by grind)]
      grind
    rw [e]
    simpa only [AddCommMonoid.zero_add, ite_true] using h
  · rw [ite_eq_right hz]
    unfold rounded blend
    by_cases hp : 0 < z
    · have h := cast_le (R:=R) (show 1 ≤ z by omega)
      simp only [Ring.intCast_one] at h
      simp (disch := grind) only [hinge_pos]
      grind
    · have h := cast_le (R:=R) (show z ≤ -1 by omega)
      simp only [Ring.intCast_neg, Ring.intCast_one] at h
      simp (disch := grind) only [hinge_neg]
      grind

/-- Intersection length of translated centered intervals, in grid units.
    Their radii are `i+a` and `j+b` and the nonnegative lag is `k`. -/
def cellKernel (i j k : Int) (a b : R) :=
  hinge (((i+j-k:Int):R)+a+b) - hinge (((i-j-k:Int):R)+a-b) -
    hinge (((j-i-k:Int):R)+b-a)

/-- The full interval has radius `n`. Subtracting the layer intersection
    gives the contribution to the overlap with the other color. -/
def overlap (n i j k : Int) (a b : R) :=
  cellKernel i n k a 0 - cellKernel i j k a b

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
private theorem rounded_sub (x y : R) (f g : R → R → R) :
    rounded x y (fun a b => f a b - g a b) = rounded x y f - rounded x y g := by
  unfold rounded blend
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
private theorem rounded_swap (x y : R) (f : R → R → R) :
    rounded x y (fun a b => f b a) = rounded y x f := by
  unfold rounded blend
  grind

private theorem reflected_hinge_on_cell (z : Int) (x : R) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    blend x (hinge (z:R)) (hinge ((z:R)-1)) = hinge ((z:R)-x) := by
  have h := hinge_on_cell (R:=R) (z-1) (1-x) (by grind) (by grind)
  simp only [Ring.intCast_sub, Ring.intCast_one] at h
  unfold blend at *
  grind

private theorem full_interval_exact (n i k : Int) (x y : R) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    rounded x y (fun a _ => cellKernel i n k a 0) = cellKernel i n k x 0 := by
  have h₁ := hinge_on_cell (i+n-k) x hx hx'
  have h₂ := hinge_on_cell (i-n-k) x hx hx'
  have h₃ := reflected_hinge_on_cell (n-i-k) x hx hx'
  unfold rounded cellKernel blend at *
  grind

private theorem cell_rounding_error (n i j k : Int) (x y : R)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    4*(rounded x y (overlap n i j k) - overlap n i j k x y) ≤
      (if i-j-k = 0 then 1 else 0) + (if j-i-k = 0 then 1 else 0) := by
  have hfull := full_interval_exact n i k x y hx hx'
  have hsum := sum_hinge_rounding (((i+j-k:Int):R)) x y hx hx' hy hy'
  have hdiff := difference_hinge_rounding (i-j-k) x y hx hx' hy hy'
  have hrev := difference_hinge_rounding (j-i-k) y x hy hy' hx hx'
  have hswap := rounded_swap x y (fun b a => hinge (((j-i-k:Int):R)+b-a))
  unfold overlap
  rw [rounded_sub, hfull]
  unfold cellKernel
  rw [rounded_sub, rounded_sub]
  grind

/-- At an unequal pair of cells, only the lag separating the cells can
    contribute a positive error. Equal cells can contribute twice at zero. -/
theorem single_lag_error (n i j k : Int) (hk : 0 ≤ k) (x y : R)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    4*(rounded x y (overlap n i j k) - overlap n i j k x y) ≤
      if k = (i-j).natAbs then (if k = 0 then 2 else 1) else 0 := by
  have h := cell_rounding_error n i j k x y hx hx' hy hy'
  have ha := Int.natAbs_eq (i-j)
  split <;> split at h <;> split at h <;> (try split) <;> grind

/-- Weighted sum at consecutive lags, beginning at `first`. -/
def lagSum (f : Nat → R) (first : Nat) : List R → R
  | [] => 0
  | w :: ws => w*f first + lagSum f (first+1) ws

omit [DecidableLE R] in
private theorem sum_four_mul (f g : Nat → R) (first : Nat) (ws : List R) :
    4*(lagSum f first ws - lagSum g first ws) =
      lagSum (fun k => 4*(f k-g k)) first ws := by
  induction ws generalizing first with
  | nil => simp [lagSum]; grind
  | cons w ws ih =>
    have h := ih (first+1)
    simp only [lagSum]
    grind

omit [DecidableLE R] in
/-- A sum with a single possible exceptional index is bounded by the
    contribution at that index. Before and after it the summands are ≤ 0. -/
private theorem localized_sum (f : Nat → R) (d first : Nat) (ws : List R)
    (hweights : ∀ w ∈ ws, 0 ≤ w) (hs : ∀ k, f k ≤
      if k = d then (if k = 0 then 2 else 1) else 0) :
    lagSum f first ws ≤
      if first ≤ d then (if d = 0 then 2 else 1) * ws[d-first]?.getD 0 else 0 := by
  induction ws generalizing first with
  | nil => simp [lagSum]; split <;> grind
  | cons w ws ih =>
    have hw : 0 ≤ w := hweights w (by simp)
    have ht := ih (first+1) (by intro v hv; exact hweights v (by simp [hv]))
    have h := OrderedRing.mul_le_mul_of_nonneg_left (hs first) hw
    simp only [lagSum]
    by_cases hd : first = d
    · subst d
      simp at h ht ⊢
      split at h <;> split <;> grind
    · by_cases hlt : first < d
      · have he : d-first = (d-(first+1))+1 := by omega
        simp [hd, he, show first ≤ d by omega, show first+1 ≤ d by omega,
          show d ≠ 0 by omega] at h ht ⊢
        grind
      · simp [hd, show ¬first ≤ d by omega, show ¬first+1 ≤ d by omega] at h ht ⊢
        grind

/-- For every pair of radii and every finite nonnegative weight vector, bound
    the weighted increase by one quarter of the weight at their cell distance.
    At distance zero, use half the zero-lag weight. Divide both overlaps and
    the right side by the number of cells to return to radius units. -/
theorem weighted_rounding (n i j : Int) (x y : R)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (ws : List R) (hweights : ∀ w ∈ ws, 0 ≤ w) :
    4 * (lagSum (fun k => rounded x y (overlap n i j k)) 0 ws -
         lagSum (fun k => overlap n i j k x y) 0 ws) ≤
      (if (i-j).natAbs = 0 then 2 else 1) * ws[(i-j).natAbs]?.getD 0 := by
  rw [sum_four_mul]
  apply Std.le_trans (localized_sum _ (i-j).natAbs 0 ws hweights ?_)
  · simp
  · intro k
    have h := single_lag_error n i j k (by omega) x y hx hx' hy hy'
    simpa only [Int.ofNat_inj, Int.natCast_eq_zero] using h

/-- Integer lag weights from the 48-cell certificate in `radial/n48.json`. -/
def weights48 : List Int :=
  [4, 5, 5, 6, 8, 10, 15, 26, 107, 29372457414, 34252708894,
   34140107189, 33741319297, 22804584069, 42772260749, 32419290849,
   45899659873, 45727368378, 45899667574, 45899667859, 45899667819,
   45899667760, 45899667701, 45899667435, 45899666991, 42049392094,
   43190964912, 36320973795, 38701473159, 32840878764, 31174066970,
   23331683119, 25609541340, 24375806486, 18118075279, 12255283057,
   12519453760, 9138034743, 7946942825, 677, 150, 54, 27, 17, 12, 8,
   6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2] ++ List.replicate 39 1

set_option maxRecDepth 2048 in
theorem weights48_data : weights48.length = 97 ∧ weights48.sum = 1000000001360 ∧
    weights48[0]? = some 4 ∧ weights48[19]? = some 45899667859 ∧
    weights48.all (fun w => decide (0 ≤ w ∧ w ≤ 45899667859)) = true := by decide

def weighted48 (f : Nat → R) :=
  lagSum f 0 (weights48.map (fun w : Int => (w:R))) / (48 * 1000000001360)

/-- The one-sided penalty used for the submitted weighted overlap, with
    weights normalized to sum to one and radii normalized to the unit interval. -/
theorem certificate48_rounding (i j : Int) (x y : R)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    weighted48 (fun k => rounded x y (overlap 48 i j k)) -
      weighted48 (fun k => overlap 48 i j k x y) ≤ 45899667859 / 192000000261120 := by
  let ws := weights48.map (fun w : Int => (w:R))
  have bounds (w : R) (hw : w ∈ ws) : 0 ≤ w ∧ w ≤ 45899667859 := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    have hz' := List.all_eq_true.mp weights48_data.2.2.2.2 z hz
    simp at hz'
    have h₁ := cast_le (R:=R) hz'.1
    have h₂ := cast_le (R:=R) hz'.2
    rw [show ((45899667859:Int):R) = 45899667859 from Ring.intCast_ofNat _] at h₂
    exact ⟨by simpa only [Ring.intCast_zero] using h₁, h₂⟩
  have h := weighted_rounding 48 i j x y hx hx' hy hy' ws (fun w hw => (bounds w hw).1)
  have cap : (if (i-j).natAbs = 0 then 2 else 1) * ws[(i-j).natAbs]?.getD 0 ≤
      (45899667859:R) := by
    split
    · next hd =>
        rw [hd]
        have hzero : ws[0]? = some 4 := by
          simp only [ws, List.getElem?_map, weights48_data.2.2.1, Option.map_some]
          exact congrArg some (Ring.intCast_ofNat 4)
        rw [hzero]
        simp only [Option.getD_some]
        grind
    · cases he : ws[(i-j).natAbs]? with
      | none => simp only [Option.getD_none]; grind
      | some w =>
        have hb := (bounds w (List.mem_of_getElem? he)).2
        simp only [Option.getD_some]
        grind
  have hfinal := Std.le_trans h cap
  unfold weighted48
  change lagSum _ 0 ws / _ - lagSum _ 0 ws / _ ≤ _
  grind

/-- A radius in one of the 48 cells. The endpoint 1 is represented by offset
    1 in cell 47. A shared cell boundary may use either representation. -/
structure Radius48 (R : Type) [Field R] [LE R] where
  cell : Fin 48
  offset : R
  lower : 0 ≤ offset
  upper : offset ≤ 1

def expectation {A : Type} (f : A → R) : List (A × R) → R
  | [] => 0
  | (a,p) :: rest => p*f a + expectation f rest

omit [DecidableLE R] in
private theorem expectation_bound {A : Type} (f g : A → R) (ε : R)
    (atoms : List (A × R)) (hp : ∀ v ∈ atoms, 0 ≤ v.2)
    (h : ∀ a, f a - g a ≤ ε) :
    expectation f atoms - expectation g atoms ≤ ε * expectation (fun _ => 1) atoms := by
  induction atoms with
  | nil => simp only [expectation]; grind
  | cons atom rest ih =>
    obtain ⟨a,p⟩ := atom
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (h a) (hp (a,p) (by simp))
    have h₂ := ih (by intro v hv; exact hp v (by simp [hv]))
    simp only [expectation]
    grind

def exactPair (a b : Radius48 R) :=
  weighted48 (fun k => overlap 48 a.cell.val b.cell.val k a.offset b.offset)

def roundedPair (a b : Radius48 R) :=
  weighted48 (fun k => rounded a.offset b.offset (overlap 48 a.cell.val b.cell.val k))

/-- Inequality (1) of the radial proof for every finitely supported radius
    distribution on the unit interval, including irrational offsets or masses
    in an ordered field. The two draws use the independent product law. -/
theorem finite_law48_rounding (atoms : List (Radius48 R × R))
    (hnonneg : ∀ v ∈ atoms, 0 ≤ v.2)
    (hmass : expectation (fun _ => (1:R)) atoms = 1) :
    expectation (fun a => expectation (roundedPair a) atoms) atoms -
      expectation (fun a => expectation (exactPair a) atoms) atoms ≤
      45899667859 / 192000000261120 := by
  have inner (a : Radius48 R) :
      expectation (roundedPair a) atoms - expectation (exactPair a) atoms ≤
        45899667859 / 192000000261120 := by
    have h := expectation_bound (roundedPair a) (exactPair a) _ atoms hnonneg
      (fun b => certificate48_rounding a.cell.val b.cell.val a.offset b.offset
        a.lower a.upper b.lower b.upper)
    rw [hmass, Semiring.mul_one] at h
    exact h
  have h := expectation_bound _ _ _ atoms hnonneg inner
  rw [hmass, Semiring.mul_one] at h
  exact h

end MinimumOverlap.Radial

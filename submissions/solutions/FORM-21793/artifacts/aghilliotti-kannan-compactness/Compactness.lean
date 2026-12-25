import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

open Filter Set Metric
open scoped Topology
noncomputable section
namespace KannanCompactness

def flips (x : ℝ) : ℝ := if x ≤ 0 then 1/16 else -(1/16)

def leftMap (x : ℝ) : ℝ := if (1/2:ℝ) ≤ |x| then x else 1

def rightMap (x : ℝ) : ℝ :=
  if |x| ≤ (1/4:ℝ) then x else if x ≤ 1 then 1+(1/16) else 1-(1/16)

theorem flips_displacement (x : ℝ) : (1/16:ℝ) ≤ dist x (flips x) := by
  rw [Real.dist_eq]
  unfold flips
  split_ifs with h
  · exact le_abs.mpr (Or.inr (by linarith))
  · exact le_abs.mpr (Or.inl (by linarith))

theorem flips_gap (x y : ℝ) : dist (flips x) (flips y) ≤ (1/8:ℝ) := by
  rw [Real.dist_eq]
  unfold flips
  split_ifs <;> norm_num

theorem fourth_root : (1/16:ℝ) ^ (1/4:ℝ) = 1/2 := by
  rw [show (1/16:ℝ) = (1/2:ℝ)^4 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem half_root {x : ℝ} (hx : 0 ≤ x) :
    (x^2) ^ (1/2:ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem flips_not_fixed (x : ℝ) : x ∉ ({flips x} : Set ℝ) := by
  intro hx
  have h := flips_displacement x
  rw [dist_eq_zero.mpr (Set.mem_singleton_iff.mp hx)] at h
  norm_num at h

theorem subhomogeneous_counterexample :
    ∃ T : ℝ → Set ℝ,
      (∀ x, (T x).Nonempty ∧ IsCompact (T x)) ∧
      (∀ x y, hausdorffDist (T x) (T y) ≤
        (1/2:ℝ) * infDist x (T x) ^ (1/4:ℝ) * infDist y (T y) ^ (1/4:ℝ)) ∧
      ∀ x, x ∉ T x := by
  refine ⟨fun x => {flips x}, fun x => ⟨Set.singleton_nonempty _, isCompact_singleton⟩, ?_,
    flips_not_fixed⟩
  intro x y
  simp only [hausdorffDist_singleton, infDist_singleton]
  have hx := Real.rpow_le_rpow (by norm_num) (flips_displacement x) (by norm_num : (0:ℝ) ≤ 1/4)
  have hy := Real.rpow_le_rpow (by norm_num) (flips_displacement y) (by norm_num : (0:ℝ) ≤ 1/4)
  rw [fourth_root] at hx hy
  calc
    _ ≤ (1/8:ℝ) := flips_gap x y
    _ = (1/2:ℝ)*(1/2)*(1/2) := by norm_num
    _ ≤ _ := by gcongr

theorem leftMap_fixes (x : ℝ) : x = leftMap x ↔ (1/2:ℝ) ≤ |x| := by
  unfold leftMap
  by_cases hx : (1/2:ℝ) ≤ |x|
  · rw [ite_eq_left hx]
    exact ⟨fun _ => hx, fun _ => rfl⟩
  · rw [ite_eq_right hx]
    refine ⟨fun h => ?_, fun h => False.elim (hx h)⟩
    norm_num [h] at hx

theorem rightMap_fixes (x : ℝ) : x = rightMap x ↔ |x| ≤ (1/4:ℝ) := by
  unfold rightMap
  by_cases hx : |x| ≤ (1/4:ℝ)
  · rw [ite_eq_left hx]
    exact ⟨fun _ => hx, fun _ => rfl⟩
  · rw [ite_eq_right hx]
    refine ⟨fun h => ?_, fun h => False.elim (hx h)⟩
    split_ifs at h <;> linarith

theorem left_displacement (x : ℝ) (h : x ≠ leftMap x) :
    (1/4:ℝ) ≤ dist x (leftMap x) := by
  have hlt : |x| < (1/2:ℝ) := lt_of_not_ge (fun hx => h ((leftMap_fixes x).mpr hx))
  have hlt' := (abs_lt.mp hlt).2
  rw [Real.dist_eq, leftMap, ite_eq_right (not_le.mpr hlt)]
  exact le_abs.mpr (Or.inr (by linarith))

theorem right_displacement (y : ℝ) (h : y ≠ rightMap y) :
    (1/16:ℝ) ≤ dist y (rightMap y) := by
  rw [Real.dist_eq, rightMap, ite_eq_right (fun hy => h ((rightMap_fixes y).mpr hy))]
  split_ifs with hy
  · exact le_abs.mpr (Or.inr (by linarith))
  · exact le_abs.mpr (Or.inl (by linarith))

theorem pair_gap {x y : ℝ} (hx : x ≠ leftMap x) (hy : y ≠ rightMap y) :
    dist (leftMap x) (rightMap y) = (1/16:ℝ) := by
  have hx' : ¬ (1/2:ℝ) ≤ |x| := fun h => hx ((leftMap_fixes x).mpr h)
  have hy' : ¬ |y| ≤ (1/4:ℝ) := fun h => hy ((rightMap_fixes y).mpr h)
  rw [Real.dist_eq, leftMap, rightMap, ite_eq_right hx', ite_eq_right hy']
  split_ifs <;> norm_num

/-- Both printed off-fixed comparison domains are nonempty, and both maps have
fixed points. The two maps have no common fixed point. -/
theorem cross_counterexample :
    ∃ T S : ℝ → Set ℝ,
      (∀ x, (T x).Nonempty ∧ IsCompact (T x) ∧ (S x).Nonempty ∧ IsCompact (S x)) ∧
      (∃ x, x ∈ T x) ∧ (∃ x, x ∉ T x) ∧ (∃ x, x ∈ S x) ∧ (∃ x, x ∉ S x) ∧
      (∀ x y, x ∉ T x → y ∉ S y → hausdorffDist (T x) (S y) ≤
        (1/2:ℝ) * infDist x (T x) ^ (1/2:ℝ) * infDist y (S y) ^ (1/2:ℝ)) ∧
      ¬ ∃ x, x ∈ T x ∧ x ∈ S x := by
  refine ⟨fun x => {leftMap x}, fun x => {rightMap x},
    fun x => ⟨Set.singleton_nonempty _, isCompact_singleton, Set.singleton_nonempty _,
      isCompact_singleton⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨1, Set.mem_singleton_iff.mpr ((leftMap_fixes 1).mpr (by norm_num))⟩
  · exact ⟨0, by simp [leftMap]⟩
  · exact ⟨0, by simp [rightMap]⟩
  · exact ⟨1, by norm_num [rightMap]⟩
  · intro x y hx hy
    simp only [Set.mem_singleton_iff] at hx hy
    simp only [hausdorffDist_singleton, infDist_singleton, pair_gap hx hy]
    have hleft := Real.rpow_le_rpow (by norm_num) (left_displacement x hx) (by norm_num : (0:ℝ) ≤ 1/2)
    have hright := Real.rpow_le_rpow (by norm_num) (right_displacement y hy) (by norm_num : (0:ℝ) ≤ 1/2)
    rw [show (1/4:ℝ)=(1/2:ℝ)^2 by norm_num, half_root (by norm_num)] at hleft
    rw [show (1/16:ℝ)=(1/4:ℝ)^2 by norm_num, half_root (by norm_num)] at hright
    calc
      (1/16:ℝ) = (1/2:ℝ)*(1/2)*(1/4) := by norm_num
      _ ≤ _ := by gcongr
  · rintro ⟨x,hx,hy⟩
    have hl := (leftMap_fixes x).mp (Set.mem_singleton_iff.mp hx)
    have hr := (rightMap_fixes x).mp (Set.mem_singleton_iff.mp hy)
    linarith

def ClosedBoundedValues {X : Type*} [MetricSpace X] (T : X → Set X) : Prop :=
  ∀ x, (T x).Nonempty ∧ IsClosed (T x) ∧ Bornology.IsBounded (T x)

/-- The additive Hausdorff estimate suffices with closed bounded values and
comparisons restricted to pairs of nonfixed points. -/
theorem closed_bounded_reich {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (T : X → Set X) (hT : ClosedBoundedValues T) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a+b+c < 1)
    (hH : ∀ x y, x ∉ T x → y ∉ T y → hausdorffDist (T x) (T y) ≤
      a * dist x y + b * infDist x (T x) + c * infDist y (T y)) :
    ∃ x, x ∈ T x := by
  by_contra! hnone
  let d (x : X) := infDist x (T x)
  have hpos (x : X) : 0 < d x := by
    have hzero : d x ≠ 0 := fun h => hnone x (((hT x).2.1.mem_iff_infDist_zero (hT x).1).mpr h)
    exact lt_of_le_of_ne infDist_nonneg hzero.symm
  let e := (1-(a+b+c))/(2*(a+1))
  have he : 0 < e := div_pos (sub_pos.mpr hsum) (by positivity)
  have he_b : (a+1)*e = (1-(a+b+c))/2 := by
    dsimp [e]
    field_simp
  let K := 1+e
  have hK : 1 < K := by dsimp [K]; linarith
  have hcoef : a*K+b+c < 1 := by
    dsimp [K]
    rw [mul_add, mul_one]
    nlinarith
  have hc' : 0 < 1-c := by linarith
  let q := (a*K+b)/(1-c)
  have hq0 : 0 ≤ q := div_nonneg (by positivity) hc'.le
  have hq1 : q < 1 := (div_lt_iff₀ hc').mpr (by linarith)
  have hstep (x : X) : ∃ y ∈ T x, dist x y ≤ K*d x := by
    have hlt : d x < K*d x := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hK (hpos x)
    obtain ⟨y,hy,hxy⟩ := (infDist_lt_iff (hT x).1).mp hlt
    exact ⟨y,hy,hxy.le⟩
  choose next hmem hdist using hstep
  let u : ℕ → X := fun n => Nat.rec (Classical.choice ‹Nonempty X›) (fun _ x => next x) n
  have hu (n : ℕ) : u (n+1) = next (u n) := rfl
  have hu_mem (n : ℕ) : u (n+1) ∈ T (u n) := by rw [hu]; exact hmem _
  have hu_dist (n : ℕ) : dist (u n) (u (n+1)) ≤ K*d (u n) := by rw [hu]; exact hdist _
  have hle {x y : X} (h : y ∈ T x) : infDist y (T y) ≤ hausdorffDist (T x) (T y) :=
    infDist_le_hausdorffDist_of_mem h
      (hausdorffEDist_ne_top_of_nonempty_of_bounded (hT x).1 (hT y).1 (hT x).2.2 (hT y).2.2)
  have hdec (n : ℕ) : d (u (n+1)) ≤ q*d (u n) := by
    have h := (hle (hu_mem n)).trans (hH _ _ (hnone _) (hnone _))
    have ht := mul_le_mul_of_nonneg_left (hu_dist n) ha
    change d (u (n+1)) ≤ a*dist (u n) (u (n+1)) + b*d (u n) + c*d (u (n+1)) at h
    dsimp [q]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc']
    nlinarith
  have hgeo (n : ℕ) : d (u n) ≤ d (u 0)*q^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ ≤ q*d (u n) := hdec n
        _ ≤ q*(d (u 0)*q^n) := mul_le_mul_of_nonneg_left ih hq0
        _ = _ := by rw [pow_succ]; ring
  have hu_cauchy : CauchySeq u := by
    apply cauchySeq_of_le_geometric q (K*d (u 0)) hq1
    intro n
    exact (hu_dist n).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgeo n) (by linarith))
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hd0 : Tendsto (fun n => d (u n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (hpos _).le) hgeo
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  have hshift : Tendsto (fun n => u (n+1)) atTop (𝓝 z) :=
    hz.comp (tendsto_add_atTop_nat 1)
  have hdist0 : Tendsto (fun n => dist (u n) z) atTop (𝓝 0) := by
    simpa using hz.dist (tendsto_const_nhds (x := z))
  have hdist1 : Tendsto (fun n => dist z (u (n+1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := z)).dist hshift
  have haux (n : ℕ) :
      d z ≤ dist z (u (n+1)) + (a*dist (u n) z+b*d (u n)+c*d z) := by
    have hdistle : infDist (u (n+1)) (T z) ≤ hausdorffDist (T (u n)) (T z) :=
      infDist_le_hausdorffDist_of_mem (hu_mem n)
        (hausdorffEDist_ne_top_of_nonempty_of_bounded (hT (u n)).1 (hT z).1 (hT (u n)).2.2 (hT z).2.2)
    have h1 : d z ≤ infDist (u (n+1)) (T z) + dist z (u (n+1)) :=
      infDist_le_infDist_add_dist
    have h2 := hdistle.trans (hH (u n) z (hnone _) (hnone z))
    change infDist (u (n+1)) (T z) ≤ a*dist (u n) z + b*d (u n) + c*d z at h2
    linarith
  have hlim : Tendsto (fun n => dist z (u (n+1)) + (a*dist (u n) z+b*d (u n)+c*d z))
      atTop (𝓝 (c*d z)) := by
    simpa using hdist1.add (((tendsto_const_nhds.mul hdist0).add
      (tendsto_const_nhds.mul hd0)).add tendsto_const_nhds)
  have hzle := ge_of_tendsto' hlim haux
  nlinarith [mul_pos hc' (hpos z)]

/-- The source's normalized single-map estimates have total exponent one. -/
theorem normalized_closed_bounded {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (T : X → Set X) (hT : ClosedBoundedValues T)
    {rho a b c : ℝ} (hr₀ : 0 ≤ rho) (hr₁ : rho < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a+b+c = 1)
    (hH : ∀ x y, x ∉ T x → y ∉ T y → hausdorffDist (T x) (T y) ≤
      rho * (dist x y ^ a * infDist x (T x) ^ b * infDist y (T y) ^ c)) :
    ∃ x, x ∈ T x := by
  refine closed_bounded_reich T hT (mul_nonneg hr₀ ha) (mul_nonneg hr₀ hb)
    (mul_nonneg hr₀ hc) (by nlinarith [congrArg (rho * ·) hsum]) ?_
  intro x y hx hy
  have h := Real.geom_mean_le_arith_mean3_weighted ha hb hc
    (show 0 ≤ dist x y from dist_nonneg)
    (show 0 ≤ infDist x (T x) from infDist_nonneg)
    (show 0 ≤ infDist y (T y) from infDist_nonneg) hsum
  refine (hH x y hx hy).trans ?_
  have h' := mul_le_mul_of_nonneg_left h hr₀
  nlinarith

end KannanCompactness

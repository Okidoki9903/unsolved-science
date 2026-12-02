import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

open Set Filter Metric
open scoped Topology

namespace WeakSetContraction

def SubadditiveOnNonneg (g : ℝ → ℝ) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → g (x + y) ≤ g x + g y

lemma subadditive_nat_mul {g : ℝ → ℝ} (h0 : g 0 = 0)
    (hadd : SubadditiveOnNonneg g) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    g ((n : ℝ) * t) ≤ (n : ℝ) * g t := by
  induction n with
  | zero => simpa using h0.le
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact (hadd _ _ (by positivity) ht).trans (add_le_add_left ih _)

lemma gamma_lower {g : ℝ → ℝ} (h0 : g 0 = 0) (hadd : SubadditiveOnNonneg g)
    (hmono : MonotoneOn g (Ici 0))
    {t R : ℝ} (ht : 0 < t) (htR : t ≤ R) :
    (g R / (2 * R)) * t ≤ g t := by
  let n := ⌈R / t⌉₊
  have hR : 0 < R := ht.trans_le htR
  have hn0 : R / t ≤ (n : ℝ) := Nat.le_ceil (R / t)
  have hn1 : (n : ℝ) < R / t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hnt : R ≤ (n : ℝ) * t := (div_le_iff₀ ht).mp hn0
  have hnR : (n : ℝ) * t ≤ 2 * R := by
    have h : (n : ℝ)*t < R+t := by
      convert (lt_div_iff₀ ht).mp (show (n:ℝ) < (R+t)/t by rwa [add_div, div_self ht.ne']) using 1
    linarith
  have hgm := (hmono hR.le (hR.le.trans hnt) hnt).trans (subadditive_nat_mul h0 hadd ht.le n)
  have hgt : 0 ≤ g t := by simpa [h0] using hmono (by simp) ht.le ht.le
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < 2*R by positivity)).mpr
  calc
    g R * t ≤ ((n:ℝ)*g t)*t := mul_le_mul_of_nonneg_right hgm ht.le
    _ = ((n:ℝ)*t)*g t := by ring
    _ ≤ (2*R)*g t := mul_le_mul_of_nonneg_right hnR hgt
    _ = g t*(2*R) := mul_comm _ _

/-- The class `A` of nonnegative controls in the source. -/
def SourceControl (theta : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ theta t) ∧
    ∃ a > 0, ∃ g : ℝ → ℝ,
      ContinuousOn g (Ici 0) ∧ MonotoneOn g (Ici 0) ∧
      SubadditiveOnNonneg g ∧ g 0 = 0 ∧
      (∀ t > 0, 0 < g t) ∧
      ∀ t, 0 ≤ t → theta t ≤ a → g t ≤ theta t

/-- The printed hypotheses on the control amount exactly to a truncated linear minorant. -/
theorem sourceControl_iff (theta : ℝ → ℝ) :
    SourceControl theta ↔ ∃ c > 0, ∀ t ≥ 0, c * min t 1 ≤ theta t := by
  constructor
  · rintro ⟨hnonneg, a, ha, g, _, hmono, hadd, h0, hpos, hctrl⟩
    let c := min a (g 1 / 2)
    have hc : 0 < c := lt_min ha (by linarith [hpos 1 zero_lt_one])
    refine ⟨c, hc, ?_⟩
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · simpa using hnonneg 0 le_rfl
    by_cases htheta : theta t ≤ a
    · apply le_trans _ (hctrl t ht.le htheta)
      by_cases ht1 : t ≤ 1
      · rw [min_eq_left ht1]
        have hl := gamma_lower h0 hadd hmono ht ht1
        norm_num at hl
        exact (mul_le_mul_of_nonneg_right (min_le_right a _) ht.le).trans hl
      · rw [min_eq_right (le_of_not_ge ht1), mul_one]
        have hp := hpos 1 zero_lt_one
        have h : c ≤ g 1 := (min_le_right a _).trans (by linarith)
        have hm := hmono (show (1:ℝ) ∈ Ici 0 by norm_num) ht.le (le_of_not_ge ht1)
        exact h.trans hm
    · calc
        c * min t 1 ≤ c * 1 := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
        _ = c := mul_one _
        _ ≤ a := min_le_left _ _
        _ ≤ theta t := (lt_of_not_ge htheta).le
  · rintro ⟨c, hc, htheta⟩
    refine ⟨fun t ht => (mul_nonneg hc.le (le_min ht zero_le_one)).trans (htheta t ht),
      1, zero_lt_one, fun t => c * min t 1, ?_, ?_, ?_, by simp, ?_, ?_⟩
    · exact (continuous_const.mul (continuous_id.min continuous_const)).continuousOn
    · intro x hx y hy hxy
      exact mul_le_mul_of_nonneg_left (min_le_min_right 1 hxy) hc.le
    · intro x y hx hy
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ hc.le
      by_cases hx1 : x ≤ 1
      · by_cases hy1 : y ≤ 1
        · rw [min_eq_left hx1, min_eq_left hy1]
          exact min_le_left _ _
        · rw [min_eq_left hx1, min_eq_right (le_of_not_ge hy1)]
          exact (min_le_right _ _).trans (by linarith)
      · rw [min_eq_right (le_of_not_ge hx1)]
        exact (min_le_right _ _).trans (by linarith [le_min hy zero_le_one])
    · intro t ht
      exact mul_pos hc (lt_min ht zero_lt_one)
    · intro t ht _
      exact htheta t ht

theorem geometric_orbit {X : Type*} [MetricSpace X] [CompleteSpace X]
    (T : X → Set X) (hne : ∀ x, (T x).Nonempty)
    (hc : ∀ x, IsClosed (T x)) (hb : ∀ x, Bornology.IsBounded (T x))
    (hnexp : ∀ x y, hausdorffDist (T x) (T y) ≤ dist x y)
    {R q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (hcontract : ∀ x y, dist x y ≤ R → hausdorffDist (T x) (T y) ≤ q * dist x y)
    {a b : X} (hab : b ∈ T a) (habR : dist a b ≤ R) :
    ∃ (u : ℕ → X) (x : X), u 0 = a ∧ u 1 = b ∧
      (∀ n, u (n+1) ∈ T (u n)) ∧
      (∀ n, dist (u n) (u (n+1)) ≤ R * ((1+q)/2)^n) ∧
      Tendsto u atTop (𝓝 x) ∧ x ∈ T x := by
  let r := (1 + q) / 2
  have hr : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hqr : q < r := by dsimp [r]; linarith
  have hfin (x y : X) : hausdorffEDist (T x) (T y) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hne x) (hne y) (hb x) (hb y)
  have hnext (x y : X) (hy : y ∈ T x) (hyR : dist x y ≤ R) :
      ∃ z ∈ T y, dist y z ≤ r*dist x y := by
    by_cases he : x=y
    · subst y
      exact ⟨x, hy, by simp⟩
    · have hlt : hausdorffDist (T x) (T y) < r*dist x y :=
        (hcontract x y hyR).trans_lt (mul_lt_mul_of_pos_right hqr (dist_pos.mpr he))
      obtain ⟨z,hz,hd⟩ := exists_dist_lt_of_hausdorffDist_lt hy hlt (hfin x y)
      exact ⟨z,hz,hd.le⟩
  let P := {xy : X × X // xy.2 ∈ T xy.1 ∧ dist xy.1 xy.2 ≤ R}
  let next (p : P) : P :=
    let h := hnext p.1.1 p.1.2 p.2.1 p.2.2
    ⟨(p.1.2, h.choose), h.choose_spec.1,
      h.choose_spec.2.trans ((mul_le_mul_of_nonneg_right hr.le dist_nonneg).trans (by simpa using p.2.2))⟩
  let state : ℕ → P := fun n => Nat.rec ⟨(a,b),hab,habR⟩ (fun _ p => next p) n
  let u : ℕ → X := fun n => (state n).1.1
  have hu (n : ℕ) : u (n+1) = (state n).1.2 := rfl
  have humem (n : ℕ) : u (n+1) ∈ T (u n) := by
    rw [hu]
    exact (state n).2.1
  have hustep (n : ℕ) : dist (u (n+1)) (u (n+2)) ≤ r * dist (u n) (u (n+1)) := by
    rw [hu (n+1),hu n]
    exact (hnext _ _ (state n).2.1 (state n).2.2).choose_spec.2
  have hgeom (n : ℕ) : dist (u n) (u (n+1)) ≤ R * r^n := by
    induction n with
    | zero => simpa [u,state,next] using habR
    | succ n ih =>
      calc
        _ ≤ r * dist (u n) (u (n+1)) := hustep n
        _ ≤ r * (R * r^n) := mul_le_mul_of_nonneg_left ih hr0
        _ = R * r^(n+1) := by rw [pow_succ]; ring
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r R hr hgeom)
  refine ⟨u, x, rfl, rfl, humem, hgeom, hx, ?_⟩
  apply ((hc x).mem_iff_infDist_zero (hne x)).mpr
  by_contra! hnx
  have hd : 0 < infDist x (T x) := lt_of_le_of_ne infDist_nonneg (Ne.symm hnx)
  obtain ⟨N, hsmall⟩ := Metric.tendsto_atTop.mp hx _ (half_pos hd)
  have hbound : infDist x (T x) ≤ dist (u (N+1)) x + dist (u N) x := by
    calc
      _ ≤ infDist (u (N+1)) (T x) + dist x (u (N+1)) := infDist_le_infDist_add_dist
      _ ≤ hausdorffDist (T (u N)) (T x) + dist x (u (N+1)) :=
        add_le_add_left (infDist_le_hausdorffDist_of_mem (humem N) (hfin _ _)) _
      _ ≤ dist (u (N+1)) x + dist (u N) x := by
        rw [dist_comm x (u (N+1)), add_comm]
        exact add_le_add_right (hnexp _ _) _
  linarith [hsmall N le_rfl, hsmall (N+1) (by omega)]

/-- Khojasteh, Karapinar and Khandani, published Problem 1.3. -/
theorem published_problem_1_3 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (T : X → Set X) (hne : ∀ x, (T x).Nonempty)
    (hc : ∀ x, IsClosed (T x)) (hb : ∀ x, Bornology.IsBounded (T x))
    (theta : ℝ → ℝ) (htheta : SourceControl theta)
    (hT : ∀ x y, hausdorffDist (T x) (T y) ≤ dist x y - theta (dist x y)) :
    ∃ x, x ∈ T x := by
  classical
  let a : X := Classical.choice inferInstance
  obtain ⟨b, hb_in⟩ := hne a
  obtain ⟨c, hcpos, hctl⟩ := (sourceControl_iff theta).mp htheta
  let R := max 1 (dist a b)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR : 0 < R := zero_lt_one.trans_le hR1
  let δ := min (1/2) (c/R)
  have hδp : 0 < δ := lt_min (by norm_num) (div_pos hcpos hR)
  have hδl : δ ≤ 1/2 := min_le_left _ _
  have hthetaR (t : ℝ) (ht : 0 ≤ t) (htR : t ≤ R) : δ*t ≤ theta t := by
    have hscale : t ≤ R * min t 1 := by
      by_cases ht1 : t ≤ 1
      · simpa [min_eq_left ht1] using mul_le_mul_of_nonneg_right hR1 ht
      · simpa [min_eq_right (le_of_not_ge ht1)] using htR
    calc
      δ*t ≤ (c/R)*t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht
      _ ≤ (c/R)*(R*min t 1) := mul_le_mul_of_nonneg_left hscale (div_nonneg hcpos.le hR.le)
      _ = c*min t 1 := by rw [← mul_assoc, div_mul_cancel₀ _ hR.ne']
      _ ≤ theta t := hctl t ht
  have hcontract x y (hxy : dist x y ≤ R) :
      hausdorffDist (T x) (T y) ≤ (1-δ) * dist x y := by
    nlinarith [hT x y, hthetaR _ dist_nonneg hxy]
  obtain ⟨_,x,_,_,_,_,_,hfix⟩ := geometric_orbit T hne hc hb
    (fun x y => (hT x y).trans (sub_le_self _ (htheta.1 _ dist_nonneg)))
    (show 0 ≤ 1-δ by linarith) (show 1-δ < 1 by linarith) hcontract hb_in (le_max_right _ _)
  exact ⟨x,hfix⟩

#print axioms sourceControl_iff
#print axioms geometric_orbit
#print axioms published_problem_1_3
end WeakSetContraction

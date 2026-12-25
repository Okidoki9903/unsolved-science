import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

namespace Tikhonov

open Set Filter
open scoped Topology

noncomputable section

def K : Set ℝ := Icc (-1) (-1/2)
def h (u : ℝ) := u^4 * (2 - Real.cos (2 * Real.pi / u))
def F (x : ℝ) := -x * h (x + 1)

def VIsol (g : ℝ → ℝ) (x : ℝ) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, 0 ≤ g x * (y - x)

def PMono (g : ℝ → ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, 0 ≤ g x * (y - x) → 0 ≤ g y * (y - x)

def regularize (e : ℝ) (x : ℝ) := F x + e * x

lemma h_zero : h 0 = 0 := by norm_num [h]
lemma h_nonneg (u : ℝ) : 0 ≤ h u :=
  mul_nonneg (by positivity) (by linarith [Real.cos_le_one (2 * Real.pi / u)])

lemma h_pos {u : ℝ} (hu : u ≠ 0) : 0 < h u :=
  mul_pos (by simpa only [← pow_mul] using pow_pos (sq_pos_of_ne_zero hu) 2)
    (by linarith [Real.cos_le_one (2 * Real.pi / u)])

lemma h_bound (u : ℝ) : h u ≤ 3 * u^4 := by
  rw [h, mul_comm 3]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos (2 * Real.pi / u)])
    (by positivity)

lemma h_cont : Continuous h := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst u
    change Tendsto h (𝓝 0) (𝓝 (h 0))
    rw [h_zero]
    have hc : ContinuousAt (fun v : ℝ => 3 * v^4) 0 :=
      continuousAt_const.mul (continuousAt_id.pow 4)
    have ht : Tendsto (fun v : ℝ => 3 * v^4) (𝓝 0) (𝓝 0) := by
      simpa using hc.tendsto
    exact squeeze_zero h_nonneg h_bound ht
  · exact (continuousAt_id.pow 4).mul
      (continuousAt_const.sub (Real.continuous_cos.continuousAt.comp (continuousAt_const.div continuousAt_id hu)))

lemma F_cont : Continuous F :=
  continuous_id.neg.mul (h_cont.comp (continuous_id.add continuous_const))

lemma F_nonneg {x : ℝ} (hx : x ∈ K) : 0 ≤ F x := by
  exact mul_nonneg (by linarith [hx.2]) (h_nonneg _)

lemma F_pos {x : ℝ} (hx : x ∈ K) (hex : -1 < x) : 0 < F x := by
  exact mul_pos (by linarith [hx.2]) (h_pos (by linarith))

lemma F_pmono : PMono F := by
  intro x hx y hy H
  by_cases hxy : x ≤ y
  · exact mul_nonneg (F_nonneg hy) (sub_nonneg.mpr hxy)
  · have hlt : y < x := lt_of_not_ge hxy
    have hpos : 0 < F x := F_pos hx (hy.1.trans_lt hlt)
    exact False.elim ((not_lt_of_ge H) (mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt)))

lemma F_original_solution : VIsol F (-1) := by
  constructor
  · norm_num [K]
  · intro y hy
    simp [F, h_zero]

lemma h_recip (n : ℕ) (hn : n ≠ 0) : h (1 / (n:ℝ)) = 1 / (n:ℝ)^4 := by
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have he : 2 * Real.pi / (1 / (n:ℝ)) = (n:ℝ) * (2 * Real.pi) := by
    field_simp
  rw [h, he, Real.cos_nat_mul_two_pi, show (2:ℝ) - 1 = 1 by norm_num, mul_one, div_pow, one_pow]

lemma h_mid (n : ℕ) : h (1 / ((n:ℝ) + 1/2)) = 3 / ((n:ℝ) + 1/2)^4 := by
  have hnR : (n:ℝ) + 1/2 ≠ 0 := by positivity
  have he : 2 * Real.pi / (1 / ((n:ℝ) + 1/2)) = (n:ℝ) * (2 * Real.pi) + Real.pi := by
    field_simp
  rw [h, he, Real.cos_nat_mul_two_pi_add_pi, show (2:ℝ) - -1 = 3 by norm_num, div_pow, one_pow]
  rw [div_mul_eq_mul_div, one_mul]

def epsilonAt (n : ℕ) : ℝ := 1 / (n:ℝ)^4

lemma epsilonAt_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : epsilonAt n ≤ epsilonAt m := by
  unfold epsilonAt
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ hm'.le (by exact_mod_cast hmn) 4

lemma h_mid_gt_previous (n : ℕ) (hn : 6 ≤ n) :
    epsilonAt (n-1) < h (1 / ((n:ℝ) + 1/2)) := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [h_mid, epsilonAt, hsub]
  have hp : 0 < (n:ℝ) - 1 := by linarith
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have hm : (n:ℝ) + 1/2 ≤ (13/10) * ((n:ℝ)-1) := by linarith
  calc
    1 * ((n:ℝ) + 1/2)^4 ≤ ((13/10) * ((n:ℝ)-1))^4 := by
      simpa only [one_mul] using pow_le_pow_left₀ (by positivity) hm 4
    _ < 3 * ((n:ℝ)-1)^4 := by
      rw [mul_pow]
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

lemma epsilonAt_arbitrarily_small (e : ℝ) (he : 0 < e) :
    ∃ n : ℕ, 6 ≤ n ∧ epsilonAt n ≤ e := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (6:ℝ) (1 / e))
  have hn6' : (6:ℝ) < n := (le_max_left ..).trans_lt hn
  have hn6 : 6 ≤ n := by exact_mod_cast hn6'.le
  have hn0 : (0:ℝ) < n := by linarith
  have hne' : 1 / e < (n:ℝ) := (le_max_right ..).trans_lt hn
  have hne : 1 / (n:ℝ) < e := (div_lt_iff₀ hn0).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp hne')
  have hn4 : (n:ℝ) ≤ (n:ℝ)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ n) (show 1 ≤ 4 by decide)
  exact ⟨n, hn6, (one_div_le_one_div_of_le hn0 hn4).trans hne.le⟩

lemma root_range (e : ℝ) (he : 0 < e) (h6 : e < epsilonAt 6) :
    ∃ n : ℕ, 6 < n ∧ epsilonAt n ≤ e ∧ e < epsilonAt (n-1) := by
  let h := epsilonAt_arbitrarily_small e he
  let n := Nat.find h
  obtain ⟨hn, heN⟩ := Nat.find_spec h
  have hn' : 6 < n := by
    by_contra! hc
    have eq : n = 6 := by omega
    exact (not_le_of_gt h6) (eq ▸ heN)
  refine ⟨n, hn', heN, ?_⟩
  by_contra! he'
  exact (Nat.find_min h (m := n-1) (by omega)) ⟨by omega, he'⟩

lemma roots_every_small (e : ℝ) (he : 0 < e) (h6 : e < epsilonAt 6) :
    ∃ x y : ℝ, x ≠ y ∧ VIsol (regularize e) x ∧ VIsol (regularize e) y := by
  obtain ⟨n, hn, hen, heprev⟩ := root_range e he h6
  have hnR : (0 : ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnR6 : (6 : ℝ) ≤ n := by exact_mod_cast hn.le
  let lo : ℝ := 1 / ((n:ℝ) + 1)
  let hi : ℝ := 1 / ((n:ℝ) + 1/2)
  let v : ℝ := 1 / (n:ℝ)
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hhi : lo < hi := by
    dsimp [lo, hi]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hiv : hi < v := by
    dsimp [hi, v]
    exact one_div_lt_one_div_of_lt hnR (by linarith)
  have hv : v ≤ 1/2 := by
    dsimp [v]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlower : h lo ≤ e := by
    have hlo' : h lo = epsilonAt (n+1) := by
      dsimp [lo, epsilonAt]
      rw [← Nat.cast_succ, h_recip (n+1) (by omega)]
    rw [hlo']
    exact (epsilonAt_mono (by omega) (by omega : n ≤ n+1)).trans hen
  have hmid : e < h hi := heprev.trans (h_mid_gt_previous n hn.le)
  have hright : h v ≤ e := (h_recip n (by omega)).trans_le hen
  obtain ⟨w₁, hw₁, he₁⟩ := intermediate_value_Icc hhi.le h_cont.continuousOn
    (show e ∈ Icc (h lo) (h hi) from ⟨hlower, hmid.le⟩)
  obtain ⟨w₂, hw₂, he₂⟩ := intermediate_value_Icc' hiv.le h_cont.continuousOn
    (show e ∈ Icc (h v) (h hi) from ⟨hright, hmid.le⟩)
  have hw₁' : w₁ < hi := lt_of_le_of_ne hw₁.2 (fun hh => (not_le_of_gt hmid) (hh ▸ he₁).le)
  have makes_solution (z : ℝ) (hz : z ∈ Icc (0:ℝ) (1/2)) (heq : h z = e) :
      VIsol (regularize e) (z - 1) := by
    constructor
    · show z - 1 ∈ Icc (-1:ℝ) (-1/2)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · intro y hy
      unfold regularize F
      rw [sub_add_cancel, heq]
      nlinarith
  refine ⟨w₁-1, w₂-1, by linarith [hw₁', hw₂.1], ?_, ?_⟩
  · exact makes_solution w₁ ⟨hlo.le.trans hw₁.1, hw₁.2.trans (hiv.le.trans hv)⟩ he₁
  · exact makes_solution w₂ ⟨hlo.le.trans (hhi.le.trans hw₂.1), hw₂.2.trans hv⟩ he₂

/-- A single admissible scalar problem has at least two solutions at every
sufficiently small positive Tikhonov regularization parameter. -/
theorem problem_uniqueness :
    K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧
      ContinuousOn F K ∧ PMono F ∧ (∃ x, VIsol F x) ∧
      ∀ e ∈ Ioo (0:ℝ) (1 / 1296), ∃ x y : ℝ, x ≠ y ∧
        VIsol (regularize e) x ∧ VIsol (regularize e) y := by
  refine ⟨⟨-1, by norm_num [K]⟩, isClosed_Icc, convex_Icc _ _,
    F_cont.continuousOn, F_pmono, ⟨-1,F_original_solution⟩, ?_⟩
  intro e he
  apply roots_every_small e he.1
  norm_num [epsilonAt]
  exact he.2

/-- The minimum number of solutions diverges as the positive parameter tends to zero. -/
theorem eventually_many_solutions (J : ℕ) {e : ℝ} (he : 0 < e)
    (hs : e < epsilonAt (10*J+10)) :
    ∃ x : Fin J → ℝ, Function.Injective x ∧ ∀ i, VIsol (regularize e) (x i) := by
  classical
  let N := 10*J+10
  have hN : 6 ≤ N := by dsimp [N]; omega
  obtain ⟨n, hn, hen, heprev⟩ := root_range e he
    (hs.trans_le (epsilonAt_mono (by decide) hN))
  have hnN : N < n := by
    by_contra! h
    exact (not_lt_of_ge ((epsilonAt_mono (by omega) h).trans hen)) hs
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnJ : 10*(J:ℝ)+10 ≤ (n:ℝ) := by
    have hx : 10*J+10 ≤ n := hnN.le
    exact_mod_cast hx
  have hsub : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  let m (i : Fin J) := n+i.val
  let left (i : Fin J) := 1 / ((m i:ℝ)+1/2)
  let right (i : Fin J) := 1 / (m i:ℝ)
  have roots (i : Fin J) :
      ∃ y, y ∈ Icc (left i) (right i) ∧ h y = e := by
    have hm0 : 0 < m i := by dsimp [m]; omega
    have hmR : (0:ℝ) < m i := by exact_mod_cast hm0
    have hab : left i ≤ right i := by
      dsimp [left, right]
      exact one_div_le_one_div_of_le hmR (by linarith)
    have hl : e ≤ h (left i) := by
      apply heprev.le.trans
      change epsilonAt (n-1) ≤ h (1 / ((m i:ℝ)+1/2))
      rw [h_mid, epsilonAt, hsub]
      have hp : 0 < (n:ℝ)-1 := by linarith
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hi : (i.val:ℝ) ≤ (J:ℝ) := by exact_mod_cast i.isLt.le
      have hb : (m i:ℝ)+1/2 ≤ (13/10)*((n:ℝ)-1) := by
        dsimp [m]; rw [Nat.cast_add]; linarith
      calc
        1 * ((m i:ℝ)+1/2)^4 ≤ ((13/10)*((n:ℝ)-1))^4 := by
          simpa only [one_mul] using pow_le_pow_left₀ (by positivity) hb 4
        _ ≤ 3*((n:ℝ)-1)^4 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hr : h (right i) ≤ e := by
      change h (1 / (m i:ℝ)) ≤ e
      rw [h_recip _ hm0.ne']
      exact (epsilonAt_mono (by omega) (by dsimp [m]; omega)).trans hen
    exact intermediate_value_Icc' hab h_cont.continuousOn ⟨hr, hl⟩
  choose y hy hyEq using roots
  refine ⟨fun i => y i - 1, ?_, ?_⟩
  · have hanti : StrictAnti y := by
      intro i j hij
      have hNat : i.val < j.val := hij
      have hNat' : m i + 1 ≤ m j := by dsimp [m]; omega
      have hp : (0:ℝ) < (m i:ℝ) := by
        exact_mod_cast (by dsimp [m]; omega : 0 < m i)
      have hcast : (m i:ℝ) + 1 ≤ (m j:ℝ) := by exact_mod_cast hNat'
      have hpos : right j < left i := by
        dsimp [right,left]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      exact (hy j).2.trans_lt (hpos.trans_le (hy i).1)
    intro i j h
    apply hanti.injective
    linarith
  · intro i
    have hm : (6:ℝ) ≤ m i := by exact_mod_cast (by dsimp [m]; omega : 6 ≤ m i)
    have hpos : 0 ≤ y i := (by dsimp [left]; positivity : 0 ≤ left i).trans (hy i).1
    have hb : y i ≤ 1/2 := (hy i).2.trans (by
      dsimp [right]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith))
    constructor
    · show y i - 1 ∈ Icc (-1:ℝ) (-1/2)
      exact ⟨by linarith, by linarith⟩
    · intro z hz
      unfold regularize F
      rw [sub_add_cancel, hyEq i]
      nlinarith

#print axioms problem_uniqueness
#print axioms eventually_many_solutions

end
end Tikhonov

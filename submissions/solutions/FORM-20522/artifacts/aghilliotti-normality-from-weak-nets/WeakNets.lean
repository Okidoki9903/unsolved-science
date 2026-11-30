import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Tactic

open Filter Finset
open scoped BigOperators Topology

namespace WeakNets
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [OrderClosedTopology X]

/-- Symmetric order interval of radius r around zero, in units of u. -/
def InOrderBall (u : X) (r : ℝ) (x : X) : Prop :=
  -(r • u) ≤ x ∧ x ≤ r • u

theorem ball_mono (u : X) (hu : 0 ≤ u) {r s : ℝ} (h : r ≤ s) {x : X} :
    InOrderBall u r x → InOrderBall u s x := by
  intro hx
  have hs : r • u ≤ s • u := smul_le_smul_of_nonneg_right h hu
  exact ⟨(neg_le_neg hs).trans hx.1, hx.2.trans hs⟩

theorem ball_neg (u : X) {r : ℝ} {x : X} (hx : InOrderBall u r x) :
    InOrderBall u r (-x) := by
  exact ⟨neg_le_neg hx.2, by simpa using neg_le_neg hx.1⟩

theorem ball_add (u : X) {r s : ℝ} {x y : X}
    (hx : InOrderBall u r x) (hy : InOrderBall u s y) :
    InOrderBall u (r+s) (x+y) := by
  constructor
  · rw [add_smul, neg_add_rev, add_comm]
    exact add_le_add hx.1 hy.1
  · rw [add_smul]
    exact add_le_add hx.2 hy.2

theorem ball_smul_nonneg (u : X) (t : ℝ) (ht : 0 ≤ t) {r : ℝ} {x : X}
    (hx : InOrderBall u r x) : InOrderBall u (t*r) (t • x) := by
  constructor
  · rw [mul_smul, ← smul_neg]
    exact smul_le_smul_of_nonneg_left hx.1 ht
  · rw [mul_smul]
    exact smul_le_smul_of_nonneg_left hx.2 ht

theorem ball_smul (u : X) (t : ℝ) {r : ℝ} {x : X}
    (hx : InOrderBall u r x) : InOrderBall u (|t| *r) (t • x) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    exact ball_smul_nonneg u t ht hx
  · rw [abs_of_neg (lt_of_not_ge ht), ← neg_neg t, neg_smul]
    simp only [neg_neg]
    exact ball_neg u (ball_smul_nonneg u (-t) (by linarith) hx)

theorem ball_zero (u : X) (hu : 0 ≤ u) {r : ℝ} (hr : 0 ≤ r) :
    InOrderBall u r 0 :=
  ⟨by simp [smul_nonneg hr hu], smul_nonneg hr hu⟩

/-- A norm bound on the unit slice of a submodule scales to each radius. -/
theorem scaled_slice_bound (u : X) (E : Submodule ℝ X) (K : ℝ) (_hK : 0 ≤ K)
    (h : ∀ x ∈ E, InOrderBall u 1 x → ‖x‖ ≤ K)
    {x : X} (hx : x ∈ E) {r : ℝ} (hr : 0 ≤ r) (hb : InOrderBall u r x) :
    ‖x‖ ≤ K*r := by
  by_cases h0 : r = 0
  · subst r
    have hz : x = 0 := le_antisymm (by simpa using hb.2) (by simpa using hb.1)
    simp [hz]
  have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
  have hscale : InOrderBall u 1 (r⁻¹ • x) := by
    simpa [h0] using ball_smul_nonneg u r⁻¹ (inv_nonneg.mpr hr) hb
  have hh := h _ (E.smul_mem _ hx) hscale
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr)] at hh
  calc
    ‖x‖ = r * (r⁻¹ * ‖x‖) := by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    _ ≤ r * K := mul_le_mul_of_nonneg_left hh hr
    _ = K * r := mul_comm _ _

theorem le_limit_ball_zero (u : X) {w : ℕ → X} {r : ℕ → ℝ} {z : X}
    (hw : Tendsto w atTop (𝓝 z)) (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ n, InOrderBall u (r n) (w n)) : z = 0 := by
  have hru : Tendsto (fun n => r n • u) atTop (𝓝 (0 : X)) := by
    simpa using hr.smul (tendsto_const_nhds (x := u))
  exact le_antisymm (le_of_tendsto_of_tendsto' hw hru fun n => (hb n).2)
    (le_of_tendsto_of_tendsto' (by simpa using hru.neg) hw fun n => (hb n).1)


def UnboundedSlice (u : X) (E : Submodule ℝ X) : Prop :=
  ∀ K : ℝ, ∃ x ∈ E, InOrderBall u 1 x ∧ K < ‖x‖

/-- An unbounded principal order interval remains unbounded after one exact
    continuous linear constraint. This uses no topology on the order ideal. -/
theorem cut_slice (u : X) (hu : 0 ≤ u) (E : Submodule ℝ X)
    (hE : ∀ x ∈ E, ∃ r : ℝ, 0 ≤ r ∧ InOrderBall u r x)
    (hbig : UnboundedSlice u E) (φ : X →L[ℝ] ℝ) :
    UnboundedSlice u (E ⊓ φ.toLinearMap.ker) := by
  classical
  let Y : Submodule ℝ X := E ⊓ φ.toLinearMap.ker
  change UnboundedSlice u Y
  by_contra hY
  unfold UnboundedSlice at hY
  push Not at hY
  obtain ⟨K, hK⟩ := hY
  have hs : ∀ x ∈ Y, InOrderBall u 1 x → ‖x‖ ≤ max 0 K :=
    fun x hx hb => (hK x hx hb).trans (le_max_right _ _)
  have hK0 : 0 ≤ max 0 K := le_max_left _ _
  by_cases hzero : ∀ x ∈ E, φ x = 0
  · obtain ⟨x, hx, hb, hn⟩ := hbig K
    have hy : x ∈ Y := ⟨hx, hzero x hx⟩
    exact (not_lt_of_ge (hK x hy hb)) hn
  push Not at hzero
  obtain ⟨v₀, hv₀, hφ₀⟩ := hzero
  let v : X := (φ v₀)⁻¹ • v₀
  have hv : v ∈ E := E.smul_mem _ hv₀
  have hφv : φ v = 1 := by
    simp [v, hφ₀]
  obtain ⟨r, hr, hvr⟩ := hE v hv
  by_cases hval : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ E, InOrderBall u 1 x → |φ x| ≤ M
  · obtain ⟨M, hM, hMb⟩ := hval
    let B : ℝ := max 0 K * (1+M*r) + M*‖v‖
    obtain ⟨x, hx, hb, hn⟩ := hbig B
    let y : X := x - (φ x) • v
    have hy : y ∈ Y := by
      constructor
      · exact E.sub_mem hx (E.smul_mem _ hv)
      · change φ y = 0
        simp [y, hφv]
    have hyb : InOrderBall u (1+|φ x| *r) y := by
      simpa [y, sub_eq_add_neg] using ball_add u hb (ball_neg u (ball_smul u (φ x) hvr))
    have hny := scaled_slice_bound u Y _ hK0 hs hy (by positivity) hyb
    have hxsum : x = y + (φ x) • v := by simp [y]
    have hnle : ‖x‖ ≤ B := calc
      ‖x‖ ≤ ‖y‖ + |φ x| *‖v‖ := by
        conv_lhs => rw [hxsum]
        simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le y ((φ x) • v)
      _ ≤ B := by
        dsimp [B]
        apply add_le_add
        · exact hny.trans (mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_right (hMb x hx hb) hr]) hK0)
        · exact mul_le_mul_of_nonneg_right (hMb x hx hb) (norm_nonneg _)
    exact (not_lt_of_ge hnle) hn
  · push Not at hval
    have ex : ∀ n : ℕ, ∃ x ∈ E, InOrderBall u 1 x ∧ (n:ℝ)+1 < |φ x| := by
      intro n
      obtain ⟨x, hx, hb, hn⟩ := hval ((n:ℝ)+1) (by positivity)
      exact ⟨x, hx, hb, hn⟩
    choose x hx hb hn using ex
    let w (n : ℕ) := (φ (x n))⁻¹ • x n
    let ρ (n : ℕ) := ((n : ℝ)+1)⁻¹
    have hρ (n : ℕ) : 0 ≤ ρ n := by dsimp [ρ]; positivity
    have hρlim : Tendsto ρ atTop (𝓝 0) := by
      unfold ρ
      exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hne (n : ℕ) : φ (x n) ≠ 0 := by
      intro hz
      have hh := hn n
      simp [hz] at hh
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hwφ (n : ℕ) : φ (w n) = 1 := by simp [w, hne n]
    have hwE (n : ℕ) : w n ∈ E := E.smul_mem _ (hx n)
    have hwb (n : ℕ) : InOrderBall u (ρ n) (w n) := by
      have h := ball_smul u (φ (x n))⁻¹ (hb n)
      have hh : |(φ (x n))⁻¹| *1 ≤ ρ n := by
        simp only [abs_inv, mul_one, ρ]
        exact inv_anti₀ (by positivity) (le_of_lt (hn n))
      exact ball_mono u hu hh h
    have hd (n m : ℕ) : dist (w n) (w m) ≤ max 0 K * (ρ n+ρ m) := by
      have hYd : w n-w m ∈ Y := by
        constructor
        · exact E.sub_mem (hwE n) (hwE m)
        · change φ (w n-w m) = 0
          simp [hwφ]
      have hbd : InOrderBall u (ρ n+ρ m) (w n-w m) := by
        simpa [sub_eq_add_neg] using ball_add u (hwb n) (ball_neg u (hwb m))
      rw [dist_eq_norm]
      exact scaled_slice_bound u Y _ hK0 hs hYd (add_nonneg (hρ n) (hρ m)) hbd
    have hC : CauchySeq w := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hη : 0 < (ε/(max 0 K+1))/2 := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hρlim.eventually (gt_mem_nhds hη))
      refine ⟨N, fun n hn m hm => (hd n m).trans_lt ?_⟩
      have hn' := hN n hn
      have hm' := hN m hm
      show max 0 K*(ρ n+ρ m) < ε
      have hh : ρ n+ρ m < ε/(max 0 K+1) := by linarith
      have hh' := (lt_div_iff₀ (by positivity : 0 < max 0 K+1)).mp hh
      nlinarith [hρ n, hρ m]
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
    have hzz : z = 0 := le_limit_ball_zero u hz hρlim hwb
    have hvlim : Tendsto (fun n => φ (w n)) atTop (𝓝 (φ z)) :=
      (φ.continuous.tendsto z).comp hz
    have hconst : Tendsto (fun n => φ (w n)) atTop (𝓝 (1:ℝ)) := by
      simp only [hwφ]
      exact tendsto_const_nhds
    have hφz : φ z = 1 := tendsto_nhds_unique hvlim hconst
    simp [hzz] at hφz


/-- The principal order ideal, used only as an algebraic subspace. -/
def principal (u : X) (hu : 0 ≤ u) : Submodule ℝ X where
  carrier := {x | ∃ r : ℝ, 0 ≤ r ∧ InOrderBall u r x}
  zero_mem' := ⟨0, le_rfl, ball_zero u hu le_rfl⟩
  add_mem' := by
    rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
    exact ⟨r+s, add_nonneg hr hs, ball_add u hx hy⟩
  smul_mem' := by
    rintro t x ⟨r, hr, hx⟩
    exact ⟨|t| * r, mul_nonneg (abs_nonneg _) hr, ball_smul u t hx⟩

def Normal (X : Type*) [NormedAddCommGroup X] [PartialOrder X] : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : X, 0 ≤ x → x ≤ y → ‖x‖ ≤ K * ‖y‖

theorem unbounded_principal_of_not_normal (hn : ¬ Normal X) :
    ∃ (u : X) (hu : 0 ≤ u), UnboundedSlice u (principal u hu) := by
  classical
  unfold Normal at hn
  push Not at hn
  let r (n : ℕ) : ℝ := (1/2 : ℝ)^n
  have hpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have ex : ∀ n : ℕ, ∃ x y : X, 0 ≤ x ∧ x ≤ y ∧ (n+1:ℝ)/r n*‖y‖ < ‖x‖ := by
    intro n
    exact hn _ (by positivity)
  choose a b ha hab hran using ex
  have hb (n : ℕ) : 0 ≤ b n := (ha n).trans (hab n)
  have hbn (n : ℕ) : b n ≠ 0 := by
    intro hz
    have hza : a n = 0 := le_antisymm (by simpa [hz] using hab n) (ha n)
    have hh := hran n
    simp [hz, hza] at hh
  let x (n : ℕ) : X := (r n / ‖b n‖) • a n
  let y (n : ℕ) : X := (r n / ‖b n‖) • b n
  have hy0 (n : ℕ) : 0 ≤ y n := smul_nonneg (by positivity) (hb n)
  have hx0 (n : ℕ) : 0 ≤ x n := smul_nonneg (by positivity) (ha n)
  have hxy (n : ℕ) : x n ≤ y n := smul_le_smul_of_nonneg_left (hab n) (by positivity)
  have hyn (n : ℕ) : ‖y n‖ = r n := by
    have hn : 0 < ‖b n‖ := norm_pos_iff.mpr (hbn n)
    unfold y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hpos n) hn)]
    field_simp
  have hxn (n : ℕ) : (n+1 : ℝ) < ‖x n‖ := by
    have hbn' : 0 < ‖b n‖ := norm_pos_iff.mpr (hbn n)
    have hc := mul_lt_mul_of_pos_left (hran n) (div_pos (hpos n) hbn')
    have hz : (r n/‖b n‖)*((n+1:ℝ)/r n*‖b n‖) = (n+1:ℝ) := by
      field_simp [(hpos n).ne', hbn'.ne']
    rw [hz] at hc
    unfold x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hpos n) hbn')]
    exact hc
  have hs : Summable y := Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    fun n => le_of_eq (hyn n)
  let u := ∑' n, y n
  have hulim : Tendsto (fun N => ∑ n ∈ range N, y n) atTop (𝓝 u) :=
    hs.tendsto_sum_tsum_nat
  have hu : 0 ≤ u := le_of_tendsto_of_tendsto' tendsto_const_nhds hulim
    fun N => sum_nonneg fun n _ => hy0 n
  have hyu (n : ℕ) : y n ≤ u := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hulim
    filter_upwards [eventually_ge_atTop (n+1)] with N hN
    exact single_le_sum (fun k _ => hy0 k) (mem_range.mpr (by omega))
  refine ⟨u, hu, ?_⟩
  intro K
  obtain ⟨n, hn⟩ := exists_nat_gt K
  have hball : InOrderBall u 1 (x n) := by
    simpa only [InOrderBall, one_smul] using
      (show -u ≤ x n ∧ x n ≤ u from
        ⟨(neg_nonpos.mpr hu).trans (hx0 n), (hxy n).trans (hyu n)⟩)
  refine ⟨x n, ?_, hball, ?_⟩
  · exact ⟨1, by norm_num, hball⟩
  · linarith [hxn n]

theorem cut_finitely (u : X) (hu : 0 ≤ u) (hbig : UnboundedSlice u (principal u hu))
    (F : Finset (X →L[ℝ] ℝ)) :
    ∃ E : Submodule ℝ X, E ≤ principal u hu ∧
      (∀ x ∈ E, ∀ φ ∈ F, φ x = 0) ∧ UnboundedSlice u E := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨principal u hu, le_rfl, by simp, hbig⟩
  | @insert φ F hnot ih =>
    obtain ⟨E, hE, hF, hei⟩ := ih
    refine ⟨E ⊓ φ.toLinearMap.ker, inf_le_left.trans hE, ?_, ?_⟩
    · intro x hx ψ hψ
      rcases mem_insert.mp hψ with rfl | hm
      · exact hx.2
      · exact hF x hx.1 ψ hm
    · exact cut_slice u hu E (fun x hx => hE hx) hei φ

theorem small_witness (u : X) (hu : 0 ≤ u) (hbig : UnboundedSlice u (principal u hu))
    (F : Finset (X →L[ℝ] ℝ)) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ y : X, ‖y‖ = 1 ∧ (∃ δ : ℝ, 0 < δ ∧ δ • u ≤ y) ∧
      y ≤ η • u ∧ ∀ φ ∈ F, |φ y| ≤ ε := by
  classical
  let M : ℝ := ∑ φ ∈ F, |φ u|
  have hM : 0 ≤ M := sum_nonneg fun φ _ => abs_nonneg _
  let s : ℝ := min (η/2) (ε/(M+1))
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hηs : s ≤ η/2 := min_le_left _ _
  have hεs : s ≤ ε/(M+1) := min_le_right _ _
  obtain ⟨E, _, hzero, hE⟩ := cut_finitely u hu hbig F
  obtain ⟨x, hx, hb, hnorm⟩ := hE ((1+s*‖u‖)/(s/2))
  let z : X := (s/2) • x
  have hzb : InOrderBall u (s/2) z := by
    simpa [z] using ball_smul_nonneg u (s/2) (by positivity) hb
  have hzn : 1+s*‖u‖ < ‖z‖ := by
    have h := (div_lt_iff₀ (by positivity : 0 < s/2)).mp hnorm
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < s/2)]
    simpa only [mul_comm ‖x‖ (s/2)] using h
  let w := s • u + z
  have hb₁ : (s/2) • u ≤ w := by
    have h := add_le_add_left hzb.1 (s • u)
    calc
      _ = s • u + -((s/2) • u) := by module
      _ ≤ _ := by simpa [w, add_comm] using h
  have hb₂ : w ≤ (3*s/2) • u := by
    have h := add_le_add_left hzb.2 (s • u)
    calc
      _ ≤ s • u + (s/2) • u := by simpa [w, add_comm] using h
      _ = _ := by module
  have hw : 1 < ‖w‖ := by
    have h := norm_sub_le w (s • u)
    have hz : w-s • u = z := by dsimp [w]; abel
    rw [hz] at h
    have hsnu : ‖s • u‖ = s * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    linarith
  have hwi : 0 < ‖w‖⁻¹ := inv_pos.mpr (by linarith)
  have hwi₁ : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw.le
  let y := ‖w‖⁻¹ • w
  refine ⟨y, ?_, ⟨‖w‖⁻¹*(s/2), by positivity, ?_⟩, ?_, ?_⟩
  · simp [y, norm_smul, (show ‖w‖ ≠ 0 by positivity)]
  · rw [mul_smul]
    exact smul_le_smul_of_nonneg_left hb₁ hwi.le
  · calc
      y ≤ ‖w‖⁻¹ • ((3*s/2) • u) := smul_le_smul_of_nonneg_left hb₂ hwi.le
      _ ≤ (1:ℝ) • ((3*s/2) • u) :=
        smul_le_smul_of_nonneg_right hwi₁ (smul_nonneg (by positivity) hu)
      _ = (3*s/2) • u := one_smul _ _
      _ ≤ η • u := smul_le_smul_of_nonneg_right (by linarith) hu
  · intro φ hφ
    have hφM : |φ u| ≤ M := by
      unfold M
      exact single_le_sum (f := fun ψ : X →L[ℝ] ℝ => |ψ u|) (fun ψ _ => abs_nonneg _) hφ
    have hφw : φ w = s * φ u := by simp [w, z, hzero x hx φ hφ]
    rw [show φ y = ‖w‖⁻¹ * φ w by simp [y], hφw, abs_mul, abs_mul, abs_of_pos hwi, abs_of_pos hs]
    calc
      _ ≤ 1 * (s * |φ u|) := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hwi₁ (show 0 ≤ s * |φ u| by positivity)
      _ ≤ s * (M+1) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) hs.le
      _ ≤ ε := (le_div_iff₀ (by positivity)).mp hεs


/-- An index records the weak tests to keep, its tolerance, and its point. -/
structure NetIndex (u : X) where
  tests : Finset (X →L[ℝ] ℝ)
  tolerance : ℝ
  tolerance_pos : 0 < tolerance
  point : X
  norm_eq : ‖point‖ = 1
  lower : ∃ δ : ℝ, 0 < δ ∧ δ • u ≤ point
  upper : point ≤ u
  small : ∀ φ ∈ tests, |φ point| ≤ tolerance

instance (u : X) : Preorder (NetIndex u) where
  le a b := a.tests ⊆ b.tests ∧ b.tolerance ≤ a.tolerance ∧ b.point ≤ a.point
  le_refl _ := ⟨Subset.refl _, le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.1.trans h₁.2.1, h₂.2.2.trans h₁.2.2⟩

theorem make_index (u : X) (hu : 0 ≤ u) (hbig : UnboundedSlice u (principal u hu))
    (F : Finset (X →L[ℝ] ℝ)) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ i : NetIndex u, i.tests = F ∧ i.tolerance = ε ∧ i.point ≤ η • u := by
  obtain ⟨y, hyn, hyl, hyu, hys⟩ := small_witness u hu hbig F hε hη
  have hy₁ : y ≤ u := hyu.trans (by
    simpa only [one_smul] using smul_le_smul_of_nonneg_right hη₁ hu)
  exact ⟨⟨F, ε, hε, y, hyn, hyl, hy₁, hys⟩, rfl, rfl, hyu⟩

theorem index_nonempty (u : X) (hu : 0 ≤ u) (hbig : UnboundedSlice u (principal u hu)) :
    Nonempty (NetIndex u) := by
  obtain ⟨i, _, _, _⟩ := make_index u hu hbig ∅ (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) < 1) le_rfl
  exact ⟨i⟩

theorem index_directed (u : X) (hu : 0 ≤ u) (hbig : UnboundedSlice u (principal u hu)) :
    IsDirectedOrder (NetIndex u) := by
  classical
  constructor
  intro a b
  obtain ⟨α, hα, hla⟩ := a.lower
  obtain ⟨β, hβ, hlb⟩ := b.lower
  let η := min 1 (min α β)
  have hη : 0 < η := lt_min (by norm_num) (lt_min hα hβ)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηa : η ≤ α := (min_le_right _ _).trans (min_le_left _ _)
  have hηb : η ≤ β := (min_le_right _ _).trans (min_le_right _ _)
  let ε := min a.tolerance b.tolerance
  have hε : 0 < ε := lt_min a.tolerance_pos b.tolerance_pos
  obtain ⟨c, hct, hce, hcp⟩ := make_index u hu hbig (a.tests ∪ b.tests) hε hη hη₁
  refine ⟨c, ?_, ?_⟩
  · refine ⟨by rw [hct]; exact subset_union_left, hce.le.trans (min_le_left _ _), ?_⟩
    exact hcp.trans ((smul_le_smul_of_nonneg_right hηa hu).trans hla)
  · refine ⟨by rw [hct]; exact subset_union_right, hce.le.trans (min_le_right _ _), ?_⟩
    exact hcp.trans ((smul_le_smul_of_nonneg_right hηb hu).trans hlb)

theorem point_monotone (u : X) : Monotone (fun i : NetIndex u => -i.point) :=
  fun _ _ h => neg_le_neg h.2.2

theorem point_weak_null (u : X) (hu : 0 ≤ u) (hbig : UnboundedSlice u (principal u hu))
    (φ : X →L[ℝ] ℝ) : Tendsto (fun i : NetIndex u => φ (-i.point)) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε₂ : 0 < ε/2 := by positivity
  obtain ⟨i, hiF, hiε, _⟩ := make_index u hu hbig {φ} hε₂ (by norm_num : (0:ℝ) < 1) le_rfl
  filter_upwards [eventually_ge_atTop i] with j hj
  have hφi : φ ∈ i.tests := by simp [hiF]
  have hsmall := j.small φ (hj.1 hφi)
  rw [Real.dist_eq, sub_zero, map_neg, abs_neg]
  exact hsmall.trans_lt (hj.2.1.trans_lt (hiε.trans_lt (by linarith)))

/-- Contrapositive of Glück's Open Problem 6.2, including the bounded-net
    variant. Weak convergence is stated by all continuous linear scalar tests. -/
theorem problem_6_2_counter_net (hn : ¬Normal X) :
    ∃ u : X, Nonempty (NetIndex u) ∧ IsDirectedOrder (NetIndex u) ∧
      Monotone (fun i : NetIndex u => -i.point) ∧
      (∀ i : NetIndex u, ‖-i.point‖ = 1) ∧
      (∀ φ : X →L[ℝ] ℝ, Tendsto (fun i : NetIndex u => φ (-i.point)) atTop (𝓝 0)) ∧
      ¬Tendsto (fun i : NetIndex u => -i.point) atTop (𝓝 0) := by
  obtain ⟨u, hu, hb⟩ := unbounded_principal_of_not_normal hn
  let : Nonempty (NetIndex u) := index_nonempty u hu hb
  let : IsDirectedOrder (NetIndex u) := index_directed u hu hb
  have h₁ (i : NetIndex u) : ‖-i.point‖ = 1 := by simpa only [norm_neg] using i.norm_eq
  refine ⟨u, inferInstance, inferInstance, point_monotone u, h₁, point_weak_null u hu hb, ?_⟩
  intro hn'
  have hnorm : Tendsto (fun _ : NetIndex u => (1:ℝ)) atTop (𝓝 0) := by
    simpa only [norm_zero, h₁] using hn'.norm
  have h : (0:ℝ) = 1 := tendsto_nhds_unique hnorm tendsto_const_nhds
  norm_num at h


/-- The scalar tests define convergence in Mathlib's standard weak topology. -/
theorem weak_tendsto_of_tests {ι : Type*} {l : Filter ι} {f : ι → X}
    (h : ∀ φ : X →L[ℝ] ℝ, Tendsto (fun i => φ (f i)) l (𝓝 0)) :
    Tendsto (fun i => toWeakSpace ℝ X (f i)) l (𝓝 (0 : WeakSpace ℝ X)) := by
  let test (x : WeakSpace ℝ X) (φ : X →L[ℝ] ℝ) := φ ((toWeakSpace ℝ X).symm x)
  change map (fun i => toWeakSpace ℝ X (f i)) l ≤
    @nhds (WeakSpace ℝ X) (TopologicalSpace.induced test inferInstance) 0
  rw [nhds_induced, ← Filter.map_le_iff_le_comap, Filter.map_map]
  apply tendsto_pi_nhds.mpr
  intro φ
  simpa [test] using h φ

/-- Exact weak-topology formulation of the bounded counter-net. It answers
    Glück's Open Problem 6.2 affirmatively by contraposition. -/
theorem problem_6_2 (hn : ¬Normal X) :
    ∃ u : X, Nonempty (NetIndex u) ∧ IsDirectedOrder (NetIndex u) ∧
      Monotone (fun i : NetIndex u => -i.point) ∧
      (∀ i : NetIndex u, ‖-i.point‖ = 1) ∧
      Tendsto (fun i : NetIndex u => toWeakSpace ℝ X (-i.point)) atTop
        (𝓝 (0 : WeakSpace ℝ X)) ∧
      ¬∃ z : X, Tendsto (fun i : NetIndex u => -i.point) atTop (𝓝 z) := by
  obtain ⟨u, hne, hdir, hmono, hnorm, hweak, hnlim⟩ := problem_6_2_counter_net hn
  let : Nonempty (NetIndex u) := hne
  let : IsDirectedOrder (NetIndex u) := hdir
  refine ⟨u, hne, hdir, hmono, hnorm, weak_tendsto_of_tests hweak, ?_⟩
  rintro ⟨z, hz⟩
  have hz0 : z = 0 := by
    by_contra hbad
    obtain ⟨g, _, hg⟩ := exists_dual_vector ℝ z (norm_ne_zero_iff.mpr hbad)
    have hglim : Tendsto (fun i : NetIndex u => g (-i.point)) atTop (𝓝 (g z)) :=
      (g.continuous.tendsto z).comp hz
    have hv : g z = 0 := tendsto_nhds_unique hglim (hweak g)
    exact (norm_ne_zero_iff.mpr hbad) (hg.symm.trans hv)
  subst z
  exact hnlim hz

end WeakNets

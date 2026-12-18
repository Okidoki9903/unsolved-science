import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

noncomputable section

open Set Filter MeasureTheory intervalIntegral

namespace SharpIntegral

def mass (T p : ℝ) : ℝ := T ^ (p + 1) / (p + 1)
def lhs (T p : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in 0..T, f x ^ p
def rhs (T α β : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in 0..T, x ^ α * f x ^ β

def profile (T : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 T) ∧ ∀ x ∈ Ioo 0 T, 0 < f x

lemma integral_mass (T s : ℝ) (hs : 0 < s) : lhs T s id = mass T s := by
  have h : (0 : ℝ) ^ (s + 1) = 0 := Real.zero_rpow (by linarith)
  simp [lhs, mass, integral_rpow (Or.inl (by linarith : -1 < s)), h]

lemma mass_pos {T s : ℝ} (hT : 0 < T) (hs : 0 < s) : 0 < mass T s :=
  div_pos (Real.rpow_pos_of_pos hT _) (by linarith)

lemma rhs_pos {T α β : ℝ} (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → ℝ} (hf : profile T f) : 0 < rhs T α β f := by
  have hc := (Real.continuous_rpow_const hα.le).continuousOn.mul
    (hf.1.rpow_const (p := β) (fun _ _ => Or.inr hβ.le))
  rw [← uIcc_of_le hT.le] at hc
  exact intervalIntegral_pos_of_pos_on hc.intervalIntegrable (fun x hx =>
    mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (hf.2 x hx) _)) hT

lemma memLp_interval {T : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) (p : ENNReal) :
    MemLp g p (volume.restrict (Ioc 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hsub : Ioc (0 : ℝ) T ⊆ Icc 0 T := Ioc_subset_Icc_self
  have ha := (hg.mono hsub).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  refine (memLp_const C).mono' ha ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (hsub hx)

lemma normalized_holder {T α β : ℝ} (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → ℝ} (hf : profile T f) :
    mass T (α + β) * (rhs T α β f / mass T (α + β)) ^ ((α + β) / β) ≤ lhs T (α + β) f := by
  let s := α + β
  let p := s / β
  let q := s / α
  let M := mass T s
  let B := rhs T α β f
  let A := lhs T s f
  have hs : 0 < s := add_pos hα hβ
  have hm : 0 < M := mass_pos hT hs
  have hp : 0 < p := div_pos hs hβ
  have hq : 0 < q := div_pos hs hα
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨by
    dsimp [p, s]
    exact (lt_div_iff₀ hβ).2 (by linarith), by
    dsimp [p, q, s]
    field_simp
    ring⟩
  have hfβ := hf.1.rpow_const (p := β) (fun _ _ => Or.inr hβ.le)
  have hxa : ContinuousOn (fun x : ℝ => x ^ α) (Icc 0 T) := (Real.continuous_rpow_const hα.le).continuousOn
  have hxc : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) T)), x ∈ Ioo 0 T := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hA : 0 ≤ A := by
    apply integral_nonneg_of_ae_restrict hT.le
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hxc] with x hx
    exact Real.rpow_nonneg (hf.2 x hx).le _
  have hB : 0 ≤ B := (rhs_pos hT hα hβ hf).le
  have hb : B ≤ A ^ (1 / p) * M ^ (1 / q) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (hxc.mono fun x hx => Real.rpow_nonneg (hf.2 x hx).le β)
      (hxc.mono fun x hx => Real.rpow_nonneg hx.1.le α)
      (memLp_interval hfβ _) (memLp_interval hxa _)
    have heqf : (∫ x in Ioc (0 : ℝ) T, (f x ^ β) ^ p) = A := by
      rw [show A = ∫ x in Ioc (0 : ℝ) T, f x ^ s from integral_of_le hT.le]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hxc] with x hx
      rw [← Real.rpow_mul (hf.2 x hx).le]
      congr 1
      dsimp [p]
      field_simp
    have heqx : (∫ x in Ioc (0 : ℝ) T, (x ^ α) ^ q) = M := by
      rw [show M = ∫ x in Ioc (0 : ℝ) T, x ^ s from
        (integral_mass T s hs).symm.trans (integral_of_le hT.le)]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hxc] with x hx
      rw [← Real.rpow_mul hx.1.le]
      congr 1
      dsimp [q]
      field_simp
    rw [heqf, heqx] at h
    rw [show B = ∫ x in Ioc (0 : ℝ) T, x ^ α * f x ^ β from integral_of_le hT.le]
    simpa only [mul_comm (f _ ^ β)] using h
  have hpq' : p - p / q = 1 := by
    dsimp [p, q, s]
    field_simp
    ring
  have hh := Real.rpow_le_rpow hB hb hp.le
  rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hm.le _), ← Real.rpow_mul hA,
    ← Real.rpow_mul hm.le, one_div_mul_cancel hp.ne', Real.rpow_one, one_div_mul_eq_div] at hh
  change M * (B / M) ^ p ≤ A
  rw [Real.div_rpow hB hm.le]
  have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos hm p)).2
    ((calc
      M * B ^ p ≤ M * (A * M ^ (p / q)) := mul_le_mul_of_nonneg_left hh hm.le
      _ = A * M ^ p := by
        rw [← mul_assoc, mul_comm M A, mul_assoc]
        have he : M * M ^ (p / q) = M ^ p := by
          conv_lhs => congr; rw [← Real.rpow_one M]
          rw [← Real.rpow_add hm, show 1 + p / q = p by linarith]
        rw [he]))
  simpa only [mul_div_assoc] using hmul

lemma rhs_ge_mass {T α β : ℝ} (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → ℝ} (hf : profile T f) (hfx : ∀ x ∈ Ioo 0 T, x ≤ f x) :
    mass T (α + β) ≤ rhs T α β f := by
  rw [← integral_mass T _ (add_pos hα hβ)]
  apply integral_mono_on_of_le_Ioo hT.le
  · exact (Real.continuous_rpow_const (add_pos hα hβ).le).intervalIntegrable _ _
  · have hc := (Real.continuous_rpow_const hα.le).continuousOn.mul
      (hf.1.rpow_const (fun _ _ => Or.inr hβ.le))
    rw [← uIcc_of_le hT.le] at hc
    exact hc.intervalIntegrable
  · intro x hx
    dsimp
    rw [Real.rpow_add hx.1]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le (hfx x hx) hβ.le)
      (Real.rpow_nonneg hx.1.le _)

lemma scaling_profile {T c : ℝ} (hc : 0 < c) : profile T (fun x => c * x) :=
  ⟨(continuous_const.mul continuous_id).continuousOn, fun _ hx => mul_pos hc hx.1⟩

lemma scaling_integrals {T α β c : ℝ} (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β)
    (hc : 0 < c) :
    lhs T (α + β) (fun x => c * x) = c ^ (α + β) * mass T (α + β) ∧
    rhs T α β (fun x => c * x) = c ^ β * mass T (α + β) := by
  rw [← integral_mass T (α + β) (add_pos hα hβ)]
  constructor
  · simp only [lhs, id_eq, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hT.le] at hx
    exact Real.mul_rpow hc.le hx.1
  · simp only [lhs, rhs, id_eq, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hT.le] at hx
    dsimp
    rw [Real.mul_rpow hc.le hx.1, Real.rpow_add_of_nonneg hx.1 hα.le hβ.le]
    ring

lemma scalar_test {M α β l c : ℝ} (hM : 0 < M) (hc : 0 < c) :
    (c ^ β * M) ^ l ≤ c ^ (α + β) * M ↔ c ^ (β * l - (α + β)) ≤ M ^ (1 - l) := by
  have hb := Real.rpow_pos_of_pos hc (α + β)
  have hm := Real.rpow_pos_of_pos hM l
  rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) hM.le, ← Real.rpow_mul hc.le,
    Real.rpow_sub hc, Real.rpow_sub hM, Real.rpow_one]
  constructor
  · intro h
    apply (div_le_div_iff₀ hb hm).2
    simpa only [mul_comm M] using h
  · intro h
    apply (div_le_div_iff₀ hb hm).1 at h
    simpa only [mul_comm M] using h

lemma bounded_large_powers {e C : ℝ} (h : ∀ c : ℝ, 1 ≤ c → c ^ e ≤ C) : e ≤ 0 := by
  by_contra! he
  obtain ⟨a, ha⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop he) (C + 1)
  specialize ha (max a 1) (le_max_left _ _)
  exact (not_lt_of_ge (h (max a 1) (le_max_right _ _))) (by linarith)

lemma suffices_of_normalization {M B A p l : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    (hA : M * (B / M) ^ p ≤ A) (hMpower : M ^ l ≤ M)
    (horder : (B / M) ^ l ≤ (B / M) ^ p) : B ^ l ≤ A := by
  calc
    B ^ l = M ^ l * (B / M) ^ l := by
      rw [← Real.mul_rpow hM.le (div_nonneg hB hM.le), ← mul_div_assoc, mul_comm M B,
        mul_div_cancel_right₀ _ hM.ne']
    _ ≤ M * (B / M) ^ p := mul_le_mul hMpower horder (Real.rpow_nonneg (div_nonneg hB hM.le) _) hM.le
    _ ≤ A := hA

/-- Exact parameter range for the lower-envelope class used in Nchama's Theorem 17. -/
theorem lower_envelope_iff {T α β l : ℝ} (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β) :
    (∀ f : ℝ → ℝ, profile T f → (∀ x ∈ Ioo 0 T, x ≤ f x) →
      rhs T α β f ^ l ≤ lhs T (α + β) f) ↔
    l ≤ (α + β) / β ∧ mass T (α + β) ^ l ≤ mass T (α + β) := by
  let M := mass T (α + β)
  have hm : 0 < M := mass_pos hT (add_pos hα hβ)
  constructor
  · intro h
    have hall (c : ℝ) (hc : 1 ≤ c) : (c ^ β * M) ^ l ≤ c ^ (α + β) * M := by
      have hc' : 0 < c := by linarith
      have hs := scaling_integrals hT hα hβ hc'
      rw [← hs.1, ← hs.2]
      apply h _ (scaling_profile hc')
      exact fun x hx => le_mul_of_one_le_left hx.1.le hc
    refine ⟨(le_div_iff₀ hβ).2 ?_, ?_⟩
    · have he := bounded_large_powers fun c hc => (scalar_test hm (by linarith)).mp (hall c hc)
      linarith
    · simpa using hall 1 le_rfl
  · rintro ⟨hl, hm'⟩ f hf hfx
    have hb : M ≤ rhs T α β f := rhs_ge_mass hT hα hβ hf hfx
    have hbase : 1 ≤ rhs T α β f / M := (le_div_iff₀ hm).2 (by simpa using hb)
    exact suffices_of_normalization hm (hm.le.trans hb) (normalized_holder hT hα hβ hf) hm'
      (Real.rpow_le_rpow_of_exponent_le hbase hl)

/-- Exact parameter range for the positive-power problem on an unrestricted profile. -/
theorem unrestricted_iff {T α β l : ℝ} (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β) :
    (∀ f : ℝ → ℝ, profile T f → rhs T α β f ^ l ≤ lhs T (α + β) f) ↔
    l = (α + β) / β ∧ mass T (α + β) ≤ 1 := by
  let M := mass T (α + β)
  have hm : 0 < M := mass_pos hT (add_pos hα hβ)
  have hp : 1 < (α + β) / β := (lt_div_iff₀ hβ).2 (by linarith)
  constructor
  · intro h
    have hall (c : ℝ) (hc : 0 < c) : c ^ (β * l - (α + β)) ≤ M ^ (1 - l) := by
      apply (scalar_test hm hc).mp
      have hs := scaling_integrals hT hα hβ hc
      rw [← hs.1, ← hs.2]
      exact h _ (scaling_profile hc)
    have hne : β * l - (α + β) ≤ 0 := bounded_large_powers fun c hc => hall c (by linarith)
    have hpo : -(β * l - (α + β)) ≤ 0 := bounded_large_powers <| by
      intro c hc
      have hc' : 0 < c := by linarith
      have hbound := hall c⁻¹ (inv_pos.mpr hc')
      rw [Real.inv_rpow hc'.le, ← Real.rpow_neg hc'.le] at hbound
      exact hbound
    have hl : l = (α + β) / β := (eq_div_iff hβ.ne').2 (by linarith only [hne, hpo])
    refine ⟨hl, ?_⟩
    have ho := hall 1 zero_lt_one
    rw [Real.one_rpow] at ho
    by_contra! hcontra
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hcontra (show 1 - l < 0 by rw [hl]; linarith)
    rw [Real.rpow_zero] at hlt
    exact (not_lt_of_ge ho) hlt
  · rintro ⟨hl, hm'⟩ f hf
    have hn := (rhs_pos hT hα hβ hf).le
    have hpowe : M ^ l ≤ M := by
      have hh : 1 ≤ l := by rw [hl]; exact hp.le
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hm hm' hh
    exact suffices_of_normalization hm hn (normalized_holder hT hα hβ hf) hpowe (by rw [hl])

theorem translate_to_source_interval (a b α β : ℝ) (F : ℝ → ℝ) :
    lhs (b - a) (α + β) (fun t => F (t + a)) = (∫ x in a..b, F x ^ (α + β)) ∧
    rhs (b - a) α β (fun t => F (t + a)) = (∫ x in a..b, (x - a) ^ α * F x ^ β) := by
  constructor
  · simpa only [lhs, zero_add, sub_add_cancel] using
      (integral_comp_add_right (a := 0) (b := b - a) (fun x => F x ^ (α + β)) a)
  · simpa only [rhs, add_sub_cancel_right, zero_add, sub_add_cancel] using
      (integral_comp_add_right (a := 0) (b := b - a) (fun x => (x - a) ^ α * F x ^ β) a)

/-- The exact lower-envelope range also holds under the weaker single moment bound. -/
theorem lower_moment_iff {T α β l : ℝ} (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β) :
    (∀ f : ℝ → ℝ, profile T f → mass T (α + β) ≤ rhs T α β f →
      rhs T α β f ^ l ≤ lhs T (α + β) f) ↔
    l ≤ (α + β) / β ∧ mass T (α + β) ^ l ≤ mass T (α + β) := by
  constructor
  · intro h
    apply (lower_envelope_iff hT hα hβ).mp
    intro f hf hfx
    exact h f hf (rhs_ge_mass hT hα hβ hf hfx)
  · rintro ⟨hl, hm'⟩ f hf hb
    have hm := mass_pos hT (add_pos hα hβ)
    have hbase : 1 ≤ rhs T α β f / mass T (α + β) := (le_div_iff₀ hm).2 (by simpa using hb)
    exact suffices_of_normalization hm (hm.le.trans hb) (normalized_holder hT hα hβ hf) hm'
      (Real.rpow_le_rpow_of_exponent_le hbase hl)

/-- Kashuri–Liko Theorem 2.1 fails at α=β=1 and λ=4, despite its tail hypothesis. -/
theorem kashuri_liko_counterexample :
    ∃ f : ℝ → ℝ, profile 1 f ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (∫ t in x..1, t) ≤ ∫ t in x..1, f t) ∧
      mass 1 (1 + 1) ≤ 1 ∧ lhs 1 (1 + 1) f < rhs 1 1 1 f ^ (4 : ℝ) := by
  let f (t : ℝ) := 6 * t
  have hM : mass 1 (1 + 1) = 1 / 3 := by norm_num [mass]
  have hscale := scaling_integrals (T := 1) (α := 1) (β := 1) (c := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f, scaling_profile (by norm_num), ?_, hM.le.trans (by norm_num), ?_⟩
  · intro x hx
    apply integral_mono_on hx.2 (continuous_id.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    intro t ht
    change t ≤ (6 : ℝ) * t
    exact le_mul_of_one_le_left (hx.1.trans ht.1) (by norm_num)
  · change lhs 1 (1 + 1) (fun t => 6 * t) < rhs 1 1 1 (fun t => 6 * t) ^ (4 : ℝ)
    rw [hscale.1, hscale.2, hM, Real.rpow_one]
    norm_num [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

end SharpIntegral

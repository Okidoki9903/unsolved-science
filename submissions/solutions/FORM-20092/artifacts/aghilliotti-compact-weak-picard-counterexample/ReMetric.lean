import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace WeakPicard2D

open Filter Set Function
open scoped Topology

abbrev U := Icc (0 : ℝ) 1
abbrev Square := U × U

noncomputable def update (p : Square) : Square := by
  let x := (p.1 : ℝ)
  let y := (p.2 : ℝ)
  have hx : 0 ≤ x ∧ x ≤ 1 := p.1.property
  have hy : 0 ≤ y ∧ y ≤ 1 := p.2.property
  have hp : 0 < 1 + y := by linarith
  exact (⟨(x+y)/(1+y), div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).2 (by linarith)⟩,
    ⟨y/(1+y), div_nonneg hy.1 hp.le, (div_le_iff₀ hp).2 (by linarith)⟩)

private theorem update_formula (p : Square) :
    ((update p).1 : ℝ) = ((p.1 : ℝ) + (p.2 : ℝ)) / (1 + (p.2 : ℝ)) ∧
    ((update p).2 : ℝ) = (p.2 : ℝ) / (1 + (p.2 : ℝ)) :=
  ⟨rfl, rfl⟩

theorem update_continuous : Continuous update := by
  have hc₁ : Continuous (fun p : Square => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hc₂ : Continuous (fun p : Square => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hn (p : Square) : (1 : ℝ) + (p.2 : ℝ) ≠ 0 := by
    have := p.2.property.1
    linarith
  exact ((hc₁.add hc₂).div (continuous_const.add hc₂) hn).subtype_mk _ |>.prodMk
    ((hc₂.div (continuous_const.add hc₂) hn).subtype_mk _)

theorem iterate_formula (n : ℕ) (p : Square) :
    (((update^[n]) p).1 : ℝ) = ((p.1 : ℝ) + (n : ℝ) * (p.2 : ℝ)) /
      (1 + (n : ℝ) * (p.2 : ℝ)) ∧
    (((update^[n]) p).2 : ℝ) = (p.2 : ℝ) / (1 + (n : ℝ) * (p.2 : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    have h₁ := (update_formula ((update^[n]) p)).1
    have h₂ := (update_formula ((update^[n]) p)).2
    rw [ih.1, ih.2] at h₁
    rw [ih.2] at h₂
    rw [h₁, h₂]
    push_cast
    have hy : 0 ≤ (p.2 : ℝ) := p.2.property.1
    have hn : (0 : ℝ) ≤ n := by positivity
    have hd : 0 < 1 + (n : ℝ) * (p.2 : ℝ) := by positivity
    have hd₁ : 0 < 1 + ((n : ℝ) + 1) * (p.2 : ℝ) := by positivity
    have hd₂ : 0 < 1 + (p.2 : ℝ) / (1 + (n : ℝ) * (p.2 : ℝ)) := by positivity
    constructor <;> field_simp <;> ring

theorem fixed_iff (p : Square) : update p = p ↔ (p.2 : ℝ) = 0 := by
  constructor
  · intro h
    have hy : 0 ≤ (p.2 : ℝ) := p.2.property.1
    have he : (p.2 : ℝ) / (1 + (p.2 : ℝ)) = (p.2 : ℝ) := by
      simpa [← (update_formula p).2] using congrArg (fun z : Square => (z.2 : ℝ)) h
    rw [div_eq_iff (by linarith : 1 + (p.2 : ℝ) ≠ 0)] at he
    by_contra! hne
    have hpos := lt_of_le_of_ne hy (Ne.symm hne)
    nlinarith [mul_pos hpos hpos]
  · intro h
    apply Prod.ext <;> apply Subtype.ext
    · rw [(update_formula p).1, h]; simp
    · rw [(update_formula p).2, h]; simp

theorem intersection_is_fixed (p : Square) :
    (∀ n : ℕ, ∃ q : Square, (update^[n]) q = p) ↔ update p = p := by
  constructor
  · intro h
    apply (fixed_iff p).2
    by_contra! hnz
    have hpos : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.property.1 (Ne.symm hnz)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (p.2 : ℝ))
    have hlt := (div_lt_iff₀ hpos).1 hn
    obtain ⟨q, hq⟩ := h n
    rw [← hq, (iterate_formula n q).2, ← mul_div_assoc] at hlt
    have hden : 0 < 1 + (n : ℝ) * (q.2 : ℝ) := by
      have := q.2.property.1
      positivity
    linarith [(lt_div_iff₀ hden).1 hlt]
  · intro h n
    exact ⟨p, iterate_fixed h n⟩

noncomputable def origin : Square := (⟨0, by simp⟩, ⟨0, by simp⟩)
noncomputable def midpoint : Square := (⟨1/2, by norm_num⟩, ⟨0, by simp⟩)

noncomputable def probe (n : ℕ) : Square :=
  (⟨0, by simp⟩, ⟨1/(1+(n : ℝ)), by constructor; positivity; exact (div_le_iff₀ (by positivity)).2 (by simp)⟩)

private theorem probe_tends : Tendsto probe atTop (𝓝 origin) := by
  apply Tendsto.prodMk_nhds
  · exact tendsto_const_nhds
  · apply tendsto_subtype_rng.mpr
    simpa [probe, origin, add_comm] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1 : ℝ) / (↑n + 1)) atTop (𝓝 0))

private noncomputable def probeImage (n : ℕ) : Square := (update^[n+1]) (probe n)

private theorem image_coordinates (n : ℕ) :
    ((probeImage n).1 : ℝ) = 1/2 ∧ ((probeImage n).2 : ℝ) = (1 / (1 + (n : ℝ))) / 2 := by
  rcases iterate_formula (n+1) (probe n) with ⟨h₁, h₂⟩
  have hd : (1 : ℝ) + ↑n ≠ 0 := by positivity
  change ((probeImage n).1 : ℝ) = (0 + ((n + 1 : ℕ) : ℝ) * (1 / (1 + ↑n))) /
    (1 + ((n + 1 : ℕ) : ℝ) * (1 / (1 + ↑n))) at h₁
  change ((probeImage n).2 : ℝ) = (1 / (1 + ↑n)) /
    (1 + ((n + 1 : ℕ) : ℝ) * (1 / (1 + ↑n))) at h₂
  push_cast at h₁ h₂
  rw [show ((n : ℝ) + 1) * (1 / (1 + ↑n)) = 1 by
    field_simp; ring] at h₁ h₂
  norm_num at h₁ h₂
  exact ⟨h₁, by simpa only [one_div] using h₂⟩

private theorem probeImage_tends : Tendsto probeImage atTop (𝓝 midpoint) := by
  apply Tendsto.prodMk_nhds
  · apply tendsto_subtype_rng.mpr
    have hfun : (fun n => ((probeImage n).1 : ℝ)) = fun _ : ℕ => 1/2 := funext fun n =>
      (image_coordinates n).1
    change Tendsto (fun n => ((probeImage n).1 : ℝ)) atTop (𝓝 (1/2 : ℝ))
    rw [hfun]
    exact tendsto_const_nhds
  · apply tendsto_subtype_rng.mpr
    have hfun : (fun n => ((probeImage n).2 : ℝ)) = fun n : ℕ => (1 / (1 + (n : ℝ))) / 2 :=
      funext fun n => (image_coordinates n).2
    change Tendsto (fun n => ((probeImage n).2 : ℝ)) atTop (𝓝 (0 : ℝ))
    rw [hfun]
    simpa [add_comm] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1 : ℝ) / (↑n + 1)) atTop
        (𝓝 0)).div_const 2)

private def sameLimits (ρ : Square → Square → ℝ) : Prop :=
  ∀ (u : ℕ → Square) (p : Square),
    Tendsto u atTop (𝓝 p) ↔ Tendsto (fun n => ρ (u n) p) atTop (𝓝 0)

private theorem no_equivalent_scalar_decay (ρ : Square → Square → ℝ)
    (hnonneg : ∀ x y, 0 ≤ ρ x y)
    (hself : ∀ x, ρ x x = 0)
    (hsymm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (heq : sameLimits ρ)
    (a : ℝ) (ha : a < 1)
    (hstep : ∀ x, ρ (update (update x)) (update x) ≤ a * ρ (update x) x) : False := by
  have hbound (x : Square) (k : ℕ) :
      (1-a) * ρ ((update^[k]) x) x + ρ ((update^[k+1]) x) ((update^[k]) x) ≤ ρ (update x) x := by
    induction k with
    | zero => simp [hself]
    | succ k ih =>
      have ht := htri ((update^[k+1]) x) ((update^[k]) x) x
      have hh := hstep ((update^[k]) x)
      rw [← iterate_succ_apply' update k, ← iterate_succ_apply' update (k+1)] at hh
      have hmul := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha.le)
      linarith only [hmul, hh, ih]
  have htotal (x : Square) (k : ℕ) :
      ρ ((update^[k]) x) x ≤ ρ (update x) x / (1-a) := by
    apply (le_div_iff₀ (sub_pos.mpr ha)).2
    linarith [hbound x k, hnonneg ((update^[k+1]) x) ((update^[k]) x)]
  have hp := (heq _ _).mp probe_tends
  have hz : update origin = origin := (fixed_iff origin).2 rfl
  have ht : Tendsto (fun n => update (probe n)) atTop (𝓝 origin) := by
    have hc : ContinuousAt update origin := update_continuous.continuousAt
    have h := hc.tendsto.comp probe_tends
    change Tendsto (fun n => update (probe n)) atTop (𝓝 (update origin)) at h
    simpa only [hz] using h
  have htp := (heq _ _).mp ht
  have habs : Tendsto (fun n => (ρ (update (probe n)) origin + ρ (probe n) origin) / (1-a) +
      ρ (probe n) origin) atTop (𝓝 0) := by
    simpa using (((htp.add hp).div_const (1-a)).add hp)
  have himage : Tendsto (fun n => ρ (probeImage n) origin) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => hnonneg _ _) _ habs
    intro n
    apply (htri _ (probe n) origin).trans
    apply add_le_add_left _ _
    apply (htotal (probe n) (n+1)).trans
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr ha.le)
    rw [hsymm (probe n) origin]
    exact htri _ origin _
  have hl := (heq _ _).mpr himage
  have he := tendsto_nhds_unique hl probeImage_tends
  have hcoord := congrArg (fun p : Square => (p.1 : ℝ)) he
  norm_num [origin, midpoint] at hcoord

abbrev givenTopology : TopologicalSpace Square := inferInstance

/-- No scalar metric with the original topology can have power-decaying linear step control. -/
theorem no_remetrization (M : MetricSpace Square)
    (htop : M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = givenTopology)
    (S : ℝ →ₗ[ℝ] ℝ) (_hpositive : ∀ x : ℝ, 0 ≤ x → 0 ≤ S x)
    (hdecay : Tendsto (fun n : ℕ => (S^[n]) 1) atTop (𝓝 0))
    (hstep : ∀ p, M.dist (update (update p)) (update p) ≤ S (M.dist (update p) p)) : False := by
  let a := S 1
  have hS (x : ℝ) : S x = x * a := by
    simpa [a, smul_eq_mul] using S.map_smul x (1 : ℝ)
  have hpower (n : ℕ) : (S^[n]) 1 = a^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', hS, ih, pow_succ]
  have ha : a < 1 := by
    by_contra! hh
    have hlim : Tendsto (fun n : ℕ => a^n) atTop (𝓝 0) := by
      simpa only [hpower] using hdecay
    have hnot : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim (fun n => one_le_pow₀ hh)
    norm_num at hnot
  have hlim : sameLimits M.dist := by
    intro u p
    have h := @tendsto_iff_dist_tendsto_zero Square ℕ M.toPseudoMetricSpace u atTop p
    rw [htop] at h
    exact h
  have hd : ∀ p, M.dist (update (update p)) (update p) ≤ a * M.dist (update p) p := by
    intro p
    simpa only [hS, mul_comm (M.dist (update p) p)] using hstep p
  exact no_equivalent_scalar_decay M.dist (fun x y => @dist_nonneg _ M.toPseudoMetricSpace x y)
    (@dist_self _ M.toPseudoMetricSpace) (@dist_comm _ M.toPseudoMetricSpace)
    (@dist_triangle _ M.toPseudoMetricSpace) hlim a ha hd

theorem square_is_compact : IsCompact (Set.univ : Set Square) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_univ

/-- An explicit compact scalar-cone counterexample to Question 2D. -/
theorem counterexample :
    IsCompact (Set.univ : Set Square) ∧ Continuous update ∧
    (∀ p : Square, (∀ n : ℕ, ∃ q : Square, (update^[n]) q = p) ↔ update p = p) ∧
    ¬ (∃ M : MetricSpace Square, M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = givenTopology ∧
      ∃ S : ℝ →ₗ[ℝ] ℝ, (∀ x : ℝ, 0 ≤ x → 0 ≤ S x) ∧
      Tendsto (fun n : ℕ => (S^[n]) 1) atTop (𝓝 0) ∧
      (∀ p, M.dist (update (update p)) (update p) ≤ S (M.dist (update p) p))) := by
  refine ⟨square_is_compact, update_continuous, intersection_is_fixed, ?_⟩
  rintro ⟨M, hM, S, hS, hdecay, hstep⟩
  exact no_remetrization M hM S hS hdecay hstep

end WeakPicard2D

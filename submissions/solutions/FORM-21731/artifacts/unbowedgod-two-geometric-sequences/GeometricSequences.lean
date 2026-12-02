import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Two geometric sequences in one group topology

Source: N. Murase and H. Ohta, *Group topologies on the complex numbers which make certain geometric
sequences converge*, RIMS Kokyuroku 1107 (1999), 4-9, Remark 2.

* `remark2_answer`: the answer to the general question of Remark 2 is negative.
* `residual_bad_complex`, `residual_bad_real`: for every `z₁` with `|z₁| > 1` the set of `z₂` for
  which no Hausdorff group topology coarser than the usual one works is comeager in `|z₂| > 1`.
* `hattori_two_three`: Hattori's question for `2 ^ n` and `3 ^ n` on the real line has a positive
  answer, conditional on the published finiteness theorem for `S`-unit equations
  (`SUnitEquationTheorem`, not in Mathlib, an explicit hypothesis here).
* `joint_of_common_factor`, `joint_two_four`: unconditional positive examples, which show that the
  property in question is satisfiable.
-/

open Filter Topology Set

namespace GeometricSequences

/-- The usual (norm) topology of `E`, named so that it can never be confused with another topology
in scope. -/
abbrev usual (E : Type) [NormedField E] : TopologicalSpace E :=
  UniformSpace.toTopologicalSpace

/-- Reading check: `usual E ≤ τ` says exactly that every `τ`-open set is open for the norm. -/
theorem usual_le_iff {E : Type} [NormedField E] (τ : TopologicalSpace E) :
    usual E ≤ τ ↔ ∀ U : Set E, @IsOpen E τ U →
      ∀ x ∈ U, ∃ ε > 0, ∀ y : E, ‖y - x‖ < ε → y ∈ U := by
  rw [TopologicalSpace.le_def]
  refine forall_congr' fun U => imp_congr_right fun _ => ?_
  refine (Metric.isOpen_iff (α := E)).trans ?_
  simp only [subset_def, Metric.mem_ball, dist_eq_norm]

/-- `τ` is a group topology on `(E, +)` that is coarser than the usual topology of `E` and in
which both `z₁ ^ n` and `z₂ ^ n` converge to `0`. -/
structure IsJoint {E : Type} [NormedField E] (z₁ z₂ : E) (τ : TopologicalSpace E) : Prop where
  group : @IsTopologicalAddGroup E τ _
  coarser : usual E ≤ τ
  tendsto₁ : Tendsto (fun n : ℕ => z₁ ^ n) atTop (@nhds E τ 0)
  tendsto₂ : Tendsto (fun n : ℕ => z₂ ^ n) atTop (@nhds E τ 0)

/-- The property asked for in Remark 2 of Murase and Ohta. -/
def Joint {E : Type} [NormedField E] (z₁ z₂ : E) : Prop :=
  ∃ τ : TopologicalSpace E, @TopologicalSpace.MetrizableSpace E τ ∧ IsJoint z₁ z₂ τ

/-- A strong negation of `Joint`: not even a Hausdorff group topology works. -/
def Bad {E : Type} [NormedField E] (z₁ z₂ : E) : Prop :=
  ¬ ∃ τ : TopologicalSpace E, @T2Space E τ ∧ IsJoint z₁ z₂ τ

theorem Bad.not_joint {E : Type} [NormedField E] {z₁ z₂ : E} (h : Bad z₁ z₂) : ¬ Joint z₁ z₂ := by
  rintro ⟨τ, hm, hj⟩
  exact h ⟨τ, @TopologicalSpace.t2Space_of_metrizableSpace E τ hm, hj⟩

/-- If `z₂ ^ l n - z₁ ^ k n → 1` along exponents tending to infinity, no topology works. -/
theorem bad_of_tendsto {E : Type} [NormedField E] {z₁ z₂ : E} (k l : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) (hl : Tendsto l atTop atTop)
    (h : Tendsto (fun n => z₂ ^ l n - z₁ ^ k n) atTop (𝓝 1)) : Bad z₁ z₂ := by
  rintro ⟨τ, ht, hg, hc, h1, h2⟩
  have h' : Tendsto (fun n => z₂ ^ l n - z₁ ^ k n) atTop (@nhds E τ 1) :=
    h.mono_right (nhds_mono hc)
  have h0 : Tendsto (fun n => z₂ ^ l n - z₁ ^ k n) atTop (@nhds E τ (0 - 0)) :=
    @Filter.Tendsto.sub E ℕ τ _ _ _ _ _ _ _ (h2.comp hl) (h1.comp hk)
  rw [sub_zero] at h0
  exact one_ne_zero (@tendsto_nhds_unique E ℕ τ ht _ _ _ _ _ h' h0)

/-- Choice of the exponent: for every `l` some `k ≥ N` makes `(z₁ ^ k + 1) / w ^ l` bounded and
bounded away from `0`, uniformly in `l`. -/
theorem exists_exponent {E : Type} [NormedField E] {z₁ w : E} (h₁ : 1 < ‖z₁‖) (hw : 1 ≤ ‖w‖)
    (N : ℕ) : ∃ a b : ℝ, 0 < a ∧ ∀ l : ℕ, ∃ k, N ≤ k ∧
      a ≤ ‖(z₁ ^ k + 1) / w ^ l‖ ∧ ‖(z₁ ^ k + 1) / w ^ l‖ ≤ b := by
  refine ⟨1 - 1 / ‖z₁‖, ‖z₁‖ ^ (N + 1) + 1, ?_, fun l => ?_⟩
  · have : 1 / ‖z₁‖ < 1 := by rw [div_lt_one (by linarith)]; exact h₁
    linarith
  · have hx : 1 ≤ ‖w‖ ^ l := one_le_pow₀ hw
    obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hx h₁
    have hN : 1 ≤ ‖z₁‖ ^ N := one_le_pow₀ h₁.le
    have hzpos : 0 < ‖z₁‖ := by linarith
    have hxpos : 0 < ‖w‖ ^ l := by linarith
    have hk : ‖z₁‖ ^ (m + 1 + N) = ‖z₁‖ ^ (m + 1) * ‖z₁‖ ^ N := pow_add _ _ _
    have hlow : ‖w‖ ^ l ≤ ‖z₁‖ ^ (m + 1 + N) := by
      rw [hk]; nlinarith
    have hup : ‖z₁‖ ^ (m + 1 + N) ≤ ‖w‖ ^ l * ‖z₁‖ ^ (N + 1) := by
      have : ‖z₁‖ ^ (m + 1 + N) = ‖z₁‖ ^ m * ‖z₁‖ ^ (N + 1) := by rw [← pow_add]; congr 1; omega
      rw [this]
      exact mul_le_mul_of_nonneg_right hm1 (by positivity)
    have hone : ‖z₁‖ ≤ ‖z₁‖ ^ (m + 1 + N) := by
      calc ‖z₁‖ = ‖z₁‖ ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h₁.le (by omega)
    refine ⟨m + 1 + N, by omega, ?_, ?_⟩
    · rw [norm_div, norm_pow, le_div_iff₀ hxpos]
      have h3 : ‖z₁‖ ^ (m + 1 + N) - 1 ≤ ‖z₁ ^ (m + 1 + N) + 1‖ := by
        have := norm_sub_norm_le (z₁ ^ (m + 1 + N)) (-1)
        rw [norm_pow, norm_neg, norm_one, sub_neg_eq_add] at this
        exact this
      have h4 : 1 ≤ 1 / ‖z₁‖ * ‖z₁‖ ^ (m + 1 + N) := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]; linarith
      have h5 : 0 ≤ 1 - 1 / ‖z₁‖ := by
        have : 1 / ‖z₁‖ ≤ 1 := by rw [div_le_one hzpos]; exact h₁.le
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hlow h5]
    · rw [norm_div, norm_pow, div_le_iff₀ hxpos]
      have h3 : ‖z₁ ^ (m + 1 + N) + 1‖ ≤ ‖z₁‖ ^ (m + 1 + N) + 1 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow, norm_one]
      nlinarith

/-- Baire step: if solutions of `z ^ l = z₁ ^ k + 1` with large exponents are dense outside the
open unit disc, then almost every `z` (in the sense of category) is bad. -/
theorem residual_bad_of_dense {E : Type} [NormedField E] [CompleteSpace E] {z₁ : E}
    (hd : ∀ w : E, 1 ≤ ‖w‖ → ∀ ε > 0, ∀ N : ℕ, ∃ z : E, ∃ k l : ℕ,
      N ≤ k ∧ N ≤ l ∧ ‖z - w‖ < ε ∧ z ^ l = z₁ ^ k + 1) :
    ∀ᶠ z in residual E, 1 < ‖z‖ → Bad z₁ z := by
  let U : ℕ → Set E := fun N => {z : E | ‖z‖ < 1} ∪
    ⋃ k : ℕ, ⋃ l : ℕ, {z : E | N ≤ k ∧ N ≤ l ∧ ‖z ^ l - z₁ ^ k - 1‖ < 1 / ((N : ℝ) + 1)}
  have hopen : ∀ N, IsOpen (U N) := by
    intro N
    refine (isOpen_lt continuous_norm continuous_const).union
      (isOpen_iUnion fun k => isOpen_iUnion fun l => ?_)
    by_cases hkl : N ≤ k ∧ N ≤ l
    · have : {z : E | N ≤ k ∧ N ≤ l ∧ ‖z ^ l - z₁ ^ k - 1‖ < 1 / ((N : ℝ) + 1)} =
          {z : E | ‖z ^ l - z₁ ^ k - 1‖ < 1 / ((N : ℝ) + 1)} := by
        ext z; simp [hkl.1, hkl.2]
      rw [this]
      exact isOpen_lt (by fun_prop) continuous_const
    · have : {z : E | N ≤ k ∧ N ≤ l ∧ ‖z ^ l - z₁ ^ k - 1‖ < 1 / ((N : ℝ) + 1)} = ∅ := by
        ext z
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hkl ⟨h.1, h.2.1⟩
      rw [this]; exact isOpen_empty
  have hdense : ∀ N, Dense (U N) := by
    intro N
    rw [Metric.dense_iff]
    intro w r hr
    by_cases hw : ‖w‖ < 1
    · exact ⟨w, Metric.mem_ball_self hr, Or.inl hw⟩
    · obtain ⟨z, k, l, hk, hl, hz, he⟩ := hd w (not_lt.1 hw) r hr N
      refine ⟨z, by rwa [Metric.mem_ball, dist_eq_norm], Or.inr ?_⟩
      refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨l, hk, hl, ?_⟩⟩
      rw [he]
      have : z₁ ^ k + 1 - z₁ ^ k - 1 = 0 := by ring
      rw [this, norm_zero]; positivity
  have hres : ∀ᶠ z in residual E, ∀ N, z ∈ U N :=
    eventually_countable_forall.2 fun N => residual_of_dense_open (hopen N) (hdense N)
  refine hres.mono fun z hz h1 => ?_
  have hex : ∀ N : ℕ, ∃ p : ℕ × ℕ, N ≤ p.1 ∧ N ≤ p.2 ∧
      ‖z ^ p.2 - z₁ ^ p.1 - 1‖ < 1 / ((N : ℝ) + 1) := by
    intro N
    rcases hz N with h | h
    · exact absurd h (not_lt.2 h1.le)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      obtain ⟨l, hl⟩ := mem_iUnion.1 hk
      exact ⟨(k, l), hl⟩
  choose p hp1 hp2 hp3 using hex
  refine bad_of_tendsto (fun n => (p n).1) (fun n => (p n).2)
    (tendsto_atTop_mono hp1 tendsto_id) (tendsto_atTop_mono hp2 tendsto_id) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hp3 n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Density step over `ℂ`: `z = w * exp (log u / l)` with `u = (z₁ ^ k + 1) / w ^ l`. -/
theorem dense_complex {z₁ : ℂ} (h₁ : 1 < ‖z₁‖) (w : ℂ) (hw : 1 ≤ ‖w‖) (ε : ℝ) (hε : 0 < ε)
    (N : ℕ) : ∃ z : ℂ, ∃ k l : ℕ, N ≤ k ∧ N ≤ l ∧ ‖z - w‖ < ε ∧ z ^ l = z₁ ^ k + 1 := by
  obtain ⟨a, b, ha, hab⟩ := exists_exponent h₁ hw N
  choose k hk hka hkb using hab
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  let u : ℕ → ℂ := fun l => (z₁ ^ k l + 1) / w ^ l
  have hu0 : ∀ l, u l ≠ 0 := fun l => norm_pos_iff.1 (ha.trans_le (hka l))
  have hlog : ∀ l, ‖Complex.log (u l)‖ ≤ max (Real.log b) (-Real.log a) + Real.pi := by
    intro l
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re, Complex.log_im]
    refine add_le_add (abs_le.2 ⟨?_, ?_⟩) (Complex.abs_arg_le_pi _)
    · have := Real.log_le_log ha (hka l)
      have h2 := le_max_right (Real.log b) (-Real.log a)
      linarith
    · exact (Real.log_le_log (norm_pos_iff.2 (hu0 l)) (hkb l)).trans (le_max_left _ _)
  have hx : Tendsto (fun l : ℕ => Complex.log (u l) / (l : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (max (Real.log b) (-Real.log a) + Real.pi))
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hlog l) (Nat.cast_nonneg l)
  have hz : Tendsto (fun l : ℕ => w * Complex.exp (Complex.log (u l) / (l : ℂ))) atTop (𝓝 w) := by
    have := (Complex.continuous_exp.tendsto 0).comp hx
    simpa using this.const_mul w
  have hev := (Metric.tendsto_nhds.1 hz ε hε).and (eventually_ge_atTop (N + 1))
  obtain ⟨l, hl1, hl2⟩ := hev.exists
  refine ⟨_, k l, l, hk l, by omega, by rwa [dist_eq_norm] at hl1, ?_⟩
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hl0, Complex.exp_log (hu0 l)]
  exact mul_div_cancel₀ _ (pow_ne_zero _ hw0)

/-- Density step over `ℝ`, with even exponents. -/
theorem dense_real {r : ℝ} (h₁ : 1 < ‖r‖) (w : ℝ) (hw : 1 ≤ ‖w‖) (ε : ℝ) (hε : 0 < ε)
    (N : ℕ) : ∃ z : ℝ, ∃ k l : ℕ, N ≤ k ∧ N ≤ l ∧ ‖z - w‖ < ε ∧ z ^ l = r ^ k + 1 := by
  have h₁' : 1 < ‖r ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ h₁ two_ne_zero
  have hw' : 1 ≤ ‖w ^ 2‖ := by rw [norm_pow]; exact one_le_pow₀ hw
  obtain ⟨a, b, ha, hab⟩ := exists_exponent h₁' hw' N
  choose k hk hka hkb using hab
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  let u : ℕ → ℝ := fun l => ((r ^ 2) ^ k l + 1) / (w ^ 2) ^ l
  have hu0 : ∀ l, 0 < u l := fun l => by positivity
  have hun : ∀ l, ‖u l‖ = u l := fun l => Real.norm_of_nonneg (hu0 l).le
  have hlog : ∀ l, ‖Real.log (u l)‖ ≤ max (Real.log b) (-Real.log a) := by
    intro l
    refine abs_le.2 ⟨?_, ?_⟩
    · have := Real.log_le_log ha ((hka l).trans_eq (hun l))
      have h2 := le_max_right (Real.log b) (-Real.log a)
      linarith
    · exact (Real.log_le_log (hu0 l) ((hun l).symm.trans_le (hkb l))).trans (le_max_left _ _)
  have hx : Tendsto (fun l : ℕ => Real.log (u l) / (l : ℝ) / 2) atTop (𝓝 0) := by
    have : Tendsto (fun l : ℕ => Real.log (u l) / (l : ℝ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_)
        (tendsto_const_div_atTop_nhds_zero_nat (max (Real.log b) (-Real.log a)))
      rw [norm_div, Real.norm_natCast]
      exact div_le_div_of_nonneg_right (hlog l) (Nat.cast_nonneg l)
    simpa using this.div_const 2
  have hz : Tendsto (fun l : ℕ => w * Real.exp (Real.log (u l) / (l : ℝ) / 2)) atTop (𝓝 w) := by
    have := (Real.continuous_exp.tendsto 0).comp hx
    simpa using this.const_mul w
  have hev := (Metric.tendsto_nhds.1 hz ε hε).and (eventually_ge_atTop (N + 1))
  obtain ⟨l, hl1, hl2⟩ := hev.exists
  refine ⟨_, 2 * k l, 2 * l, by have := hk l; omega, by omega, by rwa [dist_eq_norm] at hl1, ?_⟩
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  have he : ((2 * l : ℕ) : ℝ) * (Real.log (u l) / (l : ℝ) / 2) = Real.log (u l) := by
    push_cast; field_simp
  rw [mul_pow, ← Real.exp_nat_mul, he, Real.exp_log (hu0 l), pow_mul, pow_mul]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hw0))

/-- For every `z₁` with `|z₁| > 1`, the set of bad partners is comeager outside the unit disc. -/
theorem residual_bad_complex {z₁ : ℂ} (h₁ : 1 < ‖z₁‖) :
    ∀ᶠ z₂ in residual ℂ, 1 < ‖z₂‖ → Bad z₁ z₂ :=
  residual_bad_of_dense (dense_complex h₁)

/-- The same over `ℝ`. -/
theorem residual_bad_real {r₁ : ℝ} (h₁ : 1 < ‖r₁‖) :
    ∀ᶠ r₂ in residual ℝ, 1 < ‖r₂‖ → Bad r₁ r₂ :=
  residual_bad_of_dense (dense_real h₁)

/-- Bad partners, different from `z₁`, exist arbitrarily close to every `w` with `‖w‖ > 1`. -/
theorem exists_bad_near {E : Type} [NontriviallyNormedField E] [CompleteSpace E] {z₁ : E}
    (h : ∀ᶠ z₂ in residual E, 1 < ‖z₂‖ → Bad z₁ z₂) (w : E) (hw : 1 < ‖w‖) (ε : ℝ) (hε : 0 < ε) :
    ∃ z₂ : E, ‖z₂ - w‖ < ε ∧ 1 < ‖z₂‖ ∧ z₁ ≠ z₂ ∧ Bad z₁ z₂ := by
  have hne : ({z₁}ᶜ : Set E) ∈ residual E :=
    residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton z₁)
  have hd := dense_of_mem_residual (Filter.inter_mem h hne)
  have hopen : IsOpen (Metric.ball w ε ∩ {z : E | 1 < ‖z‖}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  obtain ⟨z, ⟨hz1, hz2⟩, hz3, hz4⟩ :=
    hd.inter_open_nonempty _ hopen ⟨w, Metric.mem_ball_self hε, hw⟩
  exact ⟨z, by rwa [Metric.mem_ball, dist_eq_norm] at hz1, hz2, fun he => hz4 he.symm, hz3 hz2⟩

/-- Negative answer to the general question in Remark 2: it is not true that for every two complex
numbers `z₁ ≠ z₂` of modulus greater than one there is a metrizable group topology on `(ℂ, +)`,
coarser than the Euclidean one, in which both sequences of powers converge to `0`. -/
theorem remark2_answer :
    ¬ ∀ z₁ z₂ : ℂ, 1 < ‖z₁‖ → 1 < ‖z₂‖ → z₁ ≠ z₂ → Joint z₁ z₂ := by
  intro h
  have h2 : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
  obtain ⟨z, -, hz, hne, hb⟩ := exists_bad_near (residual_bad_complex h2) 2 h2 1 one_pos
  exact hb.not_joint (h 2 z h2 hz hne)

/-! ### Positive part -/

theorem metrizable_of_nhds {G : Type} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [(𝓝 (0 : G)).IsCountablyGenerated] :
    TopologicalSpace.MetrizableSpace G := by
  let _ : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  have : (uniformity G).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact UniformSpace.metrizableSpace

/-- The standard construction (Lemma 1 of Murase and Ohta): symmetric sets `I k` containing `0` with
`I (k + 1) + I (k + 1) ⊆ I k` whose nonzero elements escape to infinity give a metrizable group
topology coarser than the usual one, in which every sequence eventually inside each `I k` tends
to `0`. -/
theorem exists_topology {E : Type} [NormedField E] (I : ℕ → Set E)
    (h0 : ∀ k, (0 : E) ∈ I k) (hneg : ∀ k, ∀ x ∈ I k, -x ∈ I k)
    (hadd : ∀ k, ∀ x ∈ I (k + 1), ∀ y ∈ I (k + 1), x + y ∈ I k)
    (hsep : ∀ R : ℝ, ∃ k, ∀ x ∈ I k, x ≠ 0 → R ≤ ‖x‖) :
    ∃ τ : TopologicalSpace E, @TopologicalSpace.MetrizableSpace E τ ∧
      @IsTopologicalAddGroup E τ _ ∧ usual E ≤ τ ∧
      ∀ s : ℕ → E, (∀ k, ∀ᶠ n in atTop, s n ∈ I k) → Tendsto s atTop (@nhds E τ 0) := by
  have hanti : ∀ k m, k ≤ m → I m ⊆ I k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact subset_rfl
    | succ m _ ih => exact fun x hx => ih (by simpa using hadd m x hx 0 (h0 _))
  let U : ℕ → Set E := fun k => {x | ∃ w ∈ I k, ‖x - w‖ < (1 / 2 : ℝ) ^ k}
  have hU : ∀ k m, k ≤ m → U m ⊆ U k := by
    rintro k m hkm x ⟨w, hw, hx⟩
    exact ⟨w, hanti k m hkm hw,
      hx.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm)⟩
  have hU0 : ∀ k, (0 : E) ∈ U k := fun k => ⟨0, h0 k, by simp⟩
  let B : AddGroupFilterBasis E := addGroupFilterBasisOfComm (Set.range U) (Set.range_nonempty U)
    (by
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      exact ⟨U (max i j), ⟨_, rfl⟩,
        subset_inter (hU _ _ (le_max_left _ _)) (hU _ _ (le_max_right _ _))⟩)
    (by rintro _ ⟨k, rfl⟩; exact hU0 k)
    (by
      rintro _ ⟨k, rfl⟩
      refine ⟨U (k + 1), ⟨_, rfl⟩, ?_⟩
      rintro _ ⟨x, ⟨w, hw, hx⟩, y, ⟨v, hv, hy⟩, rfl⟩
      refine ⟨w + v, hadd k w hw v hv, ?_⟩
      calc ‖x + y - (w + v)‖ = ‖(x - w) + (y - v)‖ := by congr 1; ring
        _ ≤ ‖x - w‖ + ‖y - v‖ := norm_add_le _ _
        _ < (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) := add_lt_add hx hy
        _ = (1 / 2 : ℝ) ^ k := by rw [pow_succ]; ring)
    (by
      rintro _ ⟨k, rfl⟩
      refine ⟨U k, ⟨_, rfl⟩, ?_⟩
      rintro x ⟨w, hw, hx⟩
      refine ⟨-w, hneg k w hw, ?_⟩
      have : -x - -w = -(x - w) := by ring
      rw [this, norm_neg]
      exact hx)
  have hmem : ∀ V : Set E, V ∈ B ↔ ∃ k, U k = V := fun V => Iff.rfl
  have hb : @HasBasis E ℕ (@nhds E B.topology 0) (fun _ => True) U := by
    constructor
    intro t
    rw [B.nhds_zero_hasBasis.mem_iff]
    constructor
    · rintro ⟨V, hV, hVt⟩
      obtain ⟨k, rfl⟩ := (hmem V).1 hV
      exact ⟨k, trivial, hVt⟩
    · rintro ⟨k, -, hk⟩
      exact ⟨U k, (hmem _).2 ⟨k, rfl⟩, hk⟩
  have hgrp : @IsTopologicalAddGroup E B.topology _ := B.isTopologicalAddGroup
  have hT2 : @T2Space E B.topology := by
    refine @IsTopologicalAddGroup.t2Space_of_zero_sep E B.topology _ hgrp fun x hx => ?_
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    obtain ⟨k₀, hk₀⟩ := hsep (‖x‖ + 1)
    obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one hxpos (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨U (max k₀ k₁), hb.mem_of_mem trivial, ?_⟩
    rintro ⟨w, hw, hxw⟩
    have h1 : (1 / 2 : ℝ) ^ max k₀ k₁ ≤ (1 / 2 : ℝ) ^ k₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    by_cases hw0 : w = 0
    · rw [hw0, sub_zero] at hxw
      linarith
    · have h2 := hk₀ w (hanti _ _ (le_max_left _ _) hw) hw0
      have h3 : ‖w‖ - ‖x‖ ≤ ‖x - w‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le w x
      have h4 : (1 / 2 : ℝ) ^ max k₀ k₁ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
  have hcg : (@nhds E B.topology 0).IsCountablyGenerated := hb.isCountablyGenerated
  refine ⟨B.topology, @metrizable_of_nhds E _ B.topology hgrp hT2 hcg, hgrp, ?_, ?_⟩
  · refine le_of_nhds_le_nhds fun x => ?_
    refine (B.nhds_hasBasis x).ge_iff.2 ?_
    intro V hV
    obtain ⟨k, rfl⟩ := (hmem V).1 hV
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < (1 / 2) ^ k)) ?_
    intro y hy
    refine ⟨y - x, ⟨0, h0 k, ?_⟩, by simp⟩
    rw [sub_zero, ← dist_eq_norm]
    exact hy
  · intro s hs
    refine hb.tendsto_right_iff.2 fun k _ => ?_
    exact (hs k).mono fun n hn => ⟨s n, hn, by simp⟩

theorem norm_int {K : Type} [RCLike K] (z : ℤ) : ‖(z : K)‖ = |(z : ℝ)| := by
  rw [← RCLike.ofReal_intCast (K := K), RCLike.norm_ofReal]

/-- Unconditional positive case: integers with a common factor of absolute value at least two.
In particular `Joint` is satisfiable. -/
theorem joint_of_common_factor {K : Type} [RCLike K] {a b d : ℤ} (hd : 2 ≤ d) (ha : d ∣ a)
    (hb : d ∣ b) : Joint (a : K) (b : K) := by
  let I : ℕ → Set K := fun k => {x | ∃ m : ℤ, ((d ^ k * m : ℤ) : K) = x}
  obtain ⟨τ, hm, hg, hc, hs⟩ := exists_topology I (fun k => ⟨0, by simp⟩)
    (by rintro k _ ⟨m, rfl⟩; exact ⟨-m, by push_cast; ring⟩)
    (by rintro k _ ⟨m, rfl⟩ _ ⟨m', rfl⟩; exact ⟨d * (m + m'), by push_cast; ring⟩)
    (by
      intro R
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (by exact_mod_cast hd : (1 : ℝ) < d)
      refine ⟨k, ?_⟩
      rintro _ ⟨m, rfl⟩ hne
      have hm0 : m ≠ 0 := by rintro rfl; simp at hne
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have h2 : (0 : ℝ) < (d : ℝ) ^ k := by
        have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        positivity
      rw [norm_int]
      push_cast
      rw [abs_mul, abs_of_pos h2]
      nlinarith)
  have key : ∀ c : ℤ, d ∣ c → Tendsto (fun n : ℕ => (c : K) ^ n) atTop (@nhds K τ 0) := by
    rintro c ⟨e, rfl⟩
    refine hs _ fun k => (eventually_ge_atTop k).mono fun n hn => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨d ^ j * e ^ (k + j), by push_cast; ring⟩
  exact ⟨τ, hm, hg, hc, key a ha, key b hb⟩

/-- `x` is an `S`-unit: a nonzero rational number whose numerator and denominator are divisible
only by primes of `S`. -/
def IsSUnit (S : Finset ℕ) (x : ℚ) : Prop :=
  x ≠ 0 ∧ ∀ p : ℕ, p.Prime → (p ∣ x.num.natAbs ∨ p ∣ x.den) → p ∈ S

/-- The finiteness theorem for `S`-unit equations over `ℚ` (Evertse 1984, van der Poorten and
Schlickewei; Evertse and Győry 2015, Corollary 6.1.2): for `M ≠ 0` the equation
`x₁ + ⋯ + xₙ = M` has finitely many solutions in `S`-units without vanishing subsums. It is a
published theorem that is not in Mathlib, and it is used below only as an explicit hypothesis. -/
def SUnitEquationTheorem : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ (n : ℕ) (M : ℚ), M ≠ 0 →
    {x : Fin n → ℚ | (∀ i, IsSUnit S (x i)) ∧
      (∀ T : Finset (Fin n), T.Nonempty → ∑ i ∈ T, x i ≠ 0) ∧ ∑ i, x i = M}.Finite

/-- The integers `± a ^ n` and `± b ^ n`. -/
def IsTerm (a b y : ℤ) : Prop :=
  ∃ n : ℕ, y = a ^ n ∨ y = -a ^ n ∨ y = b ^ n ∨ y = -b ^ n

theorem IsTerm.neg {a b y : ℤ} (h : IsTerm a b y) : IsTerm a b (-y) := by
  obtain ⟨n, rfl | rfl | rfl | rfl⟩ := h
  · exact ⟨n, Or.inr (Or.inl rfl)⟩
  · exact ⟨n, Or.inl (neg_neg _)⟩
  · exact ⟨n, Or.inr (Or.inr (Or.inr rfl))⟩
  · exact ⟨n, Or.inr (Or.inr (Or.inl (neg_neg _)))⟩

theorem IsTerm.isSUnit {a b y : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (h : IsTerm a b y) :
    IsSUnit (a.natAbs.primeFactors ∪ b.natAbs.primeFactors) (y : ℚ) := by
  have key : ∀ n : ℕ, (y.natAbs = a.natAbs ^ n ∨ y.natAbs = b.natAbs ^ n) →
      IsSUnit (a.natAbs.primeFactors ∪ b.natAbs.primeFactors) (y : ℚ) := by
    intro n hn
    constructor
    · have : y.natAbs ≠ 0 := by
        rcases hn with hn | hn <;> rw [hn] <;> exact pow_ne_zero _ (by simpa)
      exact_mod_cast Int.natAbs_ne_zero.1 this
    · rintro p hp (hd | hd)
      · rw [Rat.num_intCast] at hd
        rw [Finset.mem_union, Nat.mem_primeFactors, Nat.mem_primeFactors]
        rcases hn with hn | hn <;> rw [hn] at hd
        · exact Or.inl ⟨hp, hp.dvd_of_dvd_pow hd, by simpa⟩
        · exact Or.inr ⟨hp, hp.dvd_of_dvd_pow hd, by simpa⟩
      · rw [Rat.den_intCast] at hd
        exact absurd (Nat.dvd_one.1 hd) hp.ne_one
  obtain ⟨n, rfl | rfl | rfl | rfl⟩ := h
  · exact key n (Or.inl (Int.natAbs_pow a n))
  · exact key n (Or.inl (by rw [Int.natAbs_neg, Int.natAbs_pow]))
  · exact key n (Or.inr (Int.natAbs_pow b n))
  · exact key n (Or.inr (by rw [Int.natAbs_neg, Int.natAbs_pow]))

/-- No nonempty sub-multiset of `L` sums to zero. -/
def Nondegenerate (L : Multiset ℤ) : Prop := ∀ T ≤ L, T ≠ 0 → T.sum ≠ 0

theorem exists_nondegenerate (L : Multiset ℤ) :
    ∃ L' ≤ L, L'.sum = L.sum ∧ Nondegenerate L' := by
  induction L using Multiset.strongInductionOn with
  | ih L ih =>
    by_cases h : Nondegenerate L
    · exact ⟨L, le_rfl, rfl, h⟩
    · unfold Nondegenerate at h
      push Not at h
      obtain ⟨T, hT, hT0, hsum⟩ := h
      have hadd : L - T + T = L := tsub_add_cancel_of_le hT
      have hlt : L - T < L := by
        refine lt_of_le_of_ne (Multiset.sub_le_self L T) fun he => hT0 ?_
        rw [he] at hadd
        simpa using hadd
      obtain ⟨L', hL', hs, hnd⟩ := ih (L - T) hlt
      refine ⟨L', hL'.trans hlt.le, ?_, hnd⟩
      rw [hs]
      conv_rhs => rw [← hadd, Multiset.sum_add, hsum, add_zero]

/-- The `S`-unit theorem bounds all terms of nondegenerate sums with few terms and small value. -/
theorem exists_bound (h : SUnitEquationTheorem) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (s : ℕ) :
    ∃ B : ℕ, ∀ L : Multiset ℤ, (∀ y ∈ L, IsTerm a b y) → Nondegenerate L → L.card ≤ s →
      L.sum.natAbs ≤ s → ∀ y ∈ L, y.natAbs ≤ B := by
  set S : Finset ℕ := a.natAbs.primeFactors ∪ b.natAbs.primeFactors with hS
  have hSp : ∀ p ∈ S, p.Prime := by
    intro p hp
    rw [hS, Finset.mem_union] at hp
    rcases hp with hp | hp <;> exact Nat.prime_of_mem_primeFactors hp
  have hex : ∀ (n : ℕ) (M : ℤ), ∃ B : ℕ, M ≠ 0 → ∀ x : Fin n → ℚ, (∀ i, IsSUnit S (x i)) →
      (∀ T : Finset (Fin n), T.Nonempty → ∑ i ∈ T, x i ≠ 0) → ∑ i, x i = (M : ℚ) →
      ∀ i, |x i| ≤ B := by
    intro n M
    by_cases hM : M = 0
    · exact ⟨0, fun h => absurd hM h⟩
    · have hfin := h S hSp n (M : ℚ) (by exact_mod_cast hM)
      obtain ⟨c, hc⟩ := (hfin.image fun x => ∑ i, |x i|).bddAbove
      refine ⟨⌈c⌉₊, fun _ x h1 h2 h3 i => ?_⟩
      have h4 : ∑ i, |x i| ≤ c := hc ⟨x, ⟨h1, h2, h3⟩, rfl⟩
      have h5 : |x i| ≤ ∑ i, |x i| :=
        Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      exact (h5.trans h4).trans (Nat.le_ceil c)
  choose B hB using hex
  refine ⟨∑ n ∈ Finset.range (s + 1), ∑ M ∈ Finset.Icc (-(s : ℤ)) s, B n M, ?_⟩
  intro L
  induction L using Quotient.inductionOn with
  | h l =>
    intro hterm hnd hcard hsum y hy
    have hlist : ∀ T : Finset (Fin l.length), T.val.map l.get ≤ (l : Multiset ℤ) := by
      intro T
      have h1 : T.val.map l.get ≤ (Finset.univ : Finset (Fin l.length)).val.map l.get :=
        Multiset.map_le_map (Finset.val_le_iff.2 (Finset.subset_univ T))
      rwa [Fin.univ_val_map, List.ofFn_get] at h1
    have hne : (l : Multiset ℤ).sum ≠ 0 := by
      refine hnd _ le_rfl ?_
      intro h0
      have hy' : y ∈ (l : Multiset ℤ) := hy
      rw [h0] at hy'
      exact absurd hy' (Multiset.notMem_zero y)
    have hM : ∑ i, ((l.get i : ℤ) : ℚ) = (((l : Multiset ℤ).sum : ℤ) : ℚ) := by
      rw [← Int.cast_sum]
      congr 1
      have : (Finset.univ : Finset (Fin l.length)).val.map l.get = (l : Multiset ℤ) := by
        rw [Fin.univ_val_map, List.ofFn_get]
      change ((Finset.univ : Finset (Fin l.length)).val.map l.get).sum = _
      rw [this]
    obtain ⟨i, hi⟩ := List.get_of_mem (Multiset.mem_coe.1 hy)
    have hbound := hB l.length (l : Multiset ℤ).sum hne (fun i => ((l.get i : ℤ) : ℚ))
      (fun i => (hterm _ (Multiset.mem_coe.2 (List.get_mem l i))).isSUnit ha hb)
      (by
        intro T hT
        have h1 := hnd _ (hlist T) (by
          rw [Ne, Multiset.map_eq_zero, Finset.val_eq_zero]
          exact hT.ne_empty)
        rw [← Int.cast_sum]
        exact_mod_cast h1)
      hM i
    rw [hi] at hbound
    have h1 : y.natAbs ≤ B l.length (l : Multiset ℤ).sum := by
      have : ((y.natAbs : ℕ) : ℚ) = |(y : ℚ)| := by
        rw [Nat.cast_natAbs]; push_cast; rfl
      exact_mod_cast this.trans_le hbound
    have h2 : (l : Multiset ℤ).sum ∈ Finset.Icc (-(s : ℤ)) s := by
      rw [Finset.mem_Icc]
      have : (l : Multiset ℤ).sum.natAbs ≤ s := hsum
      omega
    have h3 : l.length ∈ Finset.range (s + 1) := by
      rw [Finset.mem_range]
      have : l.length ≤ s := hcard
      omega
    refine h1.trans ?_
    refine (Finset.single_le_sum (f := fun M => B l.length M) (fun _ _ => Nat.zero_le _) h2).trans ?_
    exact Finset.single_le_sum (f := fun n => ∑ M ∈ Finset.Icc (-(s : ℤ)) s, B n M)
      (fun _ _ => Nat.zero_le _) h3

/-- Conditional on the `S`-unit theorem, every pair of integers of absolute value at least two has
a common topology. -/
theorem joint_int_of_sUnit (h : SUnitEquationTheorem) {K : Type} [RCLike K] {a b : ℤ}
    (ha : 2 ≤ a.natAbs) (hb : 2 ≤ b.natAbs) : Joint (a : K) (b : K) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  choose B hB using fun s => exists_bound h ha0 hb0 s
  let F : ℕ → ℕ := fun s => s + ∑ i ∈ Finset.range (s + 1), B i
  have hF : ∀ s, B s ≤ F s := fun s =>
    (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_self s))).trans (Nat.le_add_left _ _)
  have hFmono : ∀ s t, s ≤ t → F s ≤ F t := fun s t hst =>
    Nat.add_le_add hst (Finset.sum_le_sum_of_subset
      (Finset.range_subset_range.2 (Nat.succ_le_succ hst)))
  have hex : ∀ m : ℕ, ∃ s, m ≤ F s := fun m => ⟨m, Nat.le_add_right _ _⟩
  let g : ℕ → ℕ := fun m => Nat.find (hex m)
  let ω : ℤ → ℝ := fun y => 1 / ((g y.natAbs : ℝ) + 1)
  have hω0 : ∀ y, 0 ≤ ω y := fun y => by positivity
  have hωneg : ∀ y, ω (-y) = ω y := by
    intro y
    change 1 / ((g (-y).natAbs : ℝ) + 1) = 1 / ((g y.natAbs : ℝ) + 1)
    rw [Int.natAbs_neg]
  have hωlow : ∀ y s, y.natAbs ≤ F s → 1 / ((s : ℝ) + 1) ≤ ω y := by
    intro y s hys
    have : g y.natAbs ≤ s := Nat.find_min' _ hys
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ this)
  have hωup : ∀ y s, F s < y.natAbs → ω y ≤ 1 / ((s : ℝ) + 1) := by
    intro y s hys
    have : s ≤ g y.natAbs := by
      by_contra hlt
      have h1 : y.natAbs ≤ F (g y.natAbs) := Nat.find_spec (hex y.natAbs)
      have h2 := hFmono _ _ (not_le.1 hlt).le
      omega
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ this)
  let I : ℕ → Set K := fun k => {x | ∃ L : Multiset ℤ, (∀ y ∈ L, IsTerm a b y) ∧
    (L.map ω).sum ≤ (1 / 2 : ℝ) ^ k ∧ ((L.sum : ℤ) : K) = x}
  obtain ⟨τ, hm, hg, hc, hs⟩ := exists_topology I
    (fun k => ⟨0, by simp, by simp, by simp⟩)
    (by
      rintro k _ ⟨L, h1, h2, rfl⟩
      refine ⟨L.map Neg.neg, ?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
        exact (h1 z hz).neg
      · rw [Multiset.map_map]
        have : (ω ∘ Neg.neg) = ω := funext hωneg
        rw [this]; exact h2
      · rw [Multiset.sum_map_neg']; push_cast; rfl)
    (by
      rintro k _ ⟨L, h1, h2, rfl⟩ _ ⟨L', h1', h2', rfl⟩
      refine ⟨L + L', ?_, ?_, ?_⟩
      · intro y hy
        rcases Multiset.mem_add.1 hy with hy | hy
        · exact h1 y hy
        · exact h1' y hy
      · rw [Multiset.map_add, Multiset.sum_add]
        calc _ ≤ (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) := add_le_add h2 h2'
          _ = (1 / 2 : ℝ) ^ k := by rw [pow_succ]; ring
      · rw [Multiset.sum_add]; push_cast; rfl)
    (by
      intro R
      refine ⟨⌈R⌉₊ + 2, ?_⟩
      rintro _ ⟨L, h1, h2, rfl⟩ hne
      by_contra hlt
      set k := ⌈R⌉₊ + 2 with hk
      obtain ⟨L', hL', hsum, hnd⟩ := exists_nondegenerate L
      have hz : L.sum ≠ 0 := by
        intro h0; rw [h0] at hne; simp at hne
      have habs : L'.sum.natAbs ≤ k := by
        rw [not_le, norm_int] at hlt
        have h3 : ((L.sum.natAbs : ℕ) : ℝ) = |(L.sum : ℝ)| := by
          rw [Nat.cast_natAbs]; push_cast; rfl
        have h4 : (L.sum.natAbs : ℝ) < (⌈R⌉₊ : ℝ) := by
          rw [h3]; exact hlt.trans_le (Nat.le_ceil R)
        have h5 : L.sum.natAbs < ⌈R⌉₊ := by exact_mod_cast h4
        rw [hsum]; omega
      have hcard : 0 < L'.card := by
        rw [Multiset.card_pos]
        rintro rfl
        exact hz (by rw [← hsum]; rfl)
      set s := max L'.card k with hsdef
      have hlow : ∀ t ∈ L'.map ω, 1 / ((s : ℝ) + 1) ≤ t := by
        intro t ht
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ht
        exact hωlow y s ((hB s L' (fun y hy => h1 y (Multiset.mem_of_le hL' hy)) hnd
          (le_max_left _ _) (habs.trans (le_max_right _ _)) y hy).trans (hF s))
      have hsumlow := Multiset.card_nsmul_le_sum hlow
      rw [Multiset.card_map, nsmul_eq_mul] at hsumlow
      have hsumup : (L'.map ω).sum ≤ (L.map ω).sum := by
        have hdec : L' + (L - L') = L := add_tsub_cancel_of_le hL'
        conv_rhs => rw [← hdec, Multiset.map_add, Multiset.sum_add]
        have : 0 ≤ ((L - L').map ω).sum := by
          refine Multiset.sum_nonneg fun t ht => ?_
          obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 ht
          exact hω0 y
        linarith
      have hmul : s + 1 ≤ L'.card * (k + 1) := by
        have hk1 : 1 ≤ k := by omega
        rcases max_choice L'.card k with hmax | hmax
        · rw [hsdef, hmax]; nlinarith
        · rw [hsdef, hmax]; nlinarith
      have hfrac : 1 / ((k : ℝ) + 1) ≤ (L'.card : ℝ) * (1 / ((s : ℝ) + 1)) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast hmul
      have hpow : (1 / 2 : ℝ) ^ k < 1 / ((k : ℝ) + 1) := by
        rw [one_div, inv_pow, ← one_div]
        refine one_div_lt_one_div_of_lt (by positivity) ?_
        have h6 : ∀ j : ℕ, j + 2 + 1 < 2 ^ (j + 2) := by
          intro j
          induction j with
          | zero => norm_num
          | succ j ih => rw [show j + 1 + 2 = (j + 2) + 1 by ring, pow_succ]; omega
        have h7 := h6 ⌈R⌉₊
        exact_mod_cast h7
      linarith)
  have key : ∀ c : ℤ, 2 ≤ c.natAbs → (∀ n : ℕ, IsTerm a b (c ^ n)) →
      Tendsto (fun n : ℕ => (c : K) ^ n) atTop (@nhds K τ 0) := by
    intro c hc2 hct
    refine hs _ fun k => ?_
    obtain ⟨s, hs1⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < (1 / 2) ^ k)
    refine (eventually_ge_atTop (F s)).mono fun n hn => ⟨{c ^ n}, ?_, ?_, ?_⟩
    · intro y hy
      rw [Multiset.mem_singleton.1 hy]; exact hct n
    · rw [Multiset.map_singleton, Multiset.sum_singleton]
      refine (hωup _ s ?_).trans hs1.le
      rw [Int.natAbs_pow]
      calc F s ≤ n := hn
        _ < 2 ^ n := Nat.lt_two_pow_self
        _ ≤ _ := Nat.pow_le_pow_left hc2 n
    · rw [Multiset.sum_singleton]; push_cast; rfl
  exact ⟨τ, hm, hg, hc, key a ha fun n => ⟨n, Or.inl rfl⟩,
    key b hb fun n => ⟨n, Or.inr (Or.inr (Or.inl rfl))⟩⟩

/-- Hattori's question for `2` and `3` on the real line, conditional on the `S`-unit theorem. -/
theorem hattori_two_three (h : SUnitEquationTheorem) : Joint (2 : ℝ) (3 : ℝ) := by
  have := joint_int_of_sUnit h (K := ℝ) (a := 2) (b := 3) (by decide) (by decide)
  simpa using this

/-- Satisfiability check for `Joint` over `ℂ` with two distinct bases. -/
theorem joint_two_four : Joint (2 : ℂ) (4 : ℂ) := by
  have := joint_of_common_factor (K := ℂ) (a := 2) (b := 4) (d := 2) le_rfl (by decide) (by decide)
  simpa using this

end GeometricSequences

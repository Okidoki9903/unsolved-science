import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Order.Zorn
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# `WAP(ℝ, X) ⊆ PAP(ℝ, X)` if and only if `X` has the Schur property

Source: C. Zhang and J. Liu, "Two unsolved problems on almost periodic type functions",
Appl. Math. Lett. 23 (2010) 1133-1136, Remark 2.7(3): "Let X be a Banach space. The following
problem still opens: If WAP(ℝ, X) ⊂ PAP(ℝ, X)?"

Main results: `wap_subset_pap_iff_schur` and, against Corollary 2.5 of the source,
`corollary_2_5_fails`.
-/

open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace WapPap

section defs
variable {X : Type*} [NormedAddCommGroup X]

/-- The translate `R_s f (t) = f (t + s)`. -/
def tr (s : ℝ) (f : ℝ →ᵇ X) : ℝ →ᵇ X :=
  f.compContinuous ⟨fun t => t + s, by fun_prop⟩

@[simp] theorem tr_apply (s : ℝ) (f : ℝ →ᵇ X) (t : ℝ) : tr s f t = f (t + s) := rfl

/-- Almost periodic: the translates form a relatively norm compact subset of `C(ℝ, X)`. -/
def IsAP (f : ℝ →ᵇ X) : Prop := IsCompact (closure (Set.range fun s : ℝ => tr s f))

/-- Weakly almost periodic: the translates form a relatively weakly compact subset of
`C(ℝ, X)`. -/
def IsWAP (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] (f : ℝ →ᵇ X) : Prop :=
  IsCompact (closure (Set.range fun s : ℝ => toWeakSpace 𝕜 (ℝ →ᵇ X) (tr s f)))

/-- `M(h) = lim (1/2T) ∫_{-T}^{T} h = 0`. -/
def MeanZero (h : ℝ → ℝ) : Prop :=
  Tendsto (fun T : ℝ => (1 / (2 * T)) * ∫ t in (-T)..T, h t) atTop (𝓝 0)

/-- The space `PAP₀(ℝ, X)`: `M(‖φ‖) = 0`. -/
def IsPAP0 (φ : ℝ →ᵇ X) : Prop := MeanZero fun t => ‖φ t‖

/-- Pseudo almost periodic: `f = g + φ` with `g` almost periodic and `φ ∈ PAP₀`. -/
def IsPAP (f : ℝ →ᵇ X) : Prop := ∃ g φ : ℝ →ᵇ X, IsAP g ∧ IsPAP0 φ ∧ f = g + φ

/-- The Schur property: weakly convergent sequences converge in norm. -/
def Schur (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ (x : ℕ → X) (a : X), (∀ y : StrongDual 𝕜 X, Tendsto (fun n => y (x n)) atTop (𝓝 (y a))) →
    Tendsto x atTop (𝓝 a)

end defs

/-! ### Means -/

theorem mz_iff {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ h t) :
    MeanZero h ↔ ∀ ε > 0, ∀ᶠ T : ℝ in atTop, (∫ t in (-T)..T, h t) ≤ ε * T := by
  have hnn : ∀ T : ℝ, 0 < T → 0 ≤ ∫ t in (-T)..T, h t := fun T hT =>
    intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 t
  unfold MeanZero
  rw [Metric.tendsto_nhds]
  constructor
  · intro H ε hε
    filter_upwards [H (ε / 2) (by positivity), eventually_gt_atTop 0] with T hT hT0
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (by positivity) (hnn T hT0)),
      one_div, inv_mul_lt_iff₀ (by positivity)] at hT
    linarith
  · intro H ε hε
    filter_upwards [H ε hε, eventually_gt_atTop 0] with T hT hT0
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (by positivity) (hnn T hT0)),
      one_div, inv_mul_lt_iff₀ (by positivity)]
    nlinarith

theorem mz_mono {h k : ℝ → ℝ} (hh : Continuous h) (hk : Continuous k) (h0 : ∀ t, 0 ≤ h t)
    (hle : ∀ t, h t ≤ k t) (H : MeanZero k) : MeanZero h := by
  rw [mz_iff fun t => (h0 t).trans (hle t)] at H
  rw [mz_iff h0]
  intro ε hε
  filter_upwards [H ε hε, eventually_gt_atTop 0] with T hT hT0
  exact (intervalIntegral.integral_mono_on (by linarith) (hh.intervalIntegrable _ _)
    (hk.intervalIntegrable _ _) fun t _ => hle t).trans hT

theorem mz_add {h k : ℝ → ℝ} (hh : Continuous h) (hk : Continuous k) (h1 : MeanZero h)
    (h2 : MeanZero k) : MeanZero fun t => h t + k t := by
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr fun T => ?_
  rw [intervalIntegral.integral_add (hh.intervalIntegrable _ _) (hk.intervalIntegrable _ _)]
  ring

theorem mz_zero : MeanZero fun _ => 0 := by
  simp [MeanZero]

theorem mz_sum {ι : Type*} (s : Finset ι) (h : ι → ℝ → ℝ) (hc : ∀ i, Continuous (h i))
    (hm : ∀ i ∈ s, MeanZero (h i)) : MeanZero fun t => ∑ i ∈ s, h i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mz_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact mz_add (hc a) (continuous_finsetSum _ fun i _ => hc i)
      (hm a (Finset.mem_insert_self _ _))
      (ih fun i hi => hm i (Finset.mem_insert_of_mem hi))

theorem mz_shift {h : ℝ → ℝ} (hh : Continuous h) (h0 : ∀ t, 0 ≤ h t) {C : ℝ}
    (hC : ∀ t, h t ≤ C) (a : ℝ) (H : MeanZero h) : MeanZero fun t => h (t + a) := by
  have hC0 : 0 ≤ C := (h0 0).trans (hC 0)
  rw [mz_iff h0] at H
  rw [mz_iff fun t => h0 _]
  intro ε hε
  have hint : ∀ a b, IntervalIntegrable h volume a b := fun a b => hh.intervalIntegrable _ _
  have e1 : ∀ T, (∫ t in (-T)..T, h (t + a)) = ∫ t in (-T + a)..(T + a), h t := fun T =>
    intervalIntegral.integral_comp_add_right h a
  -- on an interval of length `|a|` the integral is at most `C |a|`
  have hb : ∀ c : ℝ, |∫ t in c..(c + a), h t| ≤ C * |a| := fun c => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := c + a) (f := h)
      (C := C) fun t _ => by rw [Real.norm_of_nonneg (h0 t)]; exact hC t
    simpa using this
  filter_upwards [H (ε / 2) (by positivity), eventually_gt_atTop 0,
    eventually_ge_atTop (4 * C * |a| / ε)] with T hT hT0 hTa
  rw [e1]
  have e2 : (∫ t in (-T + a)..(T + a), h t) =
      (∫ t in (-T)..T, h t) + (∫ t in T..(T + a), h t) - ∫ t in (-T)..(-T + a), h t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) (-T + a))
      (hint (-T + a) (T + a))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) T) (hint T (T + a))
    linarith
  rw [e2]
  have h3 := (abs_le.1 (hb T)).2
  have h4 := (abs_le.1 (hb (-T))).1
  rw [div_le_iff₀ hε] at hTa
  nlinarith

/-- A bounded continuous nonnegative function that tends to `0` at `±∞` has mean zero. -/
theorem mz_of_tendsto {h : ℝ → ℝ} (hh : Continuous h) (h0 : ∀ t, 0 ≤ h t) {C : ℝ}
    (hC : ∀ t, h t ≤ C) (H : ∀ ε > 0, ∃ R : ℝ, ∀ t, R ≤ |t| → h t ≤ ε) : MeanZero h := by
  have hC0 : 0 ≤ C := (h0 0).trans (hC 0)
  rw [mz_iff h0]
  intro ε hε
  obtain ⟨R, hR⟩ := H (ε / 4) (by positivity)
  have hint : ∀ a b, IntervalIntegrable h volume a b := fun a b => hh.intervalIntegrable _ _
  set S := max R 1
  have hS : 0 < S := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop (4 * C * S / ε)] with T hT hT2
  have key : ∀ a b, a ≤ b → ∀ c, (∀ t ∈ Set.Icc a b, h t ≤ c) → (∫ t in a..b, h t) ≤ c * (b - a) := by
    intro a b hab c hc
    have := intervalIntegral.integral_mono_on hab (hint a b)
      (continuous_const.intervalIntegrable a b) hc
    simpa [mul_comm] using this
  have i1 := key (-T) (-S) (by linarith) (ε / 4) fun t ht => hR t (by
    have := ht.2
    rw [abs_of_nonpos (by linarith)]
    have := le_max_left R 1
    linarith)
  have i2 := key (-S) S (by linarith) C fun t _ => hC t
  have i3 := key S T hT (ε / 4) fun t ht => hR t (by
    have := ht.1
    rw [abs_of_nonneg (by linarith)]
    have := le_max_left R 1
    linarith)
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) (-S)) (hint (-S) S)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) S) (hint S T)
  rw [div_le_iff₀ hε] at hT2
  nlinarith

/-- A nonnegative continuous function that is at least `c > 0` on `[1, ∞)` is not of mean zero. -/
theorem not_mz {h : ℝ → ℝ} (hh : Continuous h) (h0 : ∀ t, 0 ≤ h t) {c : ℝ} (hc : 0 < c)
    (H : ∀ t, 1 ≤ t → c ≤ h t) : ¬ MeanZero h := by
  intro hm
  rw [mz_iff h0] at hm
  obtain ⟨T, hT, hT2⟩ := ((hm (c / 2) (by positivity)).and (eventually_gt_atTop 4)).exists
  have hint : ∀ a b, IntervalIntegrable h volume a b := fun a b => hh.intervalIntegrable _ _
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) 1) (hint 1 T)
  have i1 : 0 ≤ ∫ t in (-T)..1, h t := intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 t
  have i2 : c * (T - 1) ≤ ∫ t in (1 : ℝ)..T, h t := by
    have := intervalIntegral.integral_mono_on (by linarith : (1 : ℝ) ≤ T)
      (continuous_const.intervalIntegrable 1 T) (hint 1 T) fun t ht => H t ht.1
    simpa [mul_comm] using this
  nlinarith

/-! ### A mean-zero almost periodic function vanishes -/

/-- If `g` is almost periodic, `y` is a continuous functional and `M(‖y ∘ g‖) = 0`, then
`y ∘ g = 0`. -/
theorem ap_mz_zero {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {g : ℝ →ᵇ X} (hg : IsAP g) (y : StrongDual 𝕜 X) (H : MeanZero fun t => ‖y (g t)‖) (t₀ : ℝ) :
    y (g t₀) = 0 := by
  by_contra hne
  have hpos : 0 < ‖y (g t₀)‖ := norm_pos_iff.2 hne
  set ε := ‖y (g t₀)‖ / (2 * (‖y‖ + 1))
  have hε : 0 < ε := by positivity
  have htb : TotallyBounded (Set.range fun s : ℝ => tr s g) :=
    hg.totallyBounded.subset subset_closure
  obtain ⟨S, hS1, hSf, hS2⟩ := totallyBounded_iff_subset.1 htb _ (Metric.dist_mem_uniformity hε)
  have hch : ∀ F ∈ S, ∃ s : ℝ, tr s g = F := fun F hF => hS1 hF
  choose! σ hσ using hch
  have hcont : Continuous fun t => ‖y (g t)‖ := (y.continuous.comp g.continuous).norm
  have hbd : ∀ t, ‖y (g t)‖ ≤ ‖y‖ * ‖g‖ := fun t =>
    (y.le_opNorm _).trans (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm t) (norm_nonneg y))
  -- the sum over the finite net of translates is bounded below everywhere
  have hlow : ∀ s : ℝ, ‖y (g t₀)‖ / 2 ≤ ∑ F ∈ hSf.toFinset, ‖y (g (s + (t₀ - σ F)))‖ := by
    intro s
    have h1 := hS2 ⟨s, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop] at h1
    obtain ⟨F, hF, hd⟩ := h1
    rw [← hσ F hF] at hd
    have h2 : ‖g (t₀ - σ F + s) - g t₀‖ < ε := by
      have := (BoundedContinuousFunction.dist_coe_le_dist (f := tr s g) (g := tr (σ F) g)
        (t₀ - σ F)).trans_lt hd
      rw [dist_eq_norm] at this
      simpa using this
    have h3 : ‖y (g t₀)‖ ≤ ‖y (g (s + (t₀ - σ F)))‖ + ‖y (g t₀)‖ / 2 := by
      have e : y (g t₀) = y (g (s + (t₀ - σ F))) - y (g (t₀ - σ F + s) - g t₀) := by
        rw [map_sub, add_comm s]; abel
      calc ‖y (g t₀)‖ = ‖y (g (s + (t₀ - σ F))) - y (g (t₀ - σ F + s) - g t₀)‖ := by rw [← e]
        _ ≤ ‖y (g (s + (t₀ - σ F)))‖ + ‖y (g (t₀ - σ F + s) - g t₀)‖ := norm_sub_le _ _
        _ ≤ _ := by
          gcongr
          refine (y.le_opNorm _).trans ?_
          calc ‖y‖ * ‖g (t₀ - σ F + s) - g t₀‖ ≤ (‖y‖ + 1) * ε := by
                gcongr
                linarith
            _ = ‖y (g t₀)‖ / 2 := by
                simp only [ε]
                field_simp
    have h4 : ‖y (g (s + (t₀ - σ F)))‖ ≤ ∑ F ∈ hSf.toFinset, ‖y (g (s + (t₀ - σ F)))‖ :=
      Finset.single_le_sum (f := fun F => ‖y (g (s + (t₀ - σ F)))‖)
        (fun _ _ => norm_nonneg _) (hSf.mem_toFinset.2 hF)
    linarith
  have hsum : MeanZero fun s => ∑ F ∈ hSf.toFinset, ‖y (g (s + (t₀ - σ F)))‖ :=
    mz_sum _ (fun F s => ‖y (g (s + (t₀ - σ F)))‖)
      (fun F => hcont.comp (continuous_id.add continuous_const))
      (fun F _ => mz_shift hcont (fun _ => norm_nonneg _) hbd (t₀ - σ F) H)
  refine not_mz (c := ‖y (g t₀)‖ / 2) ?_ (fun s => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (by positivity) (fun s _ => hlow s) hsum
  exact continuous_finsetSum _ fun F _ => hcont.comp (continuous_id.add continuous_const)

/-! ### A Mazur-type lemma

A bounded sequence of nonnegative functions on a set that tends to `0` at every ultrafilter has
finite convex combinations that are uniformly small. -/

theorem exists_small_convex {D : Type*} (u : ℕ → D → ℝ) {K : ℝ} (h0 : ∀ m d, 0 ≤ u m d)
    (hK : ∀ m d, u m d ≤ K)
    (H : ∀ (p : Ultrafilter D) (ε : ℝ), 0 < ε → {m | ∀ᶠ d in (p : Filter D), ε ≤ u m d}.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (t : Finset ι) (c : ι → ℝ) (n : ι → ℕ), (∀ i ∈ t, 0 ≤ c i) ∧
      ∑ i ∈ t, c i = 1 ∧ ∀ d, ∑ i ∈ t, c i * u (n i) d ≤ ε := by
  classical
  by_contra hcon
  push Not at hcon
  let _ : MeasurableSpace (Ultrafilter D) := borel _
  have _ : BorelSpace (Ultrafilter D) := ⟨rfl⟩
  -- the continuous extension of `u m` to the space of ultrafilters
  let v : ℕ → D → Set.Icc (0 : ℝ) K := fun m d => ⟨u m d, h0 m d, hK m d⟩
  let F : ℕ → C(Ultrafilter D, ℝ) := fun m =>
    ⟨fun p => ((Ultrafilter.extend (v m) p : Set.Icc (0 : ℝ) K) : ℝ),
      continuous_subtype_val.comp (continuous_ultrafilter_extend (v m))⟩
  have hFpure : ∀ m d, F m (pure d) = u m d := fun m d => by
    change ((Ultrafilter.extend (v m) (pure d) : Set.Icc (0 : ℝ) K) : ℝ) = u m d
    rw [ultrafilter_extend_pure]
  have hF0 : ∀ m p, 0 ≤ F m p := fun m p => (Ultrafilter.extend (v m) p).2.1
  have hFK : ∀ m p, F m p ≤ K := fun m p => (Ultrafilter.extend (v m) p).2.2
  have hFlim : ∀ m (p : Ultrafilter D), Tendsto (u m) (p : Filter D) (𝓝 (F m p)) := by
    intro m p
    have h1 : Tendsto (v m) (p : Filter D) (𝓝 (Ultrafilter.extend (v m) p)) :=
      (ultrafilter_extend_eq_iff (f := v m) (b := p)).1 rfl
    exact (continuous_subtype_val.tendsto _).comp h1
  have hFtend : ∀ p, Tendsto (fun m => F m p) atTop (𝓝 0) := by
    intro p
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := (H p (δ / 2) (by positivity)).bddAbove
    refine ⟨N + 1, fun m hm => ?_⟩
    rw [dist_zero_right, Real.norm_of_nonneg (hF0 m p)]
    by_contra hge
    push Not at hge
    have : m ∈ {m | ∀ᶠ d in (p : Filter D), δ / 2 ≤ u m d} :=
      ((hFlim m p).eventually (eventually_gt_nhds (by linarith : δ / 2 < F m p))).mono
        fun d hd => le_of_lt hd
    have := hN this
    omega
  -- separation of the convex hull from the open convex set `{g < ε}`
  let N : Set C(Ultrafilter D, ℝ) := {g | ∀ p, g p < ε}
  have hNo : IsOpen N := by
    have := ContinuousMap.isOpen_setOfPred_mapsTo (X := Ultrafilter D) (Y := ℝ)
      (isCompact_univ : IsCompact (Set.univ : Set (Ultrafilter D))) (isOpen_Iio (a := ε))
    convert this using 1
    ext g
    simp [N, Set.MapsTo]
  have hNc : Convex ℝ N := by
    intro g hg g' hg' a b ha hb hab p
    have h1 := hg p
    have h2 := hg' p
    change a * g p + b * g' p < ε
    rcases ha.eq_or_lt with ha0 | ha0
    · subst ha0
      have : b = 1 := by linarith
      subst this
      linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 ha0, mul_le_mul_of_nonneg_left h2.le hb]
  have hdisj : Disjoint N (convexHull ℝ (Set.range F)) := by
    rw [Set.disjoint_left]
    intro g hg hgc
    rw [_root_.convexHull_eq] at hgc
    obtain ⟨ι, t, c, z, hc0, hc1, hz, hgz⟩ := hgc
    choose! n hn using hz
    obtain ⟨d, hd⟩ := hcon ι t c n hc0 hc1
    refine absurd (hg (pure d)) (not_lt.2 (hd.le.trans (le_of_eq ?_)))
    rw [← hgz, Finset.centerMass_eq_of_sum_1 _ _ hc1, ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    change c i * u (n i) d = c i * z i (pure d)
    rw [← hn i hi, hFpure]
  obtain ⟨Λ, α, hΛ1, hΛ2⟩ := geometric_hahn_banach_open hNc hNo (convex_convexHull ℝ _) hdisj
  have hα : 0 < α := by
    have := hΛ1 0 (fun p => hε)
    simpa using this
  have hpos : ∀ g : C(Ultrafilter D, ℝ), (∀ p, 0 ≤ g p) → 0 ≤ Λ g := by
    intro g hg
    by_contra hneg
    push Not at hneg
    obtain ⟨k, hk⟩ := exists_nat_gt (α / (-Λ g))
    have h1 : (-(k : ℝ)) • g ∈ N := fun p => by
      change -(k : ℝ) * g p < ε
      have : 0 ≤ (k : ℝ) * g p := mul_nonneg k.cast_nonneg (hg p)
      linarith
    have h2 := hΛ1 _ h1
    rw [map_smul, smul_eq_mul] at h2
    rw [div_lt_iff₀ (by linarith)] at hk
    linarith
  -- the Riesz measure of `Λ`
  let L : CompactlySupportedContinuousMap (Ultrafilter D) ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun g => Λ (g : C(Ultrafilter D, ℝ))
      map_add' := fun g g' => by
        rw [← map_add]; rfl
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← map_smul]; rfl
      monotone' := fun g g' hgg' => by
        have := hpos ((g' : C(Ultrafilter D, ℝ)) - (g : C(Ultrafilter D, ℝ))) fun p => by
          have := hgg' p
          change 0 ≤ g' p - g p
          linarith
        rw [map_sub] at this
        change Λ _ ≤ Λ _
        linarith }
  have hint : ∀ m, ∫ p, F m p ∂(RealRMK.rieszMeasure L) = Λ (F m) := fun m =>
    RealRMK.integral_rieszMeasure L (CompactlySupportedContinuousMap.continuousMapEquiv (F m))
  have hlim : Tendsto (fun m => ∫ p, F m p ∂(RealRMK.rieszMeasure L)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := RealRMK.rieszMeasure L)
      (F := fun m p => F m p) (f := fun _ => (0 : ℝ)) (fun _ => K)
      (fun m => (F m).continuous.aestronglyMeasurable) (integrable_const K)
      (fun m => Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (hF0 m p)]; exact hFK m p)
      (Eventually.of_forall fun p => hFtend p)
    simpa using this
  have hge : ∀ m, α ≤ ∫ p, F m p ∂(RealRMK.rieszMeasure L) := fun m => by
    rw [hint]
    exact hΛ2 _ (subset_convexHull ℝ _ ⟨m, rfl⟩)
  exact absurd (ge_of_tendsto' hlim hge) (not_le.2 hα)

/-! ### Blocks of vectors extracted from a weakly null sequence -/

section
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Iterated ultrafilter quantifier over `r` further indices. -/
def Q (U : Ultrafilter ℕ) : ℕ → Finset ℕ → (Finset ℕ → Prop) → Prop
  | 0, S, P => P S
  | r + 1, S, P => ∀ᶠ k in (U : Filter ℕ), Q U r (insert k S) P

theorem not_Q (U : Ultrafilter ℕ) (r : ℕ) (S : Finset ℕ) (P : Finset ℕ → Prop) :
    ¬ Q U r S P ↔ Q U r S (fun T => ¬ P T) := by
  induction r generalizing S with
  | zero => rfl
  | succ r ih =>
    change ¬ (∀ᶠ k in (U : Filter ℕ), _) ↔ ∀ᶠ k in (U : Filter ℕ), _
    rw [← Ultrafilter.eventually_not]
    exact eventually_congr (Eventually.of_forall fun k => ih _)

/-- Some functional of norm at most one has real part at least `η` on all `x k`, `k ∈ S`. -/
def Big (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x : ℕ → X)
    (η : ℝ) (S : Finset ℕ) : Prop :=
  ∃ y : StrongDual 𝕜 X, ‖y‖ ≤ 1 ∧ ∀ k ∈ S, η ≤ RCLike.re (y (x k))

/-- What the construction needs: for all `j` and `L` a block of `L` vectors, bounded below and
above in norm, controlled by the tail of `x` from `j` on, and such that few of them are large on
any given functional. -/
def HasBlocks (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : ℕ → X) (K : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ → ℕ, ∀ j L : ℕ, ∃ v : Fin L → X,
    (∀ i, δ ≤ ‖v i‖ ∧ ‖v i‖ ≤ K) ∧
    (∀ (y : StrongDual 𝕜 X) (θ : ℝ), (∀ k, j ≤ k → ‖y (x k)‖ ≤ θ) → ∀ i, ‖y (v i)‖ ≤ θ) ∧
    ∀ n ≤ j, ∀ y : StrongDual 𝕜 X, ‖y‖ ≤ 1 →
      (Finset.univ.filter fun i => 1 / ((n : ℝ) + 1) ≤ RCLike.re (y (v i))).card ≤ N n

/-! #### Case B: no large sets -/

theorem hasBlocks_of_small (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (x : ℕ → X) {K δ : ℝ}
    (hδ : 0 < δ) (hx : ∀ n, δ ≤ ‖x n‖ ∧ ‖x n‖ ≤ K)
    (H : ∀ η > 0, ∃ r, Q U r ∅ (fun S => ¬ Big 𝕜 x η S)) : HasBlocks 𝕜 x K := by
  classical
  choose r hr using fun n : ℕ => H (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨δ, hδ, r, fun j L => ?_⟩
  have build : ∀ L : ℕ, ∃ T : Finset ℕ, T.card = L ∧ (∀ k ∈ T, j ≤ k) ∧
      ∀ n ∈ Finset.range (j + 1), ∀ S ∈ T.powerset, S.card ≤ r n →
        Q U (r n - S.card) S (fun S => ¬ Big 𝕜 x (1 / ((n : ℝ) + 1)) S) := by
    intro L
    induction L with
    | zero =>
      refine ⟨∅, rfl, by simp, fun n _ S hS _ => ?_⟩
      rw [Finset.powerset_empty, Finset.mem_singleton] at hS
      subst hS
      simpa using hr n
    | succ L ih =>
      obtain ⟨T, hT, hTj, hTQ⟩ := ih
      have e1 : ∀ᶠ k in (U : Filter ℕ), ∀ n ∈ Finset.range (j + 1), ∀ S ∈ T.powerset,
          S.card < r n →
          Q U (r n - (S.card + 1)) (insert k S) (fun S => ¬ Big 𝕜 x (1 / ((n : ℝ) + 1)) S) := by
        rw [Finset.eventually_all]
        intro n hn
        rw [Finset.eventually_all]
        intro S hS
        by_cases hc : S.card < r n
        · have h1 := hTQ n hn S hS hc.le
          obtain ⟨m, hm⟩ : ∃ m, r n - S.card = m + 1 := ⟨r n - S.card - 1, by omega⟩
          rw [hm] at h1
          have hm' : r n - (S.card + 1) = m := by omega
          rw [hm']
          exact h1.mono fun k hk _ => hk
        · exact Eventually.of_forall fun k hk => absurd hk hc
      have e2 : ∀ᶠ k in (U : Filter ℕ), T.sup id + j + 1 ≤ k :=
        hU (eventually_ge_atTop _)
      obtain ⟨k, hk1, hk2⟩ := (e1.and e2).exists
      have hkT : k ∉ T := fun h => by
        have : k ≤ T.sup id := Finset.le_sup (f := id) h
        omega
      refine ⟨insert k T, by rw [Finset.card_insert_of_notMem hkT, hT], ?_, ?_⟩
      · intro k' hk'
        rcases Finset.mem_insert.1 hk' with rfl | h
        · omega
        · exact hTj _ h
      · intro n hn S hS hSc
        rw [Finset.mem_powerset] at hS
        by_cases hkS : k ∈ S
        · have h1 : (S.erase k) ∈ T.powerset := by
            rw [Finset.mem_powerset]
            intro a ha
            have h2 := Finset.mem_erase.1 ha
            exact (Finset.mem_insert.1 (hS h2.2)).resolve_left h2.1
          have h2 : (S.erase k).card + 1 = S.card := Finset.card_erase_add_one hkS
          have h3 := hk1 n hn _ h1 (by omega)
          rwa [h2, Finset.insert_erase hkS] at h3
        · refine hTQ n hn S ?_ hSc
          rw [Finset.mem_powerset]
          intro a ha
          refine (Finset.mem_insert.1 (hS ha)).resolve_left ?_
          rintro rfl
          exact hkS ha
  obtain ⟨T, hT, hTj, hTQ⟩ := build L
  refine ⟨fun i => x (T.orderEmbOfFin hT i), fun i => hx _, ?_, ?_⟩
  · intro y θ hy i
    exact hy _ (hTj _ (T.orderEmbOfFin_mem hT i))
  · intro n hn y hy
    by_contra hcon
    push Not at hcon
    set I := Finset.univ.filter fun i : Fin L =>
      1 / ((n : ℝ) + 1) ≤ RCLike.re (y (x (T.orderEmbOfFin hT i)))
    have hI : r n ≤ (I.map (T.orderEmbOfFin hT).toEmbedding).card := by
      rw [Finset.card_map]; exact hcon.le
    obtain ⟨S, hS1, hS2⟩ := Finset.exists_subset_card_eq hI
    have hST : S ∈ T.powerset := by
      rw [Finset.mem_powerset]
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 (hS1 ha)
      exact T.orderEmbOfFin_mem hT i
    have h1 := hTQ n (Finset.mem_range.2 (by omega)) S hST hS2.le
    rw [hS2, Nat.sub_self] at h1
    refine h1 ⟨y, hy, fun k hk => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 (hS1 hk)
    exact (Finset.mem_filter.1 hi).2

/-! #### Case A: large sets exist, so all sign patterns are realized -/

/-- `y` can be extended `r` more times, up to arbitrarily small errors. -/
def E (U : Ultrafilter ℕ) (x : ℕ → X) (η : ℝ) : ℕ → StrongDual 𝕜 X → Prop
  | 0, _ => True
  | r + 1, y => ∀ (F : Finset ℕ) (θ : ℝ), 0 < θ → ∀ᶠ k in (U : Filter ℕ),
      ∃ y' : StrongDual 𝕜 X, ‖y'‖ ≤ 1 ∧ η ≤ RCLike.re (y' (x k)) ∧ E U x η r y' ∧
        ∀ i ∈ F, ‖y' (x i) - y (x i)‖ ≤ θ

theorem E_mono (U : Ultrafilter ℕ) (x : ℕ → X) (η : ℝ) (r : ℕ) (y : StrongDual 𝕜 X)
    (h : E U x η (r + 1) y) : E U x η r y := by
  induction r generalizing y with
  | zero => trivial
  | succ r ih =>
    intro F θ hθ
    filter_upwards [h F θ hθ] with k hk
    obtain ⟨y', h1, h2, h3, h4⟩ := hk
    exact ⟨y', h1, h2, ih y' h3, h4⟩

theorem exists_E (U : Ultrafilter ℕ) (x : ℕ → X) (η : ℝ) (r : ℕ) (S : Finset ℕ)
    (h : Q U r S (Big 𝕜 x η)) :
    ∃ y : StrongDual 𝕜 X, ‖y‖ ≤ 1 ∧ (∀ k ∈ S, η ≤ RCLike.re (y (x k))) ∧ E U x η r y := by
  classical
  induction r generalizing S with
  | zero =>
    obtain ⟨y, h1, h2⟩ := h
    exact ⟨y, h1, h2, trivial⟩
  | succ r ih =>
    have h1 : ∀ᶠ k in (U : Filter ℕ), ∃ y : StrongDual 𝕜 X, ‖y‖ ≤ 1 ∧
        (∀ i ∈ insert k S, η ≤ RCLike.re (y (x i))) ∧ E U x η r y :=
      Eventually.mono h fun k hk => ih _ hk
    let Y : ℕ → StrongDual 𝕜 X := fun k =>
      if hk : ∃ y : StrongDual 𝕜 X, ‖y‖ ≤ 1 ∧ (∀ i ∈ insert k S, η ≤ RCLike.re (y (x i))) ∧
        E U x η r y then hk.choose else 0
    have hY : ∀ᶠ k in (U : Filter ℕ), ‖Y k‖ ≤ 1 ∧
        (∀ i ∈ insert k S, η ≤ RCLike.re (Y k (x i))) ∧ E U x η r (Y k) := by
      filter_upwards [h1] with k hk
      simp only [Y, dite_eq_left hk]
      exact hk.choose_spec
    -- weak* limit of `Y k` along `U`
    obtain ⟨z, hz, hzlim⟩ := (WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := X) 0 1).ultrafilter_le_nhds
      (U.map fun k => StrongDual.toWeakDual (Y k)) (by
        rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
        filter_upwards [hY] with k hk
        simpa using hk.1)
    let y : StrongDual 𝕜 X := WeakDual.toStrongDual z
    have hlim : ∀ a : X, Tendsto (fun k => Y k a) (U : Filter ℕ) (𝓝 (y a)) := fun a => by
      have h2 : Tendsto (fun k => StrongDual.toWeakDual (Y k)) (U : Filter ℕ) (𝓝 z) := hzlim
      exact ((WeakDual.eval_continuous a).tendsto z).comp h2
    refine ⟨y, by simpa using hz, fun k hk => ?_, fun F θ hθ => ?_⟩
    · refine ge_of_tendsto ((RCLike.continuous_re.tendsto _).comp (hlim (x k))) ?_
      filter_upwards [hY] with i hi
      exact hi.2.1 k (Finset.mem_insert_of_mem hk)
    · have h2 : ∀ᶠ k in (U : Filter ℕ), ∀ i ∈ F, ‖Y k (x i) - y (x i)‖ ≤ θ := by
        rw [Finset.eventually_all]
        intro i _
        have h3 := (tendsto_iff_norm_sub_tendsto_zero.1 (hlim (x i))).eventually
          (eventually_lt_nhds hθ)
        exact h3.mono fun k hk => hk.le
      filter_upwards [hY, h2] with k hk hk2
      exact ⟨Y k, hk.1, hk.2.1 k (Finset.mem_insert_self _ _), hk.2.2, hk2⟩

/-- All prescribed sign patterns can be realized simultaneously, with zeros instead of minus
signs, on indices `k a ≥ j`. -/
theorem exists_patterns (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (x : ℕ → X) {η : ℝ}
    (hw : ∀ y : StrongDual 𝕜 X, Tendsto (fun n => y (x n)) atTop (𝓝 0))
    (H : ∀ r, Q U r ∅ (Big 𝕜 x η)) (j L : ℕ) (sgn : ℕ → Fin L → Bool) (m : ℕ) :
    ∀ (τ : ℝ), 0 < τ → ∀ R : ℕ, ∃ (k : ℕ → ℕ) (Y : Fin L → StrongDual 𝕜 X),
      (∀ a < m, j ≤ k a) ∧ ∀ l, ‖Y l‖ ≤ 1 ∧ E U x η R (Y l) ∧
        ∀ a < m, (sgn a l = true → η - τ ≤ RCLike.re (Y l (x (k a)))) ∧
          (sgn a l = false → ‖Y l (x (k a))‖ ≤ τ) := by
  classical
  induction m with
  | zero =>
    intro τ _ R
    obtain ⟨y, h1, _, h3⟩ := exists_E U x η R ∅ (H R)
    exact ⟨fun _ => 0, fun _ => y, by simp, fun l => ⟨h1, h3, by simp⟩⟩
  | succ m ih =>
    intro τ hτ R
    obtain ⟨k, Y, hk, hY⟩ := ih (τ / 2) (by positivity) (R + 1)
    have e1 : ∀ᶠ p in (U : Filter ℕ), ∀ l : Fin L, ∃ y' : StrongDual 𝕜 X, ‖y'‖ ≤ 1 ∧
        E U x η R y' ∧ (∀ a < m, ‖y' (x (k a)) - Y l (x (k a))‖ ≤ τ / 2) ∧
        (sgn m l = true → η - τ ≤ RCLike.re (y' (x p))) ∧
        (sgn m l = false → ‖y' (x p)‖ ≤ τ) := by
      rw [eventually_all]
      intro l
      cases hs : sgn m l with
      | true =>
        filter_upwards [(hY l).2.1 ((Finset.range m).image k) (τ / 2) (by positivity)] with p hp
        obtain ⟨y', h1, h2, h3, h4⟩ := hp
        refine ⟨y', h1, h3, fun a ha => h4 _ (Finset.mem_image_of_mem k (Finset.mem_range.2 ha)),
          fun _ => by linarith, by simp⟩
      | false =>
        have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 (hw (Y l))).eventually
          (eventually_lt_nhds hτ)
        filter_upwards [hU h1] with p hp
        refine ⟨Y l, (hY l).1, E_mono U x η R _ (hY l).2.1, fun a _ => ?_, by simp,
          fun _ => (le_of_lt hp)⟩
        rw [sub_self, norm_zero]; positivity
    obtain ⟨p, hp, hpj⟩ := (e1.and (hU (eventually_ge_atTop j))).exists
    choose Y' h1 h2 h3 h4 h5 using hp
    refine ⟨Function.update k m p, Y', fun a ha => ?_, fun l => ⟨h1 l, h2 l, fun a ha => ?_⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
      · rw [Function.update_of_ne h.ne]; exact hk a h
      · rw [Function.update_self]; exact hpj
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
      · rw [Function.update_of_ne h.ne]
        have hb := h3 l a h
        have hY' := (hY l).2.2 a h
        refine ⟨fun hs => ?_, fun hs => ?_⟩
        · have := hY'.1 hs
          have h6 := (RCLike.abs_re_le_norm (Y' l (x (k a)) - Y l (x (k a)))).trans hb
          rw [map_sub, abs_le] at h6
          linarith [h6.1]
        · have := hY'.2 hs
          calc ‖Y' l (x (k a))‖ = ‖(Y' l (x (k a)) - Y l (x (k a))) + Y l (x (k a))‖ := by
                rw [sub_add_cancel]
            _ ≤ _ := norm_add_le _ _
            _ ≤ τ / 2 + τ / 2 := add_le_add hb this
            _ = τ := by ring
      · rw [Function.update_self]
        exact ⟨h4 l, h5 l⟩

/-! #### Rademacher signs -/

/-- `+1` or `-1`. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- Flip coordinate `l`. -/
def flip {L : ℕ} (l : Fin L) : (Fin L → Bool) ≃ (Fin L → Bool) :=
  Function.Involutive.toPerm (fun b => Function.update b l (!b l)) (fun b => by
    funext i
    by_cases h : i = l
    · subst h; simp
    · simp [h])

theorem flip_apply_self {L : ℕ} (l : Fin L) (b : Fin L → Bool) : flip l b l = !b l := by
  simp [flip, Function.Involutive.toPerm]

theorem flip_apply_ne {L : ℕ} {l l' : Fin L} (h : l' ≠ l) (b : Fin L → Bool) :
    flip l b l' = b l' := by
  simp [flip, Function.Involutive.toPerm, h]

theorem sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]

theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

theorem sum_sg_sq {L : ℕ} (S : Finset (Fin L)) :
    ∑ b : Fin L → Bool, (∑ l ∈ S, sg (b l)) ^ 2 = (2 : ℝ) ^ L * S.card := by
  classical
  have h1 : ∀ l l' : Fin L, ∑ b : Fin L → Bool, sg (b l) * sg (b l') =
      if l = l' then (2 : ℝ) ^ L else 0 := by
    intro l l'
    split_ifs with h
    · subst h
      simp [sg_mul_self]
    · have e := Equiv.sum_comp (flip l) fun b : Fin L → Bool => sg (b l) * sg (b l')
      simp only [flip_apply_self, flip_apply_ne (Ne.symm h), sg_not, neg_mul,
        Finset.sum_neg_distrib] at e
      linarith
  calc ∑ b : Fin L → Bool, (∑ l ∈ S, sg (b l)) ^ 2
      = ∑ b : Fin L → Bool, ∑ l ∈ S, ∑ l' ∈ S, sg (b l) * sg (b l') := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [sq, Finset.sum_mul_sum]
    _ = ∑ l ∈ S, ∑ l' ∈ S, ∑ b : Fin L → Bool, sg (b l) * sg (b l') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        simp only [h1, Finset.sum_ite_eq, Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const]
        rw [nsmul_eq_mul, mul_comm]

theorem hasBlocks_of_big (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (x : ℕ → X) {K η : ℝ}
    (hη : 0 < η) (hx : ∀ n, ‖x n‖ ≤ K)
    (hw : ∀ y : StrongDual 𝕜 X, Tendsto (fun n => y (x n)) atTop (𝓝 0))
    (H : ∀ r, Q U r ∅ (Big 𝕜 x η)) : HasBlocks 𝕜 x K := by
  classical
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hx 0)
  refine ⟨η / 4, by positivity, fun n => ⌈K ^ 2 * ((n : ℝ) + 1) ^ 2⌉₊, fun j L => ?_⟩
  let e : (Fin L → Bool) ≃ Fin (Fintype.card (Fin L → Bool)) := Fintype.equivFin _
  let idx : (Fin L → Bool) → ℕ := fun b => (e b : ℕ)
  let sgn : ℕ → Fin L → Bool := fun a =>
    if h : a < Fintype.card (Fin L → Bool) then e.symm ⟨a, h⟩ else fun _ => true
  have hsgn : ∀ b, sgn (idx b) = b := fun b => by
    have hlt : idx b < Fintype.card (Fin L → Bool) := (e b).2
    simp only [sgn, dite_eq_left hlt]
    exact e.symm_apply_apply b
  obtain ⟨k, Y, hk, hY⟩ := exists_patterns U hU x hw H j L sgn (Fintype.card (Fin L → Bool))
    (η / 4) (by positivity) 0
  let z : (Fin L → Bool) → X := fun b => x (k (idx b))
  have hzK : ∀ b, ‖z b‖ ≤ K := fun b => hx _
  let c : 𝕜 := ((((2 : ℝ) ^ L)⁻¹ : ℝ) : 𝕜)
  let v : Fin L → X := fun l => c • ∑ b, ((sg (b l) : ℝ) : 𝕜) • z b
  have hyv : ∀ (y : StrongDual 𝕜 X) l, y (v l) = c * ∑ b, ((sg (b l) : ℝ) : 𝕜) * y (z b) := by
    intro y l
    simp only [v, map_smul, map_sum, smul_eq_mul]
  have hre : ∀ (y : StrongDual 𝕜 X) l,
      RCLike.re (y (v l)) = ((2 : ℝ) ^ L)⁻¹ * ∑ b, sg (b l) * RCLike.re (y (z b)) := by
    intro y l
    rw [hyv, RCLike.re_ofReal_mul, map_sum]
    simp only [RCLike.re_ofReal_mul]
  have hcard : (Finset.univ : Finset (Fin L → Bool)).card = 2 ^ L := by simp
  have hcn : ‖c‖ = ((2 : ℝ) ^ L)⁻¹ := by
    rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
  have hsgn1 : ∀ b : Bool, ‖((sg b : ℝ) : 𝕜)‖ = 1 := fun b => by
    rw [RCLike.norm_ofReal]; cases b <;> simp [sg]
  have havg : ∀ C : ℝ, ((2 : ℝ) ^ L)⁻¹ * ∑ _b : Fin L → Bool, C = C := fun C => by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  refine ⟨v, fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · -- lower bound
    have h1 : η / 4 ≤ RCLike.re (Y l (v l)) := by
      rw [hre]
      obtain ⟨h, hh⟩ : ∃ h : (Fin L → Bool) → ℝ,
        h = fun b => sg (b l) * RCLike.re (Y l (z b)) := ⟨_, rfl⟩
      have hb : ∀ b, (if b l then η - η / 4 else -(η / 4)) ≤ h b := by
        intro b
        have h2 := (hY l).2.2 (idx b) (e b).2
        rw [hsgn] at h2
        cases hbl : b l with
        | true =>
          have := h2.1 hbl
          simp only [hh, hbl, sg, ite_true, one_mul]
          exact this
        | false =>
          have := (RCLike.re_le_norm _).trans (h2.2 hbl)
          simp only [hh, hbl, sg]
          simp only [Bool.false_eq_true, ite_false, neg_mul, one_mul, neg_le_neg_iff]
          exact this
      have hpair : ∀ b, η / 2 ≤ h b + h (flip l b) := by
        intro b
        have h2 := hb b
        have h3 := hb (flip l b)
        rw [flip_apply_self] at h3
        cases hbl : b l with
        | false =>
          simp only [hbl, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at h2 h3
          exact (by ring : η / 2 = -(η / 4) + (η - η / 4)).le.trans (add_le_add h2 h3)
        | true =>
          simp only [hbl, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at h2 h3
          exact (by ring : η / 2 = (η - η / 4) + -(η / 4)).le.trans (add_le_add h2 h3)
      have hsum : ∑ b, h b = (∑ b, (h b + h (flip l b))) / 2 := by
        rw [Finset.sum_add_distrib, Equiv.sum_comp (flip l) h]; ring
      have h4 : ∑ _b : Fin L → Bool, η / 2 ≤ ∑ b, (h b + h (flip l b)) :=
        Finset.sum_le_sum fun b _ => hpair b
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ L)⁻¹)
      rw [havg] at h5
      have hgoal : ∑ b, sg (b l) * RCLike.re (Y l (z b)) = ∑ b, h b := by rw [hh]
      rw [hgoal]
      rw [hsum, mul_div_assoc']
      linarith
    have h2 : RCLike.re (Y l (v l)) ≤ ‖v l‖ :=
      (RCLike.re_le_norm _).trans (((Y l).le_opNorm _).trans (by
        have := mul_le_mul_of_nonneg_right (hY l).1 (norm_nonneg (v l))
        linarith))
    exact h1.trans h2
  · rw [norm_smul, hcn]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (havg K).le
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_smul, hsgn1, one_mul]
    exact hzK b
  · intro y θ hy l
    rw [hyv, norm_mul, hcn]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (havg θ).le
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul, hsgn1, one_mul]
    exact hy _ (hk _ (e b).2)
  · intro n _ y hy
    set S := Finset.univ.filter fun l => 1 / ((n : ℝ) + 1) ≤ RCLike.re (y (v l))
    have h1 : (S.card : ℝ) * (1 / ((n : ℝ) + 1)) ≤ ∑ l ∈ S, RCLike.re (y (v l)) := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun l hl => (Finset.mem_filter.1 hl).2
    have h2 : ∑ l ∈ S, RCLike.re (y (v l)) =
        ((2 : ℝ) ^ L)⁻¹ * ∑ b : Fin L → Bool, (∑ l ∈ S, sg (b l)) * RCLike.re (y (z b)) := by
      simp only [hre, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    have h3 : ∑ b : Fin L → Bool, (∑ l ∈ S, sg (b l)) * RCLike.re (y (z b)) ≤
        ∑ b : Fin L → Bool, |∑ l ∈ S, sg (b l)| * K := by
      refine Finset.sum_le_sum fun b _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (RCLike.abs_re_le_norm _).trans ((y.le_opNorm _).trans ?_)
      have := mul_le_mul hy (hzK b) (norm_nonneg _) zero_le_one
      linarith
    have h4 : (∑ b : Fin L → Bool, |∑ l ∈ S, sg (b l)|) ^ 2 ≤
        (2 : ℝ) ^ L * ((2 : ℝ) ^ L * S.card) := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin L → Bool)))
        (f := fun b => |∑ l ∈ S, sg (b l)|)
      simp only [sq_abs, sum_sg_sq, hcard] at this
      push_cast at this
      exact this
    rw [← Finset.sum_mul] at h3
    set A := ∑ b : Fin L → Bool, |∑ l ∈ S, sg (b l)|
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hM : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h5 : (S.card : ℝ) * (2 : ℝ) ^ L ≤ A * K * ((n : ℝ) + 1) := by
      have h6 : (S.card : ℝ) * (1 / ((n : ℝ) + 1)) ≤ ((2 : ℝ) ^ L)⁻¹ * (A * K) :=
        h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      rw [mul_one_div, div_le_iff₀ hn, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hM] at h6
      exact h6
    have h7 : (S.card : ℝ) ≤ K ^ 2 * ((n : ℝ) + 1) ^ 2 := by
      rcases Nat.eq_zero_or_pos S.card with h0 | h0
      · rw [h0]; push_cast; positivity
      · have hS : (0 : ℝ) < S.card := by exact_mod_cast h0
        have h8 : ((S.card : ℝ) * (2 : ℝ) ^ L) ^ 2 ≤ (A * K * ((n : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h5 2
        have h9 : (A * K * ((n : ℝ) + 1)) ^ 2 ≤
            ((2 : ℝ) ^ L * ((2 : ℝ) ^ L * S.card)) * (K ^ 2 * ((n : ℝ) + 1) ^ 2) := by
          have := mul_le_mul_of_nonneg_right h4
            (by positivity : (0 : ℝ) ≤ K ^ 2 * ((n : ℝ) + 1) ^ 2)
          calc (A * K * ((n : ℝ) + 1)) ^ 2 = A ^ 2 * (K ^ 2 * ((n : ℝ) + 1) ^ 2) := by ring
            _ ≤ _ := this
        have h10 := h8.trans h9
        have h11 : ((2 : ℝ) ^ L * (2 : ℝ) ^ L * S.card) * S.card ≤
            ((2 : ℝ) ^ L * (2 : ℝ) ^ L * S.card) * (K ^ 2 * ((n : ℝ) + 1) ^ 2) := by
          calc _ = ((S.card : ℝ) * (2 : ℝ) ^ L) ^ 2 := by ring
            _ ≤ _ := h10
            _ = _ := by ring
        exact le_of_mul_le_mul_left h11 (by positivity)
    exact_mod_cast h7.trans (Nat.le_ceil _)

/-- **Dichotomy.** A bounded weakly null sequence that is bounded below in norm has blocks. -/
theorem hasBlocks (x : ℕ → X) {K δ : ℝ} (hδ : 0 < δ) (hx : ∀ n, δ ≤ ‖x n‖ ∧ ‖x n‖ ≤ K)
    (hw : ∀ y : StrongDual 𝕜 X, Tendsto (fun n => y (x n)) atTop (𝓝 0)) : HasBlocks 𝕜 x K := by
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  by_cases h : ∃ η : ℝ, 0 < η ∧ ∀ r, Q (hyperfilter ℕ) r ∅ (Big 𝕜 x η)
  · obtain ⟨η, hη, H⟩ := h
    exact hasBlocks_of_big (hyperfilter ℕ) hU x hη (fun n => (hx n).2) hw H
  · push Not at h
    refine hasBlocks_of_small (hyperfilter ℕ) hU x hδ hx fun η hη => ?_
    obtain ⟨r, hr⟩ := h η hη
    exact ⟨r, (not_Q _ _ _ _).1 hr⟩

end

section
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-! ### Concatenating the blocks -/

theorem norm_I_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
  rw [RCLike.norm_I]; split_ifs <;> norm_num

theorem four_re (z : 𝕜) {ε : ℝ} (h : ε ≤ ‖z‖) :
    ε / 2 ≤ RCLike.re z ∨ ε / 2 ≤ RCLike.re (-z) ∨ ε / 2 ≤ RCLike.re (RCLike.I * z) ∨
      ε / 2 ≤ RCLike.re (-(RCLike.I * z)) := by
  have h1 : ‖z‖ ≤ |RCLike.re z| + |RCLike.im z| := by
    calc ‖z‖ = ‖((RCLike.re z : ℝ) : 𝕜) + ((RCLike.im z : ℝ) : 𝕜) * RCLike.I‖ := by
          rw [RCLike.re_add_im]
      _ ≤ ‖((RCLike.re z : ℝ) : 𝕜)‖ + ‖((RCLike.im z : ℝ) : 𝕜) * RCLike.I‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
        have := mul_le_mul_of_nonneg_left (norm_I_le (𝕜 := 𝕜)) (abs_nonneg (RCLike.im z))
        linarith
  have h2 : RCLike.re (RCLike.I * z) = - RCLike.im z := RCLike.I_mul_re z
  simp only [map_neg, h2, neg_neg]
  rcases abs_cases (RCLike.re z) with ⟨a, _⟩ | ⟨a, _⟩ <;>
  rcases abs_cases (RCLike.im z) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] at h1
  · by_cases hc : ε / 2 ≤ RCLike.re z
    · exact Or.inl hc
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · by_cases hc : ε / 2 ≤ RCLike.re z
    · exact Or.inl hc
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · by_cases hc : ε / 2 ≤ -RCLike.re z
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · by_cases hc : ε / 2 ≤ -RCLike.re z
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl (by linarith)))

/-- The sequence obtained by concatenating the blocks: bounded above and below, weakly null, and
in a window far out only a bounded number of terms are large on any functional, the bound not
depending on the length of the window. -/
theorem exists_sequence (x : ℕ → X) {K : ℝ}
    (hw : ∀ y : StrongDual 𝕜 X, Tendsto (fun n => y (x n)) atTop (𝓝 0)) (hB : HasBlocks 𝕜 x K) :
    ∃ (δ : ℝ) (w : ℕ → X), 0 < δ ∧ (∀ n, δ ≤ ‖w n‖ ∧ ‖w n‖ ≤ K) ∧
      (∀ y : StrongDual 𝕜 X, Tendsto (fun n => y (w n)) atTop (𝓝 0)) ∧
      ∀ ε > 0, ∃ C : ℕ, ∀ W : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ y : StrongDual 𝕜 X, ‖y‖ ≤ 1 →
        ((Finset.Icc n (n + W)).filter fun i => ε ≤ ‖y (w i)‖).card ≤ C := by
  classical
  obtain ⟨δ, hδ, N, hN⟩ := hB
  choose v hv1 hv2 hv3 using hN
  have hlt : ∀ n, n - 2 ^ Nat.log 2 n < 2 ^ Nat.log 2 n := by
    intro n
    have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    rw [pow_succ] at h1
    have h2 : 0 < 2 ^ Nat.log 2 n := by positivity
    omega
  let w : ℕ → X := fun n => v (Nat.log 2 n) (2 ^ Nat.log 2 n) ⟨n - 2 ^ Nat.log 2 n, hlt n⟩
  refine ⟨δ, w, hδ, fun n => hv1 _ _ _, fun y => ?_, fun ε hε => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := Metric.tendsto_atTop.1 (hw y) (ε / 2) (by positivity)
    refine ⟨2 ^ j, fun n hn => ?_⟩
    rw [dist_zero_right]
    have hlog : j ≤ Nat.log 2 n := by
      have : 0 < 2 ^ j := by positivity
      exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 hn
    have := hv2 (Nat.log 2 n) (2 ^ Nat.log 2 n) y (ε / 2) (fun k hk => by
      have := hj k (hlog.trans hk)
      rw [dist_zero_right] at this
      exact this.le) ⟨n - 2 ^ Nat.log 2 n, hlt n⟩
    change ‖y (v _ _ _)‖ < ε
    linarith
  · obtain ⟨q, hq⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 2 by positivity)
    refine ⟨2 * (4 * N q), fun W => ⟨2 ^ q + W + 1, fun n hn y hy => ?_⟩⟩
    set J := Nat.log 2 n
    have hqpos : 0 < 2 ^ q := by positivity
    have hJq : q ≤ J := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega)
    -- one block, one functional
    have one : ∀ j, q ≤ j → ∀ y : StrongDual 𝕜 X, ‖y‖ ≤ 1 →
        ((Finset.Icc n (n + W)).filter fun i =>
          Nat.log 2 i = j ∧ ε / 2 ≤ RCLike.re (y (w i))).card ≤ N q := by
      intro j hj y hy
      refine le_trans (Finset.card_le_card_of_injOn
        (fun i => if h : i - 2 ^ j < 2 ^ j then (⟨i - 2 ^ j, h⟩ : Fin (2 ^ j))
          else ⟨0, by positivity⟩) ?_ ?_) (hv3 j (2 ^ j) q hj y hy)
      · intro i hi
        rw [Finset.mem_coe, Finset.mem_filter] at hi
        obtain ⟨_, rfl, h3⟩ := hi
        have := hlt i
        simp only [this, dite_eq_left]
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hq.le.trans h3⟩
      · intro i hi i' hi' hii
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi hi'
        have h1 := hlt i
        have h2 := hlt i'
        have h3 : 2 ^ Nat.log 2 i ≤ i := Nat.pow_log_le_self 2 (by omega)
        have h4 : 2 ^ Nat.log 2 i' ≤ i' := Nat.pow_log_le_self 2 (by omega)
        rw [hi.2.1] at h1 h3
        rw [hi'.2.1] at h2 h4
        simp only [h1, h2, dite_eq_left, Fin.mk.injEq] at hii
        omega
    have four : ∀ j, q ≤ j → ((Finset.Icc n (n + W)).filter fun i =>
        Nat.log 2 i = j ∧ ε ≤ ‖y (w i)‖).card ≤ 4 * N q := by
      intro j hj
      have hI : ‖(RCLike.I : 𝕜) • y‖ ≤ 1 := by
        rw [norm_smul]
        calc _ ≤ (1 : ℝ) * 1 := mul_le_mul norm_I_le hy (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have c1 := one j hj y hy
      have c2 := one j hj (-y) (by rwa [norm_neg])
      have c3 := one j hj ((RCLike.I : 𝕜) • y) hI
      have c4 := one j hj (-((RCLike.I : 𝕜) • y)) (by rwa [norm_neg])
      have hsub : ((Finset.Icc n (n + W)).filter fun i => Nat.log 2 i = j ∧ ε ≤ ‖y (w i)‖) ⊆
          (((Finset.Icc n (n + W)).filter fun i =>
            Nat.log 2 i = j ∧ ε / 2 ≤ RCLike.re (y (w i))) ∪
          ((Finset.Icc n (n + W)).filter fun i =>
            Nat.log 2 i = j ∧ ε / 2 ≤ RCLike.re ((-y) (w i)))) ∪
          (((Finset.Icc n (n + W)).filter fun i =>
            Nat.log 2 i = j ∧ ε / 2 ≤ RCLike.re (((RCLike.I : 𝕜) • y) (w i))) ∪
          ((Finset.Icc n (n + W)).filter fun i =>
            Nat.log 2 i = j ∧ ε / 2 ≤ RCLike.re ((-((RCLike.I : 𝕜) • y)) (w i)))) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨h1, h2, h3⟩ := hi
        rcases four_re _ h3 with h | h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2, h⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h2, h⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2, h⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h2, h⟩))
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      have d1 := Finset.card_union_le ((Finset.Icc n (n + W)).filter fun i =>
            Nat.log 2 i = j ∧ ε / 2 ≤ RCLike.re (y (w i)))
          ((Finset.Icc n (n + W)).filter fun i =>
            Nat.log 2 i = j ∧ ε / 2 ≤ RCLike.re ((-y) (w i)))
      have d2 := Finset.card_union_le ((Finset.Icc n (n + W)).filter fun i =>
            Nat.log 2 i = j ∧ ε / 2 ≤ RCLike.re (((RCLike.I : 𝕜) • y) (w i)))
          ((Finset.Icc n (n + W)).filter fun i =>
            Nat.log 2 i = j ∧ ε / 2 ≤ RCLike.re ((-((RCLike.I : 𝕜) • y)) (w i)))
      omega
    have hsub : ((Finset.Icc n (n + W)).filter fun i => ε ≤ ‖y (w i)‖) ⊆
        ((Finset.Icc n (n + W)).filter fun i => Nat.log 2 i = J ∧ ε ≤ ‖y (w i)‖) ∪
        ((Finset.Icc n (n + W)).filter fun i => Nat.log 2 i = J + 1 ∧ ε ≤ ‖y (w i)‖) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨h1, h2⟩ := hi
      rw [Finset.mem_Icc] at h1
      have h3 : J ≤ Nat.log 2 i := Nat.log_mono_right h1.1
      have h4 : Nat.log 2 i < J + 2 := by
        refine Nat.log_lt_of_lt_pow (by omega) ?_
        have h5 : n < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        rw [pow_succ] at h5 ⊢
        rw [pow_succ]
        omega
      rcases (by omega : Nat.log 2 i = J ∨ Nat.log 2 i = J + 1) with h | h
      · exact Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 h1, h, h2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 h1, h, h2⟩)
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    have a1 := four J hJq
    have a2 := four (J + 1) (by omega)
    omega

/-! ### The function -/

/-- The nearest integer (rounding up). -/
noncomputable def rd (t : ℝ) : ℤ := ⌊t + 1 / 2⌋

theorem rd_spec (t : ℝ) : (rd t : ℝ) - 1 / 2 ≤ t ∧ t < rd t + 1 / 2 := by
  have h1 := Int.floor_le (t + 1 / 2)
  have h2 := Int.lt_floor_add_one (t + 1 / 2)
  unfold rd
  constructor <;> linarith

theorem rd_abs (t : ℝ) : |t - rd t| ≤ 1 / 2 := by
  have := rd_spec t
  rw [abs_le]; constructor <;> linarith

/-- Extend a sequence by `0` to the negative integers. -/
def ext0 (w : ℕ → X) (n : ℤ) : X := if 0 ≤ n then w n.toNat else 0

/-- Tents of height `w n` at the integers `n ≥ 0`. -/
noncomputable def tent (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (w : ℕ → X) (t : ℝ) : X :=
  (((1 - 2 * |t - rd t| : ℝ)) : 𝕜) • ext0 w (rd t)

theorem ext0_le {w : ℕ → X} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ n, ‖w n‖ ≤ K) (n : ℤ) :
    ‖ext0 w n‖ ≤ K := by
  unfold ext0; split_ifs
  · exact hw _
  · simpa using hK

theorem norm_tent (w : ℕ → X) (t : ℝ) :
    ‖tent 𝕜 w t‖ = (1 - 2 * |t - rd t|) * ‖ext0 w (rd t)‖ := by
  have := rd_abs t
  rw [tent, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]

theorem norm_tent_le {w : ℕ → X} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ n, ‖w n‖ ≤ K) (t : ℝ) :
    ‖tent 𝕜 w t‖ ≤ (1 - 2 * |t - rd t|) * K := by
  have := rd_abs t
  rw [norm_tent]
  exact mul_le_mul_of_nonneg_left (ext0_le hK hw _) (by linarith)

theorem tent_lip {w : ℕ → X} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ n, ‖w n‖ ≤ K) (s t : ℝ) :
    ‖tent 𝕜 w s - tent 𝕜 w t‖ ≤ 2 * K * |s - t| := by
  have key : ∀ s t : ℝ, rd s < rd t → ‖tent 𝕜 w s - tent 𝕜 w t‖ ≤ 2 * K * |s - t| := by
    intro s t hlt
    have h1 := rd_spec s
    have h2 := rd_spec t
    have h3 : (rd s : ℝ) + 1 ≤ rd t := by exact_mod_cast hlt
    have a1 : s - rd s ≤ |s - rd s| := le_abs_self _
    have a2 : -(t - rd t) ≤ |t - rd t| := neg_le_abs _
    have a3 : -(s - t) ≤ |s - t| := neg_le_abs _
    refine (norm_sub_le _ _).trans ((add_le_add (norm_tent_le hK hw s)
      (norm_tent_le hK hw t)).trans ?_)
    nlinarith
  rcases lt_trichotomy (rd s) (rd t) with h | h | h
  · exact key s t h
  · have e : tent 𝕜 w s - tent 𝕜 w t =
        (((2 * (|t - rd t| - |s - rd t|) : ℝ)) : 𝕜) • ext0 w (rd t) := by
      simp only [tent, h, ← sub_smul, ← RCLike.ofReal_sub]
      congr 2
      ring
    rw [e, norm_smul, RCLike.norm_ofReal, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |(|t - rd t| - |s - rd t|)| ≤ |s - t| := by
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [abs_sub_comm s t]
      exact le_of_eq (congrArg abs (by ring))
    have h2 := ext0_le hK hw (rd t)
    have := mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)
    nlinarith
  · rw [norm_sub_rev, abs_sub_comm]
    exact key t s h

theorem tent_continuous {w : ℕ → X} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ n, ‖w n‖ ≤ K) :
    Continuous (tent 𝕜 w) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / (2 * K + 1), by positivity, fun s hs => ?_⟩
  rw [Real.dist_eq, lt_div_iff₀ (by positivity)] at hs
  rw [dist_eq_norm]
  have := tent_lip (𝕜 := 𝕜) hK hw s t
  nlinarith [abs_nonneg (s - t)]

/-- The function as a bounded continuous function. -/
noncomputable def tentB (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (w : ℕ → X) {K : ℝ} (hK : 0 ≤ K) (hw : ∀ n, ‖w n‖ ≤ K) : ℝ →ᵇ X :=
  BoundedContinuousFunction.ofNormedAddCommGroup (tent 𝕜 w) (tent_continuous hK hw) K fun t => by
    refine (norm_tent_le hK hw t).trans ?_
    have := abs_nonneg (t - rd t)
    nlinarith

theorem tentB_apply {w : ℕ → X} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ n, ‖w n‖ ≤ K) (t : ℝ) :
    tentB 𝕜 w hK hw t = tent 𝕜 w t := rfl

theorem tentB_le {w : ℕ → X} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ n, ‖w n‖ ≤ K) (t : ℝ) :
    ‖tentB 𝕜 w hK hw t‖ ≤ K := by
  rw [tentB_apply]
  refine (norm_tent_le hK hw t).trans ?_
  have := abs_nonneg (t - rd t)
  nlinarith

theorem rd_neg {t : ℝ} (ht : t < -1) : rd t < 0 := by
  have := (rd_spec t).1
  have h : (rd t : ℝ) < 0 := by linarith
  exact_mod_cast h

theorem tentB_neg {w : ℕ → X} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ n, ‖w n‖ ≤ K) {t : ℝ} (ht : t < -1) :
    tentB 𝕜 w hK hw t = 0 := by
  rw [tentB_apply, tent, ext0, ite_eq_right (by have := rd_neg ht; omega), smul_zero]

/-- On a functional, the function is dominated by the sequence. -/
theorem y_tent_le {w : ℕ → X} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ n, ‖w n‖ ≤ K) (y : StrongDual 𝕜 X)
    (t : ℝ) : ‖y (tentB 𝕜 w hK hw t)‖ ≤ ‖y (ext0 w (rd t))‖ := by
  have h1 := rd_abs t
  have h2 := abs_nonneg (t - rd t)
  rw [tentB_apply, tent, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
  have := norm_nonneg (y (ext0 w (rd t)))
  nlinarith

/-- The function tends weakly to `0` at `±∞`. -/
theorem tentB_weakly_null {w : ℕ → X} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ n, ‖w n‖ ≤ K)
    (hn : ∀ y : StrongDual 𝕜 X, Tendsto (fun n => y (w n)) atTop (𝓝 0)) (y : StrongDual 𝕜 X)
    {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ t, R ≤ |t| → ‖y (tentB 𝕜 w hK hw t)‖ ≤ ε := by
  obtain ⟨n, hn'⟩ := Metric.tendsto_atTop.1 (hn y) ε hε
  refine ⟨n + 2, fun t ht => ?_⟩
  rcases abs_cases t with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine (y_tent_le hK hw y t).trans ?_
    rw [h1] at ht
    have h3 := (rd_spec t).2
    have h4 : (n : ℝ) < rd t := by linarith
    have h5 : (n : ℤ) < rd t := by exact_mod_cast h4
    rw [ext0, ite_eq_left (by omega)]
    have := hn' (rd t).toNat (by omega)
    rw [dist_zero_right] at this
    exact this.le
  · rw [h1] at ht
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [tentB_neg hK hw (by linarith), map_zero, norm_zero]
    exact hε.le

/-- Far out, only a bounded number of `2`-separated shifts see a large value of a functional. -/
theorem tentB_window {w : ℕ → X} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ n, ‖w n‖ ≤ K)
    (hc : ∀ ε > 0, ∃ C : ℕ, ∀ W : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ y : StrongDual 𝕜 X, ‖y‖ ≤ 1 →
        ((Finset.Icc n (n + W)).filter fun i => ε ≤ ‖y (w i)‖).card ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ W : ℕ, ∃ T₀ : ℝ, ∀ t ≥ T₀, ∀ y : StrongDual 𝕜 X, ‖y‖ ≤ 1 → ∀ P : Finset ℝ,
      (∀ a ∈ P, |a| ≤ W) → (∀ a ∈ P, ∀ b ∈ P, a ≠ b → 2 ≤ |a - b|) →
      (∀ a ∈ P, ε ≤ ‖y (tentB 𝕜 w hK hw (t + a))‖) → P.card ≤ C := by
  obtain ⟨C, hC⟩ := hc ε hε
  refine ⟨C, fun W => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hC (2 * W + 2)
  refine ⟨n₀ + W + 2, fun t ht y hy P hPW hPs hPε => ?_⟩
  set n : ℕ := (⌊t⌋ - W - 1).toNat
  have hfl : ((n₀ + W + 2 : ℕ) : ℤ) ≤ ⌊t⌋ := by
    rw [Int.le_floor]; push_cast; exact ht
  have hnz : (n : ℤ) = ⌊t⌋ - W - 1 := by
    rw [Int.toNat_of_nonneg]; push_cast at hfl; omega
  have hn : n ≥ n₀ := by push_cast at hfl; omega
  have hft1 := Int.floor_le t
  have hft2 := Int.lt_floor_add_one t
  have hb : ∀ a ∈ P, (⌊t⌋ : ℤ) - W - 1 ≤ rd (t + a) ∧ rd (t + a) ≤ ⌊t⌋ + W + 1 := by
    intro a ha
    have h1 := abs_le.1 (hPW a ha)
    have h2 := rd_spec (t + a)
    constructor
    · have : ((⌊t⌋ - W - 1 - 1 : ℤ) : ℝ) < rd (t + a) := by push_cast; linarith
      have : ⌊t⌋ - W - 1 - 1 < rd (t + a) := by exact_mod_cast this
      omega
    · have : (rd (t + a) : ℝ) < ((⌊t⌋ + W + 1 + 1 : ℤ) : ℝ) := by push_cast; linarith
      have : rd (t + a) < ⌊t⌋ + W + 1 + 1 := by exact_mod_cast this
      omega
  refine le_trans (Finset.card_le_card_of_injOn (fun a => (rd (t + a)).toNat) ?_ ?_) (hn₀ n hn y hy)
  · intro a ha
    rw [Finset.mem_coe] at ha
    have h1 := hb a ha
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    dsimp only
    have hnn : 0 ≤ rd (t + a) := by push_cast at hfl; omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have h2 := (hPε a ha).trans (y_tent_le hK hw y (t + a))
    rwa [ext0, ite_eq_left hnn] at h2
  · intro a ha b hb' hab
    rw [Finset.mem_coe] at ha hb'
    by_contra hne
    have h1 := hb a ha
    have h2 := hb b hb'
    have h3 : rd (t + a) = rd (t + b) := by
      have : (rd (t + a)).toNat = (rd (t + b)).toNat := hab
      push_cast at hfl
      omega
    have h4 := rd_spec (t + a)
    have h5 := rd_spec (t + b)
    rw [h3] at h4
    have h6 := hPs a ha b hb' hne
    have h7 : |a - b| < 2 := by rw [abs_lt]; constructor <;> linarith
    linarith

/-! ### Translates tend weakly to zero -/

theorem tr_weakly_null {w : ℕ → X} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ n, ‖w n‖ ≤ K)
    (hn : ∀ y : StrongDual 𝕜 X, Tendsto (fun n => y (w n)) atTop (𝓝 0))
    (hc : ∀ ε > 0, ∃ C : ℕ, ∀ W : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ y : StrongDual 𝕜 X, ‖y‖ ≤ 1 →
        ((Finset.Icc n (n + W)).filter fun i => ε ≤ ‖y (w i)‖).card ≤ C)
    (Φ : StrongDual 𝕜 (ℝ →ᵇ X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ s, R ≤ |s| → ‖Φ (tr s (tentB 𝕜 w hK hw))‖ ≤ ε := by
  classical
  by_contra hcon
  push Not at hcon
  set f := tentB 𝕜 w hK hw
  choose σ hσ1 hσ2 using hcon
  -- a 2-separated sequence of shifts on which `Φ` stays large
  let s : ℕ → ℝ := fun m => Nat.rec (σ 0) (fun _ a => σ (|a| + 2)) m
  have hs1 : ∀ m, |s m| + 2 ≤ |s (m + 1)| := fun m => hσ1 _
  have hsε : ∀ m, ε < ‖Φ (tr (s m) f)‖ := fun m => by
    cases m with
    | zero => exact hσ2 _
    | succ m => exact hσ2 _
  have hs2 : ∀ m : ℕ, 2 * (m : ℝ) ≤ |s m| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => have := hs1 m; push_cast; linarith
  have hs3 : ∀ m k, |s m| + 2 ≤ |s (m + k + 1)| := by
    intro m k
    induction k with
    | zero => exact hs1 m
    | succ k ih =>
      have := hs1 (m + k + 1)
      change |s m| + 2 ≤ |s (m + k + 1 + 1)|
      linarith
  have hsep : ∀ m m', m ≠ m' → 2 ≤ |s m - s m'| := by
    have key : ∀ m m', m < m' → 2 ≤ |s m - s m'| := by
      intro m m' h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      have h1 := hs3 m k
      have h2 := abs_sub_abs_le_abs_sub (s (m + k + 1)) (s m)
      rw [abs_sub_comm]
      linarith
    intro m m' hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key m m' h
    · rw [abs_sub_comm]; exact key m' m h
  have hsinj : Function.Injective s := fun m m' h => by
    by_contra hne
    have := hsep m m' hne
    rw [h, sub_self, abs_zero] at this
    norm_num at this
  -- apply the Mazur-type lemma
  let D := ℝ × {y : StrongDual 𝕜 X // ‖y‖ ≤ 1}
  have hbound : ∀ (y : {y : StrongDual 𝕜 X // ‖y‖ ≤ 1}) t, ‖y.1 (f t)‖ ≤ K := fun y t => by
    refine (y.1.le_opNorm _).trans ?_
    have := mul_le_mul y.2 (tentB_le (𝕜 := 𝕜) hK hw t) (norm_nonneg _) zero_le_one
    rwa [one_mul] at this
  set M := ‖Φ‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨ι, T, c, n, hc0, hc1, hsmall⟩ := exists_small_convex (D := D)
    (fun m d => ‖d.2.1 (f (d.1 + s m))‖) (K := K) (fun _ _ => norm_nonneg _)
    (fun m d => hbound d.2 _) (by
      intro p ε' hε'
      by_contra hinf
      set A := {m | ∀ᶠ d in (p : Filter D), ε' ≤ ‖d.2.1 (f (d.1 + s m))‖}
      have hAinf : A.Infinite := hinf
      by_cases hT : ∃ T : ℝ, ∀ᶠ d in (p : Filter D), |d.1| ≤ T
      · -- bounded case: pass to the limit in both variables
        obtain ⟨T, hT⟩ := hT
        obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := -T) (b := T)).ultrafilter_le_nhds
          (p.map fun d => d.1) (by
            rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
            filter_upwards [hT] with d hd
            exact abs_le.1 hd)
        obtain ⟨z, -, hz⟩ := (WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := X) 0
          1).ultrafilter_le_nhds (p.map fun d => StrongDual.toWeakDual d.2.1) (by
            rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
            exact Filter.univ_mem' fun d => by simpa using d.2.2)
        let y : StrongDual 𝕜 X := WeakDual.toStrongDual z
        have ht : Tendsto (fun d : D => d.1) (p : Filter D) (𝓝 t₀) := ht₀
        have hy : ∀ a : X, Tendsto (fun d : D => d.2.1 a) (p : Filter D) (𝓝 (y a)) := fun a => by
          have h2 : Tendsto (fun d : D => StrongDual.toWeakDual d.2.1) (p : Filter D) (𝓝 z) := hz
          exact ((WeakDual.eval_continuous a).tendsto z).comp h2
        have hlim : ∀ m, Tendsto (fun d : D => ‖d.2.1 (f (d.1 + s m))‖) (p : Filter D)
            (𝓝 ‖y (f (t₀ + s m))‖) := by
          intro m
          refine Tendsto.norm ?_
          have h1 : Tendsto (fun d : D => d.2.1 (f (d.1 + s m)) - d.2.1 (f (t₀ + s m)))
              (p : Filter D) (𝓝 0) := by
            have h2 : Tendsto (fun d : D => ‖f (d.1 + s m) - f (t₀ + s m)‖) (p : Filter D)
                (𝓝 0) := by
              rw [← tendsto_iff_norm_sub_tendsto_zero]
              exact (f.continuous.tendsto _).comp (ht.add_const (s m))
            refine squeeze_zero_norm (fun d => ?_) h2
            rw [← map_sub]
            refine (d.2.1.le_opNorm _).trans ?_
            have := mul_le_mul_of_nonneg_right d.2.2 (norm_nonneg (f (d.1 + s m) - f (t₀ + s m)))
            linarith
          have h3 := h1.add (hy (f (t₀ + s m)))
          simpa using h3
        obtain ⟨R, hR⟩ := tentB_weakly_null hK hw hn y (show 0 < ε' / 2 by positivity)
        refine hAinf ((Set.finite_Iio ⌈R + |t₀|⌉₊).subset fun m hm => ?_)
        by_contra hge
        rw [Set.mem_Iio, not_lt] at hge
        have h1 : R + |t₀| ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hge)
        have h2 := hs2 m
        have h3 : R ≤ |t₀ + s m| := by
          have h4 := abs_sub_abs_le_abs_sub (s m) (-t₀)
          rw [abs_neg, sub_neg_eq_add, add_comm (s m)] at h4
          have h5 : (0 : ℝ) ≤ m := m.cast_nonneg
          linarith
        have h4 := hR _ h3
        have h5 : ε' ≤ ‖y (f (t₀ + s m))‖ := ge_of_tendsto (hlim m) hm
        linarith
      · -- unbounded case: count
        push Not at hT
        have hT' : ∀ T : ℝ, ∀ᶠ d in (p : Filter D), T < |d.1| := hT
        obtain ⟨C, hC⟩ := tentB_window hK hw hc hε'
        obtain ⟨B, hBA, hBC⟩ := hAinf.exists_subset_card_eq (C + 1)
        obtain ⟨W, hW⟩ := exists_nat_ge (∑ m ∈ B, |s m|)
        have hBW : ∀ m ∈ B, |s m| ≤ W := fun m hm =>
          (Finset.single_le_sum (f := fun m => |s m|) (fun _ _ => abs_nonneg _) hm).trans hW
        obtain ⟨T₀, hT₀⟩ := hC W
        have hall : ∀ᶠ d in (p : Filter D), ∀ m ∈ B, ε' ≤ ‖d.2.1 (f (d.1 + s m))‖ := by
          rw [Finset.eventually_all]
          exact fun m hm => hBA hm
        obtain ⟨d, hd1, hd2⟩ := (hall.and (hT' (max T₀ (W + 1)))).exists
        have h1 := (le_max_left T₀ ((W : ℝ) + 1)).trans hd2.le
        have h2 := (le_max_right T₀ ((W : ℝ) + 1)).trans hd2.le
        rcases abs_cases d.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have := hT₀ d.1 (by rw [ha] at h1; exact h1) d.2.1 d.2.2 (B.image s)
            (fun a ha => by
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
              exact hBW m hm)
            (fun a ha b hb hab => by
              obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 ha
              obtain ⟨m', _, rfl⟩ := Finset.mem_image.1 hb
              exact hsep m m' fun h => hab (by rw [h]))
            (fun a ha => by
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
              exact hd1 m hm)
          rw [Finset.card_image_of_injective _ hsinj, hBC] at this
          omega
        · obtain ⟨m, hm⟩ : B.Nonempty := by rw [← Finset.card_pos, hBC]; omega
          have h3 := hd1 m hm
          have h4 : d.1 + s m < -1 ∨ d.1 + s m = -1 := by
            have := le_abs_self (s m)
            have := hBW m hm
            rw [ha] at h2 hd2
            rcases lt_or_eq_of_le h2 with h | h
            · left; linarith
            · have h5 := lt_of_le_of_lt (le_max_right T₀ ((W : ℝ) + 1)) hd2
              left; linarith
          rcases h4 with h4 | h4
          · rw [show f (d.1 + s m) = 0 from tentB_neg hK hw h4, map_zero, norm_zero] at h3
            linarith
          · have h5 := lt_of_le_of_lt (le_max_right T₀ ((W : ℝ) + 1)) hd2
            rw [ha] at h5
            have := le_abs_self (s m)
            have := hBW m hm
            linarith)
    (show 0 < ε / (2 * M) by positivity)
  choose θ hθ1 hθ2 using fun i => RCLike.exists_norm_eq_mul_self (Φ (tr (s (n i)) f))
  let g : ℝ →ᵇ X := ∑ i ∈ T, ((c i : ℝ) : 𝕜) • θ i • tr (s (n i)) f
  have hg : ‖g‖ ≤ ε / (2 * M) := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro t
    obtain ⟨y, hy1, hy2⟩ := exists_dual_vector'' 𝕜 (g t)
    have h1 : ‖g t‖ = ‖y (g t)‖ := by rw [hy2, RCLike.norm_ofReal, abs_norm]
    rw [h1]
    have h2 : g t = ∑ i ∈ T, ((c i : ℝ) : 𝕜) • θ i • f (t + s (n i)) := by
      simp only [g, FunLike.coe_sum, Finset.sum_apply]
      rfl
    rw [h2, map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) (hsmall (t, ⟨y, hy1⟩))
    rw [map_smul, map_smul, norm_smul, norm_smul, hθ1, one_mul, RCLike.norm_ofReal,
      abs_of_nonneg (hc0 i hi)]
  have hΦg : ε ≤ ‖Φ g‖ := by
    have h1 : Φ g = ((∑ i ∈ T, c i * ‖Φ (tr (s (n i)) f)‖ : ℝ) : 𝕜) := by
      simp only [g, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = ((c i * ‖Φ (tr (s (n i)) f)‖ : ℝ) : 𝕜)
      rw [RCLike.ofReal_mul, hθ2 i]
    have h2 : ε ≤ ∑ i ∈ T, c i * ‖Φ (tr (s (n i)) f)‖ := by
      calc ε = ∑ i ∈ T, c i * ε := by rw [← Finset.sum_mul, hc1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hsε (n i)).le (hc0 i hi)
    rw [h1, RCLike.norm_ofReal]
    exact h2.trans (le_abs_self _)
  have h3 := (Φ.le_opNorm g).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg Φ))
  have h4 : ‖Φ‖ * (ε / (2 * M)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : ‖Φ‖ ≤ M := by simp [M]
    nlinarith
  linarith

/-- The function is weakly almost periodic. -/
theorem tentB_wap {w : ℕ → X} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ n, ‖w n‖ ≤ K)
    (hn : ∀ y : StrongDual 𝕜 X, Tendsto (fun n => y (w n)) atTop (𝓝 0))
    (hc : ∀ ε > 0, ∃ C : ℕ, ∀ W : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ y : StrongDual 𝕜 X, ‖y‖ ≤ 1 →
        ((Finset.Icc n (n + W)).filter fun i => ε ≤ ‖y (w i)‖).card ≤ C) :
    IsWAP 𝕜 (tentB 𝕜 w hK hw) := by
  set f := tentB 𝕜 w hK hw
  let φ : ℝ → WeakSpace 𝕜 (ℝ →ᵇ X) := fun s => toWeakSpace 𝕜 (ℝ →ᵇ X) (tr s f)
  have hcont : Continuous φ := by
    have h1 : Continuous fun s : ℝ => tr s f := by
      rw [Metric.continuous_iff]
      intro s ε hε
      refine ⟨ε / (2 * K + 1), by positivity, fun s' hs => ?_⟩
      rw [Real.dist_eq, lt_div_iff₀ (by positivity)] at hs
      rw [dist_eq_norm]
      have h2 : ‖tr s' f - tr s f‖ ≤ 2 * K * |s' - s| := by
        rw [BoundedContinuousFunction.norm_le (by positivity)]
        intro t
        have := tent_lip (𝕜 := 𝕜) hK hw (t + s') (t + s)
        rw [show t + s' - (t + s) = s' - s by ring] at this
        exact this
      nlinarith [abs_nonneg (s' - s)]
    exact (toWeakSpaceCLM 𝕜 (ℝ →ᵇ X)).continuous.comp h1
  have hinj : Function.Injective (topDualPairing 𝕜 (ℝ →ᵇ X)).flip := by
    intro a b hab
    by_contra hne
    obtain ⟨y, _, hy⟩ := exists_dual_vector'' 𝕜 (a - b)
    have h1 : y a = y b := congrArg (fun k => k y) hab
    rw [map_sub, h1, sub_self] at hy
    have : ‖a - b‖ = 0 := by exact_mod_cast hy.symm
    exact hne (sub_eq_zero.1 (norm_eq_zero.1 this))
  have hlim : Tendsto φ (cocompact ℝ) (𝓝 0) := by
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto _ hinj).2 fun Φ => ?_
    have h0 : Tendsto (fun s => Φ (tr s f)) (cocompact ℝ) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨R, hR⟩ := tr_weakly_null hK hw hn hc Φ (show 0 < ε / 2 by positivity)
      filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop R] with s hs
      rw [dist_zero_right]
      have := hR s hs
      linarith
    have e : ((topDualPairing 𝕜 (ℝ →ᵇ X)).flip 0) Φ = 0 := by simp
    rw [show (0 : 𝕜) = ((topDualPairing 𝕜 (ℝ →ᵇ X)).flip 0) Φ from e.symm] at h0
    exact h0
  exact (hlim.isCompact_insert_range_of_cocompact hcont).closure_of_subset (Set.subset_insert _ _)

/-- The function is not pseudo almost periodic. -/
theorem tentB_not_pap {w : ℕ → X} {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (hw : ∀ n, ‖w n‖ ≤ K)
    (hwδ : ∀ n, δ ≤ ‖w n‖)
    (hn : ∀ y : StrongDual 𝕜 X, Tendsto (fun n => y (w n)) atTop (𝓝 0)) :
    ¬ IsPAP (tentB 𝕜 w hK hw) := by
  set f := tentB 𝕜 w hK hw
  have hfc : Continuous fun t => ‖f t‖ := f.continuous.norm
  -- the norm of `f` is not of mean zero
  have hnot : ¬ MeanZero fun t => ‖f t‖ := by
    intro hm
    have h1 := mz_shift hfc (fun _ => norm_nonneg _) (fun t => tentB_le hK hw t) (1 / 2) hm
    have h2 := mz_add hfc (hfc.comp (continuous_id.add continuous_const)) hm h1
    refine not_mz (c := δ) (hfc.add (hfc.comp (continuous_id.add continuous_const)))
      (fun t => add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ (fun t ht => ?_) h2
    have key : ∀ t : ℝ, 1 ≤ t → (1 - 2 * |t - rd t|) * δ ≤ ‖f t‖ := by
      intro t ht
      have h3 := rd_abs t
      have h4 := rd_spec t
      have h5 : (0 : ℤ) ≤ rd t := by
        have : ((-1 : ℤ) : ℝ) < rd t := by push_cast; linarith
        have : -1 < rd t := by exact_mod_cast this
        omega
      rw [tentB_apply, norm_tent, ext0, ite_eq_left h5]
      exact mul_le_mul_of_nonneg_left (hwδ _) (by linarith)
    have k1 := key t ht
    have k2 := key (t + 1 / 2) (by linarith)
    have hsum : 1 ≤ (1 - 2 * |t - rd t|) + (1 - 2 * |t + 1 / 2 - rd (t + 1 / 2)|) := by
      have e1 : rd (t + 1 / 2) = ⌊t⌋ + 1 := by
        unfold rd
        rw [show t + 1 / 2 + 1 / 2 = t + 1 by ring, Int.floor_add_one]
      have f1 := Int.floor_le t
      have f2 := Int.lt_floor_add_one t
      rcases lt_or_ge t (⌊t⌋ + 1 / 2) with h | h
      · have e2 : rd t = ⌊t⌋ := by
          unfold rd
          rw [Int.floor_eq_iff]
          constructor <;> linarith
        rw [e1, e2]
        push_cast
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · have e2 : rd t = ⌊t⌋ + 1 := by
          unfold rd
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        rw [e1, e2]
        push_cast
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        linarith
    change δ ≤ ‖f t‖ + ‖f (t + 1 / 2)‖
    have := mul_le_mul_of_nonneg_right hsum hδ.le
    nlinarith
  rintro ⟨g, φ, hg, hφ, hfg⟩
  -- the almost periodic part vanishes
  have hg0 : g = 0 := by
    ext t
    change g t = 0
    by_contra hne
    obtain ⟨y, _, hy⟩ := exists_dual_vector'' 𝕜 (g t)
    have hmz : MeanZero fun t => ‖y (g t)‖ := by
      have h1 : MeanZero fun t => ‖y (f t)‖ :=
        mz_of_tendsto (y.continuous.comp f.continuous).norm (fun _ => norm_nonneg _)
          (C := ‖y‖ * K)
          (fun t => (y.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (tentB_le hK hw t) (norm_nonneg y)))
          (fun ε hε => tentB_weakly_null hK hw hn y hε)
      have h2 : MeanZero fun t => ‖y‖ * ‖φ t‖ := by
        have := hφ.const_mul ‖y‖
        rw [mul_zero] at this
        refine this.congr fun T => ?_
        rw [intervalIntegral.integral_const_mul]
        ring
      refine mz_mono (y.continuous.comp g.continuous).norm
        ((y.continuous.comp f.continuous).norm.add (continuous_const.mul φ.continuous.norm))
        (fun _ => norm_nonneg _) (fun t => ?_)
        (mz_add (y.continuous.comp f.continuous).norm
          (continuous_const.mul φ.continuous.norm) h1 h2)
      have e : g t = f t - φ t := by rw [hfg]; simp
      rw [e, map_sub]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (y.le_opNorm _))
    have h0 := ap_mz_zero hg y hmz t
    rw [hy] at h0
    have : ‖g t‖ = 0 := by exact_mod_cast h0
    exact hne (norm_eq_zero.1 this)
  rw [hg0, zero_add] at hfg
  rw [← hfg] at hφ
  exact hnot hφ

/-- **First half.** If `X` does not have the Schur property, some weakly almost periodic function
`ℝ → X` is not pseudo almost periodic. -/
theorem exists_wap_not_pap (hX : ¬ Schur 𝕜 X) : ∃ f : ℝ →ᵇ X, IsWAP 𝕜 f ∧ ¬ IsPAP f := by
  unfold Schur at hX
  push Not at hX
  obtain ⟨x, a, hxa, hnot⟩ := hX
  -- a weakly null sequence bounded below
  have hz : ∀ y : StrongDual 𝕜 X, Tendsto (fun n => y (x n - a)) atTop (𝓝 0) := fun y => by
    simp only [map_sub]
    simpa using (hxa y).sub_const (y a)
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  obtain ⟨ψ, hψ, hψδ⟩ := extraction_of_frequently_atTop
    (P := fun n => δ ≤ dist (x n) a) (frequently_atTop.2 fun n => by
      obtain ⟨m, hm, h⟩ := hfreq n
      exact ⟨m, hm, h⟩)
  let z : ℕ → X := fun n => x (ψ n) - a
  have hzw : ∀ y : StrongDual 𝕜 X, Tendsto (fun n => y (z n)) atTop (𝓝 0) := fun y =>
    (hz y).comp hψ.tendsto_atTop
  obtain ⟨K, hK⟩ : ∃ K, ∀ n, ‖z n‖ ≤ K := by
    obtain ⟨K, hK⟩ := banach_steinhaus
      (g := fun n : ℕ => NormedSpace.inclusionInDoubleDual 𝕜 X (z n)) (fun y => by
        obtain ⟨C, hC⟩ := (hzw y).norm.bddAbove_range
        exact ⟨C, fun n => hC ⟨n, rfl⟩⟩)
    refine ⟨K, fun n => ?_⟩
    have := hK n
    rwa [show ‖NormedSpace.inclusionInDoubleDual 𝕜 X (z n)‖ = ‖z n‖ from
      (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)).norm_map (z n)] at this
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hblocks : HasBlocks 𝕜 z K := hasBlocks z hδ
    (fun n => ⟨by have := hψδ n; rwa [dist_eq_norm] at this, hK n⟩) hzw
  obtain ⟨δ', w, hδ', hwb, hwn, hwc⟩ := exists_sequence z hzw hblocks
  exact ⟨tentB 𝕜 w hK0 (fun n => (hwb n).2), tentB_wap hK0 (fun n => (hwb n).2) hwn hwc,
    tentB_not_pap hK0 hδ' (fun n => (hwb n).2) (fun n => (hwb n).1) hwn⟩

end

/-! ### Weak topology: auxiliary facts -/

section
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem pairing_injective : Function.Injective (topDualPairing 𝕜 E).flip := by
  intro a b hab
  by_contra hne
  obtain ⟨y, _, hy⟩ := exists_dual_vector'' 𝕜 (a - b)
  have h1 : y a = y b := congrArg (fun k => k y) hab
  rw [map_sub, h1, sub_self] at hy
  have : ‖a - b‖ = 0 := by exact_mod_cast hy.symm
  exact hne (sub_eq_zero.1 (norm_eq_zero.1 this))

/-- Convergence in the weak topology, spelled out. -/
theorem tendsto_weak_iff {ι : Type*} {l : Filter ι} {a : ι → WeakSpace 𝕜 E} {b : WeakSpace 𝕜 E} :
    Tendsto a l (𝓝 b) ↔
      ∀ Φ : StrongDual 𝕜 E, Tendsto (fun i => Φ ((toWeakSpace 𝕜 E).symm (a i))) l
        (𝓝 (Φ ((toWeakSpace 𝕜 E).symm b))) :=
  WeakBilin.tendsto_iff_forall_eval_tendsto _ pairing_injective

theorem continuous_functional (Φ : StrongDual 𝕜 E) :
    Continuous fun a : WeakSpace 𝕜 E => Φ ((toWeakSpace 𝕜 E).symm a) :=
  WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip Φ

/-- A closed subspace is weakly closed (Hahn-Banach). -/
theorem submodule_weakly_closed (S : Submodule 𝕜 E) (hS : IsClosed (S : Set E)) :
    IsClosed {a : WeakSpace 𝕜 E | (toWeakSpace 𝕜 E).symm a ∈ S} := by
  have : {a : WeakSpace 𝕜 E | (toWeakSpace 𝕜 E).symm a ∈ S} =
      ⋂ Φ : {Φ : StrongDual 𝕜 E // ∀ x ∈ S, Φ x = 0},
        {a : WeakSpace 𝕜 E | Φ.1 ((toWeakSpace 𝕜 E).symm a) = 0} := by
    ext a
    simp only [Set.mem_iInter]
    constructor
    · intro ha Φ
      exact Φ.2 _ ha
    · intro h
      by_contra hne
      set x := (toWeakSpace 𝕜 E).symm a
      have : IsClosed (S : Set E) := hS
      obtain ⟨y, _, hy⟩ := exists_dual_vector'' 𝕜 (S.mkQ x)
      let q : E →L[𝕜] E ⧸ S := S.mkQ.mkContinuous 1 fun z => by
        rw [one_mul]; exact Submodule.Quotient.norm_mk_le S z
      have h1 := h ⟨y.comp q, fun z hz => by
        change y (S.mkQ z) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).2 hz, map_zero]⟩
      have h2 : y (S.mkQ x) = 0 := h1
      rw [h2] at hy
      have h3 : ‖S.mkQ x‖ = 0 := by exact_mod_cast hy.symm
      exact hne ((Submodule.Quotient.mk_eq_zero S).1 (norm_eq_zero.1 h3))
  rw [this]
  exact isClosed_iInter fun Φ => isClosed_singleton.preimage (continuous_functional Φ.1)

/-- Closed balls are weakly closed. -/
theorem ball_weakly_closed (x : E) (r : ℝ) :
    IsClosed {a : WeakSpace 𝕜 E | ‖(toWeakSpace 𝕜 E).symm a - x‖ ≤ r} := by
  have : {a : WeakSpace 𝕜 E | ‖(toWeakSpace 𝕜 E).symm a - x‖ ≤ r} =
      ⋂ Φ : {Φ : StrongDual 𝕜 E // ‖Φ‖ ≤ 1},
        {a : WeakSpace 𝕜 E | ‖Φ.1 ((toWeakSpace 𝕜 E).symm a) - Φ.1 x‖ ≤ r} := by
    ext a
    simp only [Set.mem_iInter]
    constructor
    · intro ha Φ
      change ‖_‖ ≤ r
      rw [← map_sub]
      refine (Φ.1.le_opNorm _).trans ?_
      have := mul_le_mul_of_nonneg_right Φ.2 (norm_nonneg ((toWeakSpace 𝕜 E).symm a - x))
      rw [one_mul] at this
      exact this.trans ha
    · intro h
      obtain ⟨y, hy1, hy2⟩ := exists_dual_vector'' 𝕜 ((toWeakSpace 𝕜 E).symm a - x)
      have h1 : ‖y ((toWeakSpace 𝕜 E).symm a) - y x‖ ≤ r := h ⟨y, hy1⟩
      rw [← map_sub, hy2, RCLike.norm_ofReal, abs_norm] at h1
      exact h1
  rw [this]
  exact isClosed_iInter fun Φ => isClosed_le
    (((continuous_functional Φ.1).sub continuous_const).norm) continuous_const

/-- A separable subspace has a countable separating family of functionals. -/
theorem exists_separating (S : Submodule 𝕜 E) (hS : TopologicalSpace.IsSeparable (S : Set E)) :
    ∃ y : ℕ → StrongDual 𝕜 E, ∀ x ∈ S, (∀ i, y i x = 0) → x = 0 := by
  obtain ⟨c, hc, hSc⟩ := hS
  rcases c.eq_empty_or_nonempty with rfl | hne
  · rw [closure_empty] at hSc
    exact absurd (hSc S.zero_mem) (Set.notMem_empty _)
  obtain ⟨d, rfl⟩ := hc.exists_eq_range hne
  choose y hy1 hy2 using fun i => exists_dual_vector'' 𝕜 (d i)
  refine ⟨y, fun x hx h0 => ?_⟩
  by_contra hx0
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.1 (hSc hx) (‖x‖ / 2) (by positivity)
  rw [dist_eq_norm] at hi
  have h1 : ‖d i‖ ≤ ‖x - d i‖ := by
    have e : y i (d i) = - y i (x - d i) := by rw [map_sub, h0 i, zero_sub, neg_neg]
    have h2 : ‖d i‖ = ‖y i (d i)‖ := by rw [hy2, RCLike.norm_ofReal, abs_norm]
    rw [h2, e, norm_neg]
    refine ((y i).le_opNorm _).trans ?_
    have := mul_le_mul_of_nonneg_right (hy1 i) (norm_nonneg (x - d i))
    rwa [one_mul] at this
  have h3 : ‖x‖ ≤ ‖x - d i‖ + ‖d i‖ := by
    calc ‖x‖ = ‖(x - d i) + d i‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith

/-- The easy direction of the Eberlein-Šmulian theorem, in the form needed here. If a countable
family in a weakly compact set converges weakly along an ultrafilter, then a sequence of members,
chosen from prescribed large sets, converges weakly to the same limit. -/
theorem exists_weak_seq {I : Type*} [Countable I] (p : Ultrafilter I) (a : I → E) (b : E)
    (C : Set (WeakSpace 𝕜 E)) (hC : IsCompact C) (haC : ∀ i, toWeakSpace 𝕜 E (a i) ∈ C)
    (hab : ∀ Φ : StrongDual 𝕜 E, Tendsto (fun i => Φ (a i)) (p : Filter I) (𝓝 (Φ b)))
    (A : ℕ → Set I) (hA : ∀ m, ∀ᶠ i in (p : Filter I), i ∈ A m) :
    ∃ q : ℕ → I, (∀ m, q m ∈ A m) ∧
      ∀ Φ : StrongDual 𝕜 E, Tendsto (fun m => Φ (a (q m))) atTop (𝓝 (Φ b)) := by
  set S : Submodule 𝕜 E := (Submodule.span 𝕜 (Set.range a)).topologicalClosure
  have hScl : IsClosed (S : Set E) := Submodule.isClosed_topologicalClosure _
  have hSsep : TopologicalSpace.IsSeparable (S : Set E) :=
    ((Set.countable_range a).isSeparable.span (R := 𝕜)).closure
  have haS : ∀ i, a i ∈ S := fun i =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  have hSw := submodule_weakly_closed (𝕜 := 𝕜) S hScl
  have hbS : b ∈ S := by
    have h1 : Tendsto (fun i => toWeakSpace 𝕜 E (a i)) (p : Filter I) (𝓝 (toWeakSpace 𝕜 E b)) :=
      tendsto_weak_iff.2 fun Φ => hab Φ
    exact hSw.mem_of_tendsto h1 (Eventually.of_forall fun i => haS i)
  obtain ⟨y, hy⟩ := exists_separating S hSsep
  have hex : ∀ m : ℕ, ∃ i, i ∈ A m ∧ ∀ k ∈ Finset.range (m + 1),
      ‖y k (a i) - y k b‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    have h1 : ∀ᶠ i in (p : Filter I), ∀ k ∈ Finset.range (m + 1),
        ‖y k (a i) - y k b‖ < 1 / ((m : ℝ) + 1) := by
      rw [Finset.eventually_all]
      intro k _
      exact (tendsto_iff_norm_sub_tendsto_zero.1 (hab (y k))).eventually
        (eventually_lt_nhds (by positivity))
    exact ((hA m).and h1).exists
  choose q hq1 hq2 using hex
  refine ⟨q, hq1, fun Φ => ?_⟩
  by_contra hcon
  -- an ultrafilter along which `Φ (a (q m))` stays away from `Φ b`
  obtain ⟨U, hU, hcon⟩ : ∃ U ∈ 𝓝 (Φ b), ¬ ∀ᶠ m in atTop, Φ (a (q m)) ∈ U := by
    by_contra h
    push Not at h
    exact hcon fun U hU => h U hU
  have hfreq : (atTop ⊓ 𝓟 {m | Φ (a (q m)) ∉ U} : Filter ℕ).NeBot :=
    frequently_mem_iff_neBot.1 (by simpa [Filter.Frequently] using hcon)
  let V : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {m | Φ (a (q m)) ∉ U})
  have hV : (V : Filter ℕ) ≤ atTop ⊓ 𝓟 {m | Φ (a (q m)) ∉ U} := Ultrafilter.of_le _
  have hVtop : (V : Filter ℕ) ≤ atTop := hV.trans inf_le_left
  obtain ⟨z, -, hz⟩ := hC.ultrafilter_le_nhds (V.map fun m => toWeakSpace 𝕜 E (a (q m))) (by
    rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.univ_mem' fun m => haC _)
  have hzlim : Tendsto (fun m => toWeakSpace 𝕜 E (a (q m))) (V : Filter ℕ) (𝓝 z) := hz
  have hz2 := tendsto_weak_iff.1 hzlim
  set x := (toWeakSpace 𝕜 E).symm z
  have hxS : x ∈ S := hSw.mem_of_tendsto hzlim (Eventually.of_forall fun m => haS _)
  have hxb : x - b = 0 := by
    refine hy _ (S.sub_mem hxS hbS) fun k => ?_
    have h1 : Tendsto (fun m => y k (a (q m))) (V : Filter ℕ) (𝓝 (y k x)) := hz2 (y k)
    have h2 : Tendsto (fun m => y k (a (q m))) (V : Filter ℕ) (𝓝 (y k b)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h3 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) (V : Filter ℕ) (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hVtop
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
      filter_upwards [hVtop (eventually_ge_atTop k)] with m hm
      exact (hq2 m k (Finset.mem_range.2 (by omega))).le
    rw [map_sub, tendsto_nhds_unique h1 h2, sub_self]
  have hxb' : x = b := sub_eq_zero.1 hxb
  have h1 : Tendsto (fun m => Φ (a (q m))) (V : Filter ℕ) (𝓝 (Φ b)) := by
    have := hz2 Φ
    change Tendsto _ _ (𝓝 (Φ x)) at this
    rwa [hxb'] at this
  have h2 : ∀ᶠ m in (V : Filter ℕ), Φ (a (q m)) ∈ U := h1 hU
  have h3 : ∀ᶠ m in (V : Filter ℕ), Φ (a (q m)) ∉ U :=
    (hV.trans inf_le_right) (mem_principal_self _)
  obtain ⟨m, hm1, hm2⟩ := (h2.and h3).exists
  exact hm2 hm1

/-- In a space with the Schur property, subsets of weakly compact sets are totally bounded. -/
theorem schur_totallyBounded (hE : Schur 𝕜 E) (C : Set (WeakSpace 𝕜 E)) (hC : IsCompact C)
    (A : Set E) (hAC : ∀ a ∈ A, toWeakSpace 𝕜 E a ∈ C) : TotallyBounded A := by
  by_contra hnot
  rw [Metric.totallyBounded_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hnot⟩ := hnot
  -- an `ε`-separated sequence in `A`
  have hstep : ∀ F : Finset E, ∃ a ∈ A, ∀ b ∈ F, ε ≤ dist a b := by
    intro F
    have := hnot (F : Set E) F.finite_toSet
    rw [Set.not_subset] at this
    obtain ⟨a, ha, ha2⟩ := this
    refine ⟨a, ha, fun b hb => ?_⟩
    simp only [Set.mem_iUnion, not_exists, Metric.mem_ball, not_lt] at ha2
    exact ha2 b hb
  choose g hg1 hg2 using hstep
  classical
  let F : ℕ → Finset E := fun n => Nat.rec ∅ (fun _ F => insert (g F) F) n
  let a : ℕ → E := fun n => g (F n)
  have hFs : ∀ n, F (n + 1) = insert (a n) (F n) := fun n => rfl
  have hmem : ∀ m k, a m ∈ F (m + k + 1) := by
    intro m k
    induction k with
    | zero => rw [add_zero, hFs]; exact Finset.mem_insert_self _ _
    | succ k ih =>
      have : F (m + k + 1 + 1) = insert (a (m + k + 1)) (F (m + k + 1)) := hFs (m + k + 1)
      change a m ∈ F (m + k + 1 + 1)
      rw [this]
      exact Finset.mem_insert_of_mem ih
  have hsep : ∀ m n, m < n → ε ≤ dist (a n) (a m) := by
    intro m n h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact hg2 (F (m + k + 1)) (a m) (hmem m k)
  let U : Ultrafilter ℕ := hyperfilter ℕ
  obtain ⟨z, -, hz⟩ := hC.ultrafilter_le_nhds (U.map fun m => toWeakSpace 𝕜 E (a m)) (by
    rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.univ_mem' fun m => hAC _ (hg1 _))
  have hzlim : Tendsto (fun m => toWeakSpace 𝕜 E (a m)) (U : Filter ℕ) (𝓝 z) := hz
  obtain ⟨q, hq1, hq2⟩ := exists_weak_seq U a ((toWeakSpace 𝕜 E).symm z) C hC
    (fun i => hAC _ (hg1 _)) (fun Φ => tendsto_weak_iff.1 hzlim Φ) (fun m => Set.Ioi m)
    (fun m => Nat.hyperfilter_le_atTop (eventually_gt_atTop m))
  have hconv := hE (fun m => a (q m)) _ hq2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hconv (ε / 2) (by positivity)
  have h1 := hN N le_rfl
  have h2 : N < q N := hq1 N
  have h3 := hN (q N) h2.le
  have h4 : q N < q (q N) := hq1 (q N)
  have h5 := hsep _ _ h4
  have h6 := dist_triangle_right (a (q (q N))) (a (q N)) ((toWeakSpace 𝕜 E).symm z)
  linarith

end

/-! ### The Jacobs-de Leeuw-Glicksberg decomposition for one vector -/

section
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If `R` is an action of `(ℚ, +)` by linear contractions and the orbit of `f` is relatively
weakly compact, there are `g` with norm totally bounded orbit, which also lies in a weakly compact
set, and an ultrafilter along which `R_q f - R_q g` tends weakly to `0`. -/
theorem exists_ap_part (R : ℚ → E →L[𝕜] E) (hadd : ∀ q r h, R (q + r) h = R q (R r h))
    (hzero : ∀ h, R 0 h = h) (hnorm : ∀ q h, ‖R q h‖ ≤ ‖h‖) (f : E) (K : Set (WeakSpace 𝕜 E))
    (hK : IsCompact K) (hfK : ∀ q, toWeakSpace 𝕜 E (R q f) ∈ K) :
    ∃ (g : E) (p : Ultrafilter ℚ), (∀ q, toWeakSpace 𝕜 E (R q g) ∈ K) ∧
      (∀ Φ : StrongDual 𝕜 E, Tendsto (fun q => Φ (R q f - R q g)) (p : Filter ℚ) (𝓝 0)) ∧
      TotallyBounded (Set.range fun q => R q g) := by
  classical
  have hcomm : ∀ q r h, R q (R r h) = R r (R q h) := fun q r h => by
    rw [← hadd, add_comm, hadd]
  let Rw : ℚ → WeakSpace 𝕜 E → WeakSpace 𝕜 E := fun q a =>
    toWeakSpace 𝕜 E (R q ((toWeakSpace 𝕜 E).symm a))
  have hRc : ∀ q, Continuous (Rw q) := fun q => (WeakSpace.map (R q)).continuous
  have hRw : ∀ q r a, Rw q (Rw r a) = Rw (q + r) a := fun q r a => by
    simp only [Rw, LinearEquiv.symm_apply_apply, hadd]
  have hRcomm : ∀ q r a, Rw q (Rw r a) = Rw r (Rw q a) := fun q r a => by
    rw [hRw, hRw, add_comm]
  have hR0 : ∀ a, Rw 0 a = a := fun a => by
    simp only [Rw, hzero, LinearEquiv.apply_symm_apply]
  let Orb : WeakSpace 𝕜 E → Set (WeakSpace 𝕜 E) := fun a => closure (Set.range fun q => Rw q a)
  have hOrbInv : ∀ a q b, b ∈ Orb a → Rw q b ∈ Orb a := by
    intro a q b hb
    refine (hRc q).closure_preimage_subset _ ?_
    refine closure_mono ?_ hb
    rintro _ ⟨r, rfl⟩
    exact ⟨q + r, (hRw q r a).symm⟩
  let fw := toWeakSpace 𝕜 E f
  have hRwf : ∀ q, Rw q fw = toWeakSpace 𝕜 E (R q f) := fun q => by
    simp only [Rw, fw, LinearEquiv.symm_apply_apply]
  -- a minimal closed invariant set
  let 𝒮 : Set (Set (WeakSpace 𝕜 E)) :=
    {A | A.Nonempty ∧ IsClosed A ∧ (∀ q, ∀ a ∈ A, Rw q a ∈ A) ∧ A ⊆ K}
  have hOrbS : Orb fw ∈ 𝒮 := by
    refine ⟨⟨Rw 0 fw, subset_closure ⟨0, rfl⟩⟩, isClosed_closure, hOrbInv fw, ?_⟩
    refine closure_minimal ?_ hK.isClosed
    rintro _ ⟨q, rfl⟩
    change Rw q fw ∈ K
    rw [hRwf]; exact hfK q
  obtain ⟨M, hMsub, hMmin⟩ := zorn_superset_nonempty 𝒮 (by
    intro c hc hchain hcne
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.sInter_subset_of_mem hs⟩
    · have : Nonempty c := hcne.to_subtype
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (by
          intro s hs t ht
          rcases hchain.total hs ht with h | h
          · exact ⟨s, hs, subset_rfl, h⟩
          · exact ⟨t, ht, h, subset_rfl⟩)
        (fun s hs => (hc hs).1) (fun s hs => hK.of_isClosed_subset (hc hs).2.1 (hc hs).2.2.2)
        (fun s hs => (hc hs).2.1)
    · exact isClosed_sInter fun s hs => (hc hs).2.1
    · intro q a ha s hs
      exact (hc hs).2.2.1 q a (ha s hs)
    · obtain ⟨s, hs⟩ := hcne
      exact (Set.sInter_subset_of_mem hs).trans (hc hs).2.2.2) (Orb fw) hOrbS
  obtain ⟨hMne, hMcl, hMinv, hMK⟩ := hMmin.prop
  have hMc : IsCompact M := hK.of_isClosed_subset hMcl hMK
  have hMorb : ∀ a ∈ M, Orb a = M := by
    intro a ha
    have hsub : Orb a ⊆ M := closure_minimal (by rintro _ ⟨q, rfl⟩; exact hMinv q a ha) hMcl
    have hS : Orb a ∈ 𝒮 := ⟨⟨Rw 0 a, subset_closure ⟨0, rfl⟩⟩, isClosed_closure, hOrbInv a,
      hsub.trans hMK⟩
    exact subset_antisymm hsub (hMmin.le_of_le hS hsub)
  have hultra : ∀ a b, b ∈ Orb a → ∃ p : Ultrafilter ℚ,
      Tendsto (fun q => Rw q a) (p : Filter ℚ) (𝓝 b) := by
    intro a b hb
    have : (comap (fun q => Rw q a) (𝓝 b)).NeBot := by
      refine comap_neBot_iff.2 fun t ht => ?_
      obtain ⟨_, h1, ⟨q, rfl⟩⟩ := mem_closure_iff_nhds.1 hb t ht
      exact ⟨q, h1⟩
    exact ⟨Ultrafilter.of _, (map_mono (Ultrafilter.of_le _)).trans map_comap_le⟩
  -- limit functionals
  have hadj : ∀ (p : Ultrafilter ℚ) (Φ : StrongDual 𝕜 E), ∃ Ψ : StrongDual 𝕜 E, ∀ h,
      Tendsto (fun q => Φ (R q h)) (p : Filter ℚ) (𝓝 (Ψ h)) := by
    intro p Φ
    obtain ⟨z, -, hz⟩ := (WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := E) 0
      ‖Φ‖).ultrafilter_le_nhds (p.map fun q => StrongDual.toWeakDual (Φ.comp (R q))) (by
        rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
        refine Filter.univ_mem' fun q => ?_
        simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
        exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hnorm q h) (norm_nonneg Φ)))
    refine ⟨WeakDual.toStrongDual z, fun h => ?_⟩
    have h2 : Tendsto (fun q => StrongDual.toWeakDual (Φ.comp (R q))) (p : Filter ℚ) (𝓝 z) := hz
    exact ((WeakDual.eval_continuous h).tendsto z).comp h2
  -- the limit operators on `M`
  have hTex : ∀ (p : Ultrafilter ℚ) (a : M), ∃ b : M,
      Tendsto (fun q => Rw q a.1) (p : Filter ℚ) (𝓝 b.1) := by
    intro p a
    obtain ⟨b, hb, hlim⟩ := hMc.ultrafilter_le_nhds (p.map fun q => Rw q a.1) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.univ_mem' fun q => hMinv q a.1 a.2)
    exact ⟨⟨b, hb⟩, hlim⟩
  choose T hT using hTex
  let Rm : ℚ → M → M := fun q a => ⟨Rw q a.1, hMinv q a.1 a.2⟩
  have hTc : ∀ p, Continuous (T p) := by
    intro p
    refine continuous_induced_rng.2 ?_
    refine WeakBilin.continuous_of_continuous_eval _ fun Φ => ?_
    obtain ⟨Ψ, hΨ⟩ := hadj p Φ
    have e : ∀ a : M, Φ ((toWeakSpace 𝕜 E).symm (T p a).1) = Ψ ((toWeakSpace 𝕜 E).symm a.1) := by
      intro a
      refine tendsto_nhds_unique (tendsto_weak_iff.1 (hT p a) Φ) ?_
      exact hΨ _
    have h1 : Continuous fun a : M => Ψ ((toWeakSpace 𝕜 E).symm a.1) :=
      (continuous_functional Ψ).comp continuous_subtype_val
    exact (continuous_congr e).2 h1
  have hTR : ∀ p q a, T p (Rm q a) = Rm q (T p a) := by
    intro p q a
    refine Subtype.ext (tendsto_nhds_unique (hT p (Rm q a)) ?_)
    have h1 : Tendsto (fun r => Rw q (Rw r a.1)) (p : Filter ℚ) (𝓝 (Rw q (T p a).1)) :=
      ((hRc q).tendsto _).comp (hT p a)
    exact h1.congr fun r => hRcomm q r a.1
  have hTT : ∀ p r a, T p (T r a) = T r (T p a) := by
    intro p r a
    have h0 : Tendsto (fun q => Rm q a) (r : Filter ℚ) (𝓝 (T r a)) :=
      tendsto_subtype_rng.2 (hT r a)
    have h1 : Tendsto (fun q => T p (Rm q a)) (r : Filter ℚ) (𝓝 (T p (T r a))) :=
      ((hTc p).tendsto _).comp h0
    have h2 : Tendsto (fun q => T p (Rm q a)) (r : Filter ℚ) (𝓝 (T r (T p a))) := by
      simp only [hTR]
      exact tendsto_subtype_rng.2 (hT r (T p a))
    exact tendsto_nhds_unique h1 h2
  have htrans : ∀ a b : M, ∃ p, T p a = b := by
    intro a b
    obtain ⟨p, hp⟩ := hultra a.1 b.1 (by rw [hMorb a.1 a.2]; exact b.2)
    exact ⟨p, Subtype.ext (tendsto_nhds_unique (hT p a) hp)⟩
  have hinv : ∀ p, ∃ r, ∀ a, T r (T p a) = a := by
    intro p
    obtain ⟨m, hm⟩ := hMne
    obtain ⟨r, hr⟩ := htrans (T p ⟨m, hm⟩) ⟨m, hm⟩
    refine ⟨r, fun a => ?_⟩
    obtain ⟨s, rfl⟩ := htrans ⟨m, hm⟩ a
    rw [hTT p s, hTT r s, hr]
  let nd : M → M → ℝ := fun a b => ‖(toWeakSpace 𝕜 E).symm a.1 - (toWeakSpace 𝕜 E).symm b.1‖
  have hcontr : ∀ p a b, nd (T p a) (T p b) ≤ nd a b := by
    intro p a b
    have h1 : Tendsto (fun q => Rw q a.1 - Rw q b.1) (p : Filter ℚ)
        (𝓝 ((T p a).1 - (T p b).1)) := (hT p a).sub (hT p b)
    have h2 := (ball_weakly_closed (𝕜 := 𝕜) (0 : E) (nd a b)).mem_of_tendsto h1
      (Eventually.of_forall fun q => by
        change ‖(toWeakSpace 𝕜 E).symm (Rw q a.1 - Rw q b.1) - 0‖ ≤ nd a b
        rw [sub_zero, map_sub]
        simp only [Rw, LinearEquiv.symm_apply_apply]
        rw [← map_sub]
        exact hnorm q _)
    change ‖(toWeakSpace 𝕜 E).symm ((T p a).1 - (T p b).1) - 0‖ ≤ nd a b at h2
    rwa [sub_zero, map_sub] at h2
  have hiso : ∀ p a b, nd a b ≤ nd (T p a) (T p b) := by
    intro p a b
    obtain ⟨r, hr⟩ := hinv p
    have := hcontr r (T p a) (T p b)
    rwa [hr, hr] at this
  -- choose the almost periodic part
  obtain ⟨m, hm⟩ := hMne
  obtain ⟨p, hp⟩ := hultra fw m (hMsub hm)
  obtain ⟨r, hr⟩ := hinv p
  let g : M := T r ⟨m, hm⟩
  have hg : T p g = ⟨m, hm⟩ := by rw [← hr ⟨m, hm⟩, ← hTT r p]
  have hRg : ∀ q, Rw q g.1 = toWeakSpace 𝕜 E (R q ((toWeakSpace 𝕜 E).symm g.1)) := fun q => rfl
  refine ⟨(toWeakSpace 𝕜 E).symm g.1, p, fun q => ?_, fun Φ => ?_, ?_⟩
  · rw [← hRg]; exact hMK (hMinv q g.1 g.2)
  · have h1 := tendsto_weak_iff.1 hp Φ
    have h2 := tendsto_weak_iff.1 (hT p g) Φ
    rw [hg] at h2
    have h3 := h1.sub h2
    rw [sub_self] at h3
    refine h3.congr fun q => ?_
    rw [← map_sub]
    simp only [hRwf, hRg, LinearEquiv.symm_apply_apply]
  -- total boundedness by the Baire category theorem
  · rw [Metric.totallyBounded_iff]
    intro ε hε
    set S : Submodule 𝕜 E := (Submodule.span 𝕜 (Set.range fun q => R q f)).topologicalClosure
    have hScl : IsClosed (S : Set E) := Submodule.isClosed_topologicalClosure _
    have hSsep : TopologicalSpace.IsSeparable (S : Set E) :=
      ((Set.countable_range fun q => R q f).isSeparable.span (R := 𝕜)).closure
    have hMS : ∀ a : M, (toWeakSpace 𝕜 E).symm a.1 ∈ S := by
      intro a
      have h1 : Orb fw ⊆ {a : WeakSpace 𝕜 E | (toWeakSpace 𝕜 E).symm a ∈ S} := by
        refine closure_minimal ?_ (submodule_weakly_closed S hScl)
        rintro _ ⟨q, rfl⟩
        change (toWeakSpace 𝕜 E).symm (Rw q fw) ∈ S
        rw [hRwf, LinearEquiv.symm_apply_apply]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨q, rfl⟩)
      exact h1 (hMsub a.2)
    obtain ⟨c, hc, hSc⟩ := hSsep
    have hcne : c.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      rw [closure_empty] at hSc
      exact Set.notMem_empty _ (hSc S.zero_mem)
    obtain ⟨d, rfl⟩ := hc.exists_eq_range hcne
    have : CompactSpace M := isCompact_iff_compactSpace.1 hMc
    have : Nonempty M := ⟨g⟩
    let B : ℕ → Set M := fun i => {a | ‖(toWeakSpace 𝕜 E).symm a.1 - d i‖ ≤ ε / 3}
    have hBc : ∀ i, IsClosed (B i) := fun i =>
      (ball_weakly_closed (𝕜 := 𝕜) (d i) (ε / 3)).preimage continuous_subtype_val
    have hBU : ⋃ i, B i = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro a
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.1 (hSc (hMS a)) (ε / 3) (by positivity)
      rw [dist_eq_norm] at hi
      exact Set.mem_iUnion.2 ⟨i, hi.le⟩
    obtain ⟨i, v, hv⟩ := nonempty_interior_of_iUnion_of_closed hBc hBU
    choose P hP using fun a : M => htrans a v
    obtain ⟨t, -, ht⟩ := (isCompact_univ (X := M)).elim_nhds_subcover
      (fun a => T (P a) ⁻¹' interior (B i))
      (fun a _ => (isOpen_interior.preimage (hTc (P a))).mem_nhds (by
        rw [Set.mem_preimage, hP]; exact hv))
    refine ⟨(fun a : M => (toWeakSpace 𝕜 E).symm a.1) '' (t : Set M), t.finite_toSet.image _, ?_⟩
    rintro _ ⟨q, rfl⟩
    obtain ⟨a, ha, haq⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (Rm q g)))
    refine Set.mem_iUnion₂.2 ⟨_, ⟨a, ha, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : nd (Rm q g) a ≤ nd (T (P a) (Rm q g)) (T (P a) a) := hiso (P a) _ _
    have h2 : ‖(toWeakSpace 𝕜 E).symm (T (P a) (Rm q g)).1 - d i‖ ≤ ε / 3 := interior_subset haq
    have h3 : ‖(toWeakSpace 𝕜 E).symm (T (P a) a).1 - d i‖ ≤ ε / 3 := by
      rw [hP]; exact interior_subset hv
    have h4 : nd (T (P a) (Rm q g)) (T (P a) a) ≤ ε / 3 + ε / 3 := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (d i) _).trans (add_le_add h2 ?_)
      rw [norm_sub_rev]; exact h3
    have h5 : nd (Rm q g) a = ‖R q ((toWeakSpace 𝕜 E).symm g.1) - (toWeakSpace 𝕜 E).symm a.1‖ := by
      simp only [nd, Rm, hRg, LinearEquiv.symm_apply_apply]
    rw [← h5]
    linarith

end

section
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-! ### Translation operators -/

/-- Translation as a continuous linear map. -/
noncomputable def trL (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (s : ℝ) : (ℝ →ᵇ X) →L[𝕜] (ℝ →ᵇ X) :=
  LinearMap.mkContinuous
    { toFun := tr s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun f => by
    rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
    exact fun t => f.norm_coe_le_norm _

theorem trL_apply (s : ℝ) (f : ℝ →ᵇ X) : trL 𝕜 s f = tr s f := rfl

theorem tr_norm (s : ℝ) (f : ℝ →ᵇ X) : ‖tr s f‖ ≤ ‖f‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
  exact fun t => f.norm_coe_le_norm _

theorem tr_tr (s r : ℝ) (f : ℝ →ᵇ X) : tr (s + r) f = tr s (tr r f) := by
  ext t
  simp only [tr_apply, add_assoc]

/-- If the rational translates of `g` are totally bounded, so are all translates. -/
theorem totallyBounded_real {g : ℝ →ᵇ X}
    (h : TotallyBounded (Set.range fun q : ℚ => tr (q : ℝ) g)) :
    TotallyBounded (Set.range fun s : ℝ => tr s g) := by
  rw [Metric.totallyBounded_iff] at h ⊢
  intro ε hε
  obtain ⟨t, ht, hcov⟩ := h (ε / 2) (by positivity)
  refine ⟨t, ht, ?_⟩
  have hcl : IsClosed (⋃ F ∈ t, {s : ℝ | ∀ u, ‖g (u + s) - F u‖ ≤ ε / 2}) := by
    refine ht.isClosed_biUnion fun F _ => ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun u => isClosed_le ?_ continuous_const
    exact ((g.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).norm
  have hall : ∀ s : ℝ, s ∈ ⋃ F ∈ t, {s : ℝ | ∀ u, ‖g (u + s) - F u‖ ≤ ε / 2} := by
    intro s
    refine hcl.closure_subset_iff.2 ?_ (Rat.denseRange_cast s)
    rintro _ ⟨q, rfl⟩
    obtain ⟨F, hF, hd⟩ := Set.mem_iUnion₂.1 (hcov ⟨q, rfl⟩)
    refine Set.mem_iUnion₂.2 ⟨F, hF, fun u => ?_⟩
    rw [Metric.mem_ball] at hd
    have := (BoundedContinuousFunction.dist_coe_le_dist (f := tr (q : ℝ) g) (g := F) u).trans hd.le
    rwa [dist_eq_norm] at this
  rintro _ ⟨s, rfl⟩
  obtain ⟨F, hF, hs⟩ := Set.mem_iUnion₂.1 (hall s)
  refine Set.mem_iUnion₂.2 ⟨F, hF, ?_⟩
  rw [Metric.mem_ball]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).2 fun u => ?_)
    (half_lt_self hε)
  rw [dist_eq_norm]
  exact hs u

/-! ### Means of weakly null functions -/

/-- If convex combinations of translates of `h` are uniformly small, `h` has mean zero. -/
theorem mz_of_convex {h : ℝ → ℝ} (hh : Continuous h) (h0 : ∀ t, 0 ≤ h t) {C : ℝ}
    (hC : ∀ t, h t ≤ C)
    (H : ∀ ε > 0, ∃ (ι : Type) (T : Finset ι) (c : ι → ℝ) (s : ι → ℝ), (∀ i ∈ T, 0 ≤ c i) ∧
      ∑ i ∈ T, c i = 1 ∧ ∀ t, ∑ i ∈ T, c i * h (t + s i) ≤ ε) : MeanZero h := by
  have hC0 : 0 ≤ C := (h0 0).trans (hC 0)
  rw [mz_iff h0]
  intro ε hε
  obtain ⟨ι, T, c, s, hc0, hc1, hs⟩ := H (ε / 4) (by positivity)
  have hint : ∀ a b, IntervalIntegrable h volume a b := fun a b => hh.intervalIntegrable _ _
  have hb : ∀ c a : ℝ, |∫ t in c..(c + a), h t| ≤ C * |a| := fun c a => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := c + a) (f := h)
      (C := C) fun t _ => by rw [Real.norm_of_nonneg (h0 t)]; exact hC t
    simpa using this
  -- comparing the integral of `h` with that of a translate
  have hshift : ∀ T a : ℝ, (∫ t in (-T)..T, h t) ≤ (∫ t in (-T)..T, h (t + a)) + 2 * C * |a| := by
    intro T a
    have e1 : (∫ t in (-T)..T, h (t + a)) = ∫ t in (-T + a)..(T + a), h t :=
      intervalIntegral.integral_comp_add_right h a
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) (-T + a))
      (hint (-T + a) (T + a))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint (-T) T) (hint T (T + a))
    have h3 := (abs_le.1 (hb T a)).1
    have h4 := (abs_le.1 (hb (-T) a)).2
    rw [e1]
    linarith
  set A := ∑ i ∈ T, c i * (2 * C * |s i|)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * A / ε)] with R hR hRA
  have h1 : (∫ t in (-R)..R, h t) ≤ ∑ i ∈ T, c i * ((∫ t in (-R)..R, h (t + s i)) +
      2 * C * |s i|) := by
    calc (∫ t in (-R)..R, h t) = ∑ i ∈ T, c i * (∫ t in (-R)..R, h t) := by
          rw [← Finset.sum_mul, hc1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hshift R (s i)) (hc0 i hi)
  have h2 : ∑ i ∈ T, c i * ((∫ t in (-R)..R, h (t + s i)) + 2 * C * |s i|) =
      (∫ t in (-R)..R, ∑ i ∈ T, c i * h (t + s i)) + A := by
    have hi : ∀ i ∈ T, IntervalIntegrable (fun t => c i * h (t + s i)) volume (-R) R := fun i _ =>
      (continuous_const.mul (hh.comp (continuous_id.add continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hi]
    simp only [intervalIntegral.integral_const_mul, mul_add, Finset.sum_add_distrib, A]
  have h3 : (∫ t in (-R)..R, ∑ i ∈ T, c i * h (t + s i)) ≤ ε / 4 * (R - -R) := by
    have := intervalIntegral.integral_mono_on (by linarith : -R ≤ R)
      ((continuous_finsetSum T fun i _ => continuous_const.mul
        (hh.comp (continuous_id.add continuous_const))).intervalIntegrable (μ := volume) (-R) R)
      (continuous_const.intervalIntegrable (-R) R) (fun t _ => hs t)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
    exact this
  rw [div_le_iff₀ hε] at hRA
  nlinarith

/-- A uniform approximation by mean-zero functions suffices. -/
theorem mz_of_approx {h : ℝ → ℝ} (hh : Continuous h) (h0 : ∀ t, 0 ≤ h t)
    (H : ∀ ε > 0, ∃ k : ℝ → ℝ, Continuous k ∧ (∀ t, 0 ≤ k t) ∧ MeanZero k ∧
      ∀ t, h t ≤ k t + ε) : MeanZero h := by
  rw [mz_iff h0]
  intro ε hε
  obtain ⟨k, hk, hk0, hkm, hle⟩ := H (ε / 4) (by positivity)
  rw [mz_iff hk0] at hkm
  filter_upwards [hkm (ε / 4) (by positivity), eventually_gt_atTop 0] with T hT hT0
  have hi : IntervalIntegrable (fun t => k t + ε / 4) volume (-T) T :=
    (hk.add continuous_const).intervalIntegrable (-T) T
  have h1 := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
    (hh.intervalIntegrable (μ := volume) (-T) T) hi fun t _ => hle t
  rw [intervalIntegral.integral_add (hk.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul] at h1
  nlinarith

/-- If some sequence of translates of `φ` tends weakly to `0`, then `M(‖y ∘ φ‖) = 0` for every
functional `y`. -/
theorem mz_of_weak_null (φ : ℝ →ᵇ X) (s : ℕ → ℝ)
    (hs : ∀ Φ : StrongDual 𝕜 (ℝ →ᵇ X), Tendsto (fun m => Φ (tr (s m) φ)) atTop (𝓝 0))
    (y : StrongDual 𝕜 X) (hy : ‖y‖ ≤ 1) : MeanZero fun t => ‖y (φ t)‖ := by
  have hbd : ∀ t, ‖y (φ t)‖ ≤ ‖φ‖ := fun t => by
    refine (y.le_opNorm _).trans ?_
    have := mul_le_mul hy (φ.norm_coe_le_norm t) (norm_nonneg _) zero_le_one
    rwa [one_mul] at this
  refine mz_of_convex (y.continuous.comp φ.continuous).norm (fun _ => norm_nonneg _) hbd ?_
  intro ε hε
  obtain ⟨ι, T, c, n, h1, h2, h3⟩ := exists_small_convex (D := ℝ)
    (fun m t => ‖y (φ (t + s m))‖) (K := ‖φ‖) (fun _ _ => norm_nonneg _) (fun _ _ => hbd _) (by
      intro p δ hδ
      -- the functional `h ↦ lim_p y (h t)`
      obtain ⟨z, -, hz⟩ := (WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := ℝ →ᵇ X) 0
        1).ultrafilter_le_nhds (p.map fun t => StrongDual.toWeakDual
          (y.comp (BoundedContinuousFunction.evalCLM 𝕜 t))) (by
          rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
          refine Filter.univ_mem' fun t => ?_
          simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
          rw [one_mul]
          refine (y.le_opNorm _).trans ?_
          have := mul_le_mul hy (h.norm_coe_le_norm t) (norm_nonneg _) zero_le_one
          rwa [one_mul] at this)
      let Ψ : StrongDual 𝕜 (ℝ →ᵇ X) := WeakDual.toStrongDual z
      have hΨ : ∀ h : ℝ →ᵇ X, Tendsto (fun t => y (h t)) (p : Filter ℝ) (𝓝 (Ψ h)) := fun h => by
        have h2 : Tendsto (fun t => StrongDual.toWeakDual
          (y.comp (BoundedContinuousFunction.evalCLM 𝕜 t))) (p : Filter ℝ) (𝓝 z) := hz
        exact ((WeakDual.eval_continuous h).tendsto z).comp h2
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hs Ψ) δ hδ
      refine (Set.finite_Iio N).subset fun m hm => ?_
      by_contra hge
      rw [Set.mem_Iio, not_lt] at hge
      have h4 := hN m hge
      rw [dist_zero_right] at h4
      have h5 : δ ≤ ‖Ψ (tr (s m) φ)‖ := ge_of_tendsto (hΨ (tr (s m) φ)).norm hm
      linarith) hε
  exact ⟨ι, T, c, fun i => s (n i), h1, h2, h3⟩

/-- A totally bounded set is normed, up to `ε`, by finitely many functionals. -/
theorem exists_finite_norming (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {A : Set X} (hA : TotallyBounded A) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Finset X, ∃ y : X → StrongDual 𝕜 X, (∀ b, ‖y b‖ ≤ 1) ∧
      ∀ a ∈ A, ‖a‖ ≤ ∑ b ∈ Y, ‖y b a‖ + ε := by
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hA (ε / 2) (by positivity)
  choose y hy1 hy2 using fun b : X => exists_dual_vector'' 𝕜 b
  refine ⟨ht.toFinset, y, hy1, fun a ha => ?_⟩
  obtain ⟨b, hb, hab⟩ := Set.mem_iUnion₂.1 (hcov ha)
  rw [Metric.mem_ball, dist_eq_norm] at hab
  have h1 : ‖b‖ ≤ ‖y b a‖ + ‖a - b‖ := by
    have e : y b b = y b a - y b (a - b) := by rw [← map_sub, sub_sub_cancel]
    have h2 : ‖b‖ = ‖y b b‖ := by rw [hy2, RCLike.norm_ofReal, abs_norm]
    rw [h2, e]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    refine ((y b).le_opNorm _).trans ?_
    have := mul_le_mul_of_nonneg_right (hy1 b) (norm_nonneg (a - b))
    rwa [one_mul] at this
  have h3 : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    calc ‖a‖ = ‖(a - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have h4 : ‖y b a‖ ≤ ∑ b ∈ ht.toFinset, ‖y b a‖ :=
    Finset.single_le_sum (f := fun b => ‖y b a‖) (fun _ _ => norm_nonneg _)
      (ht.mem_toFinset.2 hb)
  linarith

/-- **Second half.** If `X` is a Banach space with the Schur property, every weakly almost
periodic function `ℝ → X` is pseudo almost periodic. -/
theorem pap_of_schur [CompleteSpace X] (hX : Schur 𝕜 X) (f : ℝ →ᵇ X) (hf : IsWAP 𝕜 f) :
    IsPAP f := by
  set K : Set (WeakSpace 𝕜 (ℝ →ᵇ X)) :=
    closure (Set.range fun s : ℝ => toWeakSpace 𝕜 (ℝ →ᵇ X) (tr s f))
  have hK : IsCompact K := hf
  have hfK : ∀ s : ℝ, toWeakSpace 𝕜 (ℝ →ᵇ X) (tr s f) ∈ K := fun s => subset_closure ⟨s, rfl⟩
  obtain ⟨g, p, hgK, hlim, htb⟩ := exists_ap_part (fun q : ℚ => trL 𝕜 (q : ℝ))
    (fun q r h => by rw [trL_apply, trL_apply, trL_apply, Rat.cast_add, tr_tr])
    (fun h => by ext t; simp [trL_apply]) (fun q h => tr_norm _ _) f K hK (fun q => hfK q)
  have htbR : TotallyBounded (Set.range fun s : ℝ => tr s g) := totallyBounded_real htb
  refine ⟨g, f - g, ?_, ?_, by abel⟩
  · exact htbR.closure.isCompact_of_isClosed isClosed_closure
  -- the range of `f - g` is totally bounded
  have hfr : TotallyBounded (Set.range f) := by
    refine schur_totallyBounded hX
      ((WeakSpace.map (BoundedContinuousFunction.evalCLM 𝕜 (0 : ℝ))) '' K)
      (hK.image (WeakSpace.map (BoundedContinuousFunction.evalCLM 𝕜 (0 : ℝ))).continuous) _ ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨_, hfK s, ?_⟩
    change toWeakSpace 𝕜 X (tr s f 0) = toWeakSpace 𝕜 X (f s)
    rw [tr_apply, zero_add]
  have hgr : TotallyBounded (Set.range g) := by
    have h1 := htbR.image (BoundedContinuousFunction.evalCLM 𝕜 (α := ℝ) (β := X) 0).uniformContinuous
    refine h1.subset ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨tr s g, ⟨s, rfl⟩, ?_⟩
    change tr s g 0 = g s
    rw [tr_apply, zero_add]
  have hφr : TotallyBounded (Set.range (f - g)) := by
    have cf := hfr.closure.isCompact_of_isClosed isClosed_closure
    have cg := hgr.closure.isCompact_of_isClosed isClosed_closure
    have h1 := ((cf.prod cg).image (continuous_sub (G := X))).totallyBounded
    refine h1.subset ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨(f s, g s), ⟨subset_closure ⟨s, rfl⟩, subset_closure ⟨s, rfl⟩⟩, rfl⟩
  -- a sequence of translates tending weakly to zero
  obtain ⟨q, -, hq⟩ := exists_weak_seq (𝕜 := 𝕜) p (fun q : ℚ => tr (q : ℝ) (f - g)) 0
    ((fun ab : WeakSpace 𝕜 (ℝ →ᵇ X) × WeakSpace 𝕜 (ℝ →ᵇ X) => ab.1 - ab.2) '' (K ×ˢ K))
    ((hK.prod hK).image continuous_sub)
    (fun q => ⟨(_, _), ⟨hfK q, hgK q⟩, by
      change toWeakSpace 𝕜 (ℝ →ᵇ X) (tr (q : ℝ) f) - toWeakSpace 𝕜 (ℝ →ᵇ X) (tr (q : ℝ) g) = _
      rw [← map_sub]; rfl⟩)
    (fun Φ => by
      rw [map_zero]
      exact hlim Φ) (fun _ => Set.univ) (fun _ => Filter.univ_mem' fun _ => trivial)
  have hq' : ∀ Φ : StrongDual 𝕜 (ℝ →ᵇ X),
      Tendsto (fun m => Φ (tr ((q m : ℚ) : ℝ) (f - g))) atTop (𝓝 0) := fun Φ => by
    have := hq Φ
    rwa [map_zero] at this
  refine mz_of_approx (f - g).continuous.norm (fun _ => norm_nonneg _) fun ε hε => ?_
  obtain ⟨Y, y, hy1, hy2⟩ := exists_finite_norming 𝕜 hφr hε
  refine ⟨fun t => ∑ b ∈ Y, ‖y b ((f - g) t)‖, ?_, fun t => Finset.sum_nonneg fun _ _ =>
    norm_nonneg _, ?_, fun t => hy2 _ ⟨t, rfl⟩⟩
  · exact continuous_finsetSum _ fun b _ => ((y b).continuous.comp (f - g).continuous).norm
  · exact mz_sum Y (fun b t => ‖y b ((f - g) t)‖)
      (fun b => ((y b).continuous.comp (f - g).continuous).norm)
      (fun b _ => mz_of_weak_null (f - g) (fun m => ((q m : ℚ) : ℝ)) hq' (y b) (hy1 b))

/-- **Main theorem.** For a Banach space `X`, every weakly almost periodic function `ℝ → X` is
pseudo almost periodic if and only if `X` has the Schur property. -/
theorem wap_subset_pap_iff_schur [CompleteSpace X] :
    (∀ f : ℝ →ᵇ X, IsWAP 𝕜 f → IsPAP f) ↔ Schur 𝕜 X := by
  constructor
  · intro h
    by_contra hX
    obtain ⟨f, hf, hnot⟩ := exists_wap_not_pap hX
    exact hnot (h f hf)
  · exact fun hX f hf => pap_of_schur hX f hf

end

/-! ### Consequences and non-vacuity checks -/

/-- The scalar field has the Schur property. -/
theorem schur_scalar (𝕜 : Type*) [RCLike 𝕜] : Schur 𝕜 𝕜 := fun _ _ h =>
  h (ContinuousLinearMap.id 𝕜 𝕜)

/-- A Hilbert space containing an orthonormal sequence does not have the Schur property. -/
theorem not_schur_of_orthonormal {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {e : ℕ → H} (he : Orthonormal 𝕜 e) :
    ¬ Schur 𝕜 H := by
  intro h
  have h0 := h e 0 fun y => by
    rw [map_zero]
    have h1 : ∀ n, y (e n) = inner 𝕜 ((InnerProductSpace.toDual 𝕜 H).symm y) (e n) := fun n => by
      rw [InnerProductSpace.toDual_symm_apply]
    have h2 : Summable fun n => ‖inner 𝕜 (e n) ((InnerProductSpace.toDual 𝕜 H).symm y)‖ ^ 2 :=
      he.inner_products_summable _
    have h3 := h2.tendsto_atTop_zero
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h4 : Tendsto (fun n => Real.sqrt
        (‖inner 𝕜 (e n) ((InnerProductSpace.toDual 𝕜 H).symm y)‖ ^ 2)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h3
      rwa [Real.sqrt_zero] at this
    refine h4.congr fun n => ?_
    rw [Real.sqrt_sq (norm_nonneg _), h1, norm_inner_symm]
  have h5 := h0.norm
  simp only [he.norm_eq_one, norm_zero] at h5
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h5)

/-- Corollary 2.5 of the source ("`WAP(ℝ, H) ⊂ PAP(ℝ, H)`" for complex Hilbert spaces `H`) fails
for every Hilbert space containing an orthonormal sequence. -/
theorem corollary_2_5_fails {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {e : ℕ → H} (he : Orthonormal ℂ e) :
    ∃ f : ℝ →ᵇ H, IsWAP ℂ f ∧ ¬ IsPAP f :=
  exists_wap_not_pap (not_schur_of_orthonormal he)

/-- In particular it fails for `ℓ²`. -/
theorem corollary_2_5_fails_l2 :
    ∃ f : ℝ →ᵇ lp (fun _ : ℕ => ℂ) 2, IsWAP ℂ f ∧ ¬ IsPAP f :=
  corollary_2_5_fails (e := fun n : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)) (by
    constructor
    · intro n
      rw [lp.norm_single (by norm_num), norm_one]
    · intro n m hnm
      change inner ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ))
        (lp.single (E := fun _ : ℕ => ℂ) 2 m (1 : ℂ)) = 0
      rw [lp.inner_single_left, lp.single_apply_ne _ _ _ hnm, inner_zero_right])

/-- The scalar case: `WAP(ℝ) ⊂ PAP(ℝ)`. -/
theorem scalar_case (f : ℝ →ᵇ ℂ) (hf : IsWAP ℂ f) : IsPAP f :=
  pap_of_schur (schur_scalar ℂ) f hf

end WapPap

#print axioms WapPap.wap_subset_pap_iff_schur
#print axioms WapPap.corollary_2_5_fails
#print axioms WapPap.corollary_2_5_fails_l2
#print axioms WapPap.scalar_case

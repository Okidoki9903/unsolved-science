import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

open Set Filter Metric Topology

noncomputable section
namespace PolarOmissions

abbrev Point := ℂ × ℂ

def disc : Set ℂ := ball 0 1
def input : Set Point := univ ×ˢ disc
def exterior : Set Point := {p | 1 < ‖p.2‖}
def inversion (p : Point) : Point := (p.1, p.2⁻¹)
def reciprocalFamily (f : Point → ℂ) := f ∘ inversion
def graphComplement (f : Point → ℂ) : Set Point :=
  {p | p ∈ exterior ∧ reciprocalFamily f p ≠ 0}
def fiber (f : Point → ℂ) (z : ℂ) : Set ℂ :=
  {v | (z,v) ∉ graphComplement f}

def PolynomialHull (A : Set ℂ) : Set ℂ :=
  {v | ∀ (p : Polynomial ℂ) (C : ℝ), (∀ w ∈ A, ‖p.eval w‖ ≤ C) → ‖p.eval v‖ ≤ C}

def HolomorphicHull (W L : Set Point) : Set Point :=
  {p ∈ W | ∀ (g : Point → ℂ) (C : ℝ), AnalyticOnNhd ℂ g W →
    (∀ x ∈ L, ‖g x‖ ≤ C) → ‖g p‖ ≤ C}

variable {f : Point → ℂ}

theorem norm_ne_zero_of_exterior {p : Point} (hp : p ∈ exterior) : p.2 ≠ 0 := by
  intro h
  exact (by norm_num : ¬(1:ℝ) < 0) (by simpa [exterior, h] using hp)

theorem inv_mem_disc {v : ℂ} (hv : 1 < ‖v‖) : v⁻¹ ∈ disc := by
  rw [disc, mem_ball_zero_iff, norm_inv]
  exact inv_lt_one_of_one_lt₀ hv

theorem exterior_open : IsOpen exterior := isOpen_lt continuous_const continuous_snd.norm

theorem family_analytic (hf : AnalyticOnNhd ℂ f input) :
    AnalyticOnNhd ℂ (reciprocalFamily f) exterior := by
  intro p hp
  have hmap : inversion p ∈ input := ⟨mem_univ _, inv_mem_disc hp⟩
  apply (hf _ hmap).comp
  exact analyticAt_fst.prod (analyticAt_snd.inv (norm_ne_zero_of_exterior hp))

theorem complement_open (hf : AnalyticOnNhd ℂ f input) : IsOpen (graphComplement f) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hc := (family_analytic hf p hp.1).continuousAt.eventually_ne hp.2
  filter_upwards [exterior_open.mem_nhds hp.1, hc] with q hq hne
  exact ⟨hq,hne⟩

theorem fiber_closed (hf : AnalyticOnNhd ℂ f input) (z : ℂ) : IsClosed (fiber f z) :=
  ((complement_open hf).preimage (continuous_const.prodMk continuous_id)).isClosed_compl

theorem tail_excluded (hf : AnalyticOnNhd ℂ f input) (h0 : ∀ z, f (z,0) ≠ 0) (z : ℂ) :
    ∃ R : ℝ, ∀ᶠ z' in 𝓝 z, fiber f z' ⊆ closedBall 0 R := by
  have hmem : (z,(0:ℂ)) ∈ input := ⟨mem_univ _, by simp [disc]⟩
  have hevt := (hf _ hmem).continuousAt.eventually_ne (h0 z)
  obtain ⟨ε, hε, hh⟩ := Metric.mem_nhds_iff.mp hevt
  refine ⟨max 1 ε⁻¹, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε : z ∈ ball z ε)] with z' hz'
  intro v hv
  by_contra h
  have hlt : max 1 ε⁻¹ < ‖v‖ := by simpa [mem_closedBall_zero_iff, not_le] using h
  have hvinv : ‖v⁻¹‖ < ε := by
    rw [norm_inv]
    exact (inv_lt_comm₀ (lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hlt)) hε).2 (lt_of_le_of_lt (le_max_right _ _) hlt)
  have hd : (z',v⁻¹) ∈ ball (z,0) ε := by
    rw [mem_ball, Prod.dist_eq, dist_zero_right]
    exact max_lt (mem_ball.mp hz') hvinv
  exact hv ⟨lt_of_le_of_lt (le_max_left _ _) hlt, hh hd⟩

theorem fiber_compact (hf : AnalyticOnNhd ℂ f input) (h0 : ∀ z, f (z,0) ≠ 0) (z : ℂ) :
    IsCompact (fiber f z) ∧ (fiber f z).Nonempty := by
  obtain ⟨R,hR⟩ := tail_excluded hf h0 z
  refine ⟨(isCompact_closedBall 0 R).of_isClosed_subset (fiber_closed hf z) hR.self_of_nhds, ⟨0,?_⟩⟩
  intro h
  exact (by norm_num : ¬(1:ℝ) < 0) (by simpa [exterior] using h.1)

theorem upper_semicontinuous (hf : AnalyticOnNhd ℂ f input) (h0 : ∀ z, f (z,0) ≠ 0)
    (z : ℂ) (U : Set ℂ) (hU : IsOpen U) (hz : fiber f z ⊆ U) :
    ∀ᶠ z' in 𝓝 z, fiber f z' ⊆ U := by
  obtain ⟨R,hR⟩ := tail_excluded hf h0 z
  let C : Set ℂ := closedBall 0 R \ U
  have hC : IsCompact C := (isCompact_closedBall 0 R).diff hU
  have hsubset : ({z} : Set ℂ) ×ˢ C ⊆ graphComplement f := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    have hEq : x = z := hx
    subst x
    by_contra h
    exact hv.2 (hz h)
  obtain ⟨V, D, hV, hD, hzent, hCD, hVV⟩ :=
    generalized_tube_lemma isCompact_singleton hC (complement_open hf) hsubset
  filter_upwards [hR, hV.mem_nhds (hzent (mem_singleton z))] with z' hz'b hz'V
  intro v hv
  by_contra hvU
  exact hv (hVV ⟨hz'V, hCD ⟨hz'b hv, hvU⟩⟩)

theorem exact_omitted (P : Set ℂ) (hfP : ∀ w ∈ disc, (∀ z, f (z,w) ≠ 0) ↔ w ∈ P) :
    {v | ∀ z, v ∉ fiber f z} = {v | 1 < ‖v‖ ∧ v⁻¹ ∈ P} := by
  ext v
  simp only [mem_ofPred_eq, fiber, not_not, graphComplement, exterior, reciprocalFamily,
    Function.comp_apply, inversion]
  constructor
  · intro h
    have hv := (h 0).1
    exact ⟨hv,(hfP _ (inv_mem_disc hv)).1 fun z => (h z).2⟩
  · rintro ⟨hv,hp⟩ z
    exact ⟨hv,(hfP _ (inv_mem_disc hv)).2 hp z⟩


theorem reciprocal_separates_boundary
    {W L : Set Point} {g : Point → ℂ} {p : Point}
    (hL : IsCompact L) (hLW : L ⊆ W)
    (hgn : ∀ x ∈ W, g x ≠ 0)
    (hga : AnalyticOnNhd ℂ (fun x => (g x)⁻¹) W)
    (hgp : ContinuousAt g p)
    (hH : p ∈ closure (HolomorphicHull W L)) : g p ≠ 0 := by
  have : (𝓝[HolomorphicHull W L] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hH
  obtain ⟨M,hM⟩ := hL.exists_bound_of_continuousOn (hga.continuousOn.mono hLW)
  have he : ∀ᶠ x in 𝓝[HolomorphicHull W L] p, (1:ℝ) ≤ ‖g x‖ * M := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' := hx.2 (fun q => (g q)⁻¹) M hga hM
    have hmul := mul_le_mul_of_nonneg_left hx' (norm_nonneg (g x))
    rwa [← norm_mul, mul_inv_cancel₀ (hgn x hx.1), norm_one] at hmul
  have hlim := ge_of_tendsto ((hgp.tendsto.mono_left nhdsWithin_le_nhds).norm.mul
    (tendsto_const_nhds (x := M))) he
  intro hz
  rw [hz, norm_zero, zero_mul] at hlim
  exact (by norm_num : ¬(1:ℝ) ≤ 0) hlim

theorem holomorphic_hull_closed (hf : AnalyticOnNhd ℂ f input)
    {L : Set Point} (hL : IsCompact L) (hLW : L ⊆ graphComplement f) :
    IsClosed (HolomorphicHull (graphComplement f) L) := by
  apply isClosed_of_closure_subset
  intro p hp
  let H := HolomorphicHull (graphComplement f) L
  have : (𝓝[H] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hpge : 1 ≤ ‖p.2‖ := by
    apply ge_of_tendsto (x := 𝓝[H] p) (continuous_snd.norm.continuousAt (x := p)).continuousWithinAt
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact le_of_lt hx.1.1
  have hpext : p ∈ exterior := by
    change 1 < ‖p.2‖
    by_contra! hn
    have hne : ∀ x ∈ graphComplement f, x.2 - p.2 ≠ 0 := by
      intro x hx he
      have hl : 1 < ‖x.2‖ := hx.1
      rw [sub_eq_zero.mp he] at hl
      linarith
    exact reciprocal_separates_boundary hL hLW hne
      (fun x hx => (analyticAt_snd.sub analyticAt_const).inv (hne x hx))
      (continuous_snd.sub continuous_const).continuousAt hp (sub_self _)
  have hpW : p ∈ graphComplement f := by
    refine ⟨hpext, ?_⟩
    exact reciprocal_separates_boundary hL hLW (fun _ hx => hx.2)
      (fun x hx => (family_analytic hf x hx.1).inv hx.2)
      (family_analytic hf p hpext).continuousAt hp
  refine ⟨hpW, ?_⟩
  intro g R hg hR
  apply le_of_tendsto (x := 𝓝[H] p) ((hg p hpW).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hx.2 g R hg hR

theorem holomorphic_hull_compact (hf : AnalyticOnNhd ℂ f input)
    {L : Set Point} (hL : IsCompact L) (hLW : L ⊆ graphComplement f) :
    IsCompact (HolomorphicHull (graphComplement f) L) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨holomorphic_hull_closed hf hL hLW, ?_⟩
  obtain ⟨R1,h1⟩ := hL.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨R2,h2⟩ := hL.exists_bound_of_continuousOn continuous_snd.continuousOn
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max R1 R2, ?_⟩
  intro x hx
  rw [mem_closedBall, Prod.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right]
  exact max_le_max (hx.2 Prod.fst R1 analyticOnNhd_fst h1)
    (hx.2 Prod.snd R2 analyticOnNhd_snd h2)


theorem slice_analytic (hf : AnalyticOnNhd ℂ f input) (z : ℂ) :
    AnalyticOnNhd ℂ (fun w => f (z,w)) disc := by
  intro w hw
  exact (hf (z,w) ⟨mem_univ _,hw⟩).comp (analyticAt_const.prod analyticAt_id)

theorem slice_isolated (hf : AnalyticOnNhd ℂ f input) {z w : ℂ}
    (h0 : f (z,0) ≠ 0) (hw : w ∈ disc) :
    ∀ᶠ w' in 𝓝 w, w' ≠ w → f (z,w') ≠ 0 := by
  have hs := slice_analytic hf z
  rcases (hs w hw).eventually_eq_zero_or_eventually_ne_zero with hl | hr
  · have he : EqOn (fun w => f (z,w)) (fun _ => (0:ℂ)) disc :=
      hs.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball (0:ℂ) 1).isPreconnected hw hl
    exact (h0 (he (by simp [disc]))).elim
  · simpa using (eventually_nhdsWithin_iff.mp hr)

theorem finite_outer_points (hf : AnalyticOnNhd ℂ f input) (h0 : ∀ z, f (z,0) ≠ 0)
    (z : ℂ) {R : ℝ} (hR : 1 < R) : ({v ∈ fiber f z | R ≤ ‖v‖} : Set ℂ).Finite := by
  let A : Set ℂ := {v ∈ fiber f z | R ≤ ‖v‖}
  have hA : IsCompact A :=
    (fiber_compact hf h0 z).1.inter_right (isClosed_le continuous_const continuous_norm)
  apply hA.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro v hv
  have hve : 1 < ‖v‖ := hR.trans_le hv.2
  have hvnz : v ≠ 0 := norm_ne_zero_of_exterior (p := (z,v)) hve
  have hnear := ((analyticAt_id (𝕜 := ℂ)).inv hvnz).continuousAt.eventually
    (slice_isolated hf (h0 z) (inv_mem_disc hve))
  obtain ⟨ε,hε,hεv⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨ball v ε,isOpen_ball,?_⟩
  ext w
  constructor
  · rintro ⟨hw,hwA⟩
    apply mem_singleton_iff.mpr
    by_contra hne
    have hneq : w⁻¹ ≠ v⁻¹ := fun h => hne (inv_injective h)
    have hz' := hεv hw hneq
    exact hwA.1 ⟨hR.trans_le hwA.2,hz'⟩
  · intro hw
    obtain rfl : w = v := hw
    exact ⟨mem_ball_self hε,hv⟩

theorem polynomial_hull_fiber (hf : AnalyticOnNhd ℂ f input) (h0 : ∀ z, f (z,0) ≠ 0) (z : ℂ) :
    PolynomialHull (fiber f z) = fiber f z := by
  classical
  have hsubset : fiber f z ⊆ PolynomialHull (fiber f z) := by
    intro v hv p C hb
    exact hb _ hv
  refine Set.Subset.antisymm ?_ hsubset
  intro v hv
  by_contra hvK
  have hn : 1 < ‖v‖ := (not_not.mp hvK).1
  obtain ⟨R,hR,hRv⟩ := exists_between hn
  let A : Set ℂ := {w ∈ fiber f z | R ≤ ‖w‖}
  let S := (finite_outer_points hf h0 z hR).toFinset
  let Q : Polynomial ℂ := ∏ w ∈ S, (Polynomial.X - Polynomial.C w)
  have hQev (w : ℂ) : Q.eval w = ∏ x ∈ S, (w - x) := by
    simp [Q, Polynomial.eval_prod]
  have hQv : Q.eval v ≠ 0 := by
    rw [hQev]
    apply Finset.prod_ne_zero_iff.mpr
    intro w hw hwv
    have hwa : w ∈ A := by simpa [S, A] using hw
    exact hvK ((sub_eq_zero.mp hwv).symm ▸ hwa.1)
  have hQS {w : ℂ} (hw : w ∈ A) : Q.eval w = 0 := by
    rw [hQev]
    apply Finset.prod_eq_zero (i := w)
    · simpa [S, A] using hw
    · exact sub_self w
  obtain ⟨M,hM⟩ := (fiber_compact hf h0 z).1.exists_bound_of_continuousOn Q.continuous.continuousOn
  let C := max M 1
  have hpos : 0 < ‖v‖ := zero_lt_one.trans hn
  have hqrat : 0 ≤ R / ‖v‖ := div_nonneg (zero_lt_one.trans hR).le hpos.le
  have hlrat : R / ‖v‖ < 1 := (div_lt_one hpos).2 hRv
  have hlim := (tendsto_const_nhds (x := C)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one hqrat hlrat)
  have hneigh : Iio ‖Q.eval v‖ ∈ 𝓝 (C * 0) := by
    apply isOpen_Iio.mem_nhds
    simpa using norm_pos_iff.mpr hQv
  obtain ⟨n, hn⟩ := (hlim.eventually hneigh).exists
  let T := Q * Polynomial.X ^ n
  have hc : ∀ w ∈ fiber f z, ‖T.eval w‖ ≤ C * R^n := by
    intro w hw
    rw [show T.eval w = Q.eval w * w^n by simp [T], norm_mul, norm_pow]
    by_cases hwr : R ≤ ‖w‖
    · rw [hQS ⟨hw,hwr⟩, norm_zero, zero_mul]
      positivity
    · exact mul_le_mul ((hM w hw).trans (le_max_left _ _))
        (pow_le_pow_left₀ (norm_nonneg w) (le_of_not_ge hwr) _) (by positivity)
        (zero_le_one.trans (le_max_right _ _))
  have hle := hv T (C * R^n) hc
  rw [show T.eval v = Q.eval v * v^n by simp [T], norm_mul, norm_pow] at hle
  change C * (R / ‖v‖)^n < ‖Q.eval v‖ at hn
  rw [div_pow, ←mul_div_assoc, div_lt_iff₀ (pow_pos hpos n)] at hn
  exact (not_lt_of_ge hle) hn


theorem nonconstant_fibers (P : Set ℂ) (hf : AnalyticOnNhd ℂ f input)
    (hfP : ∀ w ∈ disc, (∀ z, f (z,w) ≠ 0) ↔ w ∈ P) (hP0 : (0:ℂ) ∈ P)
    (hthin : ∀ ε > 0, ∃ w : ℂ, ‖w‖ < ε ∧ w ∉ P) :
    ∃ z₀ z₁ : ℂ, fiber f z₀ ≠ fiber f z₁ := by
  have h0d : (0:ℂ) ∈ disc := by simp [disc]
  have h0nz := (hfP _ h0d).2 hP0 0
  have he := ((slice_analytic hf 0) 0 h0d).continuousAt.eventually_ne h0nz
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨w,hw,hwn⟩ := hthin (min δ 1) (lt_min hδ zero_lt_one)
  have hwd : w ∈ disc := by
    rw [disc, mem_ball_zero_iff]
    exact hw.trans_le (min_le_right _ _)
  have hwnz : w ≠ 0 := by
    intro eq
    subst w
    exact hwn hP0
  have hwv : 1 < ‖w⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hwnz)).2 (hw.trans_le (min_le_right _ _))
  obtain ⟨z₁,hz₁⟩ : ∃ z, f (z,w) = 0 := by
    by_contra! hh
    exact hwn ((hfP _ hwd).1 hh)
  refine ⟨0,z₁,?_⟩
  intro heq
  have hmem : w⁻¹ ∈ fiber f z₁ := by
    intro hbad
    exact hbad.2 (by simpa [reciprocalFamily, inversion] using hz₁)
  have hnon : w⁻¹ ∉ fiber f 0 := by
    apply not_not.mpr
    refine ⟨hwv,?_⟩
    simpa [reciprocalFamily, inversion] using hb (mem_ball_zero_iff.mpr (hw.trans_le (min_le_left _ _)))
  exact hnon (heq.symm ▸ hmem)

/-- Eremenko's zero-omission hypothesis realizes exactly these reciprocal omissions by a
compact-valued, upper semicontinuous family with polynomially convex values and a
holomorphically convex open graph complement. -/
theorem baribeau_ransford_problem_G (P : Set ℂ)
    (hP0 : (0:ℂ) ∈ P) (hthin : ∀ ε > 0, ∃ w : ℂ, ‖w‖ < ε ∧ w ∉ P)
    (eremenko : ∃ f : Point → ℂ, AnalyticOnNhd ℂ f input ∧
      ∀ w ∈ disc, (∀ z, f (z,w) ≠ 0) ↔ w ∈ P) :
    ∃ K : ℂ → Set ℂ,
      (∀ z, (K z).Nonempty ∧ IsCompact (K z) ∧ PolynomialHull (K z) = K z) ∧
      (∀ z U, IsOpen U → K z ⊆ U → ∀ᶠ z' in 𝓝 z, K z' ⊆ U) ∧
      (let W : Set Point := {p | p.2 ∉ K p.1}
       IsOpen W ∧ ∀ L, IsCompact L → L ⊆ W → IsCompact (HolomorphicHull W L)) ∧
      (∃ z₀ z₁, K z₀ ≠ K z₁) ∧
      {v | ∀ z, v ∉ PolynomialHull (K z)} = {v | 1 < ‖v‖ ∧ v⁻¹ ∈ P} := by
  obtain ⟨f,hf,hfP⟩ := eremenko
  have h0 : ∀ z, f (z,0) ≠ 0 := (hfP 0 (by simp [disc])).2 hP0
  refine ⟨fiber f, ?_, upper_semicontinuous hf h0, ?_, nonconstant_fibers P hf hfP hP0 hthin, ?_⟩
  · intro z
    exact ⟨(fiber_compact hf h0 z).2, (fiber_compact hf h0 z).1, polynomial_hull_fiber hf h0 z⟩
  · have heq : {p : Point | p.2 ∉ fiber f p.1} = graphComplement f := by
      ext p
      simp [fiber]
    rw [heq]
    exact ⟨complement_open hf, fun _ => holomorphic_hull_compact hf⟩
  · simp_rw [polynomial_hull_fiber hf h0]
    exact exact_omitted P hfP


def exceptionInput (E : Set ℂ) : Set ℂ := insert 0 ((fun v : ℂ => v⁻¹) '' E)

theorem recover_exception_set (E : Set ℂ) (hE : ∀ v ∈ E, 1 < ‖v‖) :
    {v | 1 < ‖v‖ ∧ v⁻¹ ∈ exceptionInput E} = E := by
  ext v
  constructor
  · rintro ⟨hv,hp⟩
    have hvn : v ≠ 0 := norm_ne_zero_of_exterior (p := (0,v)) hv
    rcases (mem_insert_iff.mp hp) with hz | ⟨y, hy, heq⟩
    · exact (inv_ne_zero hvn hz).elim
    · simpa [inv_injective heq] using hy
  · intro hv
    exact ⟨hE v hv, mem_insert_of_mem _ ⟨v,hv,rfl⟩⟩

/-- A normalized prescribed omission set. An arbitrary closed polar set is first moved
away from the unit disk by an affine coordinate change. -/
theorem prescribed_omission_set (E : Set ℂ) (hE : ∀ v ∈ E, 1 < ‖v‖)
    (hthin : ∀ ε > 0, ∃ w : ℂ, ‖w‖ < ε ∧ w ∉ exceptionInput E)
    (eremenko : ∃ f : Point → ℂ, AnalyticOnNhd ℂ f input ∧
      ∀ w ∈ disc, (∀ z, f (z,w) ≠ 0) ↔ w ∈ exceptionInput E) :
    ∃ K : ℂ → Set ℂ,
      (∀ z, (K z).Nonempty ∧ IsCompact (K z) ∧ PolynomialHull (K z) = K z) ∧
      (∀ z U, IsOpen U → K z ⊆ U → ∀ᶠ z' in 𝓝 z, K z' ⊆ U) ∧
      (let W : Set Point := {p | p.2 ∉ K p.1}
       IsOpen W ∧ ∀ L, IsCompact L → L ⊆ W → IsCompact (HolomorphicHull W L)) ∧
      (∃ z₀ z₁, K z₀ ≠ K z₁) ∧
      {v | ∀ z, v ∉ PolynomialHull (K z)} = E := by
  rw [← recover_exception_set E hE] at ⊢
  exact baribeau_ransford_problem_G (exceptionInput E) (mem_insert _ _) hthin eremenko

end PolarOmissions

#print axioms PolarOmissions.prescribed_omission_set

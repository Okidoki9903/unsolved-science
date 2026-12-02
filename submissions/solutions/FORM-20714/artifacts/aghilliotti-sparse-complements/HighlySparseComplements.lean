import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

namespace SparseComplements

open Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction

abbrev Torus := AddCircle (1:ℝ)

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

noncomputable def torusHaar : ProbabilityMeasure Torus :=
  AddCircle.haarAddCircle.toProbabilityMeasure

lemma rotateMP_of_cluster {a : Torus} {μ : ProbabilityMeasure Torus}
    (hμ : MapClusterPt μ atTop
      (fun n => (empiricalMeasure (a + ·) (0:Torus) n).toProbabilityMeasure)) :
    MeasurePreserving (a + ·) μ μ := by
  have hr : Continuous (a + ·) := continuous_const.add continuous_id
  refine ⟨hr.measurable, ?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  rw [integral_map (f := fun x => g x) hr.aemeasurable g.continuous.aestronglyMeasurable]
  change (∫ t, (g.toBoundedContinuousFunction ∘ (a + ·)) t ∂(μ : Measure Torus)) =
    ∫ t, g.toBoundedContinuousFunction t ∂(μ : Measure Torus)
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hr hμ ?_
  refine tendsto_integral_comp_sub_integral_empiricalMeasure_of_isBoundedUnder (a + ·) 0
    g.toBoundedContinuousFunction ?_
  exact g.toBoundedContinuousFunction.isBounded_range.subset (range_comp_subset_range ..)

noncomputable def shiftInvariant (μ : Measure Torus) : AddSubgroup Torus where
  carrier := {x | Measure.map (x + ·) μ = μ}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change Measure.map (a + ·) μ = μ at ha
    change Measure.map (b + ·) μ = μ at hb
    change Measure.map ((a+b) + ·) μ = μ
    have cm (x : Torus) : Measurable (x + ·) := measurable_const.add measurable_id
    rw [show ((a+b) + ·) = (a + ·) ∘ (b + ·) by funext x; simp [add_assoc],
      ← Measure.map_map (cm a) (cm b), hb, ha]
  neg_mem' := by
    intro a ha
    change Measure.map (a + ·) μ = μ at ha
    change Measure.map (-a + ·) μ = μ
    have cm (x : Torus) : Measurable (x + ·) := measurable_const.add measurable_id
    rw [← ha, Measure.map_map (cm (-a)) (cm a)]
    simpa [Function.comp_def] using ha.symm

lemma shiftInvariant_closed (μ : ProbabilityMeasure Torus) :
    IsClosed ((shiftInvariant μ : AddSubgroup Torus) : Set Torus) := by
  classical
  have hcont (g : Torus →ᵇ ℝ) : Continuous (fun a : Torus => ∫ x, g (a+x) ∂(μ:Measure Torus)) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := (μ:Measure Torus))
        (f := fun (a x : Torus) => g (a+x)) (by fun_prop) isCompact_univ)
  have hs : ((shiftInvariant μ : AddSubgroup Torus) : Set Torus) =
      ⋂ (g : Torus →ᵇ ℝ), {a | (∫ x, g (a+x) ∂(μ:Measure Torus)) = ∫ x, g x ∂(μ:Measure Torus)} := by
    ext a
    simp only [mem_iInter, mem_setOf_eq]
    change Measure.map (a + ·) μ = μ ↔ _
    have hr : Continuous (a + ·) := continuous_const.add continuous_id
    constructor
    · intro h g
      rw [← integral_map hr.aemeasurable g.continuous.aestronglyMeasurable, h]
    · intro h
      apply Measure.ext_of_integral_eq_on_compactlySupported
      intro g
      rw [integral_map (f := fun x => g x) hr.aemeasurable g.continuous.aestronglyMeasurable]
      exact h g.toBoundedContinuousFunction
  rw [hs]
  exact isClosed_iInter (fun g => isClosed_eq (hcont g) continuous_const)

lemma invariant_rotation_eq_haar (theta : ℝ) (htheta : Irrational theta)
    (μ : ProbabilityMeasure Torus) (h : MeasurePreserving ((theta : Torus) + ·) μ μ) :
    μ = torusHaar := by
  have hd : DenseRange (fun n : ℤ => n • (theta : Torus)) := by
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    simpa using htheta
  have hs : range (fun n : ℤ => n • (theta : Torus)) ⊆ shiftInvariant μ := by
    rintro _ ⟨n, rfl⟩
    exact (shiftInvariant μ).zsmul_mem h.map_eq n
  have hall : ∀ a : Torus, Measure.map (a + ·) (μ:Measure Torus) = μ := by
    intro a
    exact closure_minimal hs (shiftInvariant_closed μ) (hd a)
  letI : (μ : Measure Torus).IsAddLeftInvariant := ⟨hall⟩
  have hhaar : (torusHaar : Measure Torus) = AddCircle.haarAddCircle := rfl
  have hm := Measure.isAddInvariant_eq_smul_of_compactSpace (μ:Measure Torus) AddCircle.haarAddCircle
  have h1 := congrArg (fun (ν : Measure Torus) => ν univ) hm
  simp at h1
  apply Subtype.ext
  change (μ:Measure Torus) = AddCircle.haarAddCircle
  exact hm.trans (by rw [← h1, one_smul])

theorem orbit_weak_limit (theta : ℝ) (htheta : Irrational theta) :
    Tendsto (fun n => (empiricalMeasure ((theta:Torus) + ·) (0:Torus) n).toProbabilityMeasure)
      atTop (𝓝 torusHaar) := by
  refine tendsto_nhds_of_unique_mapClusterPt ?_
  intro μ hμ
  exact invariant_rotation_eq_haar theta htheta μ (rotateMP_of_cluster hμ)

#print axioms orbit_weak_limit


open scoped Pointwise ENNReal

noncomputable def arc (t : ℝ) : Set Torus := (fun x : ℝ => (x:Torus)) '' Icc 0 t
noncomputable def openArc (t : ℝ) : Set Torus := (fun x : ℝ => (x:Torus)) '' Ioo 0 t

lemma isCompact_arc (t : ℝ) : IsCompact (arc t) := isCompact_Icc.image (AddCircle.continuous_mk' 1)

lemma isOpen_openArc (t : ℝ) : IsOpen (openArc t) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

lemma openArc_subset_arc (t : ℝ) : openArc t ⊆ arc t :=
  image_mono Ioo_subset_Icc_self

lemma arc_zero : arc 0 = {0} := by simp [arc]

lemma arc_one : arc 1 = univ := by
  refine eq_univ_of_forall fun x => ?_
  let y := AddCircle.equivIco (1:ℝ) 0 x
  refine ⟨y, ⟨y.prop.1, ?_⟩, AddCircle.coe_equivIco⟩
  linarith [y.prop.2]

noncomputable def arcEntry (K : Set Torus) (x : Torus) : ℝ :=
  sInf (Icc 0 (1:ℝ) ∩ {s | x - (s:Torus) ∈ K})

lemma entry_attains {K : Set Torus} (hK : IsClosed K) (hex : K.Nonempty) (x : Torus) :
    arcEntry K x ∈ Icc 0 1 ∧ x - (arcEntry K x:Torus) ∈ K := by
  obtain ⟨y, hy⟩ := hex
  obtain ⟨r, hr, he⟩ := show x-y ∈ arc 1 by simp [arc_one]
  have hKc : IsClosed {s : ℝ | x - (s:Torus) ∈ K} :=
    hK.preimage (continuous_const.sub (AddCircle.continuous_mk' 1))
  have hk := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).inter_right hKc
  apply hk.sInf_mem
  exact ⟨r, hr, by simpa [he] using hy⟩

lemma entry_le_iff {K : Set Torus} (hK : IsClosed K) (hex : K.Nonempty)
    {x : Torus} {t : ℝ} :
    arcEntry K x ≤ t ↔ x ∈ K + arc t := by
  have he := entry_attains hK hex x
  constructor
  · intro ht
    exact ⟨x-(arcEntry K x:Torus), he.2, (arcEntry K x:Torus),
      ⟨arcEntry K x, ⟨he.1.1,ht⟩,rfl⟩, by simp⟩
  · rintro ⟨k,hk,_,⟨u,hu,rfl⟩,rfl⟩
    have hu' : u ≤ 1 ∨ 1 ≤ u := le_total _ _
    rcases hu' with h | h
    · have hm : u ∈ Icc 0 (1:ℝ) ∩ {s | k + (u:Torus) - (s:Torus) ∈ K} :=
        ⟨⟨hu.1,h⟩,by simpa using hk⟩
      have hbelow : BddBelow (Icc 0 (1:ℝ) ∩ {s | k + (u:Torus) - (s:Torus) ∈ K}) :=
        ⟨0,fun _ hr => hr.1.1⟩
      exact (csInf_le hbelow hm).trans hu.2
    · exact he.1.2.trans (h.trans hu.2)

lemma frontier_arcSum {K : Set Torus} (hc : IsCompact K) (t : ℝ) :
    frontier (K + arc t) ⊆ K ∪ (fun x : Torus => x + (t:Torus)) '' K := by
  intro x hx
  have hclosed := (hc.add (isCompact_arc t)).isClosed
  rw [frontier, hclosed.closure_eq] at hx
  obtain ⟨k,hk,_,⟨u,hu,rfl⟩,rfl⟩ := hx.1
  by_cases h₁ : u = 0
  · simp [h₁,hk]
  by_cases h₂ : u = t
  · exact Or.inr ⟨k,hk,by rw [h₂]⟩
  exfalso
  apply hx.2
  have ho : IsOpen ((fun y : Torus => k+y) '' openArc t) :=
    (isOpenMap_add_left k) _ (isOpen_openArc t)
  refine interior_maximal ?_ ho ?_
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨k,hk,z,openArc_subset_arc t hz,rfl⟩
  · exact ⟨(u:Torus), ⟨u,⟨lt_of_le_of_ne hu.1 (Ne.symm h₁), lt_of_le_of_ne hu.2 h₂⟩,rfl⟩,rfl⟩

lemma measure_translate (K : Set Torus) (y : Torus) :
    AddCircle.haarAddCircle ((fun x : Torus => x+y) '' K) = AddCircle.haarAddCircle K := by
  have h : ((fun x : Torus => x+y) '' K) = (fun x => x + (-y)) ⁻¹' K := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa [add_assoc] using hz
    · intro hx
      exact ⟨x + (-y), hx, by simp⟩
  rw [h, measure_preimage_add_right]

lemma arcSum_frontier_null {K : Set Torus} (hc : IsCompact K)
    (hnull : AddCircle.haarAddCircle K = 0) (t : ℝ) :
    AddCircle.haarAddCircle (frontier (K + arc t)) = 0 := by
  have hshift : AddCircle.haarAddCircle ((fun x : Torus => x + (t:Torus)) '' K) = 0 := by
    rw [measure_translate]
    exact hnull
  apply measure_mono_null (frontier_arcSum hc t)
  exact measure_union_null hnull hshift

lemma continuous_cdf_of_no_atoms (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (ProbabilityTheory.cdf μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let f := ProbabilityTheory.cdf μ
  have h₀ := f.measure_singleton x
  rw [ProbabilityTheory.measure_cdf μ, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at h₀
  rw [f.mono.continuousAt_iff_leftLim_eq_rightLim, f.rightLim_eq]
  exact le_antisymm (f.mono.leftLim_le (le_refl x)) (sub_nonpos.mp h₀)

lemma arc_density_parameter {K : Set Torus} (hc : IsCompact K) (hex : K.Nonempty)
    (hnull : AddCircle.haarAddCircle K = 0) (alpha : ℝ) (ha : alpha ∈ Icc 0 1) :
    ∃ t ∈ Icc 0 1, AddCircle.haarAddCircle.real (K + arc t) = alpha := by
  let F : ℝ → ℝ := fun t => AddCircle.haarAddCircle.real (K + arc t)
  have heq (t : ℝ) : arcEntry K ⁻¹' Iic t = K + arc t :=
    Set.ext (fun _ => entry_le_iff hc.isClosed hex)
  have hm : Measurable (arcEntry K) :=
    measurable_of_Iic (fun t => by rw [heq]; exact (hc.add (isCompact_arc t)).isClosed.measurableSet)
  let μ := AddCircle.haarAddCircle.map (arcEntry K)
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  letI : NullSingletonClass μ := ⟨fun t => by
    rw [Measure.map_apply hm (measurableSet_singleton _)]
    have hsubset : arcEntry K ⁻¹' {t} ⊆ (fun x : Torus => x + (t:Torus)) '' K := by
      intro x hx
      change arcEntry K x = t at hx
      have hxK := (entry_attains hc.isClosed hex x).2
      rw [hx] at hxK
      exact ⟨x-(t:Torus),hxK,by simp⟩
    apply measure_mono_null hsubset
    rwa [measure_translate]⟩
  have hF : F = ProbabilityTheory.cdf μ := by
    funext t
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic, heq]
    rfl
  have hcont : Continuous F := hF ▸ continuous_cdf_of_no_atoms μ
  have hzero : F 0 = 0 := by
    simp [F, arc_zero, measureReal_def, hnull]
  have hone : F 1 = 1 := by
    simp [F, arc_one, Set.add_univ hex]
  have hi : alpha ∈ F '' Icc 0 1 := by
    apply intermediate_value_Icc (by norm_num) hcont.continuousOn
    simpa [hzero, hone] using ha
  exact hi

#print axioms arc_density_parameter


open scoped BigOperators

noncomputable def fraction (A : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact (Finset.card ((Finset.range (n+1)).filter (fun k => k ∈ A)) : ℝ) / (n+1)

noncomputable def HasDensity (A : Set ℕ) (alpha : ℝ) : Prop :=
  Tendsto (fraction A) atTop (𝓝 alpha)

lemma rotation_iterate_zero (a : Torus) (k : ℕ) : (a + ·)^[k] 0 = k • a := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, succ_nsmul, add_comm]

lemma empirical_real (a : Torus) (E : Set Torus) (he : MeasurableSet E) (n : ℕ) :
    (empiricalMeasure (a + ·) 0 n).real E = fraction {k | k • a ∈ E} n := by
  classical
  let f : Torus → ℝ := E.indicator (fun _ => 1)
  have h := integral_empiricalMeasure_eq_birkhoffaverage (a + ·) 0 f n
  simp only [f, integral_indicator he, setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h]
  unfold fraction
  simp [birkhoffAverage, birkhoffSum, rotation_iterate_zero, Set.indicator,
    div_eq_mul_inv, mul_comm, NNReal.smul_def]

lemma orbit_hits_density (theta : ℝ) (htheta : Irrational theta) (E : Set Torus)
    (hE : MeasurableSet E) (hn : AddCircle.haarAddCircle (frontier E) = 0) :
    HasDensity {k | k • (theta:Torus) ∈ E} (AddCircle.haarAddCircle.real E) := by
  have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (orbit_weak_limit theta htheta) hn
  have ht := (ENNReal.tendsto_toReal (measure_ne_top AddCircle.haarAddCircle E)).comp hh
  change Tendsto (fun n => (empiricalMeasure ((theta:Torus) + ·) 0 n).real E)
    atTop (𝓝 (AddCircle.haarAddCircle.real E)) at ht
  simp_rw [empirical_real _ E hE] at ht
  exact ht

lemma fraction_mono {A C : Set ℕ} (h : A ⊆ C) (n : ℕ) : fraction A n ≤ fraction C n := by
  classical
  unfold fraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (Finset.range (n+1)).filter (fun k => k ∈ A) ⊆
      (Finset.range (n+1)).filter (fun k => k ∈ C) := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,h (Finset.mem_filter.mp hk).2⟩
  exact_mod_cast Finset.card_le_card hsub

lemma fraction_initial_error {A C : Set ℕ} {m : ℕ}
    (h : ∀ k, m ≤ k → k ∈ A → k ∈ C) (n : ℕ) :
    fraction A n ≤ fraction C n + (m:ℝ)/(n+1) := by
  classical
  unfold fraction
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show ((Finset.range (n+1)).filter (fun k => k ∈ A)).card ≤
      ((Finset.range (n+1)).filter (fun k => k ∈ C)).card + m by
    have hsub : (Finset.range (n+1)).filter (fun k => k ∈ A) ⊆
      ((Finset.range (n+1)).filter (fun k => k ∈ C)) ∪ Finset.range m := by
      intro a ha
      rw [Finset.mem_filter] at ha
      by_cases ham : m ≤ a
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha.1,h a ham ha.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    exact (Finset.card_le_card hsub).trans (by simpa using Finset.card_union_le ((Finset.range (n+1)).filter (fun k => k ∈ C)) (Finset.range m)))

lemma closedArc_union_approx {D : Set Torus} {t : ℝ} (ht : 0 < t) :
    closure D + arc t ⊆ D + arc t ∪ (closure D ∪ (fun y : Torus => y+(t:Torus)) '' closure D) := by
  rintro _ ⟨p,hp,_,⟨s,hs,rfl⟩,rfl⟩
  by_cases h₀ : s = 0
  · exact Or.inr (Or.inl (by simpa [h₀] using hp))
  by_cases h₁ : s = t
  · exact Or.inr (Or.inr ⟨p,hp,by rw [h₁]⟩)
  left
  let v := p + (s:Torus)
  have hpre : IsOpen ((fun q : Torus => v-q) ⁻¹' openArc t) :=
    (isOpen_openArc t).preimage (continuous_const.sub continuous_id)
  have hmem : p ∈ (fun q : Torus => v-q) ⁻¹' openArc t := by
    change v-p ∈ openArc t
    have hv : v-p = (s:Torus) := by simp [v]
    exact hv ▸ ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm h₀), lt_of_le_of_ne hs.2 h₁⟩,rfl⟩
  obtain ⟨q, hq, hqD⟩ := (mem_closure_iff.mp hp) _ hpre hmem
  refine ⟨q,hqD,v-q,openArc_subset_arc t hq,?_⟩
  change q + (v-q) = v
  abel

lemma eq_measure_closure_add {D : Set Torus} {t : ℝ} (ht : 0 < t)
    (hnull : AddCircle.haarAddCircle (closure D) = 0) :
    AddCircle.haarAddCircle (D + arc t) = AddCircle.haarAddCircle (closure D + arc t) := by
  apply le_antisymm (measure_mono (Set.add_subset_add subset_closure Subset.rfl))
  refine (measure_mono (closedArc_union_approx ht)).trans ?_
  refine (measure_union_le _ _).trans ?_
  have h : AddCircle.haarAddCircle (closure D ∪ (fun y : Torus => y+(t:Torus)) '' closure D) = 0 := by
    apply measure_union_null hnull
    rwa [measure_translate]
  rw [h,add_zero]

lemma finite_orbit_hulls (a : Torus) (B : Set ℕ) (t : ℝ) :
    (⋃ m : ℕ, ((fun b : ℕ => b • a) '' (B ∩ Iic m)) + arc t) = (fun b : ℕ => b • a) '' B + arc t := by
  ext x
  constructor
  · intro hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hx
    exact Set.add_subset_add (image_mono inter_subset_left) Subset.rfl hm
  · rintro ⟨_,⟨b,hb,rfl⟩,z,hz,rfl⟩
    exact mem_iUnion.mpr ⟨b, b • a, ⟨b,⟨hb,mem_Iic.mpr le_rfl⟩,rfl⟩, z,hz,rfl⟩

theorem realizes_density_of_null_rotation (B : Set ℕ) (hb : B.Nonempty)
    (theta : ℝ) (htheta : Irrational theta)
    (hnull : AddCircle.haarAddCircle (closure ((fun b : ℕ => b • (theta:Torus)) '' B)) = 0)
    (alpha : ℝ) (ha : alpha ∈ Icc 0 1) :
    ∃ A : Set ℕ, HasDensity (A+B) alpha := by
  let a : Torus := theta
  let D : Set Torus := (fun b : ℕ => b • a) '' B
  let K := closure D
  have hK : IsCompact K := isClosed_closure.isCompact
  have hnK : K.Nonempty := (hb.image _).closure
  by_cases ha₀ : alpha = 0
  · refine ⟨∅,?_⟩
    have hf : fraction ∅ = fun _ => 0 := by
      funext n
      simp [fraction]
    simpa [empty_add, HasDensity, hf, ha₀] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  obtain ⟨t, ht, hα⟩ := arc_density_parameter hK hnK hnull alpha ha
  have ht' : 0 < t := by
    by_contra! hn
    have ht0 : t = 0 := le_antisymm hn ht.1
    have hKnull : AddCircle.haarAddCircle K = 0 := hnull
    simp [ht0, arc_zero, Measure.real, hKnull] at hα
    exact ha₀ hα.symm
  let A : Set ℕ := {k | k • a ∈ arc t}
  refine ⟨A,?_⟩
  have hU : HasDensity {k : ℕ | k • a ∈ K+arc t} alpha := by
    rw [← hα]
    exact orbit_hits_density theta htheta _ (hK.add (isCompact_arc t)).isClosed.measurableSet
      (arcSum_frontier_null hK hnull t)
  have hAU : A+B ⊆ {k : ℕ | k • a ∈ K+arc t} := by
    rintro _ ⟨i,hi,j,hj,rfl⟩
    change (i+j) • a ∈ K+arc t
    have hjK : j • a ∈ K := subset_closure (show j • a ∈ D from ⟨j,hj,rfl⟩)
    refine ⟨j • a,hjK,i • a,hi,?_⟩
    rw [add_nsmul,add_comm]
  let E (m : ℕ) : Set Torus := (fun b : ℕ => b • a) '' (B∩Iic m)
  have hE (m : ℕ) : (E m).Finite :=
    ((Set.finite_Iic m).subset inter_subset_right).image _
  have hmE : Monotone (fun m => E m + arc t) := by
    intro i j hij
    exact Set.add_subset_add (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hij))) Subset.rfl
  have hEmax : Tendsto (fun m => AddCircle.haarAddCircle.real (E m+arc t)) atTop (𝓝 alpha) := by
    have hlimit := tendsto_measure_iUnion_atTop (μ := (AddCircle.haarAddCircle:Measure Torus)) hmE
    rw [finite_orbit_hulls, eq_measure_closure_add ht' hnull] at hlimit
    have htlim := (ENNReal.tendsto_toReal (measure_ne_top AddCircle.haarAddCircle (K+arc t))).comp hlimit
    change Tendsto (fun m => AddCircle.haarAddCircle.real (E m+arc t)) atTop
      (𝓝 (AddCircle.haarAddCircle.real (K+arc t))) at htlim
    rwa [hα] at htlim
  change Tendsto (fraction (A+B)) atTop (𝓝 alpha)
  rw [Metric.tendsto_atTop]
  intro eps hep
  have hne : 0 < eps/3 := by positivity
  have hEnear := (Metric.tendsto_atTop.mp hEmax) (eps/3) hne
  obtain ⟨m,hm⟩ := hEnear
  have hmap := hm m le_rfl
  rw [Real.dist_eq] at hmap
  have hmd : alpha - eps/3 < AddCircle.haarAddCircle.real (E m + arc t) := by
    linarith [(abs_lt.mp hmap).1]
  have hlower : HasDensity {k : ℕ | k • a ∈ E m+arc t}
        (AddCircle.haarAddCircle.real (E m+arc t)) := by
    exact orbit_hits_density theta htheta _
      ((hE m).isCompact.add (isCompact_arc t)).isClosed.measurableSet
      (arcSum_frontier_null (hE m).isCompact ((hE m).countable.measure_zero _) t)
  have hcut : ∀ k : ℕ, m ≤ k → k • a ∈ E m+arc t → k ∈ A+B := by
    intro k hkm hk
    obtain ⟨_,⟨b,⟨hB,hb⟩,rfl⟩,z,hz,he⟩ := hk
    have hbk : b ≤ k := hb.trans hkm
    have hav : (k-b) • a = z := by
      have hh := congrArg (fun j : ℕ => j • a) (Nat.sub_add_cancel hbk)
      rw [add_nsmul] at hh
      exact add_right_cancel (hh.trans (he.symm.trans (add_comm _ _)))
    exact ⟨k-b, by change (k-b) • a ∈ arc t; rwa [hav], b,hB,Nat.sub_add_cancel hbk⟩
  have herror : Tendsto (fun n : ℕ => (m:ℝ)/(n+1)) atTop (𝓝 0) := by
    have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
    have hden : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ hnat
    exact tendsto_const_nhds.div_atTop hden
  obtain ⟨Nᵤ,hNu⟩ := (Metric.tendsto_atTop.mp hU) (eps/3) hne
  obtain ⟨Nₗ,hNl⟩ := (Metric.tendsto_atTop.mp hlower) (eps/3) hne
  obtain ⟨Nₑ,hNe⟩ := (Metric.tendsto_atTop.mp herror) (eps/3) hne
  refine ⟨max Nᵤ (max Nₗ Nₑ), fun n hn => ?_⟩
  have huu := hNu n (by omega)
  have hll := hNl n (by omega)
  have hee := hNe n (by omega)
  rw [Real.dist_eq] at huu hll hee ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hll).1,(abs_lt.mp hee).2,
    fraction_initial_error (A := {k : ℕ | k • a ∈ E m+arc t}) (C := A+B) hcut n], by linarith [(abs_lt.mp huu).2, fraction_mono hAU n]⟩

#print axioms realizes_density_of_null_rotation

noncomputable def gridInterval (b r : ℝ) (m : ℤ) : Set ℝ :=
  Icc (((m:ℝ)-r)/b) (((m:ℝ)+r)/b)

lemma grid_nonempty {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (m : ℤ) :
    (gridInterval b r m).Nonempty :=
  nonempty_Icc.mpr (div_le_div_of_nonneg_right (by linarith) hb.le)

lemma grid_child_avoids {b c r u : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hr : 4 * b ≤ r * c) (hu : u < 1/2) (m : ℤ) (x : ℝ) :
    ∃ k : ℤ, gridInterval c u k ⊆ gridInterval b r m ∧ x ∉ gridInterval c u k := by
  let l := ((m:ℝ)-r)/b
  let v := ((m:ℝ)+r)/b
  let k : ℤ := ⌈l*c+u⌉
  have hkl : l*c+u ≤ (k:ℝ) := Int.le_ceil _
  have hku : (k:ℝ) < l*c+u+1 := Int.ceil_lt_add_one _
  have hgap : 8 ≤ (v-l)*c := by
    have hdiv : v-l = (2*r)/b := by dsimp [v,l]; ring
    rw [hdiv, div_mul_eq_mul_div, le_div_iff₀ hb]
    linarith
  have lower (i : ℤ) (hi : k ≤ i) : l ≤ ((i:ℝ)-u)/c := by
    have hi' : (k:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi
    exact (le_div_iff₀ hc).mpr (by linarith)
  have upper (i : ℤ) (hi : i ≤ k+1) : ((i:ℝ)+u)/c ≤ v := by
    have hi' : (i:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hi
    rw [div_le_iff₀ hc]
    rw [sub_mul] at hgap
    linarith
  have sub (i : ℤ) (hi : k ≤ i) (hi' : i ≤ k+1) :
      gridInterval c u i ⊆ gridInterval b r m :=
    Icc_subset_Icc (lower i hi) (upper i hi')
  by_cases hx : x ∈ gridInterval c u k
  · refine ⟨k+1, sub _ (by omega) le_rfl, ?_⟩
    intro hx'
    have hh : (((k:ℝ)+u)/c) < (((k:ℝ)+1-u)/c) :=
      div_lt_div_of_pos_right (by linarith) hc
    simp only [gridInterval, mem_Icc, Int.cast_add, Int.cast_one] at hx'
    exact (not_lt_of_ge (hx'.1.trans hx.2)) hh
  · exact ⟨k, sub _ le_rfl (by omega), hx⟩

noncomputable def gridChain (b r : ℕ → ℝ) (h : ∀ j m, ∃ k : ℤ,
    gridInterval (b (j+1)) (r (j+1)) k ⊆ gridInterval (b j) (r j) m ∧
    (∀ q ∈ (Encodable.decode (α:=ℚ) j).toList, (q:ℝ) ∉ gridInterval (b (j+1)) (r (j+1)) k)) :
    ℕ → ℤ
  | 0 => 0
  | j+1 => Classical.choose (h j (gridChain b r h j))

theorem grid_irrational (b r : ℕ → ℝ)
    (hb : ∀ j, 0 < b j) (hr : ∀ j, 0 ≤ r j ∧ r j < 1/2)
    (hg : ∀ j, 4 * b j ≤ r j * b (j+1)) :
    ∃ theta : ℝ, Irrational theta ∧ ∀ j, ∃ z : ℤ, |b j * theta - z| ≤ r j := by
  classical
  have hex (j : ℕ) (m : ℤ) : ∃ k : ℤ,
      gridInterval (b (j+1)) (r (j+1)) k ⊆ gridInterval (b j) (r j) m ∧
      (∀ q ∈ (Encodable.decode (α:=ℚ) j).toList, (q:ℝ) ∉ gridInterval (b (j+1)) (r (j+1)) k) := by
    cases h : Encodable.decode (α:=ℚ) j with
    | none =>
      obtain ⟨k,hk,_⟩ := grid_child_avoids (hb j) (hb (j+1)) (hg j) (hr (j+1)).2 m 0
      exact ⟨k,hk,by simp [h]⟩
    | some q =>
      obtain ⟨k,hk,hq⟩ := grid_child_avoids (hb j) (hb (j+1)) (hg j) (hr (j+1)).2 m q
      exact ⟨k,hk,by simpa [h] using hq⟩
  let f := gridChain b r hex
  let I := fun j => gridInterval (b j) (r j) (f j)
  have hnext (j : ℕ) := Classical.choose_spec (hex j (f j))
  have hsub (j : ℕ) : I (j+1) ⊆ I j := (hnext j).1
  obtain ⟨theta, htheta⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed I
    hsub (fun j => grid_nonempty (hb j) (hr j).1 _) isCompact_Icc (fun _ => isClosed_Icc)
  have hmem j : theta ∈ I j := mem_iInter.mp htheta j
  refine ⟨theta, ?_, ?_⟩
  · intro h
    obtain ⟨q, hq⟩ := h
    have hm : q ∈ (Encodable.decode (α:=ℚ) (Encodable.encode q)).toList := by simp
    exact (hnext (Encodable.encode q)).2 q hm (hq ▸ hmem (Encodable.encode q + 1))
  · intro j
    refine ⟨f j, abs_le.mpr ?_⟩
    have ht := hmem j
    change (((f j:ℤ):ℝ)-r j)/b j ≤ theta ∧ theta ≤ (((f j:ℤ):ℝ)+r j)/b j at ht
    have h₁ := (div_le_iff₀ (hb j)).mp ht.1
    have h₂ := (le_div_iff₀ (hb j)).mp ht.2
    constructor <;> nlinarith

#print axioms grid_irrational



theorem sparse_angle_approximations (b : ℕ → ℕ) (hb : ∀ j, 0 < b j)
    (hs : Tendsto (fun j => (b j : ℝ) / (b (j+1) : ℝ)) atTop (𝓝 0)) :
    ∃ theta : ℝ, Irrational theta ∧
      ∃ z : ℕ → ℤ, Tendsto (fun j => (b j:ℝ)*theta-z j) atTop (𝓝 0) := by
  have he : ∀ᶠ j in atTop, (b j : ℝ) / (b (j+1):ℝ) < 1/16 :=
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let bc : ℕ → ℝ := fun j => b (j+N)
  let r : ℕ → ℝ := fun j => Real.sqrt (bc j / bc (j+1))
  have hbc j : 0 < bc j := by
    dsimp [bc]
    exact_mod_cast hb (j+N)
  have hrat (j : ℕ) : 0 < bc j / bc (j+1) := div_pos (hbc _) (hbc _)
  have hratio (j : ℕ) : bc j / bc (j+1) < 1/16 := by
    simpa [bc, Nat.add_right_comm] using hN (j+N) (by omega)
  have hrt (j : ℕ) : 0 ≤ r j ∧ r j < 1/2 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    unfold r
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/2)]
    exact (hratio j).trans (by norm_num)
  have hrg (j : ℕ) : 4 * bc j ≤ r j * bc (j+1) := by
    apply (div_le_iff₀ (hbc (j+1))).mp
    rw [mul_div_assoc]
    have hsq : (r j)^2 = bc j / bc (j+1) := Real.sq_sqrt (hrat j).le
    have hlt : r j < 1/4 := by
      unfold r
      rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/4), show (1/4:ℝ)^2 = 1/16 by norm_num]
      exact hratio j
    rw [← hsq]
    nlinarith [mul_nonneg (show 0 ≤ r j from (hrt j).1) (show 0 ≤ 1-4*r j by linarith)]
  obtain ⟨theta,htheta,hz⟩ := grid_irrational bc r hbc hrt hrg
  choose z hz using hz
  refine ⟨theta, htheta, fun j => z (j-N), (tendsto_add_atTop_iff_nat N).mp ?_⟩
  simp only [Function.comp_apply, Nat.add_sub_cancel]
  have hratT : Tendsto (fun j => bc j / bc (j+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, bc, Nat.add_right_comm] using hs.comp (tendsto_add_atTop_nat (k:=N))
  have hrT : Tendsto r atTop (𝓝 0) := by
    simpa [r] using hratT.sqrt
  have ha : Tendsto (fun j => |bc j * theta - (z j:ℝ)|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrT (fun _ => abs_nonneg _) hz
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using ha)

theorem sparse_angle (b : ℕ → ℕ) (hb : ∀ j, 0 < b j)
    (hs : Tendsto (fun j => (b j : ℝ) / (b (j+1) : ℝ)) atTop (𝓝 0)) :
    ∃ theta : ℝ, Irrational theta ∧
      Tendsto (fun j => b j • (theta : AddCircle (1:ℝ))) atTop (𝓝 0) := by
  obtain ⟨theta,htheta,z,hz⟩ := sparse_angle_approximations b hb hs
  refine ⟨theta,htheta,?_⟩
  have hcoe : Continuous (fun x : ℝ => (x : AddCircle (1:ℝ))) := AddCircle.continuous_mk' _
  have hz' := (hcoe.continuousAt (x:=0)).tendsto.comp hz
  have hcheck (j : ℕ) : (↑((b j:ℝ)*theta-(z j:ℝ)) : AddCircle (1:ℝ)) = b j • (theta : AddCircle (1:ℝ)) := by
    rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul]
    have hzero : ((z j : ℝ) : AddCircle (1:ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mpr ⟨z j, by simp [zsmul_eq_mul]⟩
    rw [hzero, sub_zero]
  have hcong := hz'.congr' (Eventually.of_forall hcheck)
  simpa only [AddCircle.coe_zero] using hcong

#print axioms sparse_angle


/-- Chu's revised Question 2.1. Every nonempty highly sparse set has
an additive complement at every prescribed asymptotic density. -/
theorem chu_question_2_1 (B : Set ℕ) (hB : B.Nonempty)
    (hs : B.Finite ∨ ∃ b : ℕ → ℕ, StrictMono b ∧
      B = range b ∧ Tendsto (fun j => (b (j+1):ℝ) / (b j:ℝ)) atTop atTop)
    (alpha : ℝ) (ha : alpha ∈ Icc 0 1) :
    ∃ A : Set ℕ, HasDensity (A+B) alpha := by
  rcases hs with hfin | ⟨b,hmono,rfl,hstep⟩
  · have hθ : Irrational (Real.sqrt 2) := irrational_sqrt_two
    apply realizes_density_of_null_rotation B hB _ hθ _ alpha ha
    have hF := hfin.image (fun k : ℕ => k • ((Real.sqrt 2 : ℝ):Torus))
    rw [hF.isClosed.closure_eq]
    exact hF.countable.measure_zero _
  · have hr : Tendsto (fun j => (b j:ℝ) / (b (j+1):ℝ)) atTop (𝓝 0) := by
      have hinv := hstep.inv_tendsto_atTop
      change Tendsto (fun j => ((b (j+1):ℝ) / (b j:ℝ))⁻¹) atTop (𝓝 0) at hinv
      simpa only [inv_div] using hinv
    have hr' := hr.comp (tendsto_add_atTop_nat 1)
    obtain ⟨theta,htheta,hlim'⟩ := sparse_angle (fun j => b (j+1))
      (fun j => (Nat.zero_le _).trans_lt (hmono (Nat.zero_lt_succ j))) hr'
    have hlim : Tendsto (fun j => b j • (theta:Torus)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp hlim'
    apply realizes_density_of_null_rotation _ hB theta htheta _ alpha ha
    let f : ℕ → Torus := fun j => b j • (theta:Torus)
    rw [← range_comp]
    change AddCircle.haarAddCircle (closure (range f)) = 0
    have hK : IsCompact (insert 0 (range f)) := hlim.isCompact_insert_range
    have hsub := closure_minimal (subset_insert 0 (range f)) hK.isClosed
    exact measure_mono_null hsub (((countable_range f).insert 0).measure_zero AddCircle.haarAddCircle)

#print axioms chu_question_2_1

end SparseComplements

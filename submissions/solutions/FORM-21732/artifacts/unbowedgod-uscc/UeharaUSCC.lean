import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Polish

/-!
# Two questions of S. Uehara on spaces of upper semi-continuous multi-valued functions

Source: S. Uehara, *Spaces of upper semi-continuous multi-valued functions*, RIMS Kokyuroku 1107
(1999), 24-31, section 4 (p. 29).

For a metric space `X`, `USCC_B(X)` is the space of bounded upper semi-continuous multi-valued
functions `X → ℝ` with nonempty closed intervals as values, with the Hausdorff metric of graphs
for the metric `max (d(x,x')) |y - y'|` on `X × ℝ`.

* Question A (p. 29): "if `X` is totally bounded, locally connected and completely metrizable, is
  `USCC_B(X)` homeomorphic to `ℓ₂`?"  Answer: no (`exists_counterexample_ell2`).
* Question B (p. 29): "if `X` is compact but not locally connected, [...] for example, is
  `USCC_B(X)` homeomorphic to `Σ`?"  Answer: never (`USCCB_not_homeomorph_sigma`).
-/

open Set Filter TopologicalSpace Metric
open scoped Topology ENNReal

namespace UeharaUSCC

/-- Bounded upper semi-continuous multi-valued functions `X → ℝ` whose values are nonempty,
compact and connected (that is, closed intervals). -/
structure USCCB (X : Type*) [MetricSpace X] where
  val : X → Set ℝ
  nonempty' : ∀ x, (val x).Nonempty
  compact' : ∀ x, IsCompact (val x)
  connected' : ∀ x, IsPreconnected (val x)
  usc' : ∀ U : Set ℝ, IsOpen U → IsOpen {x | val x ⊆ U}
  bounded' : ∃ M : ℝ, ∀ x, ∀ y ∈ val x, |y| ≤ M

variable {X : Type*} [MetricSpace X]

namespace USCCB

/-- The graph of a multi-valued function. -/
def graph (φ : USCCB X) : Set (X × ℝ) := {p | p.2 ∈ φ.val p.1}

theorem isClosed_graph (φ : USCCB X) : IsClosed φ.graph := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hxy
  have hy : y ∉ φ.val x := hxy
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (φ.compact' x) isCompact_singleton
      (disjoint_singleton_right.2 hy)
  have h1 : {x' | φ.val x' ⊆ U} ×ˢ V ∈ 𝓝 (x, y) :=
    ((φ.usc' U hU).prod hV).mem_nhds ⟨hxU, hyV rfl⟩
  refine Filter.mem_of_superset h1 ?_
  rintro ⟨x', y'⟩ ⟨h, h'⟩ hmem
  exact (Set.disjoint_left.1 hUV) (h hmem) h'

/-- The graph as a point of the hyperspace of closed subsets of `X × ℝ`. -/
def toCloseds (φ : USCCB X) : Closeds (X × ℝ) := ⟨φ.graph, φ.isClosed_graph⟩

theorem toCloseds_injective : Function.Injective (toCloseds : USCCB X → Closeds (X × ℝ)) := by
  intro φ ψ h
  have h1 : φ.graph = ψ.graph := congrArg (fun A : Closeds (X × ℝ) => (A : Set (X × ℝ))) h
  have h2 : φ.val = ψ.val := by
    funext x
    ext y
    exact Set.ext_iff.1 h1 (x, y)
  cases φ; cases ψ
  cases h2
  rfl

/-- The Hausdorff (extended) metric `ρ_H` on graphs, for the metric
`ρ((x,y),(x',y')) = max (d(x,x')) |y - y'|` on `X × ℝ`. -/
noncomputable instance : EMetricSpace (USCCB X) :=
  EMetricSpace.induced toCloseds toCloseds_injective inferInstance

theorem edist_def (φ ψ : USCCB X) : edist φ ψ = hausdorffEDist φ.graph ψ.graph := rfl

/-- `ρ_H` is finite, that is, it is a genuine metric on `USCC_B(X)`. -/
theorem edist_ne_top' (φ ψ : USCCB X) : edist φ ψ ≠ ⊤ := by
  obtain ⟨M, hM⟩ := φ.bounded'
  obtain ⟨N, hN⟩ := ψ.bounded'
  have key : ∀ (φ ψ : USCCB X) (M N : ℝ), (∀ x, ∀ y ∈ φ.val x, |y| ≤ M) →
      (∀ x, ∀ y ∈ ψ.val x, |y| ≤ N) → ∀ p ∈ φ.graph, ∃ q ∈ ψ.graph,
        edist p q ≤ ENNReal.ofReal (M + N) := by
    rintro φ ψ M N hM hN ⟨x, y⟩ hp
    obtain ⟨z, hz⟩ := ψ.nonempty' x
    refine ⟨(x, z), hz, ?_⟩
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [Prod.dist_eq]
    have h1 := hM x y hp
    have h2 := hN x z hz
    have h3 : |y - z| ≤ M + N := (abs_sub y z).trans (add_le_add h1 h2)
    simp only [dist_self, Real.dist_eq]
    exact max_le ((abs_nonneg _).trans h3) h3
  rw [edist_def]
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal (M + N)) (key φ ψ M N hM hN) ?_)
  have := key ψ φ N M hN hM
  rwa [add_comm N M] at this

theorem isEmbedding_toCloseds :
    Topology.IsEmbedding (toCloseds : USCCB X → Closeds (X × ℝ)) :=
  ⟨⟨rfl⟩, toCloseds_injective⟩

/-- A single-valued bounded continuous function as an element of `USCC_B(X)`. -/
def ofFun (f : X → ℝ) (hf : Continuous f) (hb : ∃ M, ∀ x, |f x| ≤ M) : USCCB X where
  val x := {f x}
  nonempty' _ := singleton_nonempty _
  compact' _ := isCompact_singleton
  connected' _ := isPreconnected_singleton
  usc' U hU := by
    have h : {x | ({f x} : Set ℝ) ⊆ U} = f ⁻¹' U := by
      ext x
      exact singleton_subset_iff
    rw [h]
    exact hU.preimage hf
  bounded' := by
    obtain ⟨M, hM⟩ := hb
    refine ⟨M, fun x y hy => ?_⟩
    rw [mem_singleton_iff] at hy
    exact hy ▸ hM x

end USCCB

open USCCB

/-! ### The graphs of elements of `USCC_B(X)` inside the hyperspace -/

/-- Closed subsets of `X × ℝ` that are graphs of elements of `USCC_B(X)`. -/
def Good (X : Type*) [MetricSpace X] : Set (Closeds (X × ℝ)) :=
  {A | (∃ M : ℝ, ∀ p ∈ (A : Set (X × ℝ)), |p.2| ≤ M) ∧
    (∀ x, ∃ y, (x, y) ∈ (A : Set (X × ℝ))) ∧
    ∀ x, IsPreconnected {y | (x, y) ∈ (A : Set (X × ℝ))}}

/-- Upper semi-continuity is the same as closedness of the graph. -/
theorem range_toCloseds : range (toCloseds : USCCB X → Closeds (X × ℝ)) = Good X := by
  ext A
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨M, hM⟩ := φ.bounded'
    exact ⟨⟨M, fun p hp => hM p.1 p.2 hp⟩, fun x => φ.nonempty' x, fun x => φ.connected' x⟩
  · rintro ⟨⟨M, hM⟩, hne, hconn⟩
    have hfib : ∀ x, IsClosed {y | (x, y) ∈ (A : Set (X × ℝ))} := fun x =>
      A.isClosed.preimage (Continuous.prodMk_right x)
    refine ⟨⟨fun x => {y | (x, y) ∈ (A : Set (X × ℝ))}, hne, fun x => ?_, hconn, fun U hU => ?_,
      ⟨M, fun x y hy => hM _ hy⟩⟩, rfl⟩
    · refine isCompact_Icc.of_isClosed_subset (hfib x) (s := Icc (-M) M) ?_
      intro y hy
      exact abs_le.1 (hM _ hy)
    · have hcl : IsClosed (Prod.fst '' {w : X × Icc (-M) M |
          (w.1, (w.2 : ℝ)) ∈ (A : Set (X × ℝ)) ∧ (w.2 : ℝ) ∉ U}) := by
        apply isClosedMap_fst_of_compactSpace
        have hc : Continuous fun w : X × Icc (-M) M => (w.1, (w.2 : ℝ)) := by fun_prop
        exact (A.isClosed.preimage hc).inter
          (hU.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd))
      rw [← isOpen_compl_iff] at hcl
      convert hcl using 1
      ext x
      simp only [mem_ofPred_eq, mem_compl_iff, mem_image, not_exists, not_and]
      constructor
      · rintro h ⟨x', y⟩ ⟨h1, h2⟩ rfl
        exact h2 (h h1)
      · intro h y hy
        by_contra hyU
        exact h (x, ⟨y, abs_le.1 (hM _ hy)⟩) ⟨hy, hyU⟩ rfl

/-! ### Compact `X`: `USCC_B(X)` is a Baire space -/

theorem isOpen_bdd :
    IsOpen {A : Closeds (X × ℝ) | ∃ M : ℝ, ∀ p ∈ (A : Set (X × ℝ)), |p.2| ≤ M} := by
  rw [EMetric.isOpen_iff]
  rintro A ⟨M, hM⟩
  refine ⟨1, one_pos, ?_⟩
  intro B hB
  refine ⟨M + 1, fun p hp => ?_⟩
  have hB' : hausdorffEDist (B : Set (X × ℝ)) A < 1 := hB
  obtain ⟨q, hq, hpq⟩ := exists_edist_lt_of_hausdorffEDist_lt hp hB'
  have h2 : dist p q < 1 := by
    rw [edist_dist, ENNReal.ofReal_lt_one] at hpq
    exact hpq
  have h3 : |p.2 - q.2| < 1 := lt_of_le_of_lt (le_max_right _ _) h2
  have h4 := hM q hq
  rw [abs_lt] at h3
  rw [abs_le] at h4 ⊢
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- Closed sets missing a neighbourhood of a vertical line. -/
def missLine (X : Type*) [MetricSpace X] (n : ℕ) : Set (Closeds (X × ℝ)) :=
  {A | ∃ x : X, ∀ t : ℝ, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ infEDist (x, t) (A : Set (X × ℝ))}

theorem isClosed_missLine [CompactSpace X] (n : ℕ) : IsClosed (missLine X n) := by
  have h : missLine X n = Prod.fst '' {w : Closeds (X × ℝ) × X |
      ∀ t : ℝ, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ infEDist (w.2, t) (w.1 : Set (X × ℝ))} := by
    ext A
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(A, x), hx, rfl⟩
    · rintro ⟨⟨A, x⟩, hx, rfl⟩
      exact ⟨x, hx⟩
  rw [h]
  apply isClosedMap_fst_of_compactSpace
  rw [ofPred_forall]
  refine isClosed_iInter fun t => isClosed_le continuous_const ?_
  exact Closeds.continuous_infEDist.comp
    (f := fun w : Closeds (X × ℝ) × X => ((w.2, t), w.1)) (by fun_prop)

/-- Closed sets with a vertical gap over some point. -/
def gap (X : Type*) [MetricSpace X] (p q : ℝ) (k : ℕ) : Set (Closeds (X × ℝ)) :=
  {A | ∃ x : X, ∃ y ∈ Icc (-(k : ℝ)) k, ∃ z ∈ Icc (-(k : ℝ)) k,
    (x, y) ∈ (A : Set (X × ℝ)) ∧ (x, z) ∈ (A : Set (X × ℝ)) ∧ y ≤ p ∧ q ≤ z ∧
    ∀ t ∈ Icc p q, ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ infEDist (x, t) (A : Set (X × ℝ))}

theorem isClosed_gap [CompactSpace X] (p q : ℝ) (k : ℕ) : IsClosed (gap X p q k) := by
  have h : gap X p q k = Prod.fst '' {w : Closeds (X × ℝ) ×
      (X × Icc (-(k : ℝ)) k × Icc (-(k : ℝ)) k) |
      (infEDist (w.2.1, (w.2.2.1 : ℝ)) (w.1 : Set (X × ℝ)) ≤ 0 ∧
      infEDist (w.2.1, (w.2.2.2 : ℝ)) (w.1 : Set (X × ℝ)) ≤ 0) ∧
      ((w.2.2.1 : ℝ) ≤ p ∧ q ≤ (w.2.2.2 : ℝ)) ∧
      ∀ t ∈ Icc p q, ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤
        infEDist (w.2.1, t) (w.1 : Set (X × ℝ))} := by
    ext A
    constructor
    · rintro ⟨x, y, hy, z, hz, h1, h2, h3, h4, h5⟩
      exact ⟨(A, x, ⟨y, hy⟩, ⟨z, hz⟩), ⟨⟨(infEDist_zero_of_mem h1).le,
        (infEDist_zero_of_mem h2).le⟩, ⟨h3, h4⟩, h5⟩, rfl⟩
    · rintro ⟨⟨A, x, ⟨y, hy⟩, ⟨z, hz⟩⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, rfl⟩
      exact ⟨x, y, hy, z, hz,
        (mem_iff_infEDist_zero_of_closed A.isClosed).2 (le_antisymm h1 bot_le),
        (mem_iff_infEDist_zero_of_closed A.isClosed).2 (le_antisymm h2 bot_le), h3, h4, h5⟩
  rw [h]
  apply isClosedMap_fst_of_compactSpace
  have hcy : Continuous fun w : Closeds (X × ℝ) × (X × Icc (-(k : ℝ)) k × Icc (-(k : ℝ)) k) =>
      (w.2.2.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hcz : Continuous fun w : Closeds (X × ℝ) × (X × Icc (-(k : ℝ)) k × Icc (-(k : ℝ)) k) =>
      (w.2.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have h1 : Continuous fun w : Closeds (X × ℝ) × (X × Icc (-(k : ℝ)) k × Icc (-(k : ℝ)) k) =>
      infEDist (w.2.1, (w.2.2.1 : ℝ)) (w.1 : Set (X × ℝ)) :=
    Closeds.continuous_infEDist.comp (f := fun w : Closeds (X × ℝ) ×
      (X × Icc (-(k : ℝ)) k × Icc (-(k : ℝ)) k) => ((w.2.1, (w.2.2.1 : ℝ)), w.1)) (by fun_prop)
  have h2 : Continuous fun w : Closeds (X × ℝ) × (X × Icc (-(k : ℝ)) k × Icc (-(k : ℝ)) k) =>
      infEDist (w.2.1, (w.2.2.2 : ℝ)) (w.1 : Set (X × ℝ)) :=
    Closeds.continuous_infEDist.comp (f := fun w : Closeds (X × ℝ) ×
      (X × Icc (-(k : ℝ)) k × Icc (-(k : ℝ)) k) => ((w.2.1, (w.2.2.2 : ℝ)), w.1)) (by fun_prop)
  have h3 : ∀ t : ℝ, Continuous fun w : Closeds (X × ℝ) ×
      (X × Icc (-(k : ℝ)) k × Icc (-(k : ℝ)) k) => infEDist (w.2.1, t) (w.1 : Set (X × ℝ)) :=
    fun t => Closeds.continuous_infEDist.comp (f := fun w : Closeds (X × ℝ) ×
      (X × Icc (-(k : ℝ)) k × Icc (-(k : ℝ)) k) => ((w.2.1, t), w.1)) (by fun_prop)
  have h4 : IsClosed {w : Closeds (X × ℝ) × (X × Icc (-(k : ℝ)) k × Icc (-(k : ℝ)) k) |
      ∀ t ∈ Icc p q, ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤
        infEDist (w.2.1, t) (w.1 : Set (X × ℝ))} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le continuous_const (h3 t)
  exact ((isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)).inter
    (((isClosed_le hcy continuous_const).inter (isClosed_le continuous_const hcz)).inter h4)

theorem good_eq [CompactSpace X] : Good X =
    {A : Closeds (X × ℝ) | ∃ M : ℝ, ∀ p ∈ (A : Set (X × ℝ)), |p.2| ≤ M} ∩
      ((⋂ n, (missLine X n)ᶜ) ∩
        ⋂ i : {r : ℚ × ℚ // r.1 < r.2} × ℕ, (gap X i.1.1.1 i.1.1.2 i.2)ᶜ) := by
  ext A
  constructor
  · rintro ⟨hb, hne, hconn⟩
    refine ⟨hb, mem_iInter.2 fun n => ?_, mem_iInter.2 fun i => ?_⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hne x
      have := hx y
      rw [infEDist_zero_of_mem hy, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · rintro ⟨x, y, -, z, -, hy, hz, hyp, hqz, hgap⟩
      have hlt : ((i.1.1.1 : ℚ) : ℝ) < (i.1.1.2 : ℚ) := by exact_mod_cast i.1.2
      have hmem : (x, ((i.1.1.1 : ℚ) : ℝ)) ∈ (A : Set (X × ℝ)) :=
        (hconn x).ordConnected.out hy hz ⟨hyp, hlt.le.trans hqz⟩
      have := hgap _ ⟨le_rfl, hlt.le⟩
      rw [infEDist_zero_of_mem hmem, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
      have hpos : (0 : ℝ) < 1 / ((i.2 : ℝ) + 1) := by positivity
      linarith
  · rintro ⟨⟨M, hM⟩, hline, hgap⟩
    have hcpt : IsCompact (A : Set (X × ℝ)) := by
      refine (isCompact_univ.prod (isCompact_Icc (a := -M) (b := M))).of_isClosed_subset
        A.isClosed ?_
      intro p hp
      exact ⟨mem_univ _, abs_le.1 (hM p hp)⟩
    refine ⟨⟨M, hM⟩, fun x => ?_, fun x => ?_⟩
    · have hx : x ∈ closure (Prod.fst '' (A : Set (X × ℝ))) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        have hn' := mem_iInter.1 hline n
        simp only [missLine, mem_compl_iff, mem_ofPred_eq, not_exists, not_forall, not_le] at hn'
        obtain ⟨t, ht⟩ := hn' x
        obtain ⟨a, ha, hxa⟩ := infEDist_lt_iff.1 ht
        refine ⟨a.1, ⟨a, ha, rfl⟩, ?_⟩
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hxa
        exact (lt_of_le_of_lt (le_max_left _ _) hxa).trans hn
      rw [(hcpt.image continuous_fst).isClosed.closure_eq] at hx
      obtain ⟨⟨x', y⟩, h, rfl⟩ := hx
      exact ⟨y, h⟩
    · apply OrdConnected.isPreconnected
      refine ⟨fun y hy z hz t ht => ?_⟩
      by_contra htA
      have hy' : (x, y) ∈ (A : Set (X × ℝ)) := hy
      have hz' : (x, z) ∈ (A : Set (X × ℝ)) := hz
      have ht' : (x, t) ∉ (A : Set (X × ℝ)) := htA
      have hyt : y < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact ht' hy')
      have htz : t < z := lt_of_le_of_ne ht.2 (by rintro rfl; exact ht' hz')
      obtain ⟨δ, hδ, hδA⟩ := exists_real_pos_lt_infEDist_of_notMem_closure
        (by rwa [A.isClosed.closure_eq])
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (max_lt hyt (by linarith : t - δ / 2 < t))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min htz (by linarith : t < t + δ / 2))
      have hp3 := lt_of_le_of_lt (le_max_left _ _) hp1
      have hp4 := lt_of_le_of_lt (le_max_right _ _) hp1
      have hq3 := lt_of_lt_of_le hq2 (min_le_left _ _)
      have hq4 := lt_of_lt_of_le hq2 (min_le_right _ _)
      obtain ⟨k₁, hk₁⟩ := exists_nat_ge M
      obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt (half_pos hδ)
      set k := max k₁ k₂ with hk
      have hkM : M ≤ k := hk₁.trans (by exact_mod_cast le_max_left k₁ k₂)
      have hkδ : 1 / ((k : ℝ) + 1) ≤ δ / 2 := by
        refine le_trans ?_ hk₂.le
        apply one_div_le_one_div_of_le (by positivity)
        have : (k₂ : ℝ) ≤ k := by exact_mod_cast le_max_right k₁ k₂
        linarith
      have hpq : p < q := by
        have : (p : ℝ) < q := hp2.trans hq1
        exact_mod_cast this
      refine mem_iInter.1 hgap (⟨(p, q), hpq⟩, k) ⟨x, y, ?_, z, ?_, hy', hz', hp3.le, hq3.le, ?_⟩
      · have := abs_le.1 (hM _ hy')
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · have := abs_le.1 (hM _ hz')
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · intro s hs
        have hs1 : (p : ℝ) ≤ s := hs.1
        have hs2 : s ≤ (q : ℝ) := hs.2
        have hts : edist (x, t) (x, s) ≤ ENNReal.ofReal (δ / 2) := by
          rw [edist_dist]
          apply ENNReal.ofReal_le_ofReal
          rw [Prod.dist_eq]
          simp only [dist_self, Real.dist_eq]
          refine max_le (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)
        have h1 : ENNReal.ofReal δ ≤ infEDist (x, s) (A : Set (X × ℝ)) + ENNReal.ofReal (δ / 2) :=
          hδA.le.trans (infEDist_le_infEDist_add_edist.trans (by gcongr))
        have h2 : ENNReal.ofReal (δ / 2) ≤ infEDist (x, s) (A : Set (X × ℝ)) := by
          have : ENNReal.ofReal δ = ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
          rw [this] at h1
          exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1
        exact (ENNReal.ofReal_le_ofReal hkδ).trans h2

theorem isGδ_good [CompactSpace X] : IsGδ (Good X) := by
  rw [good_eq]
  exact (isOpen_bdd (X := X)).isGδ.inter
    ((IsGδ.iInter_of_isOpen fun n => (isClosed_missLine (X := X) n).isOpen_compl).inter
      (IsGδ.iInter_of_isOpen fun i => (isClosed_gap (X := X) _ _ _).isOpen_compl))

/-- A `G_δ` subset of a complete (extended) metric space is a Baire space. -/
theorem baire_of_isGδ {Y : Type*} [EMetricSpace Y] [CompleteSpace Y] {S : Set Y} (hS : IsGδ S) :
    BaireSpace S := by
  have hC : IsComplete (closure S) := isClosed_closure.isComplete
  have : CompleteSpace (closure S) := hC.completeSpace_coe
  let T : Set (closure S) := Subtype.val ⁻¹' S
  have hT : IsGδ T := hS.preimage continuous_subtype_val
  have hd : Dense T := by
    rw [Subtype.dense_iff]
    intro x hx
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 subset_closure]
  have : BaireSpace T := hT.baireSpace_of_dense hd
  let e : T ≃ₜ S :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, subset_closure x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.symm.isOpenEmbedding.baireSpace

/-- For compact `X` the space `USCC_B(X)` is a Baire space. -/
theorem baireSpace_USCCB [CompactSpace X] : BaireSpace (USCCB X) := by
  have h : BaireSpace (range (toCloseds : USCCB X → Closeds (X × ℝ))) :=
    baire_of_isGδ (by rw [range_toCloseds]; exact isGδ_good)
  exact (isEmbedding_toCloseds (X := X)).toHomeomorph.isOpenEmbedding.baireSpace

/-! ### The space `Σ` -/

/-- `⋃ₙ [-cₙ, cₙ]^ℕ` as a subspace of `ℝ^ℕ`. -/
def SigmaC (c : ℕ → ℝ) : Set (ℕ → ℝ) := {x | ∃ n, ∀ i, |x i| ≤ c n}

/-- `Σ` exactly as printed: the points of `Q = [-1,1]^ℕ` with `sup |xᵢ| < ∞`. -/
def SigmaPrinted : Set (ℕ → ℝ) :=
  {x | (∀ i, x i ∈ Icc (-1 : ℝ) 1) ∧ BddAbove (range fun i => |x i|)}

/-- `Σ` as the radial interior of `Q = [-1,1]^ℕ`: the points with `sup |xᵢ| < 1`. -/
def SigmaRadial : Set (ℕ → ℝ) :=
  {x | (∀ i, x i ∈ Icc (-1 : ℝ) 1) ∧ ⨆ i, |x i| < 1}

/-- `Σ` as the linear span of the Hilbert cube in `ℝ^ℕ`: the points with `sup |xᵢ| < ∞`. -/
def SigmaLinear : Set (ℕ → ℝ) := {x | BddAbove (range fun i => |x i|)}

theorem sigmaLinear_eq : SigmaLinear = SigmaC fun n => (n : ℝ) := by
  ext x
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_ge M
    exact ⟨n, fun i => (hM ⟨i, rfl⟩).trans hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rintro _ ⟨i, rfl⟩; exact hn i⟩

theorem sigmaRadial_eq : SigmaRadial = SigmaC fun n => 1 - 1 / ((n : ℝ) + 1) := by
  ext x
  constructor
  · rintro ⟨hx, hs⟩
    have hb : BddAbove (range fun i => |x i|) :=
      ⟨1, by rintro _ ⟨i, rfl⟩; exact abs_le.2 (hx i)⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hs)
    exact ⟨n, fun i => (le_ciSup hb i).trans (by linarith)⟩
  · rintro ⟨n, hn⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨fun i => abs_le.1 ((hn i).trans (by linarith)), ?_⟩
    exact lt_of_le_of_lt (ciSup_le hn) (by linarith)

theorem sigmaPrinted_eq : SigmaPrinted = Set.pi univ fun _ : ℕ => Icc (-1 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨hx, -⟩ i -
    exact hx i
  · intro hx
    exact ⟨fun i => hx i trivial, ⟨1, by rintro _ ⟨i, rfl⟩; exact abs_le.2 (hx i trivial)⟩⟩

/-- `⋃ₙ [-cₙ, cₙ]^ℕ` is meagre in itself when `c` is strictly increasing. -/
theorem not_baire_sigmaC {c : ℕ → ℝ} (hc : StrictMono c) (h0 : 0 ≤ c 0) :
    ¬ BaireSpace (SigmaC c) := by
  intro hB
  let F : ℕ → Set (SigmaC c) := fun n => {x | ∀ i, |x.1 i| ≤ c n}
  have hcl : ∀ n, IsClosed (F n) := by
    intro n
    have : F n = ⋂ i, {x : SigmaC c | |x.1 i| ≤ c n} := by
      ext x
      simp only [F, mem_ofPred_eq, mem_iInter]
    rw [this]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    exact continuous_abs.comp ((continuous_apply i).comp continuous_subtype_val)
  have hnd : ∀ n, IsNowhereDense (F n) := by
    intro n
    rw [(hcl n).isNowhereDense_iff, eq_empty_iff_forall_notMem]
    intro x hx
    have hxF : ∀ i, |x.1 i| ≤ c n := interior_subset hx
    have hpos : 0 ≤ c (n + 1) := h0.trans (hc.monotone (Nat.zero_le _))
    let y : ℕ → SigmaC c := fun j => ⟨Function.update x.1 j (c (n + 1)), n + 1, fun i => by
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self, abs_of_nonneg hpos]
      · rw [Function.update_of_ne hij]
        exact (hxF i).trans (hc (Nat.lt_succ_self n)).le⟩
    have hy : Tendsto y atTop (𝓝 x) := by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro i
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop i] with j hj
      exact (Function.update_of_ne hj.ne _ _).symm
    obtain ⟨j, hj⟩ := (hy.eventually (isOpen_interior.mem_nhds hx)).exists
    have hj' : |(y j).1 j| ≤ c n := interior_subset hj j
    have hyj : (y j).1 j = c (n + 1) := Function.update_self _ _ _
    rw [hyj, abs_of_nonneg hpos] at hj'
    exact absurd (hc (Nat.lt_succ_self n)) (not_lt.2 hj')
  have hun : ⋃ n, F n = univ := by
    rw [eq_univ_iff_forall]
    intro x
    obtain ⟨n, hn⟩ := x.2
    exact mem_iUnion.2 ⟨n, hn⟩
  have hint := interior_iUnion_eq_empty_of_isClosed_nat hcl hnd
  rw [hun, interior_univ] at hint
  exact notMem_empty (⟨0, 0, fun i => by simpa using h0⟩ : SigmaC c) (hint ▸ mem_univ _)

theorem not_baire_sigmaLinear : ¬ BaireSpace SigmaLinear := by
  rw [sigmaLinear_eq]
  exact not_baire_sigmaC Nat.strictMono_cast (by simp)

theorem not_baire_sigmaRadial : ¬ BaireSpace SigmaRadial := by
  rw [sigmaRadial_eq]
  refine not_baire_sigmaC (fun m n hmn => ?_) (by simp)
  have h1 : (m : ℝ) < n := by exact_mod_cast hmn
  have h2 : 1 / ((n : ℝ) + 1) < 1 / ((m : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- `USCC_B(X)` is never compact (it contains all constant functions). -/
theorem not_compactSpace_USCCB [Nonempty X] : ¬ CompactSpace (USCCB X) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  let cst : ℕ → USCCB X := fun n =>
    ofFun (fun _ => (n : ℝ)) continuous_const ⟨|(n : ℝ)|, fun _ => le_rfl⟩
  have hopen : ∀ n : ℕ, IsOpen (Metric.eball (cst 0) (n : ℝ≥0∞)) := fun n => Metric.isOpen_eball
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover
    (fun n : ℕ => Metric.eball (cst 0) (n : ℝ≥0∞)) hopen
    (fun φ _ => by
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (edist_ne_top' φ (cst 0))
      exact mem_iUnion.2 ⟨n, hn⟩)
    (directed_of_isDirected_le fun m n hmn => Metric.eball_subset_eball (by exact_mod_cast hmn))
  have h1 : edist (cst n) (cst 0) < (n : ℝ≥0∞) := hn (mem_univ (cst n))
  rw [edist_def] at h1
  obtain ⟨q, hq, hpq⟩ := exists_edist_lt_of_hausdorffEDist_lt
    (x := (x, (n : ℝ))) (show (n : ℝ) ∈ (cst n).val x from rfl) h1
  have hq2 : q.2 = ((0 : ℕ) : ℝ) := hq
  have h2 : dist (n : ℝ) q.2 < n := by
    have h3 : edist (n : ℝ) q.2 < (n : ℝ≥0∞) := lt_of_le_of_lt (le_max_right _ _) hpq
    rw [edist_dist, ← ENNReal.ofReal_natCast] at h3
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 h3
  rw [hq2, Real.dist_eq] at h2
  simp at h2

/-- **Answer to the `Σ` question.**  If `X` is a (nonempty) compact metric space, then
`USCC_B(X)` is not homeomorphic to `Σ`, for each of the possible readings of `Σ`. -/
theorem USCCB_not_homeomorph_sigma [CompactSpace X] [Nonempty X] :
    IsEmpty (USCCB X ≃ₜ SigmaRadial) ∧ IsEmpty (USCCB X ≃ₜ SigmaLinear) ∧
      IsEmpty (USCCB X ≃ₜ SigmaPrinted) := by
  have hB : BaireSpace (USCCB X) := baireSpace_USCCB
  refine ⟨⟨fun e => ?_⟩, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩
  · exact not_baire_sigmaRadial e.symm.isOpenEmbedding.baireSpace
  · exact not_baire_sigmaLinear e.symm.isOpenEmbedding.baireSpace
  · have hc : CompactSpace SigmaPrinted := by
      rw [← isCompact_iff_compactSpace, sigmaPrinted_eq]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    exact not_compactSpace_USCCB (X := X) e.symm.compactSpace

/-- The situation of the question (compact, not locally connected) does occur. -/
theorem exists_compact_not_locallyConnected :
    ∃ (Y : Type) (_ : MetricSpace Y), CompactSpace Y ∧ ¬ LocallyConnectedSpace Y := by
  refine ⟨ℕ → Bool, metrizableSpaceMetric (ℕ → Bool), ?_, ?_⟩
  · infer_instance
  · intro h
    have h1 : LocallyConnectedSpace (ℕ → Bool) := h
    rcases (Pi.locallyConnectedSpace_iff (X := fun _ : ℕ => Bool)).1 h1 with h2 | ⟨-, h2⟩
    · exact h2.false fun _ => true
    · refine (infinite_univ (α := ℕ)) (h2.subset fun _ _ => ?_)
      intro hp
      exact Bool.false_ne_true
        (isPreconnected_univ.subsingleton (mem_univ false) (mem_univ true))

/-! ### A locally connected, totally bounded space with `USCC_B(X)` not locally connected -/

/-- For fixed `x`, the condition `φ(x) ⊆ O` (`O` open) is open in `φ`. -/
theorem isOpen_val_subset (x : X) {O : Set ℝ} (hO : IsOpen O) :
    IsOpen {φ : USCCB X | φ.val x ⊆ O} := by
  rw [EMetric.isOpen_iff]
  intro φ hφ
  obtain ⟨M, hM⟩ := φ.bounded'
  have hK : IsCompact (Icc (-(M + 1)) (M + 1) ∩ Oᶜ) :=
    isCompact_Icc.inter_right hO.isClosed_compl
  have hcont : Continuous fun y : ℝ => infEDist (x, y) φ.graph :=
    continuous_infEDist.comp (Continuous.prodMk_right x)
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ y ∈ Icc (-(M + 1)) (M + 1) ∩ Oᶜ, δ ≤ infEDist (x, y) φ.graph := by
    rcases (Icc (-(M + 1)) (M + 1) ∩ Oᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => absurd (he ▸ hy) (notMem_empty y)⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
      refine ⟨infEDist (x, y₀) φ.graph, ?_, fun y hy => hmin hy⟩
      rw [infEDist_pos_iff_notMem_closure, φ.isClosed_graph.closure_eq]
      exact fun hmem => hy₀.2 (hφ hmem)
  refine ⟨min 1 δ, lt_min one_pos hδ, fun ψ hψ => ?_⟩
  intro y hy
  by_contra hyO
  have hψ' : hausdorffEDist ψ.graph φ.graph < min 1 δ := hψ
  have hle : infEDist (x, y) φ.graph < min 1 δ :=
    lt_of_le_of_lt (infEDist_le_hausdorffEDist_of_mem (show (x, y) ∈ ψ.graph from hy)) hψ'
  obtain ⟨q, hq, hpq⟩ := infEDist_lt_iff.1 (hle.trans_le (min_le_left _ _))
  have h2 : dist (x, y) q < 1 := by
    rwa [edist_dist, ENNReal.ofReal_lt_one] at hpq
  have h3 : |y - q.2| < 1 := lt_of_le_of_lt (le_max_right _ _) h2
  have h4 := abs_le.1 (hM q.1 q.2 hq)
  rw [abs_lt] at h3
  have := hδK y ⟨⟨by linarith [h3.1, h3.2, h4.1, h4.2], by linarith [h3.1, h3.2, h4.1, h4.2]⟩, hyO⟩
  exact absurd (hle.trans_le (min_le_right _ _)) (not_lt.2 this)

/-- The curve `y = |sin (1/x)|`, `0 < x < 1`, in the plane. -/
def curve : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 = |Real.sin (1 / p.1)|}

/-- The counterexample: the curve with the metric inherited from the plane
(`max` metric, as in the paper). -/
abbrev Curve : Type := curve

theorem continuous_inv_coord : Continuous fun p : Curve => 1 / p.1.1 :=
  continuous_const.div (continuous_fst.comp continuous_subtype_val) fun p => p.2.1.1.ne'

/-- The curve is homeomorphic to the open interval `(0,1)`. -/
noncomputable def curveHomeo : Curve ≃ₜ Ioo (0 : ℝ) 1 where
  toFun p := ⟨p.1.1, p.2.1⟩
  invFun t := ⟨(t.1, |Real.sin (1 / t.1)|), t.2, rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.2.symm)
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun t : Ioo (0 : ℝ) 1 => 1 / (t : ℝ) :=
      continuous_const.div continuous_subtype_val fun t => t.2.1.ne'
    exact (continuous_subtype_val.prodMk (Real.continuous_sin.comp h).abs).subtype_mk _

theorem connectedSpace_curve : ConnectedSpace Curve := by
  have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Ioo one_pos)
  exact curveHomeo.symm.surjective.connectedSpace curveHomeo.symm.continuous

theorem locallyConnectedSpace_curve : LocallyConnectedSpace Curve := by
  have : LocallyConnectedSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyConnectedSpace
  exact curveHomeo.isOpenEmbedding.locallyConnectedSpace

theorem isCompletelyMetrizableSpace_curve : IsCompletelyMetrizableSpace Curve := by
  have : PolishSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.polishSpace
  exact curveHomeo.isClosedEmbedding.IsCompletelyMetrizableSpace

theorem not_compactSpace_curve : ¬ CompactSpace Curve := by
  intro h
  have h1 : CompactSpace (Ioo (0 : ℝ) 1) := curveHomeo.compactSpace
  have h2 : IsClosed (Ioo (0 : ℝ) 1) := (isCompact_iff_compactSpace.2 h1).isClosed
  have h3 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo one_ne_zero.symm]
    exact left_mem_Icc.2 zero_le_one
  rw [h2.closure_eq] at h3
  exact lt_irrefl _ h3.1

theorem totallyBounded_curve : TotallyBounded (univ : Set Curve) := by
  have h : TotallyBounded curve := by
    have hc : TotallyBounded (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_Icc.prod isCompact_Icc).totallyBounded
    refine hc.subset ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy' : y = |Real.sin (1 / x)| := hy
    exact ⟨⟨hx.1.le, hx.2.le⟩, hy' ▸ abs_nonneg _, hy' ▸ Real.abs_sin_le_one _⟩
  have h2 := totallyBounded_preimage (f := ((↑) : Curve → ℝ × ℝ))
    (isUniformInducing_val curve) h
  rwa [Subtype.coe_preimage_self] at h2

/-- The point of the curve with parameter `1/x = u`. -/
noncomputable def pt (u : ℝ) (hu : 1 < u) : Curve :=
  ⟨(1 / u, |Real.sin u|), ⟨by positivity, by rw [div_lt_one (by linarith)]; exact hu⟩, by simp⟩

/-- The parameter `1/x` of a point of the curve. -/
noncomputable def par (p : Curve) : ℝ := 1 / p.1.1

theorem one_lt_par (p : Curve) : 1 < par p := one_lt_one_div p.2.1.1 p.2.1.2

theorem par_pt (u : ℝ) (hu : 1 < u) : par (pt u hu) = u := by simp [par, pt]

theorem pt_par (p : Curve) : pt (par p) (one_lt_par p) = p :=
  Subtype.ext (Prod.ext (by simp [par, pt]) (by simp only [pt, par]; exact p.2.2.symm))

theorem continuous_par : Continuous par := continuous_inv_coord

theorem snd_eq (p : Curve) : p.1.2 = |Real.sin (par p)| := p.2.2

/-- The base function: `1` on every even arc, `0` on every odd arc (away from the valleys). -/
noncomputable def fA (u : ℝ) : ℝ := max 0 (min 1 (2 * Real.sin u))

/-- Left end point of the `k`-th odd arc. -/
noncomputable def lft (k : ℕ) : ℝ := (2 * k + 1) * Real.pi

/-- A bump living on the `k`-th odd arc only. -/
noncomputable def bump (k : ℕ) (u : ℝ) : ℝ :=
  max 0 (min 1 (min (-(2 * Real.sin u)) (min (2 * (u - lft k)) (2 * (lft k + Real.pi - u)))))

/-- The base function with the `k`-th odd arc switched from `0` to `1`. -/
noncomputable def fB (k : ℕ) (u : ℝ) : ℝ := max (fA u) (bump k u)

theorem continuous_fA : Continuous fA := by unfold fA; fun_prop
theorem continuous_bump (k : ℕ) : Continuous (bump k) := by unfold bump; fun_prop
theorem continuous_fB (k : ℕ) : Continuous (fB k) := continuous_fA.max (continuous_bump k)

theorem fA_mem (u : ℝ) : fA u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem bump_mem (k : ℕ) (u : ℝ) : bump k u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem fB_mem (k : ℕ) (u : ℝ) : fB k u ∈ Icc (0 : ℝ) 1 :=
  ⟨(fA_mem u).1.trans (le_max_left _ _), max_le (fA_mem u).2 (bump_mem k u).2⟩

theorem bump_of_lt {k : ℕ} {u : ℝ} (h : u ≤ lft k) : bump k u = 0 := by
  refine max_eq_left ?_
  exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))

theorem bump_of_gt {k : ℕ} {u : ℝ} (h : lft k + Real.pi ≤ u) : bump k u = 0 := by
  refine max_eq_left ?_
  exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))

theorem sin_eq (k : ℕ) (u : ℝ) : Real.sin u = -Real.sin (u - lft k) := by
  have h : u = (u - lft k + Real.pi) + (k : ℕ) * (2 * Real.pi) := by unfold lft; ring
  conv_lhs => rw [h]
  rw [Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]

/-- On its arc the bump has the profile of the neighbouring even arcs. -/
theorem bump_eq {k : ℕ} {u : ℝ} (h1 : lft k ≤ u) (h2 : u ≤ lft k + Real.pi) :
    bump k u = fA (u + Real.pi) := by
  have hs := sin_eq k u
  have e1 : Real.sin (u - lft k) ≤ u - lft k := Real.sin_le (by linarith)
  have e2 : Real.sin (u - lft k) ≤ lft k + Real.pi - u := by
    rw [← Real.sin_pi_sub]
    refine (Real.sin_le (by linarith)).trans (by linarith)
  have hm : min (-(2 * Real.sin u)) (min (2 * (u - lft k)) (2 * (lft k + Real.pi - u)))
      = 2 * Real.sin (u + Real.pi) := by
    rw [Real.sin_add_pi, min_eq_left]
    · ring
    · refine le_min ?_ ?_ <;> rw [hs] <;> linarith
  unfold bump fA
  rw [hm]

theorem fA_zero {k : ℕ} {u : ℝ} (h1 : lft k ≤ u) (h2 : u ≤ lft k + Real.pi) : fA u = 0 := by
  have hs := sin_eq k u
  have : 0 ≤ Real.sin (u - lft k) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine max_eq_left ((min_le_right _ _).trans (by linarith))

theorem fA_two_valued {u : ℝ} (h : 3 / 4 < |Real.sin u|) : fA u = 0 ∨ fA u = 1 := by
  unfold fA
  rcases lt_abs.1 h with h | h
  · right
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · left
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem abs_le_one_of_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : |t| ≤ 1 :=
  abs_le.2 ⟨by linarith [h.1], h.2⟩

/-- The base point of `USCC_B(Curve)`. -/
noncomputable def A : USCCB Curve :=
  ofFun (fun p => fA (par p)) (continuous_fA.comp continuous_par)
    ⟨1, fun _ => abs_le_one_of_mem (fA_mem _)⟩

/-- The perturbed points of `USCC_B(Curve)`. -/
noncomputable def B (k : ℕ) : USCCB Curve :=
  ofFun (fun p => fB k (par p)) ((continuous_fB k).comp continuous_par)
    ⟨1, fun _ => abs_le_one_of_mem (fB_mem k _)⟩

theorem lft_ge (k : ℕ) : (k : ℝ) + 1 ≤ lft k := by
  unfold lft
  have := Real.two_le_pi
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- Two points of the curve on the same level and far out are close. -/
theorem dist_pt_le {k : ℕ} {u v : ℝ} (hu : 1 < u) (hv : 1 < v) (huk : lft k ≤ u) (huv : u ≤ v)
    (hs : |Real.sin v| = |Real.sin u|) : dist (pt u hu) (pt v hv) ≤ 1 / ((k : ℝ) + 1) := by
  have h0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Subtype.dist_eq, Prod.dist_eq]
  simp only [pt, Real.dist_eq, hs, sub_self, abs_zero]
  refine max_le ?_ (by positivity)
  have h1 : 1 / v ≤ 1 / u := one_div_le_one_div_of_le (by linarith) huv
  have h2 : 0 ≤ 1 / v := by positivity
  have h3 : 1 / u ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le h0 ((lft_ge k).trans huk)
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem edist_A_B_le (k : ℕ) : edist A (B k) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
  have hk0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  have hpi := Real.pi_pos
  rw [edist_def]
  refine hausdorffEDist_le_of_mem_edist ?_ ?_
  · rintro ⟨p, y⟩ hp
    have hy : y = fA (par p) := hp
    subst hy
    by_cases hin : lft k ≤ par p ∧ par p ≤ lft k + Real.pi
    · have hv : 1 < par p + 2 * Real.pi := by linarith [one_lt_par p]
      refine ⟨(pt _ hv, fB k (par (pt _ hv))), rfl, ?_⟩
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      rw [Prod.dist_eq]
      have hval : fB k (par (pt _ hv)) = fA (par p) := by
        rw [par_pt]
        unfold fB
        rw [bump_of_gt (by linarith [hin.1]), max_eq_left (fA_mem _).1]
        unfold fA
        rw [Real.sin_add_two_pi]
      refine max_le ?_ (by simp only [hval, dist_self]; exact hk0)
      have := dist_pt_le (k := k) (one_lt_par p) hv hin.1 (by linarith)
        (by rw [Real.sin_add_two_pi])
      rwa [pt_par] at this
    · refine ⟨(p, fB k (par p)), rfl, ?_⟩
      have hb : bump k (par p) = 0 := by
        rcases not_and_or.1 hin with h | h
        · exact bump_of_lt (not_le.1 h).le
        · exact bump_of_gt (not_le.1 h).le
      have : fB k (par p) = fA (par p) := by
        unfold fB
        rw [hb, max_eq_left (fA_mem _).1]
      rw [this, edist_self]
      exact bot_le
  · rintro ⟨p, y⟩ hp
    have hy : y = fB k (par p) := hp
    subst hy
    by_cases hin : lft k ≤ par p ∧ par p ≤ lft k + Real.pi
    · have hv : 1 < par p + Real.pi := by linarith [one_lt_par p]
      refine ⟨(pt _ hv, fA (par (pt _ hv))), rfl, ?_⟩
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      rw [Prod.dist_eq]
      have hval : fA (par (pt _ hv)) = fB k (par p) := by
        rw [par_pt]
        unfold fB
        rw [fA_zero hin.1 hin.2, bump_eq hin.1 hin.2, max_eq_right (fA_mem _).1]
      refine max_le ?_ (by simp only [hval, dist_self]; exact hk0)
      have := dist_pt_le (k := k) (one_lt_par p) hv hin.1 (by linarith)
        (by rw [Real.sin_add_pi, abs_neg])
      rwa [pt_par] at this
    · refine ⟨(p, fA (par p)), rfl, ?_⟩
      have hb : bump k (par p) = 0 := by
        rcases not_and_or.1 hin with h | h
        · exact bump_of_lt (not_le.1 h).le
        · exact bump_of_gt (not_le.1 h).le
      have : fB k (par p) = fA (par p) := by
        unfold fB
        rw [hb, max_eq_left (fA_mem _).1]
      rw [this, edist_self]
      exact bot_le

/-- The parameter of the top of the `k`-th odd arc. -/
theorem one_lt_top (k : ℕ) : 1 < lft k + Real.pi / 2 := by
  have h1 := lft_ge k
  have h2 := Real.pi_pos
  have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- The top of the `k`-th odd arc. -/
noncomputable def topPt (k : ℕ) : Curve := pt (lft k + Real.pi / 2) (one_lt_top k)

theorem sin_top (k : ℕ) : Real.sin (lft k + Real.pi / 2) = -1 := by
  rw [sin_eq k, add_sub_cancel_left, Real.sin_pi_div_two]

theorem A_top (k : ℕ) : A.val (topPt k) = {0} := by
  have : fA (par (topPt k)) = 0 := by
    rw [topPt, par_pt]
    exact fA_zero (k := k) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  change ({fA (par (topPt k))} : Set ℝ) = {0}
  rw [this]

theorem B_top (k : ℕ) : (B k).val (topPt k) = {1} := by
  have : fB k (par (topPt k)) = 1 := by
    rw [topPt, par_pt]
    unfold fB
    rw [fA_zero (k := k) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      bump_eq (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      max_eq_right (fA_mem _).1]
    unfold fA
    rw [Real.sin_add_pi, sin_top]
    norm_num
  change ({fB k (par (topPt k))} : Set ℝ) = {1}
  rw [this]

/-- Close to `A`, the (connected) value at a top point stays on one side of `1/2`. -/
theorem val_top_dichotomy {φ : USCCB Curve} (hφ : edist φ A < ENNReal.ofReal (1 / 4)) (k : ℕ) :
    φ.val (topPt k) ⊆ Iio (1 / 2) ∨ φ.val (topPt k) ⊆ Ioi (1 / 2) := by
  have key : ∀ y ∈ φ.val (topPt k), y ≠ 1 / 2 := by
    intro y hy
    rw [edist_def] at hφ
    obtain ⟨⟨p, z⟩, hz, hpz⟩ := exists_edist_lt_of_hausdorffEDist_lt
      (show (topPt k, y) ∈ φ.graph from hy) hφ
    have hz' : z = fA (par p) := hz
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hpz
    have h1 : dist (topPt k) p < 1 / 4 := lt_of_le_of_lt (le_max_left _ _) hpz
    have h2 : |y - z| < 1 / 4 := lt_of_le_of_lt (le_max_right _ _) hpz
    have h3 : |(topPt k).1.2 - p.1.2| < 1 / 4 := lt_of_le_of_lt (le_max_right _ _) h1
    rw [snd_eq, snd_eq, topPt, par_pt, sin_top, abs_neg, abs_one, abs_lt] at h3
    rw [abs_lt] at h2
    rcases fA_two_valued (u := par p) (by linarith [h3.2]) with h | h
    · rw [hz', h] at h2
      intro hy2
      linarith [h2.2]
    · rw [hz', h] at h2
      intro hy2
      linarith [h2.1]
  by_contra hcon
  rw [not_or, not_subset, not_subset] at hcon
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hcon
  have hab : (1 / 2 : ℝ) ∈ φ.val (topPt k) :=
    (φ.connected' (topPt k)).ordConnected.out hb ha ⟨not_lt.1 hb', not_lt.1 ha'⟩
  exact key _ hab rfl

theorem not_locallyConnectedSpace : ¬ LocallyConnectedSpace (USCCB Curve) := by
  intro h
  have h4 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.2 (by norm_num)
  obtain ⟨V, hVsub, hVo, hAV, hVc⟩ := (locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 h) A
    (Metric.eball A (ENNReal.ofReal (1 / 4))) (Metric.eball_mem_nhds A h4)
  obtain ⟨δ, hδ, hball⟩ := EMetric.isOpen_iff.1 hVo A hAV
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1)) < δ := by
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [ENNReal.ofReal_zero] at this
    exact (hlim.eventually (gt_mem_nhds hδ)).exists
  have hBV : B k ∈ V := by
    apply hball
    rw [Metric.mem_eball, edist_comm]
    exact lt_of_le_of_lt (edist_A_B_le k) hk
  obtain ⟨φ, hφV, hφ1, hφ2⟩ := hVc.isPreconnected _ _
    (isOpen_val_subset (topPt k) (isOpen_Iio (a := (1 / 2 : ℝ))))
    (isOpen_val_subset (topPt k) (isOpen_Ioi (a := (1 / 2 : ℝ))))
    (fun φ hφ => val_top_dichotomy (hVsub hφ) k)
    ⟨A, hAV, by
      change A.val (topPt k) ⊆ _
      rw [A_top]; norm_num⟩
    ⟨B k, hBV, by
      change (B k).val (topPt k) ⊆ _
      rw [B_top]; norm_num⟩
  obtain ⟨y, hy⟩ := φ.nonempty' (topPt k)
  have h1 : y < 1 / 2 := hφ1 hy
  have h2 : 1 / 2 < y := hφ2 hy
  exact lt_asymm h1 h2

/-- The real Hilbert space `ℓ₂`. -/
abbrev Ell2 : Type := lp (fun _ : ℕ => ℝ) 2

theorem locallyConnectedSpace_ell2 : LocallyConnectedSpace Ell2 :=
  locallyConnectedSpace_of_connected_bases (fun (x : Ell2) (r : ℝ) => ball x r) (fun _ r => 0 < r)
    (fun _ => Metric.nhds_basis_ball) fun x r _ => (convex_ball x r).isPreconnected

/-- **Answer to the `ℓ₂` question.**  There is a metric space `X` which is totally bounded,
locally connected, completely metrizable, and moreover connected, non-compact and homeomorphic to
the open interval `(0,1)`, such that `USCC_B(X)` is not homeomorphic to `ℓ₂`; in fact `USCC_B(X)`
is not even locally connected. -/
theorem exists_counterexample_ell2 :
    ∃ (X : Type) (_ : MetricSpace X), TotallyBounded (univ : Set X) ∧ LocallyConnectedSpace X ∧
      IsCompletelyMetrizableSpace X ∧ ConnectedSpace X ∧ ¬ CompactSpace X ∧
      Nonempty (X ≃ₜ Ioo (0 : ℝ) 1) ∧
      ¬ LocallyConnectedSpace (USCCB X) ∧ IsEmpty (USCCB X ≃ₜ Ell2) := by
  refine ⟨Curve, inferInstance, totallyBounded_curve, locallyConnectedSpace_curve,
    isCompletelyMetrizableSpace_curve, connectedSpace_curve, not_compactSpace_curve,
    ⟨curveHomeo⟩, not_locallyConnectedSpace, ⟨fun e => not_locallyConnectedSpace ?_⟩⟩
  have := locallyConnectedSpace_ell2
  exact e.isOpenEmbedding.locallyConnectedSpace

/-! ### Both answers together -/

/-- The two yes/no questions of section 4: the answer to both is negative. -/
theorem uehara_section4_answers :
    (¬ ∀ (X : Type) [MetricSpace X], TotallyBounded (univ : Set X) → LocallyConnectedSpace X →
        IsCompletelyMetrizableSpace X → ConnectedSpace X → ¬ CompactSpace X →
        Nonempty (USCCB X ≃ₜ Ell2)) ∧
    (∀ (X : Type) [MetricSpace X], CompactSpace X → ¬ LocallyConnectedSpace X →
        IsEmpty (USCCB X ≃ₜ SigmaRadial) ∧ IsEmpty (USCCB X ≃ₜ SigmaLinear) ∧
          IsEmpty (USCCB X ≃ₜ SigmaPrinted)) := by
  constructor
  · intro h
    obtain ⟨X, hX, h1, h2, h3, h4, h5, -, -, h8⟩ := exists_counterexample_ell2
    exact h8.false (h X h1 h2 h3 h4 h5).some
  · intro X _ hc hl
    have hne : Nonempty X := by
      by_contra he
      rw [not_nonempty_iff] at he
      exact hl ⟨fun x => isEmptyElim x⟩
    exact USCCB_not_homeomorph_sigma

end UeharaUSCC

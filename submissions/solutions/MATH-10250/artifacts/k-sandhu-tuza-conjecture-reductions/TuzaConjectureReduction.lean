import Mathlib

namespace MATH10250

/-! # Tuza's Conjecture (`MATH-10250`): Formal Reductions, `ν ≤ 1` Proof & Sharpness Witnesses

We formalize Tuza's Conjecture (1981; 1990) on triangle packings `ν(G)` and triangle edge covers
`τ(G)` in standalone Lean 4.36.0 + Mathlib v4.36.0 and prove:
1. **Universal Weak Duality & 3-Approximation (`nu_le_tau`, `tau_le_three_mul_nu`):**
   For every finite simple graph `G`, `nu G ≤ tau G ≤ 3 * nu G`.
2. **Fractional Packing-Covering Weak Duality (`fractional_weak_duality`):**
   For every fractional triangle packing `w` and fractional triangle edge cover `c` over `ℚ`,
   `∑ t ∈ triangles G, w t ≤ ∑ e ∈ G.edgeFinset, c e`.
3. **Exact Resolution for `ν(G) ≤ 1` (`tuza_of_nu_eq_zero`, `tuza_of_nu_eq_one`, `tuza_of_nu_le_one`):**
   Every finite simple graph `G` with `nu G ≤ 1` unconditionally satisfies Tuza's conjecture
   `tau G ≤ 2 * nu G` (handling both non-`K₄` graphs via 2 edges of a triangle and the `K₄`
   obstruction via two vertex-disjoint edges `{s(a, b), s(c, x)}`).
4. **Triangle-Separated Decomposition Reduction (`tuza_of_triangle_split`):**
   If `G` decomposes into edge-disjoint subgraphs `G₁, G₂` such that every triangle of `G` lies
   in `G₁` or `G₂` (e.g., connected components or 2-connected blocks), then
   `nu G₁ + nu G₂ ≤ nu G` and `tau G ≤ tau G₁ + tau G₂`, so Tuza's conjecture on `G₁` and `G₂`
   implies Tuza's conjecture on `G`.
5. **Certified Sharpness Witnesses (`k4_tuza_sharp`, `k5_tuza_sharp`):**
   `K₄` achieves `nu = 1, tau = 2 = 2 * nu`, and `K₅` achieves `nu = 2, tau = 4 = 2 * nu`,
   certifying that Tuza's constant `2` is sharp.
-/

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The 3 edges of a 3-element vertex set `t : Finset V`. -/
def triangleEdges (t : Finset V) : Finset (Sym2 V) :=
  t.offDiag.image (fun p => s(p.1, p.2))

/-- The set of all triangles (3-cliques) of `G`. -/
def triangles (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  (Finset.univ : Finset (Finset V)).filter fun t =>
    t.card = 3 ∧ ∀ u ∈ t, ∀ v ∈ t, u ≠ v → G.Adj u v

/-- A set `P` of triangles is an edge-disjoint triangle packing of `G`. -/
def IsPacking (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Finset V)) : Prop :=
  P ⊆ triangles G ∧
  ∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ → Disjoint (triangleEdges t₁) (triangleEdges t₂)

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (IsPacking G) := fun P => by
  unfold IsPacking; infer_instance

/-- A set `E'` of edges of `G` is a triangle edge cover if it meets every triangle of `G`. -/
def IsCover (G : SimpleGraph V) [DecidableRel G.Adj] (E' : Finset (Sym2 V)) : Prop :=
  E' ⊆ G.edgeFinset ∧ ∀ t ∈ triangles G, ¬ Disjoint E' (triangleEdges t)

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (IsCover G) := fun E' => by
  unfold IsCover; infer_instance

/-- The triangle packing number `ν(G)`: maximum cardinality of an edge-disjoint triangle packing. -/
def nu (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((triangles G).powerset.filter (IsPacking G)).sup Finset.card

/-- The triangle edge-covering number `τ(G)`: minimum cardinality of a triangle edge cover. -/
def tau (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (((G.edgeFinset.powerset.filter (IsCover G)).image Finset.card).min' (by
    refine Finset.Nonempty.image ?_ _
    refine ⟨G.edgeFinset, Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, le_refl _, fun t ht => ?_⟩⟩
    rw [triangles, Finset.mem_filter] at ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht.2.1
    rw [Finset.not_disjoint_iff]
    refine ⟨s(a, b), SimpleGraph.mem_edgeFinset.2 (ht.2.2 a (by simp) b (by simp) hab), ?_⟩
    simp only [triangleEdges, Finset.mem_image, Finset.mem_offDiag]
    exact ⟨(a, b), ⟨by simp, by simp, hab⟩, rfl⟩))

/-- Tuza's Conjecture for a graph `G`: `τ(G) ≤ 2 ν(G)`. -/
def SatisfiesTuza (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  tau G ≤ 2 * nu G

end Definitions

/-! ## Section 1: Basic Lemmas on `triangleEdges`, `nu`, and `tau` -/

section BasicLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mem_triangleEdges_iff {t : Finset V} {u v : V} :
    s(u, v) ∈ triangleEdges t ↔ u ∈ t ∧ v ∈ t ∧ u ≠ v := by
  simp only [triangleEdges, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, v, ⟨hu, hv, huv⟩, rfl⟩

theorem triangleEdges_subset_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : Finset V} (ht : t ∈ triangles G) :
    triangleEdges t ⊆ G.edgeFinset := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_triangleEdges_iff] at he
    rw [triangles, Finset.mem_filter] at ht
    exact SimpleGraph.mem_edgeFinset.2 (ht.2.2 u he.1 v he.2.1 he.2.2)

theorem mem_triangles_card {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : Finset V} (ht : t ∈ triangles G) : t.card = 3 :=
  (Finset.mem_filter.1 ht).2.1

theorem mem_triangles_intro {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : Finset V} (hcard : t.card = 3) (hcliq : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → G.Adj u v) :
    t ∈ triangles G :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, hcard, hcliq⟩

theorem card_triangleEdges_eq_three {t : Finset V} (hcard : t.card = 3) :
    (triangleEdges t).card = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hcard
  have heq : triangleEdges {a, b, c} = {s(a, b), s(b, c), s(a, c)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_triangleEdges_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ⟨(rfl | rfl | rfl), (rfl | rfl | rfl), hne⟩ <;> tauto
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
        · exact ⟨by simp, by simp, hab⟩
        · exact ⟨by simp, by simp, hab.symm⟩
        · exact ⟨by simp, by simp, hbc⟩
        · exact ⟨by simp, by simp, hbc.symm⟩
        · exact ⟨by simp, by simp, hac⟩
        · exact ⟨by simp, by simp, hac.symm⟩
  rw [heq]
  have h1 : s(a, b) ∉ ({s(b, c), s(a, c)} : Finset (Sym2 V)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    tauto
  have h2 : s(b, c) ∉ ({s(a, c)} : Finset (Sym2 V)) := by
    simp only [Finset.mem_singleton, Sym2.eq_iff]
    tauto
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]

theorem card_le_nu {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset V)} (hP : IsPacking G P) : P.card ≤ nu G := by
  apply Finset.le_sup (f := Finset.card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hP.1, hP⟩

theorem exists_max_packing (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ P : Finset (Finset V), IsPacking G P ∧ P.card = nu G := by
  have hne : ((triangles G).powerset.filter (IsPacking G)).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, Finset.empty_subset _, by simp⟩⟩
  obtain ⟨P, hPmem, hPmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨P, (Finset.mem_filter.1 hPmem).2, hPmax.symm⟩

theorem tau_le_card {G : SimpleGraph V} [DecidableRel G.Adj]
    {E' : Finset (Sym2 V)} (hE' : IsCover G E') : tau G ≤ E'.card := by
  apply Finset.min'_le
  rw [Finset.mem_image]
  exact ⟨E', Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hE'.1, hE'⟩, rfl⟩

theorem exists_min_cover (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ E' : Finset (Sym2 V), IsCover G E' ∧ E'.card = tau G := by
  have hmem := Finset.min'_mem ((G.edgeFinset.powerset.filter (IsCover G)).image Finset.card) (by
    refine Finset.Nonempty.image ?_ _
    refine ⟨G.edgeFinset, Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, le_refl _, fun t ht => ?_⟩⟩
    rw [triangles, Finset.mem_filter] at ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht.2.1
    rw [Finset.not_disjoint_iff]
    refine ⟨s(a, b), SimpleGraph.mem_edgeFinset.2 (ht.2.2 a (by simp) b (by simp) hab), ?_⟩
    exact mem_triangleEdges_iff.2 ⟨by simp, by simp, hab⟩)
  rw [Finset.mem_image] at hmem
  rcases hmem with ⟨E', hE'mem, hcard⟩
  exact ⟨E', (Finset.mem_filter.1 hE'mem).2, hcard⟩

/-! ## Section 2: Universal Weak Duality (`ν ≤ τ ≤ 3ν`) & Fractional Weak Duality -/

/-- **Universal Lower Bound (`nu_le_tau`):** For every finite simple graph `G`, `ν(G) ≤ τ(G)`. -/
theorem nu_le_tau (G : SimpleGraph V) [DecidableRel G.Adj] : nu G ≤ tau G := by
  obtain ⟨P, hP, hPcard⟩ := exists_max_packing G
  obtain ⟨E', hE', hE'card⟩ := exists_min_cover G
  rw [← hPcard, ← hE'card]
  have hex : ∀ t : {t // t ∈ P}, ∃ e : Sym2 V, e ∈ E' ∧ e ∈ triangleEdges t.1 := fun t =>
    Finset.not_disjoint_iff.1 (hE'.2 t.1 (hP.1 t.2))
  choose f hfE hfT using hex
  have hinj : Function.Injective f := by
    intro t₁ t₂ heq
    by_contra hne
    have hdisj := hP.2 t₁.1 t₁.2 t₂.1 t₂.2 (fun h => hne (Subtype.ext h))
    exact Finset.disjoint_left.1 hdisj (hfT t₁) (heq ▸ hfT t₂)
  have hsub : Finset.univ.image f ⊆ E' := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨t, _, rfl⟩
    exact hfE t
  calc P.card = Fintype.card {t // t ∈ P} := (Fintype.card_coe P).symm
    _ = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ E'.card := Finset.card_le_card hsub

/-- **Universal 3-Approximation (`tau_le_three_mul_nu`):** For every finite simple graph `G`,
`τ(G) ≤ 3 ν(G)`. -/
theorem tau_le_three_mul_nu (G : SimpleGraph V) [DecidableRel G.Adj] :
    tau G ≤ 3 * nu G := by
  obtain ⟨P, hP, hPcard⟩ := exists_max_packing G
  let E' : Finset (Sym2 V) := P.biUnion triangleEdges
  have hE'_cov : IsCover G E' := by
    constructor
    · intro e he
      rw [Finset.mem_biUnion] at he
      rcases he with ⟨t, htP, het⟩
      exact triangleEdges_subset_edgeFinset (hP.1 htP) het
    · intro t ht hdisj
      have ht_notin : t ∉ P := by
        intro htP
        rw [triangles, Finset.mem_filter] at ht
        obtain ⟨a, b, c, hab, _, _, rfl⟩ := Finset.card_eq_three.1 ht.2.1
        have he : s(a, b) ∈ triangleEdges {a, b, c} := mem_triangleEdges_iff.2 ⟨by simp, by simp, hab⟩
        exact Finset.disjoint_left.1 hdisj (Finset.mem_biUnion.2 ⟨{a, b, c}, htP, he⟩) he
      have hP' : IsPacking G (insert t P) := by
        refine ⟨Finset.insert_subset ht hP.1, fun t₁ ht₁ t₂ ht₂ hne => ?_⟩
        simp only [Finset.mem_insert] at ht₁ ht₂
        rcases ht₁ with rfl | ht₁ <;> rcases ht₂ with rfl | ht₂
        · exact False.elim (hne rfl)
        · exact ((Finset.disjoint_biUnion_left _ _ _).1 hdisj t₂ ht₂).symm
        · exact (Finset.disjoint_biUnion_left _ _ _).1 hdisj t₁ ht₁
        · exact hP.2 t₁ ht₁ t₂ ht₂ hne
      have hle := card_le_nu hP'
      rw [Finset.card_insert_of_notMem ht_notin, hPcard] at hle
      omega
  have hE'_card : E'.card ≤ 3 * P.card := by
    calc E'.card ≤ ∑ t ∈ P, (triangleEdges t).card := Finset.card_biUnion_le
      _ = ∑ t ∈ P, 3 := by
          apply Finset.sum_congr rfl
          intro t htP
          exact card_triangleEdges_eq_three (Finset.mem_filter.1 (hP.1 htP)).2.1
      _ = 3 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc tau G ≤ E'.card := tau_le_card hE'_cov
    _ ≤ 3 * P.card := hE'_card
    _ = 3 * nu G := by rw [hPcard]

/-- **Fractional Packing–Covering Weak Duality (`fractional_weak_duality`):**
For any fractional triangle packing `w : Finset V → ℚ` (`w ≥ 0`, edge loads `≤ 1`) and
fractional triangle cover `c : Sym2 V → ℚ` (`c ≥ 0`, triangle weights `≥ 1`),
`∑ t ∈ triangles G, w t ≤ ∑ e ∈ G.edgeFinset, c e`. -/
theorem fractional_weak_duality (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Finset V → ℚ) (c : Sym2 V → ℚ)
    (hw_nonneg : ∀ t ∈ triangles G, 0 ≤ w t)
    (hc_nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ c e)
    (hw_pack : ∀ e ∈ G.edgeFinset, ∑ t ∈ (triangles G).filter (fun t => e ∈ triangleEdges t), w t ≤ 1)
    (hc_cov : ∀ t ∈ triangles G, 1 ≤ ∑ e ∈ triangleEdges t, c e) :
    ∑ t ∈ triangles G, w t ≤ ∑ e ∈ G.edgeFinset, c e := by
  have h1 : ∑ t ∈ triangles G, w t ≤ ∑ t ∈ triangles G, w t * (∑ e ∈ triangleEdges t, c e) := by
    apply Finset.sum_le_sum
    intro t ht
    have hmul := mul_le_mul_of_nonneg_left (hc_cov t ht) (hw_nonneg t ht)
    simpa only [mul_one] using hmul
  have h2 : ∑ t ∈ triangles G, w t * (∑ e ∈ triangleEdges t, c e) =
      ∑ e ∈ G.edgeFinset, c e * (∑ t ∈ (triangles G).filter (fun t => e ∈ triangleEdges t), w t) := by
    simp only [Finset.mul_sum]
    have hL : ∑ t ∈ triangles G, ∑ e ∈ triangleEdges t, w t * c e =
        ∑ t ∈ triangles G, ∑ e ∈ G.edgeFinset, if e ∈ triangleEdges t then w t * c e else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 (triangleEdges_subset_edgeFinset ht)]
    have hR : ∑ e ∈ G.edgeFinset, ∑ t ∈ (triangles G).filter (fun t => e ∈ triangleEdges t), c e * w t =
        ∑ e ∈ G.edgeFinset, ∑ t ∈ triangles G, if e ∈ triangleEdges t then w t * c e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      split_ifs <;> ring
    rw [hL, hR, Finset.sum_comm]
  have h3 : ∑ e ∈ G.edgeFinset, c e * (∑ t ∈ (triangles G).filter (fun t => e ∈ triangleEdges t), w t) ≤
      ∑ e ∈ G.edgeFinset, c e := by
    apply Finset.sum_le_sum
    intro e he
    have hmul := mul_le_mul_of_nonneg_left (hw_pack e he) (hc_nonneg e he)
    simpa only [mul_one] using hmul
  linarith

/-! ## Section 3: Exact Resolution of Tuza's Conjecture for `ν(G) ≤ 1` -/

/-- When `ν(G) = 0`, `G` is triangle-free and `τ(G) = 0`. -/
theorem tuza_of_nu_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj] (h : nu G = 0) :
    tau G = 0 := by
  have := tau_le_three_mul_nu G
  omega

/-- Helper: two distinct triangles that share at most 1 vertex are edge-disjoint. -/
private theorem disjoint_triangleEdges_of_inter_le_one {t₁ t₂ : Finset V}
    (h : ∀ u ∈ t₁, ∀ v ∈ t₁, u ∈ t₂ → v ∈ t₂ → u = v) :
    Disjoint (triangleEdges t₁) (triangleEdges t₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_triangleEdges_iff] at he₁ he₂
    exact he₁.2.2 (h u he₁.1 v he₁.2.1 he₂.1 he₂.2.1)

/-- **Exact Resolution for `ν(G) = 1` (`tuza_of_nu_eq_one`):**
Every finite simple graph `G` with `ν(G) = 1` satisfies `τ(G) ≤ 2` (hence Tuza's conjecture). -/
theorem tuza_of_nu_eq_one {G : SimpleGraph V} [DecidableRel G.Adj] (hnu : nu G = 1) :
    tau G ≤ 2 := by
  obtain ⟨P, hP, hPcard⟩ := exists_max_packing G
  rw [hnu] at hPcard
  obtain ⟨T, rfl⟩ := Finset.card_eq_one.1 hPcard
  have hT_tri : T ∈ triangles G := hP.1 (Finset.mem_singleton_self T)
  have hT_card : T.card = 3 := (Finset.mem_filter.1 hT_tri).2.1
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hT_card
  have hT_adj := (Finset.mem_filter.1 hT_tri).2.2
  have hab_e : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 (hT_adj a (by simp) b (by simp) hab)
  have hbc_e : s(b, c) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 (hT_adj b (by simp) c (by simp) hbc)
  have hac_e : s(a, c) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 (hT_adj a (by simp) c (by simp) hac)
  -- Helper: any two triangles in `G` must share an edge (otherwise `nu G ≥ 2`).
  have hpair_meet : ∀ t₁ ∈ triangles G, ∀ t₂ ∈ triangles G,
      ¬ Disjoint (triangleEdges t₁) (triangleEdges t₂) := by
    intro t₁ ht₁ t₂ ht₂ hdisj
    have hne : t₁ ≠ t₂ := by
      rintro rfl
      obtain ⟨x, y, z, hxy, _, _, rfl⟩ := Finset.card_eq_three.1 (Finset.mem_filter.1 ht₁).2.1
      have he : s(x, y) ∈ triangleEdges {x, y, z} := mem_triangleEdges_iff.2 ⟨by simp, by simp, hxy⟩
      exact Finset.disjoint_left.1 hdisj he he
    have hpack : IsPacking G {t₁, t₂} := by
      refine ⟨?_, fun s₁ hs₁ s₂ hs₂ hsne => ?_⟩
      · intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> assumption
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
        · exact False.elim (hsne rfl)
        · exact hdisj
        · exact hdisj.symm
        · exact False.elim (hsne rfl)
    have hle := card_le_nu hpack
    rw [Finset.card_pair hne, hnu] at hle
    omega
  -- Check if any 2-edge subset of `{a, b, c}` is already a cover.
  by_cases hc1 : IsCover G {s(a, b), s(b, c)}
  · exact (tau_le_card hc1).trans Finset.card_le_two
  by_cases hc2 : IsCover G {s(b, c), s(a, c)}
  · exact (tau_le_card hc2).trans Finset.card_le_two
  by_cases hc3 : IsCover G {s(a, b), s(a, c)}
  · exact (tau_le_card hc3).trans Finset.card_le_two
  -- None of the 3 pairs of edges of `{a, b, c}` covers all triangles, so there exist triangles
  -- `T₃` hitting only `s(a, c)`, `T₁` hitting only `s(a, b)`, and `T₂` hitting only `s(b, c)`.
  have hsub1 : ({s(a, b), s(b, c)} : Finset (Sym2 V)) ⊆ G.edgeFinset := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hsub2 : ({s(b, c), s(a, c)} : Finset (Sym2 V)) ⊆ G.edgeFinset := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hsub3 : ({s(a, b), s(a, c)} : Finset (Sym2 V)) ⊆ G.edgeFinset := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hex3 : ∃ T₃ ∈ triangles G, Disjoint {s(a, b), s(b, c)} (triangleEdges T₃) := by
    by_contra h; push Not at h; exact hc1 ⟨hsub1, h⟩
  have hex1 : ∃ T₁ ∈ triangles G, Disjoint {s(b, c), s(a, c)} (triangleEdges T₁) := by
    by_contra h; push Not at h; exact hc2 ⟨hsub2, h⟩
  have hex2 : ∃ T₂ ∈ triangles G, Disjoint {s(a, b), s(a, c)} (triangleEdges T₂) := by
    by_contra h; push Not at h; exact hc3 ⟨hsub3, h⟩
  obtain ⟨T₃, hT₃, hT₃_disj⟩ := hex3
  obtain ⟨T₁, hT₁, hT₁_disj⟩ := hex1
  obtain ⟨T₂, hT₂, hT₂_disj⟩ := hex2
  -- Extract the third vertex of each of `T₃, T₁, T₂`.
  have hT₃_ac : a ∈ T₃ ∧ c ∈ T₃ ∧ b ∉ T₃ := by
    obtain ⟨e, heT, he₃⟩ := Finset.not_disjoint_iff.1 (hpair_meet _ hT_tri _ hT₃)
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_triangleEdges_iff] at heT he₃
      simp only [Finset.mem_insert, Finset.mem_singleton] at heT
      have hnot_ab : s(a, b) ∉ triangleEdges T₃ := Finset.disjoint_left.1 hT₃_disj (by simp)
      have hnot_bc : s(b, c) ∉ triangleEdges T₃ := Finset.disjoint_left.1 hT₃_disj (by simp)
      have h1 : a ∈ T₃ ∧ c ∈ T₃ := by
        rcases heT with ⟨(rfl | rfl | rfl), (rfl | rfl | rfl), hne⟩
        · exact False.elim (hne rfl)
        · exact False.elim (hnot_ab (mem_triangleEdges_iff.2 he₃))
        · exact ⟨he₃.1, he₃.2.1⟩
        · exact False.elim (hnot_ab (mem_triangleEdges_iff.2 ⟨he₃.2.1, he₃.1, he₃.2.2.symm⟩))
        · exact False.elim (hne rfl)
        · exact False.elim (hnot_bc (mem_triangleEdges_iff.2 he₃))
        · exact ⟨he₃.2.1, he₃.1⟩
        · exact False.elim (hnot_bc (mem_triangleEdges_iff.2 ⟨he₃.2.1, he₃.1, he₃.2.2.symm⟩))
        · exact False.elim (hne rfl)
      refine ⟨h1.1, h1.2, fun hb₃ => hnot_ab (mem_triangleEdges_iff.2 ⟨h1.1, hb₃, hab⟩)⟩
  have hT₁_ab : a ∈ T₁ ∧ b ∈ T₁ ∧ c ∉ T₁ := by
    obtain ⟨e, heT, he₁⟩ := Finset.not_disjoint_iff.1 (hpair_meet _ hT_tri _ hT₁)
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_triangleEdges_iff] at heT he₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at heT
      have hnot_bc : s(b, c) ∉ triangleEdges T₁ := Finset.disjoint_left.1 hT₁_disj (by simp)
      have hnot_ac : s(a, c) ∉ triangleEdges T₁ := Finset.disjoint_left.1 hT₁_disj (by simp)
      have h1 : a ∈ T₁ ∧ b ∈ T₁ := by
        rcases heT with ⟨(rfl | rfl | rfl), (rfl | rfl | rfl), hne⟩
        · exact False.elim (hne rfl)
        · exact ⟨he₁.1, he₁.2.1⟩
        · exact False.elim (hnot_ac (mem_triangleEdges_iff.2 he₁))
        · exact ⟨he₁.2.1, he₁.1⟩
        · exact False.elim (hne rfl)
        · exact False.elim (hnot_bc (mem_triangleEdges_iff.2 he₁))
        · exact False.elim (hnot_ac (mem_triangleEdges_iff.2 ⟨he₁.2.1, he₁.1, he₁.2.2.symm⟩))
        · exact False.elim (hnot_bc (mem_triangleEdges_iff.2 ⟨he₁.2.1, he₁.1, he₁.2.2.symm⟩))
        · exact False.elim (hne rfl)
      refine ⟨h1.1, h1.2, fun hc₁ => hnot_ac (mem_triangleEdges_iff.2 ⟨h1.1, hc₁, hac⟩)⟩
  -- Since `T₃` and `T₁` must share an edge, they must share a second vertex `x ≠ a`!
  obtain ⟨e₁₃, he₃, he₁⟩ := Finset.not_disjoint_iff.1 (hpair_meet _ hT₃ _ hT₁)
  induction e₁₃ using Sym2.ind with
  | _ p q =>
    rw [mem_triangleEdges_iff] at he₃ he₁
    -- At least one of `p, q` is distinct from `a`, and belongs to both `T₃` and `T₁` (so `∉ {a, b, c}`).
    have hex_x : ∃ x : V, x ∈ T₃ ∧ x ∈ T₁ ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
      by_cases hpa : p = a
      · refine ⟨q, he₃.2.1, he₁.2.1, ?_, ?_, ?_⟩
        · rw [hpa] at he₃; exact he₃.2.2.symm
        · intro hqb; subst hqb; exact hT₃_ac.2.2 he₃.2.1
        · intro hqc; subst hqc; exact hT₁_ab.2.2 he₁.2.1
      · refine ⟨p, he₃.1, he₁.1, hpa, ?_, ?_⟩
        · intro hpb; subst hpb; exact hT₃_ac.2.2 he₃.1
        · intro hpc; subst hpc; exact hT₁_ab.2.2 he₁.1
    obtain ⟨x, hx₃, hx₁, hxa, hxb, hxc⟩ := hex_x
    have hT₁_eq : T₁ = {a, b, x} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hT₁_ab.1
        · exact hT₁_ab.2.1
        · exact hx₁
      · have hcard3 : ({a, b, x} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hxa.symm]),
              Finset.card_insert_of_notMem (by simp [hxb.symm]), Finset.card_singleton]
        rw [hcard3, (Finset.mem_filter.1 hT₁).2.1]
    have hcx_e : s(c, x) ∈ G.edgeFinset :=
      SimpleGraph.mem_edgeFinset.2 ((Finset.mem_filter.1 hT₃).2.2 c hT₃_ac.2.1 x hx₃ hxc.symm)
    -- Now `{s(a, b), s(c, x)}` is a triangle edge cover of `G` of size `≤ 2`!
    have hcov : IsCover G {s(a, b), s(c, x)} := by
      constructor
      · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption
      · intro t ht hdisj
        have hnot_ab : s(a, b) ∉ triangleEdges t := Finset.disjoint_left.1 hdisj (by simp)
        have hnot_cx : s(c, x) ∉ triangleEdges t := Finset.disjoint_left.1 hdisj (by simp)
        -- `t` must share an edge with `{a, b, c}` AND an edge with `T₁ = {a, b, x}`.
        obtain ⟨eA, heA_T, heA_t⟩ := Finset.not_disjoint_iff.1 (hpair_meet _ hT_tri _ ht)
        obtain ⟨eB, heB_T₁, heB_t⟩ := Finset.not_disjoint_iff.1 (hpair_meet _ hT₁ _ ht)
        rw [hT₁_eq] at heB_T₁
        induction eA using Sym2.ind with
        | _ u₁ v₁ =>
          induction eB using Sym2.ind with
          | _ u₂ v₂ =>
            rw [mem_triangleEdges_iff] at heA_T heA_t heB_T₁ heB_t
            simp only [Finset.mem_insert, Finset.mem_singleton] at heA_T heB_T₁
            have hc_in : c ∈ t ∧ (a ∈ t ∨ b ∈ t) := by
              rcases heA_T with ⟨(rfl | rfl | rfl), (rfl | rfl | rfl), hne⟩
              · exact False.elim (hne rfl)
              · exact False.elim (hnot_ab (mem_triangleEdges_iff.2 heA_t))
              · exact ⟨heA_t.2.1, Or.inl heA_t.1⟩
              · exact False.elim (hnot_ab (mem_triangleEdges_iff.2 ⟨heA_t.2.1, heA_t.1, heA_t.2.2.symm⟩))
              · exact False.elim (hne rfl)
              · exact ⟨heA_t.2.1, Or.inr heA_t.1⟩
              · exact ⟨heA_t.1, Or.inl heA_t.2.1⟩
              · exact ⟨heA_t.1, Or.inr heA_t.2.1⟩
              · exact False.elim (hne rfl)
            have hx_in : x ∈ t := by
              rcases heB_T₁ with ⟨(rfl | rfl | rfl), (rfl | rfl | rfl), hne⟩
              · exact False.elim (hne rfl)
              · exact False.elim (hnot_ab (mem_triangleEdges_iff.2 heB_t))
              · exact heB_t.2.1
              · exact False.elim (hnot_ab (mem_triangleEdges_iff.2 ⟨heB_t.2.1, heB_t.1, heB_t.2.2.symm⟩))
              · exact False.elim (hne rfl)
              · exact heB_t.2.1
              · exact heB_t.1
              · exact heB_t.1
              · exact False.elim (hne rfl)
            exact hnot_cx (mem_triangleEdges_iff.2 ⟨hc_in.1, hx_in, hxc.symm⟩)
    exact (tau_le_card hcov).trans Finset.card_le_two

/-- **Combined `ν(G) ≤ 1` Theorem (`tuza_of_nu_le_one`):** Every finite simple graph with
`ν(G) ≤ 1` satisfies Tuza's conjecture `τ(G) ≤ 2 ν(G)`. -/
theorem tuza_of_nu_le_one {G : SimpleGraph V} [DecidableRel G.Adj] (h : nu G ≤ 1) :
    SatisfiesTuza G := by
  unfold SatisfiesTuza
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · rw [tuza_of_nu_eq_zero h0, h0]
  · rw [h1]; exact tuza_of_nu_eq_one h1

/-! ## Section 4: Triangle-Separated Decomposition Reduction -/

/-- **Block / Component Decomposition Reduction (`tuza_of_triangle_split`):**
If `G₁ ≤ G` and `G₂ ≤ G` are edge-disjoint subgraphs such that every triangle of `G` belongs
to `G₁` or `G₂`, then `ν(G₁) + ν(G₂) ≤ ν(G)` and `τ(G) ≤ τ(G₁) + τ(G₂)`; hence Tuza's
conjecture for `G₁` and `G₂` implies Tuza's conjecture for `G`. -/
theorem tuza_of_triangle_split {G G₁ G₂ : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h1_le : G₁ ≤ G) (h2_le : G₂ ≤ G)
    (hdisj_edges : Disjoint G₁.edgeFinset G₂.edgeFinset)
    (htri_cover : triangles G ⊆ triangles G₁ ∪ triangles G₂)
    (hT1 : SatisfiesTuza G₁) (hT2 : SatisfiesTuza G₂) :
    SatisfiesTuza G := by
  have hsub1 : triangles G₁ ⊆ triangles G := by
    intro t ht; rw [triangles, Finset.mem_filter] at ht ⊢
    exact ⟨Finset.mem_univ _, ht.2.1, fun u hu v hv hne => h1_le (ht.2.2 u hu v hv hne)⟩
  have hsub2 : triangles G₂ ⊆ triangles G := by
    intro t ht; rw [triangles, Finset.mem_filter] at ht ⊢
    exact ⟨Finset.mem_univ _, ht.2.1, fun u hu v hv hne => h2_le (ht.2.2 u hu v hv hne)⟩
  -- 1. `nu G₁ + nu G₂ ≤ nu G`
  obtain ⟨P₁, hP₁, hP₁card⟩ := exists_max_packing G₁
  obtain ⟨P₂, hP₂, hP₂card⟩ := exists_max_packing G₂
  have hP_disj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have hcard := (Finset.mem_filter.1 (hP₁.1 ht₁)).2.1
    obtain ⟨a, b, c, hab, _, _, rfl⟩ := Finset.card_eq_three.1 hcard
    have he : s(a, b) ∈ triangleEdges {a, b, c} := mem_triangleEdges_iff.2 ⟨by simp, by simp, hab⟩
    exact Finset.disjoint_left.1 hdisj_edges
      (triangleEdges_subset_edgeFinset (hP₁.1 ht₁) he)
      (triangleEdges_subset_edgeFinset (hP₂.1 ht₂) he)
  have hP_union : IsPacking G (P₁ ∪ P₂) := by
    refine ⟨Finset.union_subset (hP₁.1.trans hsub1) (hP₂.1.trans hsub2), fun t₁ ht₁ t₂ ht₂ hne => ?_⟩
    simp only [Finset.mem_union] at ht₁ ht₂
    rcases ht₁ with ht₁ | ht₁ <;> rcases ht₂ with ht₂ | ht₂
    · exact hP₁.2 t₁ ht₁ t₂ ht₂ hne
    · exact Disjoint.mono
        (triangleEdges_subset_edgeFinset (hP₁.1 ht₁))
        (triangleEdges_subset_edgeFinset (hP₂.1 ht₂)) hdisj_edges
    · exact (Disjoint.mono
        (triangleEdges_subset_edgeFinset (hP₁.1 ht₂))
        (triangleEdges_subset_edgeFinset (hP₂.1 ht₁)) hdisj_edges).symm
    · exact hP₂.2 t₁ ht₁ t₂ ht₂ hne
  have hnu_add : nu G₁ + nu G₂ ≤ nu G := by
    rw [← hP₁card, ← hP₂card, ← Finset.card_union_of_disjoint hP_disj]
    exact card_le_nu hP_union
  -- 2. `tau G ≤ tau G₁ + tau G₂`
  obtain ⟨E₁, hE₁, hE₁card⟩ := exists_min_cover G₁
  obtain ⟨E₂, hE₂, hE₂card⟩ := exists_min_cover G₂
  have hE_union : IsCover G (E₁ ∪ E₂) := by
    refine ⟨Finset.union_subset (hE₁.1.trans (SimpleGraph.edgeFinset_mono h1_le))
      (hE₂.1.trans (SimpleGraph.edgeFinset_mono h2_le)), fun t ht => ?_⟩
    rcases Finset.mem_union.1 (htri_cover ht) with ht₁ | ht₂
    · intro hdisj
      exact hE₁.2 t ht₁ (Finset.disjoint_of_subset_left Finset.subset_union_left hdisj)
    · intro hdisj
      exact hE₂.2 t ht₂ (Finset.disjoint_of_subset_left Finset.subset_union_right hdisj)
  have htau_add : tau G ≤ tau G₁ + tau G₂ := by
    calc tau G ≤ (E₁ ∪ E₂).card := tau_le_card hE_union
      _ ≤ E₁.card + E₂.card := Finset.card_union_le E₁ E₂
      _ = tau G₁ + tau G₂ := by rw [hE₁card, hE₂card]
  unfold SatisfiesTuza at hT1 hT2 ⊢
  omega

end BasicLemmas

/-! ## Section 5: Certified Sharpness Witnesses (`K₄` and `K₅`) -/

section SharpnessWitnesses

/-- **Sharpness at `ν = 1` (`k4_tuza_sharp`):** `K₄` has `ν(K₄) = 1` and `τ(K₄) = 2 = 2 ν(K₄)`. -/
theorem k4_tuza_sharp :
    nu (⊤ : SimpleGraph (Fin 4)) = 1 ∧ tau (⊤ : SimpleGraph (Fin 4)) = 2 := by
  constructor <;> decide

/-- **Sharpness at `ν = 2` (`k5_tuza_sharp`):** `K₅` has `ν(K₅) = 2` and `τ(K₅) = 4 = 2 ν(K₅)`. -/
theorem k5_tuza_sharp :
    nu (⊤ : SimpleGraph (Fin 5)) = 2 ∧ tau (⊤ : SimpleGraph (Fin 5)) = 4 := by
  constructor
  · -- Upper bound `nu K₅ ≤ 2` since `K₅` has `10` edges and each triangle uses `3` edges (`3 * 3 = 9 ≤ 10`,
    -- wait: could 3 edge-disjoint triangles exist in `K₅`? No, every vertex has degree `4`, and each
    -- triangle incident to a vertex uses `2` edges, so each vertex lies in `≤ 2` packed triangles,
    -- giving `3 * |P| ≤ 5 * 2 = 10`? Wait: `3 * 3 = 9 ≤ 10`, so check directly why `|P| ≤ 2`:
    -- if `|P| = 3`, 9 of 10 edges are used, leaving 1 edge `e = {u, v}` unused; then `u` and `v` have
    -- degree 3 in the union of triangles, impossible since every vertex has EVEN degree in any
    -- edge-disjoint union of triangles!).
    apply le_antisymm
    · -- Prove `nu K₅ ≤ 2` via degree parity: if `|P| ≥ 3`, then `U = P.biUnion triangleEdges`
      -- has `|U| = 3 * |P| ≥ 9` edges out of `10`, so `|U| = 9`, leaving a unique missing edge
      -- `s(x, y)`, which gives `x` odd degree `3` in `U`, contradicting that every vertex has
      -- even degree in any edge-disjoint union of triangles!
      obtain ⟨P, hP, hPcard⟩ := exists_max_packing (⊤ : SimpleGraph (Fin 5))
      rw [← hPcard]
      by_contra hgt
      have hge3 : 3 ≤ P.card := by omega
      let U : Finset (Sym2 (Fin 5)) := P.biUnion triangleEdges
      have hU_sub : U ⊆ (⊤ : SimpleGraph (Fin 5)).edgeFinset := by
        intro e he
        rcases Finset.mem_biUnion.1 he with ⟨t, htP, het⟩
        exact triangleEdges_subset_edgeFinset (hP.1 htP) het
      have hU_card : U.card = 3 * P.card := by
        rw [Finset.card_biUnion (fun t₁ ht₁ t₂ ht₂ hne => hP.2 t₁ ht₁ t₂ ht₂ hne)]
        calc ∑ t ∈ P, (triangleEdges t).card
            = ∑ _t ∈ P, 3 := Finset.sum_congr rfl fun t htP =>
                card_triangleEdges_eq_three (mem_triangles_card (hP.1 htP))
          _ = 3 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hK5_card : ((⊤ : SimpleGraph (Fin 5)).edgeFinset).card = 10 := by decide
      have hU_le10 : U.card ≤ 10 := by rw [← hK5_card]; exact Finset.card_le_card hU_sub
      have hU_eq9 : U.card = 9 := by omega
      have hmiss_card : ((⊤ : SimpleGraph (Fin 5)).edgeFinset \ U).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hU_sub, hK5_card, hU_eq9]
      obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.1 hmiss_card
      have he₀_mem : e₀ ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset \ U := by rw [he₀_eq]; simp
      induction e₀ using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := SimpleGraph.mem_edgeFinset.1 (Finset.mem_sdiff.1 he₀_mem).1
        -- Degree of `x` in `U` is `4 - 1 = 3` (odd)!
        have hdeg_x : (U.filter (x ∈ ·)).card = 3 := by
          have hK5_all : ∀ z : Fin 5, (((⊤ : SimpleGraph (Fin 5)).edgeFinset).filter (z ∈ ·)).card = 4 := by
            decide
          have hK5_x := hK5_all x
          have hpart : (U.filter (x ∈ ·)).card + ((((⊤ : SimpleGraph (Fin 5)).edgeFinset \ U).filter (x ∈ ·))).card =
              (((⊤ : SimpleGraph (Fin 5)).edgeFinset).filter (x ∈ ·)).card := by
            have hdisj : Disjoint (U.filter (x ∈ ·)) (((⊤ : SimpleGraph (Fin 5)).edgeFinset \ U).filter (x ∈ ·)) :=
              Finset.disjoint_left.2 fun e h1 h2 =>
                (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 h1).1
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
              · exact ⟨hU_sub h1, h2⟩
              · exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              by_cases h : e ∈ U
              · exact Or.inl ⟨h, h2⟩
              · exact Or.inr ⟨⟨h1, h⟩, h2⟩
          have hmiss_x : ((((⊤ : SimpleGraph (Fin 5)).edgeFinset \ U).filter (x ∈ ·))).card = 1 := by
            rw [he₀_eq, Finset.filter_singleton]; simp
          omega
        -- Yet degree of `x` in `U = P.biUnion triangleEdges` is EVEN!
        have heven_x : Even (U.filter (x ∈ ·)).card := by
          have hfilt : U.filter (x ∈ ·) = P.biUnion (fun t => (triangleEdges t).filter (x ∈ ·)) := by
            ext e
            simp only [U, Finset.mem_filter, Finset.mem_biUnion]
            exact ⟨fun ⟨⟨a, ha, he⟩, hx⟩ => ⟨a, ha, he, hx⟩, fun ⟨a, ha, he, hx⟩ => ⟨⟨a, ha, he⟩, hx⟩⟩
          rw [hfilt, Finset.card_biUnion]
          · have hterm_all : ∀ (t : Finset (Fin 5)) (z : Fin 5),
                t.card = 3 → 2 ∣ ((triangleEdges t).filter (z ∈ ·)).card := by decide
            exact even_iff_two_dvd.2
              (Finset.dvd_sum fun t htP => hterm_all t x (mem_triangles_card (hP.1 htP)))
          · intro t₁ ht₁ t₂ ht₂ hne
            exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              (hP.2 t₁ ht₁ t₂ ht₂ hne)
        rw [hdeg_x] at heven_x
        rcases heven_x with ⟨m, hm⟩
        omega
    · have hpack : IsPacking (⊤ : SimpleGraph (Fin 5)) {{0, 1, 2}, {0, 3, 4}} := by decide
      exact (card_le_nu hpack)
  · -- `tau K₅ = 4`: lower bound `4 ≤ tau K₅` (by Turán's theorem: any triangle-free subgraph of `K₅`
    -- has at most `⌊5²/4⌋ = 6` edges, so we must delete at least `10 - 6 = 4` edges!) and upper bound `≤ 4`
    -- via `{s(0,1), s(1,2), s(0,2), s(3,4)}` (leaving `K_{3,2}`, which is bipartite and triangle-free!).
    apply le_antisymm
    · have hcov : IsCover (⊤ : SimpleGraph (Fin 5)) {s(0, 1), s(1, 2), s(0, 2), s(3, 4)} := by decide
      exact (tau_le_card hcov).trans (by decide)
    · -- Prove `4 ≤ tau K₅`: every cover `E'` of `K₅` has `|E'| ≥ 4` (since `K₅ \ E'` is triangle-free,
      -- and by Turán / Mantel on 5 vertices, any triangle-free graph on 5 vertices has `≤ 6` edges!).
      obtain ⟨E', hE', hE'card⟩ := exists_min_cover (⊤ : SimpleGraph (Fin 5))
      rw [← hE'card]
      by_contra hlt
      have hle3 : E'.card ≤ 3 := by omega
      -- Let `H` be `K₅` minus `E'`: `H` has `10 - |E'| ≥ 7` edges on 5 vertices, so `H` has a triangle!
      let F : Finset (Sym2 (Fin 5)) := (⊤ : SimpleGraph (Fin 5)).edgeFinset \ E'
      have hF_card : 7 ≤ F.card := by
        have h1 : ((⊤ : SimpleGraph (Fin 5)).edgeFinset).card = 10 := by decide
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hE'.1, h1]
        omega
      -- Every subset `F ⊆ K₅.edgeFinset` of size `≥ 7` contains a triangle!
      -- Proof: `∑ v, deg_F(v) = 2 * |F| ≥ 14`, so some vertex `u` has `deg_F(u) ≥ 3` (actually `≥ 3` since `5 * 2 = 10 < 14`).
      -- Let `N = N_F(u)` (`|N| ≥ 3`). If any two vertices in `N` are adjacent in `F`, they form a triangle with `u`!
      -- Otherwise `N` is an independent set of size `≥ 3` in `F`, so `F` has at most `|N| * (5 - |N|) + C(5 - |N|, 2)` edges:
      -- for `|N| = 3`: `3*2 + 1 = 7`? Wait: if `5 - |N| = 2`, the 2 vertices outside `N` are `u` and `w`;
      -- if `u ~ w` in `F` then `|N| = 4` (contradicts `|N| = 3`); so `u ≁ w` in `F`!
      -- Hence ALL edges of `F` go between `N` (size 3) and `{u, w}` (size 2), so `|F| ≤ 3 * 2 = 6 < 7`!!
      -- If `|N| = 4`: `N` is independent of size 4, so all edges of `F` touch `u`, giving `|F| ≤ 4 < 7`!
      have hex_u : ∃ u : Fin 5, 3 ≤ (F.filter (u ∈ ·)).card := by
        by_contra h
        push Not at h
        have hsum_le : ∑ u : Fin 5, (F.filter (u ∈ ·)).card ≤ 10 := by
          have : ∑ u : Fin 5, (F.filter (u ∈ ·)).card ≤ ∑ _u : Fin 5, 2 :=
            Finset.sum_le_sum fun u _ => by have := h u; omega
          simpa using this
        have hhand : ∑ u : Fin 5, (F.filter (u ∈ ·)).card = 2 * F.card := by
          have h1 : ∀ e ∈ F, (Finset.univ.filter (fun u : Fin 5 => u ∈ e)).card = 2 := by
            intro e he
            have he' : e ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset := (Finset.mem_sdiff.1 he).1
            induction e using Sym2.ind with
            | _ x y =>
              have hne : x ≠ y := SimpleGraph.mem_edgeFinset.1 he'
              have hset : Finset.univ.filter (fun u : Fin 5 => u ∈ s(x, y)) = {x, y} := by
                ext u; simp [Sym2.mem_iff]
              rw [hset, Finset.card_pair hne]
          calc ∑ u : Fin 5, (F.filter (u ∈ ·)).card
              = ∑ u : Fin 5, ∑ e ∈ F, if u ∈ e then 1 else 0 := by
                  apply Finset.sum_congr rfl; intro u _; rw [Finset.card_filter]
            _ = ∑ e ∈ F, ∑ u : Fin 5, if u ∈ e then 1 else 0 := Finset.sum_comm
            _ = ∑ e ∈ F, (Finset.univ.filter (fun u : Fin 5 => u ∈ e)).card := by
                  apply Finset.sum_congr rfl; intro e _; rw [Finset.card_filter]
            _ = ∑ _e ∈ F, 2 := Finset.sum_congr rfl h1
            _ = 2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      obtain ⟨u, hu_deg⟩ := hex_u
      let N : Finset (Fin 5) := Finset.univ.filter (fun w => s(u, w) ∈ F)
      have hN_card : 3 ≤ N.card := by
        have hbij : N.image (fun w => s(u, w)) = F.filter (u ∈ ·) := by
          ext e
          induction e using Sym2.ind with
          | _ x y =>
            simp only [N, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff]
            constructor
            · rintro ⟨w, hw, heq⟩
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hw, Or.inl rfl⟩
              · exact ⟨by rwa [Sym2.eq_swap], Or.inr rfl⟩
            · rintro ⟨hxy, rfl | rfl⟩
              · exact ⟨y, hxy, rfl⟩
              · exact ⟨x, by rwa [Sym2.eq_swap], Sym2.eq_swap⟩
        have hle := Finset.card_image_le (f := fun w => s(u, w)) (s := N)
        rw [hbij] at hle
        omega
      -- Every edge `s(x, y) ∈ F` cannot have both `x, y ∈ N` (otherwise `{u, x, y}` is a triangle in `F`,
      -- disjoint from `E'`, contradicting `hE'`!).
      have hN_indep : ∀ x ∈ N, ∀ y ∈ N, s(x, y) ∉ F := by
        intro x hx y hy hxy
        have hux : s(u, x) ∈ F := (Finset.mem_filter.1 hx).2
        have huy : s(u, y) ∈ F := (Finset.mem_filter.1 hy).2
        have hne_ux : u ≠ x := SimpleGraph.mem_edgeFinset.1 (Finset.mem_sdiff.1 hux).1
        have hne_uy : u ≠ y := SimpleGraph.mem_edgeFinset.1 (Finset.mem_sdiff.1 huy).1
        have hne_xy : x ≠ y := SimpleGraph.mem_edgeFinset.1 (Finset.mem_sdiff.1 hxy).1
        have htri : ({u, x, y} : Finset (Fin 5)) ∈ triangles (⊤ : SimpleGraph (Fin 5)) := by
          apply mem_triangles_intro
          · rw [Finset.card_insert_of_notMem (by simp [hne_ux, hne_uy]),
                Finset.card_insert_of_notMem (by simp [hne_xy]), Finset.card_singleton]
          · intro a _ b _ hab; exact hab
        have hdisj : Disjoint E' (triangleEdges {u, x, y}) := by
          rw [Finset.disjoint_left]
          intro e heE het
          induction e using Sym2.ind with
          | _ p q =>
            rw [mem_triangleEdges_iff] at het
            simp only [Finset.mem_insert, Finset.mem_singleton] at het
            rcases het with ⟨(rfl | rfl | rfl), (rfl | rfl | rfl), hne⟩
            · exact hne rfl
            · exact (Finset.mem_sdiff.1 hux).2 heE
            · exact (Finset.mem_sdiff.1 huy).2 heE
            · exact (Finset.mem_sdiff.1 hux).2 (by rwa [Sym2.eq_swap])
            · exact hne rfl
            · exact (Finset.mem_sdiff.1 hxy).2 heE
            · exact (Finset.mem_sdiff.1 huy).2 (by rwa [Sym2.eq_swap])
            · exact (Finset.mem_sdiff.1 hxy).2 (by rwa [Sym2.eq_swap])
            · exact hne rfl
        exact hE'.2 _ htri hdisj
      -- Also `u ∉ N`, and `u` has NO edge in `F` to any vertex in `Finset.univ \ N`!
      have hu_notin : u ∉ N := by
        intro huN
        have hne : u ≠ u := SimpleGraph.mem_edgeFinset.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 huN).2).1
        exact hne rfl
      -- Therefore every edge of `F` has one endpoint in `N` and the other in `Finset.univ \ N`!
      have hF_sub : F ⊆ (N ×ˢ (Finset.univ \ N)).image (fun p => s(p.1, p.2)) := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hne : x ≠ y := SimpleGraph.mem_edgeFinset.1 (Finset.mem_sdiff.1 he).1
          by_cases hxN : x ∈ N
          · have hyN : y ∉ N := fun hy => hN_indep x hxN y hy he
            exact Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hxN, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hyN⟩⟩, rfl⟩
          · by_cases hyN : y ∈ N
            · exact Finset.mem_image.2 ⟨(y, x), Finset.mem_product.2 ⟨hyN, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hxN⟩⟩, Sym2.eq_swap⟩
            · -- Neither `x` nor `y` is in `N`. Since `|N| ≥ 3` and `|Fin 5| = 5`, `Finset.univ \ N` has size `≤ 2`,
              -- so `{x, y} = Finset.univ \ N`, hence one of `x, y` must be `u`, contradicting `x, y ∉ N`!
              have hcompl_le : (Finset.univ \ N).card ≤ 2 := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
                omega
              have hsub3 : ({u, x, y} : Finset (Fin 5)) ⊆ Finset.univ \ N := by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl <;> exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by assumption⟩
              have hcard_le := Finset.card_le_card hsub3
              have hux_or : u = x ∨ u = y := by
                by_contra hnot
                push Not at hnot
                have h3 : ({u, x, y} : Finset (Fin 5)).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]),
                      Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
                omega
              rcases hux_or with rfl | rfl
              · exact False.elim (hyN (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩))
              · exact False.elim (hxN (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [Sym2.eq_swap]⟩))
      have hF_le : F.card ≤ N.card * (5 - N.card) := by
        calc F.card ≤ ((N ×ˢ (Finset.univ \ N)).image (fun p => s(p.1, p.2))).card := Finset.card_le_card hF_sub
          _ ≤ (N ×ˢ (Finset.univ \ N)).card := Finset.card_image_le
          _ = N.card * (Finset.univ \ N).card := Finset.card_product _ _
          _ = N.card * (5 - N.card) := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hN_le5 : N.card ≤ 5 := by
        calc N.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = 5 := by decide
      -- For `3 ≤ N.card ≤ 5`, `N.card * (5 - N.card) ≤ 6 < 7 ≤ F.card`, contradiction!
      interval_cases hN : N.card <;> omega

end SharpnessWitnesses

end MATH10250

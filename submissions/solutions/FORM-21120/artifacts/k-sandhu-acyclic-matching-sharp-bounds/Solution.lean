import Mathlib

/-!
# Acyclic matching bounds for complementary graphs

The problem is the acyclic-matching case of the sum and product questions in
Section 6 of Fenstermacher, Ganguly, Hedetniemi and Laskar, arXiv:1805.03334.
-/

namespace AcyclicMatchingBounds

open SimpleGraph

/-- A matching enumerated by consecutive pairs. Acyclicity concerns all edges
induced by the endpoints in the original graph. -/
def HasAcyclicMatching {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ e : Fin (2 * k) ↪ V,
    (G.comap e).IsAcyclic ∧
      ∀ i : Fin k, G.Adj (e ⟨2 * i.val, by have := i.isLt; omega⟩)
        (e ⟨2 * i.val + 1, by have := i.isLt; omega⟩)

private theorem induced_range_acyclic {V W : Type*} {G : SimpleGraph V}
    (e : W ↪ V) (h : (G.comap e).IsAcyclic) :
    (G.induce (Set.range e)).IsAcyclic := by
  let f : W ≃ Set.range e := Equiv.ofInjective e e.injective
  apply h.comap (f := ⟨f.symm, ?_⟩) f.symm.injective
  intro u v huv
  change G.Adj (e (f.symm u)) (e (f.symm v))
  have hu : e (f.symm u) = u.val := congrArg Subtype.val (f.apply_symm_apply u)
  have hv : e (f.symm v) = v.val := congrArg Subtype.val (f.apply_symm_apply v)
  change G.Adj u.val v.val at huv
  simpa only [hu, hv] using huv

private theorem compl_comap {V W : Type*} (G : SimpleGraph V) (f : W ↪ V) :
    Gᶜ.comap f = (G.comap f)ᶜ := by
  ext u v
  simp only [SimpleGraph.comap_adj, SimpleGraph.compl_adj]
  exact and_congr_left' (f.injective.ne_iff)

private theorem twoForests_card_le_four {V : Type*} [Finite V]
    (G : SimpleGraph V) (h : G.IsAcyclic) (hc : Gᶜ.IsAcyclic) :
    Nat.card V ≤ 4 := by
  classical
  by_contra! hV
  letI : Nonempty V := (Nat.card_pos_iff.mp (show 0 < Nat.card V by omega)).1
  letI := Fintype.ofFinite V
  have h₁ := h.ncard_edgeSet_add_one_le_card
  have h₂ := hc.ncard_edgeSet_add_one_le_card
  have htotal : G.edgeSet.ncard + Gᶜ.edgeSet.ncard = (Nat.card V).choose 2 := by
    rw [← Set.ncard_union_eq (SimpleGraph.disjoint_edgeSet.mpr disjoint_compl_right),
      ← SimpleGraph.edgeSet_sup, sup_compl_eq_top]
    rw [Set.ncard_eq_toFinset_card']
    rw [← SimpleGraph.edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Nat.card_eq_fintype_card]
  rw [Nat.choose_two_right] at htotal
  have hmul := Nat.mul_le_mul_left (Nat.card V) (show 4 ≤ Nat.card V - 1 by omega)
  rw [Nat.mul_comm (Nat.card V) 4] at hmul
  omega

/-- The endpoint sets of an acyclic matching and a complementary one overlap
in at most four vertices. This holds for any two such matchings. -/
theorem sum_le {V : Type*} [Finite V] {G : SimpleGraph V} {a b : ℕ}
    (ha : HasAcyclicMatching G a) (hb : HasAcyclicMatching Gᶜ b) :
    a + b ≤ Nat.card V / 2 + 2 := by
  obtain ⟨e, he, _⟩ := ha
  obtain ⟨f, hf, _⟩ := hb
  let s : Set V := Set.range e
  let t : Set V := Set.range f
  let g : (s ∩ t : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let es : (s ∩ t : Set V) ↪ s := ⟨fun v => ⟨v.val, v.property.1⟩,
    fun _ _ h => Subtype.ext (congrArg (fun v : s => v.val) h)⟩
  let ft : (s ∩ t : Set V) ↪ t := ⟨fun v => ⟨v.val, v.property.2⟩,
    fun _ _ h => Subtype.ext (congrArg (fun v : t => v.val) h)⟩
  have hs : (G.comap g).IsAcyclic := (induced_range_acyclic e he).of_comap es
  have ht : (Gᶜ.comap g).IsAcyclic := (induced_range_acyclic f hf).of_comap ft
  rw [compl_comap] at ht
  have hi : (s ∩ t).ncard ≤ 4 := twoForests_card_le_four (G.comap g) hs ht
  have hsc : s.ncard = 2 * a := by
    rw [Set.ncard_range_of_injective e.injective, Nat.card_fin]
  have htc : t.ncard = 2 * b := by
    rw [Set.ncard_range_of_injective f.injective, Nat.card_fin]
  have hu : (s ∪ t).ncard ≤ Nat.card V := by
    simpa only [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ (s ∪ t))
  have hc := Set.ncard_union_add_ncard_inter s t
  omega

private theorem product_bound (a b s : ℕ) (h : a + b ≤ s) :
    a * b ≤ (s * s) / 4 := by
  have h₁ : 4 * (a * b) ≤ (a + b) * (a + b) := by
    exact_mod_cast (show (4 : ℤ) * ((a : ℤ) * (b : ℤ)) ≤
      ((a : ℤ) + (b : ℤ)) * ((a : ℤ) + (b : ℤ)) by
        nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))])
  have h₂ := Nat.mul_le_mul h h
  omega

theorem product_le {V : Type*} [Finite V] {G : SimpleGraph V} {a b : ℕ}
    (ha : HasAcyclicMatching G a) (hb : HasAcyclicMatching Gᶜ b) :
    a * b ≤ ((Nat.card V / 2 + 2) * (Nat.card V / 2 + 2)) / 4 :=
  product_bound a b _ (sum_le ha hb)

private def consecutive (u v : ℕ) : Prop := u + 1 = v ∨ v + 1 = u

/-- A four-vertex path followed by disjoint edges, in endpoint order. -/
private def forestAdj (u v : ℕ) : Prop :=
  consecutive u v ∧ ((u < 4 ∧ v < 4) ∨ u / 2 = v / 2)

private theorem forestAdj_symm {u v : ℕ} (h : forestAdj u v) : forestAdj v u := by
  rcases h with ⟨h₁, h₂⟩
  exact ⟨h₁.symm, h₂.elim (fun h => Or.inl ⟨h.2, h.1⟩) (Or.inr ∘ Eq.symm)⟩

private def pairForest (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := forestAdj u.val v.val
  symm := ⟨fun _ _ h => forestAdj_symm h⟩
  loopless := ⟨fun _ h => by have := h.1; unfold consecutive at this; omega⟩

private theorem pairForest_acyclic (n : ℕ) : (pairForest n).IsAcyclic := by
  apply (isAcyclic_pathGraph n).anti
  intro u v h
  exact pathGraph_adj.mpr h.1

/-- The order 2,0,3,1 traverses the complementary four-vertex path. -/
private def turn (i : ℕ) : ℕ := if i % 2 = 0 then 2 + i / 2 else i / 2

private theorem turn_lt {i : ℕ} (h : i < 4) : turn i < 4 := by
  interval_cases i <;> decide

private theorem turn_inj {i j : ℕ} (hi : i < 4) (hj : j < 4) (h : turn i = turn j) :
    i = j := by
  interval_cases i <;> interval_cases j <;> simp_all [turn]

private theorem core_complement {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    (turn i ≠ turn j ∧ ¬ forestAdj (turn i) (turn j)) ↔ forestAdj i j := by
  interval_cases i <;> interval_cases j <;> simp [turn, forestAdj, consecutive]

/-- Complete the two induced forests to a graph. The graph has the first
forest on the left endpoints and the complement of the second on the
right endpoints. Edges between the two private parts are immaterial. -/
private def gluedAdj (a u v : ℕ) : Prop :=
  if u < 2 * a ∧ v < 2 * a then forestAdj u v
  else u ≠ v ∧ ((u < 4 ∧ 2 * a ≤ v) ∨ (v < 4 ∧ 2 * a ≤ u) ∨
      (2 * a ≤ u ∧ 2 * a ≤ v ∧ ¬ forestAdj (u - 2 * a + 4) (v - 2 * a + 4)))

private def gluedGraph (n a : ℕ) : SimpleGraph (Fin n) where
  Adj u v := gluedAdj a u.val v.val
  symm := by
    constructor
    intro u v h
    change gluedAdj a u.val v.val at h
    change gluedAdj a v.val u.val
    unfold gluedAdj at *
    by_cases h₀ : u.val < 2 * a ∧ v.val < 2 * a
    · have hrev : v.val < 2 * a ∧ u.val < 2 * a := ⟨h₀.2, h₀.1⟩
      rw [if_pos h₀] at h
      rw [if_pos hrev]
      exact forestAdj_symm h
    · rw [if_neg h₀] at h
      rw [if_neg (fun h₁ => h₀ ⟨h₁.2, h₁.1⟩)]
      refine ⟨Ne.symm h.1, ?_⟩
      rcases h.2 with h₁ | h₁ | ⟨hu, hv, h₂⟩
      · exact Or.inr (Or.inl h₁)
      · exact Or.inl h₁
      · exact Or.inr (Or.inr ⟨hv, hu, fun he => h₂ (forestAdj_symm he)⟩)
  loopless := ⟨fun u h => by
    change gluedAdj a u.val u.val at h
    unfold gluedAdj at h
    split at h
    · have := h.1
      unfold consecutive at this
      omega
    · exact h.1 rfl⟩

private def rightLabel (a i : ℕ) : ℕ :=
  if i < 4 then turn i else 2 * a + (i - 4)

private theorem rightLabel_inj {a : ℕ} (ha : 2 ≤ a) :
    Function.Injective (rightLabel a) := by
  intro i j h
  by_cases hi : i < 4 <;> by_cases hj : j < 4
  · simp only [rightLabel, if_pos hi, if_pos hj] at h
    exact turn_inj hi hj h
  · have := turn_lt hi
    simp only [rightLabel, if_pos hi, if_neg hj] at h
    omega
  · have := turn_lt hj
    simp only [rightLabel, if_neg hi, if_pos hj] at h
    omega
  · simp only [rightLabel, if_neg hi, if_neg hj] at h
    omega

private def rightEmbedding {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hn : 2 * a + 2 * b ≤ n + 4) : Fin (2 * b) ↪ Fin n where
  toFun i := ⟨rightLabel a i.val, by
    have hi := i.isLt
    unfold rightLabel
    split
    · have := turn_lt ‹i.val < 4›
      omega
    · omega⟩
  inj' := fun _ _ h => Fin.ext (rightLabel_inj ha (congrArg Fin.val h))

private theorem right_comap {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hn : 2 * a + 2 * b ≤ n + 4) :
    ((gluedGraph n a)ᶜ.comap (rightEmbedding ha hb hn)) = pairForest (2 * b) := by
  ext i j
  rw [SimpleGraph.comap_adj, SimpleGraph.compl_adj]
  simp only [ne_eq, (rightEmbedding ha hb hn).injective.eq_iff, Fin.ext_iff]
  change (i.val ≠ j.val ∧ ¬ gluedAdj a (rightLabel a i.val) (rightLabel a j.val)) ↔
    forestAdj i.val j.val
  by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
  · have hi' := turn_lt hi
    have hj' := turn_lt hj
    have hleft : turn i.val < 2 * a ∧ turn j.val < 2 * a := by omega
    simpa only [rightLabel, if_pos hi, if_pos hj, gluedAdj, if_pos hleft, ne_eq,
      (show turn i.val = turn j.val ↔ i.val = j.val from ⟨turn_inj hi hj, congrArg turn⟩)]
      using core_complement hi hj
  · have hi' := turn_lt hi
    have hright : 2 * a ≤ 2 * a + (j.val - 4) := by omega
    have hleft : ¬ (turn i.val < 2 * a ∧ 2 * a + (j.val - 4) < 2 * a) := by omega
    simp only [rightLabel, if_pos hi, if_neg hj, gluedAdj, if_neg hleft]
    unfold forestAdj consecutive
    omega
  · have hj' := turn_lt hj
    have hright : 2 * a ≤ 2 * a + (i.val - 4) := by omega
    have hleft : ¬ (2 * a + (i.val - 4) < 2 * a ∧ turn j.val < 2 * a) := by omega
    simp only [rightLabel, if_neg hi, if_pos hj, gluedAdj, if_neg hleft]
    unfold forestAdj consecutive
    omega
  · have hleft :
        ¬ (2 * a + (i.val - 4) < 2 * a ∧ 2 * a + (j.val - 4) < 2 * a) := by omega
    have hi' : 2 * a + (i.val - 4) - 2 * a + 4 = i.val := by omega
    have hj' : 2 * a + (j.val - 4) - 2 * a + 4 = j.val := by omega
    simp only [rightLabel, if_neg hi, if_neg hj, gluedAdj, if_neg hleft, hi', hj']
    unfold forestAdj consecutive
    omega

private theorem consecutive_matching {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (e : Fin (2 * k) ↪ V) (h : G.comap e = pairForest (2 * k)) :
    HasAcyclicMatching G k := by
  refine ⟨e, h.symm ▸ pairForest_acyclic _, ?_⟩
  intro i
  change (G.comap e).Adj _ _
  rw [h]
  change forestAdj (2 * i.val) (2 * i.val + 1)
  unfold forestAdj consecutive
  omega

/-- Every pair of sizes at least two that meets the endpoint-count constraint
is realized by actual acyclic matchings in a graph and its complement. -/
theorem witnesses {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hn : 2 * a + 2 * b ≤ n + 4) :
    ∃ G : SimpleGraph (Fin n), HasAcyclicMatching G a ∧ HasAcyclicMatching Gᶜ b := by
  refine ⟨gluedGraph n a, ?_, consecutive_matching _ (right_comap ha hb hn)⟩
  have hal : 2 * a ≤ n := by omega
  apply consecutive_matching (Fin.castLEEmb hal)
  ext i j
  change gluedAdj a i.val j.val ↔ forestAdj i.val j.val
  have hleft : i.val < 2 * a ∧ j.val < 2 * a := ⟨i.isLt, j.isLt⟩
  simp only [gluedAdj, if_pos hleft]

private theorem balance_product (s : ℕ) :
    (s / 2) * ((s + 1) / 2) = (s * s) / 4 := by
  have h : ∃ t, s = 2 * t ∨ s = 2 * t + 1 := ⟨s / 2, by omega⟩
  obtain ⟨t, rfl | rfl⟩ := h
  · rw [show (2 * t) / 2 = t by omega, show (2 * t + 1) / 2 = t by omega,
      show (2 * t) * (2 * t) = 4 * (t * t) by ring]
    omega
  · rw [show (2 * t + 1) / 2 = t by omega, show (2 * t + 1 + 1) / 2 = t + 1 by omega,
      show (2 * t + 1) * (2 * t + 1) = 4 * (t * (t + 1)) + 1 by ring]
    omega

/-- One graph attains both upper bounds at every order at least four. -/
theorem upper_bounds_attained {n : ℕ} (hn : 4 ≤ n) :
    let s := n / 2 + 2
    ∃ (G : SimpleGraph (Fin n)) (a b : ℕ),
      HasAcyclicMatching G a ∧ HasAcyclicMatching Gᶜ b ∧
      a + b = s ∧ a * b = (s * s) / 4 := by
  dsimp only
  let s := n / 2 + 2
  let a := s / 2
  let b := (s + 1) / 2
  have hab : a + b = s := by dsimp [a, b]; omega
  have ha : 2 ≤ a := by dsimp [a, s]; omega
  have hb : 2 ≤ b := by dsimp [b, s]; omega
  have hsize : 2 * a + 2 * b ≤ n + 4 := by dsimp [s] at hab; omega
  obtain ⟨G, hG, hGc⟩ := witnesses ha hb hsize
  exact ⟨G, a, b, hG, hGc, hab, balance_product s⟩

private theorem empty_matching {V : Type*} (G : SimpleGraph V) :
    HasAcyclicMatching G 0 := by
  letI : Subsingleton (Fin (2 * 0)) := inferInstanceAs (Subsingleton (Fin 0))
  refine ⟨⟨fun i => Fin.elim0 i, ?_⟩, IsAcyclic.of_subsingleton, fun i => Fin.elim0 i⟩
  exact fun i => Fin.elim0 i

private theorem one_matching_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : HasAcyclicMatching G 1 := by
  let e : Fin 2 ↪ V := ⟨![u, v], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (h.ne hij)
    · exact False.elim (h.ne hij.symm)
    · rfl⟩
  refine ⟨e, IsAcyclic.of_card_le_two (by simp), ?_⟩
  intro i
  fin_cases i
  exact h

private theorem twice_le_card {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : HasAcyclicMatching G k) : 2 * k ≤ Nat.card V := by
  obtain ⟨e, _, _⟩ := h
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective e e.injective

private noncomputable def feasibleSizes {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finset ℕ := by
  classical
  exact (Finset.range (Nat.card V + 1)).filter (HasAcyclicMatching G)

private theorem mem_feasibleSizes {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ∈ feasibleSizes G ↔ HasAcyclicMatching G k := by
  classical
  unfold feasibleSizes
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨by have := twice_le_card h; omega, h⟩⟩

private theorem feasibleSizes_nonempty {V : Type*} [Finite V] (G : SimpleGraph V) :
    (feasibleSizes G).Nonempty :=
  ⟨0, mem_feasibleSizes.mpr (empty_matching G)⟩

/-- The maximum cardinality of an acyclic matching in a finite simple graph. -/
noncomputable def acyclicMatchingNumber {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  (feasibleSizes G).max' (feasibleSizes_nonempty G)

theorem has_maximum {V : Type*} [Finite V] (G : SimpleGraph V) :
    HasAcyclicMatching G (acyclicMatchingNumber G) :=
  mem_feasibleSizes.mp (Finset.max'_mem _ _)

theorem le_maximum {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : HasAcyclicMatching G k) : k ≤ acyclicMatchingNumber G :=
  Finset.le_max' _ _ (mem_feasibleSizes.mpr h)

private theorem empty_number {V : Type*} [Finite V] :
    acyclicMatchingNumber (⊥ : SimpleGraph V) = 0 := by
  have h := has_maximum (⊥ : SimpleGraph V)
  by_contra h₀
  obtain ⟨e, _, he⟩ := h
  exact he ⟨0, Nat.pos_of_ne_zero h₀⟩

private theorem complete_number_le_one {V : Type*} [Finite V] :
    acyclicMatchingNumber (⊤ : SimpleGraph V) ≤ 1 := by
  let k := acyclicMatchingNumber (⊤ : SimpleGraph V)
  obtain ⟨e, he, _⟩ := has_maximum (⊤ : SimpleGraph V)
  change (SimpleGraph.comap e (⊤ : SimpleGraph V)).IsAcyclic at he
  have htop : SimpleGraph.comap e (⊤ : SimpleGraph V) = ⊤ := by
    ext i j
    simp [SimpleGraph.comap_adj, e.injective.eq_iff]
  rw [htop] at he
  by_contra! hk
  have hk' : 2 ≤ k := by dsimp [k]; omega
  letI : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  have hcard := he.ncard_edgeSet_add_one_le_card
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.card_fin,
    Nat.choose_two_right] at hcard
  change (2 * k) * (2 * k - 1) / 2 + 1 ≤ 2 * k at hcard
  have hmul := Nat.mul_le_mul_left (2 * k) (show 2 ≤ 2 * k - 1 by omega)
  have hmul' : (2 * k) * 2 = 4 * k := by omega
  rw [hmul'] at hmul
  omega

/-- The complete graph and the empty graph attain both lower bounds. -/
theorem lower_bounds_attained (n : ℕ) :
    ∃ G : SimpleGraph (Fin n),
      acyclicMatchingNumber G + acyclicMatchingNumber Gᶜ = (if 2 ≤ n then 1 else 0) ∧
      acyclicMatchingNumber G * acyclicMatchingNumber Gᶜ = 0 := by
  refine ⟨⊥, ?_⟩
  rw [empty_number, compl_bot, Nat.zero_add, Nat.zero_mul]
  refine ⟨?_, rfl⟩
  split
  · rename_i hn
    have h : (⊤ : SimpleGraph (Fin n)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simp only [SimpleGraph.top_adj, ne_eq, Fin.ext_iff]
      decide
    exact le_antisymm complete_number_le_one (le_maximum (one_matching_of_adj h))
  · rename_i hn
    have h := twice_le_card (has_maximum (⊤ : SimpleGraph (Fin n)))
    rw [Nat.card_fin] at h
    omega

/-- Every finite order has the stated sharp sum lower bound. The product is
nonnegative by its type. -/
theorem lower_sum_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    (if 2 ≤ n then 1 else 0) ≤ acyclicMatchingNumber G + acyclicMatchingNumber Gᶜ := by
  split
  · rename_i hn
    let u : Fin n := ⟨0, by omega⟩
    let v : Fin n := ⟨1, by omega⟩
    by_cases h : G.Adj u v
    · have := le_maximum (one_matching_of_adj h)
      omega
    · have hne : u ≠ v := by
        intro huv
        have he : (0 : ℕ) = 1 := congrArg Fin.val huv
        omega
      have hc : Gᶜ.Adj u v := (SimpleGraph.compl_adj G u v).mpr ⟨hne, h⟩
      have := le_maximum (one_matching_of_adj hc)
      omega
  · exact Nat.zero_le _

/-- Sharp maximum sum at each graph order. -/
def maxSum (n : ℕ) : ℕ :=
  if n < 3 then n / 2 else if n = 3 then 2 else n / 2 + 2

/-- Sharp maximum product at each graph order. -/
def maxProduct (n : ℕ) : ℕ :=
  if n < 3 then 0 else if n = 3 then 1 else ((n / 2 + 2) * (n / 2 + 2)) / 4

private theorem two_vertices (G : SimpleGraph (Fin 2)) : G = ⊥ ∨ G = ⊤ := by
  classical
  by_cases h : G.Adj 0 1
  · right
    have h' : G.Adj 1 0 := h.symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, h']
  · left
    have h' : ¬ G.Adj 1 0 := fun h₁ => h h₁.symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, h']

theorem upper_bounds {n : ℕ} (G : SimpleGraph (Fin n)) :
    acyclicMatchingNumber G + acyclicMatchingNumber Gᶜ ≤ maxSum n ∧
    acyclicMatchingNumber G * acyclicMatchingNumber Gᶜ ≤ maxProduct n := by
  have hs := twice_le_card (has_maximum G)
  have ht := twice_le_card (has_maximum Gᶜ)
  rw [Nat.card_fin] at hs ht
  by_cases hn : n < 4
  · interval_cases n
    · have h₁ : acyclicMatchingNumber G = 0 := by omega
      have h₂ : acyclicMatchingNumber Gᶜ = 0 := by omega
      simp [maxSum, maxProduct, h₁, h₂]
    · have h₁ : acyclicMatchingNumber G = 0 := by omega
      have h₂ : acyclicMatchingNumber Gᶜ = 0 := by omega
      simp [maxSum, maxProduct, h₁, h₂]
    · obtain hG | hG := two_vertices G
      · rw [hG, empty_number, compl_bot]
        simpa [maxSum, maxProduct] using (complete_number_le_one (V := Fin 2))
      · rw [hG, compl_top, empty_number]
        simpa [maxSum, maxProduct] using (complete_number_le_one (V := Fin 2))
    · have h₁ : acyclicMatchingNumber G ≤ 1 := by omega
      have h₂ : acyclicMatchingNumber Gᶜ ≤ 1 := by omega
      exact ⟨by simp [maxSum] <;> omega, by simpa [maxProduct] using Nat.mul_le_mul h₁ h₂⟩
  · have h₁ := sum_le (has_maximum G) (has_maximum Gᶜ)
    have h₂ := product_le (has_maximum G) (has_maximum Gᶜ)
    have hn' : ¬ n < 3 := by omega
    have h₃ : n ≠ 3 := by omega
    simpa [maxSum, maxProduct, hn', h₃] using And.intro h₁ h₂

/-- Both sharp upper bounds are attained by one and the same graph at every
order, including the small exceptional orders. -/
theorem maxima_attained (n : ℕ) :
    ∃ G : SimpleGraph (Fin n),
      acyclicMatchingNumber G + acyclicMatchingNumber Gᶜ = maxSum n ∧
      acyclicMatchingNumber G * acyclicMatchingNumber Gᶜ = maxProduct n := by
  by_cases hn : n < 4
  · by_cases h₃ : n = 3
    · subst n
      let G : SimpleGraph (Fin 3) := SimpleGraph.edge 0 1
      have h₁ : G.Adj 0 1 := by
        simp [G, SimpleGraph.edge_adj]
      have h₂ : Gᶜ.Adj 0 2 := by
        simp [G, SimpleGraph.edge_adj, SimpleGraph.compl_adj]
      have h₃ := le_maximum (one_matching_of_adj h₁)
      have h₄ := le_maximum (one_matching_of_adj h₂)
      have h₅ := upper_bounds G
      exact ⟨G, le_antisymm h₅.1 (by simp [maxSum] <;> omega),
        le_antisymm h₅.2 (by simpa [maxProduct] using Nat.mul_le_mul h₃ h₄)⟩
    · obtain ⟨G, hG, hGc⟩ := lower_bounds_attained n
      refine ⟨G, ?_, ?_⟩
      · rw [hG]
        have hn' : n < 3 := by omega
        simp only [maxSum, if_pos hn']
        split <;> omega
      · rw [hGc]
        have hn' : n < 3 := by omega
        simp only [maxProduct, if_pos hn']
  · obtain ⟨G, a, b, hG, hGc, hsum, hprod⟩ := upper_bounds_attained (show 4 ≤ n by omega)
    have h₁ := le_maximum hG
    have h₂ := le_maximum hGc
    have h₃ := upper_bounds G
    have hn' : ¬ n < 3 := by omega
    have hn'' : n ≠ 3 := by omega
    refine ⟨G, le_antisymm h₃.1 ?_, le_antisymm h₃.2 ?_⟩
    · rw [maxSum, if_neg hn', if_neg hn'', ← hsum]
      exact Nat.add_le_add h₁ h₂
    · rw [maxProduct, if_neg hn', if_neg hn'', ← hprod]
      exact Nat.mul_le_mul h₁ h₂

end AcyclicMatchingBounds

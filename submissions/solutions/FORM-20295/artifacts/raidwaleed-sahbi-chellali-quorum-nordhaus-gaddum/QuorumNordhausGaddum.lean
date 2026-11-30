import Mathlib

/-!
# FORM-20295: the Nordhaus–Gaddum upper bound for the quorum coloring number

Lean 4 formalization of a published result. Nothing here is new mathematics.

* Paper: R. Sahbi and M. Chellali, *On some open problems concerning quorum colorings of graphs*,
  Discrete Applied Mathematics 247 (2018) 294–299, https://doi.org/10.1016/j.dam.2018.03.060.
* Problem (S. M. Hedetniemi, S. T. Hedetniemi, R. Laskar and H. M. Mulder, *Quorum colorings of
  graphs*, AKCE Int. J. Graphs Comb. 10 (2013) 97–109): find good Gaddum–Nordhaus bounds for
  `ψq(G) + ψq(Ḡ)` and `ψq(G) · ψq(Ḡ)`. They conjectured `4 ≤ ψq(G) + ψq(Ḡ) ≤ n + 2` for every graph
  `G` of order `n ≥ 4`.
* Answer formalized here: Sahbi and Chellali's Theorem 10 (p. 296) and Corollary 11 (p. 297).
  - For every graph `G` of order `n`, `ψq(G) + ψq(Ḡ) ≤ n + 2`, sharp for even `n`.
  - For every graph `G` of order `n`, `ψq(G) · ψq(Ḡ) ≤ ((n + 2) / 2) ^ 2`, sharp for the path `P₄`.
  - This is the upper half of the conjecture. The lower half, `4 ≤ ψq(G) + ψq(Ḡ)`, is left open
    by the paper and is not treated here.

## Conventions

* A coloring is a map `c : V → ℕ`. Its color classes are the nonempty fibres of `c`. A partition
  `{V₁, …, V_k}` of `V` is therefore the same thing as such a map up to renaming colors, and the
  order `k` of the coloring is the number of colors used (`order`). Colors are natural numbers, so
  the number of colors is never capped below `|V|`.
* "At least half of the vertices of `N[v]` have the color of `v`" is written without division:
  `|N[v]| ≤ 2 · |{u ∈ N[v] | c u = c v}|` (`IsQuorumColoring`).
* `quorumColoringNumber G` is the largest order of a quorum coloring of `G`. It is attained:
  see `exists_order_eq_quorumColoringNumber`.

## Proof

The proof of Theorem 10 is not the paper's case analysis. It is a double count. Let `a` and `b`
be the sizes of the classes of a vertex `v` in quorum colorings of `G` and of `Ḡ`. Then
`|N_G[v]| ≤ 2a` and `|N_Ḡ[v]| ≤ 2b`, and `|N_G[v]| + |N_Ḡ[v]| = n + 1`. Also, the number of classes
of a coloring is `∑ᵥ 1 / |class(v)|`, and `1/a + 1/b ≤ 1 + 1/⌊n/2⌋` for each vertex. Summing over the
vertices gives the bound for every `n ≠ 3`. For `n = 3` the handshake lemma finishes the proof.

## Main results

* `FORM20295.theorem10`: `ψq(G) + ψq(Ḡ) ≤ n + 2` for every finite simple graph `G`.
* `FORM20295.order_add_order_le`: the same bound for any two quorum colorings of `G` and of `Ḡ`.
* `FORM20295.theorem10_sharp_even`: `ψq(K_n) + ψq(K̄_n) = n + 2` for every even `n ≥ 2`.
* `FORM20295.corollary11`: `ψq(G) · ψq(Ḡ) ≤ ((n + 2) / 2) ^ 2`. `corollary11_nat` is the same bound
  in `ℕ`.
* `FORM20295.P4_sharp`: `ψq(P₄) = ψq(P̄₄) = 3`. So `P₄` attains both bounds: sum `6 = 4 + 2` and
  product `9 = ((4 + 2) / 2) ^ 2`.
* `FORM20295.quorumColoringNumber_eq_card_iff`: `ψq(G) = n ↔ Δ(G) ≤ 1`. This is Theorem 2 of the
  paper, recalled there from Hedetniemi et al., and used in its proof.
-/

namespace FORM20295

open Finset

/-! ## Colorings and their orders -/

section Colorings

variable {V : Type*} [Fintype V]

/-- The *order* of a coloring `c`: its number of color classes, i.e. the number of colors used. -/
def order (c : V → ℕ) : ℕ := (univ.image c).card

/-- The color class of `v` under the coloring `c`. -/
def colorClass (c : V → ℕ) (v : V) : Finset V := univ.filter (fun u => c u = c v)

theorem card_colorClass_pos (c : V → ℕ) (v : V) : 0 < (colorClass c v).card :=
  card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩

theorem order_le_card (c : V → ℕ) : order c ≤ Fintype.card V := by
  unfold order
  rw [← card_univ]
  exact card_image_le

/-- The number of color classes of `c` is `∑ᵥ 1 / |class(v)|`. -/
theorem order_eq_sum_inv (c : V → ℕ) :
    (order c : ℚ) = ∑ v, ((colorClass c v).card : ℚ)⁻¹ := by
  unfold order
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image c) (g := c)
      (fun v _ => mem_image_of_mem c (mem_univ v)) (fun v => ((colorClass c v).card : ℚ)⁻¹),
    card_eq_sum_ones (univ.image c), Nat.cast_sum]
  refine sum_congr rfl (fun b hb => ?_)
  rw [Nat.cast_one]
  obtain ⟨w, -, hw⟩ := mem_image.mp hb
  have hcls : ∀ v ∈ univ.filter (fun v => c v = b),
      ((colorClass c v).card : ℚ)⁻¹ = ((univ.filter (fun u => c u = b)).card : ℚ)⁻¹ := by
    intro v hv
    have hv' : c v = b := (mem_filter.mp hv).2
    unfold colorClass
    rw [hv']
  rw [sum_congr rfl hcls, sum_const, nsmul_eq_mul]
  have hpos : (0 : ℚ) < ((univ.filter (fun u => c u = b)).card : ℚ) := by
    exact_mod_cast card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩⟩
  rw [mul_inv_cancel₀ hpos.ne']

/-- If a coloring uses `|V|` colors, every class is a single vertex. -/
theorem card_colorClass_eq_one {c : V → ℕ} (h : order c = Fintype.card V) (v : V) :
    (colorClass c v).card = 1 := by
  have hinj : Set.InjOn c (univ : Finset V) := by
    rw [← card_image_iff, card_univ]
    exact h
  have hle : (colorClass c v).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    exact hinj (mem_coe.mpr (mem_univ a)) (mem_coe.mpr (mem_univ b))
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have := card_colorClass_pos c v
  omega

variable (V) in
/-- An injective coloring: `v` gets the color `e v`, where `e : V ≃ Fin |V|`. -/
noncomputable def injColoring : V → ℕ := fun v => (Fintype.equivFin V v : ℕ)

theorem injColoring_injective : Function.Injective (injColoring V) :=
  fun _ _ hab => (Fintype.equivFin V).injective (Fin.ext hab)

theorem order_injColoring : order (injColoring V) = Fintype.card V := by
  unfold order
  rw [card_image_of_injective _ injColoring_injective, card_univ]

end Colorings

/-- `h · (1/a + 1/b) ≤ h + 1` for positive integers `a, b` with `h + 1 ≤ a + b`. -/
theorem inv_add_inv_le (a b h : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : h + 1 ≤ a + b) :
    (h : ℚ) * ((a : ℚ)⁻¹ + (b : ℚ)⁻¹) ≤ h + 1 := by
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℚ) ≤ b := by exact_mod_cast hb
  have hab' : (h : ℚ) + 1 ≤ a + b := by exact_mod_cast hab
  have hh : (0 : ℚ) ≤ h := Nat.cast_nonneg h
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hA : (a : ℚ)⁻¹ * a = 1 := inv_mul_cancel₀ ha0
  have hB : (b : ℚ)⁻¹ * b = 1 := inv_mul_cancel₀ hb0
  have hpos : (0 : ℚ) < a * b := mul_pos (by linarith) (by linarith)
  have key : (h : ℚ) * (a + b) ≤ (h + 1) * (a * b) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb'),
      mul_nonneg hh (mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb'))]
  have e : (h : ℚ) * ((a : ℚ)⁻¹ + (b : ℚ)⁻¹) * (a * b) = h * (a + b) := by
    linear_combination ((h : ℚ) * b) * hA + ((h : ℚ) * a) * hB
  by_contra hcon
  have hlt : (h : ℚ) + 1 < h * ((a : ℚ)⁻¹ + (b : ℚ)⁻¹) := not_le.mp hcon
  have h2 := mul_lt_mul_of_pos_right hlt hpos
  linarith

/-! ## Quorum colorings and the quorum coloring number -/

section Graphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The closed neighbourhood `N[v] = N(v) ∪ {v}` of a vertex `v` of `G`. -/
def closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  univ.filter (fun u => u = v ∨ G.Adj v u)

/-- `c : V → ℕ` is a *quorum coloring* of `G`: for every vertex `v`, at least half of the vertices
of the closed neighbourhood `N[v]` have the color of `v`. The color classes are the nonempty fibres
of `c`. -/
def IsQuorumColoring (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) : Prop :=
  ∀ v, (closedNbhd G v).card ≤ 2 * ((closedNbhd G v).filter (fun u => c u = c v)).card

/-- The *quorum coloring number* `ψq(G)`: the maximum order of a quorum coloring of `G`. -/
noncomputable def quorumColoringNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sSup {k | ∃ c : V → ℕ, IsQuorumColoring G c ∧ order c = k}

theorem self_mem_closedNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ closedNbhd G v := by
  unfold closedNbhd
  exact mem_filter.mpr ⟨mem_univ v, Or.inl rfl⟩

/-- In a quorum coloring, the class of `v` has at least `|N[v]| / 2` vertices. -/
theorem IsQuorumColoring.card_closedNbhd_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → ℕ} (hc : IsQuorumColoring G c) (v : V) :
    (closedNbhd G v).card ≤ 2 * (colorClass c v).card := by
  have hsub : (closedNbhd G v).filter (fun u => c u = c v) ⊆ colorClass c v := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2⟩
  have h1 := card_le_card hsub
  have h2 := hc v
  omega

/-- Coloring every vertex with one color gives a quorum coloring. -/
theorem isQuorumColoring_const (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsQuorumColoring G (fun _ => 0) := by
  intro v
  rw [filter_true_of_mem (fun u _ => rfl)]
  omega

theorem bddAbove_orders (G : SimpleGraph V) [DecidableRel G.Adj] :
    BddAbove {k | ∃ c : V → ℕ, IsQuorumColoring G c ∧ order c = k} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨c, -, rfl⟩
  exact order_le_card c

theorem order_le_quorumColoringNumber {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → ℕ}
    (hc : IsQuorumColoring G c) : order c ≤ quorumColoringNumber G :=
  le_csSup (bddAbove_orders G) ⟨c, hc, rfl⟩

/-- The maximum in the definition of `ψq(G)` is attained by some quorum coloring. -/
theorem exists_order_eq_quorumColoringNumber (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c : V → ℕ, IsQuorumColoring G c ∧ order c = quorumColoringNumber G := by
  have hne : {k | ∃ c : V → ℕ, IsQuorumColoring G c ∧ order c = k}.Nonempty :=
    ⟨order (fun _ : V => 0), fun _ => 0, isQuorumColoring_const G, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_orders G)

theorem quorumColoringNumber_le_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    quorumColoringNumber G ≤ Fintype.card V := by
  obtain ⟨c, -, hc⟩ := exists_order_eq_quorumColoringNumber G
  rw [← hc]
  exact order_le_card c

/-- `|N_G[v]| + |N_Ḡ[v]| = n + 1`. -/
theorem card_closedNbhd_add_card_closedNbhd_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : (closedNbhd G v).card + (closedNbhd Gᶜ v).card = Fintype.card V + 1 := by
  have hunion : closedNbhd G v ∪ closedNbhd Gᶜ v = univ := by
    apply eq_univ_of_forall
    intro u
    unfold closedNbhd
    rw [mem_union, mem_filter, mem_filter, SimpleGraph.compl_adj]
    by_cases huv : u = v
    · exact Or.inl ⟨mem_univ u, Or.inl huv⟩
    · by_cases hadj : G.Adj v u
      · exact Or.inl ⟨mem_univ u, Or.inr hadj⟩
      · exact Or.inr ⟨mem_univ u, Or.inr ⟨fun h => huv h.symm, hadj⟩⟩
  have hinter : closedNbhd G v ∩ closedNbhd Gᶜ v = {v} := by
    ext u
    unfold closedNbhd
    rw [mem_inter, mem_filter, mem_filter, SimpleGraph.compl_adj, mem_singleton]
    constructor
    · rintro ⟨⟨-, h1 | h1⟩, -, h2 | h2⟩
      · exact h1
      · exact h1
      · exact h2
      · exact absurd h1 h2.2
    · rintro rfl
      exact ⟨⟨mem_univ u, Or.inl rfl⟩, mem_univ u, Or.inl rfl⟩
  have h := card_union_add_card_inter (closedNbhd G v) (closedNbhd Gᶜ v)
  rw [hunion, hinter, card_univ, card_singleton] at h
  omega

/-- `|N[v]| = deg(v) + 1`. -/
theorem card_closedNbhd_eq (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (closedNbhd G v).card = G.degree v + 1 := by
  have h : closedNbhd G v = insert v (G.neighborFinset v) := by
    ext u
    unfold closedNbhd
    rw [mem_filter, mem_insert, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ u, h⟩⟩
  have hv : v ∉ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset]
    exact G.irrefl
  rw [h, card_insert_of_notMem hv, SimpleGraph.card_neighborFinset_eq_degree]

/-! ## Theorem 2 of the paper (Hedetniemi et al.): `ψq(G) = n` if and only if `Δ(G) ≤ 1` -/

theorem quorumColoringNumber_eq_card_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    quorumColoringNumber G = Fintype.card V ↔ ∀ v, G.degree v ≤ 1 := by
  constructor
  · intro h v
    obtain ⟨c, hc, hc'⟩ := exists_order_eq_quorumColoringNumber G
    have h1 := hc.card_closedNbhd_le v
    have h2 := card_colorClass_eq_one (hc'.trans h) v
    have h3 := card_closedNbhd_eq G v
    omega
  · intro h
    apply le_antisymm (quorumColoringNumber_le_card G)
    have hq : IsQuorumColoring G (injColoring V) := by
      intro v
      have h1 := card_closedNbhd_eq G v
      have h2 : 0 < ((closedNbhd G v).filter (fun u => injColoring V u = injColoring V v)).card :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨self_mem_closedNbhd G v, rfl⟩⟩
      have h3 := h v
      omega
    calc Fintype.card V = order (injColoring V) := order_injColoring.symm
      _ ≤ quorumColoringNumber G := order_le_quorumColoringNumber hq

/-! ## The double count -/

/-- The double count, summed over all vertices:
`⌊n/2⌋ · (order c + order d) ≤ n · (⌊n/2⌋ + 1)`. -/
theorem div_two_mul_order_add_order_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {c d : V → ℕ} (hc : IsQuorumColoring G c) (hd : IsQuorumColoring Gᶜ d) :
    Fintype.card V / 2 * (order c + order d) ≤ Fintype.card V * (Fintype.card V / 2 + 1) := by
  have hv : ∀ v ∈ (univ : Finset V),
      ((Fintype.card V / 2 : ℕ) : ℚ) *
          (((colorClass c v).card : ℚ)⁻¹ + ((colorClass d v).card : ℚ)⁻¹)
        ≤ ((Fintype.card V / 2 : ℕ) : ℚ) + 1 := by
    intro v _
    apply inv_add_inv_le _ _ _ (card_colorClass_pos c v) (card_colorClass_pos d v)
    have h1 := hc.card_closedNbhd_le v
    have h2 := hd.card_closedNbhd_le v
    have h3 := card_closedNbhd_add_card_closedNbhd_compl G v
    omega
  have hsum := sum_le_sum hv
  rw [← mul_sum, sum_add_distrib, ← order_eq_sum_inv, ← order_eq_sum_inv, sum_const, card_univ,
    nsmul_eq_mul] at hsum
  exact_mod_cast hsum

/-- The case `n = 3`: the double count gives only `6`. Equality would force every vertex to have
degree `1`, which the handshake lemma rules out on `3` vertices. -/
theorem order_add_order_le_of_card_eq_three (G : SimpleGraph V) [DecidableRel G.Adj]
    {c d : V → ℕ} (hc : IsQuorumColoring G c) (hd : IsQuorumColoring Gᶜ d)
    (h3 : Fintype.card V = 3) : order c + order d ≤ 5 := by
  have hc3 := order_le_card c
  have hd3 := order_le_card d
  by_contra hcon
  have hc' : order c = Fintype.card V := by omega
  have hd' : order d = Fintype.card V := by omega
  have hdeg : ∀ v ∈ (univ : Finset V), G.degree v = 1 := by
    intro v _
    have h1 := hc.card_closedNbhd_le v
    have h2 := hd.card_closedNbhd_le v
    have e1 := card_colorClass_eq_one hc' v
    have e2 := card_colorClass_eq_one hd' v
    have h4 := card_closedNbhd_add_card_closedNbhd_compl G v
    have h5 := card_closedNbhd_eq G v
    omega
  have hs := G.sum_degrees_eq_twice_card_edges
  rw [sum_congr rfl hdeg, sum_const, card_univ, smul_eq_mul, mul_one, h3] at hs
  omega

/-! ## Theorem 10 -/

/-- **Theorem 10, for colorings.** If `c` is a quorum coloring of `G` and `d` is a quorum coloring
of `Ḡ`, then `order c + order d ≤ n + 2`. -/
theorem order_add_order_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {c d : V → ℕ} (hc : IsQuorumColoring G c) (hd : IsQuorumColoring Gᶜ d) :
    order c + order d ≤ Fintype.card V + 2 := by
  have H := div_two_mul_order_add_order_le G hc hd
  have hc' := order_le_card c
  have hd' := order_le_card d
  have h3 : Fintype.card V = 3 → order c + order d ≤ 5 :=
    order_add_order_le_of_card_eq_three G hc hd
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n := ⟨_, rfl⟩
  rw [hn] at H hc' hd' h3 ⊢
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- `n = m + m`
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · omega
    · have h2 : (m + m) / 2 = m := by omega
      rw [h2] at H
      have H' : m * (order c + order d) ≤ m * (m + m + 2) := by
        calc m * (order c + order d) ≤ (m + m) * (m + 1) := H
          _ = m * (m + m + 2) := by ring
      exact Nat.le_of_mul_le_mul_left H' hm
  · -- `n = 2 m + 1`
    rcases Nat.lt_or_ge m 2 with hm | hm
    · rcases Nat.lt_or_ge m 1 with hm1 | hm1
      · omega
      · have h5 := h3 (by omega)
        omega
    · have h2 : (2 * m + 1) / 2 = m := by omega
      rw [h2] at H
      by_contra hcon
      have hge : 2 * m + 1 + 3 ≤ order c + order d := by omega
      have h4 := Nat.mul_le_mul_left m hge
      nlinarith

/-- **Theorem 10** (Sahbi–Chellali, p. 296). For every finite simple graph `G` on `n` vertices,
`ψq(G) + ψq(Ḡ) ≤ n + 2`. -/
theorem theorem10 (G : SimpleGraph V) [DecidableRel G.Adj] :
    quorumColoringNumber G + quorumColoringNumber Gᶜ ≤ Fintype.card V + 2 := by
  obtain ⟨c, hc, hc'⟩ := exists_order_eq_quorumColoringNumber G
  obtain ⟨d, hd, hd'⟩ := exists_order_eq_quorumColoringNumber Gᶜ
  rw [← hc', ← hd']
  exact order_add_order_le G hc hd

/-! ## Corollary 11 -/

/-- **Corollary 11** (Sahbi–Chellali, p. 297). For every finite simple graph `G` on `n` vertices,
`ψq(G) · ψq(Ḡ) ≤ ((n + 2) / 2) ^ 2`. -/
theorem corollary11 (G : SimpleGraph V) [DecidableRel G.Adj] :
    (quorumColoringNumber G : ℝ) * quorumColoringNumber Gᶜ ≤
      (((Fintype.card V : ℝ) + 2) / 2) ^ 2 := by
  have h : (quorumColoringNumber G : ℝ) + quorumColoringNumber Gᶜ ≤ (Fintype.card V : ℝ) + 2 := by
    exact_mod_cast theorem10 G
  have hx : (0 : ℝ) ≤ quorumColoringNumber G := Nat.cast_nonneg _
  have hy : (0 : ℝ) ≤ quorumColoringNumber Gᶜ := Nat.cast_nonneg _
  nlinarith [sq_nonneg ((quorumColoringNumber G : ℝ) - quorumColoringNumber Gᶜ),
    mul_nonneg (sub_nonneg.2 h) (add_nonneg (add_nonneg hx hy) (sub_nonneg.2 h))]

/-- Corollary 11 in `ℕ`: `4 · ψq(G) · ψq(Ḡ) ≤ (n + 2) ^ 2`. -/
theorem corollary11_nat (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * (quorumColoringNumber G * quorumColoringNumber Gᶜ) ≤ (Fintype.card V + 2) ^ 2 := by
  have h := corollary11 G
  have h' : (4 : ℝ) * ((quorumColoringNumber G : ℝ) * quorumColoringNumber Gᶜ) ≤
      ((Fintype.card V : ℝ) + 2) ^ 2 := by
    nlinarith
  exact_mod_cast h'

/-! ## The complete graph and the empty graph -/

theorem closedNbhd_top (v : V) : closedNbhd (⊤ : SimpleGraph V) v = univ := by
  apply eq_univ_of_forall
  intro u
  unfold closedNbhd
  rw [mem_filter, SimpleGraph.top_adj]
  by_cases huv : u = v
  · exact ⟨mem_univ u, Or.inl huv⟩
  · exact ⟨mem_univ u, Or.inr (fun h => huv h.symm)⟩

/-- Every coloring is a quorum coloring of the empty graph `K̄_n = (K_n)ᶜ`. -/
theorem isQuorumColoring_compl_top (c : V → ℕ) : IsQuorumColoring (⊤ : SimpleGraph V)ᶜ c := by
  intro v
  have h := card_closedNbhd_add_card_closedNbhd_compl (⊤ : SimpleGraph V) v
  rw [closedNbhd_top, card_univ] at h
  have h2 : 0 < ((closedNbhd (⊤ : SimpleGraph V)ᶜ v).filter (fun u => c u = c v)).card :=
    card_pos.mpr ⟨v, mem_filter.mpr ⟨self_mem_closedNbhd _ v, rfl⟩⟩
  omega

end Graphs

/-! ## Sharpness of Theorem 10 for even `n`: the complete graph `K_n` -/

/-- The lower half `{0, …, m - 1}` of `Fin (m + m)`. -/
def lowerHalf (m : ℕ) (i : Fin m) : Fin (m + m) :=
  ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m m)⟩

/-- The upper half `{m, …, 2m - 1}` of `Fin (m + m)`. -/
def upperHalf (m : ℕ) (i : Fin m) : Fin (m + m) := ⟨m + i, Nat.add_lt_add_left i.isLt m⟩

theorem lowerHalf_val (m : ℕ) (i : Fin m) : (lowerHalf m i : ℕ) = i := rfl

theorem upperHalf_val (m : ℕ) (i : Fin m) : (upperHalf m i : ℕ) = m + i := rfl

theorem lowerHalf_injective (m : ℕ) : Function.Injective (lowerHalf m) := by
  intro a b hab
  have h := congrArg Fin.val hab
  rw [lowerHalf_val, lowerHalf_val] at h
  exact Fin.ext h

theorem upperHalf_injective (m : ℕ) : Function.Injective (upperHalf m) := by
  intro a b hab
  have h := congrArg Fin.val hab
  rw [upperHalf_val, upperHalf_val] at h
  exact Fin.ext (by omega)

/-- The coloring of `K_{m+m}` (vertex set `Fin (m + m)`) by its two halves. -/
def halves (m : ℕ) (i : Fin (m + m)) : ℕ := if (i : ℕ) < m then 0 else 1

theorem isQuorumColoring_top_halves (m : ℕ) :
    IsQuorumColoring (⊤ : SimpleGraph (Fin (m + m))) (halves m) := by
  intro v
  rw [closedNbhd_top, card_univ, Fintype.card_fin]
  by_cases hv : (v : ℕ) < m
  · have hsub : univ.image (lowerHalf m) ⊆ univ.filter (fun u => halves m u = halves m v) := by
      intro u hu
      obtain ⟨i, -, rfl⟩ := mem_image.mp hu
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hi : ((lowerHalf m i : Fin (m + m)) : ℕ) < m := by
        rw [lowerHalf_val]
        exact i.isLt
      unfold halves
      rw [if_pos hi, if_pos hv]
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (lowerHalf_injective m), card_univ, Fintype.card_fin] at h1
    omega
  · have hsub : univ.image (upperHalf m) ⊆ univ.filter (fun u => halves m u = halves m v) := by
      intro u hu
      obtain ⟨i, -, rfl⟩ := mem_image.mp hu
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hi : ¬ ((upperHalf m i : Fin (m + m)) : ℕ) < m := by
        rw [upperHalf_val]
        omega
      unfold halves
      rw [if_neg hi, if_neg hv]
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (upperHalf_injective m), card_univ, Fintype.card_fin] at h1
    omega

theorem two_le_order_halves (m : ℕ) (hm : 1 ≤ m) : 2 ≤ order (halves m) := by
  unfold order
  have hm' : 0 < m := hm
  have h0 : (0 : ℕ) ∈ univ.image (halves m) := by
    refine mem_image.mpr ⟨lowerHalf m ⟨0, hm'⟩, mem_univ _, ?_⟩
    have hi : ((lowerHalf m ⟨0, hm'⟩ : Fin (m + m)) : ℕ) < m := by
      rw [lowerHalf_val]
      exact hm'
    unfold halves
    rw [if_pos hi]
  have h1 : (1 : ℕ) ∈ univ.image (halves m) := by
    refine mem_image.mpr ⟨upperHalf m ⟨0, hm'⟩, mem_univ _, ?_⟩
    have hi : ¬ ((upperHalf m ⟨0, hm'⟩ : Fin (m + m)) : ℕ) < m := by
      rw [upperHalf_val]
      omega
    unfold halves
    rw [if_neg hi]
  have h2 : 1 < (univ.image (halves m)).card := one_lt_card.mpr ⟨0, h0, 1, h1, by omega⟩
  omega

/-- **Theorem 10 is sharp for even `n`** (Sahbi–Chellali, p. 297, using the complete graph of
even order). For every even `n ≥ 2`, `ψq(K_n) + ψq(K̄_n) = n + 2`. -/
theorem theorem10_sharp_even (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) :
    quorumColoringNumber (⊤ : SimpleGraph (Fin n)) +
      quorumColoringNumber (⊤ : SimpleGraph (Fin n))ᶜ = n + 2 := by
  obtain ⟨m, rfl⟩ := hn
  apply le_antisymm
  · have h := theorem10 (⊤ : SimpleGraph (Fin (m + m)))
    rwa [Fintype.card_fin] at h
  · have hK : 2 ≤ quorumColoringNumber (⊤ : SimpleGraph (Fin (m + m))) :=
      le_trans (two_le_order_halves m (by omega))
        (order_le_quorumColoringNumber (isQuorumColoring_top_halves m))
    have hE := order_le_quorumColoringNumber
      (isQuorumColoring_compl_top (V := Fin (m + m)) (injColoring (Fin (m + m))))
    rw [order_injColoring, Fintype.card_fin] at hE
    omega

/-! ## Sharpness for the path `P₄` (both Theorem 10 and Corollary 11) -/

/-- Adjacency in the path graph is decidable. -/
instance pathGraphDecidableRel (n : ℕ) : DecidableRel (SimpleGraph.pathGraph n).Adj :=
  fun _ _ => decidable_of_iff _ SimpleGraph.pathGraph_adj.symm

/-- The path `P₄ = 0 - 1 - 2 - 3`. -/
abbrev P4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4

/-- `{0}, {1, 2}, {3}` is a quorum coloring of `P₄`. -/
theorem isQuorumColoring_P4 : IsQuorumColoring P4 ![0, 1, 1, 2] := by
  unfold IsQuorumColoring closedNbhd
  decide

/-- The complement of `P₄` is the path `2 - 0 - 3 - 1`, and `{2}, {0, 3}, {1}` is a quorum
coloring of it. -/
theorem isQuorumColoring_compl_P4 : IsQuorumColoring P4ᶜ ![1, 2, 0, 1] := by
  unfold IsQuorumColoring closedNbhd
  decide

/-- `ψq(P₄) = ψq(P̄₄) = 3`. So `P₄` attains Theorem 10 (`3 + 3 = 4 + 2`) and Corollary 11
(`3 · 3 = ((4 + 2) / 2) ^ 2`). -/
theorem P4_sharp :
    quorumColoringNumber P4 = 3 ∧ quorumColoringNumber P4ᶜ = 3 ∧
      quorumColoringNumber P4 + quorumColoringNumber P4ᶜ = Fintype.card (Fin 4) + 2 ∧
      (quorumColoringNumber P4 : ℝ) * quorumColoringNumber P4ᶜ =
        (((Fintype.card (Fin 4) : ℝ) + 2) / 2) ^ 2 := by
  have h := theorem10 P4
  rw [Fintype.card_fin] at h
  have h1 := order_le_quorumColoringNumber isQuorumColoring_P4
  have h2 := order_le_quorumColoringNumber isQuorumColoring_compl_P4
  have o1 : order (![0, 1, 1, 2] : Fin 4 → ℕ) = 3 := by
    unfold order
    decide
  have o2 : order (![1, 2, 0, 1] : Fin 4 → ℕ) = 3 := by
    unfold order
    decide
  rw [o1] at h1
  rw [o2] at h2
  have e1 : quorumColoringNumber P4 = 3 := by omega
  have e2 : quorumColoringNumber P4ᶜ = 3 := by omega
  refine ⟨e1, e2, ?_, ?_⟩
  · rw [e1, e2, Fintype.card_fin]
  · rw [e1, e2, Fintype.card_fin]
    norm_num

end FORM20295

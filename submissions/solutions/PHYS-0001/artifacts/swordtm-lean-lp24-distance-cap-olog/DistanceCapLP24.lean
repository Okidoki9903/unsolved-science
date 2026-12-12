import Mathlib

/-!
# Weight-6 (2,4) lifted-product codes have distance O(log n)  (PHYS-0001)

This file combines two self-contained parts and concludes:

  **`LPCap.distance_cap`**: for every finite group `G`, base matrices `A B : Fin 2 → Fin 4 → G`
  and slice `i` satisfying the generation hypothesis `LPSlice.SliceGenerates A i`,
  the X-distance of the (2,4) lifted-product code is at most
  `2 * (Nat.log 3 (2 * |G|) + 1)`; since `n = 20 |G|`, this is `d ≤ 2 log₃(n/10) + 2 = O(log n)`.

* Part 1 (`LPSlice`): a nonzero cycle of the 4-regular bipartite slice graph of `B`, placed on
  block-1 slice `i`, is in `ker H_Z` and (under the hypothesis) not in the row space of `H_X`.
* Part 2 (`LPMoore`): the slice graph always has a nonzero cycle of weight
  `≤ 2 * (Nat.log 3 (2 * |G|) + 1)` (non-backtracking walks + pigeonhole, Moore-type bound).

So this family can never meet PHYS-0001's `d = Ω(√n)` target (M3).
-/


/-!
# Distance cap for weight-6 (2,4) lifted-product codes: slice cycles are logicals

Setting: the (2,4) lifted-product CSS code over a finite group `G` with base matrices
`A B : Fin 2 → Fin 4 → G` (single group elements), exactly as in the merged reduction
`swordtm-lean-lp24-family-css-weight6-rate` (definitions repeated here so the file is
self-contained).

Fix a block-1 slice `i : Fin 4`. A function `f : Fin 4 × G → ZMod 2` is a *slice cycle*
if `∑ j, f (j, h * B s j) = 0` for every `s : Fin 2`, `h : G`, i.e. `f` is a cycle (even
degree at every vertex) of the 4-regular bipartite graph on `Fin 2 × G` whose edge `(j, x)`
joins `(0, x * (B 0 j)⁻¹)` and `(1, x * (B 1 j)⁻¹)`.

Main theorem (`slice_cycle_is_logical`): if the elements
`u a * (u b)⁻¹` with `u a = (A 1 a)⁻¹ * A 0 a` and `a, b ≠ i` generate `G`, then the vector
`x` that is `f` on slice `i` and `0` elsewhere satisfies `H_Z x = 0`, and if `f ≠ 0` it is
**not** in the row space of `H_X`. So it is a non-trivial X-type logical operator and

  `d_X ≤ weight f`  for every nonzero slice cycle `f`  (`distance_le_slice_cycle`).

Combined with the classical Moore bound (a 4-regular graph on `N = 2|G|` vertices has a cycle
of length at most `2 log_3 N + O(1)`), this caps the distance of the whole family at
`O(log n)`, `n = 20|G|`: monomial (2,4) lifted-product codes cannot reach `d = Ω(√n)`.
-/

open Matrix

namespace LPSlice

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

abbrev Qubit (G : Type*) := (Fin 4 × Fin 4 × G) ⊕ (Fin 2 × Fin 2 × G)
abbrev XCheck (G : Type*) := Fin 2 × Fin 4 × G
abbrev ZCheck (G : Type*) := Fin 4 × Fin 2 × G

/-- X parity-check matrix (same as `LPFamily.HX`). -/
def HX (A B : Fin 2 → Fin 4 → G) : Matrix (XCheck G) (Qubit G) (ZMod 2) :=
  fun c q =>
    match c, q with
    | (r, j, g), Sum.inl (i, j', x) => if j' = j ∧ x = A r i * g then 1 else 0
    | (r, j, g), Sum.inr (r', s, x) => if r' = r ∧ x = g * (B s j)⁻¹ then 1 else 0

/-- Z parity-check matrix (same as `LPFamily.HZ`). -/
def HZ (A B : Fin 2 → Fin 4 → G) : Matrix (ZCheck G) (Qubit G) (ZMod 2) :=
  fun c q =>
    match c, q with
    | (i, s, h), Sum.inl (i', j, x) => if i' = i ∧ x = h * B s j then 1 else 0
    | (i, s, h), Sum.inr (r, s', x) => if s' = s ∧ x = (A r i)⁻¹ * h then 1 else 0

/-- The vector supported on block-1 slice `i`, equal to `f` there. -/
def sliceVec (i : Fin 4) (f : Fin 4 × G → ZMod 2) : Qubit G → ZMod 2
  | Sum.inl (i', j, x) => if i' = i then f (j, x) else 0
  | Sum.inr _ => 0

omit [Group G] [Fintype G] [DecidableEq G] in
@[simp] lemma sliceVec_inl (i : Fin 4) (f : Fin 4 × G → ZMod 2) (i' j : Fin 4) (x : G) :
    sliceVec i f (Sum.inl (i', j, x)) = if i' = i then f (j, x) else 0 := rfl

omit [Group G] [Fintype G] [DecidableEq G] in
@[simp] lemma sliceVec_inr (i : Fin 4) (f : Fin 4 × G → ZMod 2) (p : Fin 2 × Fin 2 × G) :
    sliceVec i f (Sum.inr p) = 0 := rfl

/-- Slice-cycle condition: even degree at every vertex `(s, h)` of the slice graph. -/
def IsSliceCycle (B : Fin 2 → Fin 4 → G) (f : Fin 4 × G → ZMod 2) : Prop :=
  ∀ (s : Fin 2) (h : G), ∑ j : Fin 4, f (j, h * B s j) = 0

/-- Hamming weight of a GF(2) vector. -/
def wt {ι : Type*} [Fintype ι] (v : ι → ZMod 2) : ℕ := (Finset.univ.filter fun q => v q ≠ 0).card

/-- `u a = (A 1 a)⁻¹ * A 0 a`. -/
def u (A : Fin 2 → Fin 4 → G) (a : Fin 4) : G := (A 1 a)⁻¹ * A 0 a

/-- The generation hypothesis for slice `i`. -/
def SliceGenerates (A : Fin 2 → Fin 4 → G) (i : Fin 4) : Prop :=
  Subgroup.closure {g | ∃ a b : Fin 4, a ≠ i ∧ b ≠ i ∧ g = u A b * (u A a)⁻¹} = ⊤

/-! ### Part 1: slice cycles lie in `ker H_Z` -/

theorem sliceVec_mem_ker (A B : Fin 2 → Fin 4 → G) (i : Fin 4) (f : Fin 4 × G → ZMod 2)
    (hf : IsSliceCycle B f) : HZ A B *ᵥ sliceVec i f = 0 := by
  funext ⟨k, s, h⟩
  simp only [mulVec, dotProduct, Pi.zero_apply, Fintype.sum_sum_type]
  have h2 : ∑ p : Fin 2 × Fin 2 × G, HZ A B (k, s, h) (Sum.inr p) * sliceVec i f (Sum.inr p)
      = 0 := by
    apply Finset.sum_eq_zero; intro p _; simp [sliceVec]
  rw [h2, add_zero, Fintype.sum_prod_type]
  by_cases hk : k = i
  · rw [Finset.sum_eq_single k, ← hf s h, Fintype.sum_prod_type]
    · apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_eq_single (h * B s j)]
      · simp [HZ, sliceVec, hk]
      · intro x _ hx; simp [HZ, hx]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · intro i' _ hi'
      apply Finset.sum_eq_zero; intro p _
      simp [HZ, hi']
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · apply Finset.sum_eq_zero; intro i' _
    apply Finset.sum_eq_zero; intro p _
    by_cases hii : i' = i
    · subst hii; simp [HZ, Ne.symm hk]
    · simp [sliceVec, hii]

/-! ### Part 2: a nonzero slice vector is not in the row space of `H_X` -/

/-- Row-space entries on block 1: `(cᵀ H_X)(i', j, y) = ∑ r, c (r, j, (A r i')⁻¹ * y)`. -/
lemma vecMul_inl (A B : Fin 2 → Fin 4 → G) (c : XCheck G → ZMod 2) (i' j : Fin 4) (y : G) :
    vecMul c (HX A B) (Sum.inl (i', j, y)) = ∑ r : Fin 2, c (r, j, (A r i')⁻¹ * y) := by
  simp only [vecMul, dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single ((A r i')⁻¹ * y)]
    · simp [HX]
    · intro g _ hg
      have : ¬ y = A r i' * g := by
        intro e; apply hg; rw [e]; group
      simp [HX, this]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · intro j' _ hj
    apply Finset.sum_eq_zero; intro g _
    simp [HX, Ne.symm hj]
  · intro hn; exact absurd (Finset.mem_univ _) hn

omit [Fintype G] [DecidableEq G] in
/-- If `c` is invariant under left multiplication by each generator, it is invariant under
the generated subgroup. -/
lemma invariant_closure (S : Set G) (φ : G → ZMod 2) (hS : ∀ s ∈ S, ∀ w, φ (s * w) = φ w) :
    ∀ g ∈ Subgroup.closure S, ∀ w, φ (g * w) = φ w := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact hS s hs
  | one => intro w; simp
  | mul a b _ _ ha hb => intro w; rw [mul_assoc, ha, hb]
  | inv a _ ha => intro w; rw [← ha (a⁻¹ * w)]; congr 1; group

theorem sliceVec_not_mem_rowspace (A B : Fin 2 → Fin 4 → G) (i : Fin 4)
    (hgen : SliceGenerates A i) (f : Fin 4 × G → ZMod 2) (hf0 : f ≠ 0)
    (c : XCheck G → ZMod 2) : vecMul c (HX A B) ≠ sliceVec i f := by
  intro hc
  apply hf0
  -- equations on the other slices: c(0,j,(A 0 a)⁻¹ y) + c(1,j,(A 1 a)⁻¹ y) = 0 for a ≠ i
  have hoff : ∀ a : Fin 4, a ≠ i → ∀ (j : Fin 4) (z : G), c (0, j, z) = c (1, j, u A a * z) := by
    intro a ha j z
    have := congrFun hc (Sum.inl (a, j, A 0 a * z))
    rw [vecMul_inl, Fin.sum_univ_two] at this
    simp only [sliceVec, ha, ite_false] at this
    have e0 : (A 0 a)⁻¹ * (A 0 a * z) = z := by group
    have e1 : (A 1 a)⁻¹ * (A 0 a * z) = u A a * z := by simp [u, mul_assoc]
    rw [e0, e1] at this
    have h2 : ∀ p q : ZMod 2, p + q = 0 → p = q := by decide
    exact h2 _ _ this
  -- pick two indices different from i
  -- invariance of c(1, j, ·) under each generator u b * (u a)⁻¹
  have hinv : ∀ (j : Fin 4), ∀ g ∈ Subgroup.closure
      {g | ∃ a b : Fin 4, a ≠ i ∧ b ≠ i ∧ g = u A b * (u A a)⁻¹}, ∀ w, c (1, j, g * w) = c (1, j, w) := by
    intro j
    refine invariant_closure _ (fun w => c (1, j, w)) ?_
    rintro s ⟨a, b, ha, hb, rfl⟩ w
    show c (1, j, u A b * (u A a)⁻¹ * w) = c (1, j, w)
    have h1 := hoff a ha j ((u A a)⁻¹ * w)
    have h2 := hoff b hb j ((u A a)⁻¹ * w)
    rw [← mul_assoc, mul_inv_cancel, one_mul] at h1
    rw [← h1, h2, mul_assoc]
  -- so c(1, j, ·) is constant
  have hconst : ∀ j w, c (1, j, w) = c (1, j, 1) := by
    intro j w
    have := hinv j w (by rw [hgen]; exact Subgroup.mem_top _) 1
    simpa using this
  -- there is an index a ≠ i
  obtain ⟨a, ha⟩ : ∃ a : Fin 4, a ≠ i := by
    by_cases h : i = 0
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, Ne.symm h⟩
  -- on slice i the vector vanishes
  funext ⟨j, y⟩
  have := congrFun hc (Sum.inl (i, j, y))
  rw [vecMul_inl, Fin.sum_univ_two] at this
  simp only [sliceVec, ite_true] at this
  rw [← this, hoff a ha j, hconst j (u A a * ((A 0 i)⁻¹ * y)), hconst j ((A 1 i)⁻¹ * y)]
  have h3 : ∀ p : ZMod 2, p + p = 0 := by decide
  exact h3 _

/-! ### Main theorem -/

/-- **Slice cycles are non-trivial logicals.** Under the generation hypothesis, every nonzero
slice cycle gives a vector in `ker H_Z` outside the row space of `H_X`, of the same weight. -/
theorem slice_cycle_is_logical (A B : Fin 2 → Fin 4 → G) (i : Fin 4)
    (hgen : SliceGenerates A i) (f : Fin 4 × G → ZMod 2) (hf : IsSliceCycle B f) (hf0 : f ≠ 0) :
    HZ A B *ᵥ sliceVec i f = 0 ∧ (∀ c, vecMul c (HX A B) ≠ sliceVec i f) ∧
      wt (sliceVec i f) = wt f := by
  refine ⟨sliceVec_mem_ker A B i f hf, sliceVec_not_mem_rowspace A B i hgen f hf0, ?_⟩
  have hset : (Finset.univ.filter fun q => sliceVec i f q ≠ 0)
      = (Finset.univ.filter fun p => f p ≠ 0).image
          (fun p : Fin 4 × G => (Sum.inl (i, p.1, p.2) : Qubit G)) := by
    ext q
    rcases q with ⟨i', j, x⟩ | ⟨r, s, x⟩
    · by_cases hi : i' = i
      · subst hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceVec_inl, ite_true,
          Finset.mem_image, Sum.inl.injEq, Prod.mk.injEq, true_and]
        constructor
        · intro h; exact ⟨(j, x), h, rfl, rfl⟩
        · rintro ⟨⟨j', x'⟩, h, rfl, rfl⟩; exact h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceVec_inl, hi, ite_false,
          ne_eq, not_true_eq_false, false_iff, Finset.mem_image, Sum.inl.injEq, Prod.mk.injEq,
          not_exists, not_and]
        intro p _ h1; exact absurd h1.symm hi
    · simp
  unfold wt
  rw [hset, Finset.card_image_of_injective]
  intro p q e
  simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at e
  exact Prod.ext e.1 e.2

/-- X-distance of the code is at most `w` if some vector of weight `≤ w` is in `ker H_Z` but not
in the row space of `H_X`. -/
def XDistanceLE (A B : Fin 2 → Fin 4 → G) (w : ℕ) : Prop :=
  ∃ x : Qubit G → ZMod 2, HZ A B *ᵥ x = 0 ∧ (∀ c, vecMul c (HX A B) ≠ x) ∧ wt x ≤ w

/-- **Distance cap.** `d_X ≤ wt f` for every nonzero slice cycle `f`. -/
theorem distance_le_slice_cycle (A B : Fin 2 → Fin 4 → G) (i : Fin 4)
    (hgen : SliceGenerates A i) (f : Fin 4 × G → ZMod 2) (hf : IsSliceCycle B f) (hf0 : f ≠ 0) :
    XDistanceLE A B (wt f) := by
  obtain ⟨h1, h2, h3⟩ := slice_cycle_is_logical A B i hgen f hf hf0
  exact ⟨sliceVec i f, h1, h2, h3.le⟩

end LPSlice



/-!
# A Moore-type bound for slice cycles of the (2,4) lifted-product slice graph

Setting (as in `SliceLogical.lean`): vertices `Fin 2 × G`; edge `(j, x)` joins
`(0, x * (B 0 j)⁻¹)` and `(1, x * (B 1 j)⁻¹)`; vertex `(s, h)` meets the four edges
`(j, h * B s j)`. `IsSliceCycle B f` says every vertex has even `f`-degree.

Main result (`exists_short_slice_cycle`): if `2 * |G| < 3 ^ r` there is a nonzero slice cycle
of weight `≤ 2 * r`. Corollary (`exists_short_slice_cycle_log`): weight
`≤ 2 * (Nat.log 3 (2 * |G|) + 1)`.

Proof idea.
* Walks are label words `l : List (Fin 4)` from a start vertex; label `j` at `v` uses the edge
  `edgeAt v j` and moves to `step v j`. A word is non-backtracking (`NB`) if consecutive labels
  differ (repeating a label retraces the same edge).
* `closed_walk`: a nonempty non-backtracking closed walk of length `L` yields a nonzero slice
  cycle of weight `≤ L`. Its GF(2) edge vector is a cycle of weight `≤ L`; if that vector is `0`
  the first edge reappears later, and cutting there gives a strictly shorter nonempty
  non-backtracking closed walk (strong induction).
* `pair_walks`: two distinct non-backtracking words from `v` with the same endpoint: strip the
  common first letters; then `α.reverse ++ β` is a non-backtracking closed walk.
* Pigeonhole: `3 ^ r` distinct non-backtracking words of length `r` (`enc`), but only
  `2 * |G|` endpoints.
-/

namespace LPMoore

open Finset

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Slice-cycle condition (identical to `LPSlice.IsSliceCycle`). -/
def IsSliceCycle (B : Fin 2 → Fin 4 → G) (f : Fin 4 × G → ZMod 2) : Prop :=
  ∀ (s : Fin 2) (h : G), ∑ j : Fin 4, f (j, h * B s j) = 0

/-- Hamming weight of a GF(2) vector (identical to `LPSlice.wt`). -/
def wt {ι : Type*} [Fintype ι] (v : ι → ZMod 2) : ℕ := (Finset.univ.filter fun q => v q ≠ 0).card

/-! ### Walks -/

/-- The edge with label `j` at vertex `v`. -/
def edgeAt (B : Fin 2 → Fin 4 → G) (v : Fin 2 × G) (j : Fin 4) : Fin 4 × G := (j, v.2 * B v.1 j)

/-- The other endpoint of `edgeAt B v j`. -/
def step (B : Fin 2 → Fin 4 → G) (v : Fin 2 × G) (j : Fin 4) : Fin 2 × G :=
  (v.1 + 1, v.2 * B v.1 j * (B (v.1 + 1) j)⁻¹)

/-- Endpoint of the walk with label word `l` from `v`. -/
def endv (B : Fin 2 → Fin 4 → G) : Fin 2 × G → List (Fin 4) → Fin 2 × G
  | v, [] => v
  | v, a :: l => endv B (step B v a) l

/-- GF(2) edge vector of the walk with label word `l` from `v`. -/
def wv (B : Fin 2 → Fin 4 → G) : Fin 2 × G → List (Fin 4) → (Fin 4 × G → ZMod 2)
  | _, [] => 0
  | v, a :: l => fun x => (if x = edgeAt B v a then 1 else 0) + wv B (step B v a) l x

omit [Group G] [Fintype G] [DecidableEq G] in
lemma fin2_add_add (s : Fin 2) : s + 1 + 1 = s := by revert s; decide

omit [Group G] [Fintype G] [DecidableEq G] in
lemma fin2_eq_add_one (s t : Fin 2) (h : s ≠ t) : s = t + 1 := by revert s t; decide

omit [Group G] [Fintype G] [DecidableEq G] in
lemma fin2_ne_add_one (s : Fin 2) : s ≠ s + 1 := by revert s; decide

omit [Fintype G] [DecidableEq G] in
lemma step_step (B : Fin 2 → Fin 4 → G) (v : Fin 2 × G) (a : Fin 4) :
    step B (step B v a) a = v := by
  simp only [step, fin2_add_add, inv_mul_cancel_right, mul_inv_cancel_right]

omit [Fintype G] [DecidableEq G] in
lemma ne_step (B : Fin 2 → Fin 4 → G) (v : Fin 2 × G) (a : Fin 4) : v ≠ step B v a := by
  intro h
  exact fin2_ne_add_one v.1 (congrArg Prod.fst h)

omit [Fintype G] [DecidableEq G] in
lemma edge_eq_iff (B : Fin 2 → Fin 4 → G) (u : Fin 2 × G) (c : Fin 4) (v : Fin 2 × G)
    (a : Fin 4) : edgeAt B u c = edgeAt B v a ↔ c = a ∧ (u = v ∨ u = step B v a) := by
  constructor
  · intro h
    simp only [edgeAt, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    refine ⟨rfl, ?_⟩
    by_cases hs : u.1 = v.1
    · left
      rw [hs] at h2
      exact Prod.ext hs (mul_right_cancel h2)
    · right
      have hs' := fin2_eq_add_one _ _ hs
      rw [hs'] at h2
      exact Prod.ext hs' (eq_mul_inv_of_mul_eq h2)
  · rintro ⟨rfl, rfl | rfl⟩
    · rfl
    · simp [edgeAt, step]

omit [Fintype G] in
lemma sum_ind (B : Fin 2 → Fin 4 → G) (u v : Fin 2 × G) (a : Fin 4) :
    ∑ j : Fin 4, (if edgeAt B u j = edgeAt B v a then (1 : ZMod 2) else 0) =
      (if u = v then 1 else 0) + (if u = step B v a then 1 else 0) := by
  rw [Finset.sum_eq_single a]
  · simp only [edge_eq_iff, true_and]
    by_cases h1 : u = v
    · subst h1
      simp [ne_step]
    · simp [h1]
  · intro j _ hj
    rw [ite_eq_right_iff]
    intro h
    exact absurd ((edge_eq_iff B u j v a).1 h).1 hj
  · intro h
    exact absurd (Finset.mem_univ a) h

omit [Fintype G] in
lemma bd_wv (B : Fin 2 → Fin 4 → G) (l : List (Fin 4)) :
    ∀ (v u : Fin 2 × G), ∑ j : Fin 4, wv B v l (edgeAt B u j) =
      (if u = v then 1 else 0) + (if u = endv B v l then 1 else 0) := by
  induction l with
  | nil =>
    intro v u
    simp only [wv, endv, Pi.zero_apply, Finset.sum_const_zero]
    by_cases h : u = v
    · simp only [h, ite_true]; decide
    · simp [h]
  | cons a l ih =>
    intro v u
    simp only [wv, endv]
    rw [Finset.sum_add_distrib, sum_ind, ih]
    have key : ∀ x y z : ZMod 2, x + y + (y + z) = x + z := by decide
    exact key _ _ _

omit [Fintype G] in
lemma isCycle_of_closed (B : Fin 2 → Fin 4 → G) (v : Fin 2 × G) (l : List (Fin 4))
    (hc : endv B v l = v) : IsSliceCycle B (wv B v l) := by
  intro s h
  have := bd_wv B l v (s, h)
  rw [hc] at this
  show ∑ j : Fin 4, wv B v l (edgeAt B (s, h) j) = 0
  rw [this]
  split_ifs <;> decide

lemma wt_add_ind {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (g : ι → ZMod 2) :
    wt (fun x => (if x = e then (1 : ZMod 2) else 0) + g x) ≤ wt g + 1 := by
  unfold wt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le e _)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hx ⊢
  by_cases hxe : x = e
  · left; exact hxe
  · right; simpa [hxe] using hx

lemma wt_wv (B : Fin 2 → Fin 4 → G) (l : List (Fin 4)) :
    ∀ v : Fin 2 × G, wt (wv B v l) ≤ l.length := by
  induction l with
  | nil => intro v; simp [wt, wv]
  | cons a l ih =>
    intro v
    simp only [wv, List.length_cons]
    exact (wt_add_ind _ _).trans (Nat.add_le_add_right (ih _) 1)

omit [Fintype G] in
lemma wv_decomp (B : Fin 2 → Fin 4 → G) (l : List (Fin 4)) :
    ∀ (u : Fin 2 × G) (e : Fin 4 × G), wv B u l e ≠ 0 →
      ∃ l1 c l2, l = l1 ++ c :: l2 ∧ edgeAt B (endv B u l1) c = e := by
  induction l with
  | nil => intro u e h; simp [wv] at h
  | cons a l ih =>
    intro u e h
    by_cases hae : e = edgeAt B u a
    · exact ⟨[], a, l, rfl, hae.symm⟩
    · simp only [wv, hae, ite_false, zero_add] at h
      obtain ⟨l1, c, l2, rfl, h2⟩ := ih _ _ h
      exact ⟨a :: l1, c, l2, rfl, h2⟩

omit [Fintype G] [DecidableEq G] in
lemma endv_append (B : Fin 2 → Fin 4 → G) (l1 l2 : List (Fin 4)) :
    ∀ v, endv B v (l1 ++ l2) = endv B (endv B v l1) l2 := by
  induction l1 with
  | nil => intro v; rfl
  | cons a l ih => intro v; simp [endv, ih]

omit [Fintype G] [DecidableEq G] in
lemma endv_reverse (B : Fin 2 → Fin 4 → G) (l : List (Fin 4)) :
    ∀ v, endv B (endv B v l) l.reverse = v := by
  induction l with
  | nil => intro v; rfl
  | cons a l ih =>
    intro v
    simp only [endv, List.reverse_cons, endv_append, ih, step_step]

/-! ### Non-backtracking words -/

/-- Consecutive labels differ. -/
def NB : List (Fin 4) → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a ≠ b ∧ NB (b :: l)

lemma NB_tail {a : Fin 4} {l : List (Fin 4)} (h : NB (a :: l)) : NB l := by
  cases l with
  | nil => trivial
  | cons b l => exact h.2

lemma NB_append_left (l1 l2 : List (Fin 4)) : NB (l1 ++ l2) → NB l1 := by
  induction l1 with
  | nil => intro _; trivial
  | cons a t ih =>
    cases t with
    | nil => intro _; trivial
    | cons b t =>
      intro h
      simp only [List.cons_append, NB] at h ih ⊢
      exact ⟨h.1, ih h.2⟩

lemma NB_rev_append (α : List (Fin 4)) :
    ∀ β : List (Fin 4), NB α → NB β →
      (∀ x y, α.head? = some x → β.head? = some y → x ≠ y) → NB (α.reverse ++ β) := by
  induction α with
  | nil => intro β _ hβ _; simpa using hβ
  | cons a α ih =>
    intro β hα hβ hd
    rw [List.reverse_cons, List.append_assoc]
    apply ih (a :: β) (NB_tail hα)
    · cases β with
      | nil => trivial
      | cons b β => exact ⟨hd a b rfl rfl, hβ⟩
    · intro x y hx hy
      cases α with
      | nil => simp at hx
      | cons x' α' =>
        simp only [List.head?_cons, Option.some.injEq] at hx hy
        subst hx hy
        exact (hα.1).symm

/-! ### Closed walks and pairs of walks -/

lemma closed_walk (B : Fin 2 → Fin 4 → G) (n : ℕ) :
    ∀ (v : Fin 2 × G) (l : List (Fin 4)), l.length ≤ n → l ≠ [] → NB l → endv B v l = v →
      ∃ f : Fin 4 × G → ZMod 2, f ≠ 0 ∧ IsSliceCycle B f ∧ wt f ≤ l.length := by
  induction n with
  | zero =>
    intro v l hl hne
    cases l with
    | nil => exact absurd rfl hne
    | cons a l => simp at hl
  | succ n ih =>
    intro v l hl hne hnb hcl
    by_cases hf : wv B v l = 0
    · cases l with
      | nil => exact absurd rfl hne
      | cons a l' =>
        have h1 : wv B (step B v a) l' (edgeAt B v a) ≠ 0 := by
          intro h0
          have := congrFun hf (edgeAt B v a)
          simp only [wv, h0, add_zero, Pi.zero_apply] at this
          exact absurd this (by decide)
        obtain ⟨μ, c, ν, rfl, he⟩ := wv_decomp B l' _ _ h1
        obtain ⟨rfl, hu | hu⟩ := (edge_eq_iff B _ _ _ _).1 he
        · have hnb' : NB ((c :: μ) ++ c :: ν) := by rw [List.cons_append]; exact hnb
          obtain ⟨f, hf0, hfc, hfw⟩ := ih v (c :: μ) (by simp at hl ⊢; omega)
            (List.cons_ne_nil _ _) (NB_append_left _ _ hnb') (by simp only [endv]; exact hu)
          exact ⟨f, hf0, hfc, hfw.trans (by simp)⟩
        · have hμ : μ ≠ [] := by
            rintro rfl
            simp [NB] at hnb
          obtain ⟨f, hf0, hfc, hfw⟩ := ih (step B v c) μ (by simp at hl ⊢; omega) hμ
            (NB_append_left _ _ (NB_tail hnb)) hu
          exact ⟨f, hf0, hfc, hfw.trans (by simp; omega)⟩
    · exact ⟨wv B v l, hf, isCycle_of_closed B v l hcl, wt_wv B l v⟩

lemma close_pair (B : Fin 2 → Fin 4 → G) (v : Fin 2 × G) (α β : List (Fin 4))
    (hα : NB α) (hβ : NB β) (hd : ∀ x y, α.head? = some x → β.head? = some y → x ≠ y)
    (heq : endv B v α = endv B v β) (hne : α ≠ β) :
    ∃ f : Fin 4 × G → ZMod 2, f ≠ 0 ∧ IsSliceCycle B f ∧ wt f ≤ α.length + β.length := by
  obtain ⟨f, h1, h2, h3⟩ := closed_walk B _ (endv B v α) (α.reverse ++ β) le_rfl
    (by
      intro h
      simp only [List.append_eq_nil_iff, List.reverse_eq_nil_iff] at h
      exact hne (h.1.trans h.2.symm))
    (NB_rev_append α β hα hβ hd)
    (by rw [endv_append, endv_reverse, heq])
  exact ⟨f, h1, h2, by simpa using h3⟩

lemma pair_walks (B : Fin 2 → Fin 4 → G) (α : List (Fin 4)) :
    ∀ (v : Fin 2 × G) (β : List (Fin 4)), NB α → NB β → endv B v α = endv B v β → α ≠ β →
      ∃ f : Fin 4 × G → ZMod 2, f ≠ 0 ∧ IsSliceCycle B f ∧ wt f ≤ α.length + β.length := by
  induction α with
  | nil =>
    intro v β hα hβ heq hne
    exact close_pair B v [] β hα hβ (by intro x y hx; simp at hx) heq hne
  | cons a α ih =>
    intro v β hα hβ heq hne
    cases β with
    | nil =>
      exact close_pair B v _ [] hα hβ (by intro x y _ hy; simp at hy) heq hne
    | cons b β =>
      by_cases hab : a = b
      · subst hab
        obtain ⟨f, h1, h2, h3⟩ := ih (step B v a) β (NB_tail hα) (NB_tail hβ)
          (by simp only [endv] at heq; exact heq) (fun h => hne (by rw [h]))
        exact ⟨f, h1, h2, by simp; omega⟩
      · refine close_pair B v _ _ hα hβ ?_ heq hne
        intro x y hx hy
        simp only [List.head?_cons, Option.some.injEq] at hx hy
        subst hx hy
        exact hab

/-! ### Many non-backtracking words -/

/-- Nonzero shift `1, 2, 3` in `Fin 4`. -/
def nxt (d : Fin 3) : Fin 4 := ⟨d.val + 1, by omega⟩

/-- Encode a ternary word as a non-backtracking label word, each letter differing from the
previous one (the "previous" letter of the first is `p`). -/
def enc : Fin 4 → List (Fin 3) → List (Fin 4)
  | _, [] => []
  | p, d :: ds => (p + nxt d) :: enc (p + nxt d) ds

lemma nxt_ne : ∀ (p : Fin 4) (d : Fin 3), p ≠ p + nxt d := by decide

lemma nxt_inj : ∀ (p : Fin 4) (d d' : Fin 3), p + nxt d = p + nxt d' → d = d' := by decide

lemma enc_length (ds : List (Fin 3)) : ∀ p, (enc p ds).length = ds.length := by
  induction ds with
  | nil => intro p; rfl
  | cons d ds ih => intro p; simp [enc, ih]

lemma NB_cons_enc (ds : List (Fin 3)) : ∀ p, NB (p :: enc p ds) := by
  induction ds with
  | nil => intro p; trivial
  | cons d ds ih => intro p; exact ⟨nxt_ne p d, ih _⟩

lemma enc_inj (ds : List (Fin 3)) : ∀ (ds' : List (Fin 3)) (p : Fin 4),
    enc p ds = enc p ds' → ds = ds' := by
  induction ds with
  | nil =>
    intro ds' p h
    cases ds' with
    | nil => rfl
    | cons d' ds' => simp [enc] at h
  | cons d ds ih =>
    intro ds' p h
    cases ds' with
    | nil => simp [enc] at h
    | cons d' ds' =>
      simp only [enc, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have := nxt_inj p d d' h1
      subst this
      rw [ih _ _ h2]

/-! ### Main theorem -/

/-- **Moore-type bound.** If `2 * |G| < 3 ^ r`, the slice graph has a nonzero slice cycle of
weight at most `2 * r`. -/
theorem exists_short_slice_cycle (B : Fin 2 → Fin 4 → G) (r : ℕ)
    (hr : 2 * Fintype.card G < 3 ^ r) :
    ∃ f : Fin 4 × G → ZMod 2, f ≠ 0 ∧ IsSliceCycle B f ∧ wt f ≤ 2 * r := by
  let Φ : (Fin r → Fin 3) → Fin 2 × G :=
    fun d => endv B ((0 : Fin 2), (1 : G)) (enc 0 (List.ofFn d))
  have hc : Fintype.card (Fin 2 × G) < Fintype.card (Fin r → Fin 3) := by
    simpa [Fintype.card_prod, Fintype.card_fun] using hr
  obtain ⟨x, y, hxy, hΦ⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hc
  have hne : enc 0 (List.ofFn x) ≠ enc 0 (List.ofFn y) :=
    fun h => hxy (List.ofFn_injective (enc_inj _ _ _ h))
  obtain ⟨f, h1, h2, h3⟩ := pair_walks B _ _ _ (NB_tail (NB_cons_enc _ 0))
    (NB_tail (NB_cons_enc _ 0)) hΦ hne
  refine ⟨f, h1, h2, ?_⟩
  rw [enc_length, enc_length, List.length_ofFn, List.length_ofFn] at h3
  omega

/-- Logarithmic form: a nonzero slice cycle of weight `≤ 2 * (log₃ (2|G|) + 1)`. -/
theorem exists_short_slice_cycle_log (B : Fin 2 → Fin 4 → G) :
    ∃ f : Fin 4 × G → ZMod 2, f ≠ 0 ∧ IsSliceCycle B f ∧
      wt f ≤ 2 * (Nat.log 3 (2 * Fintype.card G) + 1) :=
  exists_short_slice_cycle B _ (Nat.lt_pow_succ_log_self (by norm_num) _)

end LPMoore


namespace LPCap

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **Distance cap.** Under the generation hypothesis for some slice `i`, the X-distance of the
weight-6 (2,4) lifted-product code is at most `2 * (log₃ (2|G|) + 1)`, i.e. `O(log n)`. -/
theorem distance_cap (A B : Fin 2 → Fin 4 → G) (i : Fin 4) (hgen : LPSlice.SliceGenerates A i) :
    LPSlice.XDistanceLE A B (2 * (Nat.log 3 (2 * Fintype.card G) + 1)) := by
  obtain ⟨f, hf0, hf, hw⟩ := LPMoore.exists_short_slice_cycle_log B
  obtain ⟨x, h1, h2, h3⟩ := LPSlice.distance_le_slice_cycle A B i hgen f hf hf0
  exact ⟨x, h1, h2, h3.trans hw⟩

end LPCap

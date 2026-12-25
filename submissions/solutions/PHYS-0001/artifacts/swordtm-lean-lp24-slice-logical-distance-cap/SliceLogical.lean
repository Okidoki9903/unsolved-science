import Mathlib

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

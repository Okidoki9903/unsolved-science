import Mathlib

/-!
# Galois hulls: the titled problem is a theorem, and its companion is settled by one old code

Catalog id FORM-20350: H. Li, *An open problem of k-Galois hulls and its application*, Discrete Math.
346 (2023) 113361. The open problem of the title is Question 2 of M. Cao (arXiv:2002.12892): determine the
relationship between `Hull_l(C)` and `Hull_l(C^{⊥_l})`, and whether there is an equality between their
dimensions. The companion Question 1 of Cao asks whether there are MDS codes of dimension `k` with
`⌊(p^l + n)/(p^l + 1)⌋ < k ≤ ⌊n/2⌋` whose Galois hull can be determined.

* `finrank_galoisHull_dual` : `dim Hull_l(C^{⊥_l}) = dim Hull_l(C)` for every code over every finite field.
* `finrank_galoisHull_symm` : `dim Hull_l(C) = dim Hull_{e-l}(C)`.
* `galoisHull_dual_eq` : `Hull_l(C^{⊥_l})` is the coordinatewise image of `Hull_{e-l}(C)` under `x ↦ x^(p^(2(e-l)))`.
* `tetracode_answers_question_one` : over every field with `3^e` elements and for every `l ≥ 1`, the ternary
  tetracode is an MDS code of dimension `2 > ⌊(3^l + 4)/(3^l + 1)⌋` and its `l`-Galois hull is the whole code.
-/

open Module

namespace GaloisHull

section general

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- The dual code for the form `∑ cᵢ σ(xᵢ)`. -/
def dual (σ : K ≃+* K) (C : Submodule K (ι → K)) : Submodule K (ι → K) where
  carrier := {x | ∀ c ∈ C, ∑ i, c i * σ (x i) = 0}
  zero_mem' := by intro c _; simp
  add_mem' := by
    intro x y hx hy c hc
    have h1 : ∑ i, c i * σ (x i) = 0 := hx c hc
    have h2 : ∑ i, c i * σ (y i) = 0 := hy c hc
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
  smul_mem' := by
    intro a x hx c hc
    have h1 : ∑ i, c i * σ (x i) = 0 := hx c hc
    have : ∀ i, c i * σ ((a • x) i) = σ a * (c i * σ (x i)) := fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
    simp only [this, ← Finset.mul_sum, h1, mul_zero]

lemma mem_dual {σ : K ≃+* K} {C : Submodule K (ι → K)} {x : ι → K} :
    x ∈ dual σ C ↔ ∀ c ∈ C, ∑ i, c i * σ (x i) = 0 := Iff.rfl

/-- The hull for the form `∑ cᵢ σ(xᵢ)`. -/
def hull (σ : K ≃+* K) (C : Submodule K (ι → K)) : Submodule K (ι → K) := C ⊓ dual σ C

/-- The code `{x | σ(x) ∈ C}`. -/
def pull (σ : K ≃+* K) (C : Submodule K (ι → K)) : Submodule K (ι → K) where
  carrier := {x | (fun i => σ (x i)) ∈ C}
  zero_mem' := by
    have : (fun i : ι => σ ((0 : ι → K) i)) = 0 := by ext i; simp
    show (fun i : ι => σ ((0 : ι → K) i)) ∈ C
    rw [this]; exact C.zero_mem
  add_mem' := by
    intro x y hx hy
    have : (fun i => σ ((x + y) i)) = (fun i => σ (x i)) + fun i => σ (y i) := by ext i; simp
    show (fun i => σ ((x + y) i)) ∈ C
    rw [this]; exact C.add_mem hx hy
  smul_mem' := by
    intro a x hx
    have : (fun i => σ ((a • x) i)) = σ a • fun i => σ (x i) := by ext i; simp
    show (fun i => σ ((a • x) i)) ∈ C
    rw [this]; exact C.smul_mem _ hx

lemma mem_pull {σ : K ≃+* K} {C : Submodule K (ι → K)} {x : ι → K} :
    x ∈ pull σ C ↔ (fun i => σ (x i)) ∈ C := Iff.rfl

lemma finrank_pull (σ : K ≃+* K) (C : Submodule K (ι → K)) : finrank K (pull σ C) = finrank K C := by
  let j : pull σ C ≃+ C :=
    { toFun := fun x => ⟨fun i => σ (x.1 i), x.2⟩
      invFun := fun y => ⟨fun i => σ.symm (y.1 i), by
        show (fun i => σ (σ.symm (y.1 i))) ∈ C
        have : (fun i => σ (σ.symm (y.1 i))) = y.1 := by ext i; simp
        rw [this]; exact y.2⟩
      left_inv := fun x => by ext i; simp
      right_inv := fun y => by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have hc : ∀ (r : K) (m : pull σ C), j (r • m) = σ r • j m := by
    intro a x
    apply Subtype.ext
    funext i
    show σ (a * x.1 i) = σ a * σ (x.1 i)
    exact map_mul σ _ _
  have h := rank_eq_of_equiv_equiv (σ : K → K) j σ.bijective hc
  unfold finrank
  rw [h]

/-- The standard bilinear form. -/
noncomputable def B : LinearMap.BilinForm K (ι → K) := by
  classical exact Matrix.toBilin' (1 : Matrix ι ι K)

lemma B_apply (x y : ι → K) : (B (K := K)) x y = ∑ i, x i * y i := by
  classical
  unfold B
  rw [Matrix.toBilin'_apply']
  simp [dotProduct]

lemma B_nondeg : (B (K := K) (ι := ι)).Nondegenerate := by
  classical
  unfold B
  exact Matrix.Nondegenerate.toBilin' (Matrix.nondegenerate_of_det_ne_zero (by simp))

lemma B_refl : (B (K := K) (ι := ι)).IsRefl := by
  intro x y h
  rw [B_apply] at h ⊢
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dual_eq (σ : K ≃+* K) (C : Submodule K (ι → K)) :
    dual σ C = pull σ ((B (K := K)).orthogonal C) := by
  ext x
  rw [mem_dual, mem_pull, LinearMap.BilinForm.mem_orthogonal_iff]
  refine forall₂_congr fun c _ => ?_
  rw [B_apply]

lemma orth_pull (σ : K ≃+* K) (C : Submodule K (ι → K)) :
    (B (K := K)).orthogonal (pull σ C) = pull σ ((B (K := K)).orthogonal C) := by
  ext x
  rw [mem_pull, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h c hc
    have hm : (fun i => σ.symm (c i)) ∈ pull σ C := by
      show (fun i => σ (σ.symm (c i))) ∈ C
      have : (fun i => σ (σ.symm (c i))) = c := by ext i; simp
      rw [this]; exact hc
    have := h _ hm
    rw [B_apply] at this ⊢
    have h2 := congrArg σ this
    simpa using h2
  · intro h c hc
    have := h _ hc
    rw [B_apply] at this ⊢
    apply σ.injective
    simpa using this

lemma pull_pull (σ τ : K ≃+* K) (C : Submodule K (ι → K)) : pull σ (pull τ C) = pull (σ.trans τ) C := by
  ext x; rfl

lemma pull_self_symm (σ : K ≃+* K) (C : Submodule K (ι → K)) : pull σ (pull σ.symm C) = C := by
  rw [pull_pull]
  ext x
  show (fun i => σ.symm (σ (x i))) ∈ C ↔ x ∈ C
  have : (fun i => σ.symm (σ (x i))) = x := by ext i; simp
  rw [this]

lemma pull_symm_self (σ : K ≃+* K) (C : Submodule K (ι → K)) : pull σ.symm (pull σ C) = C := by
  have := pull_self_symm σ.symm C
  rwa [RingEquiv.symm_symm] at this

lemma pull_inf (σ : K ≃+* K) (C D : Submodule K (ι → K)) : pull σ (C ⊓ D) = pull σ C ⊓ pull σ D := by
  ext x; rfl

/-- The `σ⁻¹`-dual of the `σ`-dual is the code itself. -/
lemma dual_symm_dual (σ : K ≃+* K) (C : Submodule K (ι → K)) : dual σ.symm (dual σ C) = C := by
  rw [dual_eq, dual_eq, orth_pull, pull_symm_self,
    LinearMap.BilinForm.orthogonal_orthogonal B_nondeg B_refl]

/-- `Hull_{σ⁻¹}(C^{⊥_σ}) = Hull_σ(C)`. -/
lemma hull_symm_dual (σ : K ≃+* K) (C : Submodule K (ι → K)) : hull σ.symm (dual σ C) = hull σ C := by
  unfold hull
  rw [dual_symm_dual, inf_comm]

lemma finrank_orth_inf (C D : Submodule K (ι → K)) :
    finrank K ↥(C ⊓ (B (K := K)).orthogonal D) + finrank K D
      = finrank K ↥(D ⊓ (B (K := K)).orthogonal C) + finrank K C := by
  have hB := B_nondeg (K := K) (ι := ι)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq C ((B (K := K)).orthogonal D)
  have h2 : (B (K := K)).orthogonal (C ⊔ (B (K := K)).orthogonal D) = D ⊓ (B (K := K)).orthogonal C := by
    have : (B (K := K)).orthogonal (C ⊔ (B (K := K)).orthogonal D)
        = (B (K := K)).orthogonal C ⊓ (B (K := K)).orthogonal ((B (K := K)).orthogonal D) := by
      ext x
      rw [Submodule.mem_inf]
      simp only [LinearMap.BilinForm.mem_orthogonal_iff]
      constructor
      · intro h
        exact ⟨fun c hc => h c (Submodule.mem_sup_left hc), fun c hc => h c (Submodule.mem_sup_right hc)⟩
      · rintro ⟨h1, h2⟩ c hc
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hc
        rw [map_add, LinearMap.add_apply, h1 y hy, h2 z hz, add_zero]
    rw [this, LinearMap.BilinForm.orthogonal_orthogonal hB B_refl, inf_comm]
  have h3 := LinearMap.BilinForm.finrank_orthogonal hB (C ⊔ (B (K := K)).orthogonal D)
  rw [h2] at h3
  have h4 := LinearMap.BilinForm.finrank_orthogonal hB D
  have h5 := Submodule.finrank_le (C ⊔ (B (K := K)).orthogonal D)
  have h6 := Submodule.finrank_le D
  omega

/-- Symmetry of the hull dimensions. -/
lemma finrank_hull_symm (σ : K ≃+* K) (C : Submodule K (ι → K)) :
    finrank K (hull σ C) = finrank K (hull σ.symm C) := by
  unfold hull
  rw [dual_eq, dual_eq]
  have h1 := finrank_orth_inf C (pull σ C)
  rw [finrank_pull, orth_pull] at h1
  have h2 : finrank K ↥(C ⊓ pull σ.symm ((B (K := K)).orthogonal C))
      = finrank K ↥(pull σ C ⊓ (B (K := K)).orthogonal C) := by
    rw [← finrank_pull σ (C ⊓ pull σ.symm ((B (K := K)).orthogonal C)), pull_inf, pull_self_symm]
  rw [h2]
  omega

/-- The dimension equality asked for in the titled problem. -/
lemma finrank_hull_dual (σ : K ≃+* K) (C : Submodule K (ι → K)) :
    finrank K (hull σ (dual σ C)) = finrank K (hull σ C) := by
  rw [finrank_hull_symm σ (dual σ C), hull_symm_dual]

/-- The exact relation between the two hulls. -/
lemma hull_dual_eq (σ : K ≃+* K) (C : Submodule K (ι → K)) :
    hull σ (dual σ C) = pull σ (pull σ (hull σ.symm C)) := by
  unfold hull
  rw [pull_inf, pull_inf, inf_comm]
  congr 1
  · rw [dual_eq, dual_eq, orth_pull, LinearMap.BilinForm.orthogonal_orthogonal B_nondeg B_refl]
  · rw [dual_eq σ.symm, pull_self_symm, dual_eq]

end general

/-! ### Finite fields -/

section finite

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [Finite K] {ι : Type*} [Fintype ι]

/-- The `l`-Galois dual code: all `x` with `∑ cᵢ xᵢ^(p^l) = 0` for every codeword `c`. -/
noncomputable def galoisDual (l : ℕ) (C : Submodule K (ι → K)) : Submodule K (ι → K) := dual (iterateFrobeniusEquiv K p l) C

lemma mem_galoisDual {l : ℕ} {C : Submodule K (ι → K)} {x : ι → K} :
    x ∈ galoisDual p l C ↔ ∀ c ∈ C, ∑ i, c i * x i ^ p ^ l = 0 := Iff.rfl

/-- The `l`-Galois hull. -/
noncomputable def galoisHull (l : ℕ) (C : Submodule K (ι → K)) : Submodule K (ι → K) := C ⊓ galoisDual p l C

/-- **Cao's Question 2, dimension part** (settled by Li, by Li and Zhu, and by Verma et al.):
`dim Hull_l(C^{⊥_l}) = dim Hull_l(C)`. -/
theorem finrank_galoisHull_dual (l : ℕ) (C : Submodule K (ι → K)) :
    finrank K (galoisHull p l (galoisDual p l C)) = finrank K (galoisHull p l C) :=
  finrank_hull_dual (iterateFrobeniusEquiv K p l) C

omit [Finite K] in
lemma symm_eq [Finite K] (e l : ℕ) (hK : Nat.card K = p ^ e) (hl : l ≤ e) :
    (iterateFrobeniusEquiv K p l).symm = iterateFrobeniusEquiv K p (e - l) := by
  have := Fintype.ofFinite K
  ext x
  rw [RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, ← pow_mul, ← pow_add,
    Nat.sub_add_cancel hl, ← hK, Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- `dim Hull_l(C) = dim Hull_{e-l}(C)` over a field with `p^e` elements. -/
theorem finrank_galoisHull_symm (e l : ℕ) (hK : Nat.card K = p ^ e) (hl : l ≤ e) (C : Submodule K (ι → K)) :
    finrank K (galoisHull p l C) = finrank K (galoisHull p (e - l) C) := by
  have h := finrank_hull_symm (iterateFrobeniusEquiv K p l) C
  rw [symm_eq p e l hK hl] at h
  exact h

/-- **Cao's Question 2, the codes themselves**: `x ∈ Hull_l(C^{⊥_l})` if and only if
`x^(p^(2l)) ∈ Hull_{e-l}(C)`. -/
theorem galoisHull_dual_eq (e l : ℕ) (hK : Nat.card K = p ^ e) (hl : l ≤ e) (C : Submodule K (ι → K))
    (x : ι → K) :
    x ∈ galoisHull p l (galoisDual p l C) ↔ (fun i => x i ^ p ^ (2 * l)) ∈ galoisHull p (e - l) C := by
  have h : galoisHull p l (galoisDual p l C) = pull (iterateFrobeniusEquiv K p l)
      (pull (iterateFrobeniusEquiv K p l) (galoisHull p (e - l) C)) := by
    have h := hull_dual_eq (iterateFrobeniusEquiv K p l) C
    rw [symm_eq p e l hK hl] at h
    exact h
  rw [h, mem_pull, mem_pull]
  have : (fun i => iterateFrobeniusEquiv K p l (iterateFrobeniusEquiv K p l (x i)))
      = fun i => x i ^ p ^ (2 * l) := by
    ext i
    rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, ← pow_mul, ← pow_add, two_mul]
  rw [this]

end finite

/-! ### The companion question in its literal form -/

section tetracode

variable {K : Type*} [Field K] [CharP K 3] [Finite K]

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- The tetracode, extended to `K`: the span of `(1, 1, 1, 0)` and `(0, 1, 2, 1)`. -/
def tetracode (K : Type*) [Field K] : Submodule K (Fin 4 → K) :=
  Submodule.span K {![1, 1, 1, 0], ![0, 1, 2, 1]}

omit [CharP K 3] [Finite K] in
lemma mem_tetracode (x : Fin 4 → K) :
    x ∈ tetracode K ↔ ∃ a b : K, x = ![a, a + b, a + 2 * b, b] := by
  unfold tetracode
  rw [Submodule.mem_span_pair]
  refine exists₂_congr fun a b => ?_
  have : a • (![1, 1, 1, 0] : Fin 4 → K) + b • ![0, 1, 2, 1] = ![a, a + b, a + 2 * b, b] := by
    ext i; fin_cases i <;> simp [mul_comm]
  rw [this, eq_comm]

omit [CharP K 3] [Finite K] in
lemma finrank_tetracode : finrank K (tetracode K) = 2 := by
  unfold tetracode
  have h : LinearIndependent K ![(![1, 1, 1, 0] : Fin 4 → K), ![0, 1, 2, 1]] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    have h3 := congrFun hst 3
    simp at h0 h3
    exact ⟨h0, h3⟩
  have := finrank_span_eq_card h
  rw [Matrix.range_cons_cons_empty] at this
  simpa using this

omit [CharP K 3] [Finite K] in
/-- MDS: two codewords that agree in two coordinates are equal (minimum distance `3 = 4 - 2 + 1`). -/
lemma tetracode_mds [CharP K 3] (x : Fin 4 → K) (hx : x ∈ tetracode K) (i j : Fin 4) (hij : i ≠ j) (hi : x i = 0)
    (hj : x j = 0) : x = 0 := by
  obtain ⟨a, b, rfl⟩ := (mem_tetracode x).1 hx
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have key : a = 0 ∧ b = 0 := by
    fin_cases i <;> fin_cases j <;> simp at hij hi hj ⊢ <;> constructor <;>
      first
        | assumption
        | linear_combination hi
        | linear_combination hj
        | linear_combination hi - hj
        | linear_combination hi - 2 * hj
        | linear_combination hj - 2 * hi
        | linear_combination hj - hi
        | linear_combination 2 * hi - hj
        | linear_combination 2 * hj - hi
        | linear_combination hi - 2 * hj + b * h3
        | linear_combination hj - 2 * hi + b * h3
        | linear_combination 2 * hi - 2 * hj - b * h3
        | linear_combination 2 * hj - 2 * hi - b * h3
  rw [key.1, key.2]
  ext k; fin_cases k <;> simp

/-- **Cao's Question 1, read literally, is answered by the tetracode.** Over every field `K` with `3^e`
elements and for every `l ≥ 1`, the tetracode has length `n = 4` and dimension `k = 2`, is MDS, satisfies
`⌊(3^l + n)/(3^l + 1)⌋ < k ≤ ⌊n/2⌋`, and its `l`-Galois hull has dimension `2`. -/
theorem tetracode_answers_question_one (l : ℕ) (hl : 1 ≤ l) :
    finrank K (tetracode K) = 2 ∧
    (∀ x ∈ tetracode K, ∀ i j : Fin 4, i ≠ j → x i = 0 → x j = 0 → x = 0) ∧
    (3 ^ l + 4) / (3 ^ l + 1) < 2 ∧ 2 ≤ 4 / 2 ∧
    finrank K (galoisHull 3 l (tetracode K)) = 2 := by
  refine ⟨finrank_tetracode, fun x hx i j => tetracode_mds x hx i j, ?_, le_rfl, ?_⟩
  · have : 3 ^ 1 ≤ 3 ^ l := Nat.pow_le_pow_right (by norm_num) hl
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    omega
  · have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
    have hle : tetracode K ≤ galoisDual 3 l (tetracode K) := by
      intro x hx
      rw [mem_galoisDual]
      intro c hc
      obtain ⟨a, b, rfl⟩ := (mem_tetracode x).1 hx
      obtain ⟨s, t, rfl⟩ := (mem_tetracode c).1 hc
      have hfr : ∀ u v : K, (u + v) ^ 3 ^ l = u ^ 3 ^ l + v ^ 3 ^ l := fun u v => add_pow_char_pow u v 3 l
      have htwo : (2 : K) ^ 3 ^ l = 2 := by
        have := hfr 1 1
        rw [one_pow] at this
        rw [show (2 : K) = 1 + 1 by norm_num]
        exact this
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hfr, mul_pow, htwo]
      linear_combination (s * a ^ 3 ^ l + s * b ^ 3 ^ l + t * a ^ 3 ^ l + 2 * (t * b ^ 3 ^ l)) * h3
    have : galoisHull 3 l (tetracode K) = tetracode K := inf_eq_left.2 hle
    rw [this, finrank_tetracode]

end tetracode

end GaloisHull

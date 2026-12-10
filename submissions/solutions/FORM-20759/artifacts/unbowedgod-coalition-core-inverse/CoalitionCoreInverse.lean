import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.RCLike.Basic

/-! Inverse of Zhao's oligopoly matrix `B` (LAA 437 (2012) 294-306, eq. (1)). -/
open Matrix Finset

namespace ZhaoInverse

variable {n h K : Type*} [Fintype n] [DecidableEq n] [Fintype h] [DecidableEq h] [Field K]

/-- Equation (1): product `k` belongs to coalition `p k`; diagonal entries `a k`, the other entries
of the diagonal block of coalition `i` are `-b i`, and the entries of block `(i,j)`, `i ≠ j`,
are `-c i j`. -/
def B (p : n → h) (a : n → K) (b : h → K) (c : h → h → K) : Matrix n n K :=
  of fun k l => if k = l then a k else if p k = p l then -b (p k) else -c (p k) (p l)

/-- Coalition indicator matrix. -/
def Z (K : Type*) [Field K] (p : n → h) : Matrix n h K := of fun k i => if p k = i then 1 else 0

/-- Coefficient matrix: `b` on the diagonal, `c` off it. -/
def C (b : h → K) (c : h → h → K) : Matrix h h K := of fun i j => if i = j then b i else c i j

/-- `d k = a k + b (p k)`. -/
def d (p : n → h) (a : n → K) (b : h → K) (k : n) : K := a k + b (p k)

/-- `s i = ∑_{k ∈ S_i} 1 / d k`. -/
def s (p : n → h) (a : n → K) (b : h → K) (i : h) : K := ∑ k with p k = i, (d p a b k)⁻¹

/-- The `h × h` core matrix. -/
def G (p : n → h) (a : n → K) (b : h → K) (c : h → h → K) : Matrix h h K :=
  1 - C b c * diagonal (s p a b)

variable (p : n → h) (a : n → K) (b : h → K) (c : h → h → K)

omit [Fintype n] [DecidableEq n] in
lemma ZCZ (M : Matrix h h K) (k l : n) : (Z K p * M * (Z K p)ᵀ) k l = M (p k) (p l) := by
  simp [Matrix.mul_apply, Z]

omit [Fintype n] in
lemma B_eq : B p a b c = diagonal (d p a b) - Z K p * C b c * (Z K p)ᵀ := by
  ext k l
  rw [Matrix.sub_apply, ZCZ]
  by_cases e : k = l
  · subst e; simp [B, C, d]
  · by_cases e' : p k = p l <;> simp [B, C, e, e']

omit [Fintype n] [Fintype h] in
/-- The value of `b i` at a singleton coalition does not enter `B` (the paper's footnote 2). -/
lemma B_congr_singleton (b' : h → K) (hb : ∀ k l, k ≠ l → p k = p l → b (p k) = b' (p k)) :
    B p a b c = B p a b' c := by
  ext k l
  simp only [B, of_apply]
  split_ifs with e e'
  · rfl
  · rw [hb k l e e']
  · rfl

omit [Fintype h] in
lemma ZtWZ : (Z K p)ᵀ * diagonal (fun k => (d p a b k)⁻¹) * Z K p = diagonal (s p a b) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Z, transpose_apply, of_apply, diagonal_apply, s]
  by_cases e : i = j
  · subst e
    rw [ite_eq_left rfl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e1 : p k = i <;> simp [e1]
  · rw [ite_eq_right e]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases e1 : p k = i
    · have : p k ≠ j := fun h2 => e (e1.symm.trans h2)
      simp [this]
    · simp [e1]

omit [Fintype h] [DecidableEq h] in
lemma dW (hd : ∀ k, d p a b k ≠ 0) :
    diagonal (d p a b) * diagonal (fun k => (d p a b k)⁻¹) = (1 : Matrix n n K) := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  exact mul_inv_cancel₀ (hd k)

/-- Determinant of `B`: only an `h × h` determinant remains. -/
theorem det_B (hd : ∀ k, d p a b k ≠ 0) :
    (B p a b c).det = (∏ k, d p a b k) * (G p a b c).det := by
  have h1 : B p a b c = diagonal (d p a b) *
      (1 - (diagonal (fun k => (d p a b k)⁻¹) * Z K p) * (C b c * (Z K p)ᵀ)) := by
    rw [B_eq, Matrix.mul_sub, Matrix.mul_one]
    congr 1
    calc Z K p * C b c * (Z K p)ᵀ
        = (diagonal (d p a b) * diagonal (fun k => (d p a b k)⁻¹)) *
            (Z K p * C b c * (Z K p)ᵀ) := by rw [dW p a b hd, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h1, det_mul, det_diagonal, det_one_sub_mul_comm]
  congr 2
  rw [G, ← ZtWZ]
  simp only [Matrix.mul_assoc]

theorem isUnit_B_iff (hd : ∀ k, d p a b k ≠ 0) :
    IsUnit (B p a b c).det ↔ (G p a b c).det ≠ 0 := by
  rw [det_B p a b c hd, isUnit_iff_ne_zero, mul_ne_zero_iff]
  exact and_iff_right (Finset.prod_ne_zero_iff.2 fun k _ => hd k)

/-- Any solution of the `h × h` core equation `M = C + C S M` gives the `n × n` inverse. -/
theorem inv_of_core (hd : ∀ k, d p a b k ≠ 0) (M : Matrix h h K)
    (key : C b c * diagonal (s p a b) * M + C b c = M) :
    B p a b c * (diagonal (fun k => (d p a b k)⁻¹) + diagonal (fun k => (d p a b k)⁻¹) *
      (Z K p * M * (Z K p)ᵀ) * diagonal (fun k => (d p a b k)⁻¹)) = 1 := by
  set W : Matrix n n K := diagonal (fun k => (d p a b k)⁻¹) with hW
  have hWd : diagonal (d p a b) * W = 1 := dW p a b hd
  have e1 : diagonal (d p a b) * (W * (Z K p * M * (Z K p)ᵀ) * W)
      = Z K p * M * (Z K p)ᵀ * W := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWd, Matrix.one_mul]
  have e2 : Z K p * C b c * (Z K p)ᵀ * (W * (Z K p * M * (Z K p)ᵀ) * W)
      = Z K p * (C b c * diagonal (s p a b) * M) * (Z K p)ᵀ * W := by
    rw [← ZtWZ, ← hW]; simp only [Matrix.mul_assoc]
  have e3 : Z K p * M * (Z K p)ᵀ * W = Z K p * (C b c * diagonal (s p a b) * M) * (Z K p)ᵀ * W
      + Z K p * C b c * (Z K p)ᵀ * W := by
    rw [← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, key]
  rw [B_eq, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hWd, e1, e2, e3]
  abel

lemma entry_of_core (M : Matrix h h K) (k l : n) :
    (diagonal (fun k => (d p a b k)⁻¹) + diagonal (fun k => (d p a b k)⁻¹) *
      (Z K p * M * (Z K p)ᵀ) * diagonal (fun k => (d p a b k)⁻¹)) k l
    = (if k = l then (d p a b k)⁻¹ else 0) + M (p k) (p l) / (d p a b k * d p a b l) := by
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, ZCZ, diagonal_apply]
  congr 1
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- **Inverse of every nonsingular matrix `B` of equation (1)**, for every partition and all
parameters, using only `h × h` determinants. -/
theorem inv_B (hd : ∀ k, d p a b k ≠ 0) (hG : (G p a b c).det ≠ 0) (k l : n) :
    (B p a b c)⁻¹ k l = (if k = l then (d p a b k)⁻¹ else 0)
      + ((G p a b c).adjugate * C b c) (p k) (p l)
        / ((G p a b c).det * (d p a b k * d p a b l)) := by
  set M : Matrix h h K := (G p a b c)⁻¹ * C b c with hM
  have key : C b c * diagonal (s p a b) * M + C b c = M := by
    have h2 : G p a b c * M = C b c := by
      rw [hM, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG),
        Matrix.one_mul]
    have h3 : G p a b c * M = M - C b c * diagonal (s p a b) * M := by
      rw [G, Matrix.sub_mul, Matrix.one_mul]
    have h4 : M - C b c * diagonal (s p a b) * M = C b c := h3.symm.trans h2
    rw [sub_eq_iff_eq_add] at h4
    rw [add_comm]
    exact h4.symm
  rw [Matrix.inv_eq_right_inv (inv_of_core p a b c hd M key), entry_of_core]
  congr 1
  rw [hM, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv ((G p a b c).det)]
  ring

omit [Fintype n] [Fintype h] in
/-- Shifting by a scalar stays inside the class (1). -/
lemma B_sub_smul (x : K) : B p a b c - x • (1 : Matrix n n K) = B p (fun k => a k - x) b c := by
  ext k l
  by_cases e : k = l
  · subst e; simp [B]
  · simp [B, e]

/-- **Eigenvalues.** For `x` different from every `d k`, `x` is an eigenvalue of `B` exactly when an
`h × h` determinant vanishes (secular equation). -/
theorem det_B_sub_smul (x : K) (hx : ∀ k, d p a b k ≠ x) :
    (B p a b c - x • (1 : Matrix n n K)).det = (∏ k, (d p a b k - x)) *
      (1 - C b c * diagonal fun i => ∑ k with p k = i, (d p a b k - x)⁻¹).det := by
  have e : ∀ k, d p (fun k => a k - x) b k = d p a b k - x := fun k => by simp only [d]; ring
  have hs : s p (fun k => a k - x) b = fun i => ∑ k with p k = i, (d p a b k - x)⁻¹ := by
    funext i
    exact Finset.sum_congr rfl fun k _ => by rw [e]
  rw [B_sub_smul, det_B p _ b c fun k => by rw [e]; exact sub_ne_zero.2 (hx k), G, hs]
  congr 1
  exact Finset.prod_congr rfl fun k _ => e k

/-! ### A closed form when the cross terms are products `c i j = γ u i u j` -/

variable (u : h → K) (γ : K)

/-- `g i = 1 - (b i - γ u i ^ 2) s i`. -/
def g (i : h) : K := 1 - (b i - γ * u i ^ 2) * s p a b i

/-- `α = γ ∑ i, u i ^ 2 s i / g i`. -/
def α : K := γ * ∑ i, u i ^ 2 * s p a b i / g p a b u γ i

/-- Core matrix of the closed form. -/
def M (i j : h) : K :=
  (if i = j then (b i - γ * u i ^ 2) / g p a b u γ i else 0)
    + γ * u i * u j / (g p a b u γ i * g p a b u γ j * (1 - α p a b u γ))

omit [DecidableEq n] in
lemma sum_usM (hg : ∀ i, g p a b u γ i ≠ 0) (hα : α p a b u γ ≠ 1) (j : h) :
    ∑ m, u m * s p a b m * M p a b u γ m j
      = u j / g p a b u γ j * (1 / (1 - α p a b u γ) - g p a b u γ j) := by
  have hα' : 1 - α p a b u γ ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
  have hgj := hg j
  have h1 : ∀ m, u m * s p a b m * M p a b u γ m j
      = (if m = j then u m * s p a b m * ((b m - γ * u m ^ 2) / g p a b u γ m) else 0)
        + (u m ^ 2 * s p a b m / g p a b u γ m)
          * (γ * u j / (g p a b u γ j * (1 - α p a b u γ))) := by
    intro m
    have hgm := hg m
    unfold M
    by_cases e : m = j
    · rw [ite_eq_left e, ite_eq_left e, mul_add]; congr 1; field_simp
    · rw [ite_eq_right e, ite_eq_right e, zero_add, zero_add]; field_simp
  rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_add_distrib, Finset.sum_ite_eq' univ j,
    ← Finset.sum_mul, ite_eq_left (mem_univ j)]
  have hα2 : (∑ m, u m ^ 2 * s p a b m / g p a b u γ m)
      * (γ * u j / (g p a b u γ j * (1 - α p a b u γ)))
      = α p a b u γ * u j / (g p a b u γ j * (1 - α p a b u γ)) := by
    rw [α]; ring
  have hgj' : (b j - γ * u j ^ 2) * s p a b j = 1 - g p a b u γ j := by rw [g]; ring
  have e5 : u j * s p a b j * ((b j - γ * u j ^ 2) / g p a b u γ j)
      = u j * (1 - g p a b u γ j) / g p a b u γ j := by
    rw [← hgj']; ring
  rw [hα2, e5]
  generalize g p a b u γ j = x at *
  generalize α p a b u γ = y at *
  field_simp
  ring

omit [Fintype h] in
lemma C_product (i j : h) : C b (fun i j => γ * u i * u j) i j
    = (if i = j then b i - γ * u i ^ 2 else 0) + γ * u i * u j := by
  by_cases e : i = j
  · subst e; simp [C]; ring
  · simp [C, e]

omit [DecidableEq n] in
lemma core_product (hg : ∀ i, g p a b u γ i ≠ 0) (hα : α p a b u γ ≠ 1) :
    C b (fun i j => γ * u i * u j) * diagonal (s p a b) * of (M p a b u γ)
      + C b (fun i j => γ * u i * u j) = of (M p a b u γ) := by
  have hα' : 1 - α p a b u γ ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
  ext i j
  have hgi0 := hg i
  have hgj0 := hg j
  rw [Matrix.add_apply, Matrix.mul_apply]
  have hexp : ∑ m, (C b (fun i j => γ * u i * u j) * diagonal (s p a b)) i m
        * (of (M p a b u γ)) m j
      = (b i - γ * u i ^ 2) * s p a b i * M p a b u γ i j
        + γ * u i * ∑ m, u m * s p a b m * M p a b u γ m j := by
    rw [Finset.mul_sum]
    have h1 : ∀ m, (C b (fun i j => γ * u i * u j) * diagonal (s p a b)) i m
          * (of (M p a b u γ)) m j
        = (if i = m then (b i - γ * u i ^ 2) * s p a b m * M p a b u γ m j else 0)
          + γ * u i * (u m * s p a b m * M p a b u γ m j) := by
      intro m
      rw [Matrix.mul_diagonal, C_product, of_apply]
      by_cases e : i = m
      · rw [ite_eq_left e, ite_eq_left e]; ring
      · rw [ite_eq_right e, ite_eq_right e]; ring
    rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_add_distrib, Finset.sum_ite_eq univ i,
      ite_eq_left (mem_univ i)]
  have hgi : (b i - γ * u i ^ 2) * s p a b i = 1 - g p a b u γ i := by rw [g]; ring
  rw [hexp, sum_usM p a b u γ hg hα, C_product, hgi, of_apply]
  unfold M
  generalize α p a b u γ = y at *
  by_cases e : i = j
  · subst e
    rw [ite_eq_left rfl, ite_eq_left rfl]
    generalize g p a b u γ i = x at *
    field_simp
    ring
  · rw [ite_eq_right e, ite_eq_right e]
    generalize g p a b u γ i = x at *
    generalize g p a b u γ j = z at *
    field_simp
    ring

/-- **Closed form with free `a`, `b`, `u`, `γ`** (arbitrary partition, `c i j = γ u i u j`).
Zhao's Theorem 1 is the case `a`, `b` constant and `u = 1`. -/
theorem inv_B_product (hd : ∀ k, d p a b k ≠ 0) (hg : ∀ i, g p a b u γ i ≠ 0)
    (hα : α p a b u γ ≠ 1) (k l : n) :
    (B p a b (fun i j => γ * u i * u j))⁻¹ k l = (if k = l then (d p a b k)⁻¹ else 0)
      + ((if p k = p l then (b (p k) - γ * u (p k) ^ 2) / g p a b u γ (p k) else 0)
          + γ * u (p k) * u (p l) /
            (g p a b u γ (p k) * g p a b u γ (p l) * (1 - α p a b u γ)))
        / (d p a b k * d p a b l) := by
  rw [Matrix.inv_eq_right_inv (inv_of_core p a b _ hd _ (core_product p a b u γ hg hα)),
    entry_of_core]
  rfl

/-- The paper's sign conditions give `hd`. -/
lemma d_ne_zero {n h : Type*} (p : n → h) {a : n → ℝ} {b : h → ℝ} (ha : ∀ k, 0 < a k)
    (hb : ∀ i, 0 < b i) (k : n) : d p a b k ≠ 0 := (add_pos (ha k) (hb _)).ne'

section Zhao

variable (A β c : ℝ)

/-- Zhao's `β_i` of (15), with `n_i = #{k | p k = i}`. -/
noncomputable def zβ (i : h) : ℝ := c / (A + β + (c - β) * (#{k | p k = i} : ℝ))

/-- Zhao's `α` of (15). -/
noncomputable def zα : ℝ := ∑ i, zβ p A β c i * (#{k | p k = i} : ℝ)

/-- Zhao's `θ_i` of (15). -/
noncomputable def zθ (i : h) : ℝ := 1 / (1 - zα p A β c) *
  (zβ p A β c i * (#{k | p k = i} : ℝ) + c / β * (zα p A β c - zβ p A β c i * (#{k | p k = i} : ℝ)))

/-- **Zhao's Theorem 1**, formula (17), recovered as the special case `a ≡ A`, `b ≡ β`, `u ≡ 1`. -/
theorem zhao_theorem1 (hAβ : A + β ≠ 0) (hβ : β ≠ 0) (hc : c ≠ 0)
    (hi : ∀ i, A + β + (c - β) * (#{k | p k = i} : ℝ) ≠ 0) (hα : zα p A β c ≠ 1) (k l : n) :
    (B p (fun _ => A) (fun _ => β) (fun _ _ => c))⁻¹ k l
      = if p k = p l then (if k = l then 1 / (A + β) else 0)
            + β * zβ p A β c (p k) * (1 + zθ p A β c (p k)) / (c * (A + β))
        else zβ p A β c (p k) * zβ p A β c (p l) / (c * (1 - zα p A β c)) := by
  have hs : ∀ i, s p (fun _ => A) (fun _ => β) i = (#{k | p k = i} : ℝ) / (A + β) := by
    intro i; simp [s, d, div_eq_mul_inv]
  have hgv : ∀ i, g p (fun _ => A) (fun _ => β) (fun _ => (1:ℝ)) c i
      = (A + β + (c - β) * (#{k | p k = i} : ℝ)) / (A + β) := by
    intro i; rw [g, hs]; field_simp; ring
  have hαv : α p (fun _ => A) (fun _ => β) (fun _ => (1:ℝ)) c = zα p A β c := by
    rw [α, zα, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hi i
    rw [hs, hgv, zβ]; field_simp
  have hcc : (fun _ _ : h => c) = fun i j : h => c * (fun _ => (1:ℝ)) i * (fun _ => (1:ℝ)) j := by
    funext i j; ring
  have hd : ∀ k, d p (fun _ => A) (fun _ => β) k ≠ 0 := fun _ => hAβ
  have hmain := inv_B_product p (fun _ => A) (fun _ => β) (fun _ => (1:ℝ)) c hd
    (fun i => by rw [hgv]; exact div_ne_zero (hi i) hAβ) (by rw [hαv]; exact hα) k l
  rw [hcc, hmain, hgv, hgv, hαv]
  have h1 := hi (p k)
  have h2 := hi (p l)
  have h3 := sub_ne_zero.2 (Ne.symm hα)
  simp only [d, zθ, zβ]
  by_cases e : p k = p l
  · rw [ite_eq_left e, ite_eq_left e, ← e]
    generalize zα p A β c = τ at *
    generalize (#{m | p m = p k} : ℝ) = N at *
    by_cases e2 : k = l
    · rw [ite_eq_left e2, ite_eq_left e2]; field_simp; ring
    · rw [ite_eq_right e2, ite_eq_right e2]; field_simp; ring
  · have hkl' : k ≠ l := fun e2 => e (by rw [e2])
    rw [ite_eq_right hkl', ite_eq_right e, ite_eq_right e]
    generalize zα p A β c = τ at *
    generalize (#{m | p m = p k} : ℝ) = N at *
    generalize (#{m | p m = p l} : ℝ) = N' at *
    field_simp
    ring

end Zhao

/-- Parameters for the non-vacuity check: partition `{1,2},{3}`. -/
def p₀ : Fin 3 → Fin 2 := ![0, 0, 1]
/-- Diagonal entries of the check. -/
def a₀ : Fin 3 → ℝ := ![9, 19, 29]
/-- Internal substitution of the check. -/
def b₀ : Fin 2 → ℝ := ![1, 1]
/-- Product weights of the check. -/
def u₀ : Fin 2 → ℝ := ![1, 2]

lemma s₀_zero : s p₀ a₀ b₀ 0 = 3 / 20 := by
  rw [s, Finset.sum_filter, Fin.sum_univ_three]
  norm_num [d, p₀, a₀, b₀]

lemma s₀_one : s p₀ a₀ b₀ 1 = 1 / 30 := by
  rw [s, Finset.sum_filter, Fin.sum_univ_three]
  norm_num [d, p₀, a₀, b₀]

/-- Non-vacuity: with all parameters positive, every hypothesis of `inv_B` and of `inv_B_product`
holds at a concrete instance with a two-product coalition. -/
theorem nonvacuous : (∀ k, 0 < a₀ k) ∧ (∀ i, 0 < b₀ i) ∧ (∀ k, d p₀ a₀ b₀ k ≠ 0) ∧
    (G p₀ a₀ b₀ (fun i j => 1 * u₀ i * u₀ j)).det ≠ 0 ∧
      (∀ i, g p₀ a₀ b₀ u₀ 1 i ≠ 0) ∧ α p₀ a₀ b₀ u₀ 1 ≠ 1 := by
  have ha : ∀ k, 0 < a₀ k := by intro k; fin_cases k <;> norm_num [a₀]
  have hb : ∀ i, 0 < b₀ i := by intro i; fin_cases i <;> norm_num [b₀]
  have hg0 : g p₀ a₀ b₀ u₀ 1 0 = 1 := by rw [g, s₀_zero]; norm_num [u₀, b₀]
  have hg1 : g p₀ a₀ b₀ u₀ 1 1 = 11 / 10 := by rw [g, s₀_one]; norm_num [u₀, b₀]
  refine ⟨ha, hb, d_ne_zero p₀ ha hb, ?_, ?_, ?_⟩
  · rw [det_fin_two]
    simp only [G, Matrix.sub_apply, Matrix.mul_diagonal, C, of_apply, s₀_zero, s₀_one]
    norm_num [u₀, b₀]
  · intro i; fin_cases i
    · exact hg0.symm ▸ one_ne_zero
    · exact hg1.symm ▸ by norm_num
  · rw [α, Fin.sum_univ_two, hg0, hg1, s₀_zero, s₀_one]
    norm_num [u₀]

end ZhaoInverse

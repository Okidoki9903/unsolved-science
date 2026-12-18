import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The number of (k,k)-bicliques in graphs without a (k,k+1)-biclique

Source: "Open Problems from Dagstuhl Seminar 07281" (2007), page 4, "Combinatorics of Bicliques", posed by
D. Marx: "Let G be a graph on n vertices containing no (k, k+1)-biclique. What is the maximum number of
(k, k)-bicliques in G? The trivial upper bound is n^{2k}. Is there an f(k) n^{O(1)} upper bound?"

* `no_fpt_bound`: no, there is no such bound.
* `many_bicliques`: for every `m >= 2` and `k = 2^(m^2 (m+1))` there are infinitely many `n`-vertex graphs
  without a `(k, k+1)`-biclique and with at least `n^m / c` bicliques of type `(k, k)`.
* `bicliqueCount_le_choose`: the easy upper bound `n choose k`.

The construction uses affine linearized polynomials over fields of characteristic two. See `SOLUTION.md`.
The other problems of the list are not addressed.
-/

open Finset Matrix Module

namespace MarxBiclique

section algebra

variable {F : Type*} [Field F] [CharP F 2]

/-- The vector `(v_k^(2^j))`, for `k < m` and `j < n`. -/
def ev {m : ℕ} (n : ℕ) (v : Fin m → F) : Fin m × Fin n → F := fun p => v p.1 ^ 2 ^ (p.2 : ℕ)

lemma ev_add {m n : ℕ} (v w : Fin m → F) : ev n (v + w) = ev n v + ev n w := by
  ext p
  simp only [ev, Pi.add_apply]
  exact add_pow_char_pow ..

lemma moore_aux {ι : Type*} [DecidableEq ι] {m : ℕ} (n : ℕ) : ∀ (s : Finset ι), #s = n →
    ∀ v : ι → Fin m → F, (∀ t ⊆ s, t.Nonempty → ∑ i ∈ t, v i ≠ 0) →
    ∀ c : ι → F, (∀ k, ∀ j < n, ∑ i ∈ s, c i * v i k ^ 2 ^ j = 0) → ∀ i ∈ s, c i = 0 := by
  induction n with
  | zero =>
    intro s hs v _ c _ i hi
    rw [card_eq_zero] at hs
    simp [hs] at hi
  | succ n ih =>
    intro s hs v hv c hc
    by_contra hne
    push Not at hne
    obtain ⟨i₀, hi₀, hc₀⟩ := hne
    set d : ι → F := fun i => c i / c i₀ with hd
    have hd₀ : d i₀ = 1 := div_self hc₀
    have hrel : ∀ k, ∀ j < n + 1, ∑ i ∈ s, d i * v i k ^ 2 ^ j = 0 := fun k j hj => by
      have : ∑ i ∈ s, d i * v i k ^ 2 ^ j = (∑ i ∈ s, c i * v i k ^ 2 ^ j) / c i₀ := by
        rw [sum_div]; exact sum_congr rfl fun i _ => by rw [hd]; ring
      rw [this, hc k j hj, zero_div]
    have hstep : ∀ i ∈ s.erase i₀, d i ^ 2 - d i = 0 := by
      refine ih (s.erase i₀) (by rw [card_erase_of_mem hi₀, hs]; rfl) (fun i k => v i k ^ 2) ?_
        (fun i => d i ^ 2 - d i) ?_
      · intro t ht hne h0
        refine hv t (ht.trans (erase_subset _ _)) hne ?_
        ext k
        have h1 := congrFun h0 k
        rw [Finset.sum_apply] at h1 ⊢
        have h2 : (∑ i ∈ t, v i k) ^ 2 = 0 := by rw [sum_pow_char (p := 2)]; exact h1
        simpa using h2
      · intro k j hj
        have h1 : ∑ i ∈ s.erase i₀, (d i ^ 2 - d i) * (v i k ^ 2) ^ 2 ^ j
            = ∑ i ∈ s, (d i ^ 2 - d i) * (v i k ^ 2) ^ 2 ^ j := by
          rw [← add_sum_erase s _ hi₀, hd₀]; ring
        rw [h1]
        have h2 : ∑ i ∈ s, (d i ^ 2 - d i) * (v i k ^ 2) ^ 2 ^ j
            = (∑ i ∈ s, d i * v i k ^ 2 ^ j) ^ 2 - ∑ i ∈ s, d i * v i k ^ 2 ^ (j + 1) := by
          rw [sum_pow_char (p := 2), ← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [← pow_mul, mul_pow, ← pow_mul, pow_succ 2 j]
          ring
        rw [h2, hrel k j (by omega), hrel k (j + 1) (by omega)]
        ring
    have hd01 : ∀ i ∈ s, d i = 0 ∨ d i = 1 := fun i hi => by
      by_cases h : i = i₀
      · exact .inr (h ▸ hd₀)
      · have h1 := hstep i (mem_erase.2 ⟨h, hi⟩)
        have h2 : d i * (d i - 1) = 0 := by linear_combination h1
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact .inl h3
        · exact .inr (sub_eq_zero.1 h3)
    classical
    refine hv (s.filter fun i => d i = 1) (filter_subset _ _) ⟨i₀, mem_filter.2 ⟨hi₀, hd₀⟩⟩ ?_
    ext k
    rw [Finset.sum_apply, sum_filter]
    refine Eq.trans (sum_congr rfl fun i hi => ?_) (hrel k 0 (by omega))
    rcases hd01 i hi with h | h
    · rw [h]; simp
    · rw [h]; simp

variable [Algebra (ZMod 2) F]

/-- Moore: vectors that are independent over `𝔽₂` have `F`-independent evaluation vectors, as soon as
there are at least as many Frobenius levels as vectors. -/
theorem moore {m N n : ℕ} {v : Fin N → Fin m → F} (hv : LinearIndependent (ZMod 2) v)
    (hn : N ≤ n) : LinearIndependent F fun i => ev n (v i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  refine moore_aux N univ (by simp) v ?_ c ?_ i (mem_univ _)
  · intro t _ ⟨i, hi⟩ h0
    have := Fintype.linearIndependent_iff.1 hv (fun i => if i ∈ t then 1 else 0)
      (by simpa [ite_smul, sum_ite_mem] using h0) i
    simp [hi] at this
  · intro k j hj
    have := congrFun hc (k, ⟨j, by omega⟩)
    simpa [ev, Finset.sum_apply] using this

end algebra

section annihilator

variable {F : Type*} [Field F] {κ : Type*} [Fintype κ]

/-- The vectors orthogonal to all `w i`. -/
def ann {ι : Type*} (w : ι → κ → F) : Submodule F (κ → F) where
  carrier := {x | ∀ i, x ⬝ᵥ w i = 0}
  add_mem' hx hy i := by rw [add_dotProduct, hx i, hy i, add_zero]
  zero_mem' i := zero_dotProduct _
  smul_mem' a x hx i := by rw [smul_dotProduct, hx i, smul_zero]

lemma mem_ann {ι : Type*} {w : ι → κ → F} {x : κ → F} : x ∈ ann w ↔ ∀ i, x ⬝ᵥ w i = 0 := Iff.rfl

lemma finrank_ann {N : ℕ} {w : Fin N → κ → F} (hw : LinearIndependent F w) :
    finrank F (ann w) + N = Fintype.card κ := by
  classical
  have hker : ann w = LinearMap.ker (Matrix.of w).mulVecLin := by
    ext x
    rw [mem_ann, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h; ext i; rw [Matrix.mulVec, dotProduct_comm]; exact h i
    · intro h i
      have := congrFun h i
      rw [Matrix.mulVec, dotProduct_comm] at this
      exact this
  have hr : finrank F (LinearMap.range (Matrix.of w).mulVecLin) = N := by
    have : (Matrix.of w).rank = Fintype.card (Fin N) := LinearIndependent.rank_matrix hw
    rw [Fintype.card_fin] at this
    exact this
  have := LinearMap.finrank_range_add_finrank_ker (Matrix.of w).mulVecLin
  rw [hr, ← hker, Module.finrank_fintype_fun_eq_card] at this
  omega

end annihilator

section rows

variable {F : Type*} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

/-- The additive map `v ↦ c ⬝ᵥ ev n v`, as a linear map over `𝔽₂`. -/
def evLin {m n : ℕ} (c : Fin m × Fin n → F) : (Fin m → F) →ₗ[ZMod 2] F :=
  AddMonoidHom.toZModLinearMap 2
    (AddMonoidHom.mk' (fun v => c ⬝ᵥ ev n v) fun v w => by rw [ev_add, dotProduct_add])

@[simp] lemma evLin_apply {m n : ℕ} (c : Fin m × Fin n → F) (v : Fin m → F) :
    evLin c v = c ⬝ᵥ ev n v := rfl

/-- The simultaneous evaluation of several rows. -/
def evMap {m n t : ℕ} (Λ : Fin t → Fin m × Fin n → F) : (Fin m → F) →ₗ[ZMod 2] (Fin t → F) :=
  LinearMap.pi fun i => evLin (Λ i)

lemma evMap_apply {m n t : ℕ} (Λ : Fin t → Fin m × Fin n → F) (v : Fin m → F) (i : Fin t) :
    evMap Λ v i = Λ i ⬝ᵥ ev n v := rfl

lemma mem_ker_evMap {m n t : ℕ} {Λ : Fin t → Fin m × Fin n → F} {v : Fin m → F} :
    v ∈ LinearMap.ker (evMap Λ) ↔ ∀ i, Λ i ⬝ᵥ ev n v = 0 := by
  rw [LinearMap.mem_ker, funext_iff]; rfl

variable [Fintype F]

omit [CharP F 2] in
lemma finrank_vec (m : ℕ) : finrank (ZMod 2) (Fin m → F) = m * finrank (ZMod 2) F := by
  rw [Module.finrank_pi_fintype]; simp

/-- A nonzero additive polynomial row with `n + 1` Frobenius levels vanishes on an `𝔽₂`-subspace
of codimension at least `r - n`. -/
lemma finrank_ker_evLin {m n : ℕ} {c : Fin m × Fin (n + 1) → F} (hc : c ≠ 0) :
    finrank (ZMod 2) (LinearMap.ker (evLin c)) + finrank (ZMod 2) F
      ≤ n + m * finrank (ZMod 2) F := by
  classical
  obtain ⟨⟨i, j⟩, hij⟩ := Function.ne_iff.1 hc
  set ψ : F →ₗ[ZMod 2] F := evLin c ∘ₗ LinearMap.single (ZMod 2) (fun _ : Fin m => F) i with hψ
  have hψa : ∀ x, ψ x = ∑ l : Fin (n + 1), c (i, l) * x ^ 2 ^ (l : ℕ) := fun x => by
    simp only [hψ, LinearMap.comp_apply, evLin_apply, dotProduct, Fintype.sum_prod_type, ev,
      LinearMap.coe_single]
    rw [sum_eq_single i]
    · simp
    · intro k _ hk
      refine sum_eq_zero fun l _ => ?_
      rw [Pi.single_eq_of_ne hk, zero_pow (by positivity), mul_zero]
    · simp
  -- the kernel of `ψ` has at most `2^n` elements
  set p : Polynomial F := ∑ l : Fin (n + 1), Polynomial.C (c (i, l)) * Polynomial.X ^ 2 ^ (l : ℕ)
    with hp
  have hp0 : p ≠ 0 := by
    intro h0
    have h1 : p.coeff (2 ^ (j : ℕ)) = c (i, j) := by
      rw [hp, Polynomial.finsetSum_coeff, sum_eq_single j]
      · simp
      · intro l _ hl
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
        intro h
        exact hl (Fin.ext (Nat.pow_right_injective (le_refl 2) h.symm))
      · simp
    rw [h0, Polynomial.coeff_zero] at h1
    exact hij h1.symm
  have hdeg : p.natDegree ≤ 2 ^ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right two_pos ?_)
    have := l.2; omega
  have hker : 2 ^ finrank (ZMod 2) (LinearMap.ker ψ) ≤ 2 ^ n := by
    have h1 : Nat.card (LinearMap.ker ψ) = 2 ^ finrank (ZMod 2) (LinearMap.ker ψ) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]; simp
    rw [← h1]
    have h2 : Nat.card (LinearMap.ker ψ) ≤ #p.roots.toFinset := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_le_card_of_injective
        (fun x : LinearMap.ker ψ => (⟨x.1, ?_⟩ : p.roots.toFinset)) ?_
      · rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot, hp,
          Polynomial.eval_finsetSum]
        have := hψa x.1
        rw [LinearMap.mem_ker.1 x.2] at this
        simpa using this.symm
      · intro x y hxy
        exact Subtype.ext (by simpa using hxy)
    exact h2.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hdeg))
  have hkn : finrank (ZMod 2) (LinearMap.ker ψ) ≤ n := (Nat.pow_le_pow_iff_right (by omega)).1 hker
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  have h2 := LinearMap.finrank_range_add_finrank_ker (evLin c)
  rw [finrank_vec] at h2
  have h3 : finrank (ZMod 2) (LinearMap.range ψ) ≤ finrank (ZMod 2) (LinearMap.range (evLin c)) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  omega

end rows

section dichotomy

variable {F : Type*} [Field F]

/-- Coefficient of a row at an arbitrary Frobenius level (zero outside the range). -/
def coef {m n : ℕ} (a : Fin m × Fin n → F) (k : Fin m) (l : ℕ) : F :=
  if h : l < n then a (k, ⟨l, h⟩) else 0

/-- The row `T^j a`, whose value is the `2^j`-th power of the value of `a`. -/
def shift {m n : ℕ} (N j : ℕ) (a : Fin m × Fin n → F) : Fin m × Fin N → F :=
  fun p => if j ≤ (p.2 : ℕ) then coef a p.1 (p.2 - j) ^ 2 ^ j else 0

lemma dot_ev {m n : ℕ} (a : Fin m × Fin n → F) (v : Fin m → F) :
    a ⬝ᵥ ev n v = ∑ k, ∑ l ∈ range n, coef a k l * v k ^ 2 ^ l := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun l => coef a k l * v k ^ 2 ^ l) n]
  refine sum_congr rfl fun l _ => ?_
  simp [ev, coef]

variable [CharP F 2]

lemma shift_dot {m n N j : ℕ} (hN : n + j ≤ N) (a : Fin m × Fin n → F) (v : Fin m → F) :
    shift N j a ⬝ᵥ ev N v = (a ⬝ᵥ ev n v) ^ 2 ^ j := by
  rw [dot_ev a, sum_pow_char_pow, dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_pow_char_pow]
  have h1 : ∑ l : Fin N, shift N j a (k, l) * ev N v (k, l)
      = ∑ l ∈ range N, (if j ≤ l then coef a k (l - j) ^ 2 ^ j else 0) * v k ^ 2 ^ l :=
    Fin.sum_univ_eq_sum_range
      (fun l => (if j ≤ l then coef a k (l - j) ^ 2 ^ j else 0) * v k ^ 2 ^ l) N
  rw [h1]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show n + j + M = j + (n + M) by ring, sum_range_add, sum_eq_zero, zero_add, sum_range_add,
    sum_eq_zero (s := range M), add_zero]
  · refine sum_congr rfl fun l _ => ?_
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, mul_pow, ← pow_mul, ← pow_add, add_comm l j]
  · intro l _
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, coef, dite_eq_right (by omega),
      zero_pow (by positivity), zero_mul]
  · intro l hl
    rw [ite_eq_right (by have := mem_range.1 hl; omega), zero_mul]

variable [Algebra (ZMod 2) F]

/-- If `m` rows have more than `2^(em)` common zeros, their shifts are dependent. -/
lemma exists_relation {m e : ℕ} (hm : 1 ≤ m) (Λ : Fin m → Fin m × Fin (e + 1) → F)
    (h : e * m < finrank (ZMod 2) (LinearMap.ker (evMap Λ))) :
    ∃ c : Fin m × Fin ((m - 1) * e + 1) → F, c ≠ 0 ∧
      ∑ p, c p • shift (e * m + 1) (p.2 : ℕ) (Λ p.1) = 0 := by
  classical
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ZMod 2)
    (M := LinearMap.ker (evMap Λ)) (n := e * m + 1) h
  have hv' : LinearIndependent (ZMod 2) fun i => (v i : Fin m → F) :=
    hv.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hm1 : (m - 1) * e + e = e * m := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left]; ring
  have hmoore := moore hv' (le_refl (e * m + 1))
  have hann := finrank_ann hmoore
  have hmem : ∀ p : Fin m × Fin ((m - 1) * e + 1), shift (e * m + 1) (p.2 : ℕ) (Λ p.1)
      ∈ ann fun i => ev (e * m + 1) (v i : Fin m → F) := fun p i => by
    have hp := p.2.2
    rw [shift_dot (by omega), mem_ker_evMap.1 (v i).2 p.1, zero_pow (by positivity)]
  have hdep : ¬ LinearIndependent F fun p : Fin m × Fin ((m - 1) * e + 1) =>
      (⟨_, hmem p⟩ : ann fun i => ev (e * m + 1) (v i : Fin m → F)) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1 hann
    have h2 : m * ((m - 1) * e + 1) = (m - 1) * (e * m) + m := by ring
    have h3 : m * (e * m + 1) = (m - 1) * (e * m) + e * m + m := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_sub_cancel_left]; ring
    omega
  obtain ⟨c, hc, p, hp⟩ := Fintype.not_linearIndependent_iff.1 hdep
  refine ⟨c, fun h0 => hp (by rw [h0]; rfl), ?_⟩
  have := congrArg Subtype.val hc
  simpa using this

variable [Fintype F]

/-- **Dichotomy.** The common zero set of `m` rows has at most `2^(em)` elements, or at least
`q / 2^((m-1)e)`. -/
theorem dichotomy {m e : ℕ} (hm : 1 ≤ m) (Λ : Fin m → Fin m × Fin (e + 1) → F)
    (h : e * m < finrank (ZMod 2) (LinearMap.ker (evMap Λ))) :
    finrank (ZMod 2) F ≤ finrank (ZMod 2) (LinearMap.ker (evMap Λ)) + (m - 1) * e := by
  obtain ⟨c, hc, hrel⟩ := exists_relation hm Λ h
  have hm1 : (m - 1) * e + e = e * m := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left]; ring
  have hle : LinearMap.range (evMap Λ) ≤ LinearMap.ker (evLin c) := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, evLin_apply, dotProduct]
    have h1 := congrArg (fun x => x ⬝ᵥ ev (e * m + 1) v) hrel
    simp only [zero_dotProduct, sum_dotProduct, smul_dotProduct] at h1
    rw [← h1]
    refine sum_congr rfl fun p _ => ?_
    have hp := p.2.2
    rw [shift_dot (by omega), smul_eq_mul]
    rfl
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_ker_evLin hc
  have h3 := LinearMap.finrank_range_add_finrank_ker (evMap Λ)
  rw [finrank_vec] at h3
  omega

omit [Fintype F] in
/-- If the leading coefficient vectors of the `m` rows are independent, the common zero set has at
most `2^(em)` elements. -/
theorem finrank_ker_le_of_leading {m e : ℕ} (hm : 1 ≤ m) (Λ : Fin m → Fin m × Fin (e + 1) → F)
    (hlead : LinearIndependent F fun i : Fin m => fun k : Fin m => Λ i (k, Fin.last e)) :
    finrank (ZMod 2) (LinearMap.ker (evMap Λ)) ≤ e * m := by
  classical
  by_contra hcon
  obtain ⟨c, hc, hrel⟩ := exists_relation hm Λ (not_le.1 hcon)
  have hm1 : (m - 1) * e + e = e * m := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left]; ring
  -- the highest level `δ` at which `c` is nonzero
  obtain ⟨⟨i₀, j₀⟩, h0⟩ := Function.ne_iff.1 hc
  obtain ⟨δ, hδ, hmax⟩ := Finset.exists_max_image
    (univ.filter fun j : Fin ((m - 1) * e + 1) => ∃ i, c (i, j) ≠ 0) (fun j => (j : ℕ))
    ⟨j₀, mem_filter.2 ⟨mem_univ _, i₀, h0⟩⟩
  obtain ⟨i₁, hi₁⟩ := (mem_filter.1 hδ).2
  have hzero : ∀ i j, δ < j → c (i, j) = 0 := fun i j hj => by
    by_contra hne
    have := hmax j (mem_filter.2 ⟨mem_univ _, i, hne⟩)
    exact absurd hj (not_lt.2 (Fin.le_def.2 this))
  -- the coefficient at level `δ + e`
  have hcoef : ∀ k, ∑ i, c (i, δ) * Λ i (k, Fin.last e) ^ 2 ^ (δ : ℕ) = 0 := fun k => by
    have hlt : (δ : ℕ) + e < e * m + 1 := by have := δ.2; omega
    have h1 := congrFun hrel (k, ⟨δ + e, hlt⟩)
    rw [Finset.sum_apply, Fintype.sum_prod_type, Pi.zero_apply] at h1
    rw [← h1]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single δ]
    · simp [shift, coef, Fin.last]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hlt' | hgt
      · have hlt'' : (j : ℕ) < δ := hlt'
        have : ¬ (δ + e - (j : ℕ) < e + 1) := by omega
        simp [shift, coef, this]
      · rw [Pi.smul_apply, hzero i j hgt, zero_smul]
    · simp
  -- Frobenius preserves independence
  have hunit : IsUnit (Matrix.of fun i k : Fin m => Λ i (k, Fin.last e)).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
    exact hlead
  set A : Matrix (Fin m) (Fin m) F := Matrix.of fun i k : Fin m => Λ i (k, Fin.last e) with hA
  have hunit' : IsUnit (A.map (iterateFrobenius F 2 (δ : ℕ))) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hunit.map _
  have hli := Matrix.linearIndependent_row_iff_isUnit.2 hunit'
  have := Fintype.linearIndependent_iff.1 hli (fun i => c (i, δ)) (by
    ext k
    rw [Finset.sum_apply]
    exact hcoef k) i₁
  exact hi₁ this

end dichotomy

section counting

open Classical

variable {F : Type*} [Field F] [CharP F 2] [Algebra (ZMod 2) F] [Fintype F]

/-- Affine rows: `(Λ, c)` stands for the set `{v | Λ(v) = c}`. -/
abbrev ARow (F : Type*) (m e : ℕ) := (Fin m × Fin (e + 1) → F) × F

/-- The common points of several affine rows. -/
noncomputable def common {m e t : ℕ} (a : Fin t → ARow F m e) : Finset (Fin m → F) :=
  univ.filter fun v => ∀ i, (a i).1 ⬝ᵥ ev (e + 1) v = (a i).2

/-- The common kernel of the linear parts. -/
def K {m e t : ℕ} (a : Fin t → ARow F m e) : Submodule (ZMod 2) (Fin m → F) :=
  LinearMap.ker (evMap fun i => (a i).1)

omit [Fintype F] in
lemma mem_K {m e t : ℕ} {a : Fin t → ARow F m e} {v : Fin m → F} :
    v ∈ K a ↔ ∀ i, (a i).1 ⬝ᵥ ev (e + 1) v = 0 := mem_ker_evMap

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma mem_common {m e t : ℕ} {a : Fin t → ARow F m e} {v : Fin m → F} :
    v ∈ common a ↔ ∀ i, (a i).1 ⬝ᵥ ev (e + 1) v = (a i).2 := by simp [common]

variable (F) in
omit [CharP F 2] in
lemma card_field : Fintype.card F = 2 ^ finrank (ZMod 2) F := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card]

omit [CharP F 2] in
lemma card_sub {m : ℕ} (S : Submodule (ZMod 2) (Fin m → F)) :
    Nat.card S = 2 ^ finrank (ZMod 2) S := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

omit [CharP F 2] in
lemma card_vec (m : ℕ) : Fintype.card (Fin m → F) = 2 ^ (m * finrank (ZMod 2) F) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_field, ← pow_mul, mul_comm]

lemma card_common {m e t : ℕ} {a : Fin t → ARow F m e} {x : Fin m → F} (hx : x ∈ common a) :
    #(common a) = 2 ^ finrank (ZMod 2) (K a) := by
  rw [← card_sub, ← Nat.card_eq_finsetCard]
  rw [mem_common] at hx
  refine Nat.card_congr
    { toFun := fun v => ⟨v.1 - x, mem_K.2 fun i => ?_⟩
      invFun := fun w => ⟨w.1 + x, mem_common.2 fun i => ?_⟩
      left_inv := fun v => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun w => Subtype.ext (add_sub_cancel_right _ _) }
  · have h1 := mem_common.1 v.2 i
    have h2 : ev (e + 1) (v.1 - x) + ev (e + 1) x = ev (e + 1) v.1 := by
      rw [← ev_add, sub_add_cancel]
    have h3 : (a i).1 ⬝ᵥ ev (e + 1) (v.1 - x) + (a i).1 ⬝ᵥ ev (e + 1) x = (a i).2 := by
      rw [← dotProduct_add, h2, h1]
    rw [hx i] at h3
    simpa using h3
  · rw [ev_add, dotProduct_add, mem_K.1 w.2 i, hx i, zero_add]

omit [CharP F 2] in
/-- The affine rows whose linear part kills given vectors. -/
lemma card_rows_le {m e N t : ℕ} {v : Fin N → Fin m → F}
    (hv : LinearIndependent F fun j => ev (e + 1) (v j)) :
    #(univ.filter fun Λ : Fin t → Fin m × Fin (e + 1) → F =>
      ∀ i, Λ i ∈ ann fun j => ev (e + 1) (v j))
      = 2 ^ (finrank (ZMod 2) F * (m * (e + 1) - N) * t) := by
  have h1 : finrank F (ann fun j => ev (e + 1) (v j)) = m * (e + 1) - N := by
    have := finrank_ann hv
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    omega
  have h2 : Nat.card (Fin t → ann fun j => ev (e + 1) (v j))
      = 2 ^ (finrank (ZMod 2) F * (m * (e + 1) - N) * t) := by
    rw [Nat.card_fun, Module.natCard_eq_pow_finrank (K := F), h1, Nat.card_eq_fintype_card,
      card_field, ← pow_mul, ← pow_mul, Nat.card_eq_fintype_card, Fintype.card_fin, mul_assoc]
  rw [← h2, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun Λ i => ⟨Λ.1 i, (mem_filter.1 Λ.2).2 i⟩
      invFun := fun Λ => ⟨fun i => (Λ i).1, mem_filter.2 ⟨mem_univ _, fun i => (Λ i).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [CharP F 2] in
lemma card_indep_le {m N : ℕ} :
    #(univ.filter fun v : Fin N → Fin m → F => LinearIndependent (ZMod 2) v)
      ≤ 2 ^ (m * finrank (ZMod 2) F * N) := by
  refine (card_le_univ _).trans (le_of_eq ?_)
  rw [Fintype.card_fun, card_vec, Fintype.card_fin, ← pow_mul]

omit [CharP F 2] in
lemma le_card_indep {m N d : ℕ} {S : Submodule (ZMod 2) (Fin m → F)} (hN : N ≤ d)
    (hd : d ≤ finrank (ZMod 2) S) :
    2 ^ ((d - 1) * N) ≤ #(univ.filter fun v : Fin N → Fin m → F =>
      LinearIndependent (ZMod 2) v ∧ ∀ j, v j ∈ S) := by
  have h1 := card_linearIndependent (K := ZMod 2) (V := S) (k := N) (hN.trans hd)
  rw [ZMod.card] at h1
  have h2 : 2 ^ ((d - 1) * N) ≤ ∏ i : Fin N, (2 ^ finrank (ZMod 2) S - 2 ^ i.val) := by
    have h0 : 2 ^ ((d - 1) * N) = ∏ _i : Fin N, 2 ^ (d - 1) := by
      rw [prod_const, card_univ, Fintype.card_fin, pow_mul]
    rw [h0]
    refine prod_le_prod fun i _ => ?_
    have hi := i.2
    have h3 : 2 ^ (d - 1) + 2 ^ (d - 1) = 2 ^ d := by
      rw [← two_mul, ← pow_succ']; congr 1; omega
    have h4 : 2 ^ (i : ℕ) ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right two_pos (by omega)
    have h5 : 2 ^ d ≤ 2 ^ finrank (ZMod 2) S := Nat.pow_le_pow_right two_pos hd
    omega
  rw [← h1] at h2
  refine h2.trans ?_
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective
    (fun s => ⟨fun j => (s.1 j : Fin m → F), mem_filter.2 ⟨mem_univ _,
      s.2.map' (Submodule.subtype _) (Submodule.ker_subtype _), fun j => (s.1 j).2⟩⟩) ?_
  intro s s' hss
  refine Subtype.ext (funext fun j => Subtype.ext ?_)
  exact congrFun (congrArg Subtype.val hss) j

/-- Bad `m`-tuples: more than `2^(em)` common points. -/
noncomputable def Bad (F : Type*) [Field F] [Fintype F] (m e : ℕ) : Finset (Fin m → ARow F m e) :=
  univ.filter fun a => 2 ^ (e * m) < #(common a)

/-- Bad `(m+1)`-tuples: at least `2^(em)` common points. -/
noncomputable def Bad' (F : Type*) [Field F] [Fintype F] (m e : ℕ) :
    Finset (Fin (m + 1) → ARow F m e) :=
  univ.filter fun a => 2 ^ (e * m) ≤ #(common a)

/-- Good `m`-tuples: exactly `2^(em)` common points. -/
noncomputable def Good (F : Type*) [Field F] [Fintype F] (m e : ℕ) : Finset (Fin m → ARow F m e) :=
  univ.filter fun a => #(common a) = 2 ^ (e * m)

lemma card_bad {m e : ℕ} (hm : 1 ≤ m)
    (hr : e * m + 1 ≤ finrank (ZMod 2) F) :
    #(Bad F m e) * 2 ^ ((finrank (ZMod 2) F - (m - 1) * e - 1) * (e + 1))
      ≤ 2 ^ (finrank (ZMod 2) F * (m * (e + 1) + 1) * m) := by
  set r := finrank (ZMod 2) F with hrdef
  have hm1 : (m - 1) * e + e = e * m := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left]; ring
  have hD : e + 1 ≤ m * (e + 1) := Nat.le_mul_of_pos_left _ hm
  have key := Finset.card_mul_le_card_mul
    (s := Bad F m e)
    (t := univ.filter fun v : Fin (e + 1) → Fin m → F => LinearIndependent (ZMod 2) v)
    (m := 2 ^ ((r - (m - 1) * e - 1) * (e + 1)))
    (n := 2 ^ (r * (m * (e + 1) - (e + 1)) * m) * 2 ^ (r * m))
    (fun a v => ∀ j, v j ∈ K a) ?_ ?_
  · refine key.trans ((Nat.mul_le_mul_right _ card_indep_le).trans (le_of_eq ?_))
    rw [← pow_add, ← pow_add]
    congr 1
    rw [← hrdef]
    obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le hD
    rw [hM, Nat.add_sub_cancel_left]
    ring
  · intro a ha
    have ha' : 2 ^ (e * m) < #(common a) := (mem_filter.1 ha).2
    obtain ⟨x, hx⟩ : (common a).Nonempty := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) ha')
    rw [card_common hx] at ha'
    have hlt : e * m < finrank (ZMod 2) (K a) := (Nat.pow_lt_pow_iff_right (by omega)).1 ha'
    have hdi := dichotomy hm (fun i => (a i).1) hlt
    have h1 : r - (m - 1) * e ≤ finrank (ZMod 2) (K a) := by
      have : r ≤ finrank (ZMod 2) (K a) + (m - 1) * e := hdi
      omega
    refine (le_card_indep (N := e + 1) (by omega) h1).trans (card_le_card ?_)
    intro v hv
    rw [mem_filter] at hv
    exact (mem_bipartiteAbove _).2 ⟨mem_filter.2 ⟨mem_univ _, hv.2.1⟩, hv.2.2⟩
  · intro v hv
    have hli : LinearIndependent F fun j => ev (e + 1) (v j) :=
      moore (mem_filter.1 hv).2 le_rfl
    have hcard := card_rows_le (t := m) hli
    rw [← hrdef] at hcard
    have hF : Fintype.card (Fin m → F) = 2 ^ (r * m) := by rw [card_vec, mul_comm]
    rw [← hcard, ← hF, ← card_univ, ← card_product]
    refine card_le_card_of_injOn (fun a => (fun i => (a i).1, fun i => (a i).2)) ?_ ?_
    · intro a ha
      rw [mem_coe, mem_bipartiteBelow] at ha
      rw [mem_coe, mem_product]
      refine ⟨mem_filter.2 ⟨mem_univ _, fun i j => ?_⟩, mem_univ _⟩
      exact mem_K.1 (ha.2 j) i
    · intro a _ b _ hab
      have h := Prod.ext_iff.1 hab
      funext i
      exact Prod.ext (congrFun h.1 i) (congrFun h.2 i)

lemma card_bad' {m e : ℕ} (hm : 2 ≤ m) (he : 1 ≤ e) :
    #(Bad' F m e) * 2 ^ (finrank (ZMod 2) F * (e + 2))
      ≤ 2 ^ (finrank (ZMod 2) F * (m * (e + 1) + 1) * (m + 1)) := by
  set r := finrank (ZMod 2) F with hrdef
  have hL : e + 1 ≤ e * m := by nlinarith
  have hD : e + 1 ≤ m * (e + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have key := Finset.card_mul_le_card_mul
    (s := Bad' F m e)
    (t := (univ : Finset (Fin m → F)) ×ˢ
      univ.filter fun v : Fin (e + 1) → Fin m → F => LinearIndependent (ZMod 2) v)
    (m := 1)
    (n := 2 ^ (r * (m * (e + 1) - (e + 1)) * (m + 1)))
    (fun a p => p.1 ∈ common a ∧ ∀ j, p.2 j ∈ K a) ?_ ?_
  · rw [mul_one] at key
    have h1 : #((univ : Finset (Fin m → F)) ×ˢ
        univ.filter fun v : Fin (e + 1) → Fin m → F => LinearIndependent (ZMod 2) v)
        ≤ 2 ^ (m * r) * 2 ^ (m * r * (e + 1)) := by
      rw [card_product, card_univ, card_vec]
      exact Nat.mul_le_mul_left _ card_indep_le
    refine (Nat.mul_le_mul_right _ (key.trans (Nat.mul_le_mul_right _ h1))).trans (le_of_eq ?_)
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le hD
    rw [hM, Nat.add_sub_cancel_left]
    ring
  · intro a ha
    have ha' : 2 ^ (e * m) ≤ #(common a) := (mem_filter.1 ha).2
    obtain ⟨x, hx⟩ : (common a).Nonempty :=
      card_pos.1 (lt_of_lt_of_le (by positivity) ha')
    rw [card_common hx] at ha'
    have hle : e * m ≤ finrank (ZMod 2) (K a) := (Nat.pow_le_pow_iff_right (by omega)).1 ha'
    have h1 := le_card_indep (F := F) (N := e + 1) hL hle
    obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le (by positivity) h1)
    rw [mem_filter] at hv
    exact card_pos.2 ⟨(x, v), (mem_bipartiteAbove _).2
      ⟨mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hv.2.1⟩⟩, hx, hv.2.2⟩⟩
  · rintro ⟨x, v⟩ hv
    have hli : LinearIndependent F fun j => ev (e + 1) (v j) :=
      moore (mem_filter.1 (mem_product.1 hv).2).2 le_rfl
    have hcard := card_rows_le (t := m + 1) hli
    rw [← hrdef] at hcard
    rw [← hcard]
    refine card_le_card_of_injOn (fun a i => (a i).1) ?_ ?_
    · intro a ha
      rw [mem_coe, mem_bipartiteBelow] at ha
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun i j => mem_K.1 (ha.2.2 j) i⟩)
    · intro a ha b hb hab
      rw [mem_coe, mem_bipartiteBelow] at ha hb
      funext i
      have h := congrFun hab i
      refine Prod.ext h ?_
      rw [← mem_common.1 ha.2.1 i, ← mem_common.1 hb.2.1 i]
      exact congrArg (fun y => y ⬝ᵥ ev (e + 1) x) h

end counting

section good

open Classical

variable {F : Type*} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

/-- `ev n` as a linear map over `𝔽₂`. -/
def evL (m n : ℕ) : (Fin m → F) →ₗ[ZMod 2] (Fin m × Fin n → F) :=
  AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' (ev n) ev_add)

lemma indep_of_ev {m n N : ℕ} {v : Fin N → Fin m → F}
    (hv : LinearIndependent F fun i => ev n (v i)) : LinearIndependent (ZMod 2) v := by
  have h1 : LinearIndependent (ZMod 2) fun i => ev n (v i) := by
    refine hv.restrict_scalars fun x y hxy => ?_
    have hxy' : x • (1 : F) = y • (1 : F) := hxy
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one] at hxy'
    exact (algebraMap (ZMod 2) F).injective hxy'
  exact LinearIndependent.of_comp (evL m n) h1

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma indep_succ {m n N : ℕ} {v : Fin N → Fin m → F}
    (hv : LinearIndependent F fun i => ev n (v i)) :
    LinearIndependent F fun i => ev (n + 1) (v i) :=
  LinearIndependent.of_comp
    (LinearMap.funLeft F F fun p : Fin m × Fin n => (p.1, p.2.castSucc)) hv

variable [Fintype F]

/-- Very good tuples of vectors. -/
noncomputable def VG (F : Type*) [Field F] [Fintype F] (m n N : ℕ) : Finset (Fin N → Fin m → F) :=
  univ.filter fun v => LinearIndependent F fun i => ev n (v i)

lemma card_extension {m n N : ℕ} (hm : 1 ≤ m) (hr : n + 1 ≤ finrank (ZMod 2) F)
    (hN : N < (n + 1) * m) {v : Fin N → Fin m → F} (hv : v ∈ VG F m (n + 1) N) :
    2 ^ (m * finrank (ZMod 2) F - 1)
      ≤ #(univ.filter fun x : Fin m → F => (Fin.snoc v x : Fin (N + 1) → Fin m → F)
        ∈ VG F m (n + 1) (N + 1)) := by
  set r := finrank (ZMod 2) F with hrdef
  have hv' : LinearIndependent F fun i => ev (n + 1) (v i) := (mem_filter.1 hv).2
  have hfr := finrank_ann hv'
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hfr
  have hpos : 0 < finrank F (ann fun i => ev (n + 1) (v i)) := by
    have : m * (n + 1) = (n + 1) * m := mul_comm _ _
    omega
  obtain ⟨⟨c, hc⟩, hc0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hc0' : c ≠ 0 := fun h => hc0 (Subtype.ext h)
  have hker := finrank_ker_evLin hc0'
  rw [← hrdef] at hker
  have h1 : #(univ.filter fun x : Fin m → F => c ⬝ᵥ ev (n + 1) x = 0) ≤ 2 ^ (m * r - 1) := by
    have : #(univ.filter fun x : Fin m → F => c ⬝ᵥ ev (n + 1) x = 0)
        = Nat.card (LinearMap.ker (evLin c)) := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
        rw [mem_filter, LinearMap.mem_ker, evLin_apply]; simp)
    rw [this, card_sub]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have h2 : #(univ.filter fun x : Fin m → F => c ⬝ᵥ ev (n + 1) x = 0)
      + #(univ.filter fun x : Fin m → F => ¬ c ⬝ᵥ ev (n + 1) x = 0) = 2 ^ (m * r) := by
    rw [card_filter_add_card_filter_not, card_univ, card_vec]
  have h3 : 2 ^ (m * r) = 2 ^ (m * r - 1) + 2 ^ (m * r - 1) := by
    rw [← two_mul, ← pow_succ']
    congr 1
    have : 1 ≤ m * r := Nat.mul_pos hm (by omega)
    omega
  refine le_trans (by omega : 2 ^ (m * r - 1)
    ≤ #(univ.filter fun x : Fin m → F => ¬ c ⬝ᵥ ev (n + 1) x = 0)) (card_le_card ?_)
  intro x hx
  have hx' := (mem_filter.1 hx).2
  refine mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  have hsn : (fun i => ev (n + 1) ((Fin.snoc v x : Fin (N + 1) → Fin m → F) i))
      = (Fin.snoc (fun i => ev (n + 1) (v i)) (ev (n + 1) x) :
        Fin (N + 1) → Fin m × Fin (n + 1) → F) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, Fin.snoc_last]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  rw [hsn, linearIndependent_finSnoc]
  refine ⟨hv', fun hmem => hx' ?_⟩
  refine Submodule.span_induction (p := fun y _ => c ⬝ᵥ y = 0) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨i, rfl⟩; exact hc i
  · exact dotProduct_zero _
  · intro y z _ _ hy hz; rw [dotProduct_add, hy, hz, add_zero]
  · intro t y _ hy; rw [dotProduct_smul, hy, smul_zero]

lemma card_VG {m n : ℕ} (hm : 1 ≤ m) (hr : n + 1 ≤ finrank (ZMod 2) F) (N : ℕ)
    (hN : N ≤ (n + 1) * m) :
    2 ^ ((m * finrank (ZMod 2) F - 1) * N) ≤ #(VG F m (n + 1) N) := by
  induction N with
  | zero =>
    rw [mul_zero, pow_zero]
    exact card_pos.2 ⟨fun i => i.elim0, mem_filter.2 ⟨mem_univ _, linearIndependent_empty_type⟩⟩
  | succ N ih =>
    have ih' := ih (by omega)
    have key := Finset.card_mul_le_card_mul
      (s := VG F m (n + 1) N) (t := VG F m (n + 1) (N + 1))
      (m := 2 ^ (m * finrank (ZMod 2) F - 1)) (n := 1)
      (fun v w => Fin.init w = v) ?_ ?_
    · rw [mul_one] at key
      refine le_trans ?_ ((Nat.mul_le_mul_right _ ih').trans key)
      rw [← pow_add, mul_add, mul_one]
    · intro v hv
      refine (card_extension hm hr (by omega) hv).trans ?_
      refine card_le_card_of_injOn (fun x => (Fin.snoc v x : Fin (N + 1) → Fin m → F)) ?_ ?_
      · intro x hx
        rw [mem_coe, mem_bipartiteAbove]
        exact ⟨(mem_filter.1 (mem_coe.1 hx)).2, Fin.init_snoc _ _⟩
      · intro x _ y _ hxy
        have := congrFun hxy (Fin.last N)
        simpa using this
    · intro w _
      refine card_le_one.2 fun v hv v' hv' => ?_
      rw [mem_bipartiteBelow] at hv hv'
      exact hv.2.symm.trans hv'.2

omit [CharP F 2] in
/-- Independent `m`-tuples of rows in the annihilator. -/
lemma card_bases {m n : ℕ} (hr : 1 ≤ finrank (ZMod 2) F) {v : Fin (n * m) → Fin m → F}
    (hv : v ∈ VG F m n (n * m)) :
    2 ^ ((m * finrank (ZMod 2) F - 1) * m)
      ≤ #(univ.filter fun Λ : Fin m → Fin m × Fin (n + 1) → F =>
        LinearIndependent F Λ ∧ ∀ i, Λ i ∈ ann fun j => ev (n + 1) (v j)) := by
  set r := finrank (ZMod 2) F with hrdef
  have hv' := indep_succ (mem_filter.1 hv).2
  have hfr : finrank F (ann fun j => ev (n + 1) (v j)) = m := by
    have h1 := finrank_ann hv'
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    have : m * (n + 1) = n * m + m := by ring
    omega
  have h1 := card_linearIndependent (K := F) (V := ann fun j => ev (n + 1) (v j)) (k := m) hfr.ge
  rw [hfr] at h1
  have h2 : 2 ^ ((m * r - 1) * m)
      ≤ ∏ i : Fin m, (Fintype.card F ^ m - Fintype.card F ^ i.val) := by
    have h0 : 2 ^ ((m * r - 1) * m) = ∏ _i : Fin m, 2 ^ (m * r - 1) := by
      rw [prod_const, card_univ, Fintype.card_fin, pow_mul]
    rw [h0]
    refine prod_le_prod fun i _ => ?_
    have hi := i.2
    have hmr : 1 ≤ m * r := Nat.mul_pos (by omega) hr
    have h3 : 2 ^ (m * r - 1) + 2 ^ (m * r - 1) = Fintype.card F ^ m := by
      rw [card_field, ← pow_mul, ← two_mul, ← pow_succ', mul_comm (finrank _ _) m, ← hrdef]
      congr 1; omega
    have h4 : Fintype.card F ^ (i : ℕ) ≤ 2 ^ (m * r - 1) := by
      rw [card_field, ← pow_mul, ← hrdef]
      refine Nat.pow_le_pow_right two_pos ?_
      have h5 : r * ((i : ℕ) + 1) ≤ r * m := Nat.mul_le_mul_left _ (by omega)
      have h6 : r * ((i : ℕ) + 1) = r * i + r := by ring
      have h7 : r * m = m * r := mul_comm _ _
      omega
    omega
  rw [← h1] at h2
  refine h2.trans ?_
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective
    (fun s => ⟨fun j => (s.1 j : Fin m × Fin (n + 1) → F), mem_filter.2 ⟨mem_univ _,
      s.2.map' (Submodule.subtype _) (Submodule.ker_subtype _), fun j => (s.1 j).2⟩⟩) ?_
  intro s s' hss
  refine Subtype.ext (funext fun j => Subtype.ext ?_)
  exact congrFun (congrArg Subtype.val hss) j

/-- Data from which good `m`-tuples are built. -/
noncomputable def X (F : Type*) [Field F] [Fintype F] (m e : ℕ) :
    Finset ((Fin (e * m) → Fin m → F) × (Fin m → Fin m × Fin (e + 1) → F) × (Fin m → F)) :=
  univ.filter fun d => d.1 ∈ VG F m e (e * m) ∧
    (LinearIndependent F d.2.1 ∧ ∀ i, d.2.1 i ∈ ann fun j => ev (e + 1) (d.1 j))

/-- The affine rows built from the data. -/
def build {m e : ℕ}
    (d : (Fin (e * m) → Fin m → F) × (Fin m → Fin m × Fin (e + 1) → F) × (Fin m → F)) :
    Fin m → ARow F m e := fun i => (d.2.1 i, d.2.1 i ⬝ᵥ ev (e + 1) d.2.2)

lemma build_good {m e : ℕ} (hm : 1 ≤ m)
    {d : (Fin (e * m) → Fin m → F) × (Fin m → Fin m × Fin (e + 1) → F) × (Fin m → F)}
    (hd : d ∈ X F m e) : build d ∈ Good F m e := by
  obtain ⟨hv, hΛ, hann⟩ := (mem_filter.1 hd).2
  have hv' := (mem_filter.1 hv).2
  have hx : d.2.2 ∈ common (build d) := mem_common.2 fun i => rfl
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [card_common hx]
  congr 1
  refine le_antisymm ?_ ?_
  · refine finrank_ker_le_of_leading hm _ ?_
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- the combination has no top coefficient, so it vanishes
    set y : Fin m × Fin (e + 1) → F := ∑ i, g i • d.2.1 i with hy
    have hytop : ∀ k, y (k, Fin.last e) = 0 := fun k => by
      have := congrFun hg k
      rw [Finset.sum_apply] at this
      rw [hy, Finset.sum_apply]
      exact this
    have hyann : y ∈ ann fun j => ev (e + 1) (d.1 j) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hann i)
    set y' : Fin m × Fin e → F := fun p => y (p.1, p.2.castSucc) with hy'
    have hy'ann : y' ∈ ann fun j => ev e (d.1 j) := fun j => by
      have h1 := hyann j
      rw [dotProduct, Fintype.sum_prod_type] at h1 ⊢
      rw [← h1]
      refine sum_congr rfl fun k _ => ?_
      rw [Fin.sum_univ_castSucc, hytop, zero_mul, add_zero]
      rfl
    have hfr := finrank_ann hv'
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm m e] at hfr
    have hbot : (ann fun j => ev e (d.1 j)) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [hbot, Submodule.mem_bot] at hy'ann
    have hy0 : y = 0 := by
      funext ⟨k, l⟩
      refine Fin.lastCases ?_ (fun l' => ?_) l
      · exact hytop k
      · exact congrFun hy'ann (k, l')
    exact Fintype.linearIndependent_iff.1 hΛ g hy0
  · have hli := indep_of_ev hv'
    have hmem : ∀ j, d.1 j ∈ K (build d) := fun j => mem_K.2 fun i => hann i j
    have hli' : LinearIndependent (ZMod 2) fun j => (⟨d.1 j, hmem j⟩ : K (build d)) :=
      LinearIndependent.of_comp (Submodule.subtype _) hli
    have := hli'.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this

lemma card_X {m e : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) (hr : e ≤ finrank (ZMod 2) F) :
    2 ^ ((m * finrank (ZMod 2) F - 1) * (e * m) + (m * finrank (ZMod 2) F - 1) * m
      + m * finrank (ZMod 2) F) ≤ #(X F m e) := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  set r := finrank (ZMod 2) F with hrdef
  have h1 := card_VG hm hr ((n + 1) * m) le_rfl
  rw [← hrdef] at h1
  have key := Finset.card_mul_le_card_mul
    (s := VG F m (n + 1) ((n + 1) * m)) (t := X F m (n + 1))
    (m := 2 ^ ((m * r - 1) * m) * 2 ^ (m * r)) (n := 1) (fun v d => d.1 = v) ?_ ?_
  · rw [mul_one] at key
    refine le_trans (le_of_eq ?_) ((Nat.mul_le_mul_right _ h1).trans key)
    rw [← pow_add, ← pow_add, add_assoc]
  · intro v hv
    have h2 := card_bases (F := F) (by omega) hv
    rw [← hrdef] at h2
    have h3 : 2 ^ (m * r) = #(univ : Finset (Fin m → F)) := by rw [card_univ, card_vec]
    refine (Nat.mul_le_mul h2 h3.le).trans ?_
    rw [← card_product]
    refine card_le_card_of_injOn (fun p => (v, p.1, p.2)) ?_ ?_
    · rintro ⟨Λ, x⟩ hp
      rw [mem_coe, mem_bipartiteAbove]
      exact ⟨mem_filter.2 ⟨mem_univ _, hv, (mem_filter.1 (mem_product.1 hp).1).2⟩, rfl⟩
    · rintro ⟨Λ, x⟩ _ ⟨Λ', x'⟩ _ hp
      simpa using hp
  · intro d _
    refine card_le_one.2 fun v hv v' hv' => ?_
    rw [mem_bipartiteBelow] at hv hv'
    exact hv.2.symm.trans hv'.2

/-- **Good tuples have positive density.** -/
theorem card_good {m e : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) (hr : e ≤ finrank (ZMod 2) F) :
    2 ^ ((m * finrank (ZMod 2) F - 1) * (e * m) + (m * finrank (ZMod 2) F - 1) * m
      + m * finrank (ZMod 2) F)
      ≤ 2 ^ (e * m * (e * m) + e * m) * #(Good F m e) := by
  refine (card_X hm he hr).trans ?_
  refine card_le_mul_card_image_of_maps_to (f := build) (fun d hd => build_good hm hd) _ ?_
  intro b hb
  have hb' : #(common b) = 2 ^ (e * m) := (mem_filter.1 hb).2
  obtain ⟨x, hx⟩ : (common b).Nonempty := card_pos.1 (by rw [hb']; positivity)
  have hK : finrank (ZMod 2) (K b) = e * m := by
    have := card_common hx
    rw [hb'] at this
    exact (Nat.pow_right_injective (le_refl 2) this).symm
  have hKc : #(univ.filter fun v => v ∈ K b) = 2 ^ (e * m) := by
    rw [← hK, ← card_sub, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun v => by simp)
  have hcard : #((Fintype.piFinset fun _ : Fin (e * m) => univ.filter fun v => v ∈ K b)
      ×ˢ common b) = 2 ^ (e * m * (e * m) + e * m) := by
    rw [card_product, Fintype.card_piFinset, prod_const, hKc, hb', card_univ, Fintype.card_fin,
      ← pow_mul, ← pow_add]
  rw [← hcard]
  refine card_le_card_of_injOn (fun d => (d.1, d.2.2)) ?_ ?_
  · intro d hd
    obtain ⟨hdX, hdb⟩ := mem_filter.1 (mem_coe.1 hd)
    obtain ⟨-, -, hann⟩ := (mem_filter.1 hdX).2
    rw [mem_coe, mem_product, Fintype.mem_piFinset]
    refine ⟨fun j => mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [← hdb]; exact mem_K.2 fun i => hann i j
    · rw [← hdb]; exact mem_common.2 fun i => rfl
  · intro d hd d' hd' hdd
    have h1 := (mem_filter.1 (mem_coe.1 hd)).2
    have h2 := (mem_filter.1 (mem_coe.1 hd')).2
    have h3 : d.2.1 = d'.2.1 := funext fun i =>
      congrArg Prod.fst ((congrFun h1 i).trans (congrFun h2 i).symm)
    have h4 := Prod.ext_iff.1 hdd
    exact Prod.ext h4.1 (Prod.ext h3 h4.2)

end good

/-! ### Selection by averaging -/

section selection

open Classical

variable {I Ω : Type*} [Fintype I] [Fintype Ω]

/-- The coordinates of a uniformly random function along an embedding are uniform. -/
lemma card_comp {t : ℕ} (g : Fin t ↪ I) (E : Finset (Fin t → Ω)) :
    #(univ.filter fun ω : I → Ω => ω ∘ g ∈ E) * Fintype.card Ω ^ t
      = #E * Fintype.card Ω ^ Fintype.card I := by
  set J := {i : I // i ∉ Set.range g} with hJ
  set φ : (I → Ω) ≃ (Fin t → Ω) × (J → Ω) :=
    (Equiv.arrowCongr (((Equiv.ofInjective g g.injective).sumCongr (Equiv.refl J)).trans
      (Equiv.sumCompl fun i => i ∈ Set.range g)).symm (Equiv.refl Ω)).trans
      (Equiv.sumArrowEquivProdArrow (Fin t) J Ω) with hφ
  have h1 : #(univ.filter fun ω : I → Ω => ω ∘ g ∈ E) = #(E ×ˢ (univ : Finset (J → Ω))) := by
    refine Finset.card_equiv φ fun ω => ?_
    have : (φ ω).1 = ω ∘ g := rfl
    rw [mem_filter, mem_product, this]
    simp
  have h2 : Fintype.card J + t = Fintype.card I := by
    have := Fintype.card_congr (((Equiv.ofInjective g g.injective).sumCongr (Equiv.refl J)).trans
      (Equiv.sumCompl fun i => i ∈ Set.range g))
    rw [Fintype.card_sum, Fintype.card_fin] at this
    omega
  rw [h1, card_product, card_univ, Fintype.card_fun, mul_assoc, ← pow_add, h2]

/-- Number of embeddings along which `ω` lies in `E`. -/
noncomputable def hits {t : ℕ} (E : Finset (Fin t → Ω)) (ω : I → Ω) : ℕ :=
  #(univ.filter fun g : Fin t ↪ I => ω ∘ g ∈ E)

lemma sum_hits {t : ℕ} (E : Finset (Fin t → Ω)) :
    (∑ ω : I → Ω, hits E ω) * Fintype.card Ω ^ t
      = Fintype.card (Fin t ↪ I) * (#E * Fintype.card Ω ^ Fintype.card I) := by
  have h1 : ∑ ω : I → Ω, hits E ω
      = ∑ g : Fin t ↪ I, #(univ.filter fun ω : I → Ω => ω ∘ g ∈ E) := by
    simp only [hits, card_filter]
    exact sum_comm
  rw [h1, sum_mul, sum_congr rfl fun g _ => card_comp g E, sum_const, card_univ, smul_eq_mul]

omit [Fintype Ω] in
lemma hits_le {t : ℕ} (E : Finset (Fin t → Ω)) (ω : I → Ω) :
    hits E ω ≤ Fintype.card (Fin t ↪ I) := card_le_univ _

theorem exists_selection [Nonempty Ω] {m : ℕ} (hN : 0 < Fintype.card (Fin m ↪ I))
    (G B : Finset (Fin m → Ω)) (B' : Finset (Fin (m + 1) → Ω)) (A : ℕ)
    (hG : Fintype.card Ω ^ m ≤ A * #G)
    (hB : 4 * A * Fintype.card (Fin m ↪ I) * #B < Fintype.card Ω ^ m)
    (hB' : 4 * A * Fintype.card (Fin (m + 1) ↪ I) * #B' < Fintype.card Ω ^ (m + 1)) :
    ∃ ω : I → Ω, (∀ g : Fin m ↪ I, ω ∘ g ∉ B) ∧ (∀ g : Fin (m + 1) ↪ I, ω ∘ g ∉ B') ∧
      Fintype.card (Fin m ↪ I) ≤ 2 * A * hits G ω := by
  by_contra hcon
  push Not at hcon
  set N := Fintype.card (Fin m ↪ I) with hNdef
  set N' := Fintype.card (Fin (m + 1) ↪ I) with hN'def
  set w := Fintype.card Ω with hw
  set T := w ^ Fintype.card I with hT
  have hwpos : 0 < w := Fintype.card_pos
  have hTpos : 0 < T := pow_pos hwpos _
  have hpt : ∀ ω : I → Ω, 2 * A * hits G ω ≤ N + 2 * A * N * (hits B ω + hits B' ω) := by
    intro ω
    by_cases h0 : hits B ω + hits B' ω = 0
    · have hb : hits B ω = 0 := by omega
      have hb' : hits B' ω = 0 := by omega
      rw [hits, card_eq_zero, filter_eq_empty_iff] at hb hb'
      have := hcon ω (fun g => hb (mem_univ g)) (fun g => hb' (mem_univ g))
      omega
    · have h1 : 1 ≤ hits B ω + hits B' ω := by omega
      calc 2 * A * hits G ω ≤ 2 * A * N := Nat.mul_le_mul_left _ (hits_le G ω)
        _ = 2 * A * N * 1 := (mul_one _).symm
        _ ≤ 2 * A * N * (hits B ω + hits B' ω) := Nat.mul_le_mul_left _ h1
        _ ≤ _ := Nat.le_add_left _ _
  have hsum : 2 * A * ∑ ω : I → Ω, hits G ω
      ≤ N * T + 2 * A * N * (∑ ω : I → Ω, hits B ω + ∑ ω : I → Ω, hits B' ω) := by
    have h1 := sum_le_sum fun ω (_ : ω ∈ (univ : Finset (I → Ω))) => hpt ω
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fun, smul_eq_mul, ← mul_sum,
      sum_add_distrib] at h1
    rw [mul_comm N T]
    exact h1
  have sG := sum_hits (I := I) G
  have sB := sum_hits (I := I) B
  have sB' := sum_hits (I := I) B'
  rw [← hw, ← hT, ← hNdef] at sG sB
  rw [← hw, ← hT, ← hN'def] at sB'
  generalize (∑ ω : I → Ω, hits G ω) = xG at *
  generalize (∑ ω : I → Ω, hits B ω) = xB at *
  generalize (∑ ω : I → Ω, hits B' ω) = xB' at *
  generalize Fintype.card I = c at *
  clear_value N N' w T
  -- multiply by `w^(m+1)`
  have h1 : 2 * A * xG * (w ^ m * w) ≤ (N * T + 2 * A * N * (xB + xB')) * (w ^ m * w) :=
    Nat.mul_le_mul_right _ hsum
  have e1 : 2 * A * xG * (w ^ m * w) = 2 * (N * T) * ((A * #G) * w) := by
    calc 2 * A * xG * (w ^ m * w) = 2 * A * (xG * w ^ m) * w := by ring
      _ = _ := by rw [sG]; ring
  have e2 : (N * T + 2 * A * N * (xB + xB')) * (w ^ m * w)
      = (N * T) * (w ^ m * w) + (N * T) * (2 * A * N * #B * w) + (N * T) * (2 * A * N' * #B') := by
    rw [pow_succ] at sB'
    calc (N * T + 2 * A * N * (xB + xB')) * (w ^ m * w)
        = N * T * (w ^ m * w) + 2 * A * N * (xB * w ^ m) * w
          + 2 * A * N * (xB' * (w ^ m * w)) := by ring
      _ = _ := by rw [sB, sB']; ring
  rw [e1, e2] at h1
  have h2 : 2 * (N * T) * (w ^ m * w) ≤ 2 * (N * T) * ((A * #G) * w) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hG)
  have h3 : (N * T) * (w ^ m * w)
      ≤ (N * T) * (2 * A * N * #B * w + 2 * A * N' * #B') := by
    have : 2 * (N * T) * (w ^ m * w) = (N * T) * (w ^ m * w) + (N * T) * (w ^ m * w) := by ring
    rw [mul_add]
    omega
  have h4 := Nat.le_of_mul_le_mul_left h3 (Nat.mul_pos hN hTpos)
  have h5 : 4 * A * N * #B * w < w ^ m * w := Nat.mul_lt_mul_of_pos_right hB hwpos
  rw [pow_succ] at hB'
  have h6 : 2 * (2 * A * N * #B * w + 2 * A * N' * #B')
      = 4 * A * N * #B * w + 4 * A * N' * #B' := by ring
  omega

end selection

/-! ### Bicliques -/

section bicliques

open Classical

variable {V : Type*}

/-- `S` and `T` span a biclique: every vertex of `S` is adjacent to every vertex of `T`. -/
def IsBiclique (G : SimpleGraph V) (S T : Finset V) : Prop := ∀ s ∈ S, ∀ t ∈ T, G.Adj s t

/-- `G` contains no `(a, b)`-biclique. -/
def BicliqueFree (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∀ S T : Finset V, #S = a → #T = b → ¬ IsBiclique G S T

/-- The number of pairs `(S, T)` of `k`-sets that span a biclique. -/
noncomputable def bicliqueCount [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  #(univ.filter fun p : Finset V × Finset V => #p.1 = k ∧ #p.2 = k ∧ IsBiclique G p.1 p.2)

lemma BicliqueFree.comap {W : Type*} {G : SimpleGraph V} {a b : ℕ} (h : BicliqueFree G a b)
    (e : W ≃ V) : BicliqueFree (G.comap e) a b := by
  intro S T hS hT hST
  refine h (S.map e.toEmbedding) (T.map e.toEmbedding) (by rw [card_map, hS])
    (by rw [card_map, hT]) ?_
  intro s hs t ht
  obtain ⟨s', hs', rfl⟩ := mem_map.1 hs
  obtain ⟨t', ht', rfl⟩ := mem_map.1 ht
  exact hST s' hs' t' ht'

lemma bicliqueCount_comap {W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (k : ℕ)
    (e : W ≃ V) : bicliqueCount G k ≤ bicliqueCount (G.comap e) k := by
  refine card_le_card_of_injOn
    (fun p => (p.1.map e.symm.toEmbedding, p.2.map e.symm.toEmbedding)) ?_ ?_
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := (mem_filter.1 (mem_coe.1 hp)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, by simp [h1], by simp [h2], ?_⟩)
    intro s hs t ht
    obtain ⟨s', hs', rfl⟩ := mem_map.1 hs
    obtain ⟨t', ht', rfl⟩ := mem_map.1 ht
    simpa using h3 s' hs' t' ht'
  · intro p _ p' _ hpp
    have h := Prod.ext_iff.1 hpp
    exact Prod.ext (map_injective _ h.1) (map_injective _ h.2)

/-- The bipartite graph of a relation. -/
def bip {A B : Type*} (P : A → B → Prop) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl a, .inr b => P a b
    | .inr b, .inl a => P a b
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

lemma bicliqueFree_bip {A B : Type*} {P : A → B → Prop} {k : ℕ} (hk : 1 ≤ k)
    (h₁ : ∀ (S : Finset A) (T : Finset B), #S = k → #T = k + 1 → ¬ ∀ a ∈ S, ∀ b ∈ T, P a b)
    (h₂ : ∀ (S : Finset A) (T : Finset B), #S = k + 1 → #T = k → ¬ ∀ a ∈ S, ∀ b ∈ T, P a b) :
    BicliqueFree (bip P) k (k + 1) := by
  intro S T hS hT hST
  obtain ⟨t₀, ht₀⟩ : T.Nonempty := card_pos.1 (by omega)
  obtain ⟨s₀, hs₀⟩ : S.Nonempty := card_pos.1 (by omega)
  have hSc := card_toLeft_add_card_toRight (u := S)
  have hTc := card_toLeft_add_card_toRight (u := T)
  rcases t₀ with a₀ | b₀
  · -- `T` is on the `A` side
    have hSl : S.toLeft = ∅ := eq_empty_of_forall_notMem fun a ha =>
      hST _ (mem_toLeft.1 ha) _ ht₀
    have hTr : T.toRight = ∅ := eq_empty_of_forall_notMem fun b hb => by
      rcases s₀ with a | b'
      · exact hST _ hs₀ _ ht₀
      · exact hST _ hs₀ _ (mem_toRight.1 hb)
    rw [hSl, card_empty] at hSc
    rw [hTr, card_empty] at hTc
    exact h₂ T.toLeft S.toRight (by omega) (by omega)
      fun a ha b hb => hST _ (mem_toRight.1 hb) _ (mem_toLeft.1 ha)
  · have hSr : S.toRight = ∅ := eq_empty_of_forall_notMem fun b hb =>
      hST _ (mem_toRight.1 hb) _ ht₀
    have hTl : T.toLeft = ∅ := eq_empty_of_forall_notMem fun a ha => by
      rcases s₀ with a' | b
      · exact hST _ hs₀ _ (mem_toLeft.1 ha)
      · exact hST _ hs₀ _ ht₀
    rw [hSr, card_empty] at hSc
    rw [hTl, card_empty] at hTc
    exact h₁ S.toLeft T.toRight (by omega) (by omega)
      fun a ha b hb => hST _ (mem_toLeft.1 ha) _ (mem_toRight.1 hb)

end bicliques

/-! ### The main theorem -/

section main

open Classical

/-- Incidence between (padded) affine rows and points. -/
def Rel {F : Type*} [Field F] {m e : ℕ} {I : Type*} (ω : I → ARow F m e) (p : ℕ) :
    I ⊕ Fin p → (Fin m → F) → Prop
  | .inl i, v => (ω i).1 ⬝ᵥ ev (e + 1) v = (ω i).2
  | .inr _, _ => True

/-- The graph obtained from affine rows `ω`, padded with `p` vertices joined to all points. -/
def graph {F : Type*} [Field F] {m e : ℕ} {I : Type*} (ω : I → ARow F m e) (p : ℕ) :
    SimpleGraph ((I ⊕ Fin p) ⊕ (Fin m → F)) := bip (Rel ω p)

/-- An `m`-subset of a finset `S` of size at least `m`, as an embedding. -/
lemma exists_embedding {I : Type*} {S : Finset I} {m : ℕ} (h : m ≤ #S) :
    ∃ g : Fin m ↪ I, ∀ i, g i ∈ S := by
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq h
  refine ⟨(T.equivFinOfCardEq hT).symm.toEmbedding.trans (Function.Embedding.subtype _),
    fun i => hTS ((T.equivFinOfCardEq hT).symm i).2⟩

lemma graph_free {F : Type*} [Field F] [Fintype F] {m e : ℕ} {I : Type*} {ω : I → ARow F m e}
    (hk : m ≤ 2 ^ (e * m)) (hB : ∀ g : Fin m ↪ I, ω ∘ g ∉ Bad F m e)
    (hB' : ∀ g : Fin (m + 1) ↪ I, ω ∘ g ∉ Bad' F m e) :
    BicliqueFree (graph ω (2 ^ (e * m) - m)) (2 ^ (e * m)) (2 ^ (e * m) + 1) := by
  have hpad : ∀ S : Finset (I ⊕ Fin (2 ^ (e * m) - m)), #S ≤ #S.toLeft + (2 ^ (e * m) - m) :=
    fun S => by
      have h1 := card_toLeft_add_card_toRight (u := S)
      have h2 : #S.toRight ≤ 2 ^ (e * m) - m := by
        simpa using card_le_univ S.toRight
      omega
  have hsub : ∀ {t : ℕ} (g : Fin t ↪ I) (S : Finset (I ⊕ Fin (2 ^ (e * m) - m)))
      (T : Finset (Fin m → F)), (∀ i, g i ∈ S.toLeft) →
      (∀ a ∈ S, ∀ v ∈ T, Rel ω _ a v) → T ⊆ common (ω ∘ g) := by
    intro t g S T hg hP v hv
    exact mem_common.2 fun i => hP _ (mem_toLeft.1 (hg i)) v hv
  refine bicliqueFree_bip Nat.one_le_two_pow ?_ ?_
  · intro S T hS hT hP
    obtain ⟨g, hg⟩ := exists_embedding (S := S.toLeft) (m := m) (by have := hpad S; omega)
    have h1 := card_le_card (hsub g S T hg hP)
    exact hB g (mem_filter.2 ⟨mem_univ _, by omega⟩)
  · intro S T hS hT hP
    obtain ⟨g, hg⟩ := exists_embedding (S := S.toLeft) (m := m + 1) (by have := hpad S; omega)
    have h1 := card_le_card (hsub g S T hg hP)
    exact hB' g (mem_filter.2 ⟨mem_univ _, by omega⟩)

lemma hits_le_count {F : Type*} [Field F] [Fintype F] {m e : ℕ} {I : Type*} [Fintype I]
    {ω : I → ARow F m e} (hk : m ≤ 2 ^ (e * m)) :
    hits (Good F m e) ω ≤ m ^ m * bicliqueCount (graph ω (2 ^ (e * m) - m)) (2 ^ (e * m)) := by
  set p := 2 ^ (e * m) - m with hp
  set f : (Fin m ↪ I) → Finset ((I ⊕ Fin p) ⊕ (Fin m → F)) × Finset ((I ⊕ Fin p) ⊕ (Fin m → F)) :=
    fun g => ((((univ : Finset (Fin m)).map g).disjSum univ).map Function.Embedding.inl,
      (common (ω ∘ g)).map Function.Embedding.inr) with hf
  rw [hits, bicliqueCount]
  refine card_le_mul_card_image_of_maps_to (f := f) ?_ _ ?_
  · intro g hg
    have hg' := (@mem_filter _ _ (_) _ _).1 hg
    have hgood : #(common (ω ∘ g)) = 2 ^ (e * m) := (mem_filter.1 hg'.2).2
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩
    · simp only [hf, card_map, card_disjSum, card_univ, Fintype.card_fin]
      omega
    · simp only [hf, card_map, hgood]
    · intro s hs t ht
      obtain ⟨a, ha, rfl⟩ := mem_map.1 hs
      obtain ⟨v, hv, rfl⟩ := mem_map.1 ht
      rcases a with i | u
      · obtain ⟨j, -, rfl⟩ := mem_map.1 (inl_mem_disjSum.1 ha)
        exact mem_common.1 hv j
      · exact trivial
  · intro b hb
    by_cases hne : ∃ g₀, f g₀ = b
    · obtain ⟨g₀, hg₀⟩ := hne
      have hcard : #(Fintype.piFinset fun _ : Fin m => (univ : Finset (Fin m)).map g₀) = m ^ m := by
        rw [Fintype.card_piFinset, prod_const, card_map, card_univ, Fintype.card_fin]
      rw [← hcard]
      refine card_le_card_of_injOn (fun g => ⇑g) ?_ (DFunLike.coe_injective.injOn)
      intro g hg
      have hgb : f g = b := (mem_filter.1 (mem_coe.1 hg)).2
      have h1 : (univ : Finset (Fin m)).map g = (univ : Finset (Fin m)).map g₀ := by
        have h2 := congrArg Prod.fst (hgb.trans hg₀.symm)
        have h3 := map_injective _ h2
        ext i
        have h4 := Finset.ext_iff.1 h3 (Sum.inl i)
        rwa [inl_mem_disjSum, inl_mem_disjSum] at h4
      rw [mem_coe, Fintype.mem_piFinset]
      intro i
      rw [← h1]
      exact mem_map_of_mem _ (mem_univ i)
    · rw [card_eq_zero.2]
      · exact Nat.zero_le _
      · exact filter_eq_empty_iff.2 fun {g} _ hg => hne ⟨g, hg⟩

/-- The exponent in the density bound for good tuples. -/
def c₀ (m e : ℕ) : ℕ := e * m * (e * m) + e * m + (e * m + m)

section field

variable {F : Type*} [Field F] [CharP F 2] [Algebra (ZMod 2) F] [Fintype F]

omit [CharP F 2] in
lemma card_ARow {m e r : ℕ} (hfin : finrank (ZMod 2) F = r) :
    Fintype.card (ARow F m e) = 2 ^ (r * (m * (e + 1) + 1)) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    card_field, hfin, ← pow_mul, ← pow_add]
  rfl

omit [CharP F 2] in
lemma card_emb_le {m r : ℕ} (hfin : finrank (ZMod 2) F = r) (t : ℕ) :
    Fintype.card (Fin t ↪ (Fin m → F)) ≤ 2 ^ (m * r * t) := by
  rw [Fintype.card_embedding_eq, card_vec, hfin, Fintype.card_fin]
  exact (Nat.descFactorial_le_pow _ _).trans (le_of_eq (pow_mul _ _ _).symm)

omit [CharP F 2] in
lemma le_card_emb {m r : ℕ} (hfin : finrank (ZMod 2) F = r) (hm : 2 ≤ m) (hr : 2 ≤ r) :
    2 ^ ((m * r - 1) * m) ≤ Fintype.card (Fin m ↪ (Fin m → F)) := by
  rw [Fintype.card_embedding_eq, card_vec, hfin, Fintype.card_fin, pow_mul]
  refine le_trans (Nat.pow_le_pow_left ?_ m) (Nat.pow_sub_le_descFactorial _ _)
  have h0 : m * 2 ≤ m * r := Nat.mul_le_mul_left _ hr
  have h1 : 2 ^ (m * r) = 2 ^ (m * r - 1) + 2 ^ (m * r - 1) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  have h2 : m ≤ 2 ^ (m * r - 1) :=
    (show m ≤ m * r - 1 by omega).trans (Nat.lt_two_pow_self).le
  omega

lemma density_good {m e r : ℕ} (hfin : finrank (ZMod 2) F = r) (hm : 1 ≤ m) (he : 1 ≤ e)
    (hr : 1 ≤ r) (her : e ≤ r) :
    Fintype.card (ARow F m e) ^ m ≤ 2 ^ c₀ m e * #(Good F m e) := by
  have h1 := card_good (F := F) (m := m) (e := e) hm he (by rw [hfin]; exact her)
  rw [hfin] at h1
  have hmr : 1 ≤ m * r := Nat.mul_pos hm hr
  have h2 : Fintype.card (ARow F m e) ^ m
      = 2 ^ (e * m + m) * 2 ^ ((m * r - 1) * (e * m) + (m * r - 1) * m + m * r) := by
    rw [card_ARow hfin, ← pow_mul, ← pow_add]
    congr 1
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hmr
    rw [hx, Nat.add_sub_cancel_left]
    have : r * (m * (e + 1) + 1) * m = (m * r) * (m * (e + 1) + 1) := by ring
    rw [this, hx]
    ring
  rw [h2, c₀, pow_add 2 (e * m * (e * m) + e * m) (e * m + m),
    mul_comm (2 ^ (e * m * (e * m) + e * m)), mul_assoc]
  exact Nat.mul_le_mul_left _ h1

lemma density_bad {m e r : ℕ} (hfin : finrank (ZMod 2) F = r) (hm : 1 ≤ m)
    (he : e = m * (m + 1))
    (hr : c₀ m e + 3 + ((m - 1) * e + 1) * (e + 1) + e * m + m ≤ r) :
    4 * 2 ^ c₀ m e * Fintype.card (Fin m ↪ (Fin m → F)) * #(Bad F m e)
      < Fintype.card (ARow F m e) ^ m := by
  have h1 := card_bad (F := F) (m := m) (e := e) hm (by rw [hfin]; omega)
  rw [hfin] at h1
  have h2 : Fintype.card (ARow F m e) ^ m = 2 ^ (r * (m * (e + 1) + 1) * m) := by
    rw [card_ARow hfin, ← pow_mul]
  rw [← h2] at h1
  have hexp : c₀ m e + 2 + m * r * m + 1 ≤ (r - (m - 1) * e - 1) * (e + 1) := by
    obtain ⟨J, hJ⟩ : ∃ J, J = (m - 1) * e + 1 := ⟨_, rfl⟩
    rw [← hJ] at hr
    have hJr : J ≤ J * (e + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : r - (m - 1) * e - 1 + J = r := by omega
    have h4 : (r - (m - 1) * e - 1) * (e + 1) + J * (e + 1) = r * (e + 1) := by
      rw [← add_mul, h3]
    have h5 : r * (e + 1) = m * r * m + r * m + r := by rw [he]; ring
    omega
  have h7 : 4 * 2 ^ c₀ m e * Fintype.card (Fin m ↪ (Fin m → F)) * #(Bad F m e) * 2
      ≤ Fintype.card (ARow F m e) ^ m := by
    calc 4 * 2 ^ c₀ m e * Fintype.card (Fin m ↪ (Fin m → F)) * #(Bad F m e) * 2
        ≤ 4 * 2 ^ c₀ m e * 2 ^ (m * r * m) * #(Bad F m e) * 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (card_emb_le hfin m)))
      _ = #(Bad F m e) * 2 ^ (c₀ m e + 2 + m * r * m + 1) := by
          rw [pow_add, pow_add, pow_add]; ring
      _ ≤ #(Bad F m e) * 2 ^ ((r - (m - 1) * e - 1) * (e + 1)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hexp)
      _ ≤ _ := h1
  have h8 : 0 < Fintype.card (ARow F m e) ^ m := by rw [card_ARow hfin]; positivity
  omega

lemma density_bad' {m e r : ℕ} (hfin : finrank (ZMod 2) F = r) (hm : 2 ≤ m)
    (he : e = m * (m + 1)) (hr : c₀ m e + 3 ≤ r) :
    4 * 2 ^ c₀ m e * Fintype.card (Fin (m + 1) ↪ (Fin m → F)) * #(Bad' F m e)
      < Fintype.card (ARow F m e) ^ (m + 1) := by
  have h1 := card_bad' (F := F) (m := m) (e := e) hm (by rw [he]; nlinarith)
  rw [hfin] at h1
  have h2 : Fintype.card (ARow F m e) ^ (m + 1) = 2 ^ (r * (m * (e + 1) + 1) * (m + 1)) := by
    rw [card_ARow hfin, ← pow_mul]
  rw [← h2] at h1
  have hexp : c₀ m e + 2 + m * r * (m + 1) + 1 ≤ r * (e + 2) := by
    have h5 : r * (e + 2) = m * r * (m + 1) + r + r := by rw [he]; ring
    omega
  have h7 : 4 * 2 ^ c₀ m e * Fintype.card (Fin (m + 1) ↪ (Fin m → F)) * #(Bad' F m e) * 2
      ≤ Fintype.card (ARow F m e) ^ (m + 1) := by
    calc 4 * 2 ^ c₀ m e * Fintype.card (Fin (m + 1) ↪ (Fin m → F)) * #(Bad' F m e) * 2
        ≤ 4 * 2 ^ c₀ m e * 2 ^ (m * r * (m + 1)) * #(Bad' F m e) * 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (card_emb_le hfin (m + 1))))
      _ = #(Bad' F m e) * 2 ^ (c₀ m e + 2 + m * r * (m + 1) + 1) := by
          rw [pow_add, pow_add, pow_add]; ring
      _ ≤ #(Bad' F m e) * 2 ^ (r * (e + 2)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hexp)
      _ ≤ _ := h1
  have h8 : 0 < Fintype.card (ARow F m e) ^ (m + 1) := by rw [card_ARow hfin]; positivity
  omega

theorem exists_graph {m e r : ℕ} (hfin : finrank (ZMod 2) F = r) (hm : 2 ≤ m)
    (he : e = m * (m + 1))
    (hr : c₀ m e + 3 + ((m - 1) * e + 1) * (e + 1) + e * m + m ≤ r) :
    ∃ n, r ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      BicliqueFree G (2 ^ (e * m)) (2 ^ (e * m) + 1) ∧
      n ^ m ≤ 3 ^ m * (2 ^ m * (2 * 2 ^ c₀ m e * m ^ m)) * bicliqueCount G (2 ^ (e * m)) := by
  have he1 : 1 ≤ e := by rw [he]; nlinarith
  have hem : m ≤ e * m := Nat.le_mul_of_pos_left _ he1
  have hee : e ≤ e * m := Nat.le_mul_of_pos_right _ (by omega)
  have hkm : m ≤ 2 ^ (e * m) := hem.trans (Nat.lt_two_pow_self).le
  have hmr : 1 ≤ m * r := Nat.mul_pos (by omega) (by omega)
  have hNge := le_card_emb (F := F) hfin hm (by omega)
  have hNpos : 0 < Fintype.card (Fin m ↪ (Fin m → F)) := lt_of_lt_of_le (by positivity) hNge
  obtain ⟨ω, h1, h2, h3⟩ := exists_selection hNpos (Good F m e) (Bad F m e) (Bad' F m e)
    (2 ^ c₀ m e) (density_good hfin (by omega) he1 (by omega) (by omega))
    (density_bad hfin (by omega) he hr) (density_bad' hfin hm he (by omega))
  obtain ⟨p, hp⟩ : ∃ p, p = 2 ^ (e * m) - m := ⟨_, rfl⟩
  have hfree := graph_free hkm h1 h2
  have hhits := hits_le_count (ω := ω) hkm
  rw [← hp] at hfree hhits
  have hvec : Fintype.card (Fin m → F) = 2 ^ (m * r) := by rw [card_vec, hfin]
  have hncard : Fintype.card (((Fin m → F) ⊕ Fin p) ⊕ (Fin m → F))
      = 2 ^ (m * r) + p + 2 ^ (m * r) := by
    rw [Fintype.card_sum, Fintype.card_sum, hvec, Fintype.card_fin]
  have hpow : r ≤ 2 ^ (m * r) :=
    (Nat.le_mul_of_pos_left r (by omega)).trans (Nat.lt_two_pow_self).le
  have φ := Fintype.equivFin (((Fin m → F) ⊕ Fin p) ⊕ (Fin m → F))
  refine ⟨Fintype.card (((Fin m → F) ⊕ Fin p) ⊕ (Fin m → F)), by omega,
    (graph ω p).comap φ.symm, hfree.comap φ.symm, ?_⟩
  have hcount := bicliqueCount_comap (graph ω p) (2 ^ (e * m)) φ.symm
  generalize bicliqueCount ((graph ω p).comap φ.symm) (2 ^ (e * m)) = b at *
  rw [hncard]
  have hp2 : p ≤ 2 ^ (m * r) := by
    have h4 : 2 ^ (e * m) ≤ 2 ^ (m * r) := by
      refine Nat.pow_le_pow_right two_pos ?_
      rw [mul_comm e m]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hn3 : 2 ^ (m * r) + p + 2 ^ (m * r) ≤ 3 * 2 ^ (m * r) := by omega
  have hpow2 : (2 ^ (m * r)) ^ m = 2 ^ m * 2 ^ ((m * r - 1) * m) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hmr
    rw [hx, Nat.add_sub_cancel_left]; ring
  calc (2 ^ (m * r) + p + 2 ^ (m * r)) ^ m ≤ (3 * 2 ^ (m * r)) ^ m := Nat.pow_le_pow_left hn3 m
    _ = 3 ^ m * (2 ^ m * 2 ^ ((m * r - 1) * m)) := by rw [mul_pow, hpow2]
    _ ≤ 3 ^ m * (2 ^ m * (2 * 2 ^ c₀ m e * (m ^ m * b))) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        refine hNge.trans (h3.trans (Nat.mul_le_mul_left _ (hhits.trans ?_)))
        exact Nat.mul_le_mul_left _ hcount
    _ = _ := by ring

end field

/-- **Main theorem.** For every `m ≥ 2` there are `k ≥ 1` and `c` such that, for infinitely many `n`,
some graph on `n` vertices contains no `(k, k+1)`-biclique and satisfies
`n ^ m ≤ c * (number of (k, k)-bicliques)`. One can take `k = 2 ^ (m² (m+1))`. -/
theorem many_bicliques (m : ℕ) (hm : 2 ≤ m) : ∃ c : ℕ, ∀ n₀ : ℕ, ∃ n, n₀ ≤ n ∧
    ∃ G : SimpleGraph (Fin n),
      BicliqueFree G (2 ^ (m * (m + 1) * m)) (2 ^ (m * (m + 1) * m) + 1) ∧
      n ^ m ≤ c * bicliqueCount G (2 ^ (m * (m + 1) * m)) := by
  obtain ⟨e, he⟩ : ∃ e, e = m * (m + 1) := ⟨_, rfl⟩
  rw [← he]
  refine ⟨3 ^ m * (2 ^ m * (2 * 2 ^ c₀ m e * m ^ m)), fun n₀ => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = n₀ + (c₀ m e + 3 + ((m - 1) * e + 1) * (e + 1) + e * m + m) := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := by omega
  let : Fintype (GaloisField 2 r) := Fintype.ofFinite _
  obtain ⟨n, hn, G, hG⟩ := exists_graph (F := GaloisField 2 r) (GaloisField.finrank 2 hr0) hm he
    (by omega)
  exact ⟨n, by omega, G, hG⟩

/-- **Marx's question, answered in the negative.** There are no function `f` and constant `C` such
that every graph on `n` vertices without a `(k, k+1)`-biclique has at most `f k * n ^ C`
bicliques of type `(k, k)`, for all `k ≥ 1` and all `n`. -/
theorem no_fpt_bound : ¬ ∃ (f : ℕ → ℕ) (C : ℕ), ∀ k, 1 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    BicliqueFree G k (k + 1) → bicliqueCount G k ≤ f k * n ^ C := by
  rintro ⟨f, C, h⟩
  obtain ⟨c, hc⟩ := many_bicliques (C + 2) (by omega)
  obtain ⟨n, hn, G, hG, hcount⟩ := hc (c * f (2 ^ ((C + 2) * (C + 2 + 1) * (C + 2))) + 1)
  have h1 := h _ Nat.one_le_two_pow n G hG
  generalize f (2 ^ ((C + 2) * (C + 2 + 1) * (C + 2))) = D at *
  have hn1 : 1 ≤ n := by omega
  have h2 : n ^ (C + 2) ≤ c * (D * n ^ C) := hcount.trans (Nat.mul_le_mul_left _ h1)
  have h3 : n ^ C * (n * n) ≤ n ^ C * (c * D) := by
    calc n ^ C * (n * n) = n ^ (C + 2) := by ring
      _ ≤ c * (D * n ^ C) := h2
      _ = _ := by ring
  have h4 := Nat.le_of_mul_le_mul_left h3 (pow_pos hn1 C)
  nlinarith

/-- For comparison, the trivial upper bound: in a graph without a `(k, k+1)`-biclique, `S` determines
`T`, so there are at most `n choose k` pairs. -/
theorem bicliqueCount_le_choose {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hG : BicliqueFree G k (k + 1)) : bicliqueCount G k ≤ n.choose k := by
  have h : #((univ : Finset (Fin n)).powersetCard k) = n.choose k := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← h]
  refine card_le_card_of_injOn (fun p => p.1) ?_ ?_
  · intro p hp
    exact mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 (mem_coe.1 hp)).2.1⟩)
  · rintro ⟨S, T⟩ hp ⟨S', T'⟩ hp' (hSS : S = S')
    subst hSS
    obtain ⟨hS, hT, hb⟩ := (mem_filter.1 (mem_coe.1 hp)).2
    obtain ⟨-, hT', hb'⟩ := (mem_filter.1 (mem_coe.1 hp')).2
    simp only at hS hT hT' hb hb'
    by_contra hne
    have hTT : T ≠ T' := fun h => hne (by rw [h])
    have hlt : k + 1 ≤ #(T ∪ T') := by
      have h1 : T ⊂ T ∪ T' := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun h => hTT ?_⟩
        have h2 : T' ⊆ T := by rw [h]; exact subset_union_right
        exact (eq_of_subset_of_card_le h2 (by rw [hT, hT'])).symm
      have := card_lt_card h1
      omega
    obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq hlt
    refine hG S U hS hUc fun s hs t ht => ?_
    rcases mem_union.1 (hU ht) with h | h
    · exact hb s hs t h
    · exact hb' s hs t h

/-- Sanity check of the definitions: the 4-cycle has no `(2, 3)`-biclique, and it has exactly two pairs
`(S, T)` spanning a `(2, 2)`-biclique (one biclique, with its two orders). -/
example : BicliqueFree (bip fun _ _ : Fin 2 => True) 2 3 ∧
    2 ≤ bicliqueCount (bip fun _ _ : Fin 2 => True) 2 := by
  constructor
  · refine bicliqueFree_bip (by omega) ?_ ?_
    · intro S T _ hT
      have := card_le_univ T
      rw [Fintype.card_fin] at this
      omega
    · intro S T hS _
      have := card_le_univ S
      rw [Fintype.card_fin] at this
      omega
  · have hne : ((univ : Finset (Fin 2)).map Function.Embedding.inl
        : Finset (Fin 2 ⊕ Fin 2)) ≠ univ.map Function.Embedding.inr := by decide
    have h2 := card_pair (show
      (((univ : Finset (Fin 2)).map Function.Embedding.inl
        : Finset (Fin 2 ⊕ Fin 2)), (univ : Finset (Fin 2)).map Function.Embedding.inr) ≠
      ((univ : Finset (Fin 2)).map Function.Embedding.inr,
        (univ : Finset (Fin 2)).map Function.Embedding.inl) from
      fun h => hne (Prod.ext_iff.1 h).1)
    refine h2.ge.trans (card_le_card fun p hp => ?_)
    rw [mem_insert, mem_singleton] at hp
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases hp with rfl | rfl
    · refine ⟨by simp, by simp, fun s hs t ht => ?_⟩
      obtain ⟨a, -, rfl⟩ := mem_map.1 hs
      obtain ⟨b, -, rfl⟩ := mem_map.1 ht
      trivial
    · refine ⟨by simp, by simp, fun s hs t ht => ?_⟩
      obtain ⟨a, -, rfl⟩ := mem_map.1 hs
      obtain ⟨b, -, rfl⟩ := mem_map.1 ht
      trivial

end main
end MarxBiclique

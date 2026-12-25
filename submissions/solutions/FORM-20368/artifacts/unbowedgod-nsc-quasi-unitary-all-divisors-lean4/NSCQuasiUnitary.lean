import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic

/-!
# NSC quasi-unitary matrices of size `M + 1` for every divisor `M` of `q ^ 2 - 1`

Source entry: M. Cao, K. Zhou, *An Open Problem on NSC Quasi-Unitary Matrices and Its Application to
Quantum Codes*, IEEE Trans. Inf. Theory 72 (2026), 3885-3898, doi:10.1109/TIT.2026.3681560.

The open problem (Problem 5.1 of M. Cao, arXiv:2012.15691; also Problem 3.7 of arXiv:2405.06292, quoting
Question 14 of Cao, Wang, Cui, IEEE Commun. Lett. 24 (2020)):

> (a) Suppose `q ≠ 2, 3`.  For `k = q`, do `k × k` NSC quasi-unitary matrices exist over `F_{q^2}`?
> (b) Suppose `q ≠ 2`.  For `q + 2 ≤ k ≤ q ^ 2`, do `k × k` NSC quasi-unitary matrices exist over `F_{q^2}`?

The abstract of the source proves existence for `s = 2 m + 1` whenever `2 m ∣ q ^ 2 - 1`.  If `q` is
even then `q ^ 2 - 1` is odd, so that theorem says nothing in characteristic two
(`source_hypothesis_empty_of_even`).

Results of this file, for every field with `q ^ 2` elements:

* `problem_5_1_a`: a complete affirmative answer to part (a);
* `problem_5_1_b_endpoints`: part (b) at both ends of its range, `k = q + 2` and `k = q ^ 2`;
* `hasNSCQU_succ`: size `M + 1` for **every** divisor `M` of `q ^ 2 - 1` and every prime power `q > 2`;
* `hasNSCQU_odd`: size `M` for every odd divisor `M`;
* `hasNSCQU_geom`: size `M` for every divisor `M` that is not a multiple of `q - 1`;
* `hasNSCQU_q`, `hasNSCQU_q_add_two`, `hasNSCQU_q_sq`: the sizes `q`, `q + 2`, `q ^ 2` of the question,
  for every prime power `q ≠ 2`; `hasNSCQU_q_sq_sub_one`: size `q ^ 2 - 1` for every even `q`.

Method.  By Gram-Schmidt on the Vandermonde flag (`core`) it suffices to find distinct points
`x_k ∈ F_{q^2}` and weights `w_k ∈ F_q^*` such that `⟨f, g⟩ = ∑ w_k f(x_k) g(x_k)^q` is nondegenerate on
polynomials of degree `< t` for all `t ≤ s`.  The points are the group `μ_M` (and `0`).
* `M` odd: Gaussian weights `η ^ (-k (k+1) / 2)`.  The Gram matrix splits into blocks that are
  diagonally equivalent to Vandermonde matrices; the weight at `0` has to avoid `n` explicit values,
  and when `n = q - 1` (only for even `q`) two of them coincide, so a good weight exists.
* `M` even (`q` odd): weights `+1` on the first half of the group and `-1` on the second half; the
  moments are `4 / (1 - ω^e)` for odd `e` and `0` for even `e`, so the blocks are Cauchy matrices.
* `q - 1 ∤ M`: geometric weights `ρ ^ k`; the Gram matrix is a Cauchy matrix.

Part (b) for general `k` between `q + 2` and `q ^ 2` is not settled here.
-/

open Finset Polynomial

namespace NSCQuasiUnitary

/-- `A` is non-singular by columns. -/
def IsNSC {K : Type*} [Field K] {N : ℕ} (A : Matrix (Fin N) (Fin N) K) : Prop :=
  ∀ (t : ℕ) (ht : t ≤ N) (c : Fin t → Fin N), StrictMono c →
    (A.submatrix (Fin.castLE ht) c).det ≠ 0

/-- `A A^†` is diagonal with all diagonal entries in `F_q^*`. -/
def IsQuasiUnitary {K : Type*} [Field K] (q : ℕ) {N : ℕ} (A : Matrix (Fin N) (Fin N) K) : Prop :=
  ∃ D : Fin N → K, (∀ i, D i ≠ 0 ∧ D i ^ q = D i) ∧
    A * (A.map (fun y => y ^ q)).transpose = Matrix.diagonal D

/-- For every field with `q ^ 2` elements there is an `N × N` NSC quasi-unitary matrix. -/
def HasNSCQU (q N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = q ^ 2 →
    ∃ A : Matrix (Fin N) (Fin N) K, IsNSC A ∧ IsQuasiUnitary q A

section core
variable {K : Type*} [Field K]

/-- The Hermitian form on polynomials. -/
noncomputable def form {N : ℕ} (σ : K →+* K) (x w : Fin N → K) (f g : K[X]) : K :=
  ∑ k, w k * f.eval (x k) * σ (g.eval (x k))

lemma form_expand {N : ℕ} (σ : K →+* K) (x w : Fin N → K) (f g : K[X]) :
    form σ x w f g = ∑ i ∈ range (g.natDegree + 1), σ (g.coeff i) * form σ x w f (X ^ i) := by
  unfold form
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_eq_sum_range (p := g), map_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [map_mul, eval_pow, eval_X, map_pow]
  ring

lemma exists_orth {N : ℕ} (σ : K →+* K) (x w : Fin N → K)
    (H : ∀ f : K[X], f ≠ 0 → f.natDegree < N → ∃ i ≤ f.natDegree, form σ x w f (X ^ i) ≠ 0)
    (t : ℕ) (ht : t < N) :
    ∃ p : K[X], p.Monic ∧ p.natDegree = t ∧ ∀ i < t, form σ x w p (X ^ i) = 0 := by
  classical
  let S : Matrix (Fin t) (Fin t) K := fun j i => form σ x w (X ^ (j : ℕ)) (X ^ (i : ℕ))
  let P : (Fin t → K) → K[X] := fun c => ∑ j : Fin t, C (c j) * X ^ (j : ℕ)
  have hP : ∀ c i, form σ x w (P c) (X ^ i) = ∑ j : Fin t, c j * form σ x w (X ^ (j : ℕ)) (X ^ i) := by
    intro c i
    simp only [form, P, mul_sum, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have hinj : Function.Injective (Matrix.vecMulLinear S) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    by_contra hne
    have hPne : P c ≠ 0 := by
      intro h0
      apply hne
      funext j
      have h1 : (P c).coeff j = c j := by
        simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          have : (j : ℕ) ≠ b := fun h => hb (Fin.ext h.symm)
          rw [ite_eq_right this, mul_zero]
        · simp
      rw [← h1, h0]; simp
    have hdeg : (P c).natDegree < t := by
      rw [natDegree_lt_iff_degree_lt hPne]
      exact degree_sum_fin_lt c
    obtain ⟨i, hi, hni⟩ := H (P c) hPne (hdeg.trans ht)
    apply hni
    have hit : i < t := lt_of_le_of_lt hi hdeg
    have := congrFun hc ⟨i, hit⟩
    rw [hP]
    exact this
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨c, hc⟩ := hsurj (fun i => - form σ x w (X ^ t) (X ^ (i : ℕ)))
  refine ⟨X ^ t + P c, monic_X_pow_add (degree_sum_fin_lt c), ?_, ?_⟩
  · rw [add_comm]
    refine (natDegree_add_eq_right_of_degree_lt ?_).trans (natDegree_X_pow t)
    rw [degree_X_pow]
    exact degree_sum_fin_lt c
  · intro i hi
    have h2 := congrFun hc ⟨i, hi⟩
    have h3 : form σ x w (P c) (X ^ i) = - form σ x w (X ^ t) (X ^ i) := by
      rw [hP]
      exact h2
    have h4 : form σ x w (X ^ t + P c) (X ^ i)
        = form σ x w (X ^ t) (X ^ i) + form σ x w (P c) (X ^ i) := by
      simp only [form, eval_add, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => by ring
    rw [h4, h3]; ring

/-- Gram–Schmidt on the Vandermonde flag: if the weighted Hermitian form is nondegenerate on
polynomials of degree `< t` for all `t ≤ N`, there is an NSC quasi-unitary matrix. -/
theorem core {N q : ℕ} (σ : K →+* K) (hσ : ∀ y, σ y = y ^ q) (hinv : ∀ y, σ (σ y) = y)
    (x v : Fin N → K) (hx : Function.Injective x) (hv : ∀ k, v k ≠ 0)
    (H : ∀ f : K[X], f ≠ 0 → f.natDegree < N →
      ∃ i ≤ f.natDegree, form σ x (fun k => v k * σ (v k)) f (X ^ i) ≠ 0) :
    ∃ A : Matrix (Fin N) (Fin N) K, IsNSC A ∧ IsQuasiUnitary q A := by
  classical
  set w : Fin N → K := fun k => v k * σ (v k) with hw
  have hex := fun t : Fin N => exists_orth σ x w H t t.2
  choose p hpm hpd hp0 using hex
  have hsym : ∀ f g, form σ x w f g = σ (form σ x w g f) := by
    intro f g
    simp only [form, map_sum, map_mul, hinv, hw]
    refine sum_congr rfl fun k _ => by ring
  have hlt : ∀ t s : Fin N, s < t → form σ x w (p t) (p s) = 0 := by
    intro t s hst
    rw [form_expand]
    refine sum_eq_zero fun i hi => ?_
    rw [hp0 t i, mul_zero]
    rw [mem_range, hpd] at hi
    have : (s : ℕ) < t := hst
    omega
  have hdiag : ∀ t : Fin N, form σ x w (p t) (p t) = form σ x w (p t) (X ^ (t : ℕ)) := by
    intro t
    rw [form_expand, hpd, sum_range_succ, sum_eq_zero, zero_add]
    · have : (p t).coeff t = 1 := by
        have := hpm t
        rw [Monic, leadingCoeff, hpd] at this
        exact this
      rw [this, map_one, one_mul]
    · intro i hi
      rw [hp0 t i (mem_range.1 hi), mul_zero]
  have hne : ∀ t : Fin N, form σ x w (p t) (p t) ≠ 0 := by
    intro t
    rw [hdiag]
    obtain ⟨i, hi, hni⟩ := H (p t) (hpm t).ne_zero (by rw [hpd]; exact t.2)
    rw [hpd] at hi
    rcases hi.lt_or_eq with h | h
    · exact absurd (hp0 t i h) hni
    · rwa [h] at hni
  refine ⟨Matrix.of fun t k => v k * (p t).eval (x k), ?_, ?_⟩
  · intro t ht c hc
    have h1 : (Matrix.of fun t k => v k * (p t).eval (x k)).submatrix (Fin.castLE ht) c
        = Matrix.of fun i j => v (c j) *
          (Matrix.of fun (i j : Fin t) => (p (Fin.castLE ht i)).eval (x (c j))) i j := by
      ext i j; rfl
    rw [h1, Matrix.det_mul_row]
    refine mul_ne_zero (prod_ne_zero_iff.2 fun j _ => hv _) ?_
    have h2 := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun j : Fin t => x (c j))
      (fun i : Fin t => p (Fin.castLE ht i)) (fun i => by rw [hpd]; rfl) (fun i => hpm _)
    have h3 : (Matrix.of fun (i j : Fin t) => (p (Fin.castLE ht i)).eval (x (c j)))
        = (Matrix.of fun (i j : Fin t) => (p (Fin.castLE ht j)).eval (x (c i))).transpose := by
      ext i j; rfl
    rw [h3, Matrix.det_transpose, ← h2]
    exact Matrix.det_vandermonde_ne_zero_iff.2 (hx.comp hc.injective)
  · refine ⟨fun t => form σ x w (p t) (p t), fun t => ⟨hne t, ?_⟩, ?_⟩
    · rw [← hσ, ← hsym]
    · ext t s
      have h1 : ((Matrix.of fun t k => v k * (p t).eval (x k)) *
          ((Matrix.of fun t k => v k * (p t).eval (x k)).map (fun y => y ^ q)).transpose) t s
          = form σ x w (p t) (p s) := by
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply,
          form, hw]
        refine sum_congr rfl fun k _ => ?_
        rw [← hσ, map_mul]; ring
      rw [h1, Matrix.diagonal_apply]
      split_ifs with h
      · rw [h]
      · rcases lt_or_gt_of_ne h with h' | h'
        · rw [hsym, hlt s t h', map_zero]
        · exact hlt t s h'

end core

section sums
variable {K : Type*} [Field K]

/-- triangular numbers -/
def tri (k : ℕ) : ℕ := ∑ i ∈ range k, i

lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + k := by
  simp [tri, sum_range_succ]

lemma tri_add (a b : ℕ) : tri (a + b) = tri a + tri b + a * b := by
  induction b with
  | zero => simp [tri]
  | succ b ih => rw [← add_assoc, tri_succ, ih, tri_succ]; ring

lemma tri_odd (r : ℕ) : tri (2 * r + 1) = (2 * r + 1) * r := by
  induction r with
  | zero => simp [tri]
  | succ r ih =>
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by ring, tri_succ, tri_succ, ih]; ring

lemma sum_shift_one {M : ℕ} (F : ℕ → K) (h : ∀ k, F (k + M) = F k) :
    ∑ k ∈ range M, F (k + 1) = ∑ k ∈ range M, F k := by
  have h1 := sum_range_succ F M
  have h2 := sum_range_succ' F M
  have h3 : F M = F 0 := by simpa using h 0
  rw [h1, h3] at h2
  exact (add_right_cancel h2).symm

lemma sum_shift {M : ℕ} (F : ℕ → K) (h : ∀ k, F (k + M) = F k) (s : ℕ) :
    ∑ k ∈ range M, F (k + s) = ∑ k ∈ range M, F k := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih, ← sum_shift_one (fun k => F (k + s)) (fun k => by rw [show k + M + s = (k + s) + M by ring, h])]
    refine sum_congr rfl fun k _ => by ring_nf

lemma sum_residue {d a n L : ℕ} (hd : 0 < d) (g : ℕ → K)
    (h : ∀ j < n, j % d ≠ a → g j = 0) 
    (hL : ∀ v, a + d * v < n ↔ v < L) :
    ∑ j ∈ range n, g j = ∑ v ∈ range L, g (a + d * v) := by
  classical
  have hinj : Function.Injective fun v : ℕ => a + d * v := by
    intro v w hvw
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hvw)
  rw [← sum_image (f := g) (s := range L) (g := fun v => a + d * v) (fun v _ w _ hvw => hinj hvw)]
  symm
  refine sum_subset ?_ ?_
  · intro j hj
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
    exact mem_range.2 ((hL v).2 (mem_range.1 hv))
  · intro j hj hnj
    refine h j (mem_range.1 hj) fun hja => hnj ?_
    refine mem_image.2 ⟨j / d, ?_, ?_⟩
    · rw [mem_range, ← hL, ← hja, Nat.mod_add_div]
      exact mem_range.1 hj
    · rw [← hja, Nat.mod_add_div]

/-- Nonvanishing of Cauchy determinants, in kernel form. -/
lemma cauchy_kernel (m : ℕ) (c α β : ℕ → K)
    (hα : ∀ u < m, ∀ v < m, α u = α v → u = v) (hβ : ∀ u < m, ∀ v < m, β u = β v → u = v)
    (hα0 : ∀ v < m, α v ≠ 0) (hne : ∀ u < m, ∀ v < m, 1 - α v * β u ≠ 0)
    (h : ∀ u < m, ∑ v ∈ range m, c v / (1 - α v * β u) = 0) :
    ∀ v < m, c v = 0 := by
  classical
  let P : K[X] := ∑ v ∈ range m, C (c v) * ∏ l ∈ (range m).erase v, (1 - C (α l) * X)
  have hlin : ∀ l, (1 - C (α l) * X : K[X]).natDegree ≤ 1 := by
    intro l
    refine (natDegree_sub_le _ _).trans ?_
    simp only [natDegree_one, zero_le, sup_of_le_right]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hPdeg : P.degree < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [P]
    · have : P.natDegree ≤ m - 1 := by
        refine natDegree_sum_le_of_forall_le _ _ fun v hv => ?_
        refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
        refine (sum_le_card_nsmul _ _ 1 fun l _ => hlin l).trans ?_
        rw [card_erase_of_mem hv, card_range]; simp
      refine lt_of_le_of_lt degree_le_natDegree ?_
      exact_mod_cast (by omega : P.natDegree < m)
  have hP0 : P = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero (s := range m) (v := β) ?_ (by simpa using hPdeg) ?_
    · intro u hu v hv huv
      exact hβ u (by simpa using hu) v (by simpa using hv) huv
    · intro u hu
      have hu' := mem_range.1 hu
      have : P.eval (β u) = (∏ l ∈ range m, (1 - α l * β u)) *
          ∑ v ∈ range m, c v / (1 - α v * β u) := by
        simp only [P, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X,
          mul_sum]
        refine sum_congr rfl fun v hv => ?_
        rw [← mul_prod_erase (range m) (fun l => 1 - α l * β u) hv]
        have key : ∀ a R b : K, a ≠ 0 → b * R = a * R * (b / a) := by
          intro a R b ha
          field_simp
        exact key _ _ _ (hne u hu' v (mem_range.1 hv))
      rw [this, h u hu', mul_zero]
  intro v hv
  have h1 : P.eval (α v)⁻¹ = c v * ∏ l ∈ (range m).erase v, (1 - α l * (α v)⁻¹) := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X]
    rw [sum_eq_single v]
    · intro b _ hbv
      rw [prod_eq_zero (i := v), mul_zero]
      · exact mem_erase.2 ⟨fun h => hbv h.symm, mem_range.2 hv⟩
      · rw [mul_inv_cancel₀ (hα0 v hv), sub_self]
    · intro hn; exact absurd (mem_range.2 hv) hn
  rw [hP0, eval_zero] at h1
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · exact h2
  · obtain ⟨l, hl, hl0⟩ := prod_eq_zero_iff.1 h2
    obtain ⟨hlv, hlm⟩ := mem_erase.1 hl
    exfalso
    apply hlv
    apply hα l (mem_range.1 hlm) v hv
    have h3 : α l * (α v)⁻¹ = 1 := (sub_eq_zero.1 hl0).symm
    have := hα0 v hv
    field_simp at h3
    exact h3

/-- the moment sums of a weight sequence on the powers of `ω` -/
noncomputable def S (M : ℕ) (w : ℕ → K) (ω : K) (e : ℕ) : K := ∑ k ∈ range M, w k * ω ^ (k * e)

end sums

/-! ### Gaussian weights -/
section gauss
variable {K : Type*} [Field K] {M d n : ℕ} {ω : K}

/-- the Gaussian weight -/
noncomputable def gw (ω : K) (d : ℕ) (k : ℕ) : K := ((ω ^ d)⁻¹) ^ tri (k + 1)

lemma gw_ne (hω : IsPrimitiveRoot ω M) (hM : 0 < M) (k : ℕ) : gw ω d k ≠ 0 :=
  pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ (hω.ne_zero hM.ne')))

lemma gw_periodic {s : ℕ} (hs : ((ω ^ d)⁻¹) ^ s = 1) (hodd : Odd s) (k : ℕ) :
    gw ω d (k + s) = gw ω d k := by
  obtain ⟨r, rfl⟩ := hodd
  unfold gw
  rw [show k + (2 * r + 1) + 1 = (k + 1) + (2 * r + 1) by ring, tri_add, tri_odd, pow_add, pow_add,
    mul_comm (k + 1), pow_mul _ (2 * r + 1) r, pow_mul _ (2 * r + 1) (k + 1), hs]
  simp

lemma S_shift (hω : IsPrimitiveRoot ω M) (hM : 0 < M) (hodd : Odd M) (e : ℕ) :
    S M (gw ω d) ω (e + d) = ω ^ e * S M (gw ω d) ω e := by
  have hω0 : ω ≠ 0 := hω.ne_zero hM.ne'
  have hper : ∀ k, gw ω d (k + M) * ω ^ ((k + M) * (e + d)) = gw ω d k * ω ^ (k * (e + d)) := by
    intro k
    rw [gw_periodic (by rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, inv_one])
      hodd, add_mul, pow_add, pow_mul ω M, hω.pow_eq_one, one_pow, mul_one]
  unfold S
  rw [← sum_shift_one (fun k => gw ω d k * ω ^ (k * (e + d))) hper, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h1 : gw ω d (k + 1) * (ω ^ d) ^ (k + 1) = gw ω d k := by
    unfold gw
    rw [tri_succ (k + 1), pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ hω0),
      one_pow, mul_one]
  rw [← h1, show (k + 1) * (e + d) = d * (k + 1) + (e + k * e) by ring, pow_add, pow_add, pow_mul]
  ring

lemma S_mul (hω : IsPrimitiveRoot ω M) (hM : 0 < M) (hodd : Odd M) (l : ℕ) :
    S M (gw ω d) ω (d * l) = (ω ^ d) ^ tri l * S M (gw ω d) ω 0 := by
  induction l with
  | zero => simp [tri]
  | succ l ih =>
    rw [mul_add, mul_one, S_shift hω hM hodd, ih, tri_succ, pow_add, ← pow_mul ω d l]
    ring

lemma S_eq_zero (hω : IsPrimitiveRoot ω M) (hM : M = d * n) (hM0 : 0 < M) (hodd : Odd M) {e : ℕ}
    (he : ¬ d ∣ e) : S M (gw ω d) ω e = 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hM; omega)
  have hnodd : Odd n := by
    rw [hM] at hodd; exact (Nat.odd_mul.1 hodd).2
  have hper : ∀ k, gw ω d (k + M) * ω ^ ((k + M) * e) = gw ω d k * ω ^ (k * e) := by
    intro k
    rw [gw_periodic (by rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, inv_one])
      hodd, add_mul, pow_add, pow_mul ω M, hω.pow_eq_one, one_pow, mul_one]
  have h1 := sum_shift (fun k => gw ω d k * ω ^ (k * e)) hper n
  have h2 : ∑ k ∈ range M, gw ω d (k + n) * ω ^ ((k + n) * e) = ω ^ (n * e) * S M (gw ω d) ω e := by
    unfold S
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [gw_periodic (by rw [inv_pow, ← pow_mul, ← hM, hω.pow_eq_one, inv_one]) hnodd, add_mul,
      pow_add]
    ring
  have h3 : ω ^ (n * e) * S M (gw ω d) ω e = S M (gw ω d) ω e := by rw [← h2]; exact h1
  have h4 : ω ^ (n * e) ≠ 1 := by
    intro h
    have := hω.dvd_of_pow_eq_one _ h
    rw [hM, mul_comm d n] at this
    exact he (Nat.dvd_of_mul_dvd_mul_left hn this)
  have h5 : (ω ^ (n * e) - 1) * S M (gw ω d) ω e = 0 := by rw [sub_mul, h3, one_mul, sub_self]
  rcases mul_eq_zero.1 h5 with h | h
  · exact absurd (sub_eq_zero.1 h) h4
  · exact h

lemma S_zero_ne (hω : IsPrimitiveRoot ω M) (hM : M = d * n) (hM0 : 0 < M) (hodd : Odd M) :
    S M (gw ω d) ω 0 ≠ 0 := by
  intro h0
  have hall : ∀ e, S M (gw ω d) ω e = 0 := by
    intro e
    by_cases he : d ∣ e
    · obtain ⟨l, rfl⟩ := he
      rw [S_mul hω hM0 hodd, h0, mul_zero]
    · exact S_eq_zero hω hM hM0 hodd he
  have h1 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (n := M)
    (f := fun k : Fin M => ω ^ (k : ℕ)) (v := fun k : Fin M => gw ω d k)
    (fun a b hab => Fin.ext (hω.pow_inj a.2 b.2 hab)) (fun i => by
      have := hall i
      unfold S at this
      rw [← Fin.sum_univ_eq_sum_range (fun k => gw ω d k * ω ^ (k * (i : ℕ)))] at this
      simpa [pow_mul] using this)
  exact gw_ne hω hM0 0 (congrFun h1 ⟨0, hM0⟩)

end gauss

/-! ### Finite field preliminaries -/
section ff
variable {K : Type*} [Field K] [Fintype K] {q : ℕ}

lemma exists_sigma (hq : IsPrimePow q) (hK : Fintype.card K = q ^ 2) :
    ∃ σ : K →+* K, (∀ y, σ y = y ^ q) ∧ ∀ y, σ (σ y) = y := by
  obtain ⟨p, h, hp, _, rfl⟩ := hq
  have hp' : Fact p.Prime := ⟨hp.nat_prime⟩
  have : CharP K p := charP_of_card_eq_prime_pow (f := h * 2) (by rw [hK, pow_mul])
  refine ⟨iterateFrobenius K p h, fun y => iterateFrobenius_def p h y, fun y => ?_⟩
  rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← sq, ← hK, FiniteField.pow_card]

lemma cast_q (hK : Fintype.card K = q ^ 2) : (q : K) = 0 := by
  have h1 : ((q : K)) ^ 2 = 0 := by
    have := FiniteField.cast_card_eq_zero K
    rw [hK] at this; exact_mod_cast this
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h1

lemma exists_root (hK : Fintype.card K = q ^ 2) :
    ∃ γ : K, IsPrimitiveRoot γ (q ^ 2 - 1) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨(g : K), ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff]
  have h1 : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hK]
  rw [← h1]
  exact IsPrimitiveRoot.orderOf g

lemma exists_root_dvd (hK : Fintype.card K = q ^ 2) (hq2 : 2 ≤ q) {M : ℕ} (hM : M ∣ q ^ 2 - 1) :
    ∃ ω : K, IsPrimitiveRoot ω M := by
  obtain ⟨γ, hγ⟩ := exists_root hK
  obtain ⟨c, hc⟩ := hM
  have hpos : 0 < q ^ 2 - 1 := by
    have : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq2 2
    omega
  exact ⟨γ ^ c, hγ.pow hpos (by rw [hc, mul_comm])⟩

lemma sq_sub (q : ℕ) (hq2 : 2 ≤ q) : q ^ 2 - 1 = (q + 1) * (q - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq2
  have : 2 + r - 1 = r + 1 := by omega
  rw [this]
  have h : (2 + r) ^ 2 = (2 + r + 1) * (r + 1) + 1 := by ring
  omega

lemma exists_norm (hK : Fintype.card K = q ^ 2) (hq2 : 2 ≤ q) {σ : K →+* K}
    (hσ : ∀ y, σ y = y ^ q) {w : K} (hw : w ^ (q - 1) = 1) : ∃ v : K, v ≠ 0 ∧ v * σ v = w := by
  obtain ⟨γ, hγ⟩ := exists_root hK
  have hpos : 0 < q ^ 2 - 1 := by
    have : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq2 2
    omega
  have : NeZero (q ^ 2 - 1) := ⟨hpos.ne'⟩
  have hw1 : w ^ (q ^ 2 - 1) = 1 := by rw [sq_sub q hq2, mul_comm, pow_mul, hw, one_pow]
  obtain ⟨e, _, rfl⟩ := hγ.eq_pow_of_pow_eq_one hw1
  rw [← pow_mul] at hw
  have hd := hγ.dvd_of_pow_eq_one _ hw
  rw [sq_sub q hq2] at hd
  obtain ⟨r, hr⟩ := Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < q - 1) hd
  refine ⟨γ ^ r, pow_ne_zero _ (hγ.ne_zero hpos.ne'), ?_⟩
  rw [hσ, ← pow_mul, ← pow_add, hr]
  congr 1; ring

end ff

section expand
variable {K : Type*} [Field K] {q : ℕ}

lemma form_points {M : ℕ} {σ : K →+* K} (hσ : ∀ y, σ y = y ^ q) (ω : K) (wt : ℕ → K)
    (w : Fin M → K) (hw : ∀ k, w k = wt k) (f : K[X]) (i : ℕ) :
    form σ (fun k : Fin M => ω ^ (k : ℕ)) w f (X ^ i)
      = ∑ j ∈ range (f.natDegree + 1), f.coeff j * S M wt ω (j + q * i) := by
  unfold form S
  simp only [hw, eval_pow, eval_X, hσ]
  rw [Fin.sum_univ_eq_sum_range (fun k => wt k * eval (ω ^ k) f * ((ω ^ k) ^ i) ^ q) M]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_eq_sum_range, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_add, pow_add, pow_mul, ← pow_mul, ← pow_mul]
  ring_nf

lemma form_cons {M : ℕ} (σ : K →+* K) (x : Fin M → K) (w : Fin (M + 1) → K) (f : K[X]) (i : ℕ) :
    form σ (Fin.cons 0 x : Fin (M + 1) → K) w f (X ^ i)
      = w 0 * f.coeff 0 * 0 ^ i + form σ x (fun k => w k.succ) f (X ^ i) := by
  unfold form
  rw [Fin.sum_univ_succ]
  simp [coeff_zero_eq_eval_zero]

/-- The top-degree case: `N` points, degree `N - 1`. -/
lemma form_top {N : ℕ} {σ : K →+* K} (x w : Fin N → K) (hx : Function.Injective x)
    (hw : ∀ k, w k ≠ 0) (f : K[X]) (hf : f ≠ 0) (hd : f.natDegree + 1 = N) :
    ∃ i ≤ f.natDegree, form σ x w f (X ^ i) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (f := fun k => σ (x k)) (v := fun k => w k * f.eval (x k))
    (σ.injective.comp hx) (fun i => by
      have := hcon i (by have := i.2; omega)
      simpa [form] using this)
  apply hf
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero f hx (fun k => ?_) (by simp; omega)
  have := congrFun h1 k
  simp only [Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left (hw k)

end expand

/-! ### The Gaussian construction (odd `M`) -/
section gauss2
variable {K : Type*} [Field K] {M d n q : ℕ} {ω : K}

/-- coefficients of the block polynomial -/
noncomputable def blk (f : K[X]) (η : K) (d a A : ℕ) (v : ℕ) : K :=
  f.coeff (a + d * v) * η ^ (tri v + A * v)

lemma gauss_block (hω : IsPrimitiveRoot ω M) (hM : M = d * n) (hM0 : 0 < M) (hodd : Odd M)
    {c : ℕ} (hdq : q + 1 = d * c) (hη : (ω ^ d) ^ q = ω ^ d) (f : K[X]) (u : ℕ) :
    ∑ j ∈ range (f.natDegree + 1), f.coeff j *
        S M (gw ω d) ω (j + q * (f.natDegree % d + d * u))
      = S M (gw ω d) ω 0 * (ω ^ d) ^ tri (c * (f.natDegree % d) + q * u) *
        ∑ v ∈ range (f.natDegree / d + 1),
          ((ω ^ d) ^ u) ^ v * blk f (ω ^ d) d (f.natDegree % d) (c * (f.natDegree % d)) v := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hM; omega)
  set a := f.natDegree % d with ha
  have hj0 : a + d * (f.natDegree / d) = f.natDegree := Nat.mod_add_div _ _
  rw [sum_residue (d := d) (a := a) (L := f.natDegree / d + 1) hd, mul_sum]
  · refine sum_congr rfl fun v _ => ?_
    have h1 : a + d * v + q * (a + d * u) = d * (c * a + q * u + v) := by
      have : a + q * a = d * c * a := by rw [← hdq]; ring
      calc a + d * v + q * (a + d * u) = (a + q * a) + d * v + q * d * u := by ring
        _ = d * (c * a + q * u + v) := by rw [this]; ring
    rw [h1, S_mul hω hM0 hodd, tri_add]
    have h2 : (ω ^ d) ^ ((c * a + q * u) * v) = (ω ^ d) ^ (c * a * v) * ((ω ^ d) ^ u) ^ v := by
      rw [add_mul, pow_add, mul_assoc q u v, pow_mul _ q, hη, pow_mul _ u v]
    unfold blk
    rw [pow_add, pow_add, h2, pow_add]
    ring
  · intro j _ hja
    rw [S_eq_zero hω hM hM0 hodd, mul_zero]
    rintro ⟨e, he⟩
    apply hja
    have h3 : j + d * (c * a + q * u) = a + d * e := by
      rw [← he]
      have : a + q * a = d * c * a := by rw [← hdq]; ring
      calc j + d * (c * a + q * u) = j + (d * c * a) + d * q * u := by ring
        _ = a + (j + q * (a + d * u)) := by rw [← this]; ring
    have h4 : (j + d * (c * a + q * u)) % d = (a + d * e) % d := by rw [h3]
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h4
    rw [h4, ha, Nat.mod_mod]
  · intro v
    constructor
    · intro h
      have : d * v ≤ d * (f.natDegree / d) := by omega
      have := Nat.le_of_mul_le_mul_left this hd
      omega
    · intro h
      have : d * v ≤ d * (f.natDegree / d) := Nat.mul_le_mul_left d (by omega)
      omega

lemma eta_prim (hω : IsPrimitiveRoot ω M) (hM : M = d * n) (hM0 : 0 < M) :
    IsPrimitiveRoot (ω ^ d) n := hω.pow hM0 hM

lemma block_contra (hω : IsPrimitiveRoot ω M) (hM : M = d * n) (hM0 : 0 < M)
    (f : K[X]) (hf : f ≠ 0) (hdeg : f.natDegree < M) {A : ℕ}
    (h : ∀ u ≤ f.natDegree / d, ∑ v ∈ range (f.natDegree / d + 1),
          ((ω ^ d) ^ u) ^ v * blk f (ω ^ d) d (f.natDegree % d) A v = 0) : False := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hM; omega)
  have hlt : f.natDegree / d < n := by
    rw [Nat.div_lt_iff_lt_mul hd, mul_comm, ← hM]; exact hdeg
  have h1 := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (n := f.natDegree / d + 1)
    (f := fun u : Fin _ => (ω ^ d) ^ (u : ℕ))
    (v := fun v : Fin _ => blk f (ω ^ d) d (f.natDegree % d) A v)
    (fun a b hab => Fin.ext ((eta_prim hω hM hM0).pow_inj (by omega) (by omega) hab)) (fun u => by
      have := h u (by omega)
      rwa [← Fin.sum_univ_eq_sum_range (fun v => ((ω ^ d) ^ (u : ℕ)) ^ v *
        blk f (ω ^ d) d (f.natDegree % d) A v)] at this)
  have h2 := congrFun h1 ⟨f.natDegree / d, by omega⟩
  simp only [blk, Pi.zero_apply, Nat.mod_add_div, mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact hf (leadingCoeff_eq_zero.1 h2)
  · exact pow_ne_zero _ (pow_ne_zero _ (hω.ne_zero hM0.ne')) h2

/-- nondegeneracy for the `M` points -/
lemma gauss_nondeg (hω : IsPrimitiveRoot ω M) (hM : M = d * n) (hM0 : 0 < M) (hodd : Odd M)
    {c : ℕ} (hdq : q + 1 = d * c) (hη : (ω ^ d) ^ q = ω ^ d)
    (f : K[X]) (hf : f ≠ 0) (hdeg : f.natDegree < M) :
    ∃ i ≤ f.natDegree, ∑ j ∈ range (f.natDegree + 1),
      f.coeff j * S M (gw ω d) ω (j + q * i) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine block_contra hω hM hM0 f hf hdeg (A := c * (f.natDegree % d)) fun u hu => ?_
  have h1 := hcon (f.natDegree % d + d * u) (by
    have := Nat.mod_add_div f.natDegree d
    have : d * u ≤ d * (f.natDegree / d) := Nat.mul_le_mul_left d hu
    omega)
  rw [gauss_block hω hM hM0 hodd hdq hη] at h1
  refine (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (S_zero_ne hω hM hM0 hodd) ?_)
  exact pow_ne_zero _ (pow_ne_zero _ (hω.ne_zero hM0.ne'))

/-- the excluded weights at the point `0` -/
noncomputable def bad (M d : ℕ) (ω : K) (v : ℕ) : K :=
  - S M (gw ω d) ω 0 * ∏ u ∈ range v, (1 - ((ω ^ d)⁻¹) ^ (u + 1))

/-- nondegeneracy for the `M` points together with `0` -/
lemma gauss_nondeg_zero (hω : IsPrimitiveRoot ω M) (hM : M = d * n) (hM0 : 0 < M) (hodd : Odd M)
    {c : ℕ} (hdq : q + 1 = d * c) (hη : (ω ^ d) ^ q = ω ^ d) {w0 : K}
    (hw0 : ∀ v < n, w0 ≠ bad M d ω v)
    (f : K[X]) (hf : f ≠ 0) (hdeg : f.natDegree < M) :
    ∃ i ≤ f.natDegree, w0 * f.coeff 0 * 0 ^ i + ∑ j ∈ range (f.natDegree + 1),
      f.coeff j * S M (gw ω d) ω (j + q * i) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hM; omega)
  have hlt : f.natDegree / d < n := by
    rw [Nat.div_lt_iff_lt_mul hd, mul_comm, ← hM]; exact hdeg
  have hη0 : ω ^ d ≠ 0 := pow_ne_zero _ (hω.ne_zero hM0.ne')
  have hS0 := S_zero_ne hω hM hM0 hodd
  have hle : ∀ u ≤ f.natDegree / d, f.natDegree % d + d * u ≤ f.natDegree := by
    intro u hu
    have := Nat.mod_add_div f.natDegree d
    have : d * u ≤ d * (f.natDegree / d) := Nat.mul_le_mul_left d hu
    omega
  -- equations away from `i = 0`
  have key : ∀ u ≤ f.natDegree / d, f.natDegree % d + d * u ≠ 0 →
      ∑ v ∈ range (f.natDegree / d + 1), ((ω ^ d) ^ u) ^ v *
        blk f (ω ^ d) d (f.natDegree % d) (c * (f.natDegree % d)) v = 0 := by
    intro u hu hne
    have h1 := hcon _ (hle u hu)
    rw [zero_pow hne, mul_zero, zero_add, gauss_block hω hM hM0 hodd hdq hη] at h1
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hS0 (pow_ne_zero _ hη0))
  by_cases ha : f.natDegree % d = 0
  · set m := f.natDegree / d with hm
    set b : ℕ → K := blk f (ω ^ d) d (f.natDegree % d) (c * (f.natDegree % d)) with hb
    have hj0 : d * m = f.natDegree := by
      have h1 := Nat.mod_add_div f.natDegree d
      rw [ha, zero_add] at h1
      rw [hm]; exact h1
    have hbm : b m ≠ 0 := by
      simp only [hb, blk, ha, zero_add, hj0]
      exact mul_ne_zero (leadingCoeff_ne_zero.2 hf) (pow_ne_zero _ hη0)
    have hb0 : b 0 = f.coeff 0 := by simp [hb, blk, ha, tri]
    -- the equation at `i = 0`
    have h0 : w0 * b 0 + S M (gw ω d) ω 0 * ∑ v ∈ range (m + 1), b v = 0 := by
      have h1 := hcon _ (hle 0 (Nat.zero_le _))
      rw [gauss_block hω hM hM0 hodd hdq hη] at h1
      rw [hb0]
      simp only [hb]
      rw [ha] at h1 ⊢
      simpa [tri] using h1
    let Q : K[X] := ∑ v ∈ range (m + 1), C (b v) * X ^ v
    let P : K[X] := ∏ u ∈ range m, (X - C ((ω ^ d) ^ (u + 1)))
    have hPm : P.Monic := monic_prod_of_monic _ _ fun u _ => monic_X_sub_C _
    have hPd : P.natDegree = m := by
      simp only [P]
      rw [natDegree_prod_of_monic _ _ fun u _ => monic_X_sub_C _]
      rw [sum_congr rfl fun u _ => natDegree_X_sub_C _]
      simp
    have hQe : ∀ z, Q.eval z = ∑ v ∈ range (m + 1), z ^ v * b v := by
      intro z
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      exact sum_congr rfl fun v _ => mul_comm _ _
    have hQc : ∀ k, Q.coeff k = if k < m + 1 then b k else 0 := by
      intro k
      simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq]
      simp
    have hR : Q - C (b m) * P = 0 := by
      refine eq_zero_of_degree_lt_of_eval_index_eq_zero (s := range m)
        (v := fun u => (ω ^ d) ^ (u + 1)) ?_ ?_ ?_
      · intro u hu w hw huw
        have hu' : u < m := by simpa using hu
        have hw' : w < m := by simpa using hw
        have := (eta_prim hω hM hM0).pow_inj (by omega) (by omega) huw
        omega
      · rw [card_range, degree_lt_iff_coeff_zero]
        intro k hk
        rw [coeff_sub, hQc, coeff_C_mul]
        rcases hk.eq_or_lt with rfl | hk'
        · have h1 : P.coeff m = 1 := by
            have := hPm; rw [Monic, leadingCoeff, hPd] at this; exact this
          rw [h1]; simp
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)]
          rw [ite_eq_right (by omega)]; simp
      · intro u hu
        have hu' := mem_range.1 hu
        rw [eval_sub, hQe, key (u + 1) (by omega) (by positivity), eval_mul, eval_prod,
          prod_eq_zero (i := u) hu (by simp)]
        simp
    have hQP : Q = C (b m) * P := sub_eq_zero.1 hR
    have e0 : b 0 = b m * ∏ u ∈ range m, (-((ω ^ d) ^ (u + 1))) := by
      have h1 := hQe 0
      rw [sum_range_succ'] at h1
      have h2 : Q.eval 0 = b m * ∏ u ∈ range m, (-((ω ^ d) ^ (u + 1))) := by
        rw [hQP]; simp [P, eval_prod]
      rw [← h2, h1]; simp
    have e1 : ∑ v ∈ range (m + 1), b v = b m * ∏ u ∈ range m, (1 - (ω ^ d) ^ (u + 1)) := by
      have h1 := hQe 1
      have h2 : Q.eval 1 = b m * ∏ u ∈ range m, (1 - (ω ^ d) ^ (u + 1)) := by
        rw [hQP]; simp [P, eval_prod]
      rw [← h2, h1]; simp
    have hprod : ∏ u ∈ range m, (1 - (ω ^ d) ^ (u + 1))
        = (∏ u ∈ range m, (-((ω ^ d) ^ (u + 1)))) *
          ∏ u ∈ range m, (1 - ((ω ^ d)⁻¹) ^ (u + 1)) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun u _ => ?_
      have : (ω ^ d) ^ (u + 1) ≠ 0 := pow_ne_zero _ hη0
      rw [inv_pow]
      field_simp
      ring
    apply hw0 m hlt
    have hne : b m * ∏ u ∈ range m, (-((ω ^ d) ^ (u + 1))) ≠ 0 :=
      mul_ne_zero hbm (prod_ne_zero_iff.2 fun u _ => neg_ne_zero.2 (pow_ne_zero _ hη0))
    rw [e0, e1, hprod] at h0
    have h3 : (b m * ∏ u ∈ range m, (-((ω ^ d) ^ (u + 1)))) *
        (w0 + S M (gw ω d) ω 0 * ∏ u ∈ range m, (1 - ((ω ^ d)⁻¹) ^ (u + 1))) = 0 := by
      rw [← h0]; ring
    have h4 := (mul_eq_zero.1 h3).resolve_left hne
    unfold bad
    linear_combination h4
  · refine block_contra hω hM hM0 f hf hdeg (A := c * (f.natDegree % d)) fun u hu => key u hu ?_
    omega

end gauss2

/-! ### The Cauchy construction (even `M`, odd `q`) -/
section cauchy
variable {K : Type*} [Field K] {m q : ℕ} {ω : K}

/-- the half-turn sign weight -/
def sw (m : ℕ) (k : ℕ) : K := if k < m then 1 else -1

lemma sw_sum (ω : K) (e : ℕ) :
    S (2 * m) (sw m : ℕ → K) ω e = (1 - ω ^ (m * e)) * ∑ k ∈ range m, (ω ^ e) ^ k := by
  unfold S
  rw [two_mul, sum_range_add, sub_mul, one_mul, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have : k < m := mem_range.1 hk
    simp [sw, this, ← pow_mul, mul_comm]
  · refine sum_congr rfl fun k _ => ?_
    have : ¬ m + k < m := by omega
    simp only [sw, this, ite_false, ← pow_mul, ← pow_add]
    rw [show (m + k) * e = m * e + e * k by ring]
    ring

lemma sw_even (hω : IsPrimitiveRoot ω (2 * m)) {e : ℕ} (he : Even e) :
    S (2 * m) (sw m : ℕ → K) ω e = 0 := by
  obtain ⟨r, rfl⟩ := he
  rw [sw_sum, show m * (r + r) = 2 * m * r by ring, pow_mul, hω.pow_eq_one, one_pow, sub_self,
    zero_mul]

lemma omega_half (hω : IsPrimitiveRoot ω (2 * m)) (hm : 0 < m) : ω ^ m = -1 := by
  have h1 : (ω ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, hω.pow_eq_one]
  rw [sq] at h1
  rcases mul_self_eq_one_iff.1 h1 with h | h
  · exact absurd h (hω.pow_ne_one_of_pos_of_lt hm.ne' (by omega))
  · exact h

lemma one_sub_ne (hω : IsPrimitiveRoot ω (2 * m)) {e : ℕ} (he : Odd e) : 1 - ω ^ e ≠ 0 := by
  intro h
  have h1 := hω.dvd_of_pow_eq_one e (sub_eq_zero.1 h).symm
  have : Even e := (even_two_mul m).trans_dvd h1
  exact (Nat.not_even_iff_odd.2 he) this

lemma sw_odd (hω : IsPrimitiveRoot ω (2 * m)) (hm : 0 < m) {e : ℕ} (he : Odd e) :
    S (2 * m) (sw m : ℕ → K) ω e = 4 * (1 / (1 - ω ^ e)) := by
  have h1 : ω ^ (m * e) = -1 := by rw [pow_mul, omega_half hω hm, he.neg_one_pow]
  have h2 := mul_neg_geom_sum (ω ^ e) m
  rw [← pow_mul, mul_comm e m, h1] at h2
  have h3 := one_sub_ne hω he
  rw [sw_sum, h1, mul_one_div, eq_div_iff h3]
  linear_combination 2 * h2

end cauchy

section cauchy2
variable {K : Type*} [Field K] {m q : ℕ} {ω : K}

lemma E_even (hω : IsPrimitiveRoot ω (2 * m)) (hm : 0 < m) (f : K[X]) {i : ℕ} (hi : Even i) :
    ∑ j ∈ range (f.natDegree + 1), f.coeff j * S (2 * m) (sw m : ℕ → K) ω (j + q * i)
      = 4 * ∑ v ∈ range ((f.natDegree + 1) / 2),
          f.coeff (1 + 2 * v) / (1 - ω ^ (1 + 2 * v) * ω ^ (q * i)) := by
  rw [sum_residue (d := 2) (a := 1) (L := (f.natDegree + 1) / 2) two_pos, mul_sum]
  · refine sum_congr rfl fun v _ => ?_
    rw [sw_odd hω hm, pow_add ω (1 + 2 * v)]
    · ring
    · rw [add_assoc]
      exact odd_one.add_even ((even_two_mul v).add (hi.mul_left q))
  · intro j _ hj
    rw [sw_even hω, mul_zero]
    refine Even.add ?_ (hi.mul_left q)
    rw [Nat.even_iff]; omega
  · intro v; omega

lemma E_odd (hω : IsPrimitiveRoot ω (2 * m)) (hm : 0 < m) (hq : Odd q) (f : K[X]) {i : ℕ}
    (hi : Odd i) :
    ∑ j ∈ range (f.natDegree + 1), f.coeff j * S (2 * m) (sw m : ℕ → K) ω (j + q * i)
      = 4 * ∑ v ∈ range (f.natDegree / 2 + 1),
          f.coeff (2 * v) / (1 - ω ^ (2 * v) * ω ^ (q * i)) := by
  rw [sum_residue (d := 2) (a := 0) (L := f.natDegree / 2 + 1) two_pos, mul_sum]
  · refine sum_congr rfl fun v _ => ?_
    rw [zero_add, sw_odd hω hm, pow_add ω (2 * v)]
    · ring
    · exact (even_two_mul v).add_odd (hq.mul hi)
  · intro j _ hj
    rw [sw_even hω, mul_zero]
    refine Odd.add_odd ?_ (hq.mul hi)
    rw [Nat.odd_iff]; omega
  · intro v; omega

lemma cauchy_nondeg (hω : IsPrimitiveRoot ω (2 * m)) (hm : 0 < m) (hq : Odd q)
    (hωq : IsPrimitiveRoot (ω ^ q) (2 * m)) (h4 : (4 : K) ≠ 0)
    (f : K[X]) (hf : f ≠ 0) (hdeg : f.natDegree < 2 * m + 1) :
    ∃ i ≤ f.natDegree, 1 * f.coeff 0 * 0 ^ i + ∑ j ∈ range (f.natDegree + 1),
      f.coeff j * S (2 * m) (sw m : ℕ → K) ω (j + q * i) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have hlead : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hf
  have hodd1 : ∀ v u : ℕ, 1 - ω ^ (1 + 2 * v) * ω ^ (q * (2 * u)) ≠ 0 := by
    intro v u
    rw [← pow_add]
    refine one_sub_ne hω ?_
    rw [add_assoc]
    exact odd_one.add_even ((even_two_mul v).add ((even_two_mul u).mul_left q))
  have hodd2 : ∀ v u : ℕ, 1 - ω ^ (2 * v) * ω ^ (q * (2 * u + 1)) ≠ 0 := by
    intro v u
    rw [← pow_add]
    exact one_sub_ne hω ((even_two_mul v).add_odd (hq.mul (odd_two_mul_add_one u)))
  rcases Nat.even_or_odd' f.natDegree with ⟨s, hs | hs⟩
  · -- even degree `2 s`
    have L1 : (f.natDegree + 1) / 2 = s := by omega
    have L0 : f.natDegree / 2 + 1 = s + 1 := by omega
    have hoddc : ∀ v < s, f.coeff (1 + 2 * v) = 0 := by
      refine cauchy_kernel s (fun v => f.coeff (1 + 2 * v)) (fun v => ω ^ (1 + 2 * v))
        (fun u => ω ^ (q * (2 * (u + 1)))) ?_ ?_ (fun v _ => pow_ne_zero _ hω0)
        (fun u _ v _ => hodd1 v (u + 1)) ?_
      · intro u hu v hv huv
        have := hω.pow_inj (by omega) (by omega) huv
        omega
      · intro u hu v hv huv
        simp only [mul_add, mul_one, pow_add] at huv
        have huv' := mul_right_cancel₀ (pow_ne_zero _ hω0) huv
        rw [pow_mul, pow_mul ω q] at huv'
        have := hωq.pow_inj (by omega) (by omega) huv'
        omega
      · intro u hu
        have h1 := hcon (2 * (u + 1)) (by omega)
        rw [E_even hω hm f (even_two_mul _), L1, zero_pow (by omega), mul_zero, zero_add] at h1
        exact (mul_eq_zero.1 h1).resolve_left h4
    have h0 : f.coeff 0 = 0 := by
      have h1 := hcon 0 (Nat.zero_le _)
      rw [E_even hω hm f (by simp), L1, sum_eq_zero] at h1
      · simpa using h1
      · intro v hv
        rw [hoddc v (mem_range.1 hv), zero_div]
    have hev : ∀ v < s, f.coeff (2 * (v + 1)) = 0 := by
      refine cauchy_kernel s (fun v => f.coeff (2 * (v + 1))) (fun v => ω ^ (2 * (v + 1)))
        (fun u => ω ^ (q * (2 * u + 1))) ?_ ?_ (fun v _ => pow_ne_zero _ hω0)
        (fun u _ v _ => hodd2 (v + 1) u) ?_
      · intro u hu v hv huv
        simp only [mul_add, mul_one, pow_add] at huv
        have huv' := mul_right_cancel₀ (pow_ne_zero _ hω0) huv
        have := hω.pow_inj (by omega) (by omega) huv'
        omega
      · intro u hu v hv huv
        simp only [pow_mul ω q] at huv
        have := hωq.pow_inj (by omega) (by omega) huv
        omega
      · intro u hu
        have h1 := hcon (2 * u + 1) (by omega)
        rw [E_odd hω hm hq f (odd_two_mul_add_one u), L0, zero_pow (by omega), mul_zero,
          zero_add] at h1
        have h2 := (mul_eq_zero.1 h1).resolve_left h4
        rw [sum_range_succ'] at h2
        simpa [h0] using h2
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · apply hlead; rw [hs]; simpa using h0
    · apply hlead
      have := hev (s - 1) (by omega)
      rwa [show 2 * (s - 1 + 1) = f.natDegree by omega] at this
  · -- odd degree `2 s + 1`
    have L1 : (f.natDegree + 1) / 2 = s + 1 := by omega
    have L0 : f.natDegree / 2 + 1 = s + 1 := by omega
    have hev : ∀ v < s + 1, f.coeff (2 * v) = 0 := by
      refine cauchy_kernel (s + 1) (fun v => f.coeff (2 * v)) (fun v => ω ^ (2 * v))
        (fun u => ω ^ (q * (2 * u + 1))) ?_ ?_ (fun v _ => pow_ne_zero _ hω0)
        (fun u _ v _ => hodd2 v u) ?_
      · intro u hu v hv huv
        have := hω.pow_inj (by omega) (by omega) huv
        omega
      · intro u hu v hv huv
        simp only [pow_mul ω q] at huv
        have := hωq.pow_inj (by omega) (by omega) huv
        omega
      · intro u hu
        have h1 := hcon (2 * u + 1) (by omega)
        rw [E_odd hω hm hq f (odd_two_mul_add_one u), L0, zero_pow (by omega), mul_zero,
          zero_add] at h1
        exact (mul_eq_zero.1 h1).resolve_left h4
    have h0 : f.coeff 0 = 0 := by simpa using hev 0 (by omega)
    have hoddc : ∀ v < s + 1, f.coeff (1 + 2 * v) = 0 := by
      refine cauchy_kernel (s + 1) (fun v => f.coeff (1 + 2 * v)) (fun v => ω ^ (1 + 2 * v))
        (fun u => ω ^ (q * (2 * u))) ?_ ?_ (fun v _ => pow_ne_zero _ hω0)
        (fun u _ v _ => hodd1 v u) ?_
      · intro u hu v hv huv
        have := hω.pow_inj (by omega) (by omega) huv
        omega
      · intro u hu v hv huv
        simp only [pow_mul ω q] at huv
        have := hωq.pow_inj (by omega) (by omega) huv
        omega
      · intro u hu
        have h1 := hcon (2 * u) (by omega)
        rw [E_even hω hm f (even_two_mul _), L1, h0, mul_zero, zero_mul, zero_add] at h1
        exact (mul_eq_zero.1 h1).resolve_left h4
    apply hlead
    have := hoddc s (by omega)
    rwa [show 1 + 2 * s = f.natDegree by omega] at this

end cauchy2

/-! ### The geometric construction (`M` not divisible by `q - 1`) -/
section geom
variable {K : Type*} [Field K] {M q : ℕ} {ω ρ : K}

lemma geom_ne (hω : IsPrimitiveRoot ω M) (hρ : ρ ^ M ≠ 1) (e : ℕ) : 1 - ρ * ω ^ e ≠ 0 := by
  intro h
  apply hρ
  have h1 : ρ * ω ^ e = 1 := (sub_eq_zero.1 h).symm
  have h2 : (ρ * ω ^ e) ^ M = 1 := by rw [h1, one_pow]
  rwa [mul_pow, ← pow_mul, mul_comm e M, pow_mul, hω.pow_eq_one, one_pow, mul_one] at h2

lemma geom_sum_eq' (hω : IsPrimitiveRoot ω M) (hρ : ρ ^ M ≠ 1) (e : ℕ) :
    S M (fun k => ρ ^ k) ω e = (1 - ρ ^ M) * (1 / (1 - ρ * ω ^ e)) := by
  have h2 := mul_neg_geom_sum (ρ * ω ^ e) M
  have h3 : (ρ * ω ^ e) ^ M = ρ ^ M := by
    rw [mul_pow, ← pow_mul, mul_comm e M, pow_mul, hω.pow_eq_one, one_pow, mul_one]
  rw [h3] at h2
  rw [mul_one_div, eq_div_iff (geom_ne hω hρ e), ← h2, mul_comm]
  congr 1
  unfold S
  refine sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← pow_mul, mul_comm e k]

lemma geom_nondeg (hω : IsPrimitiveRoot ω M) (hM : 0 < M) (hρ : ρ ^ M ≠ 1) (hρ0 : ρ ≠ 0)
    (hωq : IsPrimitiveRoot (ω ^ q) M)
    (f : K[X]) (hf : f ≠ 0) (hdeg : f.natDegree < M) :
    ∃ i ≤ f.natDegree, ∑ j ∈ range (f.natDegree + 1),
      f.coeff j * S M (fun k => ρ ^ k) ω (j + q * i) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have hlead : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hf
  apply hlead
  refine cauchy_kernel (f.natDegree + 1) (fun v => f.coeff v) (fun v => ρ * ω ^ v)
    (fun u => ω ^ (q * u)) ?_ ?_ (fun v _ => mul_ne_zero hρ0 (pow_ne_zero _ hω0)) ?_ ?_
    f.natDegree (by omega)
  · intro u hu v hv huv
    exact hω.pow_inj (by omega) (by omega) (mul_left_cancel₀ hρ0 huv)
  · intro u hu v hv huv
    simp only [pow_mul ω q] at huv
    exact hωq.pow_inj (by omega) (by omega) huv
  · intro u _ v _
    rw [mul_assoc, ← pow_add]
    exact geom_ne hω hρ _
  · intro u hu
    have h1 := hcon u (by omega)
    have h2 : (1 - ρ ^ M) * ∑ v ∈ range (f.natDegree + 1),
        f.coeff v / (1 - ρ * ω ^ v * ω ^ (q * u)) = 0 := by
      rw [← h1, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [geom_sum_eq' hω hρ, mul_assoc ρ, ← pow_add]
      ring
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hρ.symm)

end geom

section final
variable {K : Type*} [Field K] [Fintype K] {q : ℕ}

/-- arithmetic data attached to an odd divisor `M` of `q ^ 2 - 1` -/
lemma split_odd (hq2 : 2 ≤ q) {M : ℕ} (hM : M ∣ q ^ 2 - 1) (hM0 : 0 < M) :
    ∃ d n c : ℕ, M = d * n ∧ q + 1 = d * c ∧ n ∣ q - 1 := by
  refine ⟨Nat.gcd M (q + 1), M / Nat.gcd M (q + 1), (q + 1) / Nat.gcd M (q + 1),
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm, ?_⟩
  have hg : 0 < Nat.gcd M (q + 1) := Nat.gcd_pos_of_pos_left _ hM0
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  refine hcop.dvd_of_dvd_mul_left ?_
  rw [sq_sub q hq2] at hM
  have h1 : Nat.gcd M (q + 1) * (M / Nat.gcd M (q + 1)) ∣
      Nat.gcd M (q + 1) * ((q + 1) / Nat.gcd M (q + 1) * (q - 1)) := by
    rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact hM
  exact Nat.dvd_of_mul_dvd_mul_left hg h1

omit [Fintype K] in
lemma pow_q_of_dvd {η : K} {n : ℕ} (hq2 : 2 ≤ q) (hη : η ^ n = 1) (hn : n ∣ q - 1) :
    η ^ (q - 1) = 1 ∧ η ^ q = η := by
  obtain ⟨r, hr⟩ := hn
  have h1 : η ^ (q - 1) = 1 := by rw [hr, pow_mul, hη, one_pow]
  refine ⟨h1, ?_⟩
  have : q = (q - 1) + 1 := by omega
  rw [this, pow_succ, h1, one_mul]

omit [Fintype K] in
lemma gw_pow {ω : K} {d n : ℕ} (hq2 : 2 ≤ q) (hη : (ω ^ d) ^ n = 1) (hn : n ∣ q - 1) (k : ℕ) :
    gw ω d k ^ (q - 1) = 1 := by
  have h1 := (pow_q_of_dvd hq2 hη hn).1
  unfold gw
  rw [← pow_mul, mul_comm, pow_mul, inv_pow, h1, inv_one, one_pow]

/-- **Odd `M`, size `M`.** -/
theorem exists_odd (hq : IsPrimePow q) (hK : Fintype.card K = q ^ 2) {M : ℕ}
    (hM : M ∣ q ^ 2 - 1) (hodd : Odd M) :
    ∃ A : Matrix (Fin M) (Fin M) K, IsNSC A ∧ IsQuasiUnitary q A := by
  have hq2 : 2 ≤ q := hq.two_le
  have hM0 : 0 < M := hodd.pos
  obtain ⟨σ, hσ, hinv⟩ := exists_sigma hq hK
  obtain ⟨ω, hω⟩ := exists_root_dvd hK hq2 hM
  obtain ⟨d, n, c, hdn, hdq, hn⟩ := split_odd hq2 hM hM0
  have hη := (eta_prim hω hdn hM0).pow_eq_one
  have hηq := (pow_q_of_dvd hq2 hη hn).2
  choose v hv0 hv using fun k : ℕ => exists_norm hK hq2 hσ (gw_pow hq2 hη hn k)
  refine core σ hσ hinv (fun k : Fin M => ω ^ (k : ℕ)) (fun k => v k)
    (fun a b hab => Fin.ext (hω.pow_inj a.2 b.2 hab)) (fun k => hv0 k) fun f hf hdeg => ?_
  obtain ⟨i, hi, hne⟩ := gauss_nondeg hω hdn hM0 hodd hdq hηq f hf hdeg
  exact ⟨i, hi, by rwa [form_points hσ ω (gw ω d) _ (fun k => hv k)]⟩

lemma two_eq_zero (hq : IsPrimePow q) (hK : Fintype.card K = q ^ 2) (hev : Even q) :
    (2 : K) = 0 := by
  obtain ⟨p, h, hp, _, rfl⟩ := hq
  have hp' : Fact p.Prime := ⟨hp.nat_prime⟩
  have : CharP K p := charP_of_card_eq_prime_pow (f := h * 2) (by rw [hK, pow_mul])
  have h2 : Even p := (Nat.even_pow.1 hev).1
  have h3 : p = 2 := hp.nat_prime.even_iff.1 h2
  have h4 := CharP.cast_eq_zero K p
  rw [h3] at h4
  exact_mod_cast h4

/-- a weight at the point `0` avoiding all excluded values -/
lemma exists_w0 (hq : IsPrimePow q) (hq3 : 2 < q) (hK : Fintype.card K = q ^ 2) {M d n : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω M) (hM0 : 0 < M) (hodd : Odd M) (hdn : M = d * n) (hn : n ∣ q - 1) :
    ∃ w0 : K, w0 ^ (q - 1) = 1 ∧ ∀ v < n, w0 ≠ bad M d ω v := by
  classical
  have hdvd : q - 1 ∣ q ^ 2 - 1 := by rw [sq_sub q (by omega)]; exact dvd_mul_left _ _
  obtain ⟨ζ, hζ⟩ := exists_root_dvd hK (by omega) hdvd
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hdn; omega)
  have hnle : n ≤ q - 1 := Nat.le_of_dvd (by omega) hn
  have hnodd : Odd n := by rw [hdn] at hodd; exact (Nat.odd_mul.1 hodd).2
  have hcard : ((range n).image (bad M d ω)).card < (nthRootsFinset (q - 1) (1 : K)).card := by
    rw [hζ.card_nthRootsFinset]
    rcases hnle.lt_or_eq with h | h
    · exact lt_of_le_of_lt (card_image_le.trans (by simp)) h
    · -- `n = q - 1`, so `q` is even and the first and last excluded values coincide
      have hqev : Even q := by
        rw [h, Nat.odd_iff] at hnodd
        rw [Nat.even_iff]; omega
      have h2 := two_eq_zero hq hK hqev
      have hbad : bad M d ω (n - 1) = bad M d ω 0 := by
        have hprim : IsPrimitiveRoot ((ω ^ d)⁻¹) (n - 1 + 1) := by
          rw [Nat.sub_add_cancel hn0]
          exact (eta_prim hω hdn hM0).inv
        unfold bad
        rw [hprim.prod_one_sub_pow_eq_order]
        have h3 : ((n - 1 : ℕ) : K) + 1 = 1 := by
          have h4 : (n - 1 : ℕ) = q - 2 := by omega
          have h5 : ((q - 2 : ℕ) : K) = 0 := by
            rw [Nat.cast_sub (by omega), cast_q hK]; push_cast; rw [h2, sub_zero]
          rw [h4, h5, zero_add]
        rw [h3]; simp
      have hsub : (range n).image (bad M d ω) ⊆ (range (n - 1)).image (bad M d ω) := by
        intro y hy
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
        rw [mem_range] at hu
        rcases Nat.lt_or_ge u (n - 1) with hlt | hge
        · exact mem_image.2 ⟨u, mem_range.2 hlt, rfl⟩
        · have : u = n - 1 := by omega
          rw [this, hbad]
          exact mem_image.2 ⟨0, mem_range.2 (by omega), rfl⟩
      have := (card_le_card hsub).trans card_image_le
      rw [card_range] at this
      omega
  obtain ⟨w0, hw0, hnot⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨w0, (mem_nthRootsFinset (by omega) 1).1 hw0, fun v hv hbad => hnot ?_⟩
  exact mem_image.2 ⟨v, mem_range.2 hv, hbad.symm⟩

/-- **Odd `M`, size `M + 1`.** -/
theorem exists_odd_succ (hq : IsPrimePow q) (hq3 : 2 < q) (hK : Fintype.card K = q ^ 2) {M : ℕ}
    (hM : M ∣ q ^ 2 - 1) (hodd : Odd M) :
    ∃ A : Matrix (Fin (M + 1)) (Fin (M + 1)) K, IsNSC A ∧ IsQuasiUnitary q A := by
  have hq2 : 2 ≤ q := hq3.le
  have hM0 : 0 < M := hodd.pos
  obtain ⟨σ, hσ, hinv⟩ := exists_sigma hq hK
  obtain ⟨ω, hω⟩ := exists_root_dvd hK hq2 hM
  obtain ⟨d, n, c, hdn, hdq, hn⟩ := split_odd hq2 hM hM0
  have hη := (eta_prim hω hdn hM0).pow_eq_one
  have hηq := (pow_q_of_dvd hq2 hη hn).2
  obtain ⟨w0, hw01, hw0⟩ := exists_w0 hq hq3 hK hω hM0 hodd hdn hn
  obtain ⟨v0, hv00, hv0⟩ := exists_norm hK hq2 hσ hw01
  choose v hvn hv using fun k : ℕ => exists_norm hK hq2 hσ (gw_pow hq2 hη hn k)
  have hω0 : ω ≠ 0 := hω.ne_zero hM0.ne'
  have hxinj : Function.Injective (Fin.cons 0 (fun k : Fin M => ω ^ (k : ℕ)) : Fin (M + 1) → K) := by
    rw [Fin.cons_injective_iff]
    refine ⟨?_, fun a b hab => Fin.ext (hω.pow_inj a.2 b.2 hab)⟩
    rintro ⟨k, hk⟩
    exact pow_ne_zero _ hω0 hk
  have hvne : ∀ k, (Fin.cons v0 (fun k : Fin M => v k) : Fin (M + 1) → K) k ≠ 0 := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · simpa using hv00
    · simpa using hvn k
  refine core σ hσ hinv _ _ hxinj hvne fun f hf hdeg => ?_
  rcases (Nat.lt_succ_iff.1 hdeg).lt_or_eq with hlt | heq
  · obtain ⟨i, hi, hne⟩ := gauss_nondeg_zero hω hdn hM0 hodd hdq hηq hw0 f hf hlt
    refine ⟨i, hi, ?_⟩
    rw [form_cons, form_points hσ ω (gw ω d) _ (fun k => by simpa using hv k)]
    simpa [hv0] using hne
  · refine form_top _ _ hxinj (fun k => ?_) f hf (by rw [heq])
    exact mul_ne_zero (hvne k) ((map_ne_zero σ).2 (hvne k))

/-- **Even `M` (so `q` is odd), size `M + 1`.** -/
theorem exists_even_succ (hq : IsPrimePow q) (hq3 : 2 < q) (hK : Fintype.card K = q ^ 2) {M : ℕ}
    (hM : M ∣ q ^ 2 - 1) (hM0 : 0 < M) (hev : Even M) :
    ∃ A : Matrix (Fin (M + 1)) (Fin (M + 1)) K, IsNSC A ∧ IsQuasiUnitary q A := by
  have hq2 : 2 ≤ q := hq3.le
  obtain ⟨m, rfl⟩ := hev.two_dvd
  have hm : 0 < m := by omega
  obtain ⟨σ, hσ, hinv⟩ := exists_sigma hq hK
  obtain ⟨ω, hω⟩ := exists_root_dvd hK hq2 hM
  have hqodd : Odd q := by
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    have h1 : Even (q ^ 2 - 1) := (even_two_mul m).trans_dvd hM
    have h2 : Even (q ^ 2) := h.pow_of_ne_zero two_ne_zero
    have h3 : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq2 2
    rw [Nat.even_iff] at h1 h2
    omega
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h1 := cast_q (K := K) hK
    obtain ⟨r, rfl⟩ := hqodd
    push_cast at h1
    rw [h, zero_mul, zero_add] at h1
    exact one_ne_zero h1
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hcop : Nat.Coprime q (2 * m) := by
    refine Nat.Coprime.coprime_dvd_right hM ?_
    have h3 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h5 : Nat.Coprime (q ^ 2) (q ^ 2 - 1) := (Nat.coprime_self_sub_right h3).2 (by simp)
    exact Nat.Coprime.coprime_dvd_left (dvd_pow_self q two_ne_zero) h5
  have hωq : IsPrimitiveRoot (ω ^ q) (2 * m) := hω.pow_of_coprime q hcop
  have hsw : ∀ k, (sw m k : K) ^ (q - 1) = 1 := by
    intro k
    unfold sw
    split_ifs
    · exact one_pow _
    · refine Even.neg_one_pow ?_
      obtain ⟨r, rfl⟩ := hqodd
      rw [Nat.add_sub_cancel]; exact even_two_mul r
  choose v hvn hv using fun k : ℕ => exists_norm hK hq2 hσ (hsw k)
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have hxinj : Function.Injective
      (Fin.cons 0 (fun k : Fin (2 * m) => ω ^ (k : ℕ)) : Fin (2 * m + 1) → K) := by
    rw [Fin.cons_injective_iff]
    refine ⟨?_, fun a b hab => Fin.ext (hω.pow_inj a.2 b.2 hab)⟩
    rintro ⟨k, hk⟩
    exact pow_ne_zero _ hω0 hk
  have hvne : ∀ k, (Fin.cons 1 (fun k : Fin (2 * m) => v k) : Fin (2 * m + 1) → K) k ≠ 0 := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simpa using hvn k
  refine core σ hσ hinv _ _ hxinj hvne fun f hf hdeg => ?_
  obtain ⟨i, hi, hne⟩ := cauchy_nondeg hω hm hqodd hωq h4 f hf hdeg
  refine ⟨i, hi, ?_⟩
  rw [form_cons, form_points hσ ω (sw m) _ (fun k => by simpa using hv k)]
  simpa using hne

/-- **`q - 1 ∤ M`, size `M`.** -/
theorem exists_geom (hq : IsPrimePow q) (hK : Fintype.card K = q ^ 2) {M : ℕ}
    (hM : M ∣ q ^ 2 - 1) (hM0 : 0 < M) (hnd : ¬ q - 1 ∣ M) :
    ∃ A : Matrix (Fin M) (Fin M) K, IsNSC A ∧ IsQuasiUnitary q A := by
  have hq2 : 2 ≤ q := hq.two_le
  obtain ⟨σ, hσ, hinv⟩ := exists_sigma hq hK
  obtain ⟨ω, hω⟩ := exists_root_dvd hK hq2 hM
  have hdvd : q - 1 ∣ q ^ 2 - 1 := by rw [sq_sub q hq2]; exact dvd_mul_left _ _
  obtain ⟨ρ, hρ⟩ := exists_root_dvd hK hq2 hdvd
  have hρ1 : ρ ^ M ≠ 1 := fun h => hnd (hρ.dvd_of_pow_eq_one _ h)
  have hρ0 : ρ ≠ 0 := hρ.ne_zero (by omega)
  have hcop : Nat.Coprime q M := by
    refine Nat.Coprime.coprime_dvd_right hM ?_
    have h3 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h5 : Nat.Coprime (q ^ 2) (q ^ 2 - 1) := (Nat.coprime_self_sub_right h3).2 (by simp)
    exact Nat.Coprime.coprime_dvd_left (dvd_pow_self q two_ne_zero) h5
  have hωq : IsPrimitiveRoot (ω ^ q) M := hω.pow_of_coprime q hcop
  have hw : ∀ k : ℕ, (ρ ^ k) ^ (q - 1) = 1 := by
    intro k; rw [← pow_mul, mul_comm, pow_mul, hρ.pow_eq_one, one_pow]
  choose v hv0 hv using fun k : ℕ => exists_norm hK hq2 hσ (hw k)
  refine core σ hσ hinv (fun k : Fin M => ω ^ (k : ℕ)) (fun k => v k)
    (fun a b hab => Fin.ext (hω.pow_inj a.2 b.2 hab)) (fun k => hv0 k) fun f hf hdeg => ?_
  obtain ⟨i, hi, hne⟩ := geom_nondeg hω hM0 hρ1 hρ0 hωq f hf hdeg
  exact ⟨i, hi, by rwa [form_points hσ ω (fun k => ρ ^ k) _ (fun k => hv k)]⟩

end final

/-! ### Main results -/

/-- Fields with `q ^ 2` elements exist, so `HasNSCQU` is not a vacuous statement. -/
theorem exists_field {q : ℕ} (hq : IsPrimePow q) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = q ^ 2 := by
  obtain ⟨p, h, hp, hh, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp.nat_prime⟩
  have hn : h * 2 ≠ 0 := by omega
  let _ := Fintype.ofFinite (GaloisField p (h * 2))
  refine ⟨GaloisField p (h * 2), inferInstance, inferInstance, ?_⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card p _ hn, pow_mul]

/-- For every prime power `q > 2` and every divisor `M` of `q ^ 2 - 1` there is an
`(M + 1) × (M + 1)` NSC quasi-unitary matrix over `F_{q^2}`. -/
theorem hasNSCQU_succ {q M : ℕ} (hq : IsPrimePow q) (hq3 : 2 < q) (hM : M ∣ q ^ 2 - 1) :
    HasNSCQU q (M + 1) := by
  intro K _ _ hK
  have hM0 : 0 < M := by
    refine Nat.pos_of_dvd_of_pos hM ?_
    have : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq3.le 2
    omega
  rcases Nat.even_or_odd M with h | h
  · exact exists_even_succ hq hq3 hK hM hM0 h
  · exact exists_odd_succ hq hq3 hK hM h

/-- Odd divisors `M` of `q ^ 2 - 1`: size `M`. -/
theorem hasNSCQU_odd {q M : ℕ} (hq : IsPrimePow q) (hM : M ∣ q ^ 2 - 1) (hodd : Odd M) :
    HasNSCQU q M := fun _ _ _ hK => exists_odd hq hK hM hodd

/-- Divisors `M` of `q ^ 2 - 1` that are not multiples of `q - 1`: size `M`. -/
theorem hasNSCQU_geom {q M : ℕ} (hq : IsPrimePow q) (hM : M ∣ q ^ 2 - 1) (hM0 : 0 < M)
    (hnd : ¬ q - 1 ∣ M) : HasNSCQU q M := fun _ _ _ hK => exists_geom hq hK hM hM0 hnd

/-- The case `s = q` of the question, for every prime power `q ≠ 2`. -/
theorem hasNSCQU_q {q : ℕ} (hq : IsPrimePow q) (hq2 : q ≠ 2) : HasNSCQU q q := by
  have h2 := hq.two_le
  have hd : q - 1 ∣ q ^ 2 - 1 := by rw [sq_sub q h2]; exact dvd_mul_left _ _
  have := hasNSCQU_succ hq (by omega) hd
  rwa [Nat.sub_add_cancel (by omega)] at this

/-- The case `s = q + 2` of the question, for every prime power `q ≠ 2`. -/
theorem hasNSCQU_q_add_two {q : ℕ} (hq : IsPrimePow q) (hq2 : q ≠ 2) : HasNSCQU q (q + 2) := by
  have h2 := hq.two_le
  have hd : q + 1 ∣ q ^ 2 - 1 := by rw [sq_sub q h2]; exact dvd_mul_right _ _
  exact hasNSCQU_succ hq (by omega) hd

/-- The case `s = q ^ 2` of the question, for every prime power `q ≠ 2`. -/
theorem hasNSCQU_q_sq {q : ℕ} (hq : IsPrimePow q) (hq2 : q ≠ 2) : HasNSCQU q (q ^ 2) := by
  have h2 := hq.two_le
  have := hasNSCQU_succ hq (by omega) (dvd_refl (q ^ 2 - 1))
  rwa [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))] at this

/-- **Problem 5.1 (a)** of arXiv:2012.15691, answered affirmatively for every `q`. -/
theorem problem_5_1_a : ∀ q : ℕ, IsPrimePow q → q ≠ 2 → q ≠ 3 → HasNSCQU q q :=
  fun _ hq h2 _ => hasNSCQU_q hq h2

/-- **Problem 5.1 (b)** of arXiv:2012.15691 at both ends `k = q + 2` and `k = q ^ 2` of its range. -/
theorem problem_5_1_b_endpoints :
    ∀ q : ℕ, IsPrimePow q → q ≠ 2 → HasNSCQU q (q + 2) ∧ HasNSCQU q (q ^ 2) :=
  fun _ hq h2 => ⟨hasNSCQU_q_add_two hq h2, hasNSCQU_q_sq hq h2⟩

/-- The case `s = q ^ 2 - 1` of the question, for every even prime power `q`. -/
theorem hasNSCQU_q_sq_sub_one {q : ℕ} (hq : IsPrimePow q) (hev : Even q) :
    HasNSCQU q (q ^ 2 - 1) := by
  have h2 := hq.two_le
  refine hasNSCQU_odd hq (dvd_refl _) ?_
  have h3 : Even (q ^ 2) := hev.pow_of_ne_zero two_ne_zero
  have h4 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  rw [Nat.even_iff] at h3
  rw [Nat.odd_iff]; omega

/-- For even `q` the hypothesis `2 m ∣ q ^ 2 - 1` of the source paper is never satisfied. -/
theorem source_hypothesis_empty_of_even {q : ℕ} (h2 : 2 ≤ q) (hev : Even q) :
    ¬ ∃ m, 2 * m ∣ q ^ 2 - 1 := by
  rintro ⟨m, hm⟩
  have h1 : Even (q ^ 2 - 1) := (even_two_mul m).trans_dvd hm
  have h3 : Even (q ^ 2) := hev.pow_of_ne_zero two_ne_zero
  have h4 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  rw [Nat.even_iff] at h1 h3
  omega

end NSCQuasiUnitary

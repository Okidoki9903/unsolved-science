import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open scoped BigOperators

/-!
# Disproof of Dmitrii Karp's Conjecture 3 on Hurwitz Stability of Pochhammer Toeplitz Polynomials

This file formally disproves **Conjecture 3** of Dmitrii Karp in
*Open problems on polynomials, their zero distribution and related questions: 2023*
(`arXiv:2312.07754v1`, catalog ID `FORM-20709`).

Karp's Conjecture 3 asserts that if `{f_k}_{k=0}^n` is a finite Pólya frequency sequence of order
`d ≥ r` (`PF_d`), then the Toeplitz-Pochhammer determinant polynomial
`P_n^r(z)` is Hurwitz stable (all of its complex zeros lie in the open left half-plane `Re(z) < 0`).

We establish the following results with zero `sorry` and only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact Equivalence (`karpPolyHigher_two`):** `P_n^2(z) = P_n(z)` identically.
2. **Exact Matrix-Minor `PF_2` Criteria (`isPF2_of_pos_logConcave`,
   `isStrictlyPF2_of_pos_strictLogConcave`):** Every positive log-concave (resp. strictly
   log-concave) finite sequence satisfies the literal infinite Toeplitz matrix minor definition
   of `PF_2` (resp. strict `PF_2`).
3. **Exact Ballot-Pochhammer Decomposition (`karpPoly_eq_sum_stepPoly`):**
   For every `n ≥ 2`, every sequence `f : ℕ → ℝ`, and every `z ∈ ℂ`,
   `P_n(z) = ∑_{m=1}^{⌊n/2⌋} (f_m f_{n-m} - f_{m-1} f_{n-m+1}) S_{n,m}(z)`,
   where `S_{n,1}(z) = n(n-1)(z+1)_{n-2}` and
   `S_{n,m}(z) = n(n-1)(C(n-2,m-1) - C(n-2,m-2))(z)_{n-m}(z+1)_{m-2}` for `m ≥ 2`.
4. **Disproof for Every `n ≥ 31` via Explicit Positive Integer `PF_2` Sequences
   (`karp_conjecture3_disproof_all_n_ge_31`):**
   For every `n ≥ 31`, an explicit 4-step strictly positive integer `PF_2` sequence `f^{(n)}`
   yields `P_n^2(z) = (z+1)_{n-5} Q_n(z)` where the cubic `Q_n(z) = a_3 z^3 + a_2 z^2 + a_1 z + a_0`
   satisfies `a_3, a_2, a_1, a_0 > 0` and `a_2 a_1 < a_3 a_0`, forcing a zero `z ∈ ℂ` strictly
   in the open right half-plane `Re(z) > 0`.
5. **Disproof for Every `n ≥ 31` via Strictly Log-Concave / Strictly `PF_2` Sequences
   (`karp_conjecture3_disproof_strictly_pf2_all_n_ge_31`):**
   For every `n ≥ 31`, there exists a strictly positive, strictly log-concave sequence
   (with every non-degenerate `2 × 2` Toeplitz minor strictly positive, i.e., every `2 × 2`
   minor whose diagonal entries lie in `{0,…,n}`) whose polynomial `P_n^2(z)` has a zero
   `z ∈ ℂ` strictly in the open right half-plane `Re(z) > 0`.
6. **Small-Degree Strictly `PF_2` Disproof at `n = 15` (`karp_conjecture3_disproof_n15`):**
   At `n = 15` (`deg P_15 = 13`), the explicit two-digit strictly positive, strictly log-concave
   integer sequence `(1, 50, 51, 52, 53, 54, 55, 56, 56, 55, 54, 53, 52, 51, 50, 1)` satisfies
   `IsStrictlyPF2 15` and factors as `P_15^2(z) = 840 · (z+1)_7 · Q_15(z)` (`deg Q_15 = 6`),
   yielding a complex zero strictly in `Re(z) > 0`.
-/

namespace KarpConjecture3

/-! ## Section 1: Core Definitions -/

/-- Rising factorial (Pochhammer symbol) `(z)_k = z (z+1) ... (z+k-1)` with `(z)_0 = 1`. -/
def poch {R : Type*} [CommRing R] (z : R) : ℕ → R
  | 0 => 1
  | k + 1 => poch z k * (z + (k : R))

@[simp] lemma poch_zero {R : Type*} [CommRing R] (z : R) : poch z 0 = 1 := rfl

lemma poch_succ {R : Type*} [CommRing R] (z : R) (k : ℕ) :
    poch z (k + 1) = poch z k * (z + (k : R)) := rfl

lemma poch_one {R : Type*} [CommRing R] (z : R) : poch z 1 = z := by
  simp [poch]

lemma poch_succ_left {R : Type*} [CommRing R] (z : R) :
    ∀ k : ℕ, poch z (k + 1) = z * poch (z + 1) k
  | 0 => by simp [poch]
  | k + 1 => by
      rw [poch_succ, poch_succ_left z k, poch_succ]
      push_cast
      ring

lemma poch_add {R : Type*} [CommRing R] (z : R) (a : ℕ) :
    ∀ b : ℕ, poch z (a + b) = poch z a * poch (z + (a : R)) b
  | 0 => by simp [poch]
  | b + 1 => by
      rw [← Nat.add_assoc, poch_succ, poch_add z a b, poch_succ]
      push_cast
      ring

/-- Karp's `r × r` Toeplitz-Pochhammer matrix at indices `ks : Fin r → ℕ`. -/
def karpMatrix (r : ℕ) (ks : Fin r → ℕ) (z : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => poch (z + (((j : ℤ) - (i : ℤ) : ℤ) : ℂ)) (ks i)

/-- Karp's general higher-order Toeplitz-Pochhammer polynomial `P_n^r(z)` (arXiv:2312.07754v1). -/
noncomputable def karpPolyHigher (r n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ ks ∈ (Fintype.piFinset (fun _ : Fin r => Finset.range (n + 1))).filter
      (fun ks => ∑ i : Fin r, ks i = n),
    ((Nat.factorial n / ∏ i : Fin r, Nat.factorial (ks i) : ℕ) : ℂ) *
    (∏ i : Fin r, (f (ks i) : ℂ)) *
    (karpMatrix r ks z).det

/-- Karp's `r = 2` polynomial `P_n(z)` (arXiv:2312.07754v1). -/
def karpPoly (n : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    ((n.choose k : ℕ) : ℂ) * ((f k : ℂ) * (f (n - k) : ℂ)) *
      (poch z k * poch z (n - k) - poch (z + 1) k * poch (z - 1) (n - k))

/-- `P_n^2(z) = P_n(z)` identically for all `n`, `f`, and `z`. -/
theorem karpPolyHigher_two (n : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    karpPolyHigher 2 n f z = karpPoly n f z := by
  unfold karpPolyHigher karpPoly
  refine Finset.sum_bij (fun ks _ => ks 0) ?_ ?_ ?_ ?_
  · intro ks hks
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hks
    exact Finset.mem_range.mpr (hks.1 0)
  · intro ks₁ hks₁ ks₂ hks₂ heq
    simp only [Finset.mem_filter, Fin.sum_univ_two] at hks₁ hks₂
    ext i
    fin_cases i
    · exact heq
    · change ks₁ 1 = ks₂ 1
      have h1 := hks₁.2
      have h2 := hks₂.2
      omega
  · intro k hk
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨![k, n - k], ?_, rfl⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun i => ?_, by omega⟩
    fin_cases i
    · simp [hkle]
    · simp
  · intro ks hks
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_two] at hks
    have hks1 : ks 1 = n - ks 0 := by omega
    have hle : ks 0 ≤ n := by omega
    have hchoose : Nat.factorial n / (Nat.factorial (ks 0) * Nat.factorial (n - ks 0)) =
        n.choose (ks 0) :=
      (Nat.choose_eq_factorial_div_factorial hle).symm
    have hdet : (karpMatrix 2 ks z).det =
        poch z (ks 0) * poch z (n - ks 0) - poch (z + 1) (ks 0) * poch (z - 1) (n - ks 0) := by
      rw [Matrix.det_fin_two]
      simp only [karpMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, hks1,
        Nat.cast_zero, Nat.cast_one, sub_self, zero_sub, sub_zero,
        Int.cast_zero, Int.cast_one, Int.cast_neg, add_zero, ← sub_eq_add_neg]
    simp only [Fin.prod_univ_two, hks1, hchoose, hdet]

/-- Zero-padded Toeplitz entry `f_{i - j}` of a finite sequence `{f_k}_{k=0}^n`. -/
def toeplitzEntry (n : ℕ) (f : ℕ → ℝ) (i j : ℤ) : ℝ :=
  if 0 ≤ i - j ∧ i - j ≤ n then f (i - j).toNat else 0

/-- A finite sequence `{f_k}_{k=0}^n` is a Pólya frequency sequence of order 2 (`PF_2`)
iff all `1 × 1` and `2 × 2` minors of its infinite Toeplitz matrix `(f_{i-j})_{i,j ∈ ℤ}` are `≥ 0`. -/
def IsPF2 (n : ℕ) (f : ℕ → ℝ) : Prop :=
  (∀ i j : ℤ, 0 ≤ toeplitzEntry n f i j) ∧
  (∀ i₁ i₂ j₁ j₂ : ℤ, i₁ < i₂ → j₁ < j₂ →
    0 ≤ toeplitzEntry n f i₁ j₁ * toeplitzEntry n f i₂ j₂ -
        toeplitzEntry n f i₁ j₂ * toeplitzEntry n f i₂ j₁)

/-- Strict `PF_2`: `IsPF2`, strictly positive on `{0,…,n}`, strictly log-concave,
and every non-degenerate `2 × 2` Toeplitz minor (whenever both diagonal entries lie in
`{0,…,n}`, the exact condition under which the minor is not forced to zero by support) is `> 0`. -/
def IsStrictlyPF2 (n : ℕ) (f : ℕ → ℝ) : Prop :=
  IsPF2 n f ∧
  (∀ k ≤ n, 0 < f k) ∧
  (∀ k, 1 ≤ k → k < n → f (k - 1) * f (k + 1) < f k * f k) ∧
  (∀ i₁ i₂ j₁ j₂ : ℤ, i₁ < i₂ → j₁ < j₂ →
    0 ≤ i₁ - j₁ → i₁ - j₁ ≤ n → 0 ≤ i₂ - j₂ → i₂ - j₂ ≤ n →
    0 < toeplitzEntry n f i₁ j₁ * toeplitzEntry n f i₂ j₂ -
        toeplitzEntry n f i₁ j₂ * toeplitzEntry n f i₂ j₁)

/-- Hurwitz stability: all complex zeros lie in the open left half-plane `Re(z) < 0`. -/
def IsHurwitzStable (P : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, P z = 0 → z.re < 0

/-! ## Section 2: Log-Concavity Implies Exact Matrix-Minor `PF_2` -/

private lemma ratio_antitone_of_logConcave {n : ℕ} {f : ℕ → ℝ}
    (hpos : ∀ k ≤ n, 0 < f k)
    (hlc : ∀ k, 1 ≤ k → k < n → f (k - 1) * f (k + 1) ≤ f k * f k) :
    ∀ a b, a ≤ b → b < n → f (b + 1) / f b ≤ f (a + 1) / f a := by
  intro a b hab hbn
  induction hab with
  | refl => exact le_rfl
  | @step m ham ih =>
      have hstep : f (m + 2) / f (m + 1) ≤ f (m + 1) / f m := by
        rw [div_le_div_iff₀ (hpos (m + 1) (by omega)) (hpos m (by omega))]
        have h := hlc (m + 1) (by omega) hbn
        simpa [mul_comm] using h
      exact le_trans hstep (ih (by omega))

private lemma ratio_strictAnti_of_strictLogConcave {n : ℕ} {f : ℕ → ℝ}
    (hpos : ∀ k ≤ n, 0 < f k)
    (hlc : ∀ k, 1 ≤ k → k < n → f (k - 1) * f (k + 1) < f k * f k) :
    ∀ a b, a < b → b < n → f (b + 1) / f b < f (a + 1) / f a := by
  intro a b hab hbn
  induction hab with
  | refl =>
      rw [div_lt_div_iff₀ (hpos (a + 1) (by omega)) (hpos a (by omega))]
      have h := hlc (a + 1) (by omega) hbn
      simpa [mul_comm] using h
  | @step m ham ih =>
      have hstep : f (m + 2) / f (m + 1) < f (m + 1) / f m := by
        rw [div_lt_div_iff₀ (hpos (m + 1) (by omega)) (hpos m (by omega))]
        have h := hlc (m + 1) (by omega) hbn
        simpa [mul_comm] using h
      exact lt_trans hstep (ih (by omega))

private lemma prod_ratio_eq_div {n : ℕ} {f : ℕ → ℝ} (hpos : ∀ k ≤ n, 0 < f k) :
    ∀ c s, c + s ≤ n → (∏ t ∈ Finset.range s, (f (c + t + 1) / f (c + t))) = f (c + s) / f c
  | c, 0, hcn => by
      simp [div_self (ne_of_gt (hpos c hcn))]
  | c, s + 1, hcn => by
      rw [Finset.prod_range_succ, prod_ratio_eq_div hpos c s (by omega)]
      have hcs : f (c + s) ≠ 0 := ne_of_gt (hpos (c + s) (by omega))
      have hc : f c ≠ 0 := ne_of_gt (hpos c (by omega))
      have hassoc : c + (s + 1) = c + s + 1 := by omega
      rw [hassoc]
      field_simp [hcs, hc]

private lemma prod_range_le {s : ℕ} {a b : ℕ → ℝ}
    (h0 : ∀ t < s, 0 ≤ a t) (hle : ∀ t < s, a t ≤ b t) :
    (∏ t ∈ Finset.range s, a t) ≤ (∏ t ∈ Finset.range s, b t) := by
  induction s with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hprod0 : 0 ≤ ∏ t ∈ Finset.range k, a t :=
        Finset.prod_nonneg (fun t ht => h0 t (by have := Finset.mem_range.mp ht; omega))
      exact mul_le_mul (ih (fun t ht => h0 t (by omega)) (fun t ht => hle t (by omega)))
        (hle k (by omega)) (h0 k (by omega)) (le_trans hprod0 (ih (fun t ht => h0 t (by omega))
          (fun t ht => hle t (by omega))))

private lemma prod_range_lt {s : ℕ} {a b : ℕ → ℝ} (hs : 0 < s)
    (h0 : ∀ t < s, 0 < a t) (hlt : ∀ t < s, a t < b t) :
    (∏ t ∈ Finset.range s, a t) < (∏ t ∈ Finset.range s, b t) := by
  induction s with
  | zero => omega
  | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      cases k with
      | zero => simpa using hlt 0 (by omega)
      | succ m =>
          have ha_prod : 0 < ∏ t ∈ Finset.range (m + 1), a t :=
            Finset.prod_pos (fun t ht => h0 t (by have := Finset.mem_range.mp ht; omega))
          have hih := ih (by omega) (fun t ht => h0 t (by omega)) (fun t ht => hlt t (by omega))
          exact mul_lt_mul'' hih (hlt (m + 1) (by omega)) (le_of_lt ha_prod)
            (le_of_lt (h0 (m + 1) (by omega)))

theorem isPF2_of_pos_logConcave {n : ℕ} {f : ℕ → ℝ}
    (hpos : ∀ k ≤ n, 0 < f k)
    (hlc : ∀ k, 1 ≤ k → k < n → f (k - 1) * f (k + 1) ≤ f k * f k) :
    IsPF2 n f := by
  constructor
  · intro i j
    unfold toeplitzEntry
    split_ifs with h
    · exact le_of_lt (hpos _ (by omega))
    · exact le_rfl
  · intro i₁ i₂ j₁ j₂ hi hj
    by_cases hbound : 0 ≤ i₁ - j₂ ∧ i₂ - j₁ ≤ (n : ℤ)
    · have hc : 0 ≤ i₁ - j₂ := hbound.1
      have hb : i₂ - j₁ ≤ n := hbound.2
      have h11 : 0 ≤ i₁ - j₁ ∧ i₁ - j₁ ≤ n := by omega
      have h22 : 0 ≤ i₂ - j₂ ∧ i₂ - j₂ ≤ n := by omega
      have h12 : 0 ≤ i₁ - j₂ ∧ i₁ - j₂ ≤ n := by omega
      have h21 : 0 ≤ i₂ - j₁ ∧ i₂ - j₁ ≤ n := by omega
      simp only [toeplitzEntry, h11, h22, h12, h21, and_self, ↓reduceIte]
      set c := (i₁ - j₂).toNat
      set d := (i₂ - j₂).toNat
      set s := (j₂ - j₁).toNat
      have ha_eq : (i₁ - j₁).toNat = c + s := by omega
      have hb_eq : (i₂ - j₁).toNat = d + s := by omega
      have hcd : c ≤ d := by omega
      have hds : d + s ≤ n := by omega
      rw [ha_eq, hb_eq, sub_nonneg]
      have hprod :
          (∏ t ∈ Finset.range s, (f (d + t + 1) / f (d + t))) ≤
          (∏ t ∈ Finset.range s, (f (c + t + 1) / f (c + t))) := by
        refine prod_range_le (fun t ht => ?_) (fun t ht => ?_)
        · exact le_of_lt (div_pos (hpos _ (by omega)) (hpos _ (by omega)))
        · exact ratio_antitone_of_logConcave hpos hlc (c + t) (d + t) (by omega) (by omega)
      rw [prod_ratio_eq_div hpos d s hds, prod_ratio_eq_div hpos c s (by omega)] at hprod
      rw [div_le_div_iff₀ (hpos d (by omega)) (hpos c (by omega))] at hprod
      linarith
    · have hzero : toeplitzEntry n f i₁ j₂ * toeplitzEntry n f i₂ j₁ = 0 := by
        unfold toeplitzEntry
        by_cases h1 : 0 ≤ i₁ - j₂
        · have h2 : ¬ (0 ≤ i₂ - j₁ ∧ i₂ - j₁ ≤ (n : ℤ)) := fun h => hbound ⟨h1, h.2⟩
          rw [ite_eq_right h2, mul_zero]
        · have h2 : ¬ (0 ≤ i₁ - j₂ ∧ i₁ - j₂ ≤ (n : ℤ)) := fun h => h1 h.1
          rw [ite_eq_right h2, zero_mul]
      rw [hzero, sub_zero]
      have hnonneg : ∀ i j, 0 ≤ toeplitzEntry n f i j := by
        intro i j; unfold toeplitzEntry; split_ifs with h
        · exact le_of_lt (hpos _ (by omega))
        · exact le_rfl
      exact mul_nonneg (hnonneg i₁ j₁) (hnonneg i₂ j₂)

/-- Every `2 × 2` Toeplitz minor whose diagonal entries do not both lie in `{0,…,n}`
vanishes identically for every sequence `f`, confirming that `0 ≤ i₁ - j₁ ≤ n` and
`0 ≤ i₂ - j₂ ≤ n` is the exact non-degeneracy condition for finite `{0,…,n}`-supported sequences. -/
theorem toeplitz_minor_eq_zero_of_degenerate (n : ℕ) (f : ℕ → ℝ)
    (i₁ i₂ j₁ j₂ : ℤ) (hi : i₁ < i₂) (hj : j₁ < j₂)
    (hdeg : ¬ (0 ≤ i₁ - j₁ ∧ i₁ - j₁ ≤ n ∧ 0 ≤ i₂ - j₂ ∧ i₂ - j₂ ≤ n)) :
    toeplitzEntry n f i₁ j₁ * toeplitzEntry n f i₂ j₂ -
      toeplitzEntry n f i₁ j₂ * toeplitzEntry n f i₂ j₁ = 0 := by
  have hdiag : toeplitzEntry n f i₁ j₁ * toeplitzEntry n f i₂ j₂ = 0 := by
    unfold toeplitzEntry
    by_cases h1 : 0 ≤ i₁ - j₁ ∧ i₁ - j₁ ≤ (n : ℤ)
    · have h2 : ¬ (0 ≤ i₂ - j₂ ∧ i₂ - j₂ ≤ (n : ℤ)) := fun h => hdeg ⟨h1.1, h1.2, h.1, h.2⟩
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  have hoff : toeplitzEntry n f i₁ j₂ * toeplitzEntry n f i₂ j₁ = 0 := by
    unfold toeplitzEntry
    by_cases h1 : 0 ≤ i₁ - j₂ ∧ i₁ - j₂ ≤ (n : ℤ)
    · have h2 : ¬ (0 ≤ i₂ - j₁ ∧ i₂ - j₁ ≤ (n : ℤ)) := by
        intro h2
        apply hdeg
        omega
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  rw [hdiag, hoff, sub_zero]

theorem isStrictlyPF2_of_pos_strictLogConcave {n : ℕ} {f : ℕ → ℝ}
    (hpos : ∀ k ≤ n, 0 < f k)
    (hlc : ∀ k, 1 ≤ k → k < n → f (k - 1) * f (k + 1) < f k * f k) :
    IsStrictlyPF2 n f := by
  refine ⟨isPF2_of_pos_logConcave hpos (fun k h1 h2 => le_of_lt (hlc k h1 h2)), hpos, hlc, ?_⟩
  intro i₁ i₂ j₁ j₂ hi hj h11_lo h11_hi h22_lo h22_hi
  by_cases hbound : 0 ≤ i₁ - j₂ ∧ i₂ - j₁ ≤ (n : ℤ)
  · have hc : 0 ≤ i₁ - j₂ := hbound.1
    have hb : i₂ - j₁ ≤ n := hbound.2
    have h11 : 0 ≤ i₁ - j₁ ∧ i₁ - j₁ ≤ n := ⟨h11_lo, h11_hi⟩
    have h22 : 0 ≤ i₂ - j₂ ∧ i₂ - j₂ ≤ n := ⟨h22_lo, h22_hi⟩
    have h12 : 0 ≤ i₁ - j₂ ∧ i₁ - j₂ ≤ n := by omega
    have h21 : 0 ≤ i₂ - j₁ ∧ i₂ - j₁ ≤ n := by omega
    simp only [toeplitzEntry, h11, h22, h12, h21, and_self, ↓reduceIte]
    set c := (i₁ - j₂).toNat
    set d := (i₂ - j₂).toNat
    set s := (j₂ - j₁).toNat
    have ha_eq : (i₁ - j₁).toNat = c + s := by omega
    have hb_eq : (i₂ - j₁).toNat = d + s := by omega
    have hcd : c < d := by omega
    have hspos : 0 < s := by omega
    have hds : d + s ≤ n := by omega
    rw [ha_eq, hb_eq, sub_pos]
    have hprod :
        (∏ t ∈ Finset.range s, (f (d + t + 1) / f (d + t))) <
        (∏ t ∈ Finset.range s, (f (c + t + 1) / f (c + t))) := by
      refine prod_range_lt hspos (fun t ht => ?_) (fun t ht => ?_)
      · exact div_pos (hpos _ (by omega)) (hpos _ (by omega))
      · exact ratio_strictAnti_of_strictLogConcave hpos hlc (c + t) (d + t) (by omega) (by omega)
    rw [prod_ratio_eq_div hpos d s hds, prod_ratio_eq_div hpos c s (by omega)] at hprod
    rw [div_lt_div_iff₀ (hpos d (by omega)) (hpos c (by omega))] at hprod
    linarith
  · have hzero : toeplitzEntry n f i₁ j₂ * toeplitzEntry n f i₂ j₁ = 0 := by
      unfold toeplitzEntry
      by_cases h1 : 0 ≤ i₁ - j₂
      · have h2 : ¬ (0 ≤ i₂ - j₁ ∧ i₂ - j₁ ≤ (n : ℤ)) := fun h => hbound ⟨h1, h.2⟩
        rw [ite_eq_right h2, mul_zero]
      · have h2 : ¬ (0 ≤ i₁ - j₂ ∧ i₁ - j₂ ≤ (n : ℤ)) := fun h => h1 h.1
        rw [ite_eq_right h2, zero_mul]
    have h11 : 0 ≤ i₁ - j₁ ∧ i₁ - j₁ ≤ (n : ℤ) := ⟨h11_lo, h11_hi⟩
    have h22 : 0 ≤ i₂ - j₂ ∧ i₂ - j₂ ≤ (n : ℤ) := ⟨h22_lo, h22_hi⟩
    rw [hzero, sub_zero]
    simp only [toeplitzEntry, h11, h22, and_self, ↓reduceIte]
    exact mul_pos (hpos _ (by omega)) (hpos _ (by omega))

/-! ## Section 3: Exact Ballot-Pochhammer Decomposition (Theorem 1) -/

/-- Ballot-type integer coefficient `C_{n,m}`. -/
def ballotCoeff (n m : ℕ) : ℕ :=
  if m = 0 then 0
  else if m = 1 then n * (n - 1)
  else n * (n - 1) * ((n - 2).choose (m - 1) - (n - 2).choose (m - 2))

/-- Exact factored step polynomial `S_{n,m}(z)`. -/
def stepPoly (n m : ℕ) (z : ℂ) : ℂ :=
  if m = 0 then 0
  else if m = 1 then (ballotCoeff n 1 : ℂ) * poch (z + 1) (n - 2)
  else (ballotCoeff n m : ℂ) * poch z (n - m) * poch (z + 1) (m - 2)

private lemma choose_mul_sub_le (n m : ℕ) (hm : 2 ≤ m) (h2m : 2 * m ≤ n) :
    (n - 2).choose (m - 2) ≤ (n - 2).choose (m - 1) := by
  have h1 : (n - 2).choose (m - 1) * (m - 1) = (n - 2).choose (m - 2) * (n - m) := by
    have h := Nat.choose_succ_right_eq (n - 2) (m - 2)
    have hsub1 : m - 2 + 1 = m - 1 := by omega
    have hsub2 : n - 2 - (m - 2) = n - m := by omega
    rw [hsub1, hsub2] at h
    exact h
  have hle : m - 1 ≤ n - m := by omega
  have hpos : 0 < m - 1 := by omega
  nlinarith

private lemma ballotCoeff_pos (n m : ℕ) (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    0 < ballotCoeff n m := by
  by_cases hm1 : m = 1
  · subst hm1
    simp only [ballotCoeff, one_ne_zero, ↓reduceIte]
    exact Nat.mul_pos (by omega) (by omega)
  · have hm2 : 2 ≤ m := by omega
    simp only [ballotCoeff, show m ≠ 0 by omega, hm1, ↓reduceIte]
    have h1 : (n - 2).choose (m - 1) * (m - 1) = (n - 2).choose (m - 2) * (n - m) := by
      have h := Nat.choose_succ_right_eq (n - 2) (m - 2)
      have hsub1 : m - 2 + 1 = m - 1 := by omega
      have hsub2 : n - 2 - (m - 2) = n - m := by omega
      rw [hsub1, hsub2] at h
      exact h
    have hpos_c : 0 < (n - 2).choose (m - 2) := Nat.choose_pos (by omega)
    have hlt_sub : (n - 2).choose (m - 2) < (n - 2).choose (m - 1) := by
      have hlt : m - 1 < n - m := by omega
      nlinarith
    have h1_pos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.mul_pos h1_pos (Nat.sub_pos_of_lt hlt_sub)

private lemma ballotCoeff_cast (n m : ℕ) (hm : 2 ≤ m) (h2m : 2 * m ≤ n) :
    (ballotCoeff n m : ℂ) =
      (n : ℂ) * ((n : ℂ) - 1) * (((n - 2).choose (m - 1) : ℂ) - ((n - 2).choose (m - 2) : ℂ)) := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have hle := choose_mul_sub_le n m hm h2m
  have hn1 : 1 ≤ n := by omega
  simp only [ballotCoeff, hm0, hm1, ↓reduceIte]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_sub hle]
  simp

private lemma ballotCoeff_odd_mid (n m : ℕ) (hm : 2 ≤ m) (hmid : 2 * m = n + 1) :
    ballotCoeff n m = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  simp only [ballotCoeff, hm0, hm1, ↓reduceIte]
  have hsymm : (n - 2).choose (m - 1) = (n - 2).choose (m - 2) := by
    rw [← Nat.choose_symm (by omega : m - 2 ≤ n - 2)]
    congr 1; omega
  rw [hsymm, Nat.sub_self, mul_zero]

private lemma succ_mul_choose_eq' : ∀ n k : ℕ,
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)
  | 0, 0 => by decide
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt]
  | n + 1, 0 => by rw [Nat.choose_zero_right, Nat.choose_one_right]
  | n + 1, k + 1 => by
      have ih1 := succ_mul_choose_eq' n k
      have ih2 := succ_mul_choose_eq' n (k + 1)
      have h1 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      have h2 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
        Nat.choose_succ_succ n k
      nlinarith

private lemma choose_mul_pair_left (n m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    n.choose m * m * (m - 1) = n * (n - 1) * (n - 2).choose (m - 2) := by
  have h1 : n * (n - 1).choose (m - 1) = n.choose m * m := by
    have h := succ_mul_choose_eq' (n - 1) (m - 1)
    have hn1 : n - 1 + 1 = n := by omega
    have hm1 : m - 1 + 1 = m := by omega
    rw [hn1, hm1] at h
    linarith
  have h2 : (n - 1) * (n - 2).choose (m - 2) = (n - 1).choose (m - 1) * (m - 1) := by
    have h := succ_mul_choose_eq' (n - 2) (m - 2)
    have hn2 : n - 2 + 1 = n - 1 := by omega
    have hm2 : m - 2 + 1 = m - 1 := by omega
    rw [hn2, hm2] at h
    linarith
  calc n.choose m * m * (m - 1)
      = n * (n - 1).choose (m - 1) * (m - 1) := by rw [← h1]
    _ = n * ((n - 1).choose (m - 1) * (m - 1)) := by ring
    _ = n * ((n - 1) * (n - 2).choose (m - 2)) := by rw [h2]
    _ = n * (n - 1) * (n - 2).choose (m - 2) := by ring

private lemma choose_mul_pair_right (n m : ℕ) (hmn : m + 2 ≤ n) :
    n.choose m * (n - m) * (n - m - 1) = n * (n - 1) * (n - 2).choose m := by
  have hsymm1 : n.choose m = n.choose (n - m) := (Nat.choose_symm (by omega)).symm
  have hsymm2 : (n - 2).choose m = (n - 2).choose (n - m - 2) := by
    rw [← Nat.choose_symm (by omega : m ≤ n - 2)]
    congr 1; omega
  rw [hsymm1, hsymm2]
  exact choose_mul_pair_left n (n - m) (by omega) (by omega)

private lemma choose_mul_pair_mid (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    n.choose m * m * (n - m) = n * (n - 1) * (n - 2).choose (m - 1) := by
  have h1 : n * (n - 1).choose (m - 1) = n.choose m * m := by
    have h := succ_mul_choose_eq' (n - 1) (m - 1)
    have hn1 : n - 1 + 1 = n := by omega
    have hm1 : m - 1 + 1 = m := by omega
    rw [hn1, hm1] at h
    linarith
  have h2 : (n - 1) * (n - 2).choose (m - 1) = (n - 1).choose (m - 1) * (n - m) := by
    have h := succ_mul_choose_eq' (n - 2) (n - m - 1)
    have hn2 : n - 2 + 1 = n - 1 := by omega
    have hnm : n - m - 1 + 1 = n - m := by omega
    rw [hn2, hnm] at h
    have hs1 : (n - 2).choose (n - m - 1) = (n - 2).choose (m - 1) := by
      rw [← Nat.choose_symm (by omega : m - 1 ≤ n - 2)]; congr 1; omega
    have hs2 : (n - 1).choose (n - m) = (n - 1).choose (m - 1) := by
      rw [← Nat.choose_symm (by omega : m - 1 ≤ n - 1)]; congr 1; omega
    rw [hs1, hs2] at h
    linarith
  calc n.choose m * m * (n - m)
      = n * (n - 1).choose (m - 1) * (n - m) := by rw [← h1]
    _ = n * ((n - 1).choose (m - 1) * (n - m)) := by ring
    _ = n * ((n - 1) * (n - 2).choose (m - 1)) := by rw [h2]
    _ = n * (n - 1) * (n - 2).choose (m - 1) := by ring

private lemma pair_term_zero (n : ℕ) (hn : 2 ≤ n) (z : ℂ) :
    ((n.choose 0 : ℕ) : ℂ) *
      ((poch z 0 * poch z n - poch (z + 1) 0 * poch (z - 1) n) +
       (poch z n * poch z 0 - poch (z + 1) n * poch (z - 1) 0)) =
    stepPoly n 0 z - stepPoly n 1 z := by
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, poch_zero, mul_one,
    stepPoly, ballotCoeff, one_ne_zero, ↓reduceIte, zero_sub]
  have h1 : poch z n = z * poch (z + 1) (n - 2) * (z + ((n - 1 : ℕ) : ℂ)) := by
    have : n = (n - 2 + 1) + 1 := by omega
    conv_lhs => rw [this, poch_succ, poch_succ_left]
    have hsub : n - 2 + 1 = n - 1 := by omega
    rw [hsub]
  have h2 : poch (z - 1) n = (z - 1) * z * poch (z + 1) (n - 2) := by
    have : n = (n - 2 + 1) + 1 := by omega
    conv_lhs => rw [this, poch_succ_left, poch_succ_left]
    have hsub : z - 1 + 1 = z := by ring
    rw [hsub, mul_assoc]
  have h3 : poch (z + 1) n = poch (z + 1) (n - 2) * (z + ((n - 1 : ℕ) : ℂ)) * (z + (n : ℂ)) := by
    have : n = (n - 2 + 1) + 1 := by omega
    conv_lhs => rw [this, poch_succ, poch_succ]
    have hsub1 : (z + 1) + ((n - 2 : ℕ) : ℂ) = z + ((n - 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; ring
    have hsub2 : (z + 1) + ((n - 2 + 1 : ℕ) : ℂ) = z + (n : ℂ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ n)]
      push_cast; ring
    rw [hsub1, hsub2]
  rw [h1, h2, h3]
  have hn_cast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  simp only [Nat.cast_mul, hn_cast]
  ring

private lemma pair_term_one (n : ℕ) (hn : 3 ≤ n) (z : ℂ) :
    ((n.choose 1 : ℕ) : ℂ) *
      ((poch z 1 * poch z (n - 1) - poch (z + 1) 1 * poch (z - 1) (n - 1)) +
       (poch z (n - 1) * poch z 1 - poch (z + 1) (n - 1) * poch (z - 1) 1)) =
    stepPoly n 1 z - stepPoly n 2 z := by
  have hchoose1 : n.choose 1 = n := Nat.choose_one_right n
  have hbal1 : ballotCoeff n 1 = n * (n - 1) := by simp [ballotCoeff]
  have hbal2 : (ballotCoeff n 2 : ℂ) = (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 3) := by
    have hbal2_nat : ballotCoeff n 2 = n * (n - 1) * (n - 3) := by
      simp only [ballotCoeff, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      have h21 : 2 - 1 = 1 := rfl
      have h22 : 2 - 2 = 0 := rfl
      rw [h21, h22, Nat.choose_one_right, Nat.choose_zero_right]
      have hsub : n - 2 - 1 = n - 3 := by omega
      rw [hsub]
    rw [hbal2_nat, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n)]
    push_cast; ring
  rw [hchoose1]
  simp only [stepPoly, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero, ↓reduceIte,
    hbal1, hbal2, Nat.sub_self, poch_zero, mul_one, poch_one]
  have hp_n1 : poch z (n - 1) = z * poch (z + 1) (n - 3) * (z + ((n - 2 : ℕ) : ℂ)) := by
    have : n - 1 = (n - 3 + 1) + 1 := by omega
    conv_lhs => rw [this, poch_succ_left, poch_succ]
    have hsub : (z + 1) + ((n - 3 : ℕ) : ℂ) = z + ((n - 2 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]; norm_num; ring
    rw [hsub, mul_assoc]
  have hp_m1 : poch (z - 1) (n - 1) = (z - 1) * z * poch (z + 1) (n - 3) := by
    have : n - 1 = (n - 3 + 1) + 1 := by omega
    conv_lhs => rw [this, poch_succ_left, poch_succ_left]
    have hsub : z - 1 + 1 = z := by ring
    rw [hsub, mul_assoc]
  have hp_p1 : poch (z + 1) (n - 1) =
      poch (z + 1) (n - 3) * (z + ((n - 2 : ℕ) : ℂ)) * (z + ((n - 1 : ℕ) : ℂ)) := by
    have : n - 1 = (n - 3 + 1) + 1 := by omega
    conv_lhs => rw [this, poch_succ, poch_succ]
    have hsub1 : (z + 1) + ((n - 3 : ℕ) : ℂ) = z + ((n - 2 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]; norm_num; ring
    have hsub2 : (z + 1) + ((n - 3 + 1 : ℕ) : ℂ) = z + ((n - 1 : ℕ) : ℂ) := by
      push_cast [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]; ring
    rw [hsub1, hsub2]
  have hp_n2 : poch (z + 1) (n - 2) = poch (z + 1) (n - 3) * (z + ((n - 2 : ℕ) : ℂ)) := by
    have : n - 2 = (n - 3) + 1 := by omega
    conv_lhs => rw [this, poch_succ]
    have hsub : (z + 1) + ((n - 3 : ℕ) : ℂ) = z + ((n - 2 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]; norm_num; ring
    rw [hsub]
  have hp_zn2 : poch z (n - 2) = z * poch (z + 1) (n - 3) := by
    have : n - 2 = (n - 3) + 1 := by omega
    conv_lhs => rw [this, poch_succ_left]
  rw [hp_n1, hp_m1, hp_p1, hp_n2, hp_zn2]
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
  norm_num
  ring

private lemma pair_term_ge_two (n m : ℕ) (hm : 2 ≤ m) (h2m : 2 * m < n) (z : ℂ) :
    ((n.choose m : ℕ) : ℂ) *
      ((poch z m * poch z (n - m) - poch (z + 1) m * poch (z - 1) (n - m)) +
       (poch z (n - m) * poch z m - poch (z + 1) (n - m) * poch (z - 1) m)) =
    stepPoly n m z - stepPoly n (m + 1) z := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have hm1_0 : m + 1 ≠ 0 := by omega
  have hm1_1 : m + 1 ≠ 1 := by omega
  have h_zm : poch z m = z * poch (z + 1) (m - 2) * (z + ((m - 1 : ℕ) : ℂ)) := by
    have : m = (m - 2 + 1) + 1 := by omega
    conv_lhs => rw [this, poch_succ_left, poch_succ]
    have hsub : (z + 1) + ((m - 2 : ℕ) : ℂ) = z + ((m - 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 1 ≤ m)]; norm_num; ring
    rw [hsub, mul_assoc]
  have h_znm : poch z (n - m) = poch z (n - m - 1) * (z + ((n - m - 1 : ℕ) : ℂ)) := by
    have : n - m = (n - m - 1) + 1 := by omega
    conv_lhs => rw [this, poch_succ]
  have h_zp1m : poch (z + 1) m =
      poch (z + 1) (m - 2) * (z + ((m - 1 : ℕ) : ℂ)) * (z + (m : ℂ)) := by
    have : m = (m - 2 + 1) + 1 := by omega
    conv_lhs => rw [this, poch_succ, poch_succ]
    have hsub1 : (z + 1) + ((m - 2 : ℕ) : ℂ) = z + ((m - 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 1 ≤ m)]; norm_num; ring
    have hsub2 : (z + 1) + ((m - 2 + 1 : ℕ) : ℂ) = z + (m : ℂ) := by
      push_cast [Nat.cast_sub (by omega : 2 ≤ m)]; ring
    rw [hsub1, hsub2]
  have h_zm1nm : poch (z - 1) (n - m) = (z - 1) * poch z (n - m - 1) := by
    have : n - m = (n - m - 1) + 1 := by omega
    conv_lhs => rw [this, poch_succ_left]
    have hsub : z - 1 + 1 = z := by ring
    rw [hsub]
  have h_zp1nm_zm1m : poch (z + 1) (n - m) * poch (z - 1) m =
      poch z (n - m - 1) * poch (z + 1) (m - 2) *
        ((z - 1) * (z + ((n - m - 1 : ℕ) : ℂ)) * (z + ((n - m : ℕ) : ℂ))) := by
    have h1 : poch (z + 1) (n - m) =
        poch (z + 1) (n - m - 2) * (z + ((n - m - 1 : ℕ) : ℂ)) * (z + ((n - m : ℕ) : ℂ)) := by
      have : n - m = (n - m - 2 + 1) + 1 := by omega
      conv_lhs => rw [this, poch_succ, poch_succ]
      have hs1 : (z + 1) + ((n - m - 2 : ℕ) : ℂ) = z + ((n - m - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ n - m), Nat.cast_sub (by omega : 1 ≤ n - m)]
        push_cast; ring
      have hs2 : (z + 1) + ((n - m - 2 + 1 : ℕ) : ℂ) = z + ((n - m : ℕ) : ℂ) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ n - m)]
        push_cast; ring
      rw [hs1, hs2]
    have h2 : poch (z - 1) m = (z - 1) * z * poch (z + 1) (m - 2) := by
      have : m = (m - 2 + 1) + 1 := by omega
      conv_lhs => rw [this, poch_succ_left, poch_succ_left]
      have hsub : z - 1 + 1 = z := by ring
      rw [hsub, mul_assoc]
    have h3 : z * poch (z + 1) (n - m - 2) = poch z (n - m - 1) := by
      have : n - m - 1 = (n - m - 2) + 1 := by omega
      conv_rhs => rw [this, poch_succ_left]
    rw [h1, h2]
    calc poch (z + 1) (n - m - 2) * (z + ((n - m - 1 : ℕ) : ℂ)) * (z + ((n - m : ℕ) : ℂ)) *
            ((z - 1) * z * poch (z + 1) (m - 2))
        = (z * poch (z + 1) (n - m - 2)) * poch (z + 1) (m - 2) *
            ((z - 1) * (z + ((n - m - 1 : ℕ) : ℂ)) * (z + ((n - m : ℕ) : ℂ))) := by ring
      _ = _ := by rw [h3]
  have h_rhs_m1 : poch (z + 1) (m + 1 - 2) = poch (z + 1) (m - 2) * (z + ((m - 1 : ℕ) : ℂ)) := by
    have : m + 1 - 2 = (m - 2) + 1 := by omega
    rw [this, poch_succ]
    have hs : (z + 1) + ((m - 2 : ℕ) : ℂ) = z + ((m - 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 1 ≤ m)]; norm_num; ring
    rw [hs]
  have h_sub_nm1 : n - (m + 1) = n - m - 1 := by omega
  simp only [stepPoly, hm0, hm1, hm1_0, hm1_1, ↓reduceIte, h_sub_nm1, h_rhs_m1]
  rw [h_zm, h_znm, h_zp1m, h_zm1nm, h_zp1nm_zm1m]
  have hB1 : ((n.choose m : ℕ) : ℂ) * (m : ℂ) * ((m : ℂ) - 1) =
      (n : ℂ) * ((n : ℂ) - 1) * (((n - 2).choose (m - 2) : ℕ) : ℂ) := by
    have h := congrArg (Nat.cast (R := ℂ)) (choose_mul_pair_left n m hm (by omega))
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one] at h
    exact h
  have hB2 : ((n.choose m : ℕ) : ℂ) * (m : ℂ) * ((n : ℂ) - (m : ℂ)) =
      (n : ℂ) * ((n : ℂ) - 1) * (((n - 2).choose (m - 1) : ℕ) : ℂ) := by
    have h := congrArg (Nat.cast (R := ℂ)) (choose_mul_pair_mid n m (by omega) (by omega))
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : m ≤ n), Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one] at h
    exact h
  have hB3 : ((n.choose m : ℕ) : ℂ) * ((n : ℂ) - (m : ℂ)) * ((n : ℂ) - (m : ℂ) - 1) =
      (n : ℂ) * ((n : ℂ) - 1) * (((n - 2).choose m : ℕ) : ℂ) := by
    have h := congrArg (Nat.cast (R := ℂ)) (choose_mul_pair_right n m (by omega))
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : m ≤ n),
      Nat.cast_sub (by omega : 1 ≤ n - m), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
    exact h
  have h_bal_m : (ballotCoeff n m : ℂ) =
      (n : ℂ) * ((n : ℂ) - 1) * (((n - 2).choose (m - 1) : ℂ) - ((n - 2).choose (m - 2) : ℂ)) :=
    ballotCoeff_cast n m hm (by omega)
  have h_bal_m1 : (ballotCoeff n (m + 1) : ℂ) =
      (n : ℂ) * ((n : ℂ) - 1) * (((n - 2).choose m : ℂ) - ((n - 2).choose (m - 1) : ℂ)) := by
    by_cases hle : 2 * (m + 1) ≤ n
    · simpa [Nat.add_sub_cancel] using ballotCoeff_cast n (m + 1) (by omega) hle
    · have hmid : 2 * (m + 1) = n + 1 := by omega
      have h0 := ballotCoeff_odd_mid n (m + 1) (by omega) hmid
      have hsymm : (n - 2).choose m = (n - 2).choose (m - 1) := by
        rw [← Nat.choose_symm (by omega : m - 1 ≤ n - 2)]; congr 1; omega
      rw [h0, hsymm]; simp
  rw [h_bal_m, h_bal_m1]
  have hA1 : (((n - 2).choose (m - 1) : ℕ) : ℂ) * ((n : ℂ) - (m : ℂ) - 1) =
      (((n - 2).choose m : ℕ) : ℂ) * (m : ℂ) := by
    have h := Nat.choose_succ_right_eq (n - 2) (m - 1)
    have hs1 : m - 1 + 1 = m := by omega
    have hs2 : n - 2 - (m - 1) = n - m - 1 := by omega
    rw [hs1, hs2] at h
    have hc := congrArg (Nat.cast (R := ℂ)) h
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n - m),
      Nat.cast_sub (by omega : m ≤ n), Nat.cast_one] at hc
    exact hc.symm
  have hA2 : (((n - 2).choose (m - 1) : ℕ) : ℂ) * ((m : ℂ) - 1) =
      (((n - 2).choose (m - 2) : ℕ) : ℂ) * ((n : ℂ) - (m : ℂ)) := by
    have h := Nat.choose_succ_right_eq (n - 2) (m - 2)
    have hs1 : m - 2 + 1 = m - 1 := by omega
    have hs2 : n - 2 - (m - 2) = n - m := by omega
    rw [hs1, hs2] at h
    have hc := congrArg (Nat.cast (R := ℂ)) h
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m),
      Nat.cast_sub (by omega : m ≤ n), Nat.cast_one] at hc
    exact hc
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : m ≤ n),
    Nat.cast_sub (by omega : 1 ≤ n - m)]
  simp only [Nat.cast_sub (by omega : m ≤ n), Nat.cast_one]
  set P := poch z (n - m - 1) * poch (z + 1) (m - 2)
  have h_lin :
      ((n.choose m : ℕ) : ℂ) *
        (2 * z * (z + ((m : ℂ) - 1)) * (z + ((n : ℂ) - (m : ℂ) - 1))
         - (z - 1) * (z + ((m : ℂ) - 1)) * (z + (m : ℂ))
         - (z - 1) * (z + ((n : ℂ) - (m : ℂ) - 1)) * (z + ((n : ℂ) - (m : ℂ)))) =
      (n : ℂ) * ((n : ℂ) - 1) *
        ((((n - 2).choose (m - 1) : ℂ) - ((n - 2).choose (m - 2) : ℂ)) *
            (z + ((n : ℂ) - (m : ℂ) - 1))
         - (((n - 2).choose m : ℂ) - ((n - 2).choose (m - 1) : ℂ)) *
            (z + ((m : ℂ) - 1))) := by
    linear_combination
      -(z - 1) * hB1 + 2 * z * hB2 - (z - 1) * hB3
      - (n : ℂ) * ((n : ℂ) - 1) * hA1 - (n : ℂ) * ((n : ℂ) - 1) * hA2
  calc ((n.choose m : ℕ) : ℂ) *
        (z * poch (z + 1) (m - 2) * (z + ((m : ℂ) - 1)) *
            (poch z (n - m - 1) * (z + ((n : ℂ) - (m : ℂ) - 1))) -
          poch (z + 1) (m - 2) * (z + ((m : ℂ) - 1)) * (z + (m : ℂ)) *
            ((z - 1) * poch z (n - m - 1)) +
         (poch z (n - m - 1) * (z + ((n : ℂ) - (m : ℂ) - 1)) *
            (z * poch (z + 1) (m - 2) * (z + ((m : ℂ) - 1))) -
          poch z (n - m - 1) * poch (z + 1) (m - 2) *
            ((z - 1) * (z + ((n : ℂ) - (m : ℂ) - 1)) * (z + ((n : ℂ) - (m : ℂ))))))
      = P * (((n.choose m : ℕ) : ℂ) *
          (2 * z * (z + ((m : ℂ) - 1)) * (z + ((n : ℂ) - (m : ℂ) - 1))
           - (z - 1) * (z + ((m : ℂ) - 1)) * (z + (m : ℂ))
           - (z - 1) * (z + ((n : ℂ) - (m : ℂ) - 1)) * (z + ((n : ℂ) - (m : ℂ))))) := by
        simp only [P]; ring
    _ = P * ((n : ℂ) * ((n : ℂ) - 1) *
          ((((n - 2).choose (m - 1) : ℂ) - ((n - 2).choose (m - 2) : ℂ)) *
              (z + ((n : ℂ) - (m : ℂ) - 1))
           - (((n - 2).choose m : ℂ) - ((n - 2).choose (m - 1) : ℂ)) *
              (z + ((m : ℂ) - 1)))) := by rw [h_lin]
    _ = _ := by simp only [P]; ring

private lemma mid_term_even (m : ℕ) (hm : 1 ≤ m) (z : ℂ) :
    (((2 * m).choose m : ℕ) : ℂ) *
      (poch z m * poch z m - poch (z + 1) m * poch (z - 1) m) =
    stepPoly (2 * m) m z := by
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.mul_one, stepPoly, ballotCoeff, one_ne_zero, ↓reduceIte,
      Nat.sub_self, poch_zero, poch_one]
    norm_num
    ring
  · have hm2 : 2 ≤ m := by omega
    have h_zm : poch z m = poch z (m - 1) * (z + ((m - 1 : ℕ) : ℂ)) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, poch_succ]
    have h_zm' : poch z m = z * poch (z + 1) (m - 2) * (z + ((m - 1 : ℕ) : ℂ)) := by
      have : m = (m - 2 + 1) + 1 := by omega
      conv_lhs => rw [this, poch_succ_left, poch_succ]
      have hs : (z + 1) + ((m - 2 : ℕ) : ℂ) = z + ((m - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 1 ≤ m)]; norm_num; ring
      rw [hs, mul_assoc]
    have h_zp1m : poch (z + 1) m =
        poch (z + 1) (m - 2) * (z + ((m - 1 : ℕ) : ℂ)) * (z + (m : ℂ)) := by
      have : m = (m - 2 + 1) + 1 := by omega
      conv_lhs => rw [this, poch_succ, poch_succ]
      have hs1 : (z + 1) + ((m - 2 : ℕ) : ℂ) = z + ((m - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 1 ≤ m)]; norm_num; ring
      have hs2 : (z + 1) + ((m - 2 + 1 : ℕ) : ℂ) = z + (m : ℂ) := by
        push_cast [Nat.cast_sub (by omega : 2 ≤ m)]; ring
      rw [hs1, hs2]
    have h_zm1m : poch (z - 1) m = (z - 1) * poch z (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, poch_succ_left]
      have hsub : z - 1 + 1 = z := by ring
      rw [hsub]
    have h_bal : (ballotCoeff (2 * m) m : ℂ) =
        (2 * m : ℂ) * ((2 * m : ℂ) - 1) *
          (((2 * m - 2).choose (m - 1) : ℂ) - ((2 * m - 2).choose (m - 2) : ℂ)) := by
      simpa [Nat.cast_mul] using ballotCoeff_cast (2 * m) m hm2 (by omega)
    have hB1 : (((2 * m).choose m : ℕ) : ℂ) * (m : ℂ) * ((m : ℂ) - 1) =
        (2 * m : ℂ) * ((2 * m : ℂ) - 1) * (((2 * m - 2).choose (m - 2) : ℕ) : ℂ) := by
      have h := congrArg (Nat.cast (R := ℂ)) (choose_mul_pair_left (2 * m) m hm2 (by omega))
      simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_one, Nat.cast_ofNat] at h
      exact h
    have hB2 : (((2 * m).choose m : ℕ) : ℂ) * (m : ℂ) * (m : ℂ) =
        (2 * m : ℂ) * ((2 * m : ℂ) - 1) * (((2 * m - 2).choose (m - 1) : ℕ) : ℂ) := by
      have h := congrArg (Nat.cast (R := ℂ)) (choose_mul_pair_mid (2 * m) m hm (by omega))
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at h
      simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_one,
        Nat.cast_ofNat] at h
      exact h
    have h_coeff : (((2 * m).choose m : ℕ) : ℂ) * (m : ℂ) = (ballotCoeff (2 * m) m : ℂ) := by
      rw [h_bal]
      linear_combination hB2 - hB1
    have h2m_sub : 2 * m - m = m := by omega
    simp only [stepPoly, show m ≠ 0 by omega, hm1, ↓reduceIte, h2m_sub]
    rw [← h_coeff]
    have h_diff : poch z m * poch z m - poch (z + 1) m * poch (z - 1) m =
        (m : ℂ) * poch z m * poch (z + 1) (m - 2) := by
      conv_lhs =>
        rw [h_zp1m, h_zm1m]
        lhs; lhs; rw [h_zm]
      conv_lhs =>
        lhs; rhs; rw [h_zm']
      conv_rhs => rw [h_zm]
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      simp only [Nat.cast_one]
      ring
    rw [h_diff]
    ring

private lemma pair_term (n m : ℕ) (hn : 2 ≤ n) (h2m : 2 * m < n) (z : ℂ) :
    ((n.choose m : ℕ) : ℂ) *
      ((poch z m * poch z (n - m) - poch (z + 1) m * poch (z - 1) (n - m)) +
       (poch z (n - m) * poch z m - poch (z + 1) (n - m) * poch (z - 1) m)) =
    stepPoly n m z - stepPoly n (m + 1) z := by
  match m with
  | 0 => simpa using pair_term_zero n hn z
  | 1 => exact pair_term_one n (by omega) z
  | m + 2 => exact pair_term_ge_two n (m + 2) (by omega) h2m z

private lemma sum_range_pair_fold (n : ℕ) (g : ℕ → ℂ) :
    ∑ k ∈ Finset.range (n + 1), g k =
      if Even n then
        (∑ m ∈ Finset.range (n / 2), (g m + g (n - m))) + g (n / 2)
      else
        ∑ m ∈ Finset.range (n / 2 + 1), (g m + g (n - m)) := by
  rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hev : Even n := ⟨q, hq⟩
    have hq_eq : n / 2 = q := by omega
    rw [ite_eq_left hev, hq_eq, Finset.sum_add_distrib]
    have hsplit : Finset.range (n + 1) =
        Finset.range q ∪ {q} ∪ (Finset.range q).image (fun m => n - m) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
      constructor
      · intro hk
        by_cases h1 : k < q
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : k = q
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨n - k, by omega, by omega⟩
      · rintro ((h1 | rfl) | ⟨m, hm, rfl⟩) <;> omega
    have hd1 : Disjoint (Finset.range q) {q} := by
      simp [Finset.disjoint_singleton_right]
    have hd2 : Disjoint (Finset.range q ∪ {q}) ((Finset.range q).image (fun m => n - m)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton,
        Finset.mem_image] at hk1 hk2
      rcases hk2 with ⟨m, hm, rfl⟩
      omega
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hinj : Set.InjOn (fun m => n - m) (Finset.range q : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at hab
      omega
    rw [Finset.sum_image hinj]
    ring
  · have hodd : ¬ Even n := by
      rintro ⟨r, hr⟩; omega
    have hq_eq : n / 2 = q := by omega
    rw [ite_eq_right hodd, hq_eq, Finset.sum_add_distrib]
    have hsplit : Finset.range (n + 1) =
        Finset.range (q + 1) ∪ (Finset.range (q + 1)).image (fun m => n - m) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hk
        by_cases h1 : k < q + 1
        · exact Or.inl h1
        · exact Or.inr ⟨n - k, by omega, by omega⟩
      · rintro (h1 | ⟨m, hm, rfl⟩) <;> omega
    have hd : Disjoint (Finset.range (q + 1)) ((Finset.range (q + 1)).image (fun m => n - m)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_image] at hk1 hk2
      rcases hk2 with ⟨m, hm, rfl⟩
      omega
    rw [hsplit, Finset.sum_union hd]
    have hinj : Set.InjOn (fun m => n - m) (Finset.range (q + 1) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at hab
      omega
    rw [Finset.sum_image hinj]

private lemma sum_by_parts (M : ℕ) (w U : ℕ → ℂ) (hU0 : U 0 = 0) :
    (∑ m ∈ Finset.range M, w m * (U m - U (m + 1))) + w M * U M =
      ∑ m ∈ Finset.Icc 1 M, (w m - w (m - 1)) * U m := by
  induction M with
  | zero => simp [hU0]
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Finset.Icc 1 k)]
      simp only [Nat.add_sub_cancel]
      linear_combination ih

/-- **Theorem 1 (Exact Ballot-Pochhammer Decomposition):**
For all `n ≥ 2`, all sequences `f : ℕ → ℝ`, and all `z ∈ ℂ`,
`P_n(z) = ∑_{m=1}^{⌊n/2⌋} (f_m f_{n-m} - f_{m-1} f_{n-m+1}) S_{n,m}(z)`. -/
theorem karpPoly_eq_sum_stepPoly (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℝ) (z : ℂ) :
    karpPoly n f z =
      ∑ m ∈ Finset.Icc 1 (n / 2),
        (((f m * f (n - m) - f (m - 1) * f (n - m + 1) : ℝ) : ℂ)) * stepPoly n m z := by
  unfold karpPoly
  rw [sum_range_pair_fold n]
  set w : ℕ → ℂ := fun m => (f m : ℂ) * (f (n - m) : ℂ)
  have hw_diff : ∀ m ∈ Finset.Icc 1 (n / 2),
      (((f m * f (n - m) - f (m - 1) * f (n - m + 1) : ℝ) : ℂ)) = w m - w (m - 1) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hsub : n - (m - 1) = n - m + 1 := by omega
    simp only [w, hsub, Complex.ofReal_sub, Complex.ofReal_mul]
  conv_rhs => rw [Finset.sum_congr rfl (fun m hm => by rw [hw_diff m hm])]
  have hU0 : stepPoly n 0 z = 0 := by simp [stepPoly]
  split_ifs with hev
  · rcases hev with ⟨q, hq⟩
    have hq_eq : n / 2 = q := by omega
    have hpair_sum :
        ∑ m ∈ Finset.range (n / 2),
          (((n.choose m : ℕ) : ℂ) * ((f m : ℂ) * (f (n - m) : ℂ)) *
              (poch z m * poch z (n - m) - poch (z + 1) m * poch (z - 1) (n - m)) +
           ((n.choose (n - m) : ℕ) : ℂ) * ((f (n - m) : ℂ) * (f (n - (n - m)) : ℂ)) *
              (poch z (n - m) * poch z (n - (n - m)) -
               poch (z + 1) (n - m) * poch (z - 1) (n - (n - m)))) =
        ∑ m ∈ Finset.range (n / 2), w m * (stepPoly n m z - stepPoly n (m + 1) z) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hm' : m < n / 2 := Finset.mem_range.mp hm
      have hmn : m ≤ n := by omega
      rw [Nat.choose_symm hmn, Nat.sub_sub_self hmn]
      have hpt := pair_term n m hn (by omega) z
      calc ((n.choose m : ℕ) : ℂ) * ((f m : ℂ) * (f (n - m) : ℂ)) *
              (poch z m * poch z (n - m) - poch (z + 1) m * poch (z - 1) (n - m)) +
            ((n.choose m : ℕ) : ℂ) * ((f (n - m) : ℂ) * (f m : ℂ)) *
              (poch z (n - m) * poch z m - poch (z + 1) (n - m) * poch (z - 1) m)
          = w m * (((n.choose m : ℕ) : ℂ) *
              ((poch z m * poch z (n - m) - poch (z + 1) m * poch (z - 1) (n - m)) +
               (poch z (n - m) * poch z m - poch (z + 1) (n - m) * poch (z - 1) m))) := by
            simp only [w]; ring
        _ = w m * (stepPoly n m z - stepPoly n (m + 1) z) := by rw [hpt]
    have hmid :
        ((n.choose (n / 2) : ℕ) : ℂ) * ((f (n / 2) : ℂ) * (f (n - n / 2) : ℂ)) *
            (poch z (n / 2) * poch z (n - n / 2) -
             poch (z + 1) (n / 2) * poch (z - 1) (n - n / 2)) =
        w (n / 2) * stepPoly n (n / 2) z := by
      have hn2 : n = 2 * (n / 2) := by omega
      have hsub : n - n / 2 = n / 2 := by omega
      have hmt := mid_term_even (n / 2) (by omega) z
      rw [← hn2] at hmt
      calc ((n.choose (n / 2) : ℕ) : ℂ) * ((f (n / 2) : ℂ) * (f (n - n / 2) : ℂ)) *
              (poch z (n / 2) * poch z (n - n / 2) -
               poch (z + 1) (n / 2) * poch (z - 1) (n - n / 2))
          = w (n / 2) * (((n.choose (n / 2) : ℕ) : ℂ) *
              (poch z (n / 2) * poch z (n / 2) -
               poch (z + 1) (n / 2) * poch (z - 1) (n / 2))) := by
            simp only [w, hsub]; ring
        _ = w (n / 2) * stepPoly n (n / 2) z := by rw [hmt]
    rw [hpair_sum, hmid]
    exact sum_by_parts (n / 2) w (fun m => stepPoly n m z) hU0
  · have hodd_eq : 2 * (n / 2) + 1 = n := by
      rcases Nat.even_or_odd n with h | ⟨q, hq⟩
      · exact absurd h hev
      · omega
    have hpair_sum :
        ∑ m ∈ Finset.range (n / 2 + 1),
          (((n.choose m : ℕ) : ℂ) * ((f m : ℂ) * (f (n - m) : ℂ)) *
              (poch z m * poch z (n - m) - poch (z + 1) m * poch (z - 1) (n - m)) +
           ((n.choose (n - m) : ℕ) : ℂ) * ((f (n - m) : ℂ) * (f (n - (n - m)) : ℂ)) *
              (poch z (n - m) * poch z (n - (n - m)) -
               poch (z + 1) (n - m) * poch (z - 1) (n - (n - m)))) =
        ∑ m ∈ Finset.range (n / 2 + 1), w m * (stepPoly n m z - stepPoly n (m + 1) z) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hm' : m < n / 2 + 1 := Finset.mem_range.mp hm
      have hmn : m ≤ n := by omega
      rw [Nat.choose_symm hmn, Nat.sub_sub_self hmn]
      have hpt := pair_term n m hn (by omega) z
      calc ((n.choose m : ℕ) : ℂ) * ((f m : ℂ) * (f (n - m) : ℂ)) *
              (poch z m * poch z (n - m) - poch (z + 1) m * poch (z - 1) (n - m)) +
            ((n.choose m : ℕ) : ℂ) * ((f (n - m) : ℂ) * (f m : ℂ)) *
              (poch z (n - m) * poch z m - poch (z + 1) (n - m) * poch (z - 1) m)
          = w m * (((n.choose m : ℕ) : ℂ) *
              ((poch z m * poch z (n - m) - poch (z + 1) m * poch (z - 1) (n - m)) +
               (poch z (n - m) * poch z m - poch (z + 1) (n - m) * poch (z - 1) m))) := by
            simp only [w]; ring
        _ = w m * (stepPoly n m z - stepPoly n (m + 1) z) := by rw [hpt]
    rw [hpair_sum]
    have hlast_zero : stepPoly n (n / 2 + 1) z = 0 := by
      have hm2 : 2 ≤ n / 2 + 1 := by omega
      have h0 := ballotCoeff_odd_mid n (n / 2 + 1) hm2 (by omega)
      rw [stepPoly, ite_eq_right (by omega), ite_eq_right (by omega), h0]
      simp
    have hsp := sum_by_parts (n / 2) w (fun m => stepPoly n m z) hU0
    rw [Finset.sum_range_succ, hlast_zero, sub_zero]
    exact hsp

/-! ## Section 4: Cubic Routh-Hurwitz Instability & Root Perturbation Lemmas -/

/-- Any real cubic `a₃ z³ + a₂ z² + a₁ z + a₀` with `a₃, a₂, a₁, a₀ > 0` and `a₂ a₁ < a₃ a₀`
has a complex root strictly in the open right half-plane `Re(z) > 0`. -/
theorem exists_rhp_root_of_cubic_routh {a3 a2 a1 a0 : ℝ}
    (h3 : 0 < a3) (h2 : 0 < a2) (h1 : 0 < a1) (h0 : 0 < a0)
    (hfail : a2 * a1 < a3 * a0) :
    ∃ z : ℂ, (a3 : ℂ) * z ^ 3 + (a2 : ℂ) * z ^ 2 + (a1 : ℂ) * z + (a0 : ℂ) = 0 ∧ 0 < z.re := by
  let g : ℝ → ℝ := fun x => a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0
  have hcont : Continuous g := by fun_prop
  let M : ℝ := 1 + (a2 + a1 + a0) / a3
  have hM_pos : 0 < M := by positivity
  have hM_ge1 : 1 ≤ M := by
    have : 0 ≤ (a2 + a1 + a0) / a3 := by positivity
    linarith
  have hg_neg : g (-M) < 0 := by
    simp only [g]
    have h1' : a3 * M = a3 + a2 + a1 + a0 := by
      simp only [M]; field_simp [ne_of_gt h3]; ring
    have hM2 : M ^ 2 ≤ M ^ 3 := by nlinarith
    have hM1 : M ≤ M ^ 3 := by nlinarith
    have hM0 : 1 ≤ M ^ 3 := by nlinarith
    have hsub : a3 * (-M) ^ 3 + a2 * (-M) ^ 2 + a1 * (-M) + a0 =
        -a3 * M ^ 3 + a2 * M ^ 2 - a1 * M + a0 := by ring
    rw [hsub]
    have h_a3M3 : (a3 + a2 + a1 + a0) * M ^ 2 = a3 * M ^ 3 := by
      calc (a3 + a2 + a1 + a0) * M ^ 2 = (a3 * M) * M ^ 2 := by rw [← h1']
        _ = a3 * M ^ 3 := by ring
    nlinarith
  have hg_zero : 0 < g 0 := by simp [g, h0]
  have hmem : (0 : ℝ) ∈ Set.Icc (g (-M)) (g 0) := ⟨le_of_lt hg_neg, le_of_lt hg_zero⟩
  obtain ⟨r1, _, hr1⟩ := intermediate_value_Icc (show -M ≤ 0 by linarith) hcont.continuousOn hmem
  have hr1_neg : r1 < 0 := by
    by_contra h
    push Not at h
    have : 0 < g r1 := by
      simp only [g]
      have : 0 ≤ a3 * r1 ^ 3 := by positivity
      have : 0 ≤ a2 * r1 ^ 2 := by positivity
      have : 0 ≤ a1 * r1 := by positivity
      linarith
    linarith
  let α : ℝ := -r1
  have hα : 0 < α := by linarith
  let b : ℝ := a2 / a3 - α
  let c : ℝ := a0 / (a3 * α)
  have hc_pos : 0 < c := by positivity
  have hfac_a1 : a1 / a3 = α * b + c := by
    have hr1' : a3 * (-α) ^ 3 + a2 * (-α) ^ 2 + a1 * (-α) + a0 = 0 := by
      simpa [g, α] using hr1
    simp only [b, c]
    field_simp [ne_of_gt h3, ne_of_gt hα]
    linarith
  have hb_neg : b < 0 := by
    by_contra hb_nonneg
    push Not at hb_nonneg
    have ha2 : a2 / a3 = α + b := by simp [b]
    have ha0 : a0 / a3 = α * c := by simp only [c]; field_simp [ne_of_gt h3, ne_of_gt hα]
    have hdiff : (a2 / a3) * (a1 / a3) - (a0 / a3) = α ^ 2 * b + α * b ^ 2 + b * c := by
      rw [ha2, hfac_a1, ha0]; ring
    have hge : 0 ≤ α ^ 2 * b + α * b ^ 2 + b * c := by positivity
    have hlt : (a2 / a3) * (a1 / a3) - (a0 / a3) < 0 := by
      have h3sq : 0 < a3 * a3 := by positivity
      have : (a2 * a1 - a3 * a0) / (a3 * a3) < 0 := div_neg_of_neg_of_pos (by linarith) h3sq
      have heq : (a2 / a3) * (a1 / a3) - (a0 / a3) = (a2 * a1 - a3 * a0) / (a3 * a3) := by
        field_simp [ne_of_gt h3]
      linarith
    linarith
  have hcubic_fac : ∀ z : ℂ,
      (a3 : ℂ) * z ^ 3 + (a2 : ℂ) * z ^ 2 + (a1 : ℂ) * z + (a0 : ℂ) =
      (a3 : ℂ) * (z + (α : ℂ)) * (z ^ 2 + (b : ℂ) * z + (c : ℂ)) := by
    intro z
    have h_a2 : (a2 : ℂ) = (a3 : ℂ) * ((α : ℂ) + (b : ℂ)) := by
      have : a2 = a3 * (α + b) := by simp only [b]; field_simp [ne_of_gt h3]; ring
      exact_mod_cast this
    have h_a1 : (a1 : ℂ) = (a3 : ℂ) * ((α : ℂ) * (b : ℂ) + (c : ℂ)) := by
      have : a1 = a3 * (α * b + c) := by
        rw [← hfac_a1]; field_simp [ne_of_gt h3]
      exact_mod_cast this
    have h_a0 : (a0 : ℂ) = (a3 : ℂ) * ((α : ℂ) * (c : ℂ)) := by
      have : a0 = a3 * (α * c) := by simp only [c]; field_simp [ne_of_gt h3, ne_of_gt hα]
      exact_mod_cast this
    rw [h_a2, h_a1, h_a0]
    ring
  by_cases hdisc : 0 ≤ b ^ 2 - 4 * c
  · let x : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2
    refine ⟨(x : ℂ), ?_, ?_⟩
    · rw [hcubic_fac]
      have hx : x ^ 2 + b * x + c = 0 := by
        simp only [x]
        have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc
        linear_combination (1 / 4 : ℝ) * hsq
      have hxc : (x : ℂ) ^ 2 + (b : ℂ) * (x : ℂ) + (c : ℂ) = 0 := by exact_mod_cast hx
      rw [hxc, mul_zero]
    · simp only [Complex.ofReal_re, x]
      have : 0 ≤ Real.sqrt (b ^ 2 - 4 * c) := Real.sqrt_nonneg _
      linarith
  · push Not at hdisc
    let y : ℝ := Real.sqrt (4 * c - b ^ 2) / 2
    let z : ℂ := ⟨-b / 2, y⟩
    refine ⟨z, ?_, ?_⟩
    · rw [hcubic_fac]
      have hsq : Real.sqrt (4 * c - b ^ 2) ^ 2 = 4 * c - b ^ 2 := Real.sq_sqrt (by linarith)
      have hz : z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 := by
        apply Complex.ext
        · rw [pow_two]
          simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_re, y]
          rw [sq] at hsq
          linear_combination -(1 / 4 : ℝ) * hsq
        · simp only [z, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_im, y]
          ring
      rw [hz, mul_zero]
    · simp only [z]
      linarith

private lemma norm_eval_ge_of_roots_re_le_zero :
    ∀ (d : ℕ) (P : Polynomial ℂ), P.natDegree = d → P ≠ 0 →
      (∀ r : ℂ, P.eval r = 0 → r.re ≤ 0) →
      ∀ z₀ : ℂ, 0 < z₀.re → ‖P.leadingCoeff‖ * z₀.re ^ d ≤ ‖P.eval z₀‖
  | 0, P, hdeg, _, _, z₀, _ => by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      conv_lhs => rw [hC]
      conv_rhs => rw [hC]
      simp
  | d + 1, P, hdeg, hP, hall, z₀, hz₀ => by
      have hdeg_ne : P.degree ≠ 0 := by
        intro h0
        have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        omega
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg_ne
      obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hQ_ne : Q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hQ; exact hP hQ
      have hlin_ne : (Polynomial.X - Polynomial.C r : Polynomial ℂ) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero r
      have hQ_deg : Q.natDegree = d := by
        have h1 : P.natDegree = (Polynomial.X - Polynomial.C r).natDegree + Q.natDegree := by
          rw [hQ, Polynomial.natDegree_mul hlin_ne hQ_ne]
        rw [Polynomial.natDegree_X_sub_C] at h1
        omega
      have hQ_lc : P.leadingCoeff = Q.leadingCoeff := by
        rw [hQ, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, one_mul]
      have hQ_roots : ∀ w : ℂ, Q.eval w = 0 → w.re ≤ 0 := by
        intro w hw
        apply hall w
        rw [hQ, Polynomial.eval_mul, hw, mul_zero]
      have ih := norm_eval_ge_of_roots_re_le_zero d Q hQ_deg hQ_ne hQ_roots z₀ hz₀
      have hr_le : r.re ≤ 0 := hall r hr
      have hzr : z₀.re ≤ ‖z₀ - r‖ := by
        have h := Complex.re_le_norm (z₀ - r)
        simp only [Complex.sub_re] at h
        linarith
      have heval : ‖P.eval z₀‖ = ‖z₀ - r‖ * ‖Q.eval z₀‖ := by
        rw [hQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          norm_mul]
      rw [heval, hQ_lc, pow_succ]
      calc ‖Q.leadingCoeff‖ * (z₀.re ^ d * z₀.re)
          = z₀.re * (‖Q.leadingCoeff‖ * z₀.re ^ d) := by ring
        _ ≤ ‖z₀ - r‖ * ‖Q.eval z₀‖ :=
            mul_le_mul hzr ih (by positivity) (norm_nonneg _)

/-- If `P ∈ ℂ[X]` is nonzero and `‖P(z₀)‖ < ‖leadingCoeff P‖ · (Re z₀)^{deg P}` for some `z₀`
with `0 < Re z₀`, then `P` has a root strictly in the open right half-plane `Re(z) > 0`. -/
theorem exists_rhp_root_of_small_eval (P : Polynomial ℂ) (hP : P ≠ 0)
    (z₀ : ℂ) (hz₀ : 0 < z₀.re)
    (hsmall : ‖P.eval z₀‖ < ‖P.leadingCoeff‖ * z₀.re ^ P.natDegree) :
    ∃ r : ℂ, P.eval r = 0 ∧ 0 < r.re := by
  by_contra hall
  push Not at hall
  have hge := norm_eval_ge_of_roots_re_le_zero P.natDegree P rfl hP hall z₀ hz₀
  linarith

/-! ## Section 5: Explicit Positive Integer `PF_2` Disproof for All `n ≥ 31` (Theorem 2) -/

/-- Explicit 4-step strictly positive integer sequence `{f_k}_{k=0}^n` disproving Karp's
Conjecture 3 for all `n ≥ 31`:
`f_0 = f_n = 10^5`, `f_1 = f_{n-1} = 100^3`, `f_2 = f_{n-2} = 100^2 · 101`,
`f_3 = f_{n-3} = 100 · 101^2`, `f_k = 101^3` (`4 ≤ k ≤ n - 4`). -/
def counterSeq (n k : ℕ) : ℝ :=
  let d := min k (n - k)
  if d = 0 then 100000
  else if d = 1 then 1000000
  else if d = 2 then 1010000
  else if d = 3 then 1020100
  else 1030301

lemma counterSeq_pos (n k : ℕ) : 0 < counterSeq n k := by
  unfold counterSeq
  dsimp only
  split_ifs <;> norm_num

lemma counterSeq_symm (n k : ℕ) (hk : k ≤ n) : counterSeq n (n - k) = counterSeq n k := by
  unfold counterSeq
  have : min (n - k) (n - (n - k)) = min k (n - k) := by omega
  simp only [this]

lemma counterSeq_logConcave (n : ℕ) (hn : 8 ≤ n) :
    ∀ k, 1 ≤ k → k < n →
      counterSeq n (k - 1) * counterSeq n (k + 1) ≤ counterSeq n k * counterSeq n k := by
  intro k hk1 hkn
  unfold counterSeq
  by_cases h1 : k = 1
  · subst h1
    have h0 : min 0 (n - 0) = 0 := by omega
    have h1' : min 1 (n - 1) = 1 := by omega
    have h2 : min 2 (n - 2) = 2 := by omega
    simp only [Nat.sub_self, h0, h1', h2]; norm_num
  by_cases h2 : k = 2
  · subst h2
    have ha : min 1 (n - 1) = 1 := by omega
    have hb : min 2 (n - 2) = 2 := by omega
    have hc : min 3 (n - 3) = 3 := by omega
    simp only [ha, hb, hc]; norm_num
  by_cases h3 : k = 3
  · subst h3
    have ha : min 2 (n - 2) = 2 := by omega
    have hb : min 3 (n - 3) = 3 := by omega
    have hc : min 4 (n - 4) = 4 := by omega
    simp only [ha, hb, hc]; norm_num
  by_cases h4 : k = n - 1
  · subst h4
    have ha : min (n - 1 - 1) (n - (n - 1 - 1)) = 2 := by omega
    have hb : min (n - 1) (n - (n - 1)) = 1 := by omega
    have hc : min (n - 1 + 1) (n - (n - 1 + 1)) = 0 := by omega
    simp only [ha, hb, hc]; norm_num
  by_cases h5 : k = n - 2
  · subst h5
    have ha : min (n - 2 - 1) (n - (n - 2 - 1)) = 3 := by omega
    have hb : min (n - 2) (n - (n - 2)) = 2 := by omega
    have hc : min (n - 2 + 1) (n - (n - 2 + 1)) = 1 := by omega
    simp only [ha, hb, hc]; norm_num
  by_cases h6 : k = n - 3
  · subst h6
    have ha : min (n - 3 - 1) (n - (n - 3 - 1)) = 4 := by omega
    have hb : min (n - 3) (n - (n - 3)) = 3 := by omega
    have hc : min (n - 3 + 1) (n - (n - 3 + 1)) = 2 := by omega
    simp only [ha, hb, hc]; norm_num
  -- Otherwise `4 ≤ k ≤ n - 4`: `f_k = 1030301`, and `f_{k-1}, f_{k+1} ≤ 1030301`.
  have hmid : min k (n - k) ≥ 4 := by omega
  have hle_max : ∀ m,
      (if min m (n - m) = 0 then (100000 : ℝ)
       else if min m (n - m) = 1 then 1000000
       else if min m (n - m) = 2 then 1010000
       else if min m (n - m) = 3 then 1020100
       else 1030301) ≤ 1030301 := by
    intro m; split_ifs <;> norm_num
  have hpos_m : ∀ m,
      (0 : ℝ) ≤
      (if min m (n - m) = 0 then (100000 : ℝ)
       else if min m (n - m) = 1 then 1000000
       else if min m (n - m) = 2 then 1010000
       else if min m (n - m) = 3 then 1020100
       else 1030301) := by
    intro m; split_ifs <;> norm_num
  have hval_k :
      (if min k (n - k) = 0 then (100000 : ℝ)
       else if min k (n - k) = 1 then 1000000
       else if min k (n - k) = 2 then 1010000
       else if min k (n - k) = 3 then 1020100
       else 1030301) = 1030301 := by
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hval_k]
  exact mul_le_mul (hle_max (k - 1)) (hle_max (k + 1)) (hpos_m (k + 1)) (by norm_num)

/-- `counterSeq n` satisfies the exact matrix-minor `PF_2` definition for all `n ≥ 8`. -/
theorem counterSeq_isPF2 (n : ℕ) (hn : 8 ≤ n) : IsPF2 n (counterSeq n) :=
  isPF2_of_pos_logConcave (fun k _ => counterSeq_pos n k) (counterSeq_logConcave n hn)

/-! Exact cubic quotient coefficients (scaled by `6 / (n(n-1))`) for `counterSeq n`. -/

private def c1Val : ℝ := 990000000000
private def c2Val : ℝ := 20100000000
private def c3Val : ℝ := 20504010000
private def c4Val : ℝ := 20916140601

private def scaledA3 (x : ℝ) : ℝ :=
  6 * c1Val + 6 * (x - 3) * c2Val + 3 * (x - 2) * (x - 5) * c3Val +
    (x - 2) * (x - 3) * (x - 7) * c4Val

private def scaledA2 (x : ℝ) : ℝ :=
  6 * (3 * x - 9) * c1Val + 6 * (x - 3) * (2 * x - 7) * c2Val +
    3 * (x - 2) * (x - 5) * (x - 3) * c3Val + 3 * (x - 2) * (x - 3) * (x - 7) * c4Val

private def scaledA1 (x : ℝ) : ℝ :=
  6 * ((x - 4) * (x - 3) + (x - 4) * (x - 2) + (x - 3) * (x - 2)) * c1Val +
    6 * (x - 3) * (x - 4) * (x - 3) * c2Val +
    3 * (x - 2) * (x - 5) * (x - 4) * c3Val + 2 * (x - 2) * (x - 3) * (x - 7) * c4Val

private def scaledA0 (x : ℝ) : ℝ :=
  6 * (x - 4) * (x - 3) * (x - 2) * c1Val

private lemma scaledA_pos {x : ℝ} (hx : 31 ≤ x) :
    0 < scaledA3 x ∧ 0 < scaledA2 x ∧ 0 < scaledA1 x ∧ 0 < scaledA0 x := by
  have hx2 : 0 < x - 2 := by linarith
  have hx3 : 0 < x - 3 := by linarith
  have hx4 : 0 < x - 4 := by linarith
  have hx5 : 0 < x - 5 := by linarith
  have hx7 : 0 < x - 7 := by linarith
  have h2x7 : 0 < 2 * x - 7 := by linarith
  have h3x9 : 0 < 3 * x - 9 := by linarith
  simp only [scaledA3, scaledA2, scaledA1, scaledA0, c1Val, c2Val, c3Val, c4Val]
  refine ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- Exact Routh-Hurwitz violation `scaledA2(x) * scaledA1(x) < scaledA3(x) * scaledA0(x)`
for all real `x ≥ 31`: writing `x = 31 + t` (`t ≥ 0`), all 7 coefficients in `t` are positive! -/
private lemma scaledA_routh_fail {x : ℝ} (hx : 31 ≤ x) :
    scaledA2 x * scaledA1 x < scaledA3 x * scaledA0 x := by
  set t : ℝ := x - 31
  have ht : 0 ≤ t := by linarith
  have hx_eq : x = 31 + t := by linarith
  rw [hx_eq]
  have hpoly :
      scaledA3 (31 + t) * scaledA0 (31 + t) - scaledA2 (31 + t) * scaledA1 (31 + t) =
      748726450301183082062594190336 +
      2298378406136148659068387297920 * t +
      370600048297177377596840600064 * t ^ 2 +
      24574598896125066829043937984 * t ^ 3 +
      825518127969049874007353274 * t ^ 4 +
      14023746321491851842242628 * t ^ 5 +
      96414453881267846002794 * t ^ 6 := by
    simp only [scaledA3, scaledA2, scaledA1, scaledA0, c1Val, c2Val, c3Val, c4Val]
    ring
  have hpos : 0 < scaledA3 (31 + t) * scaledA0 (31 + t) -
      scaledA2 (31 + t) * scaledA1 (31 + t) := by
    rw [hpoly]
    positivity
  linarith

private lemma ballotCoeff_three_cast (n : ℕ) (hn : 8 ≤ n) :
    6 * (ballotCoeff n 3 : ℂ) = (n : ℂ) * ((n : ℂ) - 1) * (3 * ((n : ℂ) - 2) * ((n : ℂ) - 5)) := by
  have h := ballotCoeff_cast n 3 (by omega) (by omega)
  have hch2 : 2 * ((n - 2).choose 2 : ℂ) = ((n : ℂ) - 2) * ((n : ℂ) - 3) := by
    have hnat : (n - 2).choose 2 * 2 = (n - 2) * (n - 3) := by
      have hc := Nat.choose_succ_right_eq (n - 2) 1
      rw [Nat.choose_one_right] at hc
      have hs : n - 2 - 1 = n - 3 := by omega
      rw [hs] at hc
      exact hc
    have hc := congrArg (Nat.cast (R := ℂ)) hnat
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat] at hc
    linear_combination hc
  have hch1 : ((n - 2).choose 1 : ℂ) = (n : ℂ) - 2 := by
    rw [Nat.choose_one_right, Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num
  have h31 : 3 - 1 = 2 := rfl
  have h32 : 3 - 2 = 1 := rfl
  rw [h31, h32] at h
  rw [h, hch1]
  linear_combination 3 * (n : ℂ) * ((n : ℂ) - 1) * hch2

private lemma ballotCoeff_four_cast (n : ℕ) (hn : 8 ≤ n) :
    6 * (ballotCoeff n 4 : ℂ) =
      (n : ℂ) * ((n : ℂ) - 1) * (((n : ℂ) - 2) * ((n : ℂ) - 3) * ((n : ℂ) - 7)) := by
  have h := ballotCoeff_cast n 4 (by omega) (by omega)
  have hch2 : 2 * ((n - 2).choose 2 : ℂ) = ((n : ℂ) - 2) * ((n : ℂ) - 3) := by
    have hnat : (n - 2).choose 2 * 2 = (n - 2) * (n - 3) := by
      have hc := Nat.choose_succ_right_eq (n - 2) 1
      rw [Nat.choose_one_right] at hc
      have hs : n - 2 - 1 = n - 3 := by omega
      rw [hs] at hc
      exact hc
    have hc := congrArg (Nat.cast (R := ℂ)) hnat
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat] at hc
    linear_combination hc
  have hch3 : 6 * ((n - 2).choose 3 : ℂ) = ((n : ℂ) - 2) * ((n : ℂ) - 3) * ((n : ℂ) - 4) := by
    have hnat : (n - 2).choose 3 * 3 = (n - 2).choose 2 * (n - 4) := by
      have hc := Nat.choose_succ_right_eq (n - 2) 2
      have hs : n - 2 - 2 = n - 4 := by omega
      rw [hs] at hc
      exact hc
    have hc := congrArg (Nat.cast (R := ℂ)) hnat
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_ofNat] at hc
    linear_combination 2 * hc + ((n : ℂ) - 4) * hch2
  have h41 : 4 - 1 = 3 := rfl
  have h42 : 4 - 2 = 2 := rfl
  rw [h41, h42] at h
  rw [h]
  linear_combination (n : ℂ) * ((n : ℂ) - 1) * hch3 - 3 * (n : ℂ) * ((n : ℂ) - 1) * hch2

/-- Exact cubic factorization of `P_n(z)` for `counterSeq n` (`n ≥ 8`):
`6 · P_n(z) = n(n-1) · (z+1)_{n-5} · (scaledA3(n) z³ + scaledA2(n) z² + scaledA1(n) z + scaledA0(n))`. -/
theorem karpPoly_counterSeq_factor (n : ℕ) (hn : 8 ≤ n) (z : ℂ) :
    6 * karpPoly n (counterSeq n) z =
      (n : ℂ) * ((n : ℂ) - 1) * poch (z + 1) (n - 5) *
        ((scaledA3 (n : ℝ) : ℂ) * z ^ 3 + (scaledA2 (n : ℝ) : ℂ) * z ^ 2 +
         (scaledA1 (n : ℝ) : ℂ) * z + (scaledA0 (n : ℝ) : ℂ)) := by
  rw [karpPoly_eq_sum_stepPoly n (by omega) (counterSeq n) z]
  -- Every term with `m ≥ 5` vanishes because `counterSeq n m = counterSeq n (m - 1) = 1030301`
  have hsum4 :
      ∑ m ∈ Finset.Icc 1 (n / 2),
        (((counterSeq n m * counterSeq n (n - m) -
           counterSeq n (m - 1) * counterSeq n (n - m + 1) : ℝ) : ℂ)) * stepPoly n m z =
      ∑ m ∈ ({1, 2, 3, 4} : Finset ℕ),
        (((counterSeq n m * counterSeq n (n - m) -
           counterSeq n (m - 1) * counterSeq n (n - m + 1) : ℝ) : ℂ)) * stepPoly n m z := by
    refine (Finset.sum_subset (fun m hm => ?_) (fun m hm hm4 => ?_)).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_Icc] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm4
      have hm5 : 5 ≤ m := by omega
      have h1 : counterSeq n m = 1030301 := by
        unfold counterSeq
        have : min m (n - m) ≥ 4 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have h2 : counterSeq n (n - m) = 1030301 := by
        rw [counterSeq_symm n m (by omega), h1]
      have h3 : counterSeq n (m - 1) = 1030301 := by
        unfold counterSeq
        have : min (m - 1) (n - (m - 1)) ≥ 4 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have h4 : counterSeq n (n - m + 1) = 1030301 := by
        have hsub : n - m + 1 = n - (m - 1) := by omega
        rw [hsub, counterSeq_symm n (m - 1) (by omega), h3]
      rw [h1, h2, h3, h4, sub_self, Complex.ofReal_zero, zero_mul]
  rw [hsum4]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  -- Evaluate the 4 weight differences `c_1, c_2, c_3, c_4`
  have hw1 : counterSeq n 1 * counterSeq n (n - 1) - counterSeq n 0 * counterSeq n (n - 1 + 1) =
      c1Val := by
    rw [counterSeq_symm n 1 (by omega), show n - 1 + 1 = n by omega,
      show counterSeq n n = counterSeq n 0 by simpa using counterSeq_symm n 0 (by omega)]
    unfold counterSeq c1Val
    have h0 : min 0 (n - 0) = 0 := by omega
    have h1 : min 1 (n - 1) = 1 := by omega
    simp only [h0, h1]; norm_num
  have hw2 : counterSeq n 2 * counterSeq n (n - 2) - counterSeq n 1 * counterSeq n (n - 2 + 1) =
      c2Val := by
    rw [counterSeq_symm n 2 (by omega), show n - 2 + 1 = n - 1 by omega,
      counterSeq_symm n 1 (by omega)]
    unfold counterSeq c2Val
    have h1 : min 1 (n - 1) = 1 := by omega
    have h2 : min 2 (n - 2) = 2 := by omega
    simp only [h1, h2]; norm_num
  have hw3 : counterSeq n 3 * counterSeq n (n - 3) - counterSeq n 2 * counterSeq n (n - 3 + 1) =
      c3Val := by
    rw [counterSeq_symm n 3 (by omega), show n - 3 + 1 = n - 2 by omega,
      counterSeq_symm n 2 (by omega)]
    unfold counterSeq c3Val
    have h2 : min 2 (n - 2) = 2 := by omega
    have h3 : min 3 (n - 3) = 3 := by omega
    simp only [h2, h3]; norm_num
  have hw4 : counterSeq n 4 * counterSeq n (n - 4) - counterSeq n 3 * counterSeq n (n - 4 + 1) =
      c4Val := by
    rw [counterSeq_symm n 4 (by omega), show n - 4 + 1 = n - 3 by omega,
      counterSeq_symm n 3 (by omega)]
    unfold counterSeq c4Val
    have h3 : min 3 (n - 3) = 3 := by omega
    have h4 : min 4 (n - 4) = 4 := by omega
    simp only [h3, h4]; norm_num
  rw [hw1, hw2, hw3, hw4]
  -- Factor `poch (z + 1) (n - 5)` out of `stepPoly n 1..4`
  have hs1 : 6 * stepPoly n 1 z =
      (n : ℂ) * ((n : ℂ) - 1) * poch (z + 1) (n - 5) *
        (6 * (z + ((n : ℂ) - 4)) * (z + ((n : ℂ) - 3)) * (z + ((n : ℂ) - 2))) := by
    have hbal : (ballotCoeff n 1 : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by
      simp only [ballotCoeff, one_ne_zero, ↓reduceIte, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hp : poch (z + 1) (n - 2) =
        poch (z + 1) (n - 5) * (z + ((n : ℂ) - 4)) * (z + ((n : ℂ) - 3)) * (z + ((n : ℂ) - 2)) := by
      have : n - 2 = (((n - 5) + 1) + 1) + 1 := by omega
      conv_lhs => rw [this, poch_succ, poch_succ, poch_succ]
      have h1 : (z + 1) + ((n - 5 : ℕ) : ℂ) = z + ((n : ℂ) - 4) := by
        rw [Nat.cast_sub (by omega : 5 ≤ n)]; push_cast; ring
      have h2 : (z + 1) + ((n - 5 + 1 : ℕ) : ℂ) = z + ((n : ℂ) - 3) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : 5 ≤ n)]; push_cast; ring
      have h3 : (z + 1) + ((n - 5 + 1 + 1 : ℕ) : ℂ) = z + ((n : ℂ) - 2) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 5 ≤ n)]; push_cast; ring
      rw [h1, h2, h3]
    simp only [stepPoly, one_ne_zero, ↓reduceIte, hbal, hp]; ring
  have hs2 : 6 * stepPoly n 2 z =
      (n : ℂ) * ((n : ℂ) - 1) * poch (z + 1) (n - 5) *
        (6 * ((n : ℂ) - 3) * z * (z + ((n : ℂ) - 4)) * (z + ((n : ℂ) - 3))) := by
    have hbal : (ballotCoeff n 2 : ℂ) = (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 3) := by
      have hnat : ballotCoeff n 2 = n * (n - 1) * (n - 3) := by
        simp only [ballotCoeff, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        have h21 : 2 - 1 = 1 := rfl
        have h22 : 2 - 2 = 0 := rfl
        rw [h21, h22, Nat.choose_one_right, Nat.choose_zero_right]
        have hsub : n - 2 - 1 = n - 3 := by omega
        rw [hsub]
      rw [hnat, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_sub (by omega : 3 ≤ n)]
      push_cast; ring
    have hp : poch z (n - 2) =
        z * poch (z + 1) (n - 5) * (z + ((n : ℂ) - 4)) * (z + ((n : ℂ) - 3)) := by
      have : n - 2 = (((n - 5) + 1) + 1) + 1 := by omega
      conv_lhs => rw [this, poch_succ_left, poch_succ, poch_succ]
      have h1 : (z + 1) + ((n - 5 : ℕ) : ℂ) = z + ((n : ℂ) - 4) := by
        rw [Nat.cast_sub (by omega : 5 ≤ n)]; push_cast; ring
      have h2 : (z + 1) + ((n - 5 + 1 : ℕ) : ℂ) = z + ((n : ℂ) - 3) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : 5 ≤ n)]; push_cast; ring
      rw [h1, h2]; ring
    simp only [stepPoly, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      Nat.sub_self, poch_zero, mul_one, hbal, hp]; ring
  have hs3 : 6 * stepPoly n 3 z =
      (n : ℂ) * ((n : ℂ) - 1) * poch (z + 1) (n - 5) *
        (3 * ((n : ℂ) - 2) * ((n : ℂ) - 5) * z * (z + 1) * (z + ((n : ℂ) - 4))) := by
    have hbal := ballotCoeff_three_cast n hn
    have hp : poch z (n - 3) = z * poch (z + 1) (n - 5) * (z + ((n : ℂ) - 4)) := by
      have : n - 3 = ((n - 5) + 1) + 1 := by omega
      conv_lhs => rw [this, poch_succ_left, poch_succ]
      have h1 : (z + 1) + ((n - 5 : ℕ) : ℂ) = z + ((n : ℂ) - 4) := by
        rw [Nat.cast_sub (by omega : 5 ≤ n)]; push_cast; ring
      rw [h1]; ring
    have h32 : 3 - 2 = 1 := rfl
    simp only [stepPoly, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, h32, poch_one, hp]
    calc 6 * ((ballotCoeff n 3 : ℂ) * (z * poch (z + 1) (n - 5) * (z + ((n : ℂ) - 4))) * (z + 1))
        = (6 * (ballotCoeff n 3 : ℂ)) * (z * poch (z + 1) (n - 5) * (z + ((n : ℂ) - 4)) * (z + 1)) := by ring
      _ = _ := by rw [hbal]; ring
  have hs4 : 6 * stepPoly n 4 z =
      (n : ℂ) * ((n : ℂ) - 1) * poch (z + 1) (n - 5) *
        (((n : ℂ) - 2) * ((n : ℂ) - 3) * ((n : ℂ) - 7) * z * (z + 1) * (z + 2)) := by
    have hbal := ballotCoeff_four_cast n hn
    have hp : poch z (n - 4) = z * poch (z + 1) (n - 5) := by
      have : n - 4 = (n - 5) + 1 := by omega
      conv_lhs => rw [this, poch_succ_left]
    have hp2 : poch (z + 1) (4 - 2) = (z + 1) * (z + 2) := by
      have h42 : 4 - 2 = 2 := rfl
      rw [h42, poch_succ, poch_one]; push_cast; ring
    simp only [stepPoly, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hp, hp2]
    calc 6 * ((ballotCoeff n 4 : ℂ) * (z * poch (z + 1) (n - 5)) * ((z + 1) * (z + 2)))
        = (6 * (ballotCoeff n 4 : ℂ)) * (z * poch (z + 1) (n - 5) * ((z + 1) * (z + 2))) := by ring
      _ = _ := by rw [hbal]; ring
  calc 6 * ((c1Val : ℂ) * stepPoly n 1 z +
            ((c2Val : ℂ) * stepPoly n 2 z +
             ((c3Val : ℂ) * stepPoly n 3 z + (c4Val : ℂ) * stepPoly n 4 z)))
      = (c1Val : ℂ) * (6 * stepPoly n 1 z) + (c2Val : ℂ) * (6 * stepPoly n 2 z) +
        (c3Val : ℂ) * (6 * stepPoly n 3 z) + (c4Val : ℂ) * (6 * stepPoly n 4 z) := by ring
    _ = _ := by
        rw [hs1, hs2, hs3, hs4]
        simp only [scaledA3, scaledA2, scaledA1, scaledA0, Complex.ofReal_add,
          Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_natCast]
        ring

/-- **Theorem 2 (Explicit Positive Integer `PF_2` Disproof of Karp's Conjecture 3 for All `n ≥ 31`):**
For every `n ≥ 31`, the explicit positive integer sequence `counterSeq n` is `PF_2` (all `1 × 1`
and `2 × 2` minors of its infinite Toeplitz matrix are `≥ 0`), yet Karp's polynomial `P_n^2(z)`
has a complex root strictly in the open right half-plane `Re(z) > 0` and is not Hurwitz stable. -/
theorem karp_conjecture3_disproof_all_n_ge_31 (n : ℕ) (hn : 31 ≤ n) :
    IsPF2 n (counterSeq n) ∧
    (∀ k ≤ n, 0 < counterSeq n k) ∧
    (∃ z : ℂ, karpPolyHigher 2 n (counterSeq n) z = 0 ∧ 0 < z.re) ∧
    ¬ IsHurwitzStable (karpPolyHigher 2 n (counterSeq n)) := by
  have hpf2 : IsPF2 n (counterSeq n) := counterSeq_isPF2 n (by omega)
  have hpos : ∀ k ≤ n, 0 < counterSeq n k := fun k _ => counterSeq_pos n k
  have hnr : (31 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨ha3, ha2, ha1, ha0⟩ := scaledA_pos hnr
  have hfail := scaledA_routh_fail hnr
  obtain ⟨z, hz_cubic, hz_re⟩ := exists_rhp_root_of_cubic_routh ha3 ha2 ha1 ha0 hfail
  have hz_karp : karpPolyHigher 2 n (counterSeq n) z = 0 := by
    rw [karpPolyHigher_two]
    have hfac := karpPoly_counterSeq_factor n (by omega) z
    rw [hz_cubic, mul_zero] at hfac
    have h6 : (6 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hfac).resolve_left h6
  refine ⟨hpf2, hpos, ⟨z, hz_karp, hz_re⟩, ?_⟩
  intro hhurwitz
  have := hhurwitz z hz_karp
  linarith

/-! ## Section 6: Strictly Log-Concave / Strictly `PF_2` Disproof for All `n ≥ 31` (Theorem 3) -/

/-- Strictly log-concave perturbation of `counterSeq n`:
`g_k(δ) = counterSeq n k · (1 + δ · k · (n - k))`. -/
def strictCounterSeq (n : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  counterSeq n k * (1 + δ * (k : ℝ) * ((n - k : ℕ) : ℝ))

private lemma quadFactor_strictLogConcave (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ k, 1 ≤ k → k < n →
      (1 + δ * ((k - 1 : ℕ) : ℝ) * ((n - (k - 1) : ℕ) : ℝ)) *
      (1 + δ * ((k + 1 : ℕ) : ℝ) * ((n - (k + 1) : ℕ) : ℝ)) <
      (1 + δ * (k : ℝ) * ((n - k : ℕ) : ℝ)) * (1 + δ * (k : ℝ) * ((n - k : ℕ) : ℝ)) := by
  intro k hk1 hkn
  have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
  have h2 : ((n - (k - 1) : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
    have : n - (k - 1) = n - k + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_sub (by omega : k ≤ n)]; simp
  have h3 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have h4 : ((n - (k + 1) : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : k + 1 ≤ n)]; push_cast; ring
  have h5 : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by rw [Nat.cast_sub (by omega : k ≤ n)]
  rw [h1, h2, h3, h4, h5]
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hnk_ge : (1 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
    linarith
  have hA : (1 : ℝ) ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by nlinarith
  have hdiff :
      (1 + δ * (k : ℝ) * ((n : ℝ) - (k : ℝ))) * (1 + δ * (k : ℝ) * ((n : ℝ) - (k : ℝ))) -
      (1 + δ * ((k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) + 1)) *
      (1 + δ * ((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ) - 1)) =
      2 * δ + δ ^ 2 * (2 * ((k : ℝ) * ((n : ℝ) - (k : ℝ))) - 1 +
        ((n : ℝ) - 2 * (k : ℝ)) ^ 2) := by
    ring
  have hpos : 0 < 2 * δ + δ ^ 2 * (2 * ((k : ℝ) * ((n : ℝ) - (k : ℝ))) - 1 +
      ((n : ℝ) - 2 * (k : ℝ)) ^ 2) := by
    have hinner : 0 < 2 * ((k : ℝ) * ((n : ℝ) - (k : ℝ))) - 1 +
        ((n : ℝ) - 2 * (k : ℝ)) ^ 2 := by
      have hsq : 0 ≤ ((n : ℝ) - 2 * (k : ℝ)) ^ 2 := sq_nonneg _
      linarith
    positivity
  linarith

theorem strictCounterSeq_isStrictlyPF2 (n : ℕ) (hn : 8 ≤ n) (δ : ℝ) (hδ : 0 < δ) :
    IsStrictlyPF2 n (strictCounterSeq n δ) := by
  have hpos : ∀ k ≤ n, 0 < strictCounterSeq n δ k := by
    intro k _
    unfold strictCounterSeq
    have hc := counterSeq_pos n k
    have hq : 0 < 1 + δ * (k : ℝ) * ((n - k : ℕ) : ℝ) := by positivity
    exact mul_pos hc hq
  refine isStrictlyPF2_of_pos_strictLogConcave hpos ?_
  intro k hk1 hkn
  unfold strictCounterSeq
  have hlc := counterSeq_logConcave n hn k hk1 hkn
  have hqlc := quadFactor_strictLogConcave n δ hδ k hk1 hkn
  have hq_pos : 0 < 1 + δ * ((k - 1 : ℕ) : ℝ) * ((n - (k - 1) : ℕ) : ℝ) := by positivity
  have hq_pos' : 0 < 1 + δ * ((k + 1 : ℕ) : ℝ) * ((n - (k + 1) : ℕ) : ℝ) := by positivity
  have hc_pos1 := counterSeq_pos n (k - 1)
  have hc_pos2 := counterSeq_pos n (k + 1)
  have hc_posk := counterSeq_pos n k
  have h1 : counterSeq n (k - 1) * counterSeq n (k + 1) *
      ((1 + δ * ((k - 1 : ℕ) : ℝ) * ((n - (k - 1) : ℕ) : ℝ)) *
       (1 + δ * ((k + 1 : ℕ) : ℝ) * ((n - (k + 1) : ℕ) : ℝ))) <
      counterSeq n k * counterSeq n k *
      ((1 + δ * (k : ℝ) * ((n - k : ℕ) : ℝ)) * (1 + δ * (k : ℝ) * ((n - k : ℕ) : ℝ))) := by
    calc counterSeq n (k - 1) * counterSeq n (k + 1) *
            ((1 + δ * ((k - 1 : ℕ) : ℝ) * ((n - (k - 1) : ℕ) : ℝ)) *
             (1 + δ * ((k + 1 : ℕ) : ℝ) * ((n - (k + 1) : ℕ) : ℝ)))
        ≤ counterSeq n k * counterSeq n k *
            ((1 + δ * ((k - 1 : ℕ) : ℝ) * ((n - (k - 1) : ℕ) : ℝ)) *
             (1 + δ * ((k + 1 : ℕ) : ℝ) * ((n - (k + 1) : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hlc (by positivity)
      _ < _ := mul_lt_mul_of_pos_left hqlc (by positivity)
  linarith

/-! Polynomial representation `karpPolyP` in `Polynomial ℂ` for exact degree & leading coeff. -/

private noncomputable def pochP (a : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | k + 1 => pochP a k * (Polynomial.X + Polynomial.C (a + (k : ℂ)))

private lemma pochP_eval (a z : ℂ) : ∀ k, (pochP a k).eval z = poch (z + a) k
  | 0 => by simp [pochP, poch]
  | k + 1 => by
      simp only [pochP, poch, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, pochP_eval a z k]
      ring

private lemma pochP_monic (a : ℂ) : ∀ k, (pochP a k).Monic
  | 0 => Polynomial.monic_one
  | k + 1 => (pochP_monic a k).mul (Polynomial.monic_X_add_C _)

private lemma pochP_natDegree (a : ℂ) : ∀ k, (pochP a k).natDegree = k
  | 0 => Polynomial.natDegree_one
  | k + 1 => by
      have hm1 := pochP_monic a k
      have hm2 : (Polynomial.X + Polynomial.C (a + (k : ℂ))).Monic := Polynomial.monic_X_add_C _
      rw [pochP, hm1.natDegree_mul hm2, pochP_natDegree a k, Polynomial.natDegree_X_add_C]

private noncomputable def stepPolyP (n m : ℕ) : Polynomial ℂ :=
  if m = 0 then 0
  else if m = 1 then Polynomial.C (ballotCoeff n 1 : ℂ) * pochP 1 (n - 2)
  else Polynomial.C (ballotCoeff n m : ℂ) * pochP 0 (n - m) * pochP 1 (m - 2)

private lemma stepPolyP_eval (n m : ℕ) (z : ℂ) :
    (stepPolyP n m).eval z = stepPoly n m z := by
  unfold stepPolyP stepPoly
  split_ifs
  · simp
  · simp [pochP_eval]
  · simp [pochP_eval]

private lemma stepPolyP_monic_part (n m : ℕ) (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    ∃ Q : Polynomial ℂ, Q.Monic ∧ Q.natDegree = n - 2 ∧
      stepPolyP n m = Polynomial.C (ballotCoeff n m : ℂ) * Q := by
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨pochP 1 (n - 2), pochP_monic 1 (n - 2), pochP_natDegree 1 (n - 2), ?_⟩
    simp [stepPolyP]
  · have hm2 : 2 ≤ m := by omega
    refine ⟨pochP 0 (n - m) * pochP 1 (m - 2),
      (pochP_monic 0 (n - m)).mul (pochP_monic 1 (m - 2)), ?_, ?_⟩
    · rw [(pochP_monic 0 (n - m)).natDegree_mul (pochP_monic 1 (m - 2)),
        pochP_natDegree, pochP_natDegree]
      omega
    · simp [stepPolyP, show m ≠ 0 by omega, hm1, mul_assoc]

private lemma stepPolyP_coeff_top (n m : ℕ) (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    (stepPolyP n m).coeff (n - 2) = (ballotCoeff n m : ℂ) := by
  obtain ⟨Q, hQ_monic, hQ_deg, hQ_eq⟩ := stepPolyP_monic_part n m hm h2m
  rw [hQ_eq, Polynomial.coeff_C_mul, ← hQ_deg, hQ_monic.coeff_natDegree, mul_one]

private lemma stepPolyP_coeff_gt (n m d : ℕ) (hm : 1 ≤ m) (h2m : 2 * m ≤ n) (hd : n - 2 < d) :
    (stepPolyP n m).coeff d = 0 := by
  obtain ⟨Q, _, hQ_deg, hQ_eq⟩ := stepPolyP_monic_part n m hm h2m
  rw [hQ_eq, Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma poly_eval_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → Polynomial ℂ) (z : ℂ) :
    (∑ i ∈ s, g i).eval z = ∑ i ∈ s, (g i).eval z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma poly_coeff_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → Polynomial ℂ) (d : ℕ) :
    (∑ i ∈ s, g i).coeff d = ∑ i ∈ s, (g i).coeff d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private noncomputable def karpPolyP (n : ℕ) (f : ℕ → ℝ) : Polynomial ℂ :=
  ∑ m ∈ Finset.Icc 1 (n / 2),
    Polynomial.C (((f m * f (n - m) - f (m - 1) * f (n - m + 1) : ℝ) : ℂ)) * stepPolyP n m

private lemma karpPolyP_eval (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℝ) (z : ℂ) :
    (karpPolyP n f).eval z = karpPoly n f z := by
  rw [karpPoly_eq_sum_stepPoly n hn f z]
  unfold karpPolyP
  rw [poly_eval_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_C, stepPolyP_eval]

private lemma weight_diff_nonneg_of_pf2 {n : ℕ} {f : ℕ → ℝ} (hpf2 : IsPF2 n f)
    {m : ℕ} (hm1 : 1 ≤ m) (h2m : 2 * m ≤ n) :
    0 ≤ f m * f (n - m) - f (m - 1) * f (n - m + 1) := by
  have hminor := hpf2.2 (m : ℤ) ((n - m + 1 : ℕ) : ℤ) (0 : ℤ) (1 : ℤ) (by omega) (by omega)
  have h11 : 0 ≤ (m : ℤ) - 0 ∧ (m : ℤ) - 0 ≤ (n : ℤ) := by omega
  have h22 : 0 ≤ ((n - m + 1 : ℕ) : ℤ) - 1 ∧ ((n - m + 1 : ℕ) : ℤ) - 1 ≤ (n : ℤ) := by omega
  have h12 : 0 ≤ (m : ℤ) - 1 ∧ (m : ℤ) - 1 ≤ (n : ℤ) := by omega
  have h21 : 0 ≤ ((n - m + 1 : ℕ) : ℤ) - 0 ∧ ((n - m + 1 : ℕ) : ℤ) - 0 ≤ (n : ℤ) := by omega
  simp only [toeplitzEntry, h11, h22, h12, h21, and_self, ↓reduceIte] at hminor
  have heq1 : ((m : ℤ) - 0).toNat = m := by omega
  have heq2 : (((n - m + 1 : ℕ) : ℤ) - 1).toNat = n - m := by omega
  have heq3 : ((m : ℤ) - 1).toNat = m - 1 := by omega
  have heq4 : (((n - m + 1 : ℕ) : ℤ) - 0).toNat = n - m + 1 := by omega
  rw [heq1, heq2, heq3, heq4] at hminor
  exact hminor

private lemma karpPolyP_deg_and_lc {n : ℕ} (hn : 8 ≤ n) {f : ℕ → ℝ} (hpf2 : IsPF2 n f)
    (h1_pos : 0 < f 1 * f (n - 1) - f 0 * f n) :
    karpPolyP n f ≠ 0 ∧
    (karpPolyP n f).natDegree = n - 2 ∧
    (f 1 * f (n - 1) - f 0 * f n) * ((n * (n - 1) : ℕ) : ℝ) ≤ ‖(karpPolyP n f).leadingCoeff‖ := by
  have hcoeff_top_re :
      (karpPolyP n f).coeff (n - 2) =
        (((∑ m ∈ Finset.Icc 1 (n / 2),
          (f m * f (n - m) - f (m - 1) * f (n - m + 1)) * (ballotCoeff n m : ℝ)) : ℝ) : ℂ) := by
    unfold karpPolyP
    rw [poly_coeff_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    simp only [Finset.mem_Icc] at hm
    rw [Polynomial.coeff_C_mul, stepPolyP_coeff_top n m hm.1 (by omega)]
    push_cast; ring
  have hterm_nonneg : ∀ m ∈ Finset.Icc 1 (n / 2),
      0 ≤ (f m * f (n - m) - f (m - 1) * f (n - m + 1)) * (ballotCoeff n m : ℝ) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hw := weight_diff_nonneg_of_pf2 hpf2 hm.1 (by omega)
    positivity
  have h1_mem : 1 ∈ Finset.Icc 1 (n / 2) := by simp; omega
  have hsum_ge :
      (f 1 * f (n - 1) - f 0 * f n) * ((n * (n - 1) : ℕ) : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 (n / 2),
        (f m * f (n - m) - f (m - 1) * f (n - m + 1)) * (ballotCoeff n m : ℝ) := by
    have hle := Finset.single_le_sum hterm_nonneg h1_mem
    have hsub : n - 1 + 1 = n := by omega
    have hb1 : (ballotCoeff n 1 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by simp [ballotCoeff]
    simpa [hsub, hb1] using hle
  have hlb_pos : 0 < (f 1 * f (n - 1) - f 0 * f n) * ((n * (n - 1) : ℕ) : ℝ) := by
    have hn_pos : (0 : ℝ) < ((n * (n - 1) : ℕ) : ℝ) := by
      have : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    exact mul_pos h1_pos hn_pos
  have htop_ne : (karpPolyP n f).coeff (n - 2) ≠ 0 := by
    rw [hcoeff_top_re]
    have hsum_pos : 0 < ∑ m ∈ Finset.Icc 1 (n / 2),
        (f m * f (n - m) - f (m - 1) * f (n - m + 1)) * (ballotCoeff n m : ℝ) := by linarith
    exact_mod_cast ne_of_gt hsum_pos
  have hgt_zero : ∀ d, n - 2 < d → (karpPolyP n f).coeff d = 0 := by
    intro d hd
    unfold karpPolyP
    rw [poly_coeff_sum]
    refine Finset.sum_eq_zero (fun m hm => ?_)
    simp only [Finset.mem_Icc] at hm
    rw [Polynomial.coeff_C_mul, stepPolyP_coeff_gt n m d hm.1 (by omega) hd, mul_zero]
  have hne : karpPolyP n f ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at htop_ne; exact htop_ne rfl
  have hdeg : (karpPolyP n f).natDegree = n - 2 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt_zero
    · exact Polynomial.le_natDegree_of_ne_zero htop_ne
  refine ⟨hne, hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hcoeff_top_re, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  exact hsum_ge

/-- **Theorem 3 (Strictly Log-Concave / Strictly `PF_2` Disproof for All `n ≥ 31`):**
For every `n ≥ 31`, there exists a strictly positive, strictly log-concave sequence `{g_k}_{k=0}^n`
(satisfying `IsStrictlyPF2 n g`, hence `IsPF2 n g` with every non-degenerate `2 × 2` Toeplitz
minor strictly positive) whose Karp polynomial `P_n^2(z)` has a root strictly in the open right
half-plane `Re(z) > 0` and is not Hurwitz stable. -/
theorem karp_conjecture3_disproof_strictly_pf2_all_n_ge_31 (n : ℕ) (hn : 31 ≤ n) :
    ∃ g : ℕ → ℝ,
      IsStrictlyPF2 n g ∧
      (∃ z : ℂ, karpPolyHigher 2 n g z = 0 ∧ 0 < z.re) ∧
      ¬ IsHurwitzStable (karpPolyHigher 2 n g) := by
  -- Start from the root `z₀` (with `0 < z₀.re`) of the unperturbed `counterSeq n`
  obtain ⟨_, _, ⟨z₀, hz₀_root, hz₀_re⟩, _⟩ := karp_conjecture3_disproof_all_n_ge_31 n hn
  rw [karpPolyHigher_two] at hz₀_root
  -- Explicit Lipschitz constant `B` bounding `‖P_n(strictCounterSeq n δ, z₀)‖ ≤ δ * B` for `δ ∈ (0, 1]`
  let termBound : ℕ → ℝ := fun k =>
    ((n.choose k : ℕ) : ℝ) * (counterSeq n k * counterSeq n (n - k)) *
      (2 * ((k : ℝ) * ((n - k : ℕ) : ℝ)) + ((k : ℝ) * ((n - k : ℕ) : ℝ)) ^ 2) *
      ‖poch z₀ k * poch z₀ (n - k) - poch (z₀ + 1) k * poch (z₀ - 1) (n - k)‖
  let B : ℝ := ∑ k ∈ Finset.range (n + 1), termBound k
  have hB_nonneg : 0 ≤ B := by
    refine Finset.sum_nonneg (fun k _ => ?_)
    have hc1 := le_of_lt (counterSeq_pos n k)
    have hc2 := le_of_lt (counterSeq_pos n (n - k))
    positivity
  -- Uniform positive lower bound on `‖leadingCoeff (karpPolyP n (strictCounterSeq n δ))‖`
  let cMin : ℝ := c1Val * ((n * (n - 1) : ℕ) : ℝ)
  have hcMin_pos : 0 < cMin := by
    have hn_pos : (0 : ℝ) < ((n * (n - 1) : ℕ) : ℝ) := by
      have : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    simp only [cMin, c1Val]
    positivity
  let δ : ℝ := min 1 (cMin * z₀.re ^ (n - 2) / (2 * (B + 1)))
  have hδ_pos : 0 < δ := by
    simp only [δ]
    exact lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_bound : δ * B < cMin * z₀.re ^ (n - 2) := by
    have hδ_le2 : δ ≤ cMin * z₀.re ^ (n - 2) / (2 * (B + 1)) := min_le_right _ _
    have hB1 : 0 < 2 * (B + 1) := by linarith
    have h1 : δ * (2 * (B + 1)) ≤ cMin * z₀.re ^ (n - 2) :=
      (le_div_iff₀ hB1).mp hδ_le2
    have h2 : δ * B < δ * (2 * (B + 1)) := by nlinarith
    linarith
  let g := strictCounterSeq n δ
  have hg_spf2 : IsStrictlyPF2 n g := strictCounterSeq_isStrictlyPF2 n (by omega) δ hδ_pos
  -- Bound `g 1 * g (n - 1) - g 0 * g n ≥ c1Val`
  have hg1_ge : c1Val ≤ g 1 * g (n - 1) - g 0 * g n := by
    simp only [g, strictCounterSeq, Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.sub_self]
    rw [counterSeq_symm n 1 (by omega),
      show counterSeq n n = counterSeq n 0 by simpa using counterSeq_symm n 0 (by omega)]
    have hfac1 : (1 : ℝ) ≤ 1 + δ * ((1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ δ * ((1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) := by positivity
      linarith
    have hfac2 : (1 : ℝ) ≤ 1 + δ * ((n - 1 : ℕ) : ℝ) * ((n - (n - 1) : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ δ * ((n - 1 : ℕ) : ℝ) * ((n - (n - 1) : ℕ) : ℝ) := by positivity
      linarith
    have hc1 : counterSeq n 1 = 1000000 := by
      unfold counterSeq; dsimp only; rw [show min 1 (n - 1) = 1 by omega]; norm_num
    have hc0 : counterSeq n 0 = 100000 := by
      unfold counterSeq; dsimp only; rw [show min 0 (n - 0) = 0 by omega]; norm_num
    rw [hc1, hc0]
    simp only [c1Val]
    nlinarith
  have hg1_pos : 0 < g 1 * g (n - 1) - g 0 * g n := by
    have : (0 : ℝ) < c1Val := by norm_num [c1Val]
    linarith
  obtain ⟨hP_ne, hP_deg, hP_lc⟩ := karpPolyP_deg_and_lc (by omega) hg_spf2.1 hg1_pos
  have hlc_ge : cMin ≤ ‖(karpPolyP n g).leadingCoeff‖ := by
    have hn_nonneg : (0 : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by positivity
    calc cMin = c1Val * ((n * (n - 1) : ℕ) : ℝ) := rfl
      _ ≤ (g 1 * g (n - 1) - g 0 * g n) * ((n * (n - 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hg1_ge hn_nonneg
      _ ≤ ‖(karpPolyP n g).leadingCoeff‖ := hP_lc
  -- Bound `‖(karpPolyP n g).eval z₀‖ ≤ δ * B`
  have heval_le : ‖(karpPolyP n g).eval z₀‖ ≤ δ * B := by
    rw [karpPolyP_eval n (by omega) g z₀]
    have hsub : karpPoly n g z₀ = karpPoly n g z₀ - karpPoly n (counterSeq n) z₀ := by
      rw [hz₀_root, sub_zero]
    rw [hsub]
    unfold karpPoly
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ Finset.range (n + 1),
            (((n.choose k : ℕ) : ℂ) * ((g k : ℂ) * (g (n - k) : ℂ)) *
              (poch z₀ k * poch z₀ (n - k) - poch (z₀ + 1) k * poch (z₀ - 1) (n - k)) -
             ((n.choose k : ℕ) : ℂ) * ((counterSeq n k : ℂ) * (counterSeq n (n - k) : ℂ)) *
              (poch z₀ k * poch z₀ (n - k) - poch (z₀ + 1) k * poch (z₀ - 1) (n - k)))‖
        ≤ ∑ k ∈ Finset.range (n + 1),
            ‖((n.choose k : ℕ) : ℂ) * ((g k : ℂ) * (g (n - k) : ℂ)) *
              (poch z₀ k * poch z₀ (n - k) - poch (z₀ + 1) k * poch (z₀ - 1) (n - k)) -
             ((n.choose k : ℕ) : ℂ) * ((counterSeq n k : ℂ) * (counterSeq n (n - k) : ℂ)) *
              (poch z₀ k * poch z₀ (n - k) - poch (z₀ + 1) k * poch (z₀ - 1) (n - k))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), δ * termBound k := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          set D := poch z₀ k * poch z₀ (n - k) - poch (z₀ + 1) k * poch (z₀ - 1) (n - k)
          have hfac :
              ((n.choose k : ℕ) : ℂ) * ((g k : ℂ) * (g (n - k) : ℂ)) * D -
              ((n.choose k : ℕ) : ℂ) * ((counterSeq n k : ℂ) * (counterSeq n (n - k) : ℂ)) * D =
              Complex.ofReal (((n.choose k : ℕ) : ℝ) *
                (g k * g (n - k) - counterSeq n k * counterSeq n (n - k))) * D := by
            push_cast; ring
          rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hA_eq : ((n - k : ℕ) : ℝ) * ((n - (n - k) : ℕ) : ℝ) =
              (k : ℝ) * ((n - k : ℕ) : ℝ) := by
            rw [Nat.sub_sub_self hkle]; ring
          set A : ℝ := (k : ℝ) * ((n - k : ℕ) : ℝ)
          have hA_nn : 0 ≤ A := by positivity
          have hgdiff :
              g k * g (n - k) - counterSeq n k * counterSeq n (n - k) =
              counterSeq n k * counterSeq n (n - k) * (δ * (2 * A + δ * A ^ 2)) := by
            simp only [g, strictCounterSeq]
            have h1 : δ * ((n - k : ℕ) : ℝ) * ((n - (n - k) : ℕ) : ℝ) = δ * A := by
              rw [mul_assoc, hA_eq]
            have h2 : δ * (k : ℝ) * ((n - k : ℕ) : ℝ) = δ * A := by
              rw [mul_assoc]
            rw [h1, h2]
            ring
          rw [hgdiff]
          have hnn : 0 ≤ ((n.choose k : ℕ) : ℝ) *
              (counterSeq n k * counterSeq n (n - k) * (δ * (2 * A + δ * A ^ 2))) := by
            have hc1 := le_of_lt (counterSeq_pos n k)
            have hc2 := le_of_lt (counterSeq_pos n (n - k))
            positivity
          rw [abs_of_nonneg hnn]
          have hδ_sq : 2 * A + δ * A ^ 2 ≤ 2 * A + A ^ 2 := by
            have : δ * A ^ 2 ≤ 1 * A ^ 2 := mul_le_mul_of_nonneg_right hδ_le1 (sq_nonneg A)
            linarith
          simp only [termBound, A, D]
          have hcoeff_nn : 0 ≤ ((n.choose k : ℕ) : ℝ) * (counterSeq n k * counterSeq n (n - k)) * δ := by
            have hc1 := le_of_lt (counterSeq_pos n k)
            have hc2 := le_of_lt (counterSeq_pos n (n - k))
            positivity
          have hstep :
              ((n.choose k : ℕ) : ℝ) * (counterSeq n k * counterSeq n (n - k) *
                (δ * (2 * ((k : ℝ) * ((n - k : ℕ) : ℝ)) +
                  δ * ((k : ℝ) * ((n - k : ℕ) : ℝ)) ^ 2))) ≤
              δ * (((n.choose k : ℕ) : ℝ) * (counterSeq n k * counterSeq n (n - k)) *
                (2 * ((k : ℝ) * ((n - k : ℕ) : ℝ)) +
                  ((k : ℝ) * ((n - k : ℕ) : ℝ)) ^ 2)) := by
            have hstep' := mul_le_mul_of_nonneg_left hδ_sq hcoeff_nn
            linarith
          calc ((n.choose k : ℕ) : ℝ) *
                (counterSeq n k * counterSeq n (n - k) *
                  (δ * (2 * ((k : ℝ) * ((n - k : ℕ) : ℝ)) +
                    δ * ((k : ℝ) * ((n - k : ℕ) : ℝ)) ^ 2))) * ‖D‖
              ≤ δ * (((n.choose k : ℕ) : ℝ) * (counterSeq n k * counterSeq n (n - k)) *
                  (2 * ((k : ℝ) * ((n - k : ℕ) : ℝ)) +
                    ((k : ℝ) * ((n - k : ℕ) : ℝ)) ^ 2)) * ‖D‖ :=
                mul_le_mul_of_nonneg_right hstep (norm_nonneg D)
            _ = δ * (((n.choose k : ℕ) : ℝ) * (counterSeq n k * counterSeq n (n - k)) *
                  (2 * ((k : ℝ) * ((n - k : ℕ) : ℝ)) +
                    ((k : ℝ) * ((n - k : ℕ) : ℝ)) ^ 2) * ‖D‖) := by ring
      _ = δ * B := by rw [← Finset.mul_sum]
  have hsmall : ‖(karpPolyP n g).eval z₀‖ <
      ‖(karpPolyP n g).leadingCoeff‖ * z₀.re ^ (karpPolyP n g).natDegree := by
    rw [hP_deg]
    calc ‖(karpPolyP n g).eval z₀‖ ≤ δ * B := heval_le
      _ < cMin * z₀.re ^ (n - 2) := hδ_bound
      _ ≤ ‖(karpPolyP n g).leadingCoeff‖ * z₀.re ^ (n - 2) :=
          mul_le_mul_of_nonneg_right hlc_ge (by positivity)
  obtain ⟨r, hr_root, hr_re⟩ := exists_rhp_root_of_small_eval (karpPolyP n g) hP_ne z₀ hz₀_re hsmall
  rw [karpPolyP_eval n (by omega) g r, ← karpPolyHigher_two] at hr_root
  refine ⟨g, hg_spf2, ⟨r, hr_root, hr_re⟩, ?_⟩
  intro hhurwitz
  have := hhurwitz r hr_root
  linarith

/-! ## Section 7: Small-Degree Strictly `PF_2` Disproof at `n = 15` (Theorem 4) -/

/-- Explicit two-digit strictly positive, strictly log-concave integer sequence at `n = 15`:
`(1, 50, 51, 52, 53, 54, 55, 56, 56, 55, 54, 53, 52, 51, 50, 1)`. -/
def counterSeq15 (k : ℕ) : ℝ :=
  if k = 0 ∨ k = 15 then 1 else 49 + (min k (15 - k) : ℝ)

theorem counterSeq15_isStrictlyPF2 : IsStrictlyPF2 15 counterSeq15 := by
  refine isStrictlyPF2_of_pos_strictLogConcave ?_ ?_
  · intro k hk
    interval_cases k <;> norm_num [counterSeq15]
  · intro k hk1 hkn
    interval_cases k <;> norm_num [counterSeq15]

/-- Reduced degree-6 quotient polynomial `Q₁₅(z) = P₁₅(z) / (840 · (z + 1)_7)`. -/
private noncomputable def counterPoly15 : Polynomial ℂ :=
  Polynomial.C 771891120 +
  Polynomial.C 512608020 * Polynomial.X +
  Polynomial.C 178481896 * Polynomial.X ^ 2 +
  Polynomial.C 46966875 * Polynomial.X ^ 3 +
  Polynomial.C 8996875 * Polynomial.X ^ 4 +
  Polynomial.C 1006665 * Polynomial.X ^ 5 +
  Polynomial.C 47029 * Polynomial.X ^ 6

private lemma counterPoly15_deg_lc :
    counterPoly15 ≠ 0 ∧ counterPoly15.natDegree = 6 ∧ counterPoly15.leadingCoeff = 47029 := by
  have h6 : counterPoly15.coeff 6 = 47029 := by
    simp [counterPoly15, Polynomial.coeff_X_pow]
  have hgt : ∀ d, 6 < d → counterPoly15.coeff d = 0 := by
    intro d hd
    have h0 : d ≠ 0 := by omega
    have h1 : 1 ≠ d := by omega
    have h2 : d ≠ 2 := by omega
    have h3 : d ≠ 3 := by omega
    have h4 : d ≠ 4 := by omega
    have h5 : d ≠ 5 := by omega
    have h6' : d ≠ 6 := by omega
    simp [counterPoly15, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
      h0, h1, h2, h3, h4, h5, h6']
  have hne : counterPoly15 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at h6
    norm_num at h6
  have hdeg : counterPoly15.natDegree = 6 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [h6]; norm_num)
  refine ⟨hne, hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, h6]

/-- Exact factorization `P₁₅(counterSeq15, z) = 840 · (z + 1)_7 · counterPoly15(z)`. -/
theorem karpPoly_counterSeq15_factor (z : ℂ) :
    karpPoly 15 counterSeq15 z = 840 * poch (z + 1) 7 * counterPoly15.eval z := by
  rw [karpPoly_eq_sum_stepPoly 15 (by omega) counterSeq15 z]
  have hIcc : Finset.Icc 1 (15 / 2) = {1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hIcc]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hb1 : ballotCoeff 15 1 = 210 := by decide
  have hb2 : ballotCoeff 15 2 = 2520 := by decide
  have hb3 : ballotCoeff 15 3 = 13650 := by decide
  have hb4 : ballotCoeff 15 4 = 43680 := by decide
  have hb5 : ballotCoeff 15 5 = 90090 := by decide
  have hb6 : ballotCoeff 15 6 = 120120 := by decide
  have hb7 : ballotCoeff 15 7 = 90090 := by decide
  have hp13 : poch (z + 1) 13 = poch (z + 1) 7 * poch (z + 8) 6 := by
    have h := poch_add (z + 1) 7 6
    have h8 : z + 1 + (7 : ℂ) = z + 8 := by ring
    simpa [h8] using h
  have hpz : ∀ k, poch z (8 + k) = z * poch (z + 1) 7 * poch (z + 8) k := by
    intro k
    have h1 : 8 + k = (7 + k) + 1 := by omega
    rw [h1, poch_succ_left, poch_add (z + 1) 7 k]
    have h8 : z + 1 + ((7 : ℕ) : ℂ) = z + 8 := by push_cast; ring
    rw [h8]; ring
  have hs1 : stepPoly 15 1 z = 210 * poch (z + 1) 7 * poch (z + 8) 6 := by
    simp only [stepPoly, one_ne_zero, ↓reduceIte, hb1, hp13]
    push_cast; ring
  have hs2 : stepPoly 15 2 z = 2520 * poch (z + 1) 7 * (z * poch (z + 8) 5) := by
    simp only [stepPoly, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hb2]
    have h13 : (15 - 2 : ℕ) = 8 + 5 := rfl
    have h0 : (2 - 2 : ℕ) = 0 := rfl
    rw [h13, h0, hpz 5, poch_zero]
    push_cast; ring
  have hs3 : stepPoly 15 3 z = 13650 * poch (z + 1) 7 * (z * poch (z + 8) 4 * poch (z + 1) 1) := by
    simp only [stepPoly, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hb3]
    have h12 : (15 - 3 : ℕ) = 8 + 4 := rfl
    have h1 : (3 - 2 : ℕ) = 1 := rfl
    rw [h12, h1, hpz 4]
    push_cast; ring
  have hs4 : stepPoly 15 4 z = 43680 * poch (z + 1) 7 * (z * poch (z + 8) 3 * poch (z + 1) 2) := by
    simp only [stepPoly, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hb4]
    have h11 : (15 - 4 : ℕ) = 8 + 3 := rfl
    have h2 : (4 - 2 : ℕ) = 2 := rfl
    rw [h11, h2, hpz 3]
    push_cast; ring
  have hs5 : stepPoly 15 5 z = 90090 * poch (z + 1) 7 * (z * poch (z + 8) 2 * poch (z + 1) 3) := by
    simp only [stepPoly, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hb5]
    have h10 : (15 - 5 : ℕ) = 8 + 2 := rfl
    have h3 : (5 - 2 : ℕ) = 3 := rfl
    rw [h10, h3, hpz 2]
    push_cast; ring
  have hs6 : stepPoly 15 6 z = 120120 * poch (z + 1) 7 * (z * poch (z + 8) 1 * poch (z + 1) 4) := by
    simp only [stepPoly, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hb6]
    have h9 : (15 - 6 : ℕ) = 8 + 1 := rfl
    have h4 : (6 - 2 : ℕ) = 4 := rfl
    rw [h9, h4, hpz 1]
    push_cast; ring
  have hs7 : stepPoly 15 7 z = 90090 * poch (z + 1) 7 * (z * poch (z + 8) 0 * poch (z + 1) 5) := by
    simp only [stepPoly, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hb7]
    have h8 : (15 - 7 : ℕ) = 8 + 0 := rfl
    have h5 : (7 - 2 : ℕ) = 5 := rfl
    rw [h8, h5, hpz 0]
    push_cast; ring
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  have hw1 : counterSeq15 1 * counterSeq15 (15 - 1) - counterSeq15 (1 - 1) * counterSeq15 (15 - 1 + 1) = 2499 := by
    norm_num [counterSeq15]
  have hw2 : counterSeq15 2 * counterSeq15 (15 - 2) - counterSeq15 (2 - 1) * counterSeq15 (15 - 2 + 1) = 101 := by
    norm_num [counterSeq15]
  have hw3 : counterSeq15 3 * counterSeq15 (15 - 3) - counterSeq15 (3 - 1) * counterSeq15 (15 - 3 + 1) = 103 := by
    norm_num [counterSeq15]
  have hw4 : counterSeq15 4 * counterSeq15 (15 - 4) - counterSeq15 (4 - 1) * counterSeq15 (15 - 4 + 1) = 105 := by
    norm_num [counterSeq15]
  have hw5 : counterSeq15 5 * counterSeq15 (15 - 5) - counterSeq15 (5 - 1) * counterSeq15 (15 - 5 + 1) = 107 := by
    norm_num [counterSeq15]
  have hw6 : counterSeq15 6 * counterSeq15 (15 - 6) - counterSeq15 (6 - 1) * counterSeq15 (15 - 6 + 1) = 109 := by
    norm_num [counterSeq15]
  have hw7 : counterSeq15 7 * counterSeq15 (15 - 7) - counterSeq15 (7 - 1) * counterSeq15 (15 - 7 + 1) = 111 := by
    norm_num [counterSeq15]
  rw [hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  simp only [counterPoly15, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, poch, Complex.ofReal_ofNat]
  push_cast
  ring

/-- **Theorem 4 (Small-Degree Strictly `PF_2` Disproof at `n = 15`):**
Already at `n = 15` (`deg P_15 = 13`), the explicit two-digit strictly positive, strictly
log-concave integer sequence `(1, 50, 51, 52, 53, 54, 55, 56, 56, 55, 54, 53, 52, 51, 50, 1)`
satisfies `IsStrictlyPF2 15` (every non-degenerate `2 × 2` Toeplitz minor strictly `> 0`), yet
Karp's polynomial `P_15^2(z)` has a complex root strictly in `Re(z) > 0` and is not Hurwitz stable. -/
theorem karp_conjecture3_disproof_n15 :
    IsStrictlyPF2 15 counterSeq15 ∧
    (∃ z : ℂ, karpPolyHigher 2 15 counterSeq15 z = 0 ∧ 0 < z.re) ∧
    ¬ IsHurwitzStable (karpPolyHigher 2 15 counterSeq15) := by
  have hspf2 : IsStrictlyPF2 15 counterSeq15 := counterSeq15_isStrictlyPF2
  obtain ⟨hQ_ne, hQ_deg, hQ_lc⟩ := counterPoly15_deg_lc
  let z₀ : ℂ := ⟨953088287 / 10000000000, 40342018419 / 10000000000⟩
  have hz₀_re : 0 < z₀.re := by norm_num [z₀]
  have hsmall_sq : ‖counterPoly15.eval z₀‖ ^ 2 <
      (‖counterPoly15.leadingCoeff‖ * z₀.re ^ counterPoly15.natDegree) ^ 2 := by
    rw [hQ_deg, hQ_lc, Complex.sq_norm, Complex.normSq_apply]
    have hlc_norm : ‖(47029 : ℂ)‖ = 47029 := by
      rw [show (47029 : ℂ) = ((47029 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [hlc_norm]
    simp only [counterPoly15, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, pow_succ, pow_zero, one_mul,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, z₀]
    norm_num
  have hsmall : ‖counterPoly15.eval z₀‖ <
      ‖counterPoly15.leadingCoeff‖ * z₀.re ^ counterPoly15.natDegree := by
    have h1 : 0 ≤ ‖counterPoly15.eval z₀‖ := norm_nonneg _
    have h2 : 0 ≤ ‖counterPoly15.leadingCoeff‖ * z₀.re ^ counterPoly15.natDegree := by positivity
    nlinarith
  obtain ⟨r, hr_root, hr_re⟩ := exists_rhp_root_of_small_eval counterPoly15 hQ_ne z₀ hz₀_re hsmall
  have hr_karp : karpPolyHigher 2 15 counterSeq15 r = 0 := by
    rw [karpPolyHigher_two, karpPoly_counterSeq15_factor, hr_root, mul_zero]
  refine ⟨hspf2, ⟨r, hr_karp, hr_re⟩, ?_⟩
  intro hhurwitz
  have := hhurwitz r hr_karp
  linarith

end KarpConjecture3

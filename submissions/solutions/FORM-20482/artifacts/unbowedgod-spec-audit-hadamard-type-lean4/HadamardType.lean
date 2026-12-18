import Mathlib

/-!
# Hadamard-type matrices over finite fields: the loophole and the tightened existence theorem

Catalog id FORM-20482: T. Kojima, *Hadamard-type matrices on finite fields and some open problems*
(IEICE Technical Report 119(198), 2019). In the 2019 papers of the same author the entries are taken
in `GF(p) \ {0}`; in the follow-up papers (2025) zero entries are allowed and the condition is
`H Hᵀ = n I` modulo `p`.

* `null_matrix_isHType`, `scalar_isHType`, `block_isHType`: with zero entries allowed, the zero matrix
  (for `p ∣ n`), the scalar matrix `√n I` and block diagonal matrices with `2 × 2` blocks are witnesses.
* `order_six_gf3`: the published remark that there is no H-type matrix of order 6 over `GF(3)` is false,
  even with all entries nonzero.
* `nowhereZero_iff`: **tightened problem, solved completely.** Over a finite field of odd characteristic
  there is an `n × n` matrix with *all entries nonzero* and `H Hᵀ = n I` if and only if `n` is even or
  `n` is a square in the field (`n ≥ 1`).
-/

open Matrix

namespace HadamardType

variable {K : Type*} [Field K]

/-- `H Hᵀ = n I`. -/
def IsHType {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι K) : Prop :=
  H * Hᵀ = (Fintype.card ι : K) • (1 : Matrix ι ι K)

/-- All entries are nonzero, as in the 2019 definition. -/
def NowhereZero {ι : Type*} (H : Matrix ι ι K) : Prop := ∀ i j, H i j ≠ 0

/-! ### The loophole: degenerate witnesses when zero entries are allowed -/

lemma null_matrix_isHType (n : ℕ) (h : (n : K) = 0) : IsHType (0 : Matrix (Fin n) (Fin n) K) := by
  simp [IsHType, h]

lemma scalar_isHType (n : ℕ) (t : K) (ht : t ^ 2 = n) :
    IsHType (t • (1 : Matrix (Fin n) (Fin n) K)) := by
  simp only [IsHType, transpose_smul, transpose_one, smul_mul_smul_comm, one_mul, Fintype.card_fin]
  rw [← ht, sq]

lemma block_isHType (m : ℕ) (a b : K) (hab : a ^ 2 + b ^ 2 = ((2 * m : ℕ) : K)) :
    IsHType (kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) K) !![a, b; b, -a]) := by
  have h2 : (!![a, b; b, -a] : Matrix (Fin 2) (Fin 2) K) * !![a, b; b, -a]ᵀ = (a ^ 2 + b ^ 2) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  unfold IsHType
  rw [← kroneckerMap_transpose]
  have := Matrix.mul_kronecker_mul (1 : Matrix (Fin m) (Fin m) K) (1 : Matrix (Fin m) (Fin m) K)ᵀ
    (!![a, b; b, -a] : Matrix (Fin 2) (Fin 2) K) (!![a, b; b, -a])ᵀ
  rw [← this, h2, transpose_one, one_mul, Matrix.kronecker_smul, Matrix.one_kronecker_one, hab]
  congr 2
  simp [Fintype.card_prod, mul_comm]

/-- The all-ones matrix. -/
def J (n : ℕ) : Matrix (Fin n) (Fin n) K := fun _ _ => 1

lemma J_isHType (n : ℕ) (h : (n : K) = 0) : IsHType (J n : Matrix (Fin n) (Fin n) K) := by
  ext i j
  simp [Matrix.mul_apply, J, h]

lemma J_nowhereZero (n : ℕ) : NowhereZero (J n : Matrix (Fin n) (Fin n) K) := fun _ _ => one_ne_zero

/-- Kodama and Kojima (2025, Remark 4) state: "when n = 6, there are no H-type matrices on GF(3)".
The all-ones matrix is one, and it has no zero entry. -/
theorem order_six_gf3 : ∃ H : Matrix (Fin 6) (Fin 6) (ZMod 3), IsHType H ∧ NowhereZero H := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact ⟨J 6, J_isHType 6 (by decide), J_nowhereZero 6⟩

/-! ### Householder matrices -/

/-- `t (I - (2/S) v vᵀ)` with `S = ∑ vᵢ²`. -/
def house {ι : Type*} [Fintype ι] [DecidableEq ι] (t : K) (v : ι → K) : Matrix ι ι K :=
  t • (1 - (2 / ∑ i, v i ^ 2) • vecMulVec v v)

lemma house_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (t : K) (v : ι → K) (hS : ∑ i, v i ^ 2 ≠ 0) :
    house t v * (house t v)ᵀ = t ^ 2 • 1 := by
  set S := ∑ i, v i ^ 2 with hSdef
  have hT : (vecMulVec v v)ᵀ = vecMulVec v v := by
    ext i j; simp [vecMulVec_apply, mul_comm]
  have hdot : v ⬝ᵥ v = S := by simp [dotProduct, hSdef, sq]
  have hsq : vecMulVec v v * vecMulVec v v = S • vecMulVec v v := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    have : ∀ x, v i * v x * (v x * v j) = v x ^ 2 * (v i * v j) := fun x => by ring
    simp_rw [this]
    rw [← Finset.sum_mul]
  unfold house
  rw [transpose_smul, transpose_sub, transpose_one, transpose_smul, hT, smul_mul_smul_comm, ← sq]
  congr 1
  rw [← hSdef, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, hsq, smul_smul]
  have hc : 2 / S * (2 / S) * S = 2 / S + 2 / S := by field_simp; ring
  rw [hc, add_smul]
  abel

lemma house_nowhereZero {ι : Type*} [Fintype ι] [DecidableEq ι] (h2 : (2 : K) ≠ 0) (t : K) (ht : t ≠ 0)
    (v : ι → K) (hS : ∑ i, v i ^ 2 ≠ 0) (hv : ∀ i, v i ≠ 0) (hd : ∀ i, 2 * v i ^ 2 ≠ ∑ i, v i ^ 2) :
    NowhereZero (house t v) := by
  intro i j
  set S := ∑ i, v i ^ 2 with hSdef
  have e : house t v i j = t * ((if i = j then 1 else 0) - 2 / S * (v i * v j)) := by
    simp [house, Matrix.one_apply, vecMulVec_apply, ← hSdef]
  rw [e]
  refine mul_ne_zero ht ?_
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    intro h
    apply hd i
    field_simp at h
    linear_combination -h
  · rw [ite_eq_right hij, zero_sub, neg_ne_zero]
    exact mul_ne_zero (div_ne_zero h2 hS) (mul_ne_zero (hv i) (hv j))

/-! ### Existence -/

/-- The case of a nonzero square `n`. -/
lemma exists_of_square [Finite K] (h2 : (2 : K) ≠ 0) (n : ℕ) (hn : 0 < n) (hn0 : (n : K) ≠ 0) (t : K)
    (ht : t ^ 2 = n) : ∃ H : Matrix (Fin n) (Fin n) K, IsHType H ∧ NowhereZero H := by
  classical
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hn0
    rw [← ht]; simp
  by_cases hn2 : (n : K) = 2
  · -- choose `s` with `s ≠ 0`, `s² ≠ 1`, `s² ≠ -1`
    have hfour : ∃ s : K, s ≠ 0 ∧ s ^ 2 ≠ 1 ∧ s ^ 2 ≠ -1 := by
      by_contra hcon
      push Not at hcon
      -- then every nonzero element is a fourth root of unity; apply this to `t`
      have hall : ∀ s : K, s ≠ 0 → s ^ 2 = 1 ∨ s ^ 2 = -1 := fun s hs => by
        by_cases h1 : s ^ 2 = 1
        · exact Or.inl h1
        · exact Or.inr (hcon s hs h1)
      have ht2 : t ^ 2 = 2 := ht.trans hn2
      rcases hall t ht0 with h | h
      · -- 2 = 1
        have : (1 : K) = 0 := by linear_combination h - ht2
        exact one_ne_zero this
      · -- 2 = -1, so 3 = 0 and t² = -1; then 1 + t is neither zero nor a fourth root of unity
        have h3 : (3 : K) = 0 := by linear_combination h - ht2
        have hs0 : 1 + t ≠ 0 := by
          intro h0
          have : t = -1 := by linear_combination h0
          rw [this] at h
          exact h2 (by linear_combination h)
        rcases hall (1 + t) hs0 with h1 | h1
        · -- (1+t)² = 2t
          have : t * 2 = 1 := by linear_combination h1 - h
          have h4 : t ^ 2 * 4 = 1 := by linear_combination (2 * t + 1) * this
          have : (5 : K) = 0 := by linear_combination 4 * h - h4
          have : (2 : K) = 0 := by linear_combination this - h3
          exact h2 this
        · have : t * 2 = -1 := by linear_combination h1 - h
          have h4 : t ^ 2 * 4 = 1 := by linear_combination (2 * t - 1) * this
          have : (5 : K) = 0 := by linear_combination 4 * h - h4
          have : (2 : K) = 0 := by linear_combination this - h3
          exact h2 this
    obtain ⟨s, hs0, hs1, hs2⟩ := hfour
    set i₀ : Fin n := ⟨0, hn⟩
    set v : Fin n → K := fun i => if i = i₀ then s else 1 with hv
    have hSval : ∑ i, v i ^ 2 = 1 + s ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h1 : ∑ i ∈ Finset.univ.erase i₀, v i ^ 2 = ∑ i ∈ Finset.univ.erase i₀, (1 : K) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [hv, Finset.ne_of_mem_erase hi]
      rw [h1]
      have hcard : (Finset.univ.erase i₀ : Finset (Fin n)).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_pred hn, hn2]
      simp [hv]; ring
    have hS0 : ∑ i, v i ^ 2 ≠ 0 := by
      rw [hSval]; intro h; exact hs2 (by linear_combination h)
    refine ⟨house t v, ?_, house_nowhereZero h2 t ht0 v hS0 ?_ ?_⟩
    · unfold IsHType
      rw [house_mul t v hS0, ht, Fintype.card_fin]
    · intro i
      by_cases hi : i = i₀ <;> simp [hv, hi, hs0]
    · intro i h
      rw [hSval] at h
      by_cases hi : i = i₀
      · simp only [hv, hi, ite_true] at h
        exact hs1 (by linear_combination h)
      · simp only [hv, hi, ite_false] at h
        exact hs1 (by linear_combination -h)
  · set v : Fin n → K := fun _ => 1 with hv
    have hSval : ∑ i, v i ^ 2 = n := by simp [hv]
    have hS0 : ∑ i, v i ^ 2 ≠ 0 := by rw [hSval]; exact hn0
    refine ⟨house t v, ?_, house_nowhereZero h2 t ht0 v hS0 (fun _ => one_ne_zero) ?_⟩
    · unfold IsHType
      rw [house_mul t v hS0, ht, Fintype.card_fin]
    · intro i h
      rw [hSval] at h
      exact hn2 (by rw [← h]; simp [hv])

/-- The case of an even non-square `n`. -/
lemma exists_of_even [Finite K] (h2 : (2 : K) ≠ 0) (m : ℕ)
    (hns : ¬ IsSquare ((m + m : ℕ) : K)) :
    ∃ H : Matrix (Fin (m + m)) (Fin (m + m)) K, IsHType H ∧ NowhereZero H := by
  classical
  have := Fintype.ofFinite K
  have hn0 : ((m + m : ℕ) : K) ≠ 0 := by
    intro h; apply hns; rw [h]; exact ⟨0, by simp⟩
  have hmm : ((m + m : ℕ) : K) = 2 * m := by push_cast; ring
  have hm0 : (m : K) ≠ 0 := by
    intro h; apply hn0; rw [hmm, h, mul_zero]
  have hm2 : (m : K) ≠ 2 := by
    intro h; apply hns; rw [hmm, h]; exact ⟨2, rfl⟩
  have hchar : ringChar K ≠ 2 := fun h => h2 (by
    have := ringChar.Nat.cast_ringChar (R := K)
    rw [h] at this; exact_mod_cast this)
  obtain ⟨a, b, hab⟩ : ∃ a b : K, a ^ 2 + b ^ 2 = ((m + m : ℕ) : K) := by
    have hcard : Fintype.card K % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar
    obtain ⟨a, b, h⟩ := FiniteField.exists_root_sum_quadratic
      (f := Polynomial.X ^ 2) (g := Polynomial.X ^ 2 - Polynomial.C ((m + m : ℕ) : K))
      (by simp) (Polynomial.degree_X_pow_sub_C (by norm_num) _) hcard
    refine ⟨a, b, ?_⟩
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C] at h
    linear_combination h
  have ha : a ≠ 0 := by
    rintro rfl
    apply hns
    exact ⟨b, by rw [← hab]; ring⟩
  have hb : b ≠ 0 := by
    rintro rfl
    apply hns
    exact ⟨a, by rw [← hab]; ring⟩
  -- the matrix `[[a, b], [b, -a]] ⊗ R` with `R` the Householder matrix of the all-ones vector
  set v : Fin m → K := fun _ => 1 with hv
  have hSval : ∑ i, v i ^ 2 = m := by simp [hv]
  have hS0 : ∑ i, v i ^ 2 ≠ 0 := by rw [hSval]; exact hm0
  set R : Matrix (Fin m) (Fin m) K := house 1 v with hR
  have hRR : R * Rᵀ = 1 := by rw [hR, house_mul 1 v hS0]; simp
  have hRnz : NowhereZero R := house_nowhereZero h2 1 one_ne_zero v hS0 (fun _ => one_ne_zero) (by
    intro i h
    rw [hSval] at h
    exact hm2 (by rw [← h]; simp [hv]))
  set H : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K := fromBlocks (a • R) (b • R) (b • R) (-(a • R)) with hH
  have hHH : H * Hᵀ = ((m + m : ℕ) : K) • 1 := by
    rw [hH, fromBlocks_transpose, fromBlocks_multiply]
    simp only [transpose_smul, transpose_neg, smul_mul_smul_comm, mul_neg, neg_mul, neg_neg, hRR]
    rw [← hab, ← fromBlocks_one, fromBlocks_smul]
    congr 1
    · rw [← add_smul]; congr 1; ring
    · rw [smul_zero, ← sub_eq_add_neg, ← sub_smul, sub_eq_zero.2 (mul_comm a b), zero_smul]
    · rw [smul_zero, ← sub_eq_add_neg, ← sub_smul, sub_eq_zero.2 (mul_comm b a), zero_smul]
    · rw [← add_smul]; congr 1; ring
  refine ⟨H.submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_, ?_⟩
  · unfold IsHType
    rw [transpose_submatrix, submatrix_mul_equiv, hHH]
    ext i j
    simp [Matrix.one_apply, Fintype.card_fin]
  · intro i j
    rw [submatrix_apply]
    rcases finSumFinEquiv.symm i with i' | i' <;> rcases finSumFinEquiv.symm j with j' | j' <;>
      simp [hH, ha, hb, hRnz i' j']

/-- In odd order `n` must be a square (with or without zero entries). -/
lemma isSquare_of_odd (n : ℕ) (hodd : Odd n) (H : Matrix (Fin n) (Fin n) K) (hH : IsHType H) :
    IsSquare (n : K) := by
  by_cases hn0 : (n : K) = 0
  · rw [hn0]; exact ⟨0, by simp⟩
  obtain ⟨k, hk⟩ := hodd
  have hdet : H.det ^ 2 = (n : K) ^ n := by
    have := congrArg Matrix.det hH
    rw [det_mul, det_transpose, det_smul, det_one, mul_one, Fintype.card_fin] at this
    rw [sq]; exact this
  refine ⟨H.det / (n : K) ^ k, ?_⟩
  have h1 : (n : K) ^ n = (n : K) ^ k * (n : K) ^ k * n := by
    have e : (n : K) ^ n = (n : K) ^ (k + k + 1) := congrArg (fun j => (n : K) ^ j) (by omega)
    rw [e, pow_succ, pow_add]
  have hk0 : (n : K) ^ k ≠ 0 := pow_ne_zero k hn0
  rw [div_mul_div_comm, ← sq, hdet, h1]
  field_simp

/-- **The tightened existence problem.** Let `K` be a finite field of odd characteristic and `n ≥ 1`.
There is an `n × n` matrix over `K` without zero entries such that `H Hᵀ = n I` if and only if `n` is
even or `n` is a square in `K`. -/
theorem nowhereZero_iff [Finite K] (h2 : (2 : K) ≠ 0) (n : ℕ) (hn : 0 < n) :
    (∃ H : Matrix (Fin n) (Fin n) K, IsHType H ∧ NowhereZero H) ↔ Even n ∨ IsSquare (n : K) := by
  constructor
  · rintro ⟨H, hH, -⟩
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inl he
    · exact Or.inr (isSquare_of_odd n ho H hH)
  · intro h
    by_cases hn0 : (n : K) = 0
    · exact ⟨J n, J_isHType n hn0, J_nowhereZero n⟩
    by_cases hsq : IsSquare (n : K)
    · obtain ⟨t, ht⟩ := hsq
      exact exists_of_square h2 n hn hn0 t (by rw [ht, sq])
    · rcases h with ⟨m, rfl⟩ | h
      · exact exists_of_even h2 m hsq
      · exact absurd h hsq

/-- The statement for `GF(p)`, `p` an odd prime: an H-type matrix of order `n` with entries in
`GF(p) \ {0}` exists if and only if `n` is even or `n` is a quadratic residue (or zero) modulo `p`. -/
theorem nowhereZero_iff_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ℕ) (hn : 0 < n) :
    (∃ H : Matrix (Fin n) (Fin n) (ZMod p), IsHType H ∧ NowhereZero H) ↔ Even n ∨ IsSquare (n : ZMod p) := by
  refine nowhereZero_iff ?_ n hn
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)

end HadamardType

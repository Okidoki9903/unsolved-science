import Mathlib

/-!
# Witness for the spec audit of FORM-21208: a settled question of Armario on Sylvester matrices

FORM-21208 cites a one-page abstract (J. A. Armario, *On two open problems in Hadamard matrices*, EACA
2012) that does not say what its two problems are. The closest paper by the same author, *On permanents of
Sylvester Hadamard matrices*, arXiv:1311.2427, states for `p = 1, 2, 3, 4` (Lemma 3.1): for `1 ≤ k ≤ p - 1`
any `2^k` rows of the Sylvester Hadamard matrix of order `2^p` have a column whose sum over those rows is
zero. Section 4, item (2), asks to "study if for each `p > 4` Lemma 3.1 is true", and Proposition 4.1 derives
from a positive answer that every binary `(2^(p-1), p)` code whose generator matrix has distinct columns has
a word of weight `2^(p-2)`.

This question is NOT open. For `k = p - 1` the rows are the support of a balanced Boolean function, and the
lemma says that its Walsh transform has a second zero. Carlet and Mesnager (2004/05) constructed balanced
functions with exactly one Walsh zero for all `p ≥ 10`, and examples for `p = 7, 8, 9` have been published
since (IEEE document 10619662; eprint 2026/037). The file verifies that the question, if taken as the
specification, has a short answer: the statement fails for every `p ≥ 7`, by padding one set of 64 rows
(`not_lemma31`), and the conclusion of Proposition 4.1 fails for `p = 7` (`no_codeword_of_weight_32`). No
open problem is claimed solved.
-/

open Matrix Finset
open scoped Kronecker

namespace SylvesterRows

/-- Index set of the Sylvester matrix of order `2^p`: binary vectors of length `p`. -/
def Idx : ℕ → Type
  | 0 => Unit
  | p + 1 => Bool × Idx p

instance instDecidableEqIdx : (p : ℕ) → DecidableEq (Idx p)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | p + 1 => by
      haveI := instDecidableEqIdx p
      exact inferInstanceAs (DecidableEq (Bool × Idx p))

instance instFintypeIdx : (p : ℕ) → Fintype (Idx p)
  | 0 => inferInstanceAs (Fintype Unit)
  | p + 1 => by
      haveI := instFintypeIdx p
      exact inferInstanceAs (Fintype (Bool × Idx p))

/-- `H_2 = [[1, 1], [1, -1]]`. -/
def H2 : Matrix Bool Bool ℤ := Matrix.of fun a b => if a && b then -1 else 1

/-- Sylvester's matrices: `H_(2^(p+1)) = H_2 ⊗ H_(2^p)`. -/
def sylvester : (p : ℕ) → Matrix (Idx p) (Idx p) ℤ
  | 0 => Matrix.of fun _ _ => 1
  | p + 1 => (H2 ⊗ₖ sylvester p : Matrix (Bool × Idx p) (Bool × Idx p) ℤ)

lemma sylvester_succ (p : ℕ) (a b : Bool) (x y : Idx p) :
    sylvester (p + 1) (a, x) (b, y) = (if a && b then -1 else 1) * sylvester p x y := rfl

lemma card_idx : (p : ℕ) → Fintype.card (Idx p) = 2 ^ p
  | 0 => rfl
  | p + 1 => by
      have h : Fintype.card (Bool × Idx p) = 2 * 2 ^ p := by
        rw [Fintype.card_prod, Fintype.card_bool, card_idx p]
      rw [pow_succ, mul_comm]
      exact h

lemma H2_mul : H2 * H2ᵀ = (2 : ℤ) • (1 : Matrix Bool Bool ℤ) := by decide

/-- `sylvester p` is a Hadamard matrix: `H Hᵀ = 2^p I` (the entries are `±1` by `sylvester_sq`). -/
theorem sylvester_hadamard : (p : ℕ) →
    sylvester p * (sylvester p)ᵀ = (2 ^ p : ℤ) • (1 : Matrix (Idx p) (Idx p) ℤ)
  | 0 => by
      ext x y
      cases x; cases y
      rfl
  | p + 1 => by
      have ih := sylvester_hadamard p
      have h : (H2 ⊗ₖ sylvester p) * (H2 ⊗ₖ sylvester p)ᵀ
          = (2 ^ (p + 1) : ℤ) • (1 : Matrix (Bool × Idx p) (Bool × Idx p) ℤ) := by
        rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, ih, H2_mul,
          Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul,
          pow_succ, mul_comm]
      exact h

lemma sylvester_sq : (p : ℕ) → ∀ x y : Idx p, sylvester p x y = 1 ∨ sylvester p x y = -1
  | 0, _, _ => Or.inl rfl
  | p + 1, (a, x), (b, y) => by
      rw [sylvester_succ]
      rcases sylvester_sq p x y with h | h <;> rw [h] <;> cases a <;> cases b <;> simp

/-- The statement of Lemma 3.1 for a given `p`. -/
def Lemma31 (p : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ p - 1 → ∀ A : Finset (Idx p), A.card = 2 ^ k →
    ∃ y, ∑ x ∈ A, sylvester p x y = 0

/-! ### A kernel-friendly Walsh transform -/

def walsh : (p : ℕ) → (Idx p → ℤ) → Idx p → ℤ
  | 0, f, u => f u
  | p + 1, f, (b, y) =>
      walsh p (fun x => if b then f (false, x) - f (true, x) else f (false, x) + f (true, x)) y

lemma walsh_eq : (p : ℕ) → ∀ (f : Idx p → ℤ) (y : Idx p), ∑ x, f x * sylvester p x y = walsh p f y
  | 0, f, u => by
      cases u
      change ∑ x : Unit, f x * 1 = f ()
      simp only [mul_one]
      exact Fintype.sum_unique (fun x : Unit => f x)
  | p + 1, f, (b, y) => by
      have h : ∑ x : Bool × Idx p, f x * sylvester (p + 1) x (b, y)
          = walsh (p + 1) f (b, y) := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, walsh, ← walsh_eq p, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [sylvester_succ, sylvester_succ]
        cases b <;> simp <;> ring
      exact h

def allIdx : (p : ℕ) → (Idx p → Bool) → Bool
  | 0, f => f ()
  | p + 1, f => allIdx p (fun x => f (false, x)) && allIdx p (fun x => f (true, x))

lemma allIdx_spec : (p : ℕ) → ∀ f : Idx p → Bool, allIdx p f = true → ∀ x, f x = true
  | 0, _, h, () => h
  | p + 1, f, h, (b, x) => by
      rw [allIdx, Bool.and_eq_true] at h
      cases b
      · exact allIdx_spec p _ h.1 x
      · exact allIdx_spec p _ h.2 x

/-- The integer whose binary digits are the entries of the index. -/
def enc : (p : ℕ) → Idx p → ℕ
  | 0, _ => 0
  | p + 1, (b, x) => 2 * enc p x + (if b then 1 else 0)

/-- 64 of the 128 rows, as a bit mask. -/
def mask : ℕ := 60348428008014829699448559913226086159

/-- Indicator of the chosen rows. -/
def ind (x : Idx 7) : ℤ := if mask.testBit (enc 7 x) then 1 else 0

/-- The chosen 64 rows of the Sylvester matrix of order 128. -/
def rows : Finset (Idx 7) := univ.filter fun x => mask.testBit (enc 7 x) = true

lemma sum_rows (y : Idx 7) : ∑ x ∈ rows, sylvester 7 x y = walsh 7 ind y := by
  rw [← walsh_eq, rows, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : mask.testBit (enc 7 x) = true <;> simp [ind, h]

lemma card_rows : rows.card = 64 := by decide +kernel

lemma walsh_check : allIdx 7 (fun y => decide (walsh 7 ind y ≠ 0) &&
    (decide (enc 7 y = 0) || decide (walsh 7 ind y ≠ 64))) = true := by decide +kernel

/-- No column of these 64 rows has sum zero. -/
theorem sum_rows_ne_zero (y : Idx 7) : ∑ x ∈ rows, sylvester 7 x y ≠ 0 := by
  have h := allIdx_spec 7 _ walsh_check y
  rw [Bool.and_eq_true] at h
  rw [sum_rows]
  exact of_decide_eq_true h.1

/-- A set of 64 rows with no vanishing column sum, in the Sylvester matrix of order `2^p`. -/
def Bad (p : ℕ) : Prop :=
  ∃ A : Finset (Idx p), A.card = 64 ∧ ∀ y, ∑ x ∈ A, sylvester p x y ≠ 0

lemma bad_seven : Bad 7 := ⟨rows, card_rows, sum_rows_ne_zero⟩

lemma bad_succ {p : ℕ} (h : Bad p) : Bad (p + 1) := by
  obtain ⟨A, hA, hy⟩ := h
  let e : Idx p ↪ Idx (p + 1) := ⟨fun x => (false, x), fun x y h => (Prod.ext_iff.1 h).2⟩
  refine ⟨A.map e, by rw [card_map, hA], ?_⟩
  rintro ⟨b, y⟩ h0
  rw [sum_map] at h0
  apply hy y
  rw [← h0]
  refine sum_congr rfl fun x _ => ?_
  change _ = sylvester (p + 1) (false, x) (b, y)
  rw [sylvester_succ]
  simp

lemma bad_of_le {p : ℕ} (hp : 7 ≤ p) : Bad p := by
  induction p, hp using Nat.le_induction with
  | base => exact bad_seven
  | succ n _ ih => exact bad_succ ih

/-- **Main theorem.** Lemma 3.1 of arXiv:1311.2427 fails for every `p ≥ 7` (already for `k = 6`). -/
theorem not_lemma31 (p : ℕ) (hp : 7 ≤ p) : ¬ Lemma31 p := by
  intro h
  obtain ⟨A, hA, hy⟩ := bad_of_le hp
  obtain ⟨y, h0⟩ := h 6 (by norm_num) (by omega) A (by rw [hA]; norm_num)
  exact hy y h0

/-- Section 4, item (2): "Study if for each `p > 4` Lemma 3.1 is true." It is not. -/
theorem answer : ¬ ∀ p, 4 < p → Lemma31 p := fun h => not_lemma31 7 le_rfl (h 7 (by norm_num))

/-- The conclusion of Proposition 4.1 fails for `p = 7`: take the 64 chosen vectors as the columns
of a `7 × 64` generator matrix (they are distinct). No word of the code has weight `32 = 2^(p-2)`.
The word of the message `y` has a one at the column `x` iff `sylvester 7 x y = -1`. -/
theorem no_codeword_of_weight_32 (y : Idx 7) :
    (rows.filter fun x => sylvester 7 x y = -1).card ≠ 32 := by
  intro h
  apply sum_rows_ne_zero y
  have h1 : ∀ x ∈ rows, sylvester 7 x y = 1 - 2 * (if sylvester 7 x y = -1 then 1 else 0) := by
    intro x _
    rcases sylvester_sq 7 x y with h | h <;> rw [h] <;> norm_num
  rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, sum_boole, h, sum_const, card_rows]
  norm_num

/-- ... and the seven rows of that generator matrix are independent: only the zero message (the index
with `enc = 0`) gives the zero word, so the code really has dimension 7. -/
theorem generator_rank (y : Idx 7) (hy : enc 7 y ≠ 0) : ∃ x ∈ rows, sylvester 7 x y = -1 := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ x ∈ rows, sylvester 7 x y = 64 := by
    rw [sum_congr rfl fun x hx => (sylvester_sq 7 x y).resolve_right (hcon x hx), sum_const,
      card_rows]
    norm_num
  have h := allIdx_spec 7 _ walsh_check y
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h.2 with h2 | h2
  · exact hy h2
  · rw [sum_rows] at h1
    exact (of_decide_eq_true h2) h1

end SylvesterRows

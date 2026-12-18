import Mathlib

/-!
# An integer completely positive matrix without a rational cp-factorization

Berman, Dür and Shaked-Monderer, *Open problems in the theory of completely positive and copositive
matrices*, Electron. J. Linear Algebra 29 (2015) 46-58, Section 4.1 (p. 52), ask:

> Given a matrix `A ∈ CP_n` all of whose entries are integral, does `A` always have a rational
> cp-factorization?  By a rational cp-factorization of `A ∈ CP_n`, we mean a representation of the
> form `A = ∑ αᵢ bᵢ bᵢᵀ`, where `αᵢ ∈ ℚ`, `bᵢ ∈ ℚⁿ` for all `i`.

(As in every cp-factorization, `αᵢ ≥ 0` and `bᵢ ≥ 0`.)  The answer is **no** (`answer_is_no`): the 8 × 8
integer matrix `A` below has an explicit nonnegative real factorization with entries built from `√2`
(`isCP_A`), and no rational one (`not_hasRationalCPFactorization_A`).  Padding with zeros gives an
example of every order `n ≥ 8` (`counterexample_of_order`).

Prior art: every rational matrix in the *interior* of `CP_n` has a rational cp-factorization (Dutour
Sikirić, Schürmann, Vallentin, arXiv:1701.03148, 2017); the boundary case is listed as open there and in
arXiv:1807.01382 and arXiv:2303.17310.  `A` lies on the boundary of `CP_8`.

Idea.  `A = H Q Hᵀ` with `Q` of order 4, so every `b` in a cp-factorization equals `H x` with `x` in the
polyhedral cone `K = {x : H x ≥ 0}`.  The quadratic form `F` (with coefficients in `ℚ(√2)`) is
nonnegative on `K` and orthogonal to `A`, hence it vanishes at each `x` that is used.  The zeros of `F`
in `K` are three irrational rays, with `q/p = √2, 3 + 2√2, 6 - 4√2`, and the face `p = q = 0`.  A
rational factorization may only use the latter, which forces `A₀₀ = 0`, a contradiction.
The arithmetic engine is the system `S T ≥ 8`, `(3 - S)(3 + T) ≥ 1`, `(3 + S)(3 - T) ≥ 1`, `S > 0`,
whose only real solution is `S = T = 2√2`.
-/

namespace IntegerCPNoRationalFactorization

open Finset

/-- Completely positive: `M = B Bᵀ` for some entrywise nonnegative real `B`. -/
def IsCP {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ (m : ℕ) (B : Matrix (Fin n) (Fin m) ℝ), (∀ i j, 0 ≤ B i j) ∧
    M.map (Int.cast : ℤ → ℝ) = B * B.transpose

/-- Rational cp-factorization: `M = ∑ αₖ bₖ bₖᵀ` with nonnegative rational `αₖ` and `bₖ`. -/
def HasRationalCPFactorization {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ (m : ℕ) (α : Fin m → ℚ) (b : Fin m → Fin n → ℚ), (∀ k, 0 ≤ α k) ∧ (∀ k i, 0 ≤ b k i) ∧
    M.map (Int.cast : ℤ → ℚ) = ∑ k, α k • Matrix.vecMulVec (b k) (b k)

/-- The counterexample. -/
def A : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 9,  8, 12,   6,  35,  45,  14,  26;
      8, 18,  6,  24,  14,  26,  70,  90;
     12,  6, 39,  30,  99,  81,  60,  30;
      6, 24, 30,  79,  58,  27, 203, 167;
     35, 14, 99,  58, 260, 230, 104,  46;
     45, 26, 81,  27, 230, 255,  41,  59;
     14, 70, 60, 203, 104,  41, 537, 473;
     26, 90, 30, 167,  46,  59, 473, 517]

/-! ### The form `F` and its positivity on the cone `K` -/

/-- The copositive form, as a function of the first four coordinates (`w` is `√2`). -/
def F (w p q r s : ℝ) : ℝ :=
  48 * w * p ^ 2 - 96 * p * q + 24 * w * q ^ 2 + ((18 - 36 * w) * p + 28 * q) * r
    + (28 * p + (9 - 18 * w) * q) * s

theorem key {w p q r s : ℝ} (hw : w ^ 2 = 2) (hw0 : 0 < w) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : 0 ≤ s)
    (h5 : 0 ≤ -5 * p + 4 * q + 5 * r - 2 * s) (h6 : 0 ≤ -5 * p + 6 * q + 5 * r - 3 * s)
    (h7 : 0 ≤ 8 * p - 5 * q - 4 * r + 5 * s) (h8 : 0 ≤ 12 * p - 5 * q - 6 * r + 5 * s) :
    0 ≤ F w p q r s ∧ (F w p q r s = 0 →
      w * p - q = 0 ∨ (1 + w) * p - (w - 1) * q = 0 ∨ (2 - w) * p - (2 + w) / 2 * q = 0) := by
  have hl : (14142 : ℝ) / 10000 < w := by nlinarith
  have hu : w < (14143 : ℝ) / 10000 := by nlinarith
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (18 - 36 * w) * p + 28 * q := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 28 * p + (9 - 18 * w) * q := ⟨_, rfl⟩
  have e1 : F w p q r s = 24 * w * (w * p - q) ^ 2 + V * r + W * s := by
    rw [F, hV, hW]; linear_combination (-24 * w * p ^ 2 + 48 * p * q) * hw
  rcases le_or_gt 0 V with hV0 | hV0
  · rcases le_or_gt 0 W with hW0 | hW0
    · -- both slopes nonnegative
      have a1 := mul_nonneg hV0 hr
      have a2 := mul_nonneg hW0 hs
      have a3 : 0 ≤ 24 * w * (w * p - q) ^ 2 := by positivity
      refine ⟨by rw [e1]; linarith, fun h0 => Or.inl ?_⟩
      rw [e1] at h0
      have a4 : 24 * w * (w * p - q) ^ 2 = 0 := by linarith
      have a5 : (w * p - q) ^ 2 = 0 := (mul_eq_zero.1 a4).resolve_left (by positivity)
      exact (pow_eq_zero_iff two_ne_zero).1 a5
    · -- `W < 0`: the second irrational ray
      have e2 : F w p q r s
          = 6 * ((1 + w) * p - (w - 1) * q) ^ 2 + (V * (r - p) + W * (s - 2 * q)) := by
        rw [F, hV, hW]; linear_combination (-6 * p ^ 2 + 12 * p * q - 6 * q ^ 2) * hw
      rcases le_or_gt 0 (-5 * W - 2 * V) with hc | hc
      · have b1 : 0 ≤ 3 * V + 5 * W := by
          have h : 3 * V + 5 * W = (194 - 108 * w) * p + (129 - 90 * w) * q := by
            rw [hV, hW]; ring
          have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 194 - 108 * w) hp
          have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 129 - 90 * w) hq
          rw [h]; linarith
        have e3 : 5 * (V * (r - p) + W * (s - 2 * q)) =
            (3 * V + 5 * W) * (-5 * p + 4 * q + 5 * r - 2 * s)
              + (-5 * W - 2 * V) * (-5 * p + 6 * q + 5 * r - 3 * s) := by ring
        have b2 := mul_nonneg b1 h5
        have b3 := mul_nonneg hc h6
        have b4 := sq_nonneg ((1 + w) * p - (w - 1) * q)
        refine ⟨by rw [e2]; linarith, fun h0 => Or.inr (Or.inl ?_)⟩
        rw [e2] at h0
        have b5 : ((1 + w) * p - (w - 1) * q) ^ 2 = 0 := by linarith
        exact (pow_eq_zero_iff two_ne_zero).1 b5
      · have hpos : 0 < F w p q r s := by
          have c1 : 0 ≤ (-W) * (-5 * p + 4 * q + 5 * r - 2 * s) := mul_nonneg (by linarith) h5
          have c2 : 0 ≤ (5 * W + 2 * V) * r := mul_nonneg (by linarith) hr
          have c3 : 2 * F w p q r s = ((96 * w - 140) * p ^ 2 + (90 * w - 125) * (p * q)
              + (36 - 24 * w) * q ^ 2) + (5 * W + 2 * V) * r
              + (-W) * (-5 * p + 4 * q + 5 * r - 2 * s) := by
            rw [F, hV, hW]; ring
          have hq0 : 0 < q := by
            rcases hq.lt_or_eq with h | h
            · exact h
            · exfalso; rw [hW, ← h] at hW0; linarith
          have c4 : 28 * p < (165 / 10) * q := by
            have h := mul_nonneg (by linarith : (0 : ℝ) ≤ 14143 / 10000 - w) hq
            rw [hW] at hW0; linarith
          have c5 : 0 ≤ p * ((165 / 10) * q - 28 * p) := mul_nonneg hp (by linarith)
          have c6 : 0 ≤ q * ((165 / 10) * q - 28 * p) := mul_nonneg hq (by linarith)
          have c7 : 0 < q ^ 2 := by positivity
          have c8 := mul_nonneg (by linarith : (0 : ℝ) ≤ w - 14142 / 10000) (sq_nonneg p)
          have c9 := mul_nonneg (by linarith : (0 : ℝ) ≤ w - 14142 / 10000) (mul_nonneg hp hq)
          have c10 := mul_nonneg (by linarith : (0 : ℝ) ≤ 14143 / 10000 - w) (sq_nonneg q)
          nlinarith
        exact ⟨hpos.le, fun h0 => absurd h0 hpos.ne'⟩
  · -- `V < 0`: the third irrational ray
    have hp0 : 0 < p := by
      rcases hp.lt_or_eq with h | h
      · exact h
      · exfalso; rw [hV, ← h] at hV0; linarith
    have d4 : 28 * q < 33 * p := by
      have h := mul_nonneg (by linarith : (0 : ℝ) ≤ 14143 / 10000 - w) hp
      rw [hV] at hV0; linarith
    have e2 : F w p q r s
        = 6 * ((2 - w) * p - (2 + w) / 2 * q) ^ 2 + (V * (r - 2 * p) + W * (s - q)) := by
      rw [F, hV, hW]; linear_combination (-6 * p ^ 2 - 6 * p * q - 3 / 2 * q ^ 2) * hw
    rcases le_or_gt 0 (-5 * V - 4 * W) with hc | hc
    · have b1 : 0 ≤ 6 * W + 5 * V := by
        have h : 6 * W + 5 * V = (258 - 180 * w) * p + (194 - 108 * w) * q := by
          rw [hV, hW]; ring
        have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 258 - 180 * w) hp
        have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 194 - 108 * w) hq
        rw [h]; linarith
      have e3 : 10 * (V * (r - 2 * p) + W * (s - q)) =
          (6 * W + 5 * V) * (8 * p - 5 * q - 4 * r + 5 * s)
            + (-5 * V - 4 * W) * (12 * p - 5 * q - 6 * r + 5 * s) := by ring
      have b2 := mul_nonneg b1 h7
      have b3 := mul_nonneg hc h8
      have b4 := sq_nonneg ((2 - w) * p - (2 + w) / 2 * q)
      refine ⟨by rw [e2]; linarith, fun h0 => Or.inr (Or.inr ?_)⟩
      rw [e2] at h0
      have b5 : ((2 - w) * p - (2 + w) / 2 * q) ^ 2 = 0 := by linarith
      exact (pow_eq_zero_iff two_ne_zero).1 b5
    · have hpos : 0 < F w p q r s := by
        have c1 : 0 ≤ (-V) * (8 * p - 5 * q - 4 * r + 5 * s) := mul_nonneg (by linarith) h7
        have c2 : 0 ≤ (5 * V + 4 * W) * s := mul_nonneg (by linarith) hs
        have c3 : 4 * F w p q r s = ((144 - 96 * w) * p ^ 2 + (180 * w - 250) * (p * q)
            + (96 * w - 140) * q ^ 2) + (5 * V + 4 * W) * s
            + (-V) * (8 * p - 5 * q - 4 * r + 5 * s) := by
          rw [F, hV, hW]; ring
        have c5 : 0 ≤ q * (33 * p - 28 * q) := mul_nonneg hq (by linarith)
        have c6 : 0 ≤ p * (33 * p - 28 * q) := mul_nonneg hp (by linarith)
        have c7 : 0 < p ^ 2 := by positivity
        have c8 := mul_nonneg (by linarith : (0 : ℝ) ≤ w - 14142 / 10000) (sq_nonneg q)
        have c9 := mul_nonneg (by linarith : (0 : ℝ) ≤ w - 14142 / 10000) (mul_nonneg hp hq)
        have c10 := mul_nonneg (by linarith : (0 : ℝ) ≤ 14143 / 10000 - w) (sq_nonneg p)
        nlinarith
      exact ⟨hpos.le, fun h0 => absurd h0 hpos.ne'⟩

/-- A linear relation over `ℚ` between `1` and `√2` is trivial. -/
theorem rat_rel {x y : ℚ} (h : √2 * (x : ℝ) = (y : ℝ)) : x = 0 := by
  by_contra hx
  refine irrational_sqrt_two ⟨y / x, ?_⟩
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  push_cast
  rw [div_eq_iff hx', ← h]

/-- At a rational point of `K`, the form is nonnegative, and it vanishes only if `p = 0`. -/
theorem key_rat (p q r s : ℚ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h5 : 0 ≤ -5 * p + 4 * q + 5 * r - 2 * s) (h6 : 0 ≤ -5 * p + 6 * q + 5 * r - 3 * s)
    (h7 : 0 ≤ 8 * p - 5 * q - 4 * r + 5 * s) (h8 : 0 ≤ 12 * p - 5 * q - 6 * r + 5 * s) :
    0 ≤ F (√2) p q r s ∧ (F (√2) p q r s = 0 → p = 0) := by
  obtain ⟨h0, hz⟩ := key (w := √2) (p := p) (q := q) (r := r) (s := s)
    (Real.sq_sqrt (by norm_num)) (by positivity) (by exact_mod_cast hp) (by exact_mod_cast hq)
    (by exact_mod_cast hr) (by exact_mod_cast hs) (by exact_mod_cast h5) (by exact_mod_cast h6)
    (by exact_mod_cast h7) (by exact_mod_cast h8)
  refine ⟨h0, fun hF => ?_⟩
  rcases hz hF with h | h | h
  · exact rat_rel (x := p) (y := q) (by linarith)
  · have h1 : p - q = 0 := rat_rel (x := p - q) (y := -(p + q)) (by push_cast; linarith)
    have h2 : (p : ℝ) = q := by exact_mod_cast sub_eq_zero.1 h1
    have h3 : (p : ℝ) = 0 := by rw [← h2] at h; linarith
    exact_mod_cast h3
  · have h1 : 2 * p + q = 0 := rat_rel (x := 2 * p + q) (y := 4 * p - 2 * q) (by push_cast; linarith)
    linarith

/-! ### No rational factorization -/

theorem not_hasRationalCPFactorization_A : ¬ HasRationalCPFactorization A := by
  rintro ⟨m, α, b, hα, hb, hA⟩
  have hS : ∀ i j, ∑ k, α k * (b k i * b k j) = (A i j : ℚ) := by
    intro i j
    have h := congrFun (congrFun hA i) j
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul] at h
    exact h.symm
  -- a kernel vector of `A` is orthogonal to every `b` that is used
  have hker : ∀ c : Fin 8 → ℚ, (∑ i, ∑ j, c i * c j * (A i j : ℚ)) = 0 →
      ∀ k, α k ≠ 0 → ∑ i, c i * b k i = 0 := by
    intro c hc k hk
    have h1 : ∑ k, α k * (∑ i, c i * b k i) ^ 2 = 0 := by
      rw [← hc]
      have h0 : ∀ k, α k * (∑ i, c i * b k i) ^ 2
          = ∑ i, ∑ j, c i * c j * (α k * (b k i * b k j)) := by
        intro k
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      simp only [h0, ← hS, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    have h2 := (sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hα k) (sq_nonneg (∑ i, c i * b k i)))).1 h1 k (mem_univ k)
    exact (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 h2).resolve_left hk)
  have hb4 : ∀ k, α k ≠ 0 → b k 4 = -5 * b k 0 + 4 * b k 1 + 5 * b k 2 - 2 * b k 3 := by
    intro k hk
    have h := hker ![-5, 4, 5, -2, -1, 0, 0, 0]
      (by simp [Fin.sum_univ_eight, A]; norm_num) k hk
    simp [Fin.sum_univ_eight] at h
    linarith
  have hb5 : ∀ k, α k ≠ 0 → b k 5 = -5 * b k 0 + 6 * b k 1 + 5 * b k 2 - 3 * b k 3 := by
    intro k hk
    have h := hker ![-5, 6, 5, -3, 0, -1, 0, 0]
      (by simp [Fin.sum_univ_eight, A]; norm_num) k hk
    simp [Fin.sum_univ_eight] at h
    linarith
  have hb6 : ∀ k, α k ≠ 0 → b k 6 = 8 * b k 0 - 5 * b k 1 - 4 * b k 2 + 5 * b k 3 := by
    intro k hk
    have h := hker ![8, -5, -4, 5, 0, 0, -1, 0]
      (by simp [Fin.sum_univ_eight, A]; norm_num) k hk
    simp [Fin.sum_univ_eight] at h
    linarith
  have hb7 : ∀ k, α k ≠ 0 → b k 7 = 12 * b k 0 - 5 * b k 1 - 6 * b k 2 + 5 * b k 3 := by
    intro k hk
    have h := hker ![12, -5, -6, 5, 0, 0, 0, -1]
      (by simp [Fin.sum_univ_eight, A]; norm_num) k hk
    simp [Fin.sum_univ_eight] at h
    linarith
  have hkey : ∀ k, α k ≠ 0 → 0 ≤ F (√2) (b k 0) (b k 1) (b k 2) (b k 3) ∧
      (F (√2) (b k 0) (b k 1) (b k 2) (b k 3) = 0 → b k 0 = 0) := fun k hk =>
    key_rat _ _ _ _ (hb k 0) (hb k 1) (hb k 2) (hb k 3) (hb4 k hk ▸ hb k 4) (hb5 k hk ▸ hb k 5)
      (hb6 k hk ▸ hb k 6) (hb7 k hk ▸ hb k 7)
  have hSR : ∀ i j, ∑ k, (α k : ℝ) * ((b k i : ℝ) * (b k j : ℝ)) = (A i j : ℝ) := by
    intro i j
    have := congrArg (fun x : ℚ => (x : ℝ)) (hS i j)
    push_cast at this
    exact this
  have hsum : ∑ k, (α k : ℝ) * F (√2) (b k 0) (b k 1) (b k 2) (b k 3) = 0 := by
    have h : ∑ k, (α k : ℝ) * F (√2) (b k 0) (b k 1) (b k 2) (b k 3)
        = 48 * √2 * (A 0 0 : ℝ) - 96 * (A 0 1 : ℝ) + 24 * √2 * (A 1 1 : ℝ)
          + (18 - 36 * √2) * (A 0 2 : ℝ) + 28 * (A 1 2 : ℝ) + 28 * (A 0 3 : ℝ)
          + (9 - 18 * √2) * (A 1 3 : ℝ) := by
      simp only [← hSR, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [F]; ring
    rw [h]
    simp [A]
    ring
  have hzero : ∀ k, (α k : ℝ) * F (√2) (b k 0) (b k 1) (b k 2) (b k 3) = 0 := by
    intro k
    refine (sum_eq_zero_iff_of_nonneg (fun k _ => ?_)).1 hsum k (mem_univ k)
    by_cases hk : α k = 0
    · simp [hk]
    · exact mul_nonneg (by exact_mod_cast hα k) (hkey k hk).1
  have hfin : ∀ k, α k * (b k 0 * b k 0) = 0 := by
    intro k
    by_cases hk : α k = 0
    · simp [hk]
    · have h := (mul_eq_zero.1 (hzero k)).resolve_left (by exact_mod_cast hk)
      rw [(hkey k hk).2 h]; ring
  have h9 := hS 0 0
  rw [sum_congr rfl fun k _ => hfin k] at h9
  simp [A] at h9

/-! ### The real factorization -/

/-- `A = H Q Hᵀ`. -/
def H : Matrix (Fin 8) (Fin 4) ℤ :=
  !![ 1,  0,  0,  0;
      0,  1,  0,  0;
      0,  0,  1,  0;
      0,  0,  0,  1;
     -5,  4,  5, -2;
     -5,  6,  5, -3;
      8, -5, -4,  5;
     12, -5, -6,  5]

/-- The compressed matrix. -/
def Q : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 9,  8, 12,  6;
      8, 18,  6, 24;
     12,  6, 39, 30;
      6, 24, 30, 79]

theorem A_eq : A = H * Q * H.transpose := by decide

/-- The vectors `x` used in the factorization (columns), with `w = √2`. -/
def X (w : ℝ) : Matrix (Fin 4) (Fin 6) ℝ :=
  !![1, 1,         1,         0, 0, 0;
     w, 3 + 2 * w, 6 - 4 * w, 0, 0, 0;
     0, 1,         2,         2, 3, 4;
     0, 6 + 4 * w, 6 - 4 * w, 3, 4, 5]

/-- The weights of the factorization, with `w = √2`. -/
def wt (w : ℝ) : Fin 6 → ℝ :=
  ![2 * w, 6 - 4 * w, 3 + 2 * w, 127 - 88 * w, 124 * w - 175, 68 - 48 * w]

theorem Q_eq {w : ℝ} (hw : w ^ 2 = 2) :
    Q.map (Int.cast : ℤ → ℝ) = X w * Matrix.diagonal (wt w) * (X w).transpose := by
  have hw3 : w ^ 3 = 2 * w := by rw [pow_succ, hw]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp [Q, X, wt] <;> ring_nf <;> simp only [hw, hw3] <;> ring

theorem HX_nonneg {w : ℝ} (hl : (14142 : ℝ) / 10000 < w) (hu : w < (14143 : ℝ) / 10000)
    (i : Fin 8) (j : Fin 6) : 0 ≤ (H.map (Int.cast : ℤ → ℝ) * X w) i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [H, X] <;> linarith

theorem isCP_A : IsCP A := by
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 < w ∧ w ^ 2 = 2 :=
    ⟨√2, by positivity, Real.sq_sqrt (by norm_num)⟩
  have hl : (14142 : ℝ) / 10000 < w := by nlinarith
  have hu : w < (14143 : ℝ) / 10000 := by nlinarith
  have hwt : ∀ k, 0 ≤ wt w k := by
    intro k
    fin_cases k <;> simp [wt] <;> nlinarith
  refine ⟨6, H.map (Int.cast : ℤ → ℝ) * X w * Matrix.diagonal fun k => √(wt w k),
    fun i j => ?_, ?_⟩
  · rw [Matrix.mul_diagonal]
    exact mul_nonneg (HX_nonneg hl hu i j) (Real.sqrt_nonneg _)
  · have hD : Matrix.diagonal (fun k => √(wt w k)) * (Matrix.diagonal fun k => √(wt w k)).transpose
        = Matrix.diagonal (wt w) := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      exact congrArg _ (funext fun k => Real.mul_self_sqrt (hwt k))
    have hcast : A.map (Int.cast : ℤ → ℝ) = H.map (Int.cast : ℤ → ℝ) * Q.map (Int.cast : ℤ → ℝ)
        * (H.map (Int.cast : ℤ → ℝ)).transpose := by
      have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => M.map (Int.castRingHom ℝ)) A_eq
      simp only [Matrix.map_mul, Matrix.transpose_map] at h
      exact h
    rw [hcast, Q_eq hw, ← hD]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-! ### Every order `n ≥ 8`, and the answer -/

/-- `A` padded with zeros to order `n`. -/
def pad (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
  if h : i.1 < 8 ∧ j.1 < 8 then A ⟨i.1, h.1⟩ ⟨j.1, h.2⟩ else 0

theorem isCP_pad (n : ℕ) : IsCP (pad n) := by
  obtain ⟨m, B, hB, hA⟩ := isCP_A
  refine ⟨m, Matrix.of fun i k => if h : i.1 < 8 then B ⟨i.1, h⟩ k else 0, fun i k => ?_, ?_⟩
  · rw [Matrix.of_apply]
    split_ifs with h
    · exact hB _ _
    · exact le_rfl
  · ext i j
    rw [Matrix.mul_apply, Matrix.map_apply, pad, Matrix.of_apply]
    by_cases hi : i.1 < 8
    · by_cases hj : j.1 < 8
      · have h := congrFun (congrFun hA ⟨i.1, hi⟩) ⟨j.1, hj⟩
        rw [Matrix.mul_apply, Matrix.map_apply] at h
        simp only [hi, hj, and_self, dite_true, Matrix.transpose_apply, Matrix.of_apply]
        rw [h]
        rfl
      · simp [hi, hj, Matrix.transpose_apply]
    · simp [hi, Matrix.transpose_apply]

theorem not_hasRationalCPFactorization_pad {n : ℕ} (hn : 8 ≤ n) :
    ¬ HasRationalCPFactorization (pad n) := by
  rintro ⟨m, α, b, hα, hb, hM⟩
  refine not_hasRationalCPFactorization_A
    ⟨m, α, fun k i => b k (Fin.castLE hn i), hα, fun k i => hb k _, ?_⟩
  ext i j
  have h := congrFun (congrFun hM (Fin.castLE hn i)) (Fin.castLE hn j)
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, pad, Matrix.of_apply, Fin.val_castLE, Fin.is_lt, and_self, dite_true, Fin.eta] at h ⊢
  exact h

/-- For every `n ≥ 8` there is an integer completely positive matrix of order `n` without a rational
cp-factorization. -/
theorem counterexample_of_order {n : ℕ} (hn : 8 ≤ n) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, IsCP M ∧ ¬ HasRationalCPFactorization M :=
  ⟨pad n, isCP_pad n, not_hasRationalCPFactorization_pad hn⟩

/-- **The answer to the question of Berman, Dür and Shaked-Monderer is no.** -/
theorem answer_is_no :
    ¬ ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), IsCP M → HasRationalCPFactorization M :=
  fun h => not_hasRationalCPFactorization_A (h 8 A isCP_A)

end IntegerCPNoRationalFactorization

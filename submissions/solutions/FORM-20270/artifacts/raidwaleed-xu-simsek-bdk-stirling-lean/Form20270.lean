import Mathlib

/-!
# FORM-20270: Xu's answer to Simsek's open problem on the numbers B(d, k)

Lean 4 formalization of the published answer in
A. Xu, *On an open problem of Simsek concerning the computation of a family of special numbers*,
Appl. Anal. Discrete Math. 13 (2019), 61–72, doi:10.2298/AADM180804021X.
-/

open Finset

namespace Form20270

/-! ## Definitions -/

/-- Stirling numbers of the second kind `S(n, k)` (standard recurrence). -/
def stirling2 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1 : ℤ) * stirling2 n (k + 1) + stirling2 n k

/-- Signed Stirling numbers of the first kind `s(n, k)` (standard recurrence). -/
def stirling1 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => stirling1 n k - (n : ℤ) * stirling1 n (k + 1)

/-- The falling factorial `(x)ₙ = x (x - 1) ⋯ (x - n + 1)`. -/
def ff {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 1
  | n + 1 => ff x n * (x - n)

/-- `Y(d, k; λ) = Σ_{j=0}^{k} C(k, j) j^d λ^j`, i.e. `k! y₁(d, k; λ)` (paper, (2) and p. 65). -/
def Y {R : Type*} [CommRing R] (d k : ℕ) (l : R) : R :=
  ∑ j ∈ range (k + 1), (k.choose j : R) * (j : R) ^ d * l ^ j

/-- Simsek's numbers `B(d, k) = Y(d, k; 1) = Σ_{j=0}^{k} C(k, j) j^d` (paper, (3)). -/
def B (d k : ℕ) : ℤ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℤ) * (j : ℤ) ^ d

/-- Xu's coefficient of `k^i` in Theorem 1, eq. (20): `Σ_{j=i}^{d} s(j,i) S(d,j) λ^j (λ+1)^(d-j)`. -/
def coef {R : Type*} [CommRing R] (d i : ℕ) (l : R) : R :=
  ∑ j ∈ Icc i d, (stirling1 j i : R) * (stirling2 d j : R) * l ^ j * (l + 1) ^ (d - j)

/-- Xu's coefficient `x_{d-i}` of `k^i` in Corollary 1, eq. (22): `Σ_{j=i}^{d} s(j,i) S(d,j) 2^(d-j)`. -/
def xcoef (d i : ℕ) : ℤ :=
  ∑ j ∈ Icc i d, stirling1 j i * stirling2 d j * 2 ^ (d - j)

/-! ## Basic facts on Stirling numbers and falling factorials -/

theorem stirling1_succ_zero (n : ℕ) : stirling1 (n + 1) 0 = 0 := rfl

theorem stirling2_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → stirling2 n k = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    rw [stirling2, stirling2_eq_zero_of_lt (by omega : n < k + 1),
      stirling2_eq_zero_of_lt (by omega : n < k)]
    ring

theorem stirling1_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → stirling1 n k = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    rw [stirling1, stirling1_eq_zero_of_lt (by omega : n < k + 1),
      stirling1_eq_zero_of_lt (by omega : n < k)]
    ring

theorem stirling2_self : ∀ n : ℕ, stirling2 n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [stirling2, stirling2_self n, stirling2_eq_zero_of_lt (Nat.lt_succ_self n)]
    ring

theorem stirling1_self : ∀ n : ℕ, stirling1 n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [stirling1, stirling1_self n, stirling1_eq_zero_of_lt (Nat.lt_succ_self n)]
    ring

theorem stirling2_succ_zero_right (n : ℕ) : stirling2 (n + 1) 0 = 0 := rfl

theorem stirling1_zero_right_mul (n : ℕ) : (n : ℤ) * stirling1 n 0 = 0 := by
  cases n with
  | zero => simp
  | succ n => rw [stirling1_succ_zero, mul_zero]

theorem ff_zero {R : Type*} [CommRing R] (x : R) : ff x 0 = 1 := rfl

theorem ff_succ {R : Type*} [CommRing R] (x : R) (n : ℕ) : ff x (n + 1) = ff x n * (x - n) := rfl

/-- `(x + 1)_{m+1} = (x + 1) (x)_m`. -/
theorem ff_add_one_succ {R : Type*} [CommRing R] (x : R) : ∀ m : ℕ,
    ff (x + 1) (m + 1) = (x + 1) * ff x m
  | 0 => by simp [ff]
  | m + 1 => by
    rw [ff_succ, ff_add_one_succ x m, ff_succ]
    push_cast
    ring

theorem ff_zero_succ {R : Type*} [CommRing R] (m : ℕ) : ff (0 : R) (m + 1) = 0 := by
  induction m with
  | zero => simp [ff]
  | succ m ih => rw [ff_succ, ih, zero_mul]

/-- `x (x)_k = (x)_{k+1} + k (x)_k`. -/
theorem mul_ff {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    x * ff x k = ff x (k + 1) + (k : R) * ff x k := by
  rw [ff_succ]; ring

/-- Paper, eq. (13): `x^n = Σ_{k=0}^{n} S(n,k) (x)_k`. -/
theorem pow_eq_sum_stirling2 {R : Type*} [CommRing R] (x : R) : ∀ n : ℕ,
    x ^ n = ∑ k ∈ range (n + 1), (stirling2 n k : R) * ff x k
  | 0 => by simp [stirling2, ff]
  | n + 1 => by
    have ih := pow_eq_sum_stirling2 x n
    -- left side
    have hL : x ^ (n + 1) = ∑ k ∈ range (n + 1), (stirling2 n k : R) * ff x (k + 1)
        + ∑ k ∈ range (n + 1), (stirling2 n k : R) * ((k : R) * ff x k) := by
      rw [pow_succ, ih, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl (fun k _ => ?_)
      rw [mul_assoc, mul_comm (ff x k) x, mul_ff]; ring
    -- shift the second sum
    have hS : ∑ k ∈ range (n + 1), (stirling2 n k : R) * ((k : R) * ff x k)
        = ∑ k ∈ range (n + 1), ((k : R) + 1) * (stirling2 n (k + 1) : R) * ff x (k + 1) := by
      rw [sum_range_succ', sum_range_succ]
      rw [stirling2_eq_zero_of_lt (Nat.lt_succ_self n)]
      push_cast
      simp only [mul_zero, zero_mul, add_zero]
      refine sum_congr rfl (fun k _ => ?_)
      ring
    rw [hL, hS, sum_range_succ' (fun k => (stirling2 (n + 1) k : R) * ff x k)]
    rw [stirling2_succ_zero_right, Int.cast_zero, zero_mul, add_zero, ← sum_add_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    rw [stirling2]
    push_cast
    ring

/-- Paper, eq. (12): `(x)_n = Σ_{k=0}^{n} s(n,k) x^k`. -/
theorem ff_eq_sum_stirling1 {R : Type*} [CommRing R] (x : R) : ∀ n : ℕ,
    ff x n = ∑ k ∈ range (n + 1), (stirling1 n k : R) * x ^ k
  | 0 => by simp [stirling1, ff]
  | n + 1 => by
    have ih := ff_eq_sum_stirling1 x n
    rw [ff_succ, ih, sum_range_succ' (fun k => (stirling1 (n + 1) k : R) * x ^ k)]
    rw [stirling1_succ_zero, Int.cast_zero, zero_mul, add_zero]
    simp only [stirling1, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, sum_sub_distrib]
    have h1 : ∑ k ∈ range (n + 1), (stirling1 n k : R) * x ^ k * x
        = ∑ k ∈ range (n + 1), (stirling1 n k : R) * x ^ (k + 1) := by
      refine sum_congr rfl (fun k _ => ?_); rw [pow_succ]; ring
    have h2 : ∑ k ∈ range (n + 1), (stirling1 n k : R) * x ^ k * (n : R)
        = ∑ k ∈ range (n + 1), (n : R) * (stirling1 n (k + 1) : R) * x ^ (k + 1) := by
      rw [sum_range_succ', sum_range_succ (fun k => (n : R) * (stirling1 n (k + 1) : R) * x ^ (k + 1)),
        stirling1_eq_zero_of_lt (Nat.lt_succ_self n)]
      have h0 : (stirling1 n 0 : R) * x ^ 0 * (n : R) = 0 := by
        have := congrArg (fun z : ℤ => (z : R)) (stirling1_zero_right_mul n)
        simp only [Int.cast_mul, Int.cast_natCast, Int.cast_zero] at this
        rw [pow_zero, mul_one, mul_comm, this]
      rw [h0, Int.cast_zero, mul_zero, zero_mul, add_zero, add_zero]
      refine sum_congr rfl (fun k _ => ?_); ring
    rw [mul_sub, sum_mul, sum_mul, h1, h2]

/-! ## The key binomial identity -/

/-- `(λ+1)^m Σ_{j=0}^{k} C(k,j) (j)_m λ^j = (k)_m λ^m (λ+1)^k`. -/
theorem key {R : Type*} [CommRing R] (l : R) : ∀ k m : ℕ,
    (l + 1) ^ m * ∑ j ∈ range (k + 1), (k.choose j : R) * ff (j : R) m * l ^ j
      = ff (k : R) m * l ^ m * (l + 1) ^ k
  | 0, 0 => by simp [ff]
  | 0, m + 1 => by simp [ff_zero_succ]
  | k + 1, 0 => by
    simp only [ff_zero, mul_one, pow_zero, one_mul]
    rw [add_pow]
    refine sum_congr rfl (fun j _ => ?_)
    rw [one_pow, mul_one, mul_comm]
  | k + 1, m + 1 => by
    have ih := key l k m
    rw [sum_range_succ']
    have hz : ((k + 1).choose 0 : R) * ff ((0 : ℕ) : R) (m + 1) * l ^ 0 = 0 := by
      rw [Nat.cast_zero, ff_zero_succ, mul_zero, zero_mul]
    rw [hz, add_zero]
    have hterm : ∀ j ∈ range (k + 1),
        (((k + 1).choose (j + 1) : ℕ) : R) * ff ((j + 1 : ℕ) : R) (m + 1) * l ^ (j + 1)
          = ((k : R) + 1) * l * ((k.choose j : R) * ff (j : R) m * l ^ j) := by
      intro j _
      have hc : ((k + 1) * k.choose j : ℕ) = (k + 1).choose (j + 1) * (j + 1) :=
        Nat.add_one_mul_choose_eq k j
      have hc' : ((k : R) + 1) * (k.choose j : R) = ((k + 1).choose (j + 1) : R) * ((j : R) + 1) := by
        have h := congrArg (fun n : ℕ => (n : R)) hc
        push_cast at h
        linear_combination h
      rw [Nat.cast_succ, ff_add_one_succ]
      calc ((k + 1).choose (j + 1) : R) * (((j : R) + 1) * ff (j : R) m) * l ^ (j + 1)
          = (((k + 1).choose (j + 1) : R) * ((j : R) + 1)) * ff (j : R) m * l ^ (j + 1) := by ring
        _ = (((k : R) + 1) * (k.choose j : R)) * ff (j : R) m * l ^ (j + 1) := by rw [hc']
        _ = ((k : R) + 1) * l * ((k.choose j : R) * ff (j : R) m * l ^ j) := by ring
    rw [sum_congr rfl hterm, ← mul_sum]
    rw [show ((k + 1 : ℕ) : R) = (k : R) + 1 by push_cast; ring, ff_add_one_succ]
    calc (l + 1) ^ (m + 1) * (((k : R) + 1) * l *
          ∑ j ∈ range (k + 1), (k.choose j : R) * ff (j : R) m * l ^ j)
        = ((k : R) + 1) * l * (l + 1) *
          ((l + 1) ^ m * ∑ j ∈ range (k + 1), (k.choose j : R) * ff (j : R) m * l ^ j) := by ring
      _ = ((k : R) + 1) * l * (l + 1) * (ff (k : R) m * l ^ m * (l + 1) ^ k) := by rw [ih]
      _ = ((k : R) + 1) * ff (k : R) m * l ^ (m + 1) * (l + 1) ^ (k + 1) := by ring

/-! ## Theorem 1 and Corollary 1 (answer to part (I)) -/

/-- `(λ+1)^d Y(d,k;λ) = (λ+1)^k Σ_{m=0}^{d} S(d,m) (λ+1)^(d-m) λ^m (k)_m`. -/
theorem Y_mul_eq_sum_ff {R : Type*} [CommRing R] (d k : ℕ) (l : R) :
    (l + 1) ^ d * Y d k l = (l + 1) ^ k *
      ∑ m ∈ range (d + 1), (stirling2 d m : R) * (l + 1) ^ (d - m) * l ^ m * ff (k : R) m := by
  have h1 : Y d k l = ∑ m ∈ range (d + 1), (stirling2 d m : R) *
      ∑ j ∈ range (k + 1), (k.choose j : R) * ff (j : R) m * l ^ j := by
    unfold Y
    have : ∀ j ∈ range (k + 1), (k.choose j : R) * (j : R) ^ d * l ^ j
        = ∑ m ∈ range (d + 1), (stirling2 d m : R) * ((k.choose j : R) * ff (j : R) m * l ^ j) := by
      intro j _
      rw [pow_eq_sum_stirling2 (j : R) d, mul_sum, sum_mul]
      refine sum_congr rfl (fun m _ => ?_); ring
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl (fun m _ => ?_)
    rw [mul_sum]
  rw [h1, mul_sum, mul_sum]
  refine sum_congr rfl (fun m hm => ?_)
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hp : (l + 1) ^ d = (l + 1) ^ (d - m) * (l + 1) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmd]
  rw [hp]
  calc (l + 1) ^ (d - m) * (l + 1) ^ m * ((stirling2 d m : R) *
        ∑ j ∈ range (k + 1), (k.choose j : R) * ff (j : R) m * l ^ j)
      = (stirling2 d m : R) * (l + 1) ^ (d - m) *
        ((l + 1) ^ m * ∑ j ∈ range (k + 1), (k.choose j : R) * ff (j : R) m * l ^ j) := by ring
    _ = (stirling2 d m : R) * (l + 1) ^ (d - m) * (ff (k : R) m * l ^ m * (l + 1) ^ k) := by
        rw [key]
    _ = (l + 1) ^ k * ((stirling2 d m : R) * (l + 1) ^ (d - m) * l ^ m * ff (k : R) m) := by ring

/-- `coef d i λ` written as a sum over `j = 0, …, d` (the terms `j < i` vanish). -/
theorem coef_eq_sum_range {R : Type*} [CommRing R] (d i : ℕ) (l : R) :
    coef d i l = ∑ j ∈ range (d + 1),
      (stirling1 j i : R) * (stirling2 d j : R) * l ^ j * (l + 1) ^ (d - j) := by
  unfold coef
  apply sum_subset
  · intro j hj
    rw [mem_Icc] at hj
    exact mem_range.mpr (by omega)
  · intro j hjr hj
    rw [mem_Icc] at hj
    have := mem_range.mp hjr
    have hji : j < i := by
      by_contra h
      exact hj ⟨by omega, by omega⟩
    rw [stirling1_eq_zero_of_lt hji, Int.cast_zero, zero_mul, zero_mul, zero_mul]

/-- **Theorem 1 (Xu), multiplied-out form, all `k`**:
`(λ+1)^d Y(d,k;λ) = (λ+1)^k Σ_{i=0}^{d} x_{d-i}(λ) k^i`. -/
theorem theorem1_all {R : Type*} [CommRing R] (d k : ℕ) (l : R) :
    (l + 1) ^ d * Y d k l = (l + 1) ^ k * ∑ i ∈ range (d + 1), coef d i l * (k : R) ^ i := by
  rw [Y_mul_eq_sum_ff]
  congr 1
  have : ∀ m ∈ range (d + 1), (stirling2 d m : R) * (l + 1) ^ (d - m) * l ^ m * ff (k : R) m
      = ∑ i ∈ range (d + 1),
          (stirling1 m i : R) * (stirling2 d m : R) * l ^ m * (l + 1) ^ (d - m) * (k : R) ^ i := by
    intro m hm
    have hmd : m ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [ff_eq_sum_stirling1, mul_sum]
    have hc : ∀ i ∈ range (m + 1), (stirling2 d m : R) * (l + 1) ^ (d - m) * l ^ m *
        ((stirling1 m i : R) * (k : R) ^ i)
        = (stirling1 m i : R) * (stirling2 d m : R) * l ^ m * (l + 1) ^ (d - m) * (k : R) ^ i := by
      intro i _; ring
    rw [sum_congr rfl hc]
    apply sum_subset
    · intro i hi
      have := mem_range.mp hi
      exact mem_range.mpr (by omega)
    · intro i _ hi
      have hmi : m < i := by
        by_contra h
        exact hi (mem_range.mpr (by omega))
      rw [stirling1_eq_zero_of_lt hmi, Int.cast_zero, zero_mul, zero_mul, zero_mul, zero_mul]
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [coef_eq_sum_range, sum_mul]

/-- Leading coefficient: `x₀(λ) = λ^d`. -/
theorem coef_self {R : Type*} [CommRing R] (d : ℕ) (l : R) : coef d d l = l ^ d := by
  unfold coef
  rw [Icc_self, sum_singleton, stirling1_self, stirling2_self, Nat.sub_self]
  simp

/-- No constant term: for `d ≥ 1`, the coefficient of `k^0` vanishes. -/
theorem coef_zero {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) (l : R) : coef d 0 l = 0 := by
  unfold coef
  apply sum_eq_zero
  intro j _
  cases j with
  | zero =>
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [stirling2_succ_zero_right]; simp
  | succ j => rw [stirling1_succ_zero]; simp

/-- **Theorem 1 (Xu), eq. (19)–(20)**, for `d ≥ 1`, in multiplied-out form valid for all `k`:
`(λ+1)^d Y(d,k;λ) = (λ+1)^k (x₀(λ) k^d + x₁(λ) k^(d-1) + ⋯ + x_{d-1}(λ) k)`. -/
theorem theorem1 {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (l : R) :
    (l + 1) ^ d * Y d k l = (l + 1) ^ k * ∑ i ∈ range d, coef d (i + 1) l * (k : R) ^ (i + 1) := by
  rw [theorem1_all, sum_range_succ', coef_zero d hd, zero_mul, add_zero]

/-- **Theorem 1 (Xu)** in the paper's form, for `k ≥ d`:
`Y(d,k;λ) = (Σ_{i=1}^{d} x_{d-i}(λ) k^i) (λ+1)^(k-d)` (when `λ + 1` is not a zero divisor). -/
theorem theorem1_ge {R : Type*} [CommRing R] [IsDomain R] (d : ℕ) (hd : 1 ≤ d) (k : ℕ)
    (hk : d ≤ k) (l : R) (hl : l + 1 ≠ 0) :
    Y d k l = (∑ i ∈ range d, coef d (i + 1) l * (k : R) ^ (i + 1)) * (l + 1) ^ (k - d) := by
  have h := theorem1 d hd k l
  have hp : (l + 1) ^ k = (l + 1) ^ d * (l + 1) ^ (k - d) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [hp] at h
  have hne : (l + 1) ^ d ≠ 0 := pow_ne_zero _ hl
  apply mul_left_cancel₀ hne
  rw [h]; ring

theorem B_eq_Y (d k : ℕ) : B d k = Y d k (1 : ℤ) := by
  unfold B Y
  refine sum_congr rfl (fun j _ => ?_)
  rw [one_pow, mul_one]

theorem xcoef_eq_coef (d i : ℕ) : xcoef d i = coef d i (1 : ℤ) := by
  unfold xcoef coef
  refine sum_congr rfl (fun j _ => ?_)
  rw [one_pow, mul_one, Int.cast_id, Int.cast_id, show (1 : ℤ) + 1 = 2 by norm_num]

/-- `x₀ = 1`: the polynomial in Corollary 1 is monic, as in Simsek's conjecture (4). -/
theorem xcoef_self (d : ℕ) : xcoef d d = 1 := by
  rw [xcoef_eq_coef, coef_self, one_pow]

/-- **Corollary 1 (Xu), eq. (21)–(22)**, answer to part (I), for `d ≥ 1` and all `k`:
`2^d B(d,k) = 2^k (k^d + x₁ k^(d-1) + ⋯ + x_{d-1} k)`, with `x_{d-i} = Σ_{j=i}^{d} s(j,i) S(d,j) 2^(d-j)`
(here `xcoef d i` is the coefficient of `k^i`, i.e. the paper's `x_{d-i}`). -/
theorem corollary1 (d : ℕ) (hd : 1 ≤ d) (k : ℕ) :
    2 ^ d * B d k = 2 ^ k * ∑ i ∈ range d, xcoef d (i + 1) * (k : ℤ) ^ (i + 1) := by
  have h := theorem1 d hd k (1 : ℤ)
  rw [← B_eq_Y, show (1 : ℤ) + 1 = 2 by norm_num] at h
  rw [h]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  rw [xcoef_eq_coef]

/-- **Corollary 1 (Xu)** in the paper's form for `k ≥ d`: `B(d,k) = (Σ_{i=1}^{d} x_{d-i} k^i) 2^(k-d)`. -/
theorem corollary1_ge (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (hk : d ≤ k) :
    B d k = (∑ i ∈ range d, xcoef d (i + 1) * (k : ℤ) ^ (i + 1)) * 2 ^ (k - d) := by
  have h := corollary1 d hd k
  have hp : (2 : ℤ) ^ k = 2 ^ d * 2 ^ (k - d) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [hp] at h
  have hne : (2 : ℤ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hne
  rw [h]; ring

/-- **Corollary 1 (Xu)** for every `k` (including `k < d`), with an integer exponent in `ℚ`:
`B(d,k) = (Σ_{i=1}^{d} x_{d-i} k^i) 2^(k-d)`. -/
theorem corollary1_zpow (d : ℕ) (hd : 1 ≤ d) (k : ℕ) :
    (B d k : ℚ) = (∑ i ∈ range d, (xcoef d (i + 1) : ℚ) * (k : ℚ) ^ (i + 1)) *
      (2 : ℚ) ^ ((k : ℤ) - (d : ℤ)) := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (corollary1 d hd k)
  push_cast at h
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  rw [zpow_sub₀ h2, zpow_natCast, zpow_natCast, ← mul_div_assoc, eq_div_iff (pow_ne_zero d h2)]
  linear_combination h

/-- The case `d = 0` (Remark 4): `B(0,k) = 2^k`. -/
theorem B_zero (k : ℕ) : B 0 k = 2 ^ k := by
  unfold B
  simp only [pow_zero, mul_one]
  exact_mod_cast Nat.sum_range_choose k

/-! ### Checked instances (Remark 4 of the paper) -/

/-- The coefficients for `d = 3`: `B(3,k) = (k³ + 3k² + 0·k) 2^(k-3)`. -/
theorem xcoef_three : xcoef 3 3 = 1 ∧ xcoef 3 2 = 3 ∧ xcoef 3 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The coefficients for `d = 4`: `B(4,k) = (k⁴ + 6k³ + 3k² − 2k) 2^(k-4)`; note `x₃ = −2 < 0`. -/
theorem xcoef_four : xcoef 4 4 = 1 ∧ xcoef 4 3 = 6 ∧ xcoef 4 2 = 3 ∧ xcoef 4 1 = -2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Remark 4, `d = 4`, as an identity valid for all `k`. -/
theorem remark4_d4 (k : ℕ) :
    16 * B 4 k = 2 ^ k * ((k : ℤ) ^ 4 + 6 * (k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 2 * (k : ℤ)) := by
  have h := corollary1 4 (by norm_num) k
  obtain ⟨h4, h3, h2, h1⟩ := xcoef_four
  simp only [sum_range_succ, sum_range_zero, h4, h3, h2, h1] at h
  rw [show (16 : ℤ) = 2 ^ 4 by norm_num, h]
  ring

/-- Direct numerical check of the definition: `B(4,6) = (6⁴ + 6·6³ + 3·6² − 2·6) · 2^(6−4)`. -/
example : B 4 6 = (6 ^ 4 + 6 * 6 ^ 3 + 3 * 6 ^ 2 - 2 * 6) * 2 ^ 2 := by decide

/-- The hypotheses of `theorem1_ge` can hold: over `ℤ` with `λ = 2`, `d = 2`, `k = 3`. -/
example : Y 2 3 (2 : ℤ) = (∑ i ∈ range 2, coef 2 (i + 1) (2 : ℤ) * ((3 : ℕ) : ℤ) ^ (i + 1)) * (2 + 1) ^ (3 - 2) :=
  theorem1_ge 2 (by norm_num) 3 (by norm_num) (2 : ℤ) (by norm_num)

/-- The hypotheses of `corollary1_ge` can hold (e.g. `d = 4`, `k = 6`). -/
example : B 4 6 = (∑ i ∈ range 4, xcoef 4 (i + 1) * ((6 : ℕ) : ℤ) ^ (i + 1)) * 2 ^ (6 - 4) :=
  corollary1_ge 4 (by norm_num) 6 (by norm_num)

/-! ## Bridge to the paper's definition by derivatives (Golombek's identity) -/

/-- Derivative of a finite sum over `range N` (proved directly, to avoid lemma-name drift). -/
theorem hasDerivAt_sum_range (A A' : ℕ → ℝ → ℝ) (t : ℝ) : ∀ N : ℕ,
    (∀ j ∈ range N, HasDerivAt (A j) (A' j t) t) →
      HasDerivAt (fun y => ∑ j ∈ range N, A j y) (∑ j ∈ range N, A' j t) t
  | 0, _ => by
    simp only [sum_range_zero]
    exact hasDerivAt_const t (0 : ℝ)
  | N + 1, h => by
    have hf : (fun y => ∑ j ∈ range (N + 1), A j y) = fun y => (∑ j ∈ range N, A j y) + A N y := by
      funext y; rw [sum_range_succ]
    rw [hf, sum_range_succ]
    have ih := hasDerivAt_sum_range A A' t N
      (fun j hj => h j (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj))))
    exact ih.add (h N (mem_range.mpr (Nat.lt_succ_self N)))

/-- Iterated derivatives of a finite exponential sum `Σ_j c_j e^{j t}`. -/
theorem iteratedDeriv_expSum (N : ℕ) (c : ℕ → ℝ) : ∀ n : ℕ,
    iteratedDeriv n (fun t : ℝ => ∑ j ∈ range N, c j * Real.exp ((j : ℝ) * t))
      = fun t => ∑ j ∈ range N, c j * (j : ℝ) ^ n * Real.exp ((j : ℝ) * t)
  | 0 => by
    rw [iteratedDeriv_zero]
    funext t
    refine sum_congr rfl (fun j _ => ?_)
    rw [pow_zero, mul_one]
  | n + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_expSum N c n]
    funext t
    have hd : ∀ j ∈ range N, HasDerivAt (fun t : ℝ => c j * (j : ℝ) ^ n * Real.exp ((j : ℝ) * t))
        (c j * (j : ℝ) ^ (n + 1) * Real.exp ((j : ℝ) * t)) t := by
      intro j _
      have h1 : HasDerivAt (fun t : ℝ => (j : ℝ) * t) ((j : ℝ) * 1) t :=
        (hasDerivAt_id t).const_mul (j : ℝ)
      exact ((h1.exp).const_mul (c j * (j : ℝ) ^ n)).congr_deriv (by rw [pow_succ]; ring)
    exact (hasDerivAt_sum_range (fun j t => c j * (j : ℝ) ^ n * Real.exp ((j : ℝ) * t))
      (fun j t => c j * (j : ℝ) ^ (n + 1) * Real.exp ((j : ℝ) * t)) t N hd).deriv

/-- `Y(d,k;λ)` is the `d`-th derivative of `(λ e^t + 1)^k` at `t = 0` (paper, (1) and (2)). -/
theorem Y_eq_iteratedDeriv (d k : ℕ) (l : ℝ) :
    Y d k l = iteratedDeriv d (fun t : ℝ => (l * Real.exp t + 1) ^ k) 0 := by
  have hf : (fun t : ℝ => (l * Real.exp t + 1) ^ k)
      = fun t : ℝ => ∑ j ∈ range (k + 1), (l ^ j * (k.choose j : ℝ)) * Real.exp ((j : ℝ) * t) := by
    funext t
    rw [add_pow]
    refine sum_congr rfl (fun j _ => ?_)
    rw [one_pow, mul_one, mul_pow, Real.exp_nat_mul]
    ring
  rw [hf, iteratedDeriv_expSum]
  unfold Y
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_zero, Real.exp_zero]
  ring

/-- **Golombek's identity** (the paper's definition of `B`): `B(d,k) = dᵈ/dtᵈ (e^t + 1)^k |_{t=0}`. -/
theorem B_eq_iteratedDeriv (d k : ℕ) :
    (B d k : ℝ) = iteratedDeriv d (fun t : ℝ => (Real.exp t + 1) ^ k) 0 := by
  have h := Y_eq_iteratedDeriv d k 1
  simp only [one_mul] at h
  rw [← h, B_eq_Y]
  unfold Y
  push_cast
  rfl

/-! ## Corollary 3 (answer to part (II)) -/

theorem ff_natCast_eq (R : Type*) [CommRing R] : ∀ k m : ℕ,
    ff (k : R) m = ((m.factorial * k.choose m : ℕ) : R)
  | k, 0 => by simp [ff]
  | 0, m + 1 => by rw [Nat.cast_zero, ff_zero_succ, Nat.choose_zero_succ, mul_zero, Nat.cast_zero]
  | k + 1, m + 1 => by
    rw [Nat.cast_succ, ff_add_one_succ, ff_natCast_eq R k m]
    have h : (k + 1) * (m.factorial * k.choose m) = (m + 1).factorial * (k + 1).choose (m + 1) := by
      rw [Nat.factorial_succ]
      have := Nat.add_one_mul_choose_eq k m
      calc (k + 1) * (m.factorial * k.choose m) = m.factorial * ((k + 1) * k.choose m) := by ring
        _ = m.factorial * ((k + 1).choose (m + 1) * (m + 1)) := by rw [this]
        _ = (m + 1) * m.factorial * (k + 1).choose (m + 1) := by ring
    rw [← h]
    push_cast
    ring

/-- `Σ_{k≥0} (k)_m y^k = m! y^m / (1-y)^(m+1)` for `|y| < 1`. -/
theorem hasSum_ff_geometric (m : ℕ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun k : ℕ => ff (k : ℝ) m * y ^ k)
      ((m.factorial : ℝ) * y ^ m / (1 - y) ^ (m + 1)) := by
  have hy' : ‖y‖ < 1 := by rwa [Real.norm_eq_abs]
  have h0 := hasSum_choose_mul_geometric_of_norm_lt_one m hy'
  have h1 := h0.mul_left ((m.factorial : ℝ) * y ^ m)
  have hf : (fun n : ℕ => ff ((n + m : ℕ) : ℝ) m * y ^ (n + m))
      = fun i : ℕ => (m.factorial : ℝ) * y ^ m * ((((i + m).choose m : ℕ) : ℝ) * y ^ i) := by
    funext n
    rw [ff_natCast_eq]
    push_cast
    rw [pow_add]
    ring
  have hv : (m.factorial : ℝ) * y ^ m / (1 - y) ^ (m + 1)
      = (m.factorial : ℝ) * y ^ m * (1 / (1 - y) ^ (m + 1)) := by
    rw [mul_one_div]
  have h2 : HasSum (fun n : ℕ => ff ((n + m : ℕ) : ℝ) m * y ^ (n + m))
      ((m.factorial : ℝ) * y ^ m / (1 - y) ^ (m + 1)) := by
    rw [hf, hv]; exact h1
  have h3 := (hasSum_nat_add_iff (f := fun k : ℕ => ff (k : ℝ) m * y ^ k) m).mp h2
  have hz : ∑ i ∈ range m, ff (i : ℝ) m * y ^ i = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [ff_natCast_eq, Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
    simp
  rw [hz, add_zero] at h3
  exact h3

/-- `B(d,k) = Σ_{m=0}^{d} S(d,m) (k)_m 2^(k-m)`, in the form `B(d,k) = Σ_m S(d,m)/2^m · (k)_m 2^k`. -/
theorem B_eq_sum_ff_real (d k : ℕ) :
    (B d k : ℝ) = ∑ m ∈ range (d + 1),
      (stirling2 d m : ℝ) / 2 ^ m * (ff (k : ℝ) m * 2 ^ k) := by
  have h := Y_mul_eq_sum_ff d k (1 : ℝ)
  have hB : Y d k (1 : ℝ) = (B d k : ℝ) := by
    rw [B_eq_Y]; unfold Y; push_cast; rfl
  rw [hB, show (1 : ℝ) + 1 = 2 by norm_num] at h
  have h2 : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ h2
  rw [h, mul_sum, mul_sum]
  refine sum_congr rfl (fun m hm => ?_)
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hp : (2 : ℝ) ^ d = 2 ^ (d - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hmd]
  have hm2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hp, one_pow]
  field_simp

/-- `Σ_{k≥0} B(d,k) x^k = Σ_{m=0}^{d} m! S(d,m) x^m / (1-2x)^(m+1)` for `|2x| < 1`. -/
theorem hasSum_B_from_zero (d : ℕ) {x : ℝ} (hx : |2 * x| < 1) :
    HasSum (fun k : ℕ => (B d k : ℝ) * x ^ k)
      (∑ m ∈ range (d + 1), (m.factorial : ℝ) * (stirling2 d m : ℝ) * x ^ m / (1 - 2 * x) ^ (m + 1)) := by
  have hterm : ∀ m ∈ range (d + 1), HasSum
      (fun k : ℕ => (stirling2 d m : ℝ) / 2 ^ m * (ff (k : ℝ) m * (2 * x) ^ k))
      ((m.factorial : ℝ) * (stirling2 d m : ℝ) * x ^ m / (1 - 2 * x) ^ (m + 1)) := by
    intro m _
    have h := (hasSum_ff_geometric m hx).mul_left ((stirling2 d m : ℝ) / 2 ^ m)
    have hm2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hv : (m.factorial : ℝ) * (stirling2 d m : ℝ) * x ^ m / (1 - 2 * x) ^ (m + 1)
        = (stirling2 d m : ℝ) / 2 ^ m * ((m.factorial : ℝ) * (2 * x) ^ m / (1 - 2 * x) ^ (m + 1)) := by
      rw [mul_pow, div_mul_div_comm, mul_comm ((stirling2 d m : ℝ)) _,
        show (m.factorial : ℝ) * (2 ^ m * x ^ m) * (stirling2 d m : ℝ)
          = 2 ^ m * ((m.factorial : ℝ) * (stirling2 d m : ℝ) * x ^ m) by ring,
        mul_div_mul_left _ _ hm2]
    rw [hv]; exact h
  have hs := hasSum_sum hterm
  have hfun : (fun k : ℕ => (B d k : ℝ) * x ^ k)
      = fun k : ℕ => ∑ m ∈ range (d + 1), (stirling2 d m : ℝ) / 2 ^ m * (ff (k : ℝ) m * (2 * x) ^ k) := by
    funext k
    rw [B_eq_sum_ff_real, sum_mul]
    refine sum_congr rfl (fun m _ => ?_)
    rw [mul_pow]
    ring
  rw [hfun]; exact hs

/-- **Corollary 3 (Xu), eq. (32), case `d ≥ 1`**, answer to part (II): for `|x| < 1/2`,
`f_d(x) = Σ_{k=1}^{∞} B(d,k) x^k = Σ_{j=1}^{d} j! S(d,j) x^j / (1-2x)^(j+1)`. -/
theorem corollary3 (d : ℕ) (hd : 1 ≤ d) {x : ℝ} (hx : |2 * x| < 1) :
    HasSum (fun k : ℕ => (B d (k + 1) : ℝ) * x ^ (k + 1))
      (∑ j ∈ Icc 1 d, (j.factorial : ℝ) * (stirling2 d j : ℝ) * x ^ j / (1 - 2 * x) ^ (j + 1)) := by
  have h := hasSum_B_from_zero d hx
  have hsub : ∑ j ∈ Icc 1 d, (j.factorial : ℝ) * (stirling2 d j : ℝ) * x ^ j / (1 - 2 * x) ^ (j + 1)
      = ∑ m ∈ range (d + 1), (m.factorial : ℝ) * (stirling2 d m : ℝ) * x ^ m / (1 - 2 * x) ^ (m + 1) := by
    apply sum_subset
    · intro j hj
      rw [mem_Icc] at hj
      exact mem_range.mpr (by omega)
    · intro j hjr hj
      have hj0 : j = 0 := by
        rw [mem_Icc] at hj
        have := mem_range.mp hjr
        omega
      subst hj0
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [stirling2_succ_zero_right]
      simp
  rw [hsub]
  have hB0 : (B d 0 : ℝ) * x ^ 0 = 0 := by
    unfold B
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp
  have hz : ∑ i ∈ range 1, (B d i : ℝ) * x ^ i = 0 := by
    rw [sum_range_one]; exact hB0
  have h' : HasSum (fun k : ℕ => (B d k : ℝ) * x ^ k)
      ((∑ m ∈ range (d + 1), (m.factorial : ℝ) * (stirling2 d m : ℝ) * x ^ m / (1 - 2 * x) ^ (m + 1))
        + ∑ i ∈ range 1, (B d i : ℝ) * x ^ i) := by
    rw [hz, add_zero]; exact h
  exact (hasSum_nat_add_iff (f := fun k : ℕ => (B d k : ℝ) * x ^ k) 1).mpr h'

/-- **Corollary 3 (Xu), eq. (32), case `d = 0`**: `f_0(x) = Σ_{k=1}^{∞} B(0,k) x^k = 2x/(1-2x)`. -/
theorem corollary3_zero {x : ℝ} (hx : |2 * x| < 1) :
    HasSum (fun k : ℕ => (B 0 (k + 1) : ℝ) * x ^ (k + 1)) (2 * x / (1 - 2 * x)) := by
  have h := (hasSum_geometric_of_abs_lt_one hx).mul_left (2 * x)
  have hfun : (fun k : ℕ => (B 0 (k + 1) : ℝ) * x ^ (k + 1)) = fun i : ℕ => 2 * x * (2 * x) ^ i := by
    funext k
    rw [B_zero]
    push_cast
    rw [pow_succ, pow_succ, mul_pow]
    ring
  rw [hfun, div_eq_mul_inv]
  exact h

/-- The hypothesis of `corollary3` can hold: `x = 1/4`, `d = 2` gives
`Σ_{k≥1} B(2,k) (1/4)^k = 1!·S(2,1)·(1/4)/(1/2)^2 + 2!·S(2,2)·(1/4)^2/(1/2)^3`. -/
example : HasSum (fun k : ℕ => (B 2 (k + 1) : ℝ) * (1 / 4 : ℝ) ^ (k + 1))
    (∑ j ∈ Icc 1 2, (j.factorial : ℝ) * (stirling2 2 j : ℝ) * (1 / 4 : ℝ) ^ j /
      (1 - 2 * (1 / 4 : ℝ)) ^ (j + 1)) :=
  corollary3 2 (by norm_num) (by rw [abs_lt]; constructor <;> norm_num)

/-- The hypothesis of `corollary3_zero` can hold: `x = 1/4` gives `Σ_{k≥1} 2^k (1/4)^k = 1`. -/
example : HasSum (fun k : ℕ => (B 0 (k + 1) : ℝ) * (1 / 4 : ℝ) ^ (k + 1))
    (2 * (1 / 4 : ℝ) / (1 - 2 * (1 / 4 : ℝ))) :=
  corollary3_zero (by rw [abs_lt]; constructor <;> norm_num)

end Form20270

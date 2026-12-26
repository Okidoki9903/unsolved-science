import Mathlib

/-!
# Newman–Shanks–Williams Primes (MATH-10440)

Formalization of the open problem asking whether there are infinitely many
Newman–Shanks–Williams (NSW) primes, i.e., primes of the form
`S_{2m+1} = ((1 + √2)^(2m+1) + (1 - √2)^(2m+1)) / 2`.

- **Sources:**
  - Wikipedia, Newman–Shanks–Williams prime:
    <https://en.wikipedia.org/wiki/Newman%E2%80%93Shanks%E2%80%93Williams_prime>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines the companion Pell sequence `nswSeq` (`S_0 = 1`,
  `S_1 = 1`, `S_{n+2} = 2 S_{n+1} + S_n`), defines `nswNumber m := nswSeq (2 * m + 1)`, proves
  the closed form `(nswNumber m : ℝ) = ((1 + √2)^(2m+1) + (1 - √2)^(2m+1)) / 2` and the
  odd-index recurrence `nswNumber (m + 2) + nswNumber m = 6 * nswNumber (m + 1)`, proves strict
  monotonicity and equivalence between index infinitude, value infinitude, and unboundedness, and
  checks `m = 0, 1, 2, 3, 4`. It does not settle `InfinitelyManyNSWPrimes`.
-/

/-- The half-companion Pell sequence `S_n`: `S_0 = 1`, `S_1 = 1`, `S_{n+2} = 2 S_{n+1} + S_n`. -/
def nswSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * nswSeq (n + 1) + nswSeq n

/-- The `m`-th Newman–Shanks–Williams number `S_{2m+1}`. -/
def nswNumber (m : ℕ) : ℕ :=
  nswSeq (2 * m + 1)

/-- Index `m` yields an NSW prime if `S_{2m+1}` is prime. -/
def IsNSWPrimeIndex (m : ℕ) : Prop :=
  (nswNumber m).Prime

/-- Open problem (MATH-10440): are there infinitely many Newman–Shanks–Williams primes? -/
def InfinitelyManyNSWPrimes : Prop :=
  Set.Infinite {m : ℕ | IsNSWPrimeIndex m}

/-- Closed form for `nswSeq` over `ℝ`:
`(nswSeq n : ℝ) = ((1 + √2)^n + (1 - √2)^n) / 2`. -/
theorem nswSeq_closed_form (n : ℕ) :
    (nswSeq n : ℝ) = ((1 + Real.sqrt 2) ^ n + (1 - Real.sqrt 2) ^ n) / 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [nswSeq]
    | 1 =>
      simp only [nswSeq, Nat.cast_one, pow_one]
      ring
    | k + 2 =>
      simp only [nswSeq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h1 : (1 + Real.sqrt 2) ^ 2 = 2 * (1 + Real.sqrt 2) + 1 := by nlinarith
      have h2 : (1 - Real.sqrt 2) ^ 2 = 2 * (1 - Real.sqrt 2) + 1 := by nlinarith
      rw [pow_add (1 + Real.sqrt 2) k 2, pow_add (1 - Real.sqrt 2) k 2,
          pow_add (1 + Real.sqrt 2) k 1, pow_add (1 - Real.sqrt 2) k 1, h1, h2]
      ring

/-- Closed form for the `m`-th NSW number `S_{2m+1}`. -/
theorem nswNumber_closed_form (m : ℕ) :
    (nswNumber m : ℝ) = ((1 + Real.sqrt 2) ^ (2 * m + 1) + (1 - Real.sqrt 2) ^ (2 * m + 1)) / 2 :=
  nswSeq_closed_form (2 * m + 1)

/-- Direct recurrence for odd-indexed NSW numbers:
`S_{2(m+2)+1} + S_{2m+1} = 6 * S_{2(m+1)+1}`. -/
theorem nswNumber_recurrence (m : ℕ) :
    nswNumber (m + 2) + nswNumber m = 6 * nswNumber (m + 1) := by
  unfold nswNumber
  have h1 : 2 * (m + 2) + 1 = (2 * m + 3) + 2 := by omega
  have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
  rw [h1, h2]
  simp only [nswSeq]
  omega

theorem nswSeq_pos (n : ℕ) : 0 < nswSeq n := by
  match n with
  | 0 => simp [nswSeq]
  | 1 => simp [nswSeq]
  | k + 2 =>
    simp only [nswSeq]
    have := nswSeq_pos k
    omega

theorem nswSeq_strictMono_from_one : ∀ n : ℕ, 1 ≤ n → nswSeq n < nswSeq (n + 1) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [nswSeq]
  have hpos := nswSeq_pos k
  have hpos1 := nswSeq_pos (k + 1)
  omega

theorem nswNumber_strictMono : StrictMono nswNumber := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  unfold nswNumber
  have h1 : nswSeq (2 * m + 1) < nswSeq (2 * m + 2) :=
    nswSeq_strictMono_from_one (2 * m + 1) (by omega)
  have h2 : nswSeq (2 * m + 2) < nswSeq (2 * m + 3) :=
    nswSeq_strictMono_from_one (2 * m + 2) (by omega)
  have hEq : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  rw [hEq]
  exact lt_trans h1 h2

/-- Infinitely many NSW prime indices is equivalent to infinitely many NSW prime values. -/
theorem infinitelyManyNSWPrimes_iff_values :
    InfinitelyManyNSWPrimes ↔
      Set.Infinite {p : ℕ | ∃ m : ℕ, p = nswNumber m ∧ p.Prime} := by
  unfold InfinitelyManyNSWPrimes IsNSWPrimeIndex
  have hEq :
      {p : ℕ | ∃ m : ℕ, p = nswNumber m ∧ p.Prime} =
        nswNumber '' {m : ℕ | (nswNumber m).Prime} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨m, rfl, hp⟩
      exact ⟨m, hp, rfl⟩
    · rintro ⟨m, hp, rfl⟩
      exact ⟨m, rfl, hp⟩
  rw [hEq]
  exact (Set.infinite_image_iff nswNumber_strictMono.injective.injOn).symm

/-- Infinitely many NSW primes is equivalent to having arbitrarily large NSW prime indices. -/
theorem infinitelyManyNSWPrimes_iff_unbounded :
    InfinitelyManyNSWPrimes ↔ ∀ N : ℕ, ∃ m ≥ N, IsNSWPrimeIndex m := by
  unfold InfinitelyManyNSWPrimes
  constructor
  · intro hinf N
    obtain ⟨m, hm, hgt⟩ := hinf.exists_gt N
    exact ⟨m, le_of_lt hgt, hm⟩
  · intro hunb
    refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
    obtain ⟨m, hmge, hm⟩ := hunb (B + 1)
    have hle : m ≤ B := hB hm
    omega

theorem not_isNSWPrimeIndex_0 : ¬ IsNSWPrimeIndex 0 := by
  have h : nswNumber 0 = 1 := rfl
  rw [IsNSWPrimeIndex, h]; norm_num

theorem isNSWPrimeIndex_1 : IsNSWPrimeIndex 1 := by
  have h : nswNumber 1 = 7 := rfl
  rw [IsNSWPrimeIndex, h]; norm_num

theorem isNSWPrimeIndex_2 : IsNSWPrimeIndex 2 := by
  have h : nswNumber 2 = 41 := rfl
  rw [IsNSWPrimeIndex, h]; norm_num

theorem isNSWPrimeIndex_3 : IsNSWPrimeIndex 3 := by
  have h : nswNumber 3 = 239 := rfl
  rw [IsNSWPrimeIndex, h]; norm_num

/-- `S_9 = 1393 = 7 * 199` is composite. -/
theorem not_isNSWPrimeIndex_4 : ¬ IsNSWPrimeIndex 4 := by
  have h : nswNumber 4 = 1393 := rfl
  rw [IsNSWPrimeIndex, h]; norm_num

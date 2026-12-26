import Mathlib

/-!
# Euclid Primes (MATH-10434)

Formalization of the open problem asking whether there are infinitely many Euclid primes,
i.e., primes of the form `p_n# + 1`, where `p_n#` is the `n`-th primorial (the product of the
first `n` primes).

- **Sources:**
  - Wikipedia, Euclid number: <https://en.wikipedia.org/wiki/Euclid_number>
  - Wikipedia, Primorial prime: <https://en.wikipedia.org/wiki/Primorial_prime>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `primorialIdx` (the product of the first `n` primes),
  `euclidNumber`, `IsEuclidPrimeIndex`, and `InfinitelyManyEuclidPrimes`, proves strict
  monotonicity of `euclidNumber`, proves equivalence between index infinitude, value infinitude,
  and unboundedness (as well as invariance under including `n = 0`), and verifies small cases
  `n = 1, 2, 3, 4, 5` (prime) and `n = 6` (`30031 = 59 * 509`, composite). It does not settle
  `InfinitelyManyEuclidPrimes`.
-/

/-- The `n`-th primorial `p_n#`, defined as the product of the first `n` prime numbers
`Nat.nth Nat.Prime 0 * ... * Nat.nth Nat.Prime (n - 1)`. -/
noncomputable def primorialIdx (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- The `n`-th Euclid number `E_n = p_n# + 1`. -/
noncomputable def euclidNumber (n : ℕ) : ℕ :=
  primorialIdx n + 1

/-- Index `n ≥ 1` gives a Euclid prime if `E_n = p_n# + 1` is prime. -/
def IsEuclidPrimeIndex (n : ℕ) : Prop :=
  1 ≤ n ∧ (euclidNumber n).Prime

/-- Open problem (MATH-10434): are there infinitely many Euclid primes? -/
def InfinitelyManyEuclidPrimes : Prop :=
  Set.Infinite {n : ℕ | IsEuclidPrimeIndex n}

theorem primorialIdx_zero : primorialIdx 0 = 1 := by
  simp [primorialIdx]

theorem primorialIdx_succ (n : ℕ) :
    primorialIdx (n + 1) = primorialIdx n * Nat.nth Nat.Prime n := by
  simp [primorialIdx, Finset.prod_range_succ]

theorem primorialIdx_pos (n : ℕ) : 0 < primorialIdx n := by
  induction n with
  | zero => simp [primorialIdx]
  | succ n ih =>
    rw [primorialIdx_succ]
    have hp : (Nat.nth Nat.Prime n).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
    exact Nat.mul_pos ih hp.pos

theorem primorialIdx_strictMono : StrictMono primorialIdx := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [primorialIdx_succ]
  have hp : 2 ≤ Nat.nth Nat.Prime n :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n).two_le
  have hpos : 0 < primorialIdx n := primorialIdx_pos n
  nlinarith

theorem euclidNumber_strictMono : StrictMono euclidNumber := by
  intro a b hab
  unfold euclidNumber
  exact Nat.add_lt_add_right (primorialIdx_strictMono hab) 1

/-- Infinitely many Euclid prime indices is invariant under including `n = 0` (`E_0 = 2`). -/
theorem infinitelyManyEuclidPrimes_iff_all_nat :
    InfinitelyManyEuclidPrimes ↔ Set.Infinite {n : ℕ | (euclidNumber n).Prime} := by
  unfold InfinitelyManyEuclidPrimes IsEuclidPrimeIndex
  have hsub : {n : ℕ | 1 ≤ n ∧ (euclidNumber n).Prime} ⊆ {n : ℕ | (euclidNumber n).Prime} :=
    fun _ h => h.2
  have hdiff :
      ({n : ℕ | (euclidNumber n).Prime} \ {n : ℕ | 1 ≤ n ∧ (euclidNumber n).Prime}).Finite := by
    refine (Set.finite_singleton 0).subset ?_
    intro n ⟨hn1, hn2⟩
    simp only [Set.mem_singleton_iff]
    by_contra hne
    exact hn2 ⟨Nat.one_le_iff_ne_zero.mpr hne, hn1⟩
  constructor
  · exact fun h => h.mono hsub
  · intro h
    by_contra hfin
    rw [Set.not_infinite] at hfin
    exact h ((hfin.union hdiff).subset fun x hx => by
      by_cases hx' : x ∈ {n : ℕ | 1 ≤ n ∧ (euclidNumber n).Prime}
      · exact Or.inl hx'
      · exact Or.inr ⟨hx, hx'⟩)

/-- Infinitely many Euclid prime indices is equivalent to infinitely many Euclid prime values. -/
theorem infinitelyManyEuclidPrimes_iff_values :
    InfinitelyManyEuclidPrimes ↔
      Set.Infinite {p : ℕ | ∃ n : ℕ, 1 ≤ n ∧ p = euclidNumber n ∧ p.Prime} := by
  unfold InfinitelyManyEuclidPrimes IsEuclidPrimeIndex
  have hEq :
      {p : ℕ | ∃ n : ℕ, 1 ≤ n ∧ p = euclidNumber n ∧ p.Prime} =
        euclidNumber '' {n : ℕ | 1 ≤ n ∧ (euclidNumber n).Prime} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨n, hn, rfl, hp⟩
      exact ⟨n, ⟨hn, hp⟩, rfl⟩
    · rintro ⟨n, ⟨hn, hp⟩, rfl⟩
      exact ⟨n, hn, rfl, hp⟩
  rw [hEq]
  exact (Set.infinite_image_iff euclidNumber_strictMono.injective.injOn).symm

/-- Infinitely many Euclid primes is equivalent to having arbitrarily large Euclid prime indices. -/
theorem infinitelyManyEuclidPrimes_iff_unbounded :
    InfinitelyManyEuclidPrimes ↔ ∀ N : ℕ, ∃ n ≥ N, IsEuclidPrimeIndex n := by
  unfold InfinitelyManyEuclidPrimes
  constructor
  · intro hinf N
    obtain ⟨n, hn, hgt⟩ := hinf.exists_gt N
    exact ⟨n, le_of_lt hgt, hn⟩
  · intro hunb
    refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
    obtain ⟨n, hnge, hn⟩ := hunb (B + 1)
    have hle : n ≤ B := hB hn
    omega

theorem euclidNumber_1 : euclidNumber 1 = 3 := by
  simp [euclidNumber, primorialIdx_succ, primorialIdx_zero]

theorem euclidNumber_2 : euclidNumber 2 = 7 := by
  simp [euclidNumber, primorialIdx_succ, primorialIdx_zero]

theorem euclidNumber_3 : euclidNumber 3 = 31 := by
  simp [euclidNumber, primorialIdx_succ, primorialIdx_zero]

theorem euclidNumber_4 : euclidNumber 4 = 211 := by
  simp [euclidNumber, primorialIdx_succ, primorialIdx_zero]

theorem euclidNumber_5 : euclidNumber 5 = 2311 := by
  simp [euclidNumber, primorialIdx_succ, primorialIdx_zero]

private theorem nth_prime_5 : Nat.nth Nat.Prime 5 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← hc]; exact Nat.nth_count (by norm_num)

theorem euclidNumber_6 : euclidNumber 6 = 30031 := by
  simp [euclidNumber, primorialIdx_succ, primorialIdx_zero, nth_prime_5]

theorem isEuclidPrimeIndex_1 : IsEuclidPrimeIndex 1 := ⟨by norm_num, by rw [euclidNumber_1]; norm_num⟩
theorem isEuclidPrimeIndex_2 : IsEuclidPrimeIndex 2 := ⟨by norm_num, by rw [euclidNumber_2]; norm_num⟩
theorem isEuclidPrimeIndex_3 : IsEuclidPrimeIndex 3 := ⟨by norm_num, by rw [euclidNumber_3]; norm_num⟩
theorem isEuclidPrimeIndex_4 : IsEuclidPrimeIndex 4 := ⟨by norm_num, by rw [euclidNumber_4]; norm_num⟩
theorem isEuclidPrimeIndex_5 : IsEuclidPrimeIndex 5 := ⟨by norm_num, by rw [euclidNumber_5]; norm_num⟩

/-- `E_6 = 30031 = 59 * 509` is the first composite Euclid number. -/
theorem not_isEuclidPrimeIndex_6 : ¬ IsEuclidPrimeIndex 6 := by
  rintro ⟨_, hp⟩
  rw [euclidNumber_6] at hp
  norm_num at hp

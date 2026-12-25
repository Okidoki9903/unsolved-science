import Mathlib

/-!
# Primes of the Form `n ^ 2 + 1` (MATH-10418)

Formalization of Landau's fourth problem: are there infinitely many primes of the form
`n ^ 2 + 1`?

- **Sources:**
  - Wikipedia, Landau's problems: <https://en.wikipedia.org/wiki/Landau%27s_problems>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines primes of the form `n ^ 2 + 1`, proves that
  infinitude of the set of such primes is equivalent to infinitude of the set of indices `n`
  with `(n ^ 2 + 1).Prime` and to unboundedness of such `n`, and checks small examples
  (`n = 1, 2, 4, 6` yield primes `2, 5, 17, 37`; `n = 0, 3, 5` do not). It does not settle
  `InfinitelyManyPrimesN2Plus1`.
-/

/-- `p` is a prime of the form `n ^ 2 + 1` for some natural number `n`. -/
def IsPrimeN2Plus1 (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, p = n ^ 2 + 1

/-- The catalog question (MATH-10418): are there infinitely many primes of the form `n ^ 2 + 1`? -/
def InfinitelyManyPrimesN2Plus1 : Prop :=
  {p : ℕ | IsPrimeN2Plus1 p}.Infinite

/-- The map `n ↦ n ^ 2 + 1` is injective on `ℕ`. -/
theorem n2Plus1_injective : Function.Injective (fun n : ℕ => n ^ 2 + 1) := by
  intro a b h
  dsimp only at h
  have hsq : a ^ 2 = b ^ 2 := by omega
  nlinarith

/-- Infinitely many primes of the form `n ^ 2 + 1` is equivalent to infinitely many `n : ℕ`
with `(n ^ 2 + 1).Prime`. -/
theorem infinitelyManyPrimesN2Plus1_iff_indices :
    InfinitelyManyPrimesN2Plus1 ↔ {n : ℕ | (n ^ 2 + 1).Prime}.Infinite := by
  have hset :
      {p : ℕ | IsPrimeN2Plus1 p} = (fun n : ℕ => n ^ 2 + 1) '' {n : ℕ | (n ^ 2 + 1).Prime} := by
    ext p
    constructor
    · rintro ⟨hp, n, rfl⟩
      exact ⟨n, hp, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨hn, n, rfl⟩
  unfold InfinitelyManyPrimesN2Plus1
  rw [hset, Set.infinite_image_iff (fun _ _ _ _ h => n2Plus1_injective h)]

/-- Equivalently, for every `N : ℕ` there exists `n > N` such that `n ^ 2 + 1` is prime. -/
theorem infinitelyManyPrimesN2Plus1_iff_unbounded :
    InfinitelyManyPrimesN2Plus1 ↔ ∀ N : ℕ, ∃ n : ℕ, N < n ∧ (n ^ 2 + 1).Prime := by
  rw [infinitelyManyPrimesN2Plus1_iff_indices, Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨n, hn, hNn⟩ := h N
    exact ⟨n, hNn, hn⟩
  · intro h N
    obtain ⟨n, hNn, hn⟩ := h N
    exact ⟨n, hn, hNn⟩

/-! ### Small checks -/

theorem isPrimeN2Plus1_2 : IsPrimeN2Plus1 2 := ⟨by norm_num, 1, by norm_num⟩

theorem isPrimeN2Plus1_5 : IsPrimeN2Plus1 5 := ⟨by norm_num, 2, by norm_num⟩

theorem isPrimeN2Plus1_17 : IsPrimeN2Plus1 17 := ⟨by norm_num, 4, by norm_num⟩

theorem isPrimeN2Plus1_37 : IsPrimeN2Plus1 37 := ⟨by norm_num, 6, by norm_num⟩

theorem not_prime_0_sq_plus_1 : ¬ (0 ^ 2 + 1).Prime := by norm_num

theorem not_prime_3_sq_plus_1 : ¬ (3 ^ 2 + 1).Prime := by norm_num

theorem not_prime_5_sq_plus_1 : ¬ (5 ^ 2 + 1).Prime := by norm_num

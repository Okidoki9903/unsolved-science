import Mathlib

/-!
# Square-Free Prime-Index Mersenne Numbers (MATH-10427)

Formalization of the open problem asking whether every Mersenne number `M_p = 2^p - 1` of prime
index `p` is square-free.

- **Sources:**
  - Wikipedia, Mersenne prime: <https://en.wikipedia.org/wiki/Mersenne_prime>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `mersenneNumber` and
  `AllPrimeIndexMersenneSquarefree`, proves the prime-square divisibility characterization and
  that prime Mersenne numbers are square-free, and verifies `p = 2, 3, 5, 7, 11` (including the
  composite square-free case `M_11 = 2047 = 23 * 89`). It does not settle
  `AllPrimeIndexMersenneSquarefree`.
-/

/-- The `n`-th Mersenne number `M_n = 2^n - 1`. -/
def mersenneNumber (n : ℕ) : ℕ :=
  2 ^ n - 1

/-- Open problem (MATH-10427): are all Mersenne numbers of prime index square-free? -/
def AllPrimeIndexMersenneSquarefree : Prop :=
  ∀ p : ℕ, p.Prime → Squarefree (mersenneNumber p)

/-- For any prime `p`, the Mersenne number `M_p = 2^p - 1` is nonzero. -/
theorem mersenneNumber_ne_zero_of_prime {p : ℕ} (hp : p.Prime) : mersenneNumber p ≠ 0 := by
  unfold mersenneNumber
  have h1 : 1 < 2 ^ p := one_lt_pow₀ (by norm_num) hp.ne_zero
  omega

/-- All prime-index Mersenne numbers are square-free if and only if no square of a prime divides
`M_p` for any prime `p`. -/
theorem allPrimeIndexMersenneSquarefree_iff_not_prime_sq_dvd :
    AllPrimeIndexMersenneSquarefree ↔
      ∀ p q : ℕ, p.Prime → q.Prime → ¬ q ^ 2 ∣ mersenneNumber p := by
  unfold AllPrimeIndexMersenneSquarefree
  constructor
  · intro h p q hp hq hdvd
    have hsf := h p hp
    have hunit : IsUnit q := hsf q (by simpa [pow_two] using hdvd)
    exact hq.ne_one (Nat.isUnit_iff.mp hunit)
  · intro h p hp
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hdvd
    exact h p q hp hq (by simpa [pow_two] using hdvd)

/-- Every Mersenne prime is trivially square-free. -/
theorem squarefree_mersenneNumber_of_prime {p : ℕ} (h : (mersenneNumber p).Prime) :
    Squarefree (mersenneNumber p) :=
  h.squarefree

/-! ### Small checks -/

theorem squarefree_mersenneNumber_two : Squarefree (mersenneNumber 2) := by
  have h : (mersenneNumber 2).Prime := by norm_num [mersenneNumber]
  exact h.squarefree

theorem squarefree_mersenneNumber_three : Squarefree (mersenneNumber 3) := by
  have h : (mersenneNumber 3).Prime := by norm_num [mersenneNumber]
  exact h.squarefree

theorem squarefree_mersenneNumber_five : Squarefree (mersenneNumber 5) := by
  have h : (mersenneNumber 5).Prime := by norm_num [mersenneNumber]
  exact h.squarefree

theorem squarefree_mersenneNumber_seven : Squarefree (mersenneNumber 7) := by
  have h : (mersenneNumber 7).Prime := by norm_num [mersenneNumber]
  exact h.squarefree

theorem squarefree_mersenneNumber_eleven : Squarefree (mersenneNumber 11) := by
  have hval : mersenneNumber 11 = 23 * 89 := by norm_num [mersenneNumber]
  rw [hval]
  have h23 : Nat.Prime 23 := by norm_num
  have h89 : Nat.Prime 89 := by norm_num
  have hcop : Nat.Coprime 23 89 := (Nat.coprime_primes h23 h89).mpr (by norm_num)
  exact (Nat.squarefree_mul hcop).mpr ⟨h23.squarefree, h89.squarefree⟩

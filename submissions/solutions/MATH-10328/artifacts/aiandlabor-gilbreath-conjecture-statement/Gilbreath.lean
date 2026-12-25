import Mathlib

/-!
# Gilbreath's Conjecture (MATH-10328)

Formalization of Gilbreath's conjecture on consecutive applications of the unsigned forward
difference operator to the sequence of prime numbers.

- **Sources:**
  - Wikipedia, Gilbreath's conjecture: <https://en.wikipedia.org/wiki/Gilbreath%27s_conjecture>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - DeepMind formal-conjectures, `Wikipedia/Gilbreath.lean`:
    <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Gilbreath.lean>
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the statement, proves that the first
  difference row is odd at its left end and even afterwards, proves that every later row is
  even away from its left end, proves that a row that starts with `1` and otherwise takes
  only the values `0` and `2` keeps this shape under further differencing, and checks the
  left-end entries of rows `1` to `4` on the primes `2, 3, 5, 7, 11`. It does not prove
  `GilbreathConjecture`.
- **Indexing:** Row `0` is the sequence of primes `p 0 = 2, p 1 = 3, …`, and row `k + 1`
  is the sequence of absolute differences of consecutive entries of row `k`. The conjecture
  says that the left-end entry of every row `k ≥ 1` equals `1`.
-/

/-- Gilbreath's difference array: `gilbreathDiff 0 n` is the `n`-th prime (counting from
`p 0 = 2`), and `gilbreathDiff (k + 1) n = |gilbreathDiff k (n + 1) - gilbreathDiff k n|`. -/
noncomputable def gilbreathDiff : ℕ → ℕ → ℕ
  | 0 => fun n => Nat.nth Nat.Prime n
  | k + 1 => fun n => ((gilbreathDiff k (n + 1) : ℤ) - gilbreathDiff k n).natAbs

/-- The catalog statement (MATH-10328), Gilbreath's conjecture: the first entry of every row
of iterated absolute differences of the primes, after the prime row itself, equals `1`. -/
def GilbreathConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → gilbreathDiff k 0 = 1

theorem gilbreathDiff_zero (n : ℕ) : gilbreathDiff 0 n = Nat.nth Nat.Prime n := rfl

theorem gilbreathDiff_succ (k n : ℕ) :
    gilbreathDiff (k + 1) n = ((gilbreathDiff k (n + 1) : ℤ) - gilbreathDiff k n).natAbs := rfl

/-- The primes are strictly increasing in their index. -/
theorem nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Every prime after `2` is odd. -/
theorem odd_nth_prime_succ (n : ℕ) : Odd (Nat.nth Nat.Prime (n + 1)) := by
  have h3 : 2 < Nat.nth Nat.Prime (n + 1) := by
    have := nth_prime_strictMono (show 0 < n + 1 by omega)
    rwa [Nat.nth_prime_zero_eq_two] at this
  exact (Nat.prime_nth_prime (n + 1)).odd_of_ne_two h3.ne'

/-- The first difference row starts with `3 - 2 = 1`. -/
theorem gilbreathDiff_one_zero : gilbreathDiff 1 0 = 1 := by
  rw [gilbreathDiff_succ]
  simp [gilbreathDiff_zero]

/-- Away from its left end, the first difference row is even: it is the difference of two odd
primes. -/
theorem even_gilbreathDiff_one_succ (n : ℕ) : Even (gilbreathDiff 1 (n + 1)) := by
  rw [gilbreathDiff_succ]
  simp only [gilbreathDiff_zero]
  have h1 := odd_nth_prime_succ (n + 1)
  have h2 := odd_nth_prime_succ n
  rw [Nat.odd_iff] at h1 h2
  rw [Nat.even_iff]
  omega

/-- If a row is even away from its left end, so is the next row. -/
theorem even_gilbreathDiff_succ_succ {k : ℕ}
    (h : ∀ n, Even (gilbreathDiff k (n + 1))) (n : ℕ) :
    Even (gilbreathDiff (k + 1) (n + 1)) := by
  rw [gilbreathDiff_succ]
  have h1 := h (n + 1)
  have h2 := h n
  rw [Nat.even_iff] at h1 h2 ⊢
  omega

/-- Every row `k ≥ 1` is even away from its left end. -/
theorem even_gilbreathDiff_succ_of_one_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Even (gilbreathDiff k (n + 1)) := by
  induction k, hk using Nat.le_induction generalizing n with
  | base => exact even_gilbreathDiff_one_succ n
  | succ k _ ih => exact even_gilbreathDiff_succ_succ ih n

/-- Absolute differencing preserves the set of values `{0, 2}`. -/
theorem natAbs_sub_mem_of_mem {a b : ℕ} (ha : a = 0 ∨ a = 2) (hb : b = 0 ∨ b = 2) :
    ((a : ℤ) - b).natAbs = 0 ∨ ((a : ℤ) - b).natAbs = 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- The stabilization rule behind Odlyzko's verification: if row `k` starts with `1` and all
its later entries are `0` or `2`, then the same holds for row `k + 1`. -/
theorem gilbreath_stable {k : ℕ} (h0 : gilbreathDiff k 0 = 1)
    (htail : ∀ n, gilbreathDiff k (n + 1) = 0 ∨ gilbreathDiff k (n + 1) = 2) :
    gilbreathDiff (k + 1) 0 = 1 ∧
      ∀ n, gilbreathDiff (k + 1) (n + 1) = 0 ∨ gilbreathDiff (k + 1) (n + 1) = 2 := by
  constructor
  · rw [gilbreathDiff_succ, h0]
    rcases htail 0 with h | h <;> rw [h] <;> simp
  · intro n
    rw [gilbreathDiff_succ]
    exact natAbs_sub_mem_of_mem (htail (n + 1)) (htail n)

/-- Once a row starts with `1` and otherwise takes only the values `0` and `2`, every later
row starts with `1` and otherwise takes only the values `0` and `2`. -/
theorem gilbreath_stable_iterate {k : ℕ} (h0 : gilbreathDiff k 0 = 1)
    (htail : ∀ n, gilbreathDiff k (n + 1) = 0 ∨ gilbreathDiff k (n + 1) = 2) (j : ℕ) :
    gilbreathDiff (k + j) 0 = 1 ∧
      ∀ n, gilbreathDiff (k + j) (n + 1) = 0 ∨ gilbreathDiff (k + j) (n + 1) = 2 := by
  induction j with
  | zero => simpa using And.intro h0 htail
  | succ j ih =>
    rw [← Nat.add_assoc]
    exact gilbreath_stable ih.1 ih.2

/-- Consequently every later row starts with `1`. -/
theorem gilbreathDiff_eq_one_of_stable {k : ℕ} (h0 : gilbreathDiff k 0 = 1)
    (htail : ∀ n, gilbreathDiff k (n + 1) = 0 ∨ gilbreathDiff k (n + 1) = 2) :
    ∀ j, gilbreathDiff (k + j) 0 = 1 :=
  fun j => (gilbreath_stable_iterate h0 htail j).1

/-! ### Small checks on the primes `2, 3, 5, 7, 11` -/

theorem gilbreathDiff_one_one : gilbreathDiff 1 1 = 2 := by
  rw [gilbreathDiff_succ]; simp [gilbreathDiff_zero]

theorem gilbreathDiff_one_two : gilbreathDiff 1 2 = 2 := by
  rw [gilbreathDiff_succ]; simp [gilbreathDiff_zero]

theorem gilbreathDiff_one_three : gilbreathDiff 1 3 = 4 := by
  rw [gilbreathDiff_succ]; simp [gilbreathDiff_zero]

/-- Row `2` starts with `|2 - 1| = 1`. -/
theorem gilbreathDiff_two_zero : gilbreathDiff 2 0 = 1 := by
  rw [gilbreathDiff_succ, gilbreathDiff_one_zero, gilbreathDiff_one_one]; simp

theorem gilbreathDiff_two_one : gilbreathDiff 2 1 = 0 := by
  rw [gilbreathDiff_succ, gilbreathDiff_one_one, gilbreathDiff_one_two]; simp

theorem gilbreathDiff_two_two : gilbreathDiff 2 2 = 2 := by
  rw [gilbreathDiff_succ, gilbreathDiff_one_two, gilbreathDiff_one_three]; simp

/-- Row `3` starts with `|0 - 1| = 1`. -/
theorem gilbreathDiff_three_zero : gilbreathDiff 3 0 = 1 := by
  rw [gilbreathDiff_succ, gilbreathDiff_two_zero, gilbreathDiff_two_one]; simp

theorem gilbreathDiff_three_one : gilbreathDiff 3 1 = 2 := by
  rw [gilbreathDiff_succ, gilbreathDiff_two_one, gilbreathDiff_two_two]; simp

/-- Row `4` starts with `|2 - 1| = 1`. -/
theorem gilbreathDiff_four_zero : gilbreathDiff 4 0 = 1 := by
  rw [gilbreathDiff_succ, gilbreathDiff_three_zero, gilbreathDiff_three_one]; simp

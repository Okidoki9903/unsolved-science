import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality

/-!
# Are All Fermat Numbers Square-Free? (MATH-10426)

Formalization of the open question whether every Fermat number is square-free.

- **Sources:**
  - Wikipedia, Fermat number: <https://en.wikipedia.org/wiki/Fermat_number>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - OEIS A000215 (Fermat numbers): <https://oeis.org/A000215>
  - DeepMind formal-conjectures, `Wikipedia/Fermat.lean`
    (`exists_fermat_not_squarefree`):
    <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Fermat.lean>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks that
  `F 0, …, F 6` are square-free. It does not settle `AllFermatNumbersSquarefree`.
- **Definition:** The `n`-th Fermat number is `Nat.fermatNumber n = 2^(2^n) + 1`,
  for every `n : ℕ` (so `F 0 = 3`). A natural number is square-free when no
  perfect square other than `1` divides it (`Squarefree`).
-/

/-- The catalog question (MATH-10426): every Fermat number is square-free. -/
def AllFermatNumbersSquarefree : Prop :=
  ∀ n : ℕ, Squarefree (Nat.fermatNumber n)

/-- The negated form used by formal-conjectures: some Fermat number is not square-free.
It holds exactly when `AllFermatNumbersSquarefree` fails. -/
def ExistsFermatNotSquarefree : Prop :=
  ∃ n : ℕ, ¬ Squarefree (Nat.fermatNumber n)

theorem existsFermatNotSquarefree_iff_not_all :
    ExistsFermatNotSquarefree ↔ ¬ AllFermatNumbersSquarefree := by
  simp [ExistsFermatNotSquarefree, AllFermatNumbersSquarefree]

theorem fermatNumber_zero : Nat.fermatNumber 0 = 3 := by norm_num [Nat.fermatNumber]
theorem fermatNumber_one : Nat.fermatNumber 1 = 5 := by norm_num [Nat.fermatNumber]
theorem fermatNumber_two : Nat.fermatNumber 2 = 17 := by norm_num [Nat.fermatNumber]
theorem fermatNumber_three : Nat.fermatNumber 3 = 257 := by norm_num [Nat.fermatNumber]
theorem fermatNumber_four : Nat.fermatNumber 4 = 65537 := by norm_num [Nat.fermatNumber]

/-- Euler's factorization `F 5 = 641 * 6700417`. -/
theorem fermatNumber_five : Nat.fermatNumber 5 = 641 * 6700417 := by
  norm_num [Nat.fermatNumber]

theorem fermatNumber_six : Nat.fermatNumber 6 = 274177 * 67280421310721 := by
  norm_num [Nat.fermatNumber]

theorem prime_fermatNumber_zero : Nat.Prime (Nat.fermatNumber 0) := by
  rw [fermatNumber_zero]; norm_num

theorem prime_fermatNumber_one : Nat.Prime (Nat.fermatNumber 1) := by
  rw [fermatNumber_one]; norm_num

theorem prime_fermatNumber_two : Nat.Prime (Nat.fermatNumber 2) := by
  rw [fermatNumber_two]; norm_num

theorem prime_fermatNumber_three : Nat.Prime (Nat.fermatNumber 3) := by
  rw [fermatNumber_three]; norm_num

theorem prime_fermatNumber_four : Nat.Prime (Nat.fermatNumber 4) := by
  rw [fermatNumber_four]; norm_num

theorem squarefree_fermatNumber_zero : Squarefree (Nat.fermatNumber 0) :=
  prime_fermatNumber_zero.squarefree

theorem squarefree_fermatNumber_one : Squarefree (Nat.fermatNumber 1) :=
  prime_fermatNumber_one.squarefree

theorem squarefree_fermatNumber_two : Squarefree (Nat.fermatNumber 2) :=
  prime_fermatNumber_two.squarefree

theorem squarefree_fermatNumber_three : Squarefree (Nat.fermatNumber 3) :=
  prime_fermatNumber_three.squarefree

theorem squarefree_fermatNumber_four : Squarefree (Nat.fermatNumber 4) :=
  prime_fermatNumber_four.squarefree

/-- A product of two distinct primes is square-free. -/
theorem squarefree_mul_distinct_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Squarefree (p * q) := by
  rw [Nat.squarefree_mul_iff]
  refine ⟨(Nat.coprime_primes hp hq).2 hpq, hp.squarefree, hq.squarefree⟩

/-- `F 5` is composite but square-free: its two prime factors are distinct. -/
theorem squarefree_fermatNumber_five : Squarefree (Nat.fermatNumber 5) := by
  rw [fermatNumber_five]
  exact squarefree_mul_distinct_primes (by norm_num) (by norm_num) (by norm_num)

theorem not_prime_fermatNumber_five : ¬ Nat.Prime (Nat.fermatNumber 5) := by
  rw [fermatNumber_five]; norm_num

/-- `67280421310721` is prime, by a Lucas certificate: `3` is a primitive root, and the
prime factors of `67280421310720` are `2, 5, 47, 373, 2998279`. The last factor and the
factors arising from it are certified in turn. -/
theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 5, 47, 373, 2998279] },
    .lucas { root := 3, primeFactors := [2, 3, 166571] },
    .lucas { root := 2, primeFactors := [2, 5, 16657] },
    .lucas { root := 5, primeFactors := [2, 3, 347] }])

/-- `F 6` is composite but square-free: its two prime factors are distinct. -/
theorem squarefree_fermatNumber_six : Squarefree (Nat.fermatNumber 6) := by
  rw [fermatNumber_six]
  exact squarefree_mul_distinct_primes (by norm_num) prime_67280421310721 (by norm_num)

theorem not_prime_fermatNumber_six : ¬ Nat.Prime (Nat.fermatNumber 6) := by
  rw [fermatNumber_six]; norm_num

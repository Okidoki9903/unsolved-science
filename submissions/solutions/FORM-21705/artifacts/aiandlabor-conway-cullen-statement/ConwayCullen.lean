import Mathlib

/-!
# Conway's supposition on Cullen numbers with prime index (FORM-21705)

The Cullen number with index `n` is `C_n = n * 2^n + 1`. Conway's supposition, as discussed by
Bolotin (2016), asks whether there exists a prime `p` such that `C_p` is also prime.

This is distinct from the question whether there are infinitely many Cullen primes (MATH-10433):
a single Cullen prime with prime index would answer the present question affirmatively, and
infinitely many Cullen primes with composite indices would not.

* **Sources:**
  - A. Bolotin, An Example of the Application of Provability Logic to Unsolved Problems in Number
    Theory: The Cullen Numbers and Conway's Supposition (2016):
    <https://doi.org/10.9734/bjmcs/2016/27581>
  - Wikipedia, Cullen number: <https://en.wikipedia.org/wiki/Cullen_number>
  - OEIS A005849: <https://oeis.org/A005849>
* **Author:** AIandLabor
* **Status:** Open problem. This file defines the statement and proves elementary properties.
  It does not settle the problem.
-/

namespace ConwayCullen

/-- The Cullen number `C_n = n * 2^n + 1`. -/
def cullen (n : ℕ) : ℕ := n * 2 ^ n + 1

/-- Is there a prime `p` for which the Cullen number `C_p` is prime? -/
def ConwayCullenProblem : Prop :=
  ∃ p : ℕ, p.Prime ∧ (cullen p).Prime

/-! ### Sanity checks -/

/-- The first Cullen number is prime, but its index is not prime. -/
theorem cullen_one : (cullen 1).Prime ∧ ¬ Nat.Prime 1 := by
  norm_num [cullen]

/-- Neither of the first two primes gives a prime Cullen number. -/
theorem cullen_two_three : ¬ (cullen 2).Prime ∧ ¬ (cullen 3).Prime := by
  norm_num [cullen]

/-- Every Cullen number with positive index is odd and greater than one. -/
theorem cullen_odd_and_gt_one {n : ℕ} (hn : 0 < n) :
    Odd (cullen n) ∧ 1 < cullen n := by
  have hpow : 0 < 2 ^ n := by positivity
  have hprod : 0 < n * 2 ^ n := Nat.mul_pos hn hpow
  have heven : Even (n * 2 ^ n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    refine ⟨(k + 1) * 2 ^ k, ?_⟩
    rw [pow_succ, Nat.succ_eq_add_one]
    ring
  exact ⟨heven.add_one, by unfold cullen; omega⟩

end ConwayCullen

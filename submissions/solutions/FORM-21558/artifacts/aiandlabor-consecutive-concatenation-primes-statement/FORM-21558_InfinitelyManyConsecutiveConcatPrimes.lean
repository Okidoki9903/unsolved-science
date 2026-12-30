import Mathlib

/-!
# Primes among decimal concatenations of consecutive integers (FORM-21558)

Problem ID: FORM-21558
Source: https://doi.org/10.5281/zenodo.8852
Author: AIandLabor

Item 1, page 3, of the source asks how many primes occur among the decimal concatenations 1, 12, 123, 1234, … . This file records the question whether infinitely many of these concatenations are prime.

This is an open question; this file records the statement and does not settle it.
-/

/-- The decimal concatenation of the positive integers from 1 through n.
The value at n = 0 is the empty auxiliary value 0. -/
def consecutiveConcat : ℕ → ℕ
  | 0 => 0
  | n + 1 => consecutiveConcat n * 10 ^ (Nat.log 10 (n + 1) + 1) + (n + 1)

/-- Infinitely many decimal concatenations of 1 through n are prime. -/
def InfinitelyManyConsecutiveConcatPrimes : Prop :=
  {n : ℕ | 1 ≤ n ∧ (consecutiveConcat n).Prime}.Infinite

/-- The concatenation up to n + 1 is nonzero and ends with the appended integer. -/
theorem consecutiveConcat_succ_pos (n : ℕ) : 0 < consecutiveConcat (n + 1) := by
  simp only [consecutiveConcat]
  omega

/-- Appending a multiple of 10 gives a number divisible by 10. -/
theorem consecutiveConcat_dvd_ten (n : ℕ) (h : 10 ∣ n + 1) :
    10 ∣ consecutiveConcat (n + 1) := by
  simp only [consecutiveConcat]
  apply Nat.dvd_add
  · apply Dvd.dvd.mul_left
    exact dvd_pow_self 10 (Nat.succ_ne_zero _)
  · exact h

/-- No concatenation ending in a multiple of 10 greater than or equal to 10 is prime. -/
theorem consecutiveConcat_not_prime_of_ten (n : ℕ) (h : 10 ∣ n + 1) :
    ¬ (consecutiveConcat (n + 1)).Prime := by
  intro hp
  have hd := consecutiveConcat_dvd_ten n h
  have hn : 10 ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) h
  have hpow : 0 < 10 ^ (Nat.log 10 (n + 1) + 1) := by positivity
  have hprev : 0 < consecutiveConcat n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact consecutiveConcat_succ_pos m
  have hmul : 0 < consecutiveConcat n * 10 ^ (Nat.log 10 (n + 1) + 1) :=
    Nat.mul_pos hprev hpow
  have hbig : 10 < consecutiveConcat (n + 1) := by
    change 10 < consecutiveConcat n * 10 ^ (Nat.log 10 (n + 1) + 1) + (n + 1)
    omega
  rcases hp.eq_one_or_self_of_dvd 10 hd with h1 | h2 <;> omega

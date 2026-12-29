import Mathlib

/-!
# Waring's Problem (MATH-10335)
Source: https://en.wikipedia.org/wiki/Waring%27s_problem
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- Predicate: n is a sum of at most s k-th powers. -/
def IsSumOfPowers (k s n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ s ∧ (l.map (fun a => a ^ k)).sum = n

/-- g(k) is the smallest s such that every n is a sum of at most s k-th powers. -/
noncomputable def waringG (k : ℕ) : ℕ :=
  sInf {s : ℕ | ∀ n, IsSumOfPowers k s n}

/-- G(k) is the smallest s such that for sufficiently large n, n is a sum of at most s k-th powers. -/
noncomputable def waringBigG (k : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ N, ∀ n ≥ N, IsSumOfPowers k s n}

/-- The open problem of determining the values of g(k) and G(k). -/
def WaringFunctionValues (k g G : ℕ) : Prop :=
  2 ≤ k ∧ waringG k = g ∧ waringBigG k = G

/-- Monotonicity: if n is a sum of s powers, it is a sum of s+1 powers. -/
theorem waring_monotonic (k s n : ℕ) : IsSumOfPowers k s n → IsSumOfPowers k (s + 1) n := by
  rintro ⟨l, h1, h2⟩
  exact ⟨l, Nat.le_succ_of_le h1, h2⟩

/-- Every natural number is a sum of that many first powers, using only ones. -/
theorem waring_first_power (n : ℕ) : IsSumOfPowers 1 n n := by
  refine ⟨List.replicate n 1, by simp, ?_⟩
  simp

/-- Every k-th power can be represented by a single summand. -/
theorem waring_single_power (k a : ℕ) : IsSumOfPowers k 1 (a ^ k) := by
  exact ⟨[a], by simp, by simp⟩

/-- If n is a sum of s powers, it is a sum of s+m powers. -/
theorem waring_add_monotonic (k s m n : ℕ) : IsSumOfPowers k s n → IsSumOfPowers k (s + m) n := by
  rintro ⟨l, h1, h2⟩
  exact ⟨l, Nat.le_add_right_of_le h1, h2⟩

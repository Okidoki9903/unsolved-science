import Mathlib

/-!
# Sárközy's conjecture on additive decompositions of smooth numbers (FORM-21539)

For `0 < ε < 1`, let `F_ε` be the set of positive integers `n` all of whose prime factors are at
most `n^ε`. Sárközy's Conjecture A states that if `F'` is any set of positive integers that agrees
with `F_ε` on all sufficiently large integers, then `F'` cannot be written as `A + B` where
`A` and `B` are sets of positive integers, each with at least two elements.

The ternary analogue is known for sufficiently small `ε`, and binary results are known for much
smaller smoothness bounds. The statement below is the binary conjecture for every `0 < ε < 1`.

* **Sources:**
  - A. Sárközy, Unsolved problems in number theory, Period. Math. Hungar. 42 (2001):
    <https://doi.org/10.1023/a:1015236305093>
  - K. Győry, L. Hajdu, A. Sárközy, On additive and multiplicative decompositions of sets of
    integers with restricted prime factors, I: <https://arxiv.org/abs/2006.15307>
* **Author:** AIandLabor
* **Status:** Open problem. This file defines the statement and proves elementary properties.
  It does not settle the problem.
-/

namespace SarkozySmooth

/-- Positive integers whose prime factors are all at most `n ^ ε`. -/
def Smooth (ε : ℝ) : Set ℕ :=
  {n | 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ (n : ℝ) ^ ε}

/-- Two sets agree on all sufficiently large natural numbers. -/
def AgreesEventually (A B : Set ℕ) : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, K ≤ n → (n ∈ A ↔ n ∈ B)

/-- The sumset `A + B`. -/
def sumset (A B : Set ℕ) : Set ℕ :=
  {n | ∃ a ∈ A, ∃ b ∈ B, a + b = n}

/-- `S` is the sum of two sets of positive integers, each containing at least two elements. -/
def HasNontrivialDecomposition (S : Set ℕ) : Prop :=
  ∃ A B : Set ℕ,
    (∀ a ∈ A, 0 < a) ∧ (∀ b ∈ B, 0 < b) ∧
    A.Nontrivial ∧ B.Nontrivial ∧ S = sumset A B

/-- Sárközy's Conjecture A: for every `0 < ε < 1`, no finite modification of the set of
`n^ε`-smooth positive integers is a nontrivial sumset. -/
def SarkozySmoothConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ F' : Set ℕ, (∀ n ∈ F', 0 < n) → AgreesEventually F' (Smooth ε) →
      ¬ HasNontrivialDecomposition F'

/-! ### Sanity checks -/

/-- The integer `1` belongs to every such set of smooth numbers. -/
theorem one_mem_smooth (ε : ℝ) : 1 ∈ Smooth ε := by
  refine ⟨Nat.zero_lt_one, ?_⟩
  intro p hp hdiv
  exact (hp.not_dvd_one hdiv).elim

/-- Increasing the smoothness exponent enlarges the set. -/
theorem smooth_mono {ε δ : ℝ} (h : ε ≤ δ) : Smooth ε ⊆ Smooth δ := by
  intro n hn
  refine ⟨hn.1, ?_⟩
  intro p hp hdiv
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
  exact (hn.2 p hp hdiv).trans (Real.rpow_le_rpow_of_exponent_le hn1 h)

/-- For `ε < 1`, no prime is `n^ε`-smooth. -/
theorem prime_not_mem_smooth {ε : ℝ} (hε : ε < 1) {p : ℕ} (hp : p.Prime) :
    p ∉ Smooth ε := by
  intro h
  have hle := h.2 p hp (dvd_refl p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlt : (p : ℝ) ^ ε < (p : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_left_iff hp1 |>.mpr hε
  rw [Real.rpow_one] at hlt
  exact (not_lt_of_ge hle) hlt

/-- The requirement that both summands have at least two elements excludes trivial shifts:
adding the singleton `{1}` translates the set. -/
theorem sumset_singleton (A : Set ℕ) :
    sumset A {1} = {n | ∃ a ∈ A, a + 1 = n} := by
  ext n
  simp [sumset]

end SarkozySmooth

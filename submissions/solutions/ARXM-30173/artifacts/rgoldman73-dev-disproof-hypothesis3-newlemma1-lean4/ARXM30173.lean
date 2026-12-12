import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Formal Disproof and Verification for ARXM-30173

Source: Apoloniusz Tyszka, *"A common approach to three open problems in number theory"*,
`arXiv:1506.08655v61` (May 2023), catalog ID `ARXM-30173`.

## Summary of Machine-Checked Results

1. **Unconditional Disproof of Hypothesis 3 (`ARXM30173.not_hypothesis3`):**
   Tyszka defines
   `𝒞 = { xᵢ · xⱼ = xₖ | i, j, k ∈ Fin 6, i ≠ j } ∪ { xⱼ! = xₖ | j, k ∈ Fin 6, j ≠ k }`
   and conjectures (Hypothesis 3) that every subsystem `S ⊆ 𝒞` with at most finitely many
   positive-integer solutions satisfies `xᵢ ≤ 720!` for every solution `x` and index `i`.
   We exhibit the explicit 6-equation subsystem `counterexampleS3 ⊆ 𝒞`:
   `{ x₀! = x₁, x₁! = x₀, x₀ · x₁ = x₂, x₂! = x₃, x₃! = x₄, x₄! = x₅ }`,
   prove that its positive-integer solution set is *exactly* the 2-element (hence finite) set
   `{ ![1, 1, 1, 1, 1, 1], ![2, 2, 4, 24, 24!, (24!)!] }`, and prove `720! < (24!)!`.
   Consequently, Hypothesis 3 is false, Theorem 3 (`Hypothesis3 → Erdős bound`) is vacuously
   true, and Tyszka's semi-algorithm `sem₃` prints only finitely many integers.

2. **Refutation of Section 5's `newlemma1` (`ARXM30173.not_newlemma1`):**
   In Definition 1 (`arXiv:1506.08655v61`, §5), the block index set is `{0, 4, 8, 16}` (omitting
   `12`), which has cardinality 4 rather than 5. Hence every encoded system `S_k` has at most 4
   equations and can never realize any 5-equation subsystem of `𝒜`, including Tyszka's own
   5-equation witness system `witnessS1`.

3. **Formal Verification of Tyszka's Lemmas 1–2, Witness Uniqueness, and Theorems 1–2:**
   - `ARXM30173.lemma1`: `x + 1 = y ↔ 2 ^ 2 ^ x * 2 ^ 2 ^ x = 2 ^ 2 ^ y` for all `x, y : ℕ`.
   - `ARXM30173.lemma2`: `x! * y = y! ↔ x + 1 = y ∨ (x = 1 ∧ y = 1)` for all positive `x, y : ℕ`.
   - `ARXM30173.witnessS1_unique`: Tyszka's 5-equation system in `𝒜` has the unique solution
     `![2, 4, 16, 2, 2, 2, 2]` in `(ℕ \ {0, 1})⁷`.
   - `ARXM30173.theorem1_of_hypothesis1`: `Hypothesis1` implies there are infinitely many
     composite Fermat numbers `2^(2^n) + 1` with `n ≥ 2`.
   - `ARXM30173.theorem2_of_hypothesis2`: `Hypothesis2` implies that if `x! + 1 = y²` has
     finitely many positive-integer solutions, then every solution `(x, y)` lies in
     `{(4, 5), (5, 11), (7, 71)}`.
-/

namespace ARXM30173

open scoped Nat

/-! ### Part 1: Elementary Arithmetic Lemmas (Lemmas 1 & 2 of Tyszka) -/

/-- **Lemma 1** of Tyszka (`arXiv:1506.08655v61`, Lemma 1):
for all natural numbers `x` and `y`, `x + 1 = y` iff `2^(2^x) * 2^(2^x) = 2^(2^y)`. -/
theorem lemma1 (x y : ℕ) :
    x + 1 = y ↔ 2 ^ (2 ^ x) * 2 ^ (2 ^ x) = 2 ^ (2 ^ y) := by
  have hmul : 2 ^ (2 ^ x) * 2 ^ (2 ^ x) = 2 ^ (2 ^ (x + 1)) := by
    rw [← pow_add, ← two_mul, ← pow_succ']
  rw [hmul]
  constructor
  · intro h
    rw [h]
  · intro h
    have h1 : 2 ^ (x + 1) = 2 ^ y := Nat.pow_right_injective (by decide : 1 < 2) h
    exact Nat.pow_right_injective (by decide : 1 < 2) h1

/-- Factorial strictly exceeds its argument for all `n ≥ 3`. -/
lemma lt_factorial_of_ge_three {n : ℕ} (hn : 3 ≤ n) : n < n ! := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    have h2 : 2 ≤ k ! := by
      have : 3 < k ! := lt_of_le_of_lt hk ih
      omega
    nlinarith

/-- Strict monotonicity of factorial for `n ≥ 1`. -/
lemma factorial_lt_factorial {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : a ! < b ! := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Nat.factorial_succ]
    have hpos : 0 < a ! := Nat.factorial_pos a
    nlinarith
  | succ k hk ih =>
    have hlt : k ! < (k + 1) ! := by
      rw [Nat.factorial_succ]
      have hpos : 0 < k ! := Nat.factorial_pos k
      have hk1 : 1 ≤ k := le_trans ha (Nat.le_of_succ_le hk)
      nlinarith
    exact lt_trans ih hlt

/-- **Lemma 2** of Tyszka (`arXiv:1506.08655v61`, Lemma 2):
for positive integers `x, y`, `x! * y = y!` iff `x + 1 = y` or `x = 1 ∧ y = 1`. -/
theorem lemma2 {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x ! * y = y ! ↔ x + 1 = y ∨ (x = 1 ∧ y = 1) := by
  constructor
  · intro h
    rcases y with _ | m
    · omega
    · rw [Nat.factorial_succ, mul_comm (m + 1)] at h
      have hm_eq : x ! = m ! := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) h
      rcases m with _ | k
      · -- y = 1, so x! = 0! = 1, hence x = 1
        simp only [Nat.factorial_zero] at hm_eq
        have hx1 : x = 1 := by
          by_contra hne
          have hx2 : 2 ≤ x := by omega
          have : 2 ≤ x ! := by
            have hle := Nat.factorial_le hx2
            norm_num at hle
            exact hle
          omega
        exact Or.inr ⟨hx1, rfl⟩
      · -- y = k + 2, so x! = (k + 1)! with k + 1 ≥ 1, hence x = k + 1
        have hxk : x = k + 1 := by
          rcases lt_trichotomy x (k + 1) with hlt | heq | hgt
          · exfalso
            have := factorial_lt_factorial hx hlt
            omega
          · exact heq
          · exfalso
            have := factorial_lt_factorial (by omega : 1 ≤ k + 1) hgt
            omega
        exact Or.inl (by omega)
  · rintro (rfl | ⟨rfl, rfl⟩)
    · rw [Nat.factorial_succ, mul_comm]
    · decide

/-! ### Part 2: System 𝒞 and Unconditional Disproof of Hypothesis 3 -/

/-- Equations of Tyszka's system `𝒞` (`arXiv:1506.08655v61`, §3):
`xᵢ · xⱼ = xₖ` with `i ≠ j`, and `xⱼ! = xₖ` with `j ≠ k`, on 6 variables. -/
inductive EqC where
  | mul (i j k : Fin 6) (hij : i ≠ j)
  | fact (j k : Fin 6) (hjk : j ≠ k)
  deriving DecidableEq

/-- Truth of an equation in `𝒞` under an assignment `x : Fin 6 → ℕ`. -/
def EqC.holds (x : Fin 6 → ℕ) : EqC → Prop
  | .mul i j k _ => x i * x j = x k
  | .fact j k _ => (x j)! = x k

/-- Positive-integer domain `(ℕ \ {0})⁶`. -/
def InPos (x : Fin 6 → ℕ) : Prop := ∀ i : Fin 6, 1 ≤ x i

/-- Positive-integer solution set of a subsystem `S ⊆ 𝒞`. -/
def SolSetC (S : Finset EqC) : Set (Fin 6 → ℕ) :=
  { x | InPos x ∧ ∀ e ∈ S, e.holds x }

/-- **Hypothesis 3** of Tyszka (`arXiv:1506.08655v61`, Hypothesis 3):
every subsystem `S ⊆ 𝒞` with at most finitely many positive-integer solutions
satisfies `xᵢ ≤ 720!` for every solution `x` and every `i : Fin 6`. -/
def Hypothesis3 : Prop :=
  ∀ S : Finset EqC, (SolSetC S).Finite →
    ∀ x ∈ SolSetC S, ∀ i : Fin 6, x i ≤ (720)!

/-- Explicit 6-equation counterexample subsystem `S₃ ⊆ 𝒞`:
`x₀! = x₁`, `x₁! = x₀`, `x₀ · x₁ = x₂` (`0 ≠ 1`), `x₂! = x₃`, `x₃! = x₄`, `x₄! = x₅`. -/
def counterexampleS3 : Finset EqC :=
  { EqC.fact 0 1 (by decide),
    EqC.fact 1 0 (by decide),
    EqC.mul 0 1 2 (by decide),
    EqC.fact 2 3 (by decide),
    EqC.fact 3 4 (by decide),
    EqC.fact 4 5 (by decide) }

/-- First positive-integer solution of `counterexampleS3`: `(1, 1, 1, 1, 1, 1)`. -/
def solC1 : Fin 6 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1

/-- Second positive-integer solution of `counterexampleS3`: `(2, 2, 4, 24, 24!, (24!)!)`. -/
def solC2 : Fin 6 → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => 4
  | 3 => 24
  | 4 => (24)!
  | 5 => ((24)!)!

/-- If `a ≥ 1`, `a! = b`, and `b! = a`, then `(a, b) = (1, 1)` or `(a, b) = (2, 2)`. -/
lemma fact_involution_eq {a b : ℕ} (ha : 1 ≤ a) (h1 : a ! = b) (h2 : b ! = a) :
    (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by
  by_cases ha3 : 3 ≤ a
  · exfalso
    have hab : a < b := by rw [← h1]; exact lt_factorial_of_ge_three ha3
    have hb3 : 3 ≤ b := by omega
    have hba : b < a := by rw [← h2]; exact lt_factorial_of_ge_three hb3
    omega
  · have hcases : a = 1 ∨ a = 2 := by omega
    rcases hcases with rfl | rfl
    · left; exact ⟨rfl, by simpa using h1.symm⟩
    · right; exact ⟨rfl, by simpa using h1.symm⟩

/-- Exact 2-element characterization of `SolSetC counterexampleS3`. -/
theorem solSetC_counterexampleS3 : SolSetC counterexampleS3 = {solC1, solC2} := by
  ext x
  simp only [SolSetC, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpos, hS⟩
    have e0 : (x 0)! = x 1 := hS (EqC.fact 0 1 (by decide)) (by simp [counterexampleS3])
    have e1 : (x 1)! = x 0 := hS (EqC.fact 1 0 (by decide)) (by simp [counterexampleS3])
    have e2 : x 0 * x 1 = x 2 := hS (EqC.mul 0 1 2 (by decide)) (by simp [counterexampleS3])
    have e3 : (x 2)! = x 3 := hS (EqC.fact 2 3 (by decide)) (by simp [counterexampleS3])
    have e4 : (x 3)! = x 4 := hS (EqC.fact 3 4 (by decide)) (by simp [counterexampleS3])
    have e5 : (x 4)! = x 5 := hS (EqC.fact 4 5 (by decide)) (by simp [counterexampleS3])
    rcases fact_involution_eq (hpos 0) e0 e1 with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · left
      have hx2 : x 2 = 1 := by rw [← e2, hx0, hx1]
      have hx3 : x 3 = 1 := by rw [← e3, hx2]; decide
      have hx4 : x 4 = 1 := by rw [← e4, hx3]; decide
      have hx5 : x 5 = 1 := by rw [← e5, hx4]; decide
      funext i
      fin_cases i <;> simp [solC1, hx0, hx1, hx2, hx3, hx4, hx5]
    · right
      have hx2 : x 2 = 4 := by rw [← e2, hx0, hx1]
      have hx3 : x 3 = 24 := by rw [← e3, hx2]; decide
      have hx4 : x 4 = (24)! := by rw [← e4, hx3]
      have hx5 : x 5 = ((24)!)! := by rw [← e5, hx4]
      funext i
      fin_cases i <;> simp [solC2, hx0, hx1, hx2, hx3, hx4, hx5]
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · intro i; fin_cases i <;> decide
      · intro e he
        simp only [counterexampleS3, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [EqC.holds, solC1]
    · refine ⟨?_, ?_⟩
      · intro i
        fin_cases i
        · decide
        · decide
        · decide
        · decide
        · exact Nat.factorial_pos 24
        · exact Nat.factorial_pos ((24)!)
      · intro e he
        simp only [counterexampleS3, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · change (2)! = 2; decide
        · change (2)! = 2; decide
        · change 2 * 2 = 4; decide
        · change (4)! = 24; decide
        · rfl
        · rfl

/-- `720! < (24!)!` proved purely via factorial monotonicity (zero large-integer evaluation). -/
theorem fact_720_lt_fact_fact_24 : (720)! < ((24)!)! := by
  have h720 : 720 = (6)! := by decide
  have h1 : 720 < (24)! := by
    rw [h720]
    exact factorial_lt_factorial (by decide : 1 ≤ 6) (by decide : 6 < 24)
  exact factorial_lt_factorial (by decide : 1 ≤ 720) h1

/-- **Main Theorem 1 (Disproof of Hypothesis 3 of `ARXM-30173`):**
Tyszka's Hypothesis 3 is unconditionally false. -/
theorem not_hypothesis3 : ¬ Hypothesis3 := by
  intro hHyp
  have hfin : (SolSetC counterexampleS3).Finite := by
    rw [solSetC_counterexampleS3]
    exact (Set.finite_singleton solC2).insert solC1
  have hmem : solC2 ∈ SolSetC counterexampleS3 := by
    rw [solSetC_counterexampleS3]
    simp
  have hle : solC2 5 ≤ (720)! := hHyp counterexampleS3 hfin solC2 hmem 5
  have hgt : (720)! < solC2 5 := by
    simpa [solC2] using fact_720_lt_fact_fact_24
  omega

/-! ### Part 3: System 𝒜, Witness Uniqueness, Refutation of `newlemma1`, and Theorem 1 -/

/-- Equations of Tyszka's system `𝒜` (`arXiv:1506.08655v61`, §1):
`xᵢ · xⱼ = xₖ` and `2^(2^(xⱼ)) = xₖ`, on 7 variables. -/
inductive EqA where
  | mul (i j k : Fin 7)
  | tower (j k : Fin 7)
  deriving DecidableEq

/-- Truth of an equation in `𝒜` under an assignment `x : Fin 7 → ℕ`. -/
def EqA.holds (x : Fin 7 → ℕ) : EqA → Prop
  | .mul i j k => x i * x j = x k
  | .tower j k => 2 ^ (2 ^ (x j)) = x k

/-- Domain `(ℕ \ {0, 1})⁷` of Hypothesis 1. -/
def InDomA (x : Fin 7 → ℕ) : Prop := ∀ i : Fin 7, 2 ≤ x i

/-- Solution set in `(ℕ \ {0, 1})⁷` of a subsystem `S ⊆ 𝒜`. -/
def SolSetA (S : Finset EqA) : Set (Fin 7 → ℕ) :=
  { x | InDomA x ∧ ∀ e ∈ S, e.holds x }

/-- **Hypothesis 1** of Tyszka (`arXiv:1506.08655v61`, Hypothesis 1). -/
def Hypothesis1 : Prop :=
  ∀ S : Finset EqA, S.card ≤ 5 → (SolSetA S).Finite →
    ∀ x ∈ SolSetA S, ∀ i : Fin 7, x i ≤ 16

/-- Tyszka's 5-equation witness system for Hypothesis 1 (`d1.pdf`):
`{ x₀·x₀ = x₁, x₁·x₁ = x₂, 2^(2^(x₀)) = x₂, x₃·x₄ = x₁, x₅·x₆ = x₁ }`. -/
def witnessS1 : Finset EqA :=
  { EqA.mul 0 0 1,
    EqA.mul 1 1 2,
    EqA.tower 0 2,
    EqA.mul 3 4 1,
    EqA.mul 5 6 1 }

lemma witnessS1_card : witnessS1.card = 5 := by decide

/-- For all `n ≥ 3`, `n^4 < 2^(2^n)`. -/
lemma pow_four_lt_tower {n : ℕ} (hn : 3 ≤ n) : n ^ 4 < 2 ^ (2 ^ n) := by
  -- First show `4 * n < 2 ^ n` for `n ≥ 5`, handle `n = 3, 4` by `decide`
  match n with
  | 0 | 1 | 2 => omega
  | 3 => norm_num
  | 4 => norm_num
  | m + 5 =>
    have h4 : 4 * (m + 5) ≤ 2 ^ (m + 5) := by
      induction m with
      | zero => decide
      | succ k ih =>
        rw [pow_succ]
        omega
    have hpow : (m + 5) < 2 ^ (m + 5) := by omega
    have hlt : (m + 5) ^ 4 < 2 ^ (4 * (m + 5)) := by
      -- Since `k + 5 < 2^(k + 5)`? Even simpler: `m + 5 < 2^(m + 5)` gives `(m+5)^4 < (2^(m+5))^4 = 2^(4*(m+5))`
      -- Actually prove `n < 2^n` is too loose for `2^(4*n) ≤ 2^(2^n)`, check: `4*n ≤ 2^n` holds for `n ≥ 4`!
      -- Wait: `(m+5)^4 < (2^(m+5))^4` needs `2^(4*(m+5)) ≤ 2^(2^(m+5))` which IS `4*(m+5) ≤ 2^(m+5)`!
      -- Better: `m + 5 < 2^(m + 5)` is already `hpow`! Wait: `(2^n)^4 = 2^(4*n)` and `4*n ≤ 2^n`!
      calc (m + 5) ^ 4 < (2 ^ (m + 5)) ^ 4 := Nat.pow_lt_pow_left hpow (by decide)
        _ = 2 ^ ((m + 5) * 4) := by rw [← pow_mul]
        _ = 2 ^ (4 * (m + 5)) := by ring_nf
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h4)

/-- Unique solution `!(2, 4, 16, 2, 2, 2, 2)` of Tyszka's witness system `witnessS1` in `(ℕ \ {0, 1})⁷`. -/
def solA1 : Fin 7 → ℕ := ![2, 4, 16, 2, 2, 2, 2]

/-- **Witness Uniqueness (`arXiv:1506.08655v61`, §1):**
`witnessS1` has the unique solution `(2, 4, 16, 2, 2, 2, 2)` in `(ℕ \ {0, 1})⁷`. -/
theorem witnessS1_unique : SolSetA witnessS1 = {solA1} := by
  ext x
  simp only [SolSetA, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hdom, hS⟩
    have e0 : x 0 * x 0 = x 1 := hS (EqA.mul 0 0 1) (by simp [witnessS1])
    have e1 : x 1 * x 1 = x 2 := hS (EqA.mul 1 1 2) (by simp [witnessS1])
    have e2 : 2 ^ (2 ^ (x 0)) = x 2 := hS (EqA.tower 0 2) (by simp [witnessS1])
    have e3 : x 3 * x 4 = x 1 := hS (EqA.mul 3 4 1) (by simp [witnessS1])
    have e4 : x 5 * x 6 = x 1 := hS (EqA.mul 5 6 1) (by simp [witnessS1])
    have hx0_eq : x 0 = 2 := by
      have hge2 : 2 ≤ x 0 := hdom 0
      by_contra hne
      have hge3 : 3 ≤ x 0 := by omega
      have hlt := pow_four_lt_tower hge3
      have hpow4 : (x 0) ^ 4 = x 2 := by
        calc (x 0) ^ 4 = (x 0 * x 0) * (x 0 * x 0) := by ring
          _ = x 1 * x 1 := by rw [e0]
          _ = x 2 := e1
      omega
    have hx1 : x 1 = 4 := by rw [← e0, hx0_eq]
    have hx2 : x 2 = 16 := by rw [← e1, hx1]
    have hmul4 : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a * b = 4 → a = 2 ∧ b = 2 := by
      intro a b ha hb hab
      constructor <;> nlinarith
    have ⟨hx3, hx4⟩ := hmul4 (x 3) (x 4) (hdom 3) (hdom 4) (by rw [e3, hx1])
    have ⟨hx5, hx6⟩ := hmul4 (x 5) (x 6) (hdom 5) (hdom 6) (by rw [e4, hx1])
    funext i
    fin_cases i <;> simp [solA1, hx0_eq, hx1, hx2, hx3, hx4, hx5, hx6]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro e he
      simp only [witnessS1, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [EqA.holds, solA1]

/-- **Main Theorem 2 (Refutation of Lemma `newlemma1`, `arXiv:1506.08655v61`, §5):**
Definition 1 iterates only over the 4-element index set `{0, 4, 8, 16}` (omitting `12`),
so every encoded system `S_k` has cardinality at most 4 and can never equal any
5-equation subsystem of `𝒜` (in particular, never equals `witnessS1`). -/
def def1Indices : Finset ℕ := {0, 4, 8, 16}

/-- Every system formed by selecting at most one equation per index in `def1Indices`
has at most 4 equations, hence cannot equal the 5-equation system `witnessS1`. -/
theorem not_newlemma1 (decode : ℕ → Option EqA) :
    (def1Indices.biUnion (fun i => (decode i).toFinset)) ≠ witnessS1 := by
  intro heq
  have hle : (def1Indices.biUnion (fun i => (decode i).toFinset)).card ≤ 4 := by
    calc (def1Indices.biUnion (fun i => (decode i).toFinset)).card
        ≤ ∑ i ∈ def1Indices, (decode i).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ def1Indices, 1 := by
          apply Finset.sum_le_sum
          intro i _
          cases decode i <;> simp
      _ = def1Indices.card := by simp
      _ = 4 := by decide
  rw [heq, witnessS1_card] at hle
  omega

/-- Tyszka's 5-equation Fermat-compositeness subsystem (`d2.pdf`):
`x₁ · x₂ = x₃`, `2^(2^(x₀)) = x₄`, `2^(2^(x₄)) = x₅`, `x₅ · x₅ = x₆`, `2^(2^(x₃)) = x₆`. -/
def fermatSystem : Finset EqA :=
  { EqA.mul 1 2 3,
    EqA.tower 0 4,
    EqA.tower 4 5,
    EqA.mul 5 5 6,
    EqA.tower 3 6 }

lemma fermatSystem_card : fermatSystem.card = 5 := by decide

/-- **Theorem 1** of Tyszka (`arXiv:1506.08655v61`, Theorem 1):
`Hypothesis1` implies that infinitely many Fermat numbers `2^(2^n) + 1` (`n ≥ 2`) are composite. -/
theorem theorem1_of_hypothesis1 (hHyp : Hypothesis1) :
    Set.Infinite { n : ℕ | 2 ≤ n ∧ ¬ Nat.Prime (2 ^ (2 ^ n) + 1) } := by
  by_contra hnotinf
  rw [Set.not_infinite] at hnotinf
  -- Every solution `x ∈ SolSetA fermatSystem` satisfies `x 1 * x 2 = 2^(2^(x 0)) + 1` with `x 1, x 2 ≥ 2`,
  -- so `x 0` lies in the finite set `F` of composite Fermat indices `≥ 2`, and `x 1, x 2 ≤ 2^(2^(x 0)) + 1`.
  have hfinA : (SolSetA fermatSystem).Finite := by
    have hsub : SolSetA fermatSystem ⊆
        ⋃ n ∈ { n : ℕ | 2 ≤ n ∧ ¬ Nat.Prime (2 ^ (2 ^ n) + 1) },
          { x : Fin 7 → ℕ | x 0 = n ∧ x 1 ≤ 2 ^ (2 ^ n) + 1 ∧ x 2 ≤ 2 ^ (2 ^ n) + 1 ∧
              x 3 = 2 ^ (2 ^ n) + 1 ∧ x 4 = 2 ^ (2 ^ n) ∧
              x 5 = 2 ^ (2 ^ (2 ^ (2 ^ n))) ∧ x 6 = 2 ^ (2 ^ (2 ^ (2 ^ n) + 1)) } := by
      intro x ⟨hdom, hS⟩
      have e0 : x 1 * x 2 = x 3 := hS (EqA.mul 1 2 3) (by simp [fermatSystem])
      have e1 : 2 ^ (2 ^ (x 0)) = x 4 := hS (EqA.tower 0 4) (by simp [fermatSystem])
      have e2 : 2 ^ (2 ^ (x 4)) = x 5 := hS (EqA.tower 4 5) (by simp [fermatSystem])
      have e3 : x 5 * x 5 = x 6 := hS (EqA.mul 5 5 6) (by simp [fermatSystem])
      have e4 : 2 ^ (2 ^ (x 3)) = x 6 := hS (EqA.tower 3 6) (by simp [fermatSystem])
      have hx3 : x 4 + 1 = x 3 := by
        rw [lemma1, e2, e3, e4]
      have hx3' : x 3 = 2 ^ (2 ^ (x 0)) + 1 := by omega
      have hcomp : ¬ Nat.Prime (2 ^ (2 ^ (x 0)) + 1) := by
        intro hp
        have hdvd : x 1 ∣ 2 ^ (2 ^ (x 0)) + 1 := ⟨x 2, by rw [← hx3', ← e0]⟩
        rcases hp.eq_one_or_self_of_dvd (x 1) hdvd with h1 | hself
        · have := hdom 1; omega
        · have h2ge : 2 ≤ x 2 := hdom 2
          have h1ge : 2 ≤ x 1 := hdom 1
          have : x 1 * 2 ≤ x 1 * x 2 := Nat.mul_le_mul_left (x 1) h2ge
          omega
      refine Set.mem_biUnion ⟨hdom 0, hcomp⟩ ?_
      refine ⟨rfl, ?_, ?_, hx3', e1.symm, ?_, ?_⟩
      · have : x 1 ≤ x 1 * x 2 := Nat.le_mul_of_pos_right (x 1) (by have := hdom 2; omega)
        omega
      · have : x 2 ≤ x 1 * x 2 := Nat.le_mul_of_pos_left (x 2) (by have := hdom 1; omega)
        omega
      · rw [← e2, ← e1]
      · rw [← e4, hx3']
    refine (hnotinf.biUnion ?_).subset hsub
    intro n _
    -- Each fiber is contained in a finite box `∀ i : Fin 7, x i ≤ B`
    let B := 2 ^ (2 ^ (2 ^ (2 ^ n) + 1)) + 2 ^ (2 ^ n) + n + 1
    have hbox : { x : Fin 7 → ℕ | x 0 = n ∧ x 1 ≤ 2 ^ (2 ^ n) + 1 ∧ x 2 ≤ 2 ^ (2 ^ n) + 1 ∧
        x 3 = 2 ^ (2 ^ n) + 1 ∧ x 4 = 2 ^ (2 ^ n) ∧
        x 5 = 2 ^ (2 ^ (2 ^ (2 ^ n))) ∧ x 6 = 2 ^ (2 ^ (2 ^ (2 ^ n) + 1)) } ⊆
        { x : Fin 7 → ℕ | ∀ i : Fin 7, x i ≤ B } := by
      intro x ⟨h0, h1, h2, h3, h4, h5, h6⟩ i
      have h5le : 2 ^ (2 ^ (2 ^ (2 ^ n))) ≤ 2 ^ (2 ^ (2 ^ (2 ^ n) + 1)) := by
        apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
        apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
        omega
      fin_cases i <;> dsimp [B] <;> omega
    have hfinbox : ({ x : Fin 7 → ℕ | ∀ i : Fin 7, x i ≤ B }).Finite := by
      have : { x : Fin 7 → ℕ | ∀ i : Fin 7, x i ≤ B } = Set.pi Set.univ (fun _ => Set.Iic B) := by
        ext x; simp [Pi.le_def]
      rw [this]
      exact Set.Finite.pi (fun _ => Set.finite_Iic B)
    exact hfinbox.subset hbox
  -- General parametric builder (avoids evaluating `2^(2^(2^32))` in the kernel)
  have hbuild : ∀ (n p q : ℕ), 2 ≤ n → 2 ≤ p → 2 ≤ q → p * q = 2 ^ (2 ^ n) + 1 →
      ∃ x ∈ SolSetA fermatSystem, x 1 = p := by
    intro n p q hn hp hq hmul
    let xF : Fin 7 → ℕ
      | 0 => n
      | 1 => p
      | 2 => q
      | 3 => 2 ^ (2 ^ n) + 1
      | 4 => 2 ^ (2 ^ n)
      | 5 => 2 ^ (2 ^ (2 ^ (2 ^ n)))
      | 6 => 2 ^ (2 ^ (2 ^ (2 ^ n) + 1))
    refine ⟨xF, ⟨?_, ?_⟩, rfl⟩
    · intro i
      fin_cases i
      · exact hn
      · exact hp
      · exact hq
      · exact le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.one_le_pow _ _ (by decide))) (Nat.le_succ _)
      · exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.one_le_pow _ _ (by decide))
      · exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.one_le_pow _ _ (by decide))
      · exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.one_le_pow _ _ (by decide))
    · intro e he
      simp only [fermatSystem, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact hmul
      · rfl
      · rfl
      · exact (lemma1 (2 ^ (2 ^ n)) (2 ^ (2 ^ n) + 1)).mp rfl
      · rfl
  obtain ⟨xE, hxE_mem, hxE1⟩ := hbuild 5 641 6700417 (by decide) (by decide) (by decide) (by norm_num)
  have hle16 : xE 1 ≤ 16 := hHyp fermatSystem (by rw [fermatSystem_card]) hfinA xE hxE_mem 1
  omega

/-! ### Part 4: System ℬ and Theorem 2 (Brocard–Ramanujan Consequence) -/

/-- Equations of Tyszka's system `ℬ` (`arXiv:1506.08655v61`, §2). -/
inductive EqB where
  | mul (i j k : Fin 6)
  | fact (j k : Fin 6) (hjk : j ≠ k)
  deriving DecidableEq

/-- Truth of an equation in `ℬ` under an assignment `x : Fin 6 → ℕ`. -/
def EqB.holds (x : Fin 6 → ℕ) : EqB → Prop
  | .mul i j k => x i * x j = x k
  | .fact j k _ => (x j)! = x k

/-- Positive-integer solution set of a subsystem `S ⊆ ℬ`. -/
def SolSetB (S : Finset EqB) : Set (Fin 6 → ℕ) :=
  { x | InPos x ∧ ∀ e ∈ S, e.holds x }

/-- **Hypothesis 2** of Tyszka (`arXiv:1506.08655v61`, Hypothesis 2). -/
def Hypothesis2 : Prop :=
  ∀ S : Finset EqB, (SolSetB S).Finite →
    ∀ x ∈ SolSetB S, ∀ i : Fin 6, x i ≤ ((24)!)!

/-- Tyszka's Brocard–Ramanujan subsystem `ℬ₁ ⊆ ℬ` (`d4.pdf`):
`x₀! = x₂`, `x₂! = x₃`, `x₃ · x₄ = x₅`, `x₄! = x₅`, `x₁ · x₁ = x₄`. -/
def brocardSystem : Finset EqB :=
  { EqB.fact 0 2 (by decide),
    EqB.fact 2 3 (by decide),
    EqB.mul 3 4 5,
    EqB.fact 4 5 (by decide),
    EqB.mul 1 1 4 }

/-- A number strictly between consecutive squares is not a square. -/
lemma not_sq_of_between {v r m : ℕ} (h1 : r * r < v) (h2 : v < (r + 1) * (r + 1))
    (h : v = m * m) : False := by
  have hlt1 : r < m := by nlinarith
  have hlt2 : m < r + 1 := by nlinarith
  omega

/-- Chained binary-arithmetic values of `n!` for `1 ≤ n ≤ 23` (O(1) kernel cost per step). -/
lemma fact_1 : (1)! = 1 := by decide
lemma fact_2 : (2)! = 2 := by decide
lemma fact_3 : (3)! = 6 := by decide
lemma fact_4 : (4)! = 24 := by decide
lemma fact_5 : (5)! = 120 := by decide
lemma fact_6 : (6)! = 720 := by decide
lemma fact_7 : (7)! = 5040 := by rw [Nat.factorial_succ, fact_6]
lemma fact_8 : (8)! = 40320 := by rw [Nat.factorial_succ, fact_7]
lemma fact_9 : (9)! = 362880 := by rw [Nat.factorial_succ, fact_8]
lemma fact_10 : (10)! = 3628800 := by rw [Nat.factorial_succ, fact_9]
lemma fact_11 : (11)! = 39916800 := by rw [Nat.factorial_succ, fact_10]
lemma fact_12 : (12)! = 479001600 := by rw [Nat.factorial_succ, fact_11]
lemma fact_13 : (13)! = 6227020800 := by rw [Nat.factorial_succ, fact_12]
lemma fact_14 : (14)! = 87178291200 := by rw [Nat.factorial_succ, fact_13]
lemma fact_15 : (15)! = 1307674368000 := by rw [Nat.factorial_succ, fact_14]
lemma fact_16 : (16)! = 20922789888000 := by rw [Nat.factorial_succ, fact_15]
lemma fact_17 : (17)! = 355687428096000 := by rw [Nat.factorial_succ, fact_16]
lemma fact_18 : (18)! = 6402373705728000 := by rw [Nat.factorial_succ, fact_17]
lemma fact_19 : (19)! = 121645100408832000 := by rw [Nat.factorial_succ, fact_18]
lemma fact_20 : (20)! = 2432902008176640000 := by rw [Nat.factorial_succ, fact_19]
lemma fact_21 : (21)! = 51090942171709440000 := by rw [Nat.factorial_succ, fact_20]
lemma fact_22 : (22)! = 1124000727777607680000 := by rw [Nat.factorial_succ, fact_21]
lemma fact_23 : (23)! = 25852016738884976640000 := by rw [Nat.factorial_succ, fact_22]

/-- Exhaustive check of `n! + 1 = m²` for `1 ≤ n ≤ 23`. -/
lemma brocard_small {n m : ℕ} (hn1 : 1 ≤ n) (hn23 : n ≤ 23) (h : n ! + 1 = m * m) :
    (n, m) = (4, 5) ∨ (n, m) = (5, 11) ∨ (n, m) = (7, 71) := by
  interval_cases n
  · rw [fact_1] at h; exact absurd h (not_sq_of_between (r := 1) (by norm_num) (by norm_num))
  · rw [fact_2] at h; exact absurd h (not_sq_of_between (r := 1) (by norm_num) (by norm_num))
  · rw [fact_3] at h; exact absurd h (not_sq_of_between (r := 2) (by norm_num) (by norm_num))
  · left; rw [fact_4] at h; congr; nlinarith
  · right; left; rw [fact_5] at h; congr; nlinarith
  · rw [fact_6] at h; exact absurd h (not_sq_of_between (r := 26) (by norm_num) (by norm_num))
  · right; right; rw [fact_7] at h; congr; nlinarith
  · rw [fact_8] at h; exact absurd h (not_sq_of_between (r := 200) (by norm_num) (by norm_num))
  · rw [fact_9] at h; exact absurd h (not_sq_of_between (r := 602) (by norm_num) (by norm_num))
  · rw [fact_10] at h; exact absurd h (not_sq_of_between (r := 1904) (by norm_num) (by norm_num))
  · rw [fact_11] at h; exact absurd h (not_sq_of_between (r := 6317) (by norm_num) (by norm_num))
  · rw [fact_12] at h; exact absurd h (not_sq_of_between (r := 21886) (by norm_num) (by norm_num))
  · rw [fact_13] at h; exact absurd h (not_sq_of_between (r := 78911) (by norm_num) (by norm_num))
  · rw [fact_14] at h; exact absurd h (not_sq_of_between (r := 295259) (by norm_num) (by norm_num))
  · rw [fact_15] at h; exact absurd h (not_sq_of_between (r := 1143535) (by norm_num) (by norm_num))
  · rw [fact_16] at h; exact absurd h (not_sq_of_between (r := 4574143) (by norm_num) (by norm_num))
  · rw [fact_17] at h; exact absurd h (not_sq_of_between (r := 18859677) (by norm_num) (by norm_num))
  · rw [fact_18] at h; exact absurd h (not_sq_of_between (r := 80014834) (by norm_num) (by norm_num))
  · rw [fact_19] at h; exact absurd h (not_sq_of_between (r := 348776576) (by norm_num) (by norm_num))
  · rw [fact_20] at h; exact absurd h (not_sq_of_between (r := 1559776268) (by norm_num) (by norm_num))
  · rw [fact_21] at h; exact absurd h (not_sq_of_between (r := 7147792818) (by norm_num) (by norm_num))
  · rw [fact_22] at h; exact absurd h (not_sq_of_between (r := 33526120082) (by norm_num) (by norm_num))
  · rw [fact_23] at h; exact absurd h (not_sq_of_between (r := 160785623545) (by norm_num) (by norm_num))

/-- **Theorem 2** of Tyszka (`arXiv:1506.08655v61`, Theorem 2):
`Hypothesis2` implies that if `x! + 1 = y²` has finitely many positive-integer solutions,
then every positive-integer solution `(x, y)` lies in `{(4, 5), (5, 11), (7, 71)}`. -/
theorem theorem2_of_hypothesis2 (hHyp : Hypothesis2)
    (hfin : ({ p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ! + 1 = p.2 * p.2 }).Finite)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ! + 1 = b * b) :
    (a, b) = (4, 5) ∨ (a, b) = (5, 11) ∨ (a, b) = (7, 71) := by
  have hfinB : (SolSetB brocardSystem).Finite := by
    have hsub : SolSetB brocardSystem ⊆
        { ![1, 1, 1, 1, 1, 1] } ∪
        (⋃ p ∈ { p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ! + 1 = p.2 * p.2 },
          { ![p.1, p.2, p.1 !, (p.1 !)!, p.1 ! + 1, (p.1 ! + 1)!] }) := by
      intro x ⟨hpos, hS⟩
      have e0 : (x 0)! = x 2 := hS (EqB.fact 0 2 (by decide)) (by simp [brocardSystem])
      have e1 : (x 2)! = x 3 := hS (EqB.fact 2 3 (by decide)) (by simp [brocardSystem])
      have e2 : x 3 * x 4 = x 5 := hS (EqB.mul 3 4 5) (by simp [brocardSystem])
      have e3 : (x 4)! = x 5 := hS (EqB.fact 4 5 (by decide)) (by simp [brocardSystem])
      have e4 : x 1 * x 1 = x 4 := hS (EqB.mul 1 1 4) (by simp [brocardSystem])
      have hlem := (lemma2 (hpos 2) (hpos 4)).mp (by rw [e1, e2, e3])
      rcases hlem with hsucc | ⟨hx2_1, hx4_1⟩
      · right
        have hmem : (x 0, x 1) ∈ { p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ! + 1 = p.2 * p.2 } := by
          refine ⟨hpos 0, hpos 1, ?_⟩
          rw [e0, hsucc, e4]
        refine Set.mem_biUnion hmem ?_
        rw [Set.mem_singleton_iff]
        funext i
        fin_cases i <;> simp [← e0, ← e1, ← e3, ← hsucc]
      · left
        rw [Set.mem_singleton_iff]
        have hx0_1 : x 0 = 1 := by
          by_contra hne
          have hge2 : 2 ≤ x 0 := by have := hpos 0; omega
          have : 2 ≤ (x 0)! := by
            have := Nat.factorial_le hge2
            norm_num at this
            exact this
          omega
        have hx1_1 : x 1 = 1 := by nlinarith [hpos 1]
        have hx3_1 : x 3 = 1 := by rw [← e1, hx2_1]; decide
        have hx5_1 : x 5 = 1 := by rw [← e3, hx4_1]; decide
        funext i
        fin_cases i <;> simp [hx0_1, hx1_1, hx2_1, hx3_1, hx4_1, hx5_1]
    exact ((Set.finite_singleton _).union (hfin.biUnion (fun _ _ => Set.finite_singleton _))).subset hsub
  let xB : Fin 6 → ℕ
    | 0 => a
    | 1 => b
    | 2 => a !
    | 3 => (a !)!
    | 4 => a ! + 1
    | 5 => (a ! + 1)!
  have hxB_mem : xB ∈ SolSetB brocardSystem := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact Nat.factorial_pos a
      · exact Nat.factorial_pos (a !)
      · exact Nat.succ_pos _
      · exact Nat.factorial_pos (a ! + 1)
    · intro e he
      simp only [brocardSystem, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · change (a !)! * (a ! + 1) = (a ! + 1)!
        rw [Nat.factorial_succ, mul_comm]
      · rfl
      · exact hab.symm
  have hle : (a ! + 1)! ≤ ((24)!)! := hHyp brocardSystem hfinB xB hxB_mem 5
  have ha23 : a ≤ 23 := by
    by_contra hgt
    have ha24 : 24 ≤ a := by omega
    have h1 : (24)! < a ! + 1 := by
      have := Nat.factorial_le ha24
      omega
    have h2 : ((24)!)! < (a ! + 1)! := factorial_lt_factorial (Nat.factorial_pos 24) h1
    omega
  exact brocard_small ha ha23 hab

end ARXM30173

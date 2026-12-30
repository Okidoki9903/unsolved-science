import Mathlib

/-!
# Decidability of Laurent series over finite prime fields (MATH-10292)

Problem ID: MATH-10292
Source: https://en.wikipedia.org/wiki/Formal_Laurent_series
Author: AIandLabor

For a prime p, is the first-order theory of the field of formal Laurent series over the finite field with p elements, in the language of rings, decidable?

This is an open question; this file records the statement and does not settle it.
-/

/-- Terms in the first-order language of rings. -/
inductive LaurentRingTerm where
  /-- The constant zero. -/
  | zero
  /-- The constant one. -/
  | one
  /-- A variable. -/
  | var : ℕ → LaurentRingTerm
  /-- Addition of two terms. -/
  | add : LaurentRingTerm → LaurentRingTerm → LaurentRingTerm
  /-- Multiplication of two terms. -/
  | mul : LaurentRingTerm → LaurentRingTerm → LaurentRingTerm

/-- First-order formulas in the language of rings. -/
inductive LaurentRingFormula where
  /-- Equality of two terms. -/
  | eq : LaurentRingTerm → LaurentRingTerm → LaurentRingFormula
  /-- Negation. -/
  | neg : LaurentRingFormula → LaurentRingFormula
  /-- Conjunction. -/
  | conj : LaurentRingFormula → LaurentRingFormula → LaurentRingFormula
  /-- Existential quantification over a variable. -/
  | ex : ℕ → LaurentRingFormula → LaurentRingFormula

/-- Evaluate a ring term under an assignment of values to variables. -/
def LaurentRingTerm.eval {R : Type*} [Ring R] (v : ℕ → R) : LaurentRingTerm → R
  | .zero => 0
  | .one => 1
  | .var n => v n
  | .add a b => a.eval v + b.eval v
  | .mul a b => a.eval v * b.eval v

/-- Satisfaction of a first-order ring formula. -/
def LaurentRingFormula.realize {R : Type*} [Ring R] (v : ℕ → R) : LaurentRingFormula → Prop
  | .eq a b => a.eval v = b.eval v
  | .neg a => ¬ a.realize v
  | .conj a b => a.realize v ∧ b.realize v
  | .ex n a => ∃ x : R, a.realize (Function.update v n x)

/-- The free variables of a ring term. -/
def LaurentRingTerm.freeVars : LaurentRingTerm → Finset ℕ
  | .zero => ∅
  | .one => ∅
  | .var n => {n}
  | .add a b => a.freeVars ∪ b.freeVars
  | .mul a b => a.freeVars ∪ b.freeVars

/-- The free variables of a ring formula. -/
def LaurentRingFormula.freeVars : LaurentRingFormula → Finset ℕ
  | .eq a b => a.freeVars ∪ b.freeVars
  | .neg a => a.freeVars
  | .conj a b => a.freeVars ∪ b.freeVars
  | .ex n a => a.freeVars.erase n

/-- A numeric code for a ring term. -/
def LaurentRingTerm.code : LaurentRingTerm → ℕ
  | .zero => Nat.pair 0 0
  | .one => Nat.pair 1 0
  | .var n => Nat.pair 2 n
  | .add a b => Nat.pair 3 (Nat.pair a.code b.code)
  | .mul a b => Nat.pair 4 (Nat.pair a.code b.code)

/-- A numeric code for a ring formula. -/
def LaurentRingFormula.code : LaurentRingFormula → ℕ
  | .eq a b => Nat.pair 0 (Nat.pair a.code b.code)
  | .neg a => Nat.pair 1 a.code
  | .conj a b => Nat.pair 2 (Nat.pair a.code b.code)
  | .ex n a => Nat.pair 3 (Nat.pair n a.code)

/-- A decision procedure on numeric codes correctly decides whether a coded sentence holds in the given ring. -/
def LaurentTheoryDecidable (R : Type*) [Ring R] : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧
    ∀ φ : LaurentRingFormula, φ.freeVars = ∅ →
      (d φ.code = true ↔ φ.realize (fun _ => (0 : R)))

/-- For every prime p, the first-order theory of the Laurent series field over the field with p elements is decidable. -/
def LaurentSeriesDecidabilityProblem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], LaurentTheoryDecidable (LaurentSeries (ZMod p))

/-- The sentence stating that one equals one has no free variables. -/
theorem laurent_one_eq_one_closed :
    (LaurentRingFormula.eq .one .one).freeVars = ∅ := by
  simp [LaurentRingFormula.freeVars, LaurentRingTerm.freeVars]

/-- In every ring, the sentence stating that one equals one holds. -/
theorem laurent_one_eq_one_realize {R : Type*} [Ring R] (v : ℕ → R) :
    (LaurentRingFormula.eq .one .one).realize v := by
  simp [LaurentRingFormula.realize]

/-- The negation of the sentence one equals one is false in every ring. -/
theorem laurent_not_one_eq_one_realize {R : Type*} [Ring R] (v : ℕ → R) :
    ¬ (LaurentRingFormula.neg (.eq .one .one)).realize v := by
  simp [LaurentRingFormula.realize]

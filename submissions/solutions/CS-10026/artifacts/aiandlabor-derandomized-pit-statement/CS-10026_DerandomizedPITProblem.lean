import Mathlib

/-!
# Derandomizing polynomial identity testing (CS-10026)

Problem ID: CS-10026
Source: https://en.wikipedia.org/wiki/Polynomial_identity_testing
Author: AIandLabor

The question is whether a deterministic Turing machine can decide in polynomial time if an arithmetic circuit with integer constants computes the identically zero polynomial over the integers.

This is an open question; this file records the statement and does not settle it.
-/

/-- A gate description: an opcode, an integer constant, and two argument indices.
Opcode 0 is a constant, 1 is a variable, 2 is addition, and 3 is multiplication. -/
abbrev PITGate := ℕ × ℤ × ℕ × ℕ

/-- An arithmetic circuit is a topologically ordered list of gates; its last gate is the output. -/
abbrev PITCircuit := List PITGate

/-- Every gate has a valid opcode and refers only to earlier gates. -/
def PITValid (c : PITCircuit) : Prop :=
  ∀ ig ∈ c.zipIdx,
    ig.1.1 ≤ 3 ∧
      ((ig.1.1 = 2 ∨ ig.1.1 = 3) → ig.1.2.2.1 < ig.2 ∧ ig.1.2.2.2 < ig.2)

/-- Append the formal polynomial computed by one gate to the list of previously computed polynomials. -/
noncomputable def pitStep (ps : List (MvPolynomial ℕ ℤ)) (g : PITGate) :
    List (MvPolynomial ℕ ℤ) :=
  ps ++ [if g.1 = 0 then MvPolynomial.C g.2.1
    else if g.1 = 1 then MvPolynomial.X g.2.2.1
    else if g.1 = 2 then ps.getD g.2.2.1 0 + ps.getD g.2.2.2 0
    else ps.getD g.2.2.1 0 * ps.getD g.2.2.2 0]

/-- The formal integer polynomial computed by the output gate; the empty circuit computes zero. -/
noncomputable def pitPolynomial (c : PITCircuit) : MvPolynomial ℕ ℤ :=
  (c.foldl pitStep []).getLastD 0

/-- A finite alphabet for binary encodings with signs and delimiters. -/
inductive PITSymbol where
  | bit (b : Bool)
  | minus
  | endNumber
  deriving DecidableEq

/-- Encode a natural number in binary followed by a delimiter. -/
def pitEncodeNat (n : ℕ) : List PITSymbol :=
  (Computability.encodeNat n).map PITSymbol.bit ++ [PITSymbol.endNumber]

/-- Encode an integer in binary with a sign marker for negative numbers. -/
def pitEncodeInt (z : ℤ) : List PITSymbol :=
  (if z < 0 then [PITSymbol.minus] else []) ++ pitEncodeNat z.natAbs

/-- Encode a circuit gate by gate. -/
def pitEncode (c : PITCircuit) : List PITSymbol :=
  c.flatMap (fun g => pitEncodeNat g.1 ++ pitEncodeInt g.2.1 ++
    pitEncodeNat g.2.2.1 ++ pitEncodeNat g.2.2.2)

/-- Derandomized polynomial identity testing: a deterministic polynomial-time Turing machine decides whether a valid arithmetic circuit computes the zero polynomial. -/
def DerandomizedPITProblem : Prop :=
  ∃ f : PITCircuit → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime pitEncode Computability.encodeBool f) ∧
      ∀ c : PITCircuit, PITValid c → (f c = true ↔ pitPolynomial c = 0)

/-- A circuit consisting of the variable `X₀` computes that variable. -/
theorem pitPolynomial_variable :
    pitPolynomial [(1, 0, 0, 0)] = MvPolynomial.X 0 := by
  simp [pitPolynomial, pitStep]

/-- Adding the variable `X₀` to the constant `0` computes `X₀`. -/
theorem pitPolynomial_add_zero_variable :
    pitPolynomial [(1, 0, 0, 0), (0, 0, 0, 0), (2, 0, 0, 1)] = MvPolynomial.X 0 := by
  simp [pitPolynomial, pitStep]

/-- Multiplying any single constant gate by itself computes the square of that constant. -/
theorem pitPolynomial_square_constant (z : ℤ) :
    pitPolynomial [(0, z, 0, 0), (3, 0, 0, 0)] = MvPolynomial.C z * MvPolynomial.C z := by
  simp [pitPolynomial, pitStep]

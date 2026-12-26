import Mathlib

/-!
# O'Donnell's sum-of-squares problem for the hypercube (FORM-21765)

This formalizes the second question of Problem 11 in Barak's list, suggested by Ryan O'Donnell.
For every `δ > 0` there is a `c` such that, in the graph on `{0,1}^ℓ` joining vertices at Hamming
distance at most `c * sqrt ℓ`, any two subsets of density at least `δ` have an edge between them.
The question is whether this has a sum-of-squares proof of constant degree.

We use indicator variables `a x` and `b x` for the two subsets. The degree-`d` sum-of-squares
proof system derives nonnegativity by writing a polynomial as a sum of squares, plus sums of
squares multiplied by the inequality constraints, plus arbitrary polynomial multiples of the
equality constraints, with every term of degree at most `d`.

The refutation form below asks for a constant-degree certificate of `-1` from the assumptions
that `A` and `B` are subsets, both have size at least `δ * 2^ℓ`, and no edge joins them.
The degree may depend on `δ`, but not on the dimension `ℓ`. The constant `c` is chosen before
the dimension, as in the original question. The two subsets need not be distinct or disjoint.

* **Sources:**
  - B. Barak, Sum of Squares Upper Bounds, Lower Bounds, and Open Questions, MIT (2014),
    Problem 11: <https://www.boazbarak.org/sos>
* **Author:** AIandLabor
* **Status:** Open problem. This file defines the statement and proves elementary properties.
  It does not settle the problem.
-/

open MvPolynomial

namespace HypercubeSOS

/-- Vertices of the `ℓ`-dimensional hypercube. -/
abbrev Cube (ℓ : ℕ) := Fin ℓ → Bool

/-- Hamming distance between two vertices. -/
def hamming {ℓ : ℕ} (x y : Cube ℓ) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

/-- Indicator variables for two subsets: `false` for `A`, `true` for `B`. -/
abbrev Poly (ℓ : ℕ) := MvPolynomial (Bool × Cube ℓ) ℝ

/-- The indicator variable of a vertex in one of the two subsets. -/
noncomputable def ind {ℓ : ℕ} (s : Bool) (x : Cube ℓ) : Poly ℓ := X (s, x)

/-- The number of elements of a subset, as a polynomial. -/
noncomputable def size {ℓ : ℕ} (s : Bool) : Poly ℓ := ∑ x : Cube ℓ, ind s x

/-- A finite sum of squares of polynomials. -/
def IsSumOfSquares {σ : Type} (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (m : ℕ) (q : Fin m → MvPolynomial σ ℝ), p = ∑ i, q i ^ 2

/-- A degree-`d` sum-of-squares certificate that `p ≥ 0` follows from the equalities
`e = 0` and the inequalities `g ≥ 0`. -/
def SOSDerives {σ : Type} (d : ℕ)
    (E G : Set (MvPolynomial σ ℝ)) (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (s : MvPolynomial σ ℝ) (m k : ℕ)
    (e : Fin m → MvPolynomial σ ℝ) (r : Fin m → MvPolynomial σ ℝ)
    (g : Fin k → MvPolynomial σ ℝ) (t : Fin k → MvPolynomial σ ℝ),
    IsSumOfSquares s ∧ s.totalDegree ≤ d ∧
    (∀ i, e i ∈ E ∧ (r i * e i).totalDegree ≤ d) ∧
    (∀ j, g j ∈ G ∧ IsSumOfSquares (t j) ∧ (t j * g j).totalDegree ≤ d) ∧
    p = s + ∑ i, r i * e i + ∑ j, t j * g j

/-- Booleanity of the indicators, and absence of edges between the two subsets. -/
def equalities (ℓ : ℕ) (c : ℝ) : Set (Poly ℓ) :=
  {p | (∃ (s : Bool) (x : Cube ℓ), p = ind s x ^ 2 - ind s x) ∨
    ∃ x y : Cube ℓ, (hamming x y : ℝ) ≤ c * Real.sqrt ℓ ∧
      p = ind false x * ind true y}

/-- Both subsets have at least `δ * 2^ℓ` elements. -/
def inequalities (ℓ : ℕ) (δ : ℝ) : Set (Poly ℓ) :=
  {p | ∃ s : Bool, p = size s - C (δ * (2 : ℝ) ^ ℓ)}

/-- O'Donnell's question: for every `δ > 0`, are there constants `c` and `d`, independent of
the dimension, such that degree-`d` sum of squares refutes the existence of two subsets of
density at least `δ` with no edge between them? -/
def HypercubeSOSProblem : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (c : ℝ) (d : ℕ), 0 < c ∧
      ∀ ℓ : ℕ, SOSDerives d (equalities ℓ c) (inequalities ℓ δ) (-1)

/-! ### Sanity checks -/

/-- Every vertex is at Hamming distance zero from itself. -/
theorem hamming_self {ℓ : ℕ} (x : Cube ℓ) : hamming x x = 0 := by
  simp [hamming]

/-- A square is a sum-of-squares certificate of itself, at its own degree. -/
theorem sosDerives_square {σ : Type} (E G : Set (MvPolynomial σ ℝ))
    (q : MvPolynomial σ ℝ) :
    SOSDerives (q ^ 2).totalDegree E G (q ^ 2) := by
  refine ⟨q ^ 2, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, le_rfl,
    ?_, ?_, ?_⟩
  · exact ⟨1, fun _ => q, by simp⟩
  · intro i; exact i.elim0
  · intro j; exact j.elim0
  · simp

/-- Every sum-of-squares certificate is sound at points satisfying the constraints. -/
theorem sosDerives_sound {σ : Type} {d : ℕ} {E G : Set (MvPolynomial σ ℝ)}
    {p : MvPolynomial σ ℝ} (h : SOSDerives d E G p) (v : σ → ℝ)
    (hE : ∀ e ∈ E, eval v e = 0) (hG : ∀ g ∈ G, 0 ≤ eval v g) :
    0 ≤ eval v p := by
  obtain ⟨s, m, k, e, r, g, t, hs, _, he, hg, rfl⟩ := h
  have nonneg : ∀ q : MvPolynomial σ ℝ, IsSumOfSquares q → 0 ≤ eval v q := by
    rintro q ⟨n, f, rfl⟩
    simp only [map_sum, map_pow]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  simp only [map_add, map_sum, map_mul]
  have h1 : (∑ i, eval v (r i) * eval v (e i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hE _ (he i).1, mul_zero]
  have h2 : 0 ≤ ∑ j, eval v (t j) * eval v (g j) := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (nonneg _ (hg j).2.1) (hG _ (hg j).1)
  rw [h1, add_zero]
  exact add_nonneg (nonneg _ hs) h2

end HypercubeSOS

import Mathlib

/-!
# Graph non-isomorphism and NP certificates (FORM-20082)

Babai showed that graph non-isomorphism is in AM. Problem 17 of Arvind and Torán asks whether
this Arthur--Merlin protocol can be derandomized unconditionally. The standard derandomization
question is whether graph non-isomorphism has polynomial-size certificates verifiable in
deterministic polynomial time, that is, whether graph isomorphism lies in coNP.

We encode a pair of graphs on the common vertex set `Fin n` by writing `n` in unary, followed by
the two adjacency matrices. This is a standard encoding, polynomial in the number of vertices.
Graphs with different numbers of vertices are trivially non-isomorphic.

This question differs from whether graph isomorphism is in polynomial time (CS-10007) and from
the relation between graph isomorphism and graph canonization (CS-10008).

* **Sources:**
  - V. Arvind, J. Torán, Isomorphism Testing: Perspective and Open Problems,
    Bulletin of the EATCS 86 (2005), Problem 17: <https://openalex.org/W75766431>
  - Wikipedia, Graph isomorphism problem:
    <https://en.wikipedia.org/wiki/Graph_isomorphism_problem>
* **Author:** AIandLabor
* **Status:** Open problem. This file defines the statement and proves elementary properties.
  It does not settle the problem.
-/

namespace GraphNonIsomorphismNP

/-- A pair of finite simple graphs on a common vertex set. -/
structure GraphPair where
  n : ℕ
  first : SimpleGraph (Fin n)
  second : SimpleGraph (Fin n)

/-- The adjacency matrix of a finite graph, listed row by row. -/
noncomputable def adjacencyBits {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool := by
  classical
  exact (List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => decide (G.Adj i j)

/-- Encode the number of vertices in unary, terminated by `false`, followed by both matrices. -/
noncomputable def encode (P : GraphPair) : List Bool :=
  List.replicate P.n true ++ [false] ++ adjacencyBits P.first ++ adjacencyBits P.second

/-- The two graphs are isomorphic. -/
def Isomorphic (P : GraphPair) : Prop :=
  ∃ f : Fin P.n ≃ Fin P.n, ∀ i j, P.first.Adj i j ↔ P.second.Adj (f i) (f j)

/-- Encode an input together with a certificate: double every input bit, write the separator
`true, false`, and append the certificate. This encoding is injective. -/
def pairBits (x w : List Bool) : List Bool :=
  x.flatMap (fun b => [b, b]) ++ [true, false] ++ w

/-- Polynomial-time computability on binary strings by a finite multi-stack Turing machine. -/
def PolyTime {β : Type} (eb : β → List Bool) (f : List Bool → β) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) eb f)

/-- Does graph non-isomorphism belong to NP? That is, is there a deterministic polynomial-time
verifier and a polynomial certificate bound such that a pair of graphs is non-isomorphic exactly
when some certificate within the bound is accepted? -/
def GraphNonIsomorphismInNP : Prop :=
  ∃ (V : List Bool → Bool) (p : Polynomial ℕ),
    PolyTime (fun b : Bool => [b]) V ∧
    ∀ P : GraphPair,
      ¬ Isomorphic P ↔
        ∃ w : List Bool, w.length ≤ p.eval (encode P).length ∧
          V (pairBits (encode P) w) = true

/-! ### Sanity checks -/

/-- Every graph is isomorphic to itself. -/
theorem isomorphic_self {n : ℕ} (G : SimpleGraph (Fin n)) :
    Isomorphic ⟨n, G, G⟩ :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

/-- Isomorphism is symmetric. -/
theorem isomorphic_symm {P : GraphPair} (h : Isomorphic P) :
    Isomorphic ⟨P.n, P.second, P.first⟩ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm, ?_⟩
  intro i j
  have := hf (f.symm i) (f.symm j)
  simpa using this.symm

/-- On two vertices, the empty graph and the complete graph are not isomorphic. -/
theorem empty_not_isomorphic_complete :
    ¬ Isomorphic ⟨2, ⊥, ⊤⟩ := by
  rintro ⟨f, hf⟩
  have h := hf 0 1
  have hne : f 0 ≠ f 1 := f.injective.ne (by decide)
  simp [hne] at h

/-- The adjacency encoding has exactly `n^2` bits. -/
theorem length_adjacencyBits {n : ℕ} (G : SimpleGraph (Fin n)) :
    (adjacencyBits G).length = n * n := by
  classical
  simp [adjacencyBits, List.length_flatMap]

end GraphNonIsomorphismNP

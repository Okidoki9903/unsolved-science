import Mathlib

/-!
# Graph canonization and graph isomorphism (CS-10008)

Problem ID: CS-10008
Source: https://en.wikipedia.org/wiki/Graph_canonization
Author: AIandLabor

The question is whether computing a canonical form of a finite simple undirected graph and deciding isomorphism of two such graphs are equivalent under deterministic polynomial-time Turing reductions.

This is an open question; this file records the statement and does not settle it.
-/

/-- A finite graph represented by its adjacency matrix on the vertices indexed by its rows. -/
abbrev CanonGraph := List (List Bool)

/-- The adjacency entry between two vertex indices. -/
def canonAdj (g : CanonGraph) (i j : ℕ) : Bool :=
  (g.getD i []).getD j false

/-- The matrix is square, symmetric, and has no loops. -/
def CanonValid (g : CanonGraph) : Prop :=
  (∀ row ∈ g, row.length = g.length) ∧
    (∀ i < g.length, ∀ j < g.length, canonAdj g i j = canonAdj g j i) ∧
    ∀ i < g.length, canonAdj g i i = false

/-- Two graphs are isomorphic if there is an adjacency-preserving bijection between their vertices. -/
def CanonIsomorphic (g h : CanonGraph) : Prop :=
  ∃ e : Fin g.length ≃ Fin h.length,
    ∀ i j : Fin g.length, canonAdj g i j = canonAdj h (e i) (e j)

/-- A canonical-form function returns an isomorphic graph and gives the same representative to isomorphic graphs. -/
def IsGraphCanonization (f : CanonGraph → CanonGraph) : Prop :=
  (∀ g, CanonValid g → CanonValid (f g) ∧ CanonIsomorphic g (f g)) ∧
    ∀ g h, CanonValid g → CanonValid h → CanonIsomorphic g h → f g = f h

/-- A finite alphabet for graphs, pairs of graphs, and oracle transcripts. -/
inductive CanonSymbol where
  | entry (b : Bool)
  | endRow
  | separate
  | inputEnd
  | answerEnd
  deriving DecidableEq

/-- Encode a graph as a sequence of rows, ending each row with a delimiter. -/
def canonEncode (g : CanonGraph) : List CanonSymbol :=
  g.flatMap (fun row => row.map CanonSymbol.entry ++ [CanonSymbol.endRow])

/-- Decode a sequence of rows. -/
def canonDecode (s : List CanonSymbol) : CanonGraph :=
  (s.foldl (fun (acc : List Bool × CanonGraph) x =>
    match x with
    | .entry b => (acc.1 ++ [b], acc.2)
    | .endRow => ([], acc.2 ++ [acc.1])
    | _ => acc) ([], [])).2

/-- Encode an ordered pair of graphs. -/
def canonPairEncode (p : CanonGraph × CanonGraph) : List CanonSymbol :=
  canonEncode p.1 ++ [CanonSymbol.separate] ++ canonEncode p.2

/-- Split an encoded pair at its first separator. -/
def canonSplit : List CanonSymbol → List CanonSymbol × List CanonSymbol
  | [] => ([], [])
  | .separate :: t => ([], t)
  | x :: t => let p := canonSplit t; (x :: p.1, p.2)

/-- A reduction step either makes an oracle query or returns its final output. -/
inductive CanonAction where
  | query (q : List CanonSymbol)
  | done (out : List CanonSymbol)

/-- Encode a reduction step with an initial tag distinguishing queries from final outputs. -/
def canonActionEncode : CanonAction → List CanonSymbol
  | .query q => CanonSymbol.entry false :: q
  | .done out => CanonSymbol.entry true :: out

/-- Run an adaptive oracle computation for at most the specified number of rounds.
A configuration records the transcript and, once finished, the output. -/
def canonRun (step : List CanonSymbol → CanonAction)
    (oracle : List CanonSymbol → List CanonSymbol) :
    ℕ → (List CanonSymbol × Option (List CanonSymbol)) →
      (List CanonSymbol × Option (List CanonSymbol))
  | 0, s => s
  | k + 1, s =>
      match s.2 with
      | some _ => s
      | none =>
          match step s.1 with
          | .done out => (s.1, some out)
          | .query q =>
              canonRun step oracle k
                (s.1 ++ oracle q ++ [CanonSymbol.answerEnd], none)

/-- A deterministic adaptive polynomial-time oracle reduction. Each round of the reduction is computed by one polynomial-time Turing machine, and the number of rounds is polynomially bounded. -/
def CanonPolyReducible {α β : Type} (ea : α → List CanonSymbol)
    (eb : β → List CanonSymbol) (valid : α → Prop) (f : α → β)
    (oracle : List CanonSymbol → List CanonSymbol) : Prop :=
  ∃ step : List CanonSymbol → CanonAction,
    Nonempty (Turing.TM2ComputableInPolyTime id canonActionEncode step) ∧
    ∃ bound : Polynomial ℕ,
      ∀ a, valid a →
        (canonRun step oracle (bound.eval (ea a).length)
          (ea a ++ [CanonSymbol.inputEnd], none)).2 = some (eb (f a))

open Classical in
/-- The oracle for a graph canonization function; malformed queries return the empty string. -/
noncomputable def canonOracle (f : CanonGraph → CanonGraph)
    (q : List CanonSymbol) : List CanonSymbol :=
  if canonEncode (canonDecode q) = q ∧ CanonValid (canonDecode q)
  then canonEncode (f (canonDecode q)) else []

open Classical in
/-- The decision oracle for isomorphism of two valid graphs. Malformed queries return the empty string. -/
noncomputable def isomorphismOracle (q : List CanonSymbol) : List CanonSymbol :=
  let g := canonDecode (canonSplit q).1
  let h := canonDecode (canonSplit q).2
  if canonPairEncode (g, h) = q ∧ CanonValid g ∧ CanonValid h then
    [CanonSymbol.entry (decide (CanonIsomorphic g h))]
  else []

/-- Graph canonization and graph isomorphism are equivalent: graph isomorphism reduces to every canonization function, and some canonization function reduces to graph isomorphism. -/
def GraphCanonizationEquivalenceProblem : Prop :=
  (∀ f, IsGraphCanonization f →
      ∃ d : CanonGraph × CanonGraph → Bool,
        (∀ p, CanonValid p.1 → CanonValid p.2 →
          (d p = true ↔ CanonIsomorphic p.1 p.2)) ∧
        CanonPolyReducible canonPairEncode (fun b => [CanonSymbol.entry b])
          (fun p => CanonValid p.1 ∧ CanonValid p.2) d (canonOracle f)) ∧
  ∃ f, IsGraphCanonization f ∧
    CanonPolyReducible canonEncode canonEncode CanonValid f isomorphismOracle

/-- The empty graph is a valid graph. -/
theorem canonValid_empty : CanonValid [] := by
  simp [CanonValid]

/-- Every graph is isomorphic to itself. -/
theorem canonIsomorphic_refl (g : CanonGraph) : CanonIsomorphic g g :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

/-- A canonization function leaves each of its output graphs unchanged. -/
theorem canonization_idempotent {f : CanonGraph → CanonGraph}
    (hf : IsGraphCanonization f) {g : CanonGraph} (hg : CanonValid g) :
    f (f g) = f g :=
  (hf.2 g (f g) hg (hf.1 g hg).1 (hf.1 g hg).2).symm

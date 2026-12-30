import Mathlib

/-!
# Depth-first search trees in NC (CS-10018)

Problem ID: CS-10018
Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_computer_science
Author: AIandLabor

The question is whether a logspace-uniform family of bounded-fan-in Boolean circuits of polynomial size and polylogarithmic depth can construct a depth-first search tree from any root of a connected finite undirected graph.

This is an open question; this file records the statement and does not settle it.
-/

/-- A bounded-fan-in Boolean circuit gate. -/
inductive DFSGate where
  | constant (b : Bool)
  | input (i : ℕ)
  | not (i : ℕ)
  | and (i j : ℕ)
  | or (i j : ℕ)

/-- All references of a gate point to earlier gates. -/
def DFSGate.RefersBefore (g : DFSGate) (k : ℕ) : Prop :=
  match g with
  | .constant _ => True
  | .input _ => True
  | .not i => i < k
  | .and i j => i < k ∧ j < k
  | .or i j => i < k ∧ j < k

/-- Evaluate one gate, recording both its value and its depth. -/
def dfsGateStep (input : List Bool) (vals : List (Bool × ℕ)) (g : DFSGate) :
    List (Bool × ℕ) :=
  let v := fun i => vals.getD i (false, 0)
  vals ++ [match g with
    | .constant b => (b, 0)
    | .input i => (input.getD i false, 0)
    | .not i => (!(v i).1, (v i).2 + 1)
    | .and i j => ((v i).1 && (v j).1, max (v i).2 (v j).2 + 1)
    | .or i j => ((v i).1 || (v j).1, max (v i).2 (v j).2 + 1)]

/-- Evaluate a circuit on an input. -/
def dfsEvaluate (input : List Bool) (c : List DFSGate) : List (Bool × ℕ) :=
  c.foldl (dfsGateStep input) []

/-- Encode a natural number in binary followed by a delimiter. -/
def dfsEncodeNat (n : ℕ) : List (Option Bool) :=
  (Computability.encodeNat n).map some ++ [none]

/-- Encode a gate. -/
def dfsEncodeGate : DFSGate → List (Option Bool)
  | .constant b => dfsEncodeNat 0 ++ [some b]
  | .input i => dfsEncodeNat 1 ++ dfsEncodeNat i
  | .not i => dfsEncodeNat 2 ++ dfsEncodeNat i
  | .and i j => dfsEncodeNat 3 ++ dfsEncodeNat i ++ dfsEncodeNat j
  | .or i j => dfsEncodeNat 4 ++ dfsEncodeNat i ++ dfsEncodeNat j

/-- A movement of a tape head. -/
inductive DFSMove where
  | left
  | stay
  | right

/-- Apply a head movement on a one-sided tape. -/
def DFSMove.apply : DFSMove → ℕ → ℕ
  | .left, x => x - 1
  | .stay, x => x
  | .right, x => x + 1

/-- A deterministic machine with a read-only input tape, one binary work tape, and a write-only output tape. -/
structure DFSLogMachine where
  stateCount : ℕ
  transition : Fin (stateCount + 1) → Option (Option Bool) → Bool →
    Fin (stateCount + 1) × Bool × DFSMove × DFSMove × Option (Option Bool) × Bool

/-- A configuration of the circuit-generating machine. -/
structure DFSLogConfig (M : DFSLogMachine) where
  state : Fin (M.stateCount + 1)
  inputHead : ℕ
  tape : ℕ → Bool
  workHead : ℕ
  output : List (Option Bool)
  halted : Bool

/-- One step of the circuit-generating machine. -/
def dfsLogStep (M : DFSLogMachine) (input : List (Option Bool))
    (s : DFSLogConfig M) : DFSLogConfig M :=
  if s.halted then s else
    let t := M.transition s.state (input[s.inputHead]?) (s.tape s.workHead)
    { state := t.1
      inputHead := t.2.2.1.apply s.inputHead
      tape := Function.update s.tape s.workHead t.2.1
      workHead := t.2.2.2.1.apply s.workHead
      output := match t.2.2.2.2.1 with
        | some x => s.output ++ [x]
        | none => s.output
      halted := t.2.2.2.2.2 }

/-- Run the circuit-generating machine from its initial configuration. -/
def dfsLogRun (M : DFSLogMachine) (input : List (Option Bool)) (steps : ℕ) :
    DFSLogConfig M :=
  (dfsLogStep M input)^[steps]
    { state := ⟨0, Nat.succ_pos _⟩
      inputHead := 0
      tape := fun _ => false
      workHead := 0
      output := []
      halted := false }

/-- Query a circuit generator: the number of vertices in unary, followed by the binary index of the requested description. -/
def dfsQuery (n q : ℕ) : List (Option Bool) :=
  List.replicate n (some true) ++ [none] ++ dfsEncodeNat q

/-- A circuit family is logspace-uniform when one deterministic machine, using O(log n) work space, produces the number of gates for query zero and each gate for the subsequent queries. -/
def DFSLogspaceUniform (family : ℕ → List DFSGate) : Prop :=
  ∃ (M : DFSLogMachine) (C : ℕ),
    ∀ (n q : ℕ), q ≤ (family n).length →
      ∃ steps : ℕ,
        let input := dfsQuery n q
        let final := dfsLogRun M input steps
        final.halted = true ∧
        (∀ t ≤ steps, (dfsLogRun M input t).workHead < C * (Nat.log2 (n + 2) + 1)) ∧
        final.output =
          if q = 0 then dfsEncodeNat (family n).length
          else ((family n)[q - 1]?).elim [] dfsEncodeGate

/-- A rooted depth-first search tree of an undirected graph, represented by parent edges.
Every nonroot vertex has one parent, repeated parent steps reach the root, and every graph edge joins an ancestor to a descendant. -/
def IsDFSParentTree {n : ℕ} (G : SimpleGraph (Fin n)) (root : Fin n)
    (parent : Fin n → Fin n → Bool) : Prop :=
  (∀ u, parent root u = false) ∧
  (∀ v, v ≠ root → ∃! u, parent v u = true) ∧
  (∀ v u, parent v u = true → G.Adj v u) ∧
  (∀ v, Relation.ReflTransGen (fun a b => parent a b = true) v root) ∧
  ∀ u v, G.Adj u v →
    Relation.ReflTransGen (fun a b => parent a b = true) u v ∨
    Relation.ReflTransGen (fun a b => parent a b = true) v u

open Classical in
/-- Encode the adjacency matrix followed by a one-hot encoding of the root. -/
noncomputable def dfsEncodeInput {n : ℕ} (G : SimpleGraph (Fin n)) (root : Fin n) :
    List Bool :=
  (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => decide (G.Adj i j)).flatten ++
    List.ofFn (fun i : Fin n => decide (i = root))

/-- Read the parent relation from the last `n * n` gates of a circuit. -/
def dfsOutputParent {n : ℕ} (vals : List (Bool × ℕ)) (i j : Fin n) : Bool :=
  ((vals.drop (vals.length - n * n)).getD ((i : ℕ) * n + j) (false, 0)).1

/-- There is a logspace-uniform NC circuit family that constructs a depth-first search tree for every connected finite undirected graph and every root. -/
def DFSInNCProblem : Prop :=
  ∃ (family : ℕ → List DFSGate) (C d : ℕ),
    DFSLogspaceUniform family ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (root : Fin n), G.Connected →
      n * n ≤ (family n).length ∧
      (family n).length ≤ C * (n + 2) ^ C ∧
      (∀ gk ∈ (family n).zipIdx, gk.1.RefersBefore gk.2) ∧
      (∀ v ∈ dfsEvaluate (dfsEncodeInput G root) (family n),
        v.2 ≤ C * (Nat.log2 (n + 2) + 1) ^ d) ∧
      IsDFSParentTree G root (dfsOutputParent (dfsEvaluate (dfsEncodeInput G root) (family n)))

/-- On a graph with one vertex, the relation with no parent edges is a depth-first search tree. -/
theorem isDFSParentTree_single (G : SimpleGraph (Fin 1)) :
    IsDFSParentTree G 0 (fun _ _ => false) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (hv (Subsingleton.elim _ _)).elim
  · intro v u h
    cases h
  · intro v
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    exact Relation.ReflTransGen.refl
  · intro u v h
    have huv : u = v := Subsingleton.elim _ _
    subst huv
    exact (G.loopless.irrefl u h).elim

/-- A negation gate flips the value of a constant input to it and increases the depth by one. -/
theorem dfsEvaluate_not_constant :
    dfsEvaluate [] [.constant true, .not 0] = [(true, 0), (false, 1)] := by
  rfl

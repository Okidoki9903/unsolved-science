import Mathlib

/-!
# Query complexity of envy-free cake cutting (CS-10027)

Formalization of the catalog question: how many queries are required for envy-free cake cutting?

The cake is the interval [0, 1]. Each agent has a value density. Pieces are finite unions of
intervals. In the Robertson-Webb model a protocol may ask an agent for the value of an interval
(Eval) or for a point cutting a prescribed value from a given point (Cut). A protocol is a
well-founded query tree whose leaves output an allocation. The query complexity of n agents is the
least worst-case number of queries of a deterministic protocol that always returns a complete
envy-free allocation.

- **Sources:**
  - Wikipedia, List of unsolved problems in computer science:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_computer_science>
  - Wikipedia, Envy-free cake-cutting:
    <https://en.wikipedia.org/wiki/Envy-free_cake-cutting>
  - Q. Ye and Y. Bai, Cutting Down the Tower: Single-Exponential Envy-Free Cake Cutting,
    arXiv:2609.05191 (2026).
- **Author:** AIandLabor
- **Status:** Open question. Bounded protocols exist, with best known deterministic upper bound
  n^O(1) * 2^n and lower bound Omega(n^2), but the exact query complexity is unknown. This file
  defines valuations, pieces, envy-freeness, Robertson-Webb protocols and the query complexity,
  and proves that the complexity is zero for one agent and that a one-agent protocol outputting
  the whole cake is envy-free. It does not determine the complexity.
-/

/-- A value density on the cake [0, 1]. -/
abbrev Density := ℝ → ℝ

/-- Value of the interval from a to b under density f. -/
noncomputable def intervalValue (f : Density) (a b : ℝ) : ℝ := ∫ x in a..b, f x

/-- A density is admissible when it is nonnegative and integrable on [0, 1] and the whole cake has
value 1. -/
def Admissible (f : Density) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) ∧ IntervalIntegrable f MeasureTheory.volume 0 1 ∧
    intervalValue f 0 1 = 1

/-- A piece of cake, given as a finite list of intervals. -/
abbrev Piece := List (ℝ × ℝ)

/-- Value of a piece. -/
noncomputable def pieceValue (f : Density) (p : Piece) : ℝ :=
  (p.map fun ab => intervalValue f ab.1 ab.2).sum

/-- An interval lies in the cake and is nondegenerate or degenerate in order. -/
def ValidInterval (ab : ℝ × ℝ) : Prop := 0 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ 1

/-- Two intervals are disjoint up to endpoints. -/
def IntervalsDisjoint (ab cd : ℝ × ℝ) : Prop := ab.2 ≤ cd.1 ∨ cd.2 ≤ ab.1

/-- An allocation of the cake to n agents. -/
abbrev Allocation (n : ℕ) := Fin n → Piece

/-- The allocation is valid: every interval is valid and distinct agents get disjoint intervals. -/
def ValidAllocation {n : ℕ} (A : Allocation n) : Prop :=
  (∀ i, ∀ ab ∈ A i, ValidInterval ab) ∧
    ∀ i j, i ≠ j → ∀ ab ∈ A i, ∀ cd ∈ A j, IntervalsDisjoint ab cd

/-- The allocation is complete: the total length of all allocated intervals is 1. -/
def CompleteAllocation {n : ℕ} (A : Allocation n) : Prop :=
  ((List.finRange n).map fun i => ((A i).map fun ab => ab.2 - ab.1).sum).sum = 1

/-- The allocation is envy-free for the given densities. -/
def EnvyFree {n : ℕ} (v : Fin n → Density) (A : Allocation n) : Prop :=
  ∀ i j, pieceValue (v i) (A j) ≤ pieceValue (v i) (A i)

/-- Robertson-Webb queries. -/
inductive RWQuery (n : ℕ) where
  /-- Ask agent i for the value of the interval [x, y]. -/
  | eval (i : Fin n) (x y : ℝ)
  /-- Ask agent i for a point y ≥ x with value [x, y] equal to a. -/
  | cut (i : Fin n) (x a : ℝ)

/-- A deterministic Robertson-Webb protocol: a query tree whose nodes branch on the real answer
and whose leaves output an allocation. -/
inductive Protocol (n : ℕ) where
  | leaf (A : Allocation n)
  | node (q : RWQuery n) (next : ℝ → Protocol n)

/-- The answer of the agents to a query. Cut answers are the least point cutting the value. -/
noncomputable def answer {n : ℕ} (v : Fin n → Density) : RWQuery n → ℝ
  | .eval i x y => intervalValue (v i) x y
  | .cut i x a => sInf {y | x ≤ y ∧ y ≤ 1 ∧ intervalValue (v i) x y = a}

/-- The allocation produced by a protocol on given densities. -/
noncomputable def Protocol.run {n : ℕ} (v : Fin n → Density) : Protocol n → Allocation n
  | .leaf A => A
  | .node q next => (next (answer v q)).run v

/-- The number of queries asked by a protocol on given densities. -/
noncomputable def Protocol.cost {n : ℕ} (v : Fin n → Density) : Protocol n → ℕ
  | .leaf _ => 0
  | .node q next => (next (answer v q)).cost v + 1

/-- A protocol solves envy-free cake cutting when it always outputs a valid, complete, envy-free
allocation for admissible densities. -/
def Protocol.Solves {n : ℕ} (P : Protocol n) : Prop :=
  ∀ v : Fin n → Density, (∀ i, Admissible (v i)) →
    ValidAllocation (P.run v) ∧ CompleteAllocation (P.run v) ∧ EnvyFree v (P.run v)

/-- A protocol is bounded by b when it asks at most b queries on every input. -/
def Protocol.BoundedBy {n : ℕ} (P : Protocol n) (b : ℕ) : Prop :=
  ∀ v : Fin n → Density, (∀ i, Admissible (v i)) → P.cost v ≤ b

/-- The query complexity of envy-free cake cutting for n agents: the least worst-case number of
queries of a solving protocol. -/
noncomputable def envyFreeQueryComplexity (n : ℕ) : ℕ :=
  sInf {b | ∃ P : Protocol n, P.Solves ∧ P.BoundedBy b}

/-- The one-agent protocol that outputs the whole cake. -/
def oneAgentProtocol : Protocol 1 := .leaf (fun _ => [(0, 1)])

theorem oneAgentProtocol_run (v : Fin 1 → Density) :
    oneAgentProtocol.run v = fun _ => [(0, 1)] := rfl

theorem oneAgentProtocol_cost (v : Fin 1 → Density) : oneAgentProtocol.cost v = 0 := rfl

theorem oneAgentProtocol_solves : oneAgentProtocol.Solves := by
  intro v hv
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i ab hab
    simp only [oneAgentProtocol_run, List.mem_singleton] at hab
    subst hab
    exact ⟨le_rfl, zero_le_one, le_rfl⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · simp [CompleteAllocation, oneAgentProtocol_run, List.finRange]
  · intro i j
    have : i = j := Subsingleton.elim i j
    rw [this]

theorem oneAgentProtocol_bounded : oneAgentProtocol.BoundedBy 0 := by
  intro v _
  exact le_rfl

/-- One agent needs no queries. -/
theorem envyFreeQueryComplexity_one : envyFreeQueryComplexity 1 = 0 := by
  apply Nat.sInf_eq_zero.mpr
  left
  exact ⟨oneAgentProtocol, oneAgentProtocol_solves, oneAgentProtocol_bounded⟩

/-- The complexity is the greatest lower bound of the worst-case costs of solving protocols. -/
theorem envyFreeQueryComplexity_le {n b : ℕ} (P : Protocol n) (hP : P.Solves)
    (hb : P.BoundedBy b) : envyFreeQueryComplexity n ≤ b :=
  Nat.sInf_le ⟨P, hP, hb⟩

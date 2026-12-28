import Mathlib

/-!
# Meyniel's Cop Number Conjecture (MATH-10205)

Formalization of Meyniel's conjecture that the cop number of a connected graph on
`n` vertices is `O(√n)`.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Games_on_graphs>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks that one
  cop catches the robber on a complete graph. It does not settle
  `MeynielConjecture`.
- **Definition:** Cops and robbers is played on a finite connected undirected
  graph. The cops choose starting vertices, then the robber chooses a starting
  vertex, then the cops move first. On a turn, each cop may move to an adjacent
  vertex or stay, and likewise the robber. The cops win if some cop occupies the
  robber's vertex. `CopsWin G k` means `k` cops have a winning strategy: there
  are starting positions for the cops such that, for every robber start, the cops
  can force a capture, where "force" is the usual alternating-move recursion
  (some cop move beats every robber reply, unless the robber is already caught).
-/

/-- A cop move: every cop stays or moves to an adjacent vertex. -/
def CopMove {V : Type*} (G : SimpleGraph V) {k : ℕ} (c c' : Fin k → V) : Prop :=
  ∀ i, c' i = c i ∨ G.Adj (c i) (c' i)

/-- A robber move: stay or move to an adjacent vertex. -/
def RobberMove {V : Type*} (G : SimpleGraph V) (r r' : V) : Prop :=
  r' = r ∨ G.Adj r r'

/-- Some cop is on the robber's vertex. -/
def Caught {V : Type*} {k : ℕ} (c : Fin k → V) (r : V) : Prop :=
  ∃ i, c i = r

/-- `CopsForce G c r n`: with cops to move from positions `c` and robber at `r`,
the cops can force a capture within `n` cop moves. If the robber is already on a
cop, the cops have won. Otherwise the cops choose a legal move; if that move
lands on the robber they win, and otherwise the robber chooses a legal reply
that is not a capture, and the cops must force a win from there. -/
def CopsForce {V : Type*} (G : SimpleGraph V) {k : ℕ} : (Fin k → V) → V → ℕ → Prop
  | c, r, 0 => Caught c r
  | c, r, n + 1 =>
      Caught c r ∨
      ∃ c', CopMove G c c' ∧
        (Caught c' r ∨
          ∀ r', RobberMove G r r' → ¬ Caught c' r' → CopsForce G c' r' n)

/-- `k` cops have a winning strategy on `G`. -/
def CopsWin {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : Fin k → V, ∀ r : V, ∃ n, CopsForce G c r n

/-- The cop number: the least number of cops with a winning strategy. -/
noncomputable def copNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | CopsWin G k}

/-- Meyniel's conjecture (MATH-10205): there is a constant `C` such that every
finite connected graph on `n` vertices has cop number at most `C * √n`. -/
def MeynielConjecture : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (copNumber G : ℝ) ≤ C * Real.sqrt (Fintype.card V)

/-- One cop placed on a vertex of a complete graph catches the robber immediately
if the robber starts there, and otherwise on the cop's first move. -/
theorem one_cop_wins_complete (m : ℕ) : CopsWin (⊤ : SimpleGraph (Fin (m + 1))) 1 := by
  refine ⟨fun _ => 0, fun r => ⟨1, ?_⟩⟩
  by_cases h : (0 : Fin (m + 1)) = r
  · exact Or.inl ⟨0, h⟩
  · refine Or.inr ⟨fun _ => r, ?_, Or.inl ⟨0, rfl⟩⟩
    intro i
    exact Or.inr ((SimpleGraph.top_adj _ _).mpr h)

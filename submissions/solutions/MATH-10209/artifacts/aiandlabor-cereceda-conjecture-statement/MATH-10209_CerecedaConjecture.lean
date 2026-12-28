import Mathlib

/-!
# Cereceda's conjecture (MATH-10209)

The degeneracy of a graph is the least `d` such that every nonempty subgraph has a
vertex of degree at most `d`. Cereceda's conjecture says that for every `d`, any two
proper `(d + 2)`-colourings of a `d`-degenerate graph on `n` vertices can be
transformed into each other by `O(n²)` steps, each changing the colour of one vertex
and passing only through proper colourings.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and does not settle it.
-/

/-- `G` is `d`-degenerate: every nonempty finite set `S` of vertices contains a vertex
with at most `d` neighbours in `S`. -/
def IsDegenerate {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ d

/-- A proper colouring of `G` with colours in `Fin k`. -/
def IsProperColoring {V : Type*} (G : SimpleGraph V) {k : ℕ} (f : V → Fin k) : Prop :=
  ∀ u v, G.Adj u v → f u ≠ f v

/-- Two colourings are adjacent in the reconfiguration graph if they differ at exactly
one vertex. -/
def RecolorStep {V : Type*} {k : ℕ} (f g : V → Fin k) : Prop :=
  ∃ v : V, f v ≠ g v ∧ ∀ u, u ≠ v → f u = g u

/-- `g` can be reached from `f` by a sequence of at most `m` single-vertex recolourings
through proper `k`-colourings. -/
inductive RecolorReach {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    ℕ → (V → Fin k) → (V → Fin k) → Prop
  | refl (f : V → Fin k) : RecolorReach G k 0 f f
  | step {m : ℕ} {f g h : V → Fin k} : RecolorReach G k m f g → RecolorStep g h →
      IsProperColoring G h → RecolorReach G k (m + 1) f h

/-- Cereceda's conjecture: for every `d` there is a constant `C` such that for every
`d`-degenerate finite graph `G` on `n` vertices, any two proper `(d + 2)`-colourings
are connected by at most `C * n²` single-vertex recolourings through proper
colourings. -/
def CerecedaConjecture : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], IsDegenerate G d →
    ∀ f g : V → Fin (d + 2), IsProperColoring G f → IsProperColoring G g →
      ∃ m : ℕ, m ≤ C * (Fintype.card V) ^ 2 ∧ RecolorReach G (d + 2) m f g

/-- The path graph on `n` vertices, with edges between consecutive vertices. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> omega⟩

instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1 = v.val) ∨ (v.val + 1 = u.val)))

/-- A vertex of the path graph has at most two neighbours. -/
theorem path_degree_le_two (n : ℕ) (S : Finset (Fin n)) (v : Fin n) :
    (S.filter (fun u => (pathGraph n).Adj v u)).card ≤ 2 := by
  have hsub : S.filter (fun u => (pathGraph n).Adj v u) ⊆
      {u | u.val + 1 = v.val ∨ v.val + 1 = u.val}.toFinset := by
    intro u hu
    simp only [Finset.mem_filter] at hu
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
    have h2 : (v.val + 1 = u.val) \/ (u.val + 1 = v.val) := hu.2
    exact h2.symm
  refine (Finset.card_le_card hsub).trans ?_
  -- the candidate neighbours are determined by their values v-1 and v+1
  have : ({u : Fin n | u.val + 1 = v.val ∨ v.val + 1 = u.val} : Set (Fin n)).ncard ≤ 2 := by
    have hsub2 : ({u : Fin n | u.val + 1 = v.val ∨ v.val + 1 = u.val} : Set (Fin n)) ⊆
        {⟨v.val - 1, by omega⟩, ⟨min (v.val + 1) (n - 1), by omega⟩} := by
      intro u hu
      simp only [Set.mem_ofPred_eq] at hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hu with hu | hu
      · left; ext; simp; omega
      · right; ext; simp; omega
    calc ({u : Fin n | u.val + 1 = v.val ∨ v.val + 1 = u.val} : Set (Fin n)).ncard
        ≤ ({⟨v.val - 1, by omega⟩, ⟨min (v.val + 1) (n - 1), by omega⟩} : Set (Fin n)).ncard :=
          Set.ncard_le_ncard hsub2 (Set.toFinite _)
      _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
  rwa [Set.ncard_eq_toFinset_card'] at this

/-- Every path graph is 2-degenerate. -/
theorem path_is_two_degenerate (n : ℕ) : IsDegenerate (pathGraph n) 2 := by
  intro S hS
  obtain ⟨v, hv⟩ := hS
  exact ⟨v, hv, path_degree_le_two n S v⟩

/-- The empty recolouring sequence connects a colouring to itself. -/
theorem recolorReach_self {V : Type*} (G : SimpleGraph V) (k : ℕ) (f : V → Fin k) :
    RecolorReach G k 0 f f :=
  RecolorReach.refl f

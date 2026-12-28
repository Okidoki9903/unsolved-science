import Mathlib

/-!
# Representation numbers of word-representable graphs (MATH-10255)

A graph `G` is `k`-representable if there is a word over its vertices in which every
vertex occurs exactly `k` times and two distinct vertices are adjacent exactly when
they alternate in the word. The representation number `R(G)` is the least such `k`.
The open question asks whether there is a graph on `n` vertices with
`R(G) > ⌊n / 2⌋`. The largest known representation number is `⌊n / 2⌋`.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and does not settle it.
-/

/-- The subword of `w` consisting of the letters `u` and `v`. -/
def subword {V : Type*} [DecidableEq V] (w : List V) (u v : V) : List V :=
  w.filter (fun x => x = u || x = v)

/-- Boolean test: no two consecutive entries of `s` are equal. -/
def alternatingList {V : Type*} [DecidableEq V] (s : List V) : Bool :=
  (s.zip s.tail).all (fun p => p.1 != p.2)

/-- `u` and `v` alternate in `w` if both occur in `w` and no two consecutive letters of
the subword of `w` formed by `u` and `v` are equal. -/
def Alternates {V : Type*} [DecidableEq V] (w : List V) (u v : V) : Prop :=
  u ∈ w ∧ v ∈ w ∧ alternatingList (subword w u v) = true

instance {V : Type*} [DecidableEq V] (w : List V) (u v : V) : Decidable (Alternates w u v) := by
  unfold Alternates; infer_instance

/-- `w` is a `k`-representation of `G`: every vertex occurs exactly `k` times, and two
distinct vertices are adjacent iff they alternate in `w`. -/
def IsKRepresentation {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (w : List V) : Prop :=
  1 ≤ k ∧ (∀ v : V, w.count v = k) ∧ ∀ u v : V, u ≠ v → (G.Adj u v ↔ Alternates w u v)

instance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (w : List V) : Decidable (IsKRepresentation G k w) := by
  unfold IsKRepresentation; infer_instance

/-- `G` is `k`-representable. -/
def IsKRepresentable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ w : List V, (∀ v : V, w.count v = k) ∧ ∀ u v : V, u ≠ v → (G.Adj u v ↔ Alternates w u v)

/-- The representation number of `G`: the least `k` such that `G` is `k`-representable.
For a graph that is not word-representable this is `0` (the junk value of `sInf ∅`);
such graphs are excluded in the statement of the open question below. -/
noncomputable def representationNumber {V : Type*} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKRepresentable G k}

/-- The open question (MATH-10255): is there a word-representable graph on `n ≥ 4`
vertices whose representation number is greater than `⌊n / 2⌋`? (For `n = 2` and `n = 3`,
non-complete graphs such as `E₂` and `P₃` have representation number `2 > ⌊n / 2⌋ = 1`.) -/
def ExistsGraphRepresentationAboveHalf : Prop :=
  ∃ (n : ℕ), 4 ≤ n ∧ ∃ (G : SimpleGraph (Fin n)), (∃ k, IsKRepresentable G k) ∧
    n / 2 < representationNumber G

/-- The complete graph on two vertices is 1-representable, via the word `01`. -/
theorem complete_two_one_representable :
    IsKRepresentable (⊤ : SimpleGraph (Fin 2)) 1 := by
  refine ⟨by decide, [0, 1], ?_, ?_⟩ <;> decide

/-- The edgeless graph on two vertices is 2-representable, via the word `0011`. -/
theorem edgeless_two_two_representable :
    IsKRepresentable (⊥ : SimpleGraph (Fin 2)) 2 := by
  refine ⟨by decide, [0, 0, 1, 1], ?_, ?_⟩ <;> decide

/-- Any word in which both `0` and `1` occur exactly once is `[0, 1]` or `[1, 0]`. -/
theorem length_fin_two (w : List (Fin 2)) : w.length = w.count 0 + w.count 1 := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [List.length_cons, List.count_cons, List.count_cons]
    fin_cases a <;> simp <;> omega

/-- Any word in which both `0` and `1` occur exactly once is `[0, 1]` or `[1, 0]`. -/
theorem word_two_once (w : List (Fin 2)) (h0 : w.count 0 = 1) (h1 : w.count 1 = 1) :
    w = [0, 1] ∨ w = [1, 0] := by
  have hlen : w.length = 2 := by rw [length_fin_two, h0, h1]
  match w, hlen with
  | [a, b], _ =>
    fin_cases a <;> fin_cases b <;> simp_all

/-- The edgeless graph on two vertices is not 1-representable. -/
theorem edgeless_two_not_one_representable :
    ¬ IsKRepresentable (⊥ : SimpleGraph (Fin 2)) 1 := by
  rintro ⟨_, w, hw, hadj⟩
  have h := hadj 0 1 (by decide)
  simp only [SimpleGraph.bot_adj, false_iff] at h
  rcases word_two_once w (hw 0) (hw 1) with rfl | rfl
  · exact h (by decide)
  · exact h (by decide)

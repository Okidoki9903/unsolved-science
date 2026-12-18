import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

namespace HoleCyclic

variable {V : Type*}

/-- An actual undirected edge together with an indicated endpoint. -/
abbrev Dart (G : SimpleGraph V) := { p : V × V // G.Adj p.1 p.2 }

def reverse {G : SimpleGraph V} (d : Dart G) : Dart G :=
  ⟨(d.val.2, d.val.1), d.property.symm⟩

@[simp] theorem reverse_reverse {G : SimpleGraph V} (d : Dart G) :
    reverse (reverse d) = d := by
  rcases d with ⟨⟨u, v⟩, h⟩
  rfl

theorem reverse_ne {G : SimpleGraph V} (d : Dart G) : reverse d ≠ d := by
  intro heq
  exact G.ne_of_adj d.property ((congrArg (fun e : Dart G => e.val.1) heq).symm)

def next {n : ℕ} (i : Fin (n + 4)) : Fin (n + 4) :=
  ⟨(i.val + 1) % (n + 4), Nat.mod_lt _ (by omega)⟩

theorem next_next_ne {n : ℕ} (i : Fin (n + 4)) : next (next i) ≠ i := by
  intro e
  have e' := congrArg Fin.val e
  change ((i.val + 1) % (n + 4) + 1) % (n + 4) = i.val at e'
  have hi := i.isLt
  by_cases inner : i.val + 1 < n + 4
  · rw [Nat.mod_eq_of_lt inner] at e'
    by_cases outer : i.val + 1 + 1 < n + 4
    · rw [Nat.mod_eq_of_lt outer] at e'
      omega
    · have he : i.val + 1 + 1 = n + 4 := by omega
      rw [he, Nat.mod_self] at e'
      omega
  · have he : i.val + 1 = n + 4 := by omega
    rw [he, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < n + 4 by omega)] at e'
    omega

/-- A chordless cycle of length at least four, with a cyclic ordering. -/
structure Hole (G : SimpleGraph V) where
  sizeMinusFour : ℕ
  vertex : Fin (sizeMinusFour + 4) → V
  vertex_injective : Function.Injective vertex
  edge (i) : G.Adj (vertex i) (vertex (next i))
  noChord (i j) : G.Adj (vertex i) (vertex j) → j = next i ∨ i = next j

def Hole.dart {G : SimpleGraph V} (C : Hole G) (i : Fin (C.sizeMinusFour + 4)) :
    Dart G := ⟨(C.vertex i, C.vertex (next i)), C.edge i⟩

theorem Hole.corner_ne {G : SimpleGraph V} (C : Hole G) (i : Fin (C.sizeMinusFour + 4)) :
    reverse (C.dart i) ≠ C.dart (next i) := by
  intro e
  have e' := congrArg (fun d : Dart G => d.val.2) e
  exact next_next_ne i (C.vertex_injective e').symm

/-- Adjacency either joins both incidences of an edge or the two at one corner of a hole. -/
def IncidenceAdj (G : SimpleGraph V) (d e : Dart G) : Prop :=
  e = reverse d ∨
  ∃ (C : Hole G) (i : Fin (C.sizeMinusFour + 4)),
    (d = reverse (C.dart i) ∧ e = C.dart (next i)) ∨
    (e = reverse (C.dart i) ∧ d = C.dart (next i))

def incidenceGraph (G : SimpleGraph V) : SimpleGraph (Dart G) where
  Adj := IncidenceAdj G
  symm := by
    constructor
    intro d e h
    rcases h with h | ⟨C, i, h⟩
    · exact Or.inl (by rw [h, reverse_reverse])
    · exact Or.inr ⟨C, i, h.symm⟩
  loopless := by
    constructor
    intro d h
    rcases h with h | ⟨C, i, h | h⟩
    · exact reverse_ne d h.symm
    · exact C.corner_ne i (h.1.symm.trans h.2)
    · exact C.corner_ne i (h.1.symm.trans h.2)

/-- The original orientation requirement, expressed by a choice of arrow at each edge. -/
def HoleCyclicallyOrientable (G : SimpleGraph V) : Prop :=
  ∃ forward : Dart G → Bool,
    (∀ d, forward (reverse d) ≠ forward d) ∧
    (∀ C : Hole G, ∃ sense, ∀ i, forward (C.dart i) = sense)

theorem const_of_next {n : ℕ} (f : Fin (n + 4) → Bool)
    (consistent : ∀ i, f i = f (next i)) :
    ∀ i, f i = f 0 := by
  suffices main : ∀ k (hk : k < n + 4), f ⟨k, hk⟩ = f 0 by
    intro i
    exact main i.val i.isLt
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk
    have hkl : k < n + 4 := by omega
    have hnext : next (⟨k, hkl⟩ : Fin (n + 4)) = ⟨k + 1, hk⟩ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hk
    rw [← hnext, ← consistent, ih hkl]

/-- GROW 2024, Recognition of Cyclically Orientable Graphs, Problem 1. -/
theorem orientation_free_characterization (G : SimpleGraph V) :
    HoleCyclicallyOrientable G ↔ Nonempty ((incidenceGraph G).Coloring Bool) := by
  constructor
  · rintro ⟨forward, arrows, holes⟩
    refine ⟨SimpleGraph.Coloring.mk forward ?_⟩
    intro d e adj
    change IncidenceAdj G d e at adj
    rcases adj with rfl | ⟨C, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (arrows d).symm
    · obtain ⟨sense, hs⟩ := holes C
      rw [hs (next i), ← hs i]
      exact arrows (C.dart i)
    · obtain ⟨sense, hs⟩ := holes C
      rw [hs (next i), ← hs i]
      exact (arrows (C.dart i)).symm
  · rintro ⟨colors⟩
    have arrows (d : Dart G) : colors (reverse d) ≠ colors d :=
      (colors.valid (Or.inl rfl : IncidenceAdj G d (reverse d))).symm
    refine ⟨colors, arrows, ?_⟩
    intro C
    refine ⟨colors (C.dart 0), const_of_next (fun i => colors (C.dart i)) ?_⟩
    intro i
    have incident : IncidenceAdj G (reverse (C.dart i)) (C.dart (next i)) :=
      Or.inr ⟨C, i, Or.inl ⟨rfl, rfl⟩⟩
    have otherColors := arrows (C.dart i)
    have twoColors := colors.valid incident
    cases hA : colors (reverse (C.dart i)) <;>
      cases hB : colors (C.dart i) <;>
      cases hC : colors (C.dart (next i)) <;>
      simp_all

end HoleCyclic

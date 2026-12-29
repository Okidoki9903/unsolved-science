import Mathlib

/-!
# MATH-10466: GCH and Suslin trees of height aleph two
Source: https://en.wikipedia.org/wiki/Suslin_tree
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/



/-- The Generalized Continuum Hypothesis at aleph 0 and above. -/
def SuslinGCH : Prop := ∀ c : Cardinal.{0}, Cardinal.aleph0 ≤ c → (2 : Cardinal.{0}) ^ c = Order.succ c

/-- Definition of an aleph-2 Suslin tree. -/
def IsAlephTwoSuslinTree (T : Type) (r : T → T → Prop) : Prop :=
  (∀ x, ¬ r x x) ∧
  (∀ x y z, r x y → r y z → r x z) ∧
  (∀ x, IsWellOrder {y // r y x} (fun a b => r a.1 b.1)) ∧
  ∃ h : T → Ordinal,
    (∀ x y, r x y → h x < h y) ∧
    (∀ x (α : Ordinal), α < h x → ∃ y, r y x ∧ h y = α) ∧
    (∀ α : Ordinal, α.card < Cardinal.aleph (2 : Ordinal.{0}) → ∃ x, h x = α) ∧
    (∀ x, (h x).card < Cardinal.aleph (2 : Ordinal.{0})) ∧
    (∀ C : Set T, (∀ x ∈ C, ∀ y ∈ C, x = y ∨ r x y ∨ r y x) → Cardinal.mk C < Cardinal.aleph (2 : Ordinal.{0})) ∧
    (∀ A : Set T, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ r x y ∧ ¬ r y x) → Cardinal.mk A < Cardinal.aleph (2 : Ordinal.{0}))

/-- The open question: Does GCH imply the existence of an aleph-2 Suslin tree? -/
noncomputable def GCHImpliesAlephTwoSuslinTree : Prop :=
  SuslinGCH → ∃ (T : Type) (r : T → T → Prop), IsAlephTwoSuslinTree T r

/-- Irreflexivity is a necessary condition for a strict partial order. -/
theorem irreflexive_of_suslin (T : Type) (r : T → T → Prop) (h : IsAlephTwoSuslinTree T r) :
    ∀ x, ¬ r x x := h.1

/-- Transitivity is a necessary condition for a strict partial order. -/
theorem transitive_of_suslin (T : Type) (r : T → T → Prop) (h : IsAlephTwoSuslinTree T r) :
    ∀ x y z, r x y → r y z → r x z := h.2.1

/-- Every singleton is a chain of cardinality below aleph two. -/
theorem alephTwoSuslin_singleton_small (T : Type) (r : T → T → Prop)
    (h : IsAlephTwoSuslinTree T r) (x : T) :
    Cardinal.mk ({x} : Set T) < Cardinal.aleph (2 : Ordinal.{0}) := by
  obtain ⟨_, _, _, g, _, _, _, _, chains, _⟩ := h
  apply chains {x}
  intro a ha b hb
  left
  exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm

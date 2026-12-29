import Mathlib

/-!
# Bellman's Lost-in-a-Forest Problem
Problem ID: MATH-10172
Source: https://en.wikipedia.org/wiki/Bellman%27s_lost-in-a-forest_problem
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open Set

/-- A Bellman escape path for a forest F is a continuous curve starting at 0 such that
for every starting point x in the interior and every rotation u, the path eventually
exits the forest. -/
def IsBellmanEscapePath (F : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ γ 0 = 0 ∧
  ∀ x ∈ interior F, ∀ u, ‖u‖ = 1 → ∃ t ∈ Icc 0 1, x + u * γ t ∉ interior F

/-- The length of the shortest Bellman escape path for a forest F. -/
noncomputable def bellmanEscapeLength (F : Set ℂ) : ENNReal :=
  ⨅ (γ : ℝ → ℂ) (_ : IsBellmanEscapePath F γ), (eVariationOn γ (Icc 0 1) : ENNReal)

/-- The Bellman Lost-in-a-Forest Problem for compact convex forests.
The forest's shape and size are known, the starting position and orientation are unknown,
and the hiker follows a predetermined nonadaptive path. -/
def BellmanLostForestProblem (L : Set ℂ → ENNReal) : Prop :=
  ∀ F : Set ℂ, IsCompact F → Convex ℝ F → (interior F).Nonempty → L F = bellmanEscapeLength F

/-- If a curve γ is a Bellman escape path for F, then bellmanEscapeLength F ≤ eVariationOn γ. -/
theorem bellmanEscapeLength_le_variation (F : Set ℂ) (γ : ℝ → ℂ) (h : IsBellmanEscapePath F γ) :
    bellmanEscapeLength F ≤ eVariationOn γ (Icc 0 1) := by
  unfold bellmanEscapeLength
  exact iInf_le_of_le γ (iInf_le_of_le h le_rfl)

/-- If γ is an escape path for G and F ⊆ G, then γ is an escape path for F. -/
theorem isBellmanEscapePath_mono {F G : Set ℂ} {γ : ℝ → ℂ} (hF : F ⊆ G) (h : IsBellmanEscapePath G γ) :
    IsBellmanEscapePath F γ := by
  unfold IsBellmanEscapePath at *
  obtain ⟨hc, h0, he⟩ := h
  refine ⟨hc, h0, fun x hx u hu ↦ ?_⟩
  have hxG : x ∈ interior G := interior_mono hF hx
  obtain ⟨t, ht, h_out⟩ := he x hxG u hu
  exact ⟨t, ht, fun h_in ↦ h_out (interior_mono hF h_in)⟩

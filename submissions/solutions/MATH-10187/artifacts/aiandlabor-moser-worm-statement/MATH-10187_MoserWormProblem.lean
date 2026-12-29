import Mathlib

/-!
# Moser's Worm Problem (MATH-10187)
Source: https://en.wikipedia.org/wiki/Moser%27s_worm_problem
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
MoserWormProblem a asserts that a is the unknown optimal area. Worms may intersect themselves;
only translations and rotations are allowed.
-/

open MeasureTheory Set

/-- A worm is a continuous curve of length 1 in the complex plane. -/
def IsMoserWorm (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ eVariationOn γ (Icc 0 1) = 1

/-- A set C is a Moser cover if every worm can be placed inside C via rotation and translation. -/
def IsMoserCover (C : Set ℂ) : Prop :=
  ∀ γ, IsMoserWorm γ → ∃ (u b : ℂ), ‖u‖ = 1 ∧ ∀ t ∈ Icc 0 1, u * γ t + b ∈ C

/-- The area of the smallest Moser cover. -/
noncomputable def moserWormArea : ENNReal :=
  ⨅ C : ({C : Set ℂ // MeasurableSet C ∧ IsMoserCover C}), volume C.val

/-- The area of the smallest convex Moser cover. -/
noncomputable def moserConvexWormArea : ENNReal :=
  ⨅ C : ({C : Set ℂ // MeasurableSet C ∧ IsMoserCover C ∧ Convex ℝ C}), volume C.val

/-- The open problem statement. -/
def MoserWormProblem (a : ENNReal) : Prop := moserWormArea = a

/-- Monotonicity of the infimum: if C1 is a cover and C1 ⊆ C2, then C2 is a cover. -/
theorem moser_cover_mono {C1 C2 : Set ℂ} (h : IsMoserCover C1) (sub : C1 ⊆ C2) : IsMoserCover C2 :=
  fun γ hγ => let ⟨u, b, hu, hγC1⟩ := h γ hγ; ⟨u, b, hu, fun t ht => sub (hγC1 t ht)⟩

/-- Every convex Moser cover has area at least the convex Moser worm area. -/
theorem moserConvexWormArea_le {C : Set ℂ} (hm : MeasurableSet C)
    (hc : IsMoserCover C) (hv : Convex ℝ C) : moserConvexWormArea ≤ volume C :=
  iInf_le (fun D : ({C : Set ℂ // MeasurableSet C ∧ IsMoserCover C ∧ Convex ℝ C}) =>
    volume D.val) ⟨C, hm, hc, hv⟩

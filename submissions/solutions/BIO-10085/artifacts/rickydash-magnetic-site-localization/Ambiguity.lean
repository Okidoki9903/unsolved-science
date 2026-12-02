import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MonarchField

/-- Any single estimate for one reading shared by two sites incurs at least
half their separation on one of the two sites. -/
theorem shared_reading_radius {X : Type*} [PseudoMetricSpace X] (a b z : X) :
    dist a b / 2 ≤ max (dist a z) (dist b z) := by
  have h := dist_triangle a z b
  rw [dist_comm z b] at h
  have h₁ := le_max_left (dist a z) (dist b z)
  have h₂ := le_max_right (dist a z) (dist b z)
  linarith

private theorem midpoint_box (x y : ℝ)
    (lx : 27673 - 17/2 ≤ x) (ux : x ≤ 27673 + 17/2)
    (ly : 59603/2 - 5 ≤ y) (uy : y ≤ 59603/2 + 5) :
    (x-27673)^2 + (y-59603/2)^2 ≤ 389/4 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr lx) (sub_nonneg.mpr ux),
             mul_nonneg (sub_nonneg.mpr ly) (sub_nonneg.mpr uy)]

/-- Both published 2014 field vectors admit this same reading within ten nT,
even if every component was rounded to the nearest whole nT. -/
theorem two_occupied_sites_at_ten (x y : ℝ)
    (h : (27681 - 1/2 ≤ x ∧ x ≤ 27681 + 1/2 ∧ 29806 - 1/2 ≤ y ∧ y ≤ 29806 + 1/2) ∨
         (27665 - 1/2 ≤ x ∧ x ≤ 27665 + 1/2 ∧ 29797 - 1/2 ≤ y ∧ y ≤ 29797 + 1/2)) :
    (x-27673)^2 + (y-59603/2)^2 < 10^2 := by
  have bound : (x-27673)^2 + (y-59603/2)^2 ≤ 389/4 := by
    rcases h with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ <;> apply midpoint_box <;> linarith
  linarith

end MonarchField

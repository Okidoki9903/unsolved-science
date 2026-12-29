import Mathlib

/-!
# Disk Covering Problem
Problem ID: MATH-10138
Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Covering_and_packing
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/


/-- The squared Euclidean distance between two points in the plane. -/
def distSq (p1 p2 : ℝ × ℝ) : ℝ := (p1.1 - p2.1)^2 + (p1.2 - p2.2)^2

/-- The closed unit disk in the plane. -/
def isUnitDisk (p : ℝ × ℝ) : Prop := p.1^2 + p.2^2 ≤ 1

/-- Predicate for whether n disks of radius r cover the unit disk. -/
def coversUnitDisk (n : ℕ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ c : Fin n → ℝ × ℝ, ∀ p, isUnitDisk p → ∃ i, distSq p (c i) ≤ r^2

/-- The minimal radius r such that n disks cover the unit disk. -/
noncomputable def DiskCoveringRadius (n : ℕ) (r : ℝ) : Prop :=
  1 ≤ n ∧ coversUnitDisk n r ∧ ∀ s : ℝ, coversUnitDisk n s → r ≤ s

/-- One disk of radius 1 centered at the origin covers the unit disk. -/
theorem one_disk_radius_one_covers : coversUnitDisk 1 1 := by
  refine ⟨by norm_num, fun _ => (0, 0), fun p hp => ⟨0, ?_⟩⟩
  unfold isUnitDisk at hp
  simp only [distSq, sub_zero, one_pow]
  exact hp

/-- Covering is monotone in the radius. -/
theorem covering_monotone (n : ℕ) (r t : ℝ) (h : r ≤ t) (hr : coversUnitDisk n r) :
    coversUnitDisk n t := by
  obtain ⟨h0, c, hc⟩ := hr
  refine ⟨h0.trans h, c, fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := hc p hp
  exact ⟨i, hi.trans (pow_le_pow_left₀ h0 h 2)⟩

/-- The optimal covering radius is at most 1. -/
theorem diskCoveringRadius_le_one (n : ℕ) (r : ℝ) (h : DiskCoveringRadius n r) : r ≤ 1 := by
  obtain ⟨hn, _, hmin⟩ := h
  apply hmin 1
  refine ⟨by norm_num, fun _ => (0, 0), fun p hp => ⟨⟨0, hn⟩, ?_⟩⟩
  unfold isUnitDisk at hp
  simp only [distSq, sub_zero, one_pow]
  exact hp

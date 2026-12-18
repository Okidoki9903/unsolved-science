import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SurfaceMotion

def shear (k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + k * p.1)
def area (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1
def squaredLength (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- Every transverse shear preserves oriented area for every pair of vectors. -/
theorem preserves_area (k : ℝ) (p q : ℝ × ℝ) :
    area (shear k p) (shear k q) = area p q := by
  unfold area shear
  simp only
  ring

/-- An area-preserving shear can stretch the same unit vector beyond any bound. -/
theorem unbounded_stretch (B : ℝ) :
    ∃ k : ℝ, (∀ p q : ℝ × ℝ, area (shear k p) (shear k q) = area p q) ∧
      B ^ 2 < squaredLength (shear k (1, 0)) := by
  refine ⟨B, preserves_area B, ?_⟩
  simp only [squaredLength, shear, mul_one, zero_add, one_pow]
  linarith

/-- Squaring the positive solution of λ²−kλ−1=0 gives the larger
characteristic root of a unit-determinant simple shear when k≥0. -/
theorem stretch_equation (k l : ℝ) (h : l ^ 2 - k * l - 1 = 0) :
    (l ^ 2) ^ 2 - (2 + k ^ 2) * l ^ 2 + 1 = 0 := by
  calc
    _ = (l ^ 2 + k * l - 1) * (l ^ 2 - k * l - 1) := by ring
    _ = 0 := by rw [h, mul_zero]

/-- The exact minimum squared vector error of a normal-only estimate in an
orthonormal tangent–normal frame is the squared tangential displacement. -/
theorem normal_model_floor (x y z : ℝ) :
    (∀ a : ℝ, x ^ 2 + y ^ 2 ≤ x ^ 2 + y ^ 2 + (z - a) ^ 2) ∧
    ∃ a : ℝ, x ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 + (z - a) ^ 2 := by
  constructor
  · intro a
    exact le_add_of_nonneg_right (sq_nonneg (z - a))
  · exact ⟨z, by ring⟩

end SurfaceMotion

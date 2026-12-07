import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Extending Erdős's modular parabola in the ordinary integer grid

`blocked_iff_partner` characterizes, exactly over the integers, when a new point
creates a collinear triple with the fixed parabola base. It suffices to test a
single partner for each possible first base column. The modular criterion alone
cannot decide ordinary collinearity; the last test retains the integral lifts.
-/

namespace ModularParabola

variable {p : ℕ} [Fact p.Prime]

/-- Least nonnegative integer representatives are the actual grid coordinates. -/
def rep (x : ZMod p) : ℤ := x.val

/-- Signed doubled area through two lifted base points and a test point. -/
def area (a b u v : ZMod p) : ℤ :=
  (rep b - rep a) * (rep v - rep (a ^ 2)) -
    (rep (b ^ 2) - rep (a ^ 2)) * (rep u - rep a)

private theorem cast_rep (x : ZMod p) : ((rep x : ℤ) : ZMod p) = x := by
  simp [rep]

private theorem modular_area (a b u v : ZMod p) :
    (area a b u v : ZMod p) =
      (b - a) * ((a - u) * (b - u) - (u ^ 2 - v)) := by
  simp only [area, Int.cast_sub, Int.cast_mul, cast_rep]
  ring

/-- The base by itself contains no three collinear points, for every prime p. -/
theorem base_no_three (a b c : ZMod p) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    area a b c (c ^ 2) ≠ 0 := by
  intro h
  have hmod := modular_area a b c (c ^ 2)
  rw [h, Int.cast_zero, sub_self, sub_zero] at hmod
  exact (mul_ne_zero (sub_ne_zero.mpr hab.symm)
    (mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hbc))) hmod.symm

/-- The only possible partner of base column `a` in a secant through `(u,v)`. -/
noncomputable def partner (u v a : ZMod p) : ZMod p :=
  u + (u ^ 2 - v) / (a - u)

/-- For an off-base grid point, testing all unordered pairs is equivalent to
running one exact signed-area test per base column other than `u`, ignoring
self-pairs. Both sides concern the ordinary integer grid. -/
theorem blocked_iff_partner (u v : ZMod p) (hoff : u ^ 2 ≠ v) :
    (∃ a b : ZMod p, a ≠ b ∧ area a b u v = 0) ↔
      ∃ a : ZMod p, a ≠ u ∧ a ≠ partner u v a ∧ area a (partner u v a) u v = 0 := by
  constructor
  · rintro ⟨a, b, hab, hz⟩
    have hmod := modular_area a b u v
    rw [hz, Int.cast_zero] at hmod
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hmod.symm).resolve_left
      (sub_ne_zero.mpr hab.symm))
    have hau : a ≠ u := by
      intro h
      rw [h, sub_self, zero_mul] at heq
      exact hoff (sub_eq_zero.mp heq.symm)
    have hdiv : (b - u) = (u ^ 2 - v) / (a - u) :=
      (eq_div_iff (sub_ne_zero.mpr hau)).mpr (by rw [mul_comm]; exact heq)
    have hb : b = partner u v a := by
      unfold partner
      rw [← hdiv]
      abel
    exact ⟨a, hau, hb ▸ hab, hb ▸ hz⟩
  · rintro ⟨a, _, hne, hz⟩
    exact ⟨a, partner u v a, hne, hz⟩

end ModularParabola

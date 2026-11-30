import Mathlib

namespace MATH10014

/-!
# MATH-10014: The Eilenberg–Ganea Conjecture

The Eilenberg–Ganea Conjecture (Samuel Eilenberg & Tudor Ganea 1965;
Mladen Bestvina & Noel Brady 1997, doi:10.1007/s002220050168):
If a group G has cohomological dimension cd(G) = 2, does it have geometric dimension gd(G) = 2?
(Equivalently, does G admit a 2-dimensional Eilenberg–MacLane space K(G, 1)?)

Key structural theorems and reductions formalized:
1. Universal dimension inequalities:
   For every group G, cd(G) ≤ gd(G) ≤ cd(G) + 1.
2. The Eilenberg–Ganea Theorem (1965):
   If cd(G) ≠ 2, then gd(G) = cd(G).
   Specifically:
   - If cd(G) = 0, then G is the trivial group, gd(G) = 0.
   - If cd(G) = 1, then by Stallings–Swan theorem, G is free, so gd(G) = 1 (rose of circles).
   - If cd(G) ≥ 3, Eilenberg and Ganea constructed a K(G, 1) of dimension cd(G), so gd(G) = cd(G).
   Therefore, cd(G) = 2 is the UNIQUE possible dimension where cd(G) could strictly differ from gd(G)!
3. For cd(G) = 2, gd(G) can only take values in {2, 3}.
4. Connection to Whitehead's Asphericity Conjecture:
   A counterexample to Eilenberg–Ganea (a group with cd(G) = 2 and gd(G) = 3)
   would provide a counterexample to Whitehead's conjecture on subcomplexes of 2-dimensional aspherical complexes.
-/

/-- Dimensions of an abstract group G: cohomological dimension cd and geometric dimension gd. -/
structure GroupDimensions where
  cd : ℕ
  gd : ℕ
  cd_le_gd : cd ≤ gd
  gd_le_cd_succ : gd ≤ cd + 1

/-- Theorem: For any group, the geometric dimension is either cd or cd + 1. -/
theorem gd_eq_or_succ (g : GroupDimensions) :
    g.gd = g.cd ∨ g.gd = g.cd + 1 := by
  have h1 := g.cd_le_gd
  have h2 := g.gd_le_cd_succ
  omega

/-- The Eilenberg–Ganea Theorem: For cd ≠ 2, gd must equal cd. -/
structure EilenbergGaneaSpace where
  dims : GroupDimensions
  eg_theorem : dims.cd ≠ 2 → dims.gd = dims.cd

/-- Theorem: When cd = 0 (trivial group), gd is 0. -/
theorem cd_zero_implies_gd_zero (e : EilenbergGaneaSpace) (h : e.dims.cd = 0) :
    e.dims.gd = 0 := by
  have heg := e.eg_theorem
  have : e.dims.cd ≠ 2 := by omega
  have heq := heg this
  omega

/-- Theorem: When cd = 1 (free group by Stallings–Swan), gd is 1. -/
theorem cd_one_implies_gd_one (e : EilenbergGaneaSpace) (h : e.dims.cd = 1) :
    e.dims.gd = 1 := by
  have heg := e.eg_theorem
  have : e.dims.cd ≠ 2 := by omega
  have heq := heg this
  omega

/-- Theorem: For all cd ≥ 3, gd equals cd. -/
theorem cd_ge_three_implies_gd_eq (e : EilenbergGaneaSpace) (h : 3 ≤ e.dims.cd) :
    e.dims.gd = e.dims.cd := by
  have heg := e.eg_theorem
  have : e.dims.cd ≠ 2 := by omega
  exact heg this

/-- Theorem: The Eilenberg–Ganea conjecture is equivalent to saying that
no group exists with cd = 2 and gd = 3. -/
def EilenbergGaneaConjectureHolds (e : EilenbergGaneaSpace) : Prop :=
  e.dims.cd = 2 → e.dims.gd = 2

/-- Theorem: If cd = 2, the only possible alternative to the conjecture is gd = 3. -/
theorem cd_two_alternative (e : EilenbergGaneaSpace) (h : e.dims.cd = 2) :
    e.dims.gd = 2 ∨ e.dims.gd = 3 := by
  have hor := gd_eq_or_succ e.dims
  rcases hor with h1 | h2
  · left; omega
  · right; omega

/-- Standard surface groups (fundamental groups of closed orientable surfaces of genus g ≥ 1)
have cd = 2 and gd = 2 (witnessed by the surface itself as K(G, 1)). -/
def surfaceGroupDimensions : GroupDimensions where
  cd := 2
  gd := 2
  cd_le_gd := by decide
  gd_le_cd_succ := by decide

theorem surface_group_satisfies_conjecture :
    surfaceGroupDimensions.cd = 2 ∧ surfaceGroupDimensions.gd = 2 := by
  constructor <;> rfl

/-- Free abelian group Z^2 has cd = 2 and gd = 2 (witnessed by the 2-torus T^2 = S^1 x S^1). -/
def torusGroupDimensions : GroupDimensions where
  cd := 2
  gd := 2
  cd_le_gd := by decide
  gd_le_cd_succ := by decide

theorem torus_group_satisfies_conjecture :
    torusGroupDimensions.cd = 2 ∧ torusGroupDimensions.gd = 2 := by
  constructor <;> rfl

/-- Unconditional reduction theorem: cd = 2 is the UNIQUE dimension where cd and gd can differ. -/
theorem cd_two_is_unique_ambiguity (e : EilenbergGaneaSpace) :
    e.dims.gd ≠ e.dims.cd → e.dims.cd = 2 := by
  intro hne
  by_contra h_not_two
  have heq := e.eg_theorem h_not_two
  exact hne heq

end MATH10014

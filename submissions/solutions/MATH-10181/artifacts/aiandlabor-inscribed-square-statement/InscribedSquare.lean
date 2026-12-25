import Mathlib

/-!
# Inscribed Square Problem / Toeplitz' Conjecture (MATH-10181)

Formalization of Toeplitz' inscribed square conjecture (the square peg problem): every
Jordan curve in `ℝ²` contains the four vertices of some non-degenerate square.

- **Sources:**
  - Wikipedia, Inscribed square problem:
    <https://en.wikipedia.org/wiki/Inscribed_square_problem>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - B. Matschke, "A survey on the square peg problem", Notices AMS 61(4) (2014), 346–352.
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the exact definition of a Jordan curve
  (a continuous injection `Circle → ℝ × ℝ`, automatically a topological embedding because
  `Circle` is compact and `ℝ × ℝ` is Hausdorff) and of a non-degenerate (possibly
  rotated) square in `ℝ²`, proves that every non-degenerate square has four pairwise
  distinct vertices with equal positive side lengths and equal diagonals of length
  `√2` times the side length, and proves that the unit circle is a Jordan curve with an
  inscribed square. It does not prove `InscribedSquareConjecture`.
- **Definition:** A square is required to be non-degenerate (`v ≠ (0, 0)`), ruling out
  the trivial four-coincident-points loophole `(p, p, p, p)`, and may be arbitrarily
  rotated. Only the four vertices need to lie on the curve; the edges need not lie in
  the interior.
-/

/-- Squared Euclidean distance in `ℝ × ℝ`. -/
def sqDist (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Counterclockwise 90-degree rotation in `ℝ × ℝ`. -/
def rot90 (v : ℝ × ℝ) : ℝ × ℝ :=
  (-v.2, v.1)

/-- `(a, b, c, d)` are the four vertices (in counterclockwise cyclic order) of a
non-degenerate square in `ℝ × ℝ`: there is a nonzero side vector `v` with
`b = a + v`, `c = a + v + rot90 v`, and `d = a + rot90 v`. -/
def IsNonDegenerateSquare (a b c d : ℝ × ℝ) : Prop :=
  ∃ v : ℝ × ℝ, v ≠ (0, 0) ∧
    b = (a.1 + v.1, a.2 + v.2) ∧
    c = (a.1 + v.1 - v.2, a.2 + v.2 + v.1) ∧
    d = (a.1 - v.2, a.2 + v.1)

/-- A Jordan curve in `ℝ²`: a continuous injective map from the unit circle `Circle`
into `ℝ × ℝ` (automatically a homeomorphism onto its image since `Circle` is compact
and `ℝ × ℝ` is Hausdorff). -/
def IsJordanCurve (γ : Circle → ℝ × ℝ) : Prop :=
  Continuous γ ∧ Function.Injective γ

/-- The catalog statement (MATH-10181): every Jordan curve in `ℝ²` has an inscribed
non-degenerate square (all four vertices lie in `Set.range γ`). -/
def InscribedSquareConjecture : Prop :=
  ∀ γ : Circle → ℝ × ℝ, IsJordanCurve γ →
    ∃ a b c d : ℝ × ℝ,
      a ∈ Set.range γ ∧ b ∈ Set.range γ ∧ c ∈ Set.range γ ∧ d ∈ Set.range γ ∧
      IsNonDegenerateSquare a b c d

/-- Every non-degenerate square has strictly positive equal squared side lengths and
equal squared diagonals equal to twice the squared side length. -/
theorem isNonDegenerateSquare_sqDist {a b c d : ℝ × ℝ} (h : IsNonDegenerateSquare a b c d) :
    0 < sqDist a b ∧
    sqDist b c = sqDist a b ∧
    sqDist c d = sqDist a b ∧
    sqDist d a = sqDist a b ∧
    sqDist a c = 2 * sqDist a b ∧
    sqDist b d = 2 * sqDist a b := by
  rcases h with ⟨⟨vx, vy⟩, hv, rfl, rfl, rfl⟩
  have hpos : 0 < vx ^ 2 + vy ^ 2 := by
    by_contra hle
    have hle' : vx ^ 2 + vy ^ 2 ≤ 0 := not_lt.mp hle
    have hvx : vx = 0 := by nlinarith [sq_nonneg vx, sq_nonneg vy]
    have hvy : vy = 0 := by nlinarith [sq_nonneg vx, sq_nonneg vy]
    exact hv (Prod.ext hvx hvy)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [sqDist] <;> linarith

/-- The degenerate four-point tuple `(p, p, p, p)` is excluded by
`IsNonDegenerateSquare`. -/
theorem not_isNonDegenerateSquare_diag (p : ℝ × ℝ) : ¬ IsNonDegenerateSquare p p p p := by
  intro h
  have hpos := (isNonDegenerateSquare_sqDist h).1
  simp only [sqDist, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, lt_self_iff_false] at hpos

/-- The standard unit circle embedding `Circle → ℝ × ℝ`. -/
def unitCircleCurve (z : Circle) : ℝ × ℝ :=
  ((z : ℂ).re, (z : ℂ).im)

/-- The standard unit circle is a Jordan curve. -/
theorem unitCircleCurve_isJordanCurve : IsJordanCurve unitCircleCurve := by
  refine ⟨?_, ?_⟩
  · exact (Complex.continuous_re.comp continuous_subtype_val).prodMk
      (Complex.continuous_im.comp continuous_subtype_val)
  · intro z₁ z₂ h
    apply Subtype.ext
    apply Complex.ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

/-- Sanity check: the unit circle has an inscribed non-degenerate square with vertices
`(1, 0), (0, 1), (-1, 0), (0, -1)`. -/
theorem unitCircleCurve_has_inscribed_square :
    ∃ a b c d : ℝ × ℝ,
      a ∈ Set.range unitCircleCurve ∧
      b ∈ Set.range unitCircleCurve ∧
      c ∈ Set.range unitCircleCurve ∧
      d ∈ Set.range unitCircleCurve ∧
      IsNonDegenerateSquare a b c d := by
  refine ⟨(1, 0), (0, 1), (-1, 0), (0, -1), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨(1 : ℂ), mem_sphere_zero_iff_norm.mpr (by simp)⟩, by simp [unitCircleCurve]⟩
  · refine ⟨⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩, by simp [unitCircleCurve]⟩
  · refine ⟨⟨(-1 : ℂ), mem_sphere_zero_iff_norm.mpr (by simp)⟩, by simp [unitCircleCurve]⟩
  · refine ⟨⟨-Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩, by simp [unitCircleCurve]⟩
  · refine ⟨(-1, 1), by norm_num, ?_, ?_, ?_⟩ <;> norm_num

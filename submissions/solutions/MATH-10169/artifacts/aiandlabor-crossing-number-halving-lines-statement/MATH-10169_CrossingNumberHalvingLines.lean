import Mathlib

/-!
# Rectilinear crossing number and halving lines (MATH-10169)

For a finite set of points in the plane in general position (no three collinear), the
rectilinear crossing number is the number of crossings among the segments joining
pairs of points, which equals the number of 4-point subsets in convex position.
A halving line is a line through two of the points that splits the remaining points
as evenly as possible. The open question asks whether every point set minimising the
rectilinear crossing number maximises the number of halving lines.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and does not settle it.
-/

/-- A point of the Euclidean plane. -/
abbrev Point := ℝ × ℝ

/-- Twice the signed area of the triangle `a b c`; its sign is the orientation of
`a`, `b`, `c`. -/
def orient (a b c : Point) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- No three distinct points of `S` are collinear. -/
def GeneralPosition (S : Finset Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → orient a b c ≠ 0

/-- `p` lies strictly inside the triangle `a b c`, characterised by the three
signed orientations `(a, b, p)`, `(b, c, p)`, `(c, a, p)` having the same strict sign. -/
def InsideTriangle (p a b c : Point) : Prop :=
  (0 < orient a b p ∧ 0 < orient b c p ∧ 0 < orient c a p) ∨
  (orient a b p < 0 ∧ orient b c p < 0 ∧ orient c a p < 0)

/-- A 4-point set is in convex position if no point lies inside the triangle of the
other three. -/
def ConvexPosition4 (s : Finset Point) : Prop :=
  s.card = 4 ∧ ∀ p ∈ s, ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
    p ≠ a → p ≠ b → p ≠ c → a ≠ b → a ≠ c → b ≠ c → ¬ InsideTriangle p a b c

/-- The rectilinear crossing number: the number of 4-subsets in convex position. -/
noncomputable def rectilinearCrossingNumber (S : Finset Point) : ℕ := by
  classical
  exact (S.powersetCard 4 |>.filter (fun s => ConvexPosition4 s)).card

/-- The line through distinct points `p, q ∈ S` is a halving line of `S` if the two
open half-planes it determines contain `⌊(|S| - 2) / 2⌋` and `⌈(|S| - 2) / 2⌉` points
of `S`. For `S` in general position, this holds iff the smaller side has size
`⌊(|S| - 2) / 2⌋`. -/
def IsHalvingPair (S : Finset Point) (p q : Point) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
  min ((S.filter (fun r => 0 < orient p q r)).card)
      ((S.filter (fun r => orient p q r < 0)).card) = (S.card - 2) / 2

/-- The number of halving lines of `S` (each counted once, as an unordered pair). -/
noncomputable def halvingLineCount (S : Finset Point) : ℕ := by
  classical
  exact ((S ×ˢ S).filter (fun pq => IsHalvingPair S pq.1 pq.2)).card / 2

/-- The open question (MATH-10169): for every `n`, every `n`-point set in general
position whose rectilinear crossing number is minimal among all `n`-point sets in
general position has at least as many halving lines as every other `n`-point set in
general position. -/
def CrossingMinimizersMaximizeHalvingLines : Prop :=
  ∀ n : ℕ, ∀ S : Finset Point, S.card = n → GeneralPosition S →
    (∀ T : Finset Point, T.card = n → GeneralPosition T →
      rectilinearCrossingNumber S ≤ rectilinearCrossingNumber T) →
    ∀ T : Finset Point, T.card = n → GeneralPosition T →
      halvingLineCount T ≤ halvingLineCount S

/-- The origin, the point `(1, 0)` and the point `(0, 1)` are not collinear. -/
theorem orient_example : orient (0, 0) (1, 0) (0, 1) = 1 := by
  simp [orient]

/-- The centroid-like point `(1/3, 1/3)` lies inside the triangle with vertices
`(0,0)`, `(1,0)`, `(0,1)`. -/
theorem inside_example : InsideTriangle (1/3, 1/3) (0, 0) (1, 0) (0, 1) := by
  left
  simp [orient]
  norm_num

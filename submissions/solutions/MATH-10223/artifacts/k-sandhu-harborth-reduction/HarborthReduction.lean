import Mathlib

/-!
# Integral-distance drawing: elementary reductions

The scaling result below explicitly assumes integral scaled lengths; rational
coordinates alone are insufficient (the diagonal of the unit square is √2).
These definitions require distinct vertices and integral edge lengths; they do not
assert that edges are crossing-free or avoid other vertices.
-/

namespace HarborthReduction

abbrev Point := ℝ × ℝ

def sqDist (p q : Point) : ℝ := (p.1 - q.1)^2 + (p.2 - q.2)^2

def hasIntegerDist (p q : Point) : Prop :=
  ∃ d : ℕ, sqDist p q = (d : ℝ)^2

def hasRationalDist (p q : Point) : Prop :=
  ∃ d : ℚ, sqDist p q = (d : ℝ)^2

theorem scale_sqDist (s : ℝ) (p q : Point) :
    sqDist (s • p) (s • q) = s^2 * sqDist p q := by
  simp only [sqDist, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem pythagorean_identity (m n : ℤ) :
    (m^2 - n^2)^2 + (2*m*n)^2 = (m^2 + n^2)^2 := by
  ring

theorem pythagorean_identity_real (m n : ℝ) :
    (m^2 - n^2)^2 + (2*m*n)^2 = (m^2 + n^2)^2 := by
  ring

theorem rational_of_integer_distance {p q : Point} (h : hasIntegerDist p q) :
    hasRationalDist p q := by
  obtain ⟨d, hd⟩ := h
  refine ⟨(d : ℚ), ?_⟩
  simpa using hd

theorem scale_rational_distance (s : ℝ) (p q : Point) (d : ℚ) (k : ℕ)
    (hd : sqDist p q = (d : ℝ)^2) (hk : s * (d : ℝ) = (k : ℝ)) :
    hasIntegerDist (s • p) (s • q) := by
  refine ⟨k, ?_⟩
  rw [scale_sqDist, hd, ← hk]
  ring

/-- The two equal edges arising from a common Pythagorean leg. -/
theorem common_leg_edges (x y h : ℝ) (hh : x^2 + y^2 = h^2) :
    sqDist (0, y) (x, 0) = h^2 ∧ sqDist (0, -y) (x, 0) = h^2 := by
  constructor <;> dsimp [sqDist] <;> nlinarith [hh]

/-- Rational points on a circle centered at the origin have rational radius. -/
theorem rational_circle_distance (x y r : ℚ) (h : x^2 + y^2 = r^2) :
    hasRationalDist ((x : ℝ), (y : ℝ)) (0, 0) := by
  refine ⟨r, ?_⟩
  dsimp [sqDist]
  simp only [sub_zero]
  exact_mod_cast h

/-- An injective placement with integral lengths on the specified edges. -/
structure IntegralDrawing (V : Type*) (adj : V → V → Prop) where
  pos : V → Point
  inj : Function.Injective pos
  edge_int : ∀ u v, adj u v → hasIntegerDist (pos u) (pos v)

/-- The undirected path on `n` vertices. -/
def pathAdj {n : ℕ} (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

def pathPos {n : ℕ} (i : Fin n) : Point := ((i.val : ℝ), 0)

theorem path_edge_length_one {n : ℕ} (i j : Fin n) (h : pathAdj i j) :
    sqDist (pathPos i) (pathPos j) = (1 : ℝ)^2 := by
  rcases h with h | h <;> dsimp [pathPos, sqDist] <;>
    have hh : (i.val : ℝ) + 1 = (j.val : ℝ) ∨
        (j.val : ℝ) + 1 = (i.val : ℝ) := by
      first | left; exact_mod_cast h | right; exact_mod_cast h
  all_goals rcases hh with hh | hh <;> nlinarith

def path_integral_drawing (n : ℕ) : IntegralDrawing (Fin n) pathAdj where
  pos := pathPos
  inj := by
    intro i j h
    apply Fin.ext
    have hh := congrArg Prod.fst h
    dsimp [pathPos] at hh
    exact_mod_cast hh
  edge_int := by
    intro i j h
    exact ⟨1, path_edge_length_one i j h⟩

/-- Any two positions on the integer line have an integer distance. -/
theorem path_positions_integer_dist {n : ℕ} (i j : Fin n) :
    hasIntegerDist (pathPos i) (pathPos j) := by
  rcases le_total i.val j.val with h | h
  · refine ⟨j.val - i.val, ?_⟩
    have hh : ((j.val - i.val : ℕ) : ℝ) + (i.val : ℝ) = (j.val : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel h
    dsimp [sqDist, pathPos]
    nlinarith [sq_nonneg ((i.val : ℝ) - (j.val : ℝ) + ((j.val - i.val : ℕ) : ℝ))]
  · refine ⟨i.val - j.val, ?_⟩
    have hh : ((i.val - j.val : ℕ) : ℝ) + (j.val : ℝ) = (i.val : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel h
    dsimp [sqDist, pathPos]
    nlinarith [sq_nonneg ((i.val : ℝ) - (j.val : ℝ) - ((i.val - j.val : ℕ) : ℝ))]

/-- Every finite graph, including every finite tree, admits an integral-distance
placement. This statement does not impose planar drawing conditions. -/
noncomputable def finite_graph_integral_drawing (V : Type*) [Fintype V]
    (adj : V → V → Prop) : IntegralDrawing V adj where
  pos := fun v => pathPos (Fintype.equivFin V v)
  inj := by
    intro u v h
    apply (Fintype.equivFin V).injective
    exact (path_integral_drawing (Fintype.card V)).inj h
  edge_int := by
    intro u v _
    exact path_positions_integer_dist _ _

/-- A cycle adjacency, expressed via consecutive indices and the closing edge. -/
def cycleAdj {n : ℕ} (i j : Fin n) : Prop :=
  pathAdj i j ∨ (i.val = 0 ∧ j.val + 1 = n) ∨
    (j.val = 0 ∧ i.val + 1 = n)

def c3Pos (i : Fin 3) : Point :=
  if i.val = 0 then (0, 0) else if i.val = 1 then (3, 0) else (0, 4)

def c4Pos (i : Fin 4) : Point :=
  if i.val = 0 then (0, 0) else if i.val = 1 then (3, 0)
  else if i.val = 2 then (3, 4) else (0, 4)

theorem c3_edge_lengths :
    sqDist (c3Pos 0) (c3Pos 1) = (3 : ℝ)^2 ∧
    sqDist (c3Pos 1) (c3Pos 2) = (5 : ℝ)^2 ∧
    sqDist (c3Pos 2) (c3Pos 0) = (4 : ℝ)^2 := by
  norm_num [c3Pos, sqDist]

theorem c4_edge_lengths :
    sqDist (c4Pos 0) (c4Pos 1) = (3 : ℝ)^2 ∧
    sqDist (c4Pos 1) (c4Pos 2) = (4 : ℝ)^2 ∧
    sqDist (c4Pos 2) (c4Pos 3) = (3 : ℝ)^2 ∧
    sqDist (c4Pos 3) (c4Pos 0) = (4 : ℝ)^2 := by
  norm_num [c4Pos, sqDist]

def c3_integral_drawing : IntegralDrawing (Fin 3) cycleAdj where
  pos := c3Pos
  inj := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [c3Pos, Prod.mk.injEq]
  edge_int := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      norm_num [cycleAdj, pathAdj] at h <;>
      solve | (refine ⟨3, ?_⟩; norm_num [c3Pos, sqDist])
            | (refine ⟨4, ?_⟩; norm_num [c3Pos, sqDist])
            | (refine ⟨5, ?_⟩; norm_num [c3Pos, sqDist])

def c4_integral_drawing : IntegralDrawing (Fin 4) cycleAdj where
  pos := c4Pos
  inj := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [c4Pos, Prod.mk.injEq]
  edge_int := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      norm_num [cycleAdj, pathAdj] at h <;>
      solve | (refine ⟨3, ?_⟩; norm_num [c4Pos, sqDist])
            | (refine ⟨4, ?_⟩; norm_num [c4Pos, sqDist])

/-- The two left vertices are indexed by `Bool`; the right vertices by `Fin n`. -/
def k2nPos {n : ℕ} (y : ℝ) (x : Fin n → ℝ) : Bool ⊕ Fin n → Point
  | .inl false => (0, y)
  | .inl true => (0, -y)
  | .inr k => (x k, 0)

def k2nAdj {n : ℕ} : Bool ⊕ Fin n → Bool ⊕ Fin n → Prop
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | _, _ => False

theorem k2n_edge_integer_dist (x y : ℝ) (h : ℕ)
    (hh : x^2 + y^2 = (h : ℝ)^2) :
    hasIntegerDist (0, y) (x, 0) ∧ hasIntegerDist (0, -y) (x, 0) := by
  obtain ⟨ha, hb⟩ := common_leg_edges x y (h : ℝ) hh
  exact ⟨⟨h, ha⟩, ⟨h, hb⟩⟩

theorem k2n_pos_injective {n : ℕ} (y : ℝ) (x : Fin n → ℝ)
    (hy : 0 < y) (hx : ∀ k, 0 < x k) (hxi : Function.Injective x) :
    Function.Injective (k2nPos y x) := by
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      cases a <;> cases b <;> try rfl
      all_goals
        have hh := congrArg Prod.snd hab
        simp only [k2nPos, Prod.snd] at hh
        linarith
    | inr b =>
      cases a <;> have hh := congrArg Prod.fst hab <;>
        simp [k2nPos] at hh <;> have := hx b <;> linarith
  | inr a =>
    cases b with
    | inl b =>
      cases b <;> have hh := congrArg Prod.fst hab <;>
        simp [k2nPos] at hh <;> have := hx a <;> linarith
    | inr b =>
      have hh := congrArg Prod.fst hab
      simp only [k2nPos, Prod.fst] at hh
      exact congrArg Sum.inr (hxi hh)

def k2n_integral_drawing {n : ℕ} (y : ℝ) (x : Fin n → ℝ) (h : Fin n → ℕ)
    (hy : 0 < y) (hx : ∀ k, 0 < x k) (hxi : Function.Injective x)
    (hh : ∀ k, x k ^ 2 + y ^ 2 = (h k : ℝ)^2) :
    IntegralDrawing (Bool ⊕ Fin n) k2nAdj where
  pos := k2nPos y x
  inj := k2n_pos_injective y x hy hx hxi
  edge_int := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => cases hab
      | inr b =>
        cases a <;> dsimp [k2nPos] <;>
          exact ⟨h b, by dsimp [sqDist]; nlinarith [hh b]⟩
    | inr a =>
      cases b with
      | inl b =>
        cases b <;> dsimp [k2nPos] <;>
          first
          | exact ⟨h a, by dsimp [sqDist]; nlinarith [hh a]⟩
      | inr b => cases hab

/-- Scaling preserves injectivity when the scaling factor is nonzero. -/
theorem scale_pos_injective {V : Type*} (pos : V → Point)
    (hp : Function.Injective pos) (s : ℝ) (hs : s ≠ 0) :
    Function.Injective (fun v => s • pos v) := by
  intro u v huv
  apply hp
  apply Prod.ext
  · have h := congrArg Prod.fst huv
    simp only [Prod.smul_fst, smul_eq_mul] at h
    exact mul_left_cancel₀ hs h
  · have h := congrArg Prod.snd huv
    simp only [Prod.smul_snd, smul_eq_mul] at h
    exact mul_left_cancel₀ hs h

/-- A common scale clearing all edge-length denominators produces an integral drawing. -/
def scale_rational_drawing {V : Type*} {adj : V → V → Prop}
    (pos : V → Point) (hp : Function.Injective pos)
    (d : V → V → ℚ) (s : ℝ) (hs : s ≠ 0)
    (hd : ∀ u v, adj u v → sqDist (pos u) (pos v) = (d u v : ℝ)^2)
    (clear : ∀ u v, adj u v → ∃ k : ℕ, s * (d u v : ℝ) = (k : ℝ)) :
    IntegralDrawing V adj where
  pos := fun v => s • pos v
  inj := scale_pos_injective pos hp s hs
  edge_int := by
    intro u v huv
    obtain ⟨k, hk⟩ := clear u v huv
    exact scale_rational_distance s (pos u) (pos v) (d u v) k (hd u v huv) hk

end HarborthReduction


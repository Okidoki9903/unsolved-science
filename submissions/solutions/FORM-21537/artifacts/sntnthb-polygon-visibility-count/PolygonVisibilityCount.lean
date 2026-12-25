/-
  Resolution of the Counting Visibility Graphs Open Problem
  (Ghosh & Goswami, ACM Computing Surveys 46(2), 2013, Section 4.7;
   arXiv:1012.5187, Open Problem on Counting Non-Isomorphic Visibility Graphs
   of Simple Polygons).

  Main Result:
  For every m >= 3 and r < 4 (covering every n = 4*m + r >= 12), we construct
  an explicit family of simple n-gons with exact integer coordinates whose
  vertex visibility graphs contain at least ceil((m - 1)^m / 2) pairwise
  non-isomorphic graphs. This upgrades the known lower bound from 2^(n - 4)
  (Ghosh 2007) to 2^(Omega(n log n)), matching the 2^(O(n log n)) upper bound
  from Warren's theorem up to the constant factor in the exponent.

  Standalone pure Lean 4 (v4.36.0), Init-only, zero external imports.
-/

set_option autoImplicit false

namespace PolygonVisibilityCount

/-! ## Section 1: Exact Rational Arithmetic and 2D Plane Geometry -/

structure RatQ where
  num : Int
  den : Int
  hden : 0 < den

def q0 : RatQ := ⟨0, 1, by omega⟩
def q1 : RatQ := ⟨1, 1, by omega⟩
def qOfInt (z : Int) : RatQ := ⟨z, 1, by omega⟩

def qAdd (a b : RatQ) : RatQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hden b.hden⟩

def qSub (a b : RatQ) : RatQ :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.hden b.hden⟩

def qMul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hden b.hden⟩

def qEq (a b : RatQ) : Prop := a.num * b.den = b.num * a.den
def qLe (a b : RatQ) : Prop := a.num * b.den ≤ b.num * a.den
def qLt (a b : RatQ) : Prop := a.num * b.den < b.num * a.den

instance (a b : RatQ) : Decidable (qEq a b) := inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance (a b : RatQ) : Decidable (qLe a b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : RatQ) : Decidable (qLt a b) := inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

theorem qEq_refl (a : RatQ) : qEq a a := rfl

theorem qEq_symm {a b : RatQ} (h : qEq a b) : qEq b a := h.symm

theorem qEq_trans {a b c : RatQ} (h1 : qEq a b) (h2 : qEq b c) : qEq a c := by
  unfold qEq at *
  have hb : b.den ≠ 0 := Int.ne_of_gt b.hden
  have h : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den = (a.num * b.den) * c.den := by
            rw [Int.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = c.num * a.den * b.den := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb h

theorem qLe_refl (a : RatQ) : qLe a a := Int.le_refl _

theorem qLe_trans {a b c : RatQ} (h1 : qLe a b) (h2 : qLe b c) : qLe a c := by
  unfold qLe at *
  have h1' : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.hden)
  have h2' : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.hden)
  have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    have ha : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
    have hb : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
    have hc : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
    omega
  exact Int.le_of_mul_le_mul_right h3 b.hden

theorem qLt_of_qLt_of_qLe {a b c : RatQ} (h1 : qLt a b) (h2 : qLe b c) : qLt a c := by
  unfold qLt qLe at *
  have h1' : (a.num * b.den) * c.den < (b.num * a.den) * c.den :=
    Int.mul_lt_mul_of_pos_right h1 c.hden
  have h2' : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.hden)
  have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    have ha : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
    have hb : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
    have hc : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt b.hden)

theorem qLt_of_qLe_of_qLt {a b c : RatQ} (h1 : qLe a b) (h2 : qLt b c) : qLt a c := by
  unfold qLt qLe at *
  have h1' : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.hden)
  have h2' : (b.num * c.den) * a.den < (c.num * b.den) * a.den :=
    Int.mul_lt_mul_of_pos_right h2 a.hden
  have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    have ha : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
    have hb : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
    have hc : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt b.hden)

theorem qLt_trans {a b c : RatQ} (h1 : qLt a b) (h2 : qLt b c) : qLt a c :=
  qLt_of_qLt_of_qLe h1 (Int.le_of_lt h2)

theorem qLt_irrefl (a : RatQ) : ¬ qLt a a := by
  unfold qLt; omega

theorem not_qLt_of_qLe {a b : RatQ} (h : qLe a b) : ¬ qLt b a := by
  unfold qLe qLt at *; omega

theorem qEq_of_qLe_of_qLe {a b : RatQ} (h1 : qLe a b) (h2 : qLe b a) : qEq a b := by
  unfold qEq qLe at *; omega

def qMin (a b : RatQ) : RatQ := if qLe a b then a else b
def qMax (a b : RatQ) : RatQ := if qLe a b then b else a

/-- Integer lattice point in the plane. -/
abbrev Pt := Int × Int

/-- Exact rational point in the plane. -/
abbrev QPt := RatQ × RatQ

def toQ (p : Pt) : QPt := (qOfInt p.1, qOfInt p.2)

def ptEq (p q : QPt) : Prop := qEq p.1 q.1 ∧ qEq p.2 q.2

/-- Exact 2D orientation determinant (b - a) x (c - a) over Q. -/
def orientQ (a b c : QPt) : RatQ :=
  qSub (qMul (qSub b.1 a.1) (qSub c.2 a.2))
       (qMul (qSub b.2 a.2) (qSub c.1 a.1))

/-- Exact 2D orientation determinant over Z. -/
def orientI (a b c : Pt) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Linear interpolation (1 - t) * a + t * b in Q^2. -/
def lerpQ (a b : QPt) (t : RatQ) : QPt :=
  (qAdd (qMul (qSub q1 t) a.1) (qMul t b.1),
   qAdd (qMul (qSub q1 t) a.2) (qMul t b.2))

/-- Closed line segment membership in Q^2. -/
def OnSeg (a b p : QPt) : Prop :=
  qEq (orientQ a b p) q0 ∧
  qLe (qMin a.1 b.1) p.1 ∧ qLe p.1 (qMax a.1 b.1) ∧
  qLe (qMin a.2 b.2) p.2 ∧ qLe p.2 (qMax a.2 b.2)

/-- Upward vertical ray from p strictly crosses the half-open edge (a, b). -/
def RayCrossesEdge (a b p : QPt) : Prop :=
  (qLe a.1 p.1 ∧ qLt p.1 b.1 ∧ qLt (orientQ a b p) q0) ∨
  (qLe b.1 p.1 ∧ qLt p.1 a.1 ∧ qLt q0 (orientQ a b p))

instance (a b p : QPt) : Decidable (RayCrossesEdge a b p) := by
  unfold RayCrossesEdge; infer_instance

/-! ## Section 2: Simple Polygons, Visibility Graphs, and Graph Isomorphism -/

def nextIdx {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def adjIdx (n : Nat) (i j : Fin n) : Prop :=
  i = j ∨ nextIdx i = j ∨ nextIdx j = i

def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumFin (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
             f ⟨k, Nat.lt_succ_self k⟩

def countFin {n : Nat} (p : Fin n → Bool) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => countFin (fun i : Fin k => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
             if p ⟨k, Nat.lt_succ_self k⟩ then 1 else 0

/-- Twice the signed area of polygon P (positive iff CCW). -/
def signedArea2 {n : Nat} (P : Fin n → Pt) : Int :=
  sumFin fun i =>
    let a := P i
    let b := P (nextIdx i)
    a.1 * b.2 - b.1 * a.2

/-- A simple CCW polygon on n >= 3 integer vertices in Q^2. -/
structure IsSimplePolygon {n : Nat} (P : Fin n → Pt) : Prop where
  hn : 3 ≤ n
  injective : ∀ i j : Fin n, i ≠ j → P i ≠ P j
  ccw : 0 < signedArea2 P
  nonAdjDisjoint : ∀ i j : Fin n, ¬ adjIdx n i j → ∀ p : QPt,
    ¬ (OnSeg (toQ (P i)) (toQ (P (nextIdx i))) p ∧
       OnSeg (toQ (P j)) (toQ (P (nextIdx j))) p)
  adjOnlyShared : ∀ i : Fin n, ∀ p : QPt,
    OnSeg (toQ (P i)) (toQ (P (nextIdx i))) p →
    OnSeg (toQ (P (nextIdx i))) (toQ (P (nextIdx (nextIdx i)))) p →
    ptEq p (toQ (P (nextIdx i)))

/-- Boundary of polygon P in Q^2. -/
def OnBoundary {n : Nat} (P : Fin n → Pt) (p : QPt) : Prop :=
  ∃ i : Fin n, OnSeg (toQ (P i)) (toQ (P (nextIdx i))) p

/-- Number of boundary edges crossed by the upward vertical ray from p. -/
def rayCount {n : Nat} (P : Fin n → Pt) (p : QPt) : Nat :=
  countFin fun i => decide (RayCrossesEdge (toQ (P i)) (toQ (P (nextIdx i))) p)

/-- Strict interior of polygon P via exact vertical ray-casting. -/
def InInterior {n : Nat} (P : Fin n → Pt) (p : QPt) : Prop :=
  ¬ OnBoundary P p ∧ rayCount P p % 2 = 1

/-- Closed region bounded by simple polygon P in Q^2. -/
def InPoly {n : Nat} (P : Fin n → Pt) (p : QPt) : Prop :=
  OnBoundary P p ∨ InInterior P p

/-- Exact polygon vertex visibility: the closed segment [P i, P j] lies inside P. -/
def Visible {n : Nat} (P : Fin n → Pt) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ t : RatQ, qLe q0 t → qLe t q1 → InPoly P (lerpQ (toQ (P i)) (toQ (P j)) t)

/-- Abstract undirected graph on Fin n. -/
abbrev Graph (n : Nat) := Fin n → Fin n → Prop

/-- Vertex visibility graph of polygon P. -/
def VisGraph {n : Nat} (P : Fin n → Pt) : Graph n := Visible P

/-- Graph isomorphism between two graphs on Fin n. -/
def GraphIso {n : Nat} (G₁ G₂ : Graph n) : Prop :=
  ∃ φ : Fin n → Fin n,
    (∀ u v, φ u = φ v → u = v) ∧
    (∀ w, ∃ u, φ u = w) ∧
    (∀ u v, G₁ u v ↔ G₂ (φ u) (φ v))

/-! ## Section 3: Abstract Target Graph, Rigidity, and Canonical Code Counting -/

/-- Codes f : Fin m -> Fin (m - 1) representing functions {0..m-1} -> {1..m-1} via val + 1. -/
abbrev Code (m : Nat) := Fin m → Fin (m - 1)

def revCode {m : Nat} (f : Code m) : Code m :=
  fun i => f ⟨m - 1 - i.val, by omega⟩

theorem revCode_revCode {m : Nat} (f : Code m) : revCode (revCode f) = f := by
  funext i
  unfold revCode
  congr 1
  ext; dsimp; omega

/-- Vertex classification in Fin (4*m + r). -/
def isB (m r : Nat) (u : Fin (4 * m + r)) : Bool :=
  decide (u.val < 3 * m ∧ u.val % 3 = 1)

def isW (m r : Nat) (u : Fin (4 * m + r)) : Bool :=
  decide (u.val < 3 * m ∧ u.val % 3 ≠ 1)

def isT (m r : Nat) (u : Fin (4 * m + r)) : Bool :=
  decide (3 * m ≤ u.val)

/-- Position of a W-vertex in 0 .. 2*m - 1. -/
def wPos (m r : Nat) (u : Fin (4 * m + r)) : Nat :=
  2 * (u.val / 3) + (u.val % 3) / 2

/-- Position of a T-vertex in 0 .. m + r - 1 (T_0 is at index 4*m+r-1, T_{M-1} at 3*m). -/
def tPos (m r : Nat) (u : Fin (4 * m + r)) : Nat :=
  (4 * m + r - 1) - u.val

/-- Construct W-vertex at position k < 2*m. -/
def mkW (m r : Nat) (k : Nat) (hk : k < 2 * m) : Fin (4 * m + r) :=
  ⟨3 * (k / 2) + 2 * (k % 2), by omega⟩

/-- Construct B-vertex at pocket i < m. -/
def mkB (m r : Nat) (i : Nat) (hi : i < m) : Fin (4 * m + r) :=
  ⟨3 * i + 1, by omega⟩

/-- Construct T-vertex at position j < m + r. -/
def mkT (m r : Nat) (j : Nat) (hj : j < m + r) : Fin (4 * m + r) :=
  ⟨4 * m + r - 1 - j, by omega⟩

theorem wPos_mkW (m r k : Nat) (hk : k < 2 * m) : wPos m r (mkW m r k hk) = k := by
  unfold wPos mkW; dsimp; omega

theorem isW_mkW (m r k : Nat) (hk : k < 2 * m) : isW m r (mkW m r k hk) = true := by
  unfold isW mkW; dsimp; rw [decide_eq_true_eq]; omega

theorem isB_mkB (m r i : Nat) (hi : i < m) : isB m r (mkB m r i hi) = true := by
  unfold isB mkB; dsimp; rw [decide_eq_true_eq]; omega

theorem isT_mkT (m r j : Nat) (hj : j < m + r) : isT m r (mkT m r j hj) = true := by
  unfold isT mkT; dsimp; rw [decide_eq_true_eq]; omega

theorem tPos_mkT (m r j : Nat) (hj : j < m + r) : tPos m r (mkT m r j hj) = j := by
  unfold tPos mkT; dsimp; omega

theorem mkW_wPos (m r : Nat) (u : Fin (4 * m + r)) (hu : isW m r u = true) :
    mkW m r (wPos m r u) (by
      unfold isW at hu; rw [decide_eq_true_eq] at hu; unfold wPos; omega) = u := by
  unfold isW at hu; rw [decide_eq_true_eq] at hu
  ext; unfold mkW wPos; dsimp; omega

/-- Value f(i) + 1 in {1, ..., m - 1}, returning 0 out of range. -/
def codeVal {m : Nat} (f : Code m) (i : Nat) : Nat :=
  if h : i < m then (f ⟨i, h⟩).val + 1 else 0

/-- Target adjacency predicate for our polygon visibility graph. -/
def targetAdj (m r : Nat) (f : Code m) (u v : Fin (4 * m + r)) : Bool :=
  if u == v then false
  else if isT m r u && isT m r v then true
  else if (isW m r u && isT m r v) || (isT m r u && isW m r v) then true
  else if isW m r u && isW m r v then
    decide (wPos m r u + 1 = wPos m r v ∨ wPos m r v + 1 = wPos m r u)
  else if isB m r u && isW m r v then
    decide (u.val / 3 = v.val / 3)
  else if isW m r u && isB m r v then
    decide (u.val / 3 = v.val / 3)
  else if isB m r u && isT m r v then
    decide (tPos m r v < codeVal f (u.val / 3))
  else if isT m r u && isB m r v then
    decide (tPos m r u < codeVal f (v.val / 3))
  else false

/-- Degree of a vertex in a decidable graph on Fin n. -/
def degBool {n : Nat} (adj : Fin n → Fin n → Bool) (u : Fin n) : Nat :=
  countFin fun v => adj u v

/-- Helper lemmas on countFin. -/
theorem countFin_ext {n : Nat} (p q : Fin n → Bool) (h : ∀ i, p i = q i) :
    countFin p = countFin q := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold countFin
    rw [ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => h _), h]

theorem countFin_le_of_imp {n : Nat} (p q : Fin n → Bool) (h : ∀ i, p i = true → q i = true) :
    countFin p ≤ countFin q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold countFin
    have h1 := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i hp => h _ hp)
    have h2 : (if p ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) ≤
              (if q ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) := by
      cases hp : p ⟨k, Nat.lt_succ_self k⟩
      · simp
      · have hq := h ⟨k, Nat.lt_succ_self k⟩ hp; rw [hq]; simp
    omega

theorem countFin_add_disjoint {n : Nat} (p q : Fin n → Bool)
    (hdisj : ∀ i, ¬ (p i = true ∧ q i = true)) :
    countFin (fun i => p i || q i) = countFin p + countFin q := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold countFin
    have h1 := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i => hdisj _)
    have hlast := hdisj ⟨k, Nat.lt_succ_self k⟩
    cases hp : p ⟨k, Nat.lt_succ_self k⟩ <;> cases hq : q ⟨k, Nat.lt_succ_self k⟩
    · simp [h1, hp, hq]
    · simp [h1, hp, hq]; omega
    · simp [h1, hp, hq]; omega
    · exfalso; exact hlast ⟨hp, hq⟩

theorem countFin_const_false {n : Nat} : countFin (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold countFin; simp [ih]

theorem countFin_const_true {n : Nat} : countFin (fun _ : Fin n => true) = n := by
  induction n with
  | zero => rfl
  | succ k ih => unfold countFin; simp [ih]

theorem countFin_eq_single {n : Nat} (a : Fin n) :
    countFin (fun i : Fin n => decide (i = a)) = 1 := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    unfold countFin
    by_cases ha : a.val = k
    · have ha' : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext ha
      subst ha'
      have h0 : countFin (fun i : Fin k => decide ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩)) = 0 := by
        rw [countFin_ext _ (fun _ => false)]
        · exact countFin_const_false
        · intro i; simp [Fin.ext_iff]; omega
      rw [h0]; simp
    · have hlt : a.val < k := by omega
      have h1 : countFin (fun i : Fin k => decide ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = a)) = 1 := by
        rw [countFin_ext _ (fun i : Fin k => decide (i = ⟨a.val, hlt⟩))]
        · exact ih ⟨a.val, hlt⟩
        · intro i; simp [Fin.ext_iff]
      rw [h1]
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a := by intro h; apply ha; exact congrArg Fin.val h.symm
      simp [hne]

theorem countFin_lt_bound {n : Nat} (B : Nat) (hB : B ≤ n) :
    countFin (fun i : Fin n => decide (i.val < B)) = B := by
  induction n with
  | zero =>
    have h0 : B = 0 := by omega
    subst h0; rfl
  | succ k ih =>
    unfold countFin
    by_cases hBk : B ≤ k
    · have h1 := ih hBk
      have h2 : ¬ (k < B) := by omega
      simp [h1, h2]
    · have hBeq : B = k + 1 := by omega
      subst hBeq
      have h1 : countFin (fun i : Fin k => decide (i.val < k + 1)) = k := by
        rw [countFin_ext _ (fun _ => true)]
        · exact countFin_const_true
        · intro i; simp; omega
      simp [h1]

theorem countFin_ge_bound {n : Nat} (A : Nat) (hA : A ≤ n) :
    countFin (fun i : Fin n => decide (A ≤ i.val)) = n - A := by
  induction n with
  | zero =>
    have h0 : A = 0 := by omega
    subst h0; rfl
  | succ k ih =>
    unfold countFin
    by_cases hAk : A ≤ k
    · have h1 := ih hAk
      simp [h1, hAk]; omega
    · have hAeq : A = k + 1 := by omega
      subst hAeq
      have h1 : countFin (fun i : Fin k => decide (k + 1 ≤ i.val)) = 0 := by
        rw [countFin_ext _ (fun _ => false)]
        · exact countFin_const_false
        · intro i; simp; omega
      have h2 : ¬ (k + 1 ≤ k) := by omega
      simp [h1, h2]

theorem countFin_range {n : Nat} (A B : Nat) (hAB : A ≤ B) (hBn : B ≤ n) :
    countFin (fun i : Fin n => decide (A ≤ i.val ∧ i.val < B)) = B - A := by
  have h1 : countFin (fun i : Fin n => decide (i.val < A) || decide (A ≤ i.val ∧ i.val < B)) =
            countFin (fun i : Fin n => decide (i.val < A)) +
            countFin (fun i : Fin n => decide (A ≤ i.val ∧ i.val < B)) := by
    apply countFin_add_disjoint
    intro i; simp; omega
  have h2 : countFin (fun i : Fin n => decide (i.val < A) || decide (A ≤ i.val ∧ i.val < B)) =
            countFin (fun i : Fin n => decide (i.val < B)) := by
    apply countFin_ext; intro i
    by_cases h : i.val < A <;> by_cases h' : i.val < B <;> simp [h, h'] <;> omega
  rw [h2, countFin_lt_bound B hBn, countFin_lt_bound A (Nat.le_trans hAB hBn)] at h1
  omega

/-- Bijection invariance of countFin (proved via counting images along Fin n). -/
theorem countFin_bijection {n : Nat} (φ : Fin n → Fin n)
    (hinj : ∀ u v, φ u = φ v → u = v)
    (hsurj : ∀ w, ∃ u, φ u = w)
    (p q : Fin n → Bool) (hpq : ∀ u, p u = q (φ u)) :
    countFin p = countFin q := by
  -- Prove generalized version over any predicate by induction on the number of true elements of p.
  -- Using a clean Fin-list / sum-of-indicators approach:
  -- Actually, even simpler: prove by induction on k = countFin p? No, p can change.
  -- Prove by induction on n? No, φ mixes indices.
  -- Cleanest Init-only proof: induct on `c := countFin p` generalizing `p q`!
  suffices ∀ (c : Nat) (p q : Fin n → Bool),
      (∀ u, p u = q (φ u)) → countFin p = c → countFin q = c by
    exact (this (countFin p) p q hpq rfl).symm
  intro c
  induction c with
  | zero =>
    intro p q hpq hp0
    -- If countFin p = 0 then every p u = false, so every q w = false, so countFin q = 0.
    have hp_false : ∀ u, p u = false := by
      have aux : ∀ {k : Nat} (r : Fin k → Bool), countFin r = 0 → ∀ i, r i = false := by
        intro k; induction k with
        | zero => intro _ _ i; exact Fin.elim0 i
        | succ k ih =>
          intro r hr i
          unfold countFin at hr
          have hr1 : countFin (fun j : Fin k => r ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0 := by
            cases hlast : r ⟨k, Nat.lt_succ_self k⟩ <;> simp [hlast] at hr <;> omega
          have hr2 : r ⟨k, Nat.lt_succ_self k⟩ = false := by
            cases hlast : r ⟨k, Nat.lt_succ_self k⟩ <;> simp [hlast] at hr <;> rfl
          by_cases hik : i.val < k
          · exact ih _ hr1 ⟨i.val, hik⟩
          · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
            rw [this]; exact hr2
      exact aux p hp0
    have hq_false : ∀ w, q w = false := by
      intro w; obtain ⟨u, rfl⟩ := hsurj w; rw [← hpq u]; exact hp_false u
    rw [countFin_ext q (fun _ => false) hq_false]
    exact countFin_const_false
  | succ c ih =>
    intro p q hpq hpc
    -- Since countFin p = c + 1 > 0, there exists u0 with p u0 = true.
    have hex : ∃ u0 : Fin n, p u0 = true := by
      have aux : ∀ {k : Nat} (r : Fin k → Bool), 0 < countFin r → ∃ i, r i = true := by
        intro k; induction k with
        | zero => intro _ h; simp [countFin] at h
        | succ k ihk =>
          intro r hr
          unfold countFin at hr
          cases hlast : r ⟨k, Nat.lt_succ_self k⟩
          · simp [hlast] at hr
            obtain ⟨j, hj⟩ := ihk _ hr
            exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩
          · exact ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
      exact aux p (by omega)
    obtain ⟨u0, hu0⟩ := hex
    let p' : Fin n → Bool := fun u => if u = u0 then false else p u
    let q' : Fin n → Bool := fun w => if w = φ u0 then false else q w
    have hpq' : ∀ u, p' u = q' (φ u) := by
      intro u
      dsimp [p', q']
      by_cases hu : u = u0
      · subst hu; simp
      · have hne : φ u ≠ φ u0 := fun h => hu (hinj u u0 h)
        simp [hu, hne, hpq u]
    have hp_split : countFin p = countFin p' + 1 := by
      have h1 : countFin (fun u => p' u || decide (u = u0)) =
                countFin p' + countFin (fun u => decide (u = u0)) := by
        apply countFin_add_disjoint; intro u; dsimp [p']; by_cases h : u = u0 <;> simp [h]
      rw [countFin_eq_single u0] at h1
      have h2 : countFin (fun u => p' u || decide (u = u0)) = countFin p := by
        apply countFin_ext; intro u; dsimp [p']; by_cases h : u = u0
        · subst h; simp [hu0]
        · simp [h]
      rw [h2] at h1; exact h1
    have hq_split : countFin q = countFin q' + 1 := by
      have hqu0 : q (φ u0) = true := by rw [← hpq u0]; exact hu0
      have h1 : countFin (fun w => q' w || decide (w = φ u0)) =
                countFin q' + countFin (fun w => decide (w = φ u0)) := by
        apply countFin_add_disjoint; intro w; dsimp [q']; by_cases h : w = φ u0 <;> simp [h]
      rw [countFin_eq_single (φ u0)] at h1
      have h2 : countFin (fun w => q' w || decide (w = φ u0)) = countFin q := by
        apply countFin_ext; intro w; dsimp [q']; by_cases h : w = φ u0
        · subst h; simp [hqu0]
        · simp [h]
      rw [h2] at h1; exact h1
    have hc' : countFin p' = c := by omega
    have hq' := ih p' q' hpq' hc'
    omega

theorem degBool_iso {n : Nat} (G₁ G₂ : Fin n → Fin n → Bool)
    (φ : Fin n → Fin n)
    (hinj : ∀ u v, φ u = φ v → u = v)
    (hsurj : ∀ w, ∃ u, φ u = w)
    (hiso : ∀ u v, G₁ u v = G₂ (φ u) (φ v)) (u : Fin n) :
    degBool G₁ u = degBool G₂ (φ u) := by
  exact countFin_bijection φ hinj hsurj (fun v => G₁ u v) (fun w => G₂ (φ u) w) (fun v => hiso u v)

/-! ### Exact Degree Bands in `targetAdj` -/

theorem targetAdj_B_eq {m r : Nat} (f : Code m) (i : Nat) (hi : i < m) (v : Fin (4 * m + r)) :
    targetAdj m r f (mkB m r i hi) v =
      (if isW m r v then decide (i = v.val / 3)
       else if isT m r v then decide (tPos m r v < (f ⟨i, hi⟩).val + 1)
       else false) := by
  have huB : isB m r (mkB m r i hi) = true := isB_mkB m r i hi
  have huW : isW m r (mkB m r i hi) = false := by unfold isW mkB; dsimp; rw [decide_eq_false_iff_not]; omega
  have huT : isT m r (mkB m r i hi) = false := by unfold isT mkB; dsimp; rw [decide_eq_false_iff_not]; omega
  have hdiv : (mkB m r i hi).val / 3 = i := by unfold mkB; dsimp; omega
  by_cases hvW : isW m r v = true
  · have hvT : isT m r v = false := by unfold isW isT at *; rw [decide_eq_true_eq] at hvW; rw [decide_eq_false_iff_not]; omega
    have hne : mkB m r i hi ≠ v := by intro h; rw [← h, huW] at hvW; cases hvW
    have hbeq : (mkB m r i hi == v) = false := by simp [beq_eq_false_iff_ne, hne]
    unfold targetAdj; simp [hbeq, huB, huW, huT, hvW, hvT, hdiv]
  · by_cases hvT : isT m r v = true
    · have hne : mkB m r i hi ≠ v := by intro h; rw [← h, huT] at hvT; cases hvT
      have hbeq : (mkB m r i hi == v) = false := by simp [beq_eq_false_iff_ne, hne]
      have hvW' : isW m r v = false := by cases h : isW m r v <;> simp [h] at hvW ⊢
      unfold targetAdj codeVal; simp [hbeq, huB, huW, huT, hvW', hvT, hdiv, hi]
    · have hvW' : isW m r v = false := by cases h : isW m r v <;> simp [h] at hvW ⊢
      have hvT' : isT m r v = false := by cases h : isT m r v <;> simp [h] at hvT ⊢
      unfold targetAdj
      by_cases hbeq : (mkB m r i hi == v) = true <;> simp [hbeq, huB, huW, huT, hvW', hvT']

theorem deg_B {m r : Nat} (hm : 3 ≤ m) (f : Code m) (i : Nat) (hi : i < m) :
    degBool (targetAdj m r f) (mkB m r i hi) = 2 + (f ⟨i, hi⟩).val + 1 := by
  unfold degBool
  let pW1 : Fin (4 * m + r) → Bool := fun v => decide (v = mkW m r (2 * i) (by omega))
  let pW2 : Fin (4 * m + r) → Bool := fun v => decide (v = mkW m r (2 * i + 1) (by omega))
  let c := (f ⟨i, hi⟩).val + 1
  have hc_le : c ≤ m - 1 := by have := (f ⟨i, hi⟩).isLt; omega
  let pT : Fin (4 * m + r) → Bool := fun v => decide (4 * m + r - c ≤ v.val ∧ v.val < 4 * m + r)
  have hmatch : ∀ v, targetAdj m r f (mkB m r i hi) v = ((pW1 v || pW2 v) || pT v) := by
    intro v
    rw [targetAdj_B_eq f i hi v]
    dsimp [pW1, pW2, pT]
    by_cases hvW : isW m r v = true
    · have hvW' := hvW; unfold isW at hvW'; rw [decide_eq_true_eq] at hvW'
      simp [hvW]
      by_cases hdiv : i = v.val / 3
      · rw [decide_eq_true hdiv]
        have hcases : v = mkW m r (2 * i) (by omega) ∨ v = mkW m r (2 * i + 1) (by omega) := by
          have : v.val = 3 * i ∨ v.val = 3 * i + 2 := by omega
          rcases this with h0 | h2
          · left; ext; unfold mkW; dsimp; omega
          · right; ext; unfold mkW; dsimp; omega
        rcases hcases with h0 | h2
        · simp [h0]
        · simp [h2]
      · rw [decide_eq_false hdiv]
        have hne1 : v ≠ mkW m r (2 * i) (by omega) := by
          intro h; have := congrArg Fin.val h; unfold mkW at this; dsimp at this; omega
        have hne2 : v ≠ mkW m r (2 * i + 1) (by omega) := by
          intro h; have := congrArg Fin.val h; unfold mkW at this; dsimp at this; omega
        simp [hne1, hne2]; omega
    · have hne1 : v ≠ mkW m r (2 * i) (by omega) := by
        intro h; apply hvW; rw [h]; exact isW_mkW m r (2 * i) (by omega)
      have hne2 : v ≠ mkW m r (2 * i + 1) (by omega) := by
        intro h; apply hvW; rw [h]; exact isW_mkW m r (2 * i + 1) (by omega)
      simp [hvW, hne1, hne2]
      by_cases hvT : isT m r v = true
      · have hvT' := hvT; unfold isT at hvT'; rw [decide_eq_true_eq] at hvT'
        simp [hvT]
        unfold tPos
        have hvlt := v.isLt
        omega
      · have hvlt : v.val < 3 * m := by unfold isT at hvT; simp at hvT; omega
        simp [hvT]
        omega
  rw [countFin_ext _ _ hmatch]
  rw [countFin_add_disjoint (fun v => pW1 v || pW2 v) pT (by
    intro v; dsimp [pW1, pW2, pT, mkW]; simp [Fin.ext_iff]; omega)]
  rw [countFin_add_disjoint pW1 pW2 (by
    intro v; dsimp [pW1, pW2, mkW]; simp [Fin.ext_iff]; omega)]
  rw [countFin_eq_single, countFin_eq_single, countFin_range (4 * m + r - c) (4 * m + r) (by omega) (by omega)]
  omega

theorem deg_B_le {m r : Nat} (hm : 3 ≤ m) (f : Code m) (u : Fin (4 * m + r)) (hu : isB m r u = true) :
    degBool (targetAdj m r f) u ≤ m + 1 := by
  unfold isB at hu; rw [decide_eq_true_eq] at hu
  have hi : u.val / 3 < m := by omega
  have hu_eq : u = mkB m r (u.val / 3) hi := by ext; unfold mkB; dsimp; omega
  rw [hu_eq, deg_B hm f (u.val / 3) hi]
  have := (f ⟨u.val / 3, hi⟩).isLt
  omega

theorem deg_W_bounds {m r : Nat} (_hm : 3 ≤ m) (f : Code m) (u : Fin (4 * m + r)) (hu : isW m r u = true) :
    m + r + 2 ≤ degBool (targetAdj m r f) u ∧ degBool (targetAdj m r f) u ≤ m + r + 3 := by
  unfold degBool
  have hu_orig := hu
  unfold isW at hu; rw [decide_eq_true_eq] at hu
  let k := wPos m r u
  have hk : k < 2 * m := by unfold k wPos; omega
  let pT : Fin (4 * m + r) → Bool := fun v => decide (3 * m ≤ v.val)
  let pB : Fin (4 * m + r) → Bool := fun v => decide (v = mkB m r (u.val / 3) (by omega))
  let pWL : Fin (4 * m + r) → Bool := fun v => decide (isW m r v = true ∧ wPos m r v + 1 = k)
  let pWR : Fin (4 * m + r) → Bool := fun v => decide (isW m r v = true ∧ k + 1 = wPos m r v)
  have huB : isB m r u = false := by unfold isB; rw [decide_eq_false_iff_not]; omega
  have huT : isT m r u = false := by unfold isT; rw [decide_eq_false_iff_not]; omega
  have hmatch : ∀ v, targetAdj m r f u v = (((pT v || pB v) || pWL v) || pWR v) := by
    intro v
    dsimp [pT, pB, pWL, pWR]
    by_cases hvT : isT m r v = true
    · have hvT' := hvT; unfold isT at hvT'; rw [decide_eq_true_eq] at hvT'
      have hne : u ≠ v := by intro h; subst h; omega
      have hbeq : (u == v) = false := by simp [beq_eq_false_iff_ne, hne]
      unfold targetAdj; simp [hbeq, hu_orig, huT, hvT, hvT']
    · have hvlt : v.val < 3 * m := by unfold isT at hvT; simp at hvT; omega
      have hvT_f : isT m r v = false := by cases h : isT m r v <;> simp [h] at hvT ⊢
      have hpT : decide (3 * m ≤ v.val) = false := by rw [decide_eq_false_iff_not]; omega
      by_cases hvB : isB m r v = true
      · have hvB' := hvB; unfold isB at hvB'; rw [decide_eq_true_eq] at hvB'
        have hvW_f : isW m r v = false := by unfold isW; rw [decide_eq_false_iff_not]; omega
        have hne : u ≠ v := by intro h; subst h; exact hu.2 hvB'.2
        have hbeq : (u == v) = false := by simp [beq_eq_false_iff_ne, hne]
        unfold targetAdj; simp [hbeq, hu_orig, huB, huT, hvT_f, hvB, hvW_f, hpT, mkB, Fin.ext_iff]
        omega
      · have hvW : isW m r v = true := by
          unfold isB at hvB; simp at hvB; unfold isW; rw [decide_eq_true_eq]; exact ⟨hvlt, hvB hvlt⟩
        have hvB_f : isB m r v = false := by cases h : isB m r v <;> simp [h] at hvB ⊢
        have hneB : v ≠ mkB m r (u.val / 3) (by omega) := by
          intro h; apply hvB; rw [h]; exact isB_mkB m r _ _
        by_cases heq : u = v
        · subst heq
          have h1 : ¬ (wPos m r u + 1 = k) := by dsimp [k]; omega
          have h2 : ¬ (k + 1 = wPos m r u) := by dsimp [k]; omega
          unfold targetAdj; simp [hpT, hneB, h1, h2]
        · have hbeq : (u == v) = false := by simp [beq_eq_false_iff_ne, heq]
          unfold targetAdj; simp [hbeq, hu_orig, huT, hvT_f, hvW, hpT, hneB, k]
          by_cases h1 : wPos m r u + 1 = wPos m r v <;> by_cases h2 : wPos m r v + 1 = wPos m r u <;> simp [h1, h2]
  rw [countFin_ext _ _ hmatch]
  rw [countFin_add_disjoint (fun v => (pT v || pB v) || pWL v) pWR (by
    intro v; dsimp [pT, pB, pWL, pWR, isW, mkB]; simp [Fin.ext_iff]; omega)]
  rw [countFin_add_disjoint (fun v => pT v || pB v) pWL (by
    intro v; dsimp [pT, pB, pWL, isW, mkB]; simp [Fin.ext_iff]; omega)]
  rw [countFin_add_disjoint pT pB (by
    intro v; dsimp [pT, pB, mkB]; simp [Fin.ext_iff]; omega)]
  rw [countFin_ge_bound (3 * m) (by omega), countFin_eq_single]
  have hWL_bound : (if 0 < k then 1 else 0) = countFin pWL := by
    by_cases h0 : 0 < k
    · simp [h0]
      have : countFin pWL = countFin (fun v => decide (v = mkW m r (k - 1) (by omega))) := by
        apply countFin_ext; intro v; dsimp [pWL]
        by_cases hv : v = mkW m r (k - 1) (by omega)
        · subst hv; rw [isW_mkW, wPos_mkW]; simp; omega
        · simp [hv]
          intro hvw hwp
          apply hv
          have := mkW_wPos m r v hvw
          rw [← this]; congr 1; omega
      rw [this, countFin_eq_single]
    · simp [h0]
      have : countFin pWL = countFin (fun _ : Fin (4 * m + r) => false) := by
        apply countFin_ext; intro v; dsimp [pWL]; simp; intro _; omega
      rw [this, countFin_const_false]
  have hWR_bound : (if k + 1 < 2 * m then 1 else 0) = countFin pWR := by
    by_cases h1 : k + 1 < 2 * m
    · simp [h1]
      have : countFin pWR = countFin (fun v => decide (v = mkW m r (k + 1) (by omega))) := by
        apply countFin_ext; intro v; dsimp [pWR]
        by_cases hv : v = mkW m r (k + 1) (by omega)
        · subst hv; rw [isW_mkW, wPos_mkW]; simp
        · simp [hv]
          intro hvw hwp
          apply hv
          have := mkW_wPos m r v hvw
          rw [← this]; congr 1; omega
      rw [this, countFin_eq_single]
    · simp [h1]
      have : countFin pWR = countFin (fun _ : Fin (4 * m + r) => false) := by
        apply countFin_ext; intro v; dsimp [pWR]; simp; intro hvw
        unfold isW at hvw; rw [decide_eq_true_eq] at hvw
        unfold wPos; omega
      rw [this, countFin_const_false]
  rw [← hWL_bound, ← hWR_bound]
  split <;> split <;> omega

theorem deg_T_ge {m r : Nat} (_hm : 3 ≤ m) (f : Code m) (u : Fin (4 * m + r)) (hu : isT m r u = true) :
    3 * m + r - 1 ≤ degBool (targetAdj m r f) u := by
  unfold degBool
  unfold isT at hu; rw [decide_eq_true_eq] at hu
  let pWT : Fin (4 * m + r) → Bool := fun v => (isW m r v || (isT m r v && decide (v ≠ u)))
  have hle : countFin pWT ≤ countFin (fun v => targetAdj m r f u v) := by
    apply countFin_le_of_imp
    intro v hv
    dsimp [pWT] at hv
    unfold targetAdj isB isW isT at *
    by_cases hvu : v = u
    · subst hvu; simp [hu] at hv; omega
    · have hbeq : (u == v) = false := by simp [beq_eq_false_iff_ne, Ne.symm hvu]
      by_cases hvt : 3 * m ≤ v.val
      · simp [hbeq, hu, hvt]
      · simp [hbeq, hu, hvt] at hv ⊢
        omega
  have hW_cnt : countFin (fun v : Fin (4 * m + r) => isW m r v) = 2 * m := by
    -- countFin isW + countFin isB = 3*m, and countFin isB = m
    have hWB : countFin (fun v : Fin (4 * m + r) => isW m r v || isB m r v) =
               countFin (fun v : Fin (4 * m + r) => isW m r v) +
               countFin (fun v : Fin (4 * m + r) => isB m r v) := by
      apply countFin_add_disjoint; intro v; unfold isW isB; simp; omega
    have hWB_eq : countFin (fun v : Fin (4 * m + r) => isW m r v || isB m r v) = 3 * m := by
      rw [countFin_ext _ (fun v : Fin (4 * m + r) => decide (v.val < 3 * m))]
      · exact countFin_lt_bound (3 * m) (by omega)
      · intro v; unfold isW isB; by_cases h1 : v.val < 3 * m <;> by_cases h2 : v.val % 3 = 1 <;> simp [h1, h2]
    have hB_eq : countFin (fun v : Fin (4 * m + r) => isB m r v) = m := by
      -- Prove for any k <= m: count of v < 3*k with v % 3 = 1 is k
      have aux : ∀ (k : Nat) (hk : 3 * k ≤ 4 * m + r),
          countFin (fun v : Fin (4 * m + r) => decide (v.val < 3 * k ∧ v.val % 3 = 1)) = k := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [countFin_ext _ (fun _ => false)]
          · exact countFin_const_false
          · intro v; simp
        | succ k ih =>
          intro hk
          have hsplit : countFin (fun v : Fin (4 * m + r) =>
              decide (v.val < 3 * k ∧ v.val % 3 = 1) || decide (v = ⟨3 * k + 1, by omega⟩)) =
              countFin (fun v : Fin (4 * m + r) => decide (v.val < 3 * k ∧ v.val % 3 = 1)) +
              countFin (fun v : Fin (4 * m + r) => decide (v = ⟨3 * k + 1, by omega⟩)) := by
            apply countFin_add_disjoint; intro v; simp [Fin.ext_iff]; omega
          rw [ih (by omega), countFin_eq_single] at hsplit
          refine Eq.trans ?_ hsplit
          apply countFin_ext; intro v
          by_cases h1 : v.val < 3 * k
          · have h2 : v.val < 3 * (k + 1) := by omega
            have h3 : v ≠ ⟨3 * k + 1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [h1, h2, h3]
          · by_cases h2 : v = ⟨3 * k + 1, by omega⟩
            · rw [h2]; simp; omega
            · have hne : v.val ≠ 3 * k + 1 := by intro h; apply h2; ext; exact h
              have h3 : ¬ (v.val < 3 * (k + 1) ∧ v.val % 3 = 1) := by omega
              simp [h1, h2, h3]
      exact aux m (by omega)
    omega
  have hT_cnt : countFin (fun v : Fin (4 * m + r) => isT m r v && decide (v ≠ u)) = m + r - 1 := by
    have h1 : countFin (fun v : Fin (4 * m + r) => (isT m r v && decide (v ≠ u)) || decide (v = u)) =
              countFin (fun v : Fin (4 * m + r) => isT m r v && decide (v ≠ u)) +
              countFin (fun v : Fin (4 * m + r) => decide (v = u)) := by
      apply countFin_add_disjoint; intro v; simp
    rw [countFin_eq_single u] at h1
    have h2 : countFin (fun v : Fin (4 * m + r) => (isT m r v && decide (v ≠ u)) || decide (v = u)) =
              countFin (fun v : Fin (4 * m + r) => decide (3 * m ≤ v.val)) := by
      apply countFin_ext; intro v; unfold isT
      by_cases hv : v = u
      · subst hv; simp [hu]
      · simp [hv]
    rw [h2, countFin_ge_bound (3 * m) (by omega)] at h1
    omega
  have hWT_eq : countFin pWT = 3 * m + r - 1 := by
    have h1 := countFin_add_disjoint (fun v => isW m r v) (fun v => isT m r v && decide (v ≠ u)) (by
      intro v; unfold isW isT; simp; omega)
    dsimp [pWT]
    rw [h1, hW_cnt, hT_cnt]
    omega
  omega

/-! ### Path Automorphism Rigidity on W and Iso => Eq or Rev -/

theorem targetAdj_iso_imp_eq_or_rev {m r : Nat} (hm : 3 ≤ m) (f g : Code m)
    (φ : Fin (4 * m + r) → Fin (4 * m + r))
    (hinj : ∀ u v, φ u = φ v → u = v)
    (hsurj : ∀ w, ∃ u, φ u = w)
    (hiso : ∀ u v, targetAdj m r f u v = targetAdj m r g (φ u) (φ v)) :
    g = f ∨ g = revCode f := by
  have hdeg : ∀ u, degBool (targetAdj m r f) u = degBool (targetAdj m r g) (φ u) :=
    degBool_iso _ _ φ hinj hsurj hiso
  -- 1. φ preserves B, W, T by disjoint degree bands!
  have hB : ∀ u, isB m r u = true → isB m r (φ u) = true := by
    intro u hu
    have hd1 := deg_B_le hm f u hu
    rw [hdeg u] at hd1
    by_cases hw : isW m r (φ u) = true
    · have := (deg_W_bounds hm g (φ u) hw).1; omega
    · by_cases ht : isT m r (φ u) = true
      · have := deg_T_ge hm g (φ u) ht; omega
      · unfold isB isW isT at *; simp at hw ht ⊢; omega
  have hW : ∀ u, isW m r u = true → isW m r (φ u) = true := by
    intro u hu
    have hd1 := deg_W_bounds hm f u hu
    rw [hdeg u] at hd1
    by_cases hb : isB m r (φ u) = true
    · have := deg_B_le hm g (φ u) hb; omega
    · by_cases ht : isT m r (φ u) = true
      · have := deg_T_ge hm g (φ u) ht; omega
      · unfold isB isW isT at *; simp at hb ht ⊢; omega
  -- 2. Define the induced permutation ψ on {0 .. 2*m - 1} via W!
  let ψ : Nat → Nat := fun k =>
    if hk : k < 2 * m then wPos m r (φ (mkW m r k hk)) else 0
  have hψ_lt : ∀ k, k < 2 * m → ψ k < 2 * m := by
    intro k hk
    dsimp [ψ]; simp [hk]
    have hφw := hW _ (isW_mkW m r k hk)
    unfold isW at hφw; rw [decide_eq_true_eq] at hφw
    unfold wPos; omega
  have hψ_inj : ∀ k₁ k₂, k₁ < 2 * m → k₂ < 2 * m → ψ k₁ = ψ k₂ → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ heq
    dsimp [ψ] at heq; simp [hk₁, hk₂] at heq
    have h1 := mkW_wPos m r (φ (mkW m r k₁ hk₁)) (hW _ (isW_mkW m r k₁ hk₁))
    have h2 := mkW_wPos m r (φ (mkW m r k₂ hk₂)) (hW _ (isW_mkW m r k₂ hk₂))
    have hφeq : φ (mkW m r k₁ hk₁) = φ (mkW m r k₂ hk₂) := by
      rw [← h1, ← h2]; congr 1
    have hmk := hinj _ _ hφeq
    have := congrArg (wPos m r) hmk
    rw [wPos_mkW, wPos_mkW] at this
    exact this
  have hψ_adj : ∀ k, k + 1 < 2 * m → ψ k + 1 = ψ (k + 1) ∨ ψ (k + 1) + 1 = ψ k := by
    intro k hk
    have hk0 : k < 2 * m := by omega
    have hu := isW_mkW m r k hk0
    have hv := isW_mkW m r (k + 1) hk
    have hadj : targetAdj m r f (mkW m r k hk0) (mkW m r (k + 1) hk) = true := by
      unfold targetAdj
      have hne : mkW m r k hk0 ≠ mkW m r (k + 1) hk := by
        intro h; have := congrArg (wPos m r) h; rw [wPos_mkW, wPos_mkW] at this; omega
      have hbeq : (mkW m r k hk0 == mkW m r (k + 1) hk) = false := by simp [beq_eq_false_iff_ne, hne]
      have hntu : isT m r (mkW m r k hk0) = false := by unfold isW isT at *; simp at hu ⊢; omega
      have hntv : isT m r (mkW m r (k + 1) hk) = false := by unfold isW isT at *; simp at hv ⊢; omega
      simp [hbeq, hu, hv, hntu, hntv, wPos_mkW]
    rw [hiso] at hadj
    have hφu := hW _ hu
    have hφv := hW _ hv
    have hntφu : isT m r (φ (mkW m r k hk0)) = false := by unfold isW isT at *; simp at hφu ⊢; omega
    have hntφv : isT m r (φ (mkW m r (k + 1) hk)) = false := by unfold isW isT at *; simp at hφv ⊢; omega
    unfold targetAdj at hadj
    by_cases hbeq : (φ (mkW m r k hk0) == φ (mkW m r (k + 1) hk)) = true
    · simp [hbeq] at hadj
    · simp [hbeq, hφu, hφv, hntφu, hntφv] at hadj
      dsimp [ψ]; simp [hk0, hk]
      exact hadj
  -- 3. Path automorphism rigidity: either ψ k = k for all k < 2m, or ψ k = 2m - 1 - k for all k < 2m!
  have hT : ∀ u, isT m r u = true → isT m r (φ u) = true := by
    intro u hu
    have hd1 := deg_T_ge hm f u hu
    rw [hdeg u] at hd1
    by_cases hb : isB m r (φ u) = true
    · have := deg_B_le hm g (φ u) hb; omega
    · by_cases hw : isW m r (φ u) = true
      · have := (deg_W_bounds hm g (φ u) hw).2; omega
      · unfold isB isW isT at *; simp at hb hw ⊢; omega
  have hW_inv : ∀ u, isW m r (φ u) = true → isW m r u = true := by
    intro u hφw
    by_cases hb : isB m r u = true
    · have := hB u hb; unfold isB isW at *; simp at hφw this; omega
    · by_cases ht : isT m r u = true
      · have := hT u ht; unfold isT isW at *; simp at hφw this; omega
      · unfold isB isW isT at *; simp at hb ht ⊢; omega
  have hψ0_end : ψ 0 = 0 ∨ ψ 0 = 2 * m - 1 := by
    by_cases h0 : ψ 0 = 0
    · exact Or.inl h0
    · by_cases h1 : ψ 0 = 2 * m - 1
      · exact Or.inr h1
      · exfalso
        have hlt0 : 0 < ψ 0 := by omega
        have hlt1 : ψ 0 + 1 < 2 * m := by have := hψ_lt 0 (by omega); omega
        let wL := mkW m r (ψ 0 - 1) (by omega)
        let wR := mkW m r (ψ 0 + 1) (by omega)
        have hw_adj : ∀ (k' : Nat) (hk' : k' < 2 * m),
            (ψ 0 + 1 = k' ∨ k' + 1 = ψ 0) →
            targetAdj m r g (φ (mkW m r 0 (by omega))) (mkW m r k' hk') = true := by
          intro k' hk' hstep
          have hφ0w : isW m r (φ (mkW m r 0 (by omega))) = true := hW _ (isW_mkW m r 0 (by omega))
          have hkw : isW m r (mkW m r k' hk') = true := isW_mkW m r k' hk'
          have hwp0 : wPos m r (φ (mkW m r 0 (by omega))) = ψ 0 := by dsimp [ψ]; simp [show 0 < 2 * m by omega]
          have hwpk : wPos m r (mkW m r k' hk') = k' := wPos_mkW m r k' hk'
          have hne' : φ (mkW m r 0 (by omega)) ≠ mkW m r k' hk' := by
            intro h; have := congrArg (wPos m r) h; rw [hwp0, hwpk] at this; omega
          have hbeq : (φ (mkW m r 0 (by omega)) == mkW m r k' hk') = false := by
            simp [beq_eq_false_iff_ne, hne']
          have hnt1 : isT m r (φ (mkW m r 0 (by omega))) = false := by unfold isW isT at *; simp at hφ0w ⊢; omega
          have hnt2 : isT m r (mkW m r k' hk') = false := by unfold isW isT at *; simp at hkw ⊢; omega
          unfold targetAdj
          simp [hbeq, hφ0w, hkw, hnt1, hnt2, hwp0, hwpk, hstep]
        obtain ⟨uL, huL⟩ := hsurj wL
        obtain ⟨uR, huR⟩ := hsurj wR
        have huL_W : isW m r uL = true := hW_inv uL (by rw [huL]; exact isW_mkW m r _ _)
        have huR_W : isW m r uR = true := hW_inv uR (by rw [huR]; exact isW_mkW m r _ _)
        have hadjL : targetAdj m r f (mkW m r 0 (by omega)) uL = true := by
          rw [hiso, huL]; exact hw_adj (ψ 0 - 1) (by omega) (Or.inr (by omega))
        have hadjR : targetAdj m r f (mkW m r 0 (by omega)) uR = true := by
          rw [hiso, huR]; exact hw_adj (ψ 0 + 1) (by omega) (Or.inl rfl)
        have hwpos_one : ∀ u, isW m r u = true →
            targetAdj m r f (mkW m r 0 (by omega)) u = true → wPos m r u = 1 := by
          intro u hu hadj
          have h0w := isW_mkW m r 0 (by omega)
          have hnt0 : isT m r (mkW m r 0 (by omega)) = false := by unfold isW isT at *; simp at h0w ⊢; omega
          have hntu : isT m r u = false := by unfold isW isT at *; simp at hu ⊢; omega
          unfold targetAdj at hadj
          by_cases hbeq : (mkW m r 0 (by omega) == u) = true
          · simp [hbeq] at hadj
          · simp [hbeq, h0w, hu, hnt0, hntu, wPos_mkW] at hadj
            omega
        have hpL : wPos m r uL = 1 := hwpos_one uL huL_W hadjL
        have hpR : wPos m r uR = 1 := hwpos_one uR huR_W hadjR
        have huLR : uL = uR := by
          have h1 := mkW_wPos m r uL huL_W
          have h2 := mkW_wPos m r uR huR_W
          rw [← h1, ← h2]; congr 1; omega
        have hwLR : wL = wR := by rw [← huL, ← huR, huLR]
        have := congrArg (wPos m r) hwLR
        dsimp [wL, wR] at this
        rw [wPos_mkW, wPos_mkW] at this
        omega
  -- Helper: given φ (mkW m r (2*i)) = mkW m r k, φ (mkB m r i) = mkB m r (k / 2)!
  have hB_follow : ∀ (i : Nat) (hi : i < m),
      (φ (mkB m r i hi)).val / 3 = ψ (2 * i) / 2 := by
    intro i hi
    have hbi_B := isB_mkB m r i hi
    have hw2i_W := isW_mkW m r (2 * i) (by omega)
    have hadj : targetAdj m r f (mkB m r i hi) (mkW m r (2 * i) (by omega)) = true := by
      rw [targetAdj_B_eq f i hi (mkW m r (2 * i) (by omega))]
      simp [isW_mkW m r (2 * i) (by omega)]
      unfold mkW; dsimp; omega
    rw [hiso] at hadj
    have hφb_B := hB _ hbi_B
    have hφw_W := hW _ hw2i_W
    have hφb_nt : isT m r (φ (mkB m r i hi)) = false := by unfold isB isT at *; simp at hφb_B ⊢; omega
    have hφw_nt : isT m r (φ (mkW m r (2 * i) (by omega))) = false := by unfold isW isT at *; simp at hφw_W ⊢; omega
    have hφb_nw : isW m r (φ (mkB m r i hi)) = false := by unfold isB isW at *; simp at hφb_B ⊢; omega
    unfold targetAdj at hadj
    by_cases hbeq : (φ (mkB m r i hi) == φ (mkW m r (2 * i) (by omega))) = true
    · simp [hbeq] at hadj
    · simp [hbeq, hφb_B, hφw_W, hφb_nt, hφw_nt, hφb_nw] at hadj
      rw [hadj]
      have hψeq : ψ (2 * i) = wPos m r (φ (mkW m r (2 * i) (by omega))) := by
        dsimp [ψ]; simp [show 2 * i < 2 * m by omega]
      rw [hψeq]
      unfold wPos; omega
  rcases hψ0_end with h0 | h0
  · -- Case 1: ψ k = k for all k < 2*m
    have hψ_id : ∀ k, k < 2 * m → ψ k = k := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        match k with
        | 0 => exact h0
        | 1 =>
          have hstep := hψ_adj 0 (by omega)
          change ψ 0 + 1 = ψ 1 ∨ ψ 1 + 1 = ψ 0 at hstep
          omega
        | k' + 2 =>
          have hprev1 := ih (k' + 1) (by omega) (by omega)
          have hprev0 := ih k' (by omega) (by omega)
          have hstep := hψ_adj (k' + 1) hk
          change ψ (k' + 1) + 1 = ψ (k' + 2) ∨ ψ (k' + 2) + 1 = ψ (k' + 1) at hstep
          rcases hstep with hup | hdn
          · omega
          · exfalso
            have := hψ_inj (k' + 2) k' hk (by omega) (by omega)
            omega
    left
    funext ⟨i, hi⟩
    have hdiv := hB_follow i hi
    rw [hψ_id (2 * i) (by omega)] at hdiv
    have hdiv' : (φ (mkB m r i hi)).val / 3 = i := by omega
    have hφb_B := hB _ (isB_mkB m r i hi)
    unfold isB at hφb_B; rw [decide_eq_true_eq] at hφb_B
    have hφb_eq : φ (mkB m r i hi) = mkB m r i hi := by
      apply Fin.ext
      change (φ (mkB m r i hi)).val = 3 * i + 1
      omega
    have hd := hdeg (mkB m r i hi)
    rw [hφb_eq, deg_B hm f i hi, deg_B hm g i hi] at hd
    ext; omega
  · -- Case 2: ψ k = 2*m - 1 - k for all k < 2*m
    have hψ_rev : ∀ k, k < 2 * m → ψ k = 2 * m - 1 - k := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        match k with
        | 0 => exact h0
        | 1 =>
          have hstep := hψ_adj 0 (by omega)
          change ψ 0 + 1 = ψ 1 ∨ ψ 1 + 1 = ψ 0 at hstep
          have hlt1 := hψ_lt 1 hk
          omega
        | k' + 2 =>
          have hprev1 := ih (k' + 1) (by omega) (by omega)
          have hprev0 := ih k' (by omega) (by omega)
          have hstep := hψ_adj (k' + 1) hk
          change ψ (k' + 1) + 1 = ψ (k' + 2) ∨ ψ (k' + 2) + 1 = ψ (k' + 1) at hstep
          rcases hstep with hup | hdn
          · exfalso
            have := hψ_inj (k' + 2) k' hk (by omega) (by omega)
            omega
          · omega
    right
    funext ⟨i, hi⟩
    have hdiv := hB_follow (m - 1 - i) (by omega)
    rw [hψ_rev (2 * (m - 1 - i)) (by omega)] at hdiv
    have hdiv' : (φ (mkB m r (m - 1 - i) (by omega))).val / 3 = i := by omega
    have hφb_B := hB _ (isB_mkB m r (m - 1 - i) (by omega))
    unfold isB at hφb_B; rw [decide_eq_true_eq] at hφb_B
    have hφb_eq : φ (mkB m r (m - 1 - i) (by omega)) = mkB m r i hi := by
      apply Fin.ext
      change (φ (mkB m r (m - 1 - i) (by omega))).val = 3 * i + 1
      omega
    have hd := hdeg (mkB m r (m - 1 - i) (by omega))
    rw [hφb_eq, deg_B hm f (m - 1 - i) (by omega), deg_B hm g i hi] at hd
    unfold revCode
    ext; dsimp; omega

/-! ### Canonical Code Counting: At Least (m - 1)^m / 2 Pairwise Non-Rev-Equivalent Codes -/

/-- Lexicographic comparison on functions Fin k -> Fin B. -/
def lexLeAux {k B : Nat} (f g : Fin k → Fin B) : Bool :=
  match k with
  | 0 => true
  | j + 1 =>
    if (f ⟨j, Nat.lt_succ_self j⟩).val < (g ⟨j, Nat.lt_succ_self j⟩).val then true
    else if (g ⟨j, Nat.lt_succ_self j⟩).val < (f ⟨j, Nat.lt_succ_self j⟩).val then false
    else lexLeAux (fun i : Fin j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i : Fin j => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem lexLeAux_total {k B : Nat} (f g : Fin k → Fin B) :
    lexLeAux f g = true ∨ lexLeAux g f = true := by
  induction k with
  | zero => left; rfl
  | succ j ih =>
    unfold lexLeAux
    by_cases h1 : (f ⟨j, Nat.lt_succ_self j⟩).val < (g ⟨j, Nat.lt_succ_self j⟩).val
    · left; simp [h1]
    · by_cases h2 : (g ⟨j, Nat.lt_succ_self j⟩).val < (f ⟨j, Nat.lt_succ_self j⟩).val
      · right; simp [h2]
      · simp [h1, h2]
        exact ih _ _

theorem lexLeAux_antisymm {k B : Nat} (f g : Fin k → Fin B)
    (h1 : lexLeAux f g = true) (h2 : lexLeAux g f = true) : f = g := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ j ih =>
    unfold lexLeAux at h1 h2
    by_cases hlt1 : (f ⟨j, Nat.lt_succ_self j⟩).val < (g ⟨j, Nat.lt_succ_self j⟩).val
    · have hlt2 : ¬ ((g ⟨j, Nat.lt_succ_self j⟩).val < (f ⟨j, Nat.lt_succ_self j⟩).val) := by omega
      simp [hlt1, hlt2] at h2
    · by_cases hlt2 : (g ⟨j, Nat.lt_succ_self j⟩).val < (f ⟨j, Nat.lt_succ_self j⟩).val
      · simp [hlt1, hlt2] at h1
      · simp [hlt1, hlt2] at h1 h2
        have hsub := ih _ _ h1 h2
        funext i
        by_cases hi : i.val < j
        · have := congrFun hsub ⟨i.val, hi⟩
          exact this
        · have hieq : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by dsimp; omega)
          rw [hieq]; ext; omega

/-- Complete enumeration of Fin k -> Fin B as a duplicate-free list of length B^k. -/
def allFuns (k B : Nat) : List (Fin k → Fin B) :=
  match k with
  | 0 => [fun i => Fin.elim0 i]
  | j + 1 =>
    (List.finRange B).flatMap fun b =>
      (allFuns j B).map fun f =>
        fun i : Fin (j + 1) =>
          if h : i.val < j then f ⟨i.val, h⟩ else b

theorem length_flatMap_const {α β : Type} (xs : List α) (g : α → List β) (c : Nat)
    (hc : ∀ x, (g x).length = c) :
    (xs.flatMap g).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons, List.length_append, hc x, ih, Nat.succ_mul, Nat.add_comm]

theorem length_allFuns (k B : Nat) : (allFuns k B).length = B ^ k := by
  induction k with
  | zero => simp [allFuns]
  | succ j ih =>
    unfold allFuns
    rw [length_flatMap_const _ _ (B ^ j) (fun b => by rw [List.length_map, ih])]
    rw [List.length_finRange, Nat.pow_succ, Nat.mul_comm]

theorem mem_allFuns (k B : Nat) (f : Fin k → Fin B) : f ∈ allFuns k B := by
  induction k with
  | zero =>
    unfold allFuns; simp
    funext i; exact Fin.elim0 i
  | succ j ih =>
    unfold allFuns
    rw [List.mem_flatMap]
    refine ⟨f ⟨j, Nat.lt_succ_self j⟩, List.mem_finRange _, ?_⟩
    rw [List.mem_map]
    refine ⟨fun i : Fin j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ih _, ?_⟩
    funext i
    by_cases hi : i.val < j
    · simp [hi]
    · simp [hi]; congr 1; ext; dsimp; omega

theorem nodup_append_of {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a ∈ xs, a ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    rw [List.cons_append, List.nodup_cons]
    rw [List.nodup_cons] at hx
    refine ⟨?_, ih hx.2 (fun a ha => hdisj a (List.mem_cons_of_mem x ha))⟩
    rw [List.mem_append]
    intro h
    rcases h with h1 | h2
    · exact hx.1 h1
    · exact hdisj x (List.mem_cons_self ..) h2

theorem nodup_flatMap_of {α β : Type} (xs : List α) (g : α → List β)
    (hxs : xs.Nodup) (hg : ∀ x ∈ xs, (g x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ z ∈ g x, z ∉ g y) :
    (xs.flatMap g).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    rw [List.nodup_cons] at hxs
    apply nodup_append_of (hg x (List.mem_cons_self ..))
    · exact ih hxs.2 (fun y hy => hg y (List.mem_cons_of_mem x hy))
        (fun a ha b hb => hdisj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
    · intro z hz hzm
      rw [List.mem_flatMap] at hzm
      obtain ⟨y, hy, hzy⟩ := hzm
      have hne : x ≠ y := fun h => hxs.1 (h ▸ hy)
      exact hdisj x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy) hne z hz hzy

theorem nodup_filter_of {α : Type} (p : α → Bool) (xs : List α) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    cases hp : p x
    · simp; exact ih h.2
    · simp [List.nodup_cons]
      exact ⟨fun hm => False.elim (h.1 hm), ih h.2⟩

theorem nodup_map_of {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y)
    (xs : List α) (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨y, hy, hfy⟩ := hm
    exact h.1 (hinj y x hfy ▸ hy)

theorem nodup_allFuns (k B : Nat) : (allFuns k B).Nodup := by
  induction k with
  | zero => unfold allFuns; simp
  | succ j ih =>
    unfold allFuns
    apply nodup_flatMap_of (List.finRange B) _ (List.nodup_finRange B)
    · intro b _
      apply nodup_map_of _ _ _ ih
      intro f₁ f₂ heq
      funext i
      have := congrFun heq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      simp [i.isLt] at this
      exact this
    · intro b₁ _ b₂ _ hne z hz₁ hz₂
      rw [List.mem_map] at hz₁ hz₂
      obtain ⟨f₁, _, rfl⟩ := hz₁
      obtain ⟨f₂, _, heq⟩ := hz₂
      have := congrFun heq ⟨j, Nat.lt_succ_self j⟩
      simp at this
      exact hne this.symm

/-- Canonical codes: those satisfying f <=_lex revCode f. -/
def canonCodes (m : Nat) : List (Code m) :=
  (allFuns m (m - 1)).filter fun f => lexLeAux f (revCode f)

theorem canonCodes_nodup (m : Nat) : (canonCodes m).Nodup :=
  nodup_filter_of _ _ (nodup_allFuns m (m - 1))

theorem canonCodes_distinct_nonrev {m : Nat} {f g : Code m}
    (hf : f ∈ canonCodes m) (hg : g ∈ canonCodes m) (hne : f ≠ g) :
    g ≠ f ∧ g ≠ revCode f := by
  refine ⟨Ne.symm hne, ?_⟩
  intro hrev
  unfold canonCodes at hf hg
  rw [List.mem_filter] at hf hg
  have h1 : lexLeAux f (revCode f) = true := hf.2
  have h2 : lexLeAux (revCode f) f = true := by
    have := hg.2
    rw [hrev, revCode_revCode] at this
    exact this
  exact hne (lexLeAux_antisymm f (revCode f) h1 h2 ▸ hrev.symm)

/-- List length bound via 2-to-1 map onto a Nodup list: 2 * |canonCodes m| >= (m - 1)^m. -/
theorem two_mul_canonCodes_ge (m : Nat) : 2 * (canonCodes m).length ≥ (m - 1) ^ m := by
  let L := allFuns m (m - 1)
  let C := canonCodes m
  let C_rev := C.map revCode
  have hsub : ∀ f ∈ L, f ∈ C ++ C_rev := by
    intro f hf
    rw [List.mem_append]
    rcases lexLeAux_total f (revCode f) with h1 | h2
    · left; unfold C canonCodes; rw [List.mem_filter]; exact ⟨hf, h1⟩
    · right; dsimp [C_rev]; rw [List.mem_map]
      refine ⟨revCode f, ?_, revCode_revCode f⟩
      unfold C canonCodes; rw [List.mem_filter]
      exact ⟨mem_allFuns m (m - 1) (revCode f), by rw [revCode_revCode]; exact h2⟩
  have hlen : L.length ≤ (C ++ C_rev).length := by
    have aux : ∀ {α : Type} [DecidableEq α] (xs ys : List α),
        xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
      intro α _ xs
      induction xs with
      | nil => intro ys _ _; exact Nat.zero_le _
      | cons x xs ih =>
        intro ys hnd hsub
        rw [List.nodup_cons] at hnd
        have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
        have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := by
          intro z hz
          have hne : z ≠ x := fun h => hnd.1 (h ▸ hz)
          exact List.mem_erase_of_ne hne |>.mpr (hsub z (List.mem_cons_of_mem x hz))
        have hle := ih (ys.erase x) hnd.2 hsub'
        have herase : (ys.erase x).length + 1 = ys.length := by
          rw [List.length_erase_of_mem hx]
          have : 0 < ys.length := List.length_pos_of_mem hx
          omega
        simp; omega
    haveI : DecidableEq (Code m) := fun a b =>
      if h : lexLeAux a b = true ∧ lexLeAux b a = true then
        isTrue (lexLeAux_antisymm a b h.1 h.2)
      else
        isFalse (fun heq => by
          subst heq
          rcases lexLeAux_total a a with h1 | h1 <;> exact h ⟨h1, h1⟩)
    exact aux L (C ++ C_rev) (nodup_allFuns m (m - 1)) hsub
  rw [List.length_append, List.length_map] at hlen
  have hL : L.length = (m - 1) ^ m := length_allFuns m (m - 1)
  have hC : C.length = (canonCodes m).length := rfl
  omega

/-! ## Section 4: Geometric Construction of Simple Polygons `polyOf m r f` -/

/-- Exact integer cross-product expansion of orientQ for integer endpoints a, b and rational p. -/
def orientQNum (a b : Pt) (p : QPt) : Int :=
  (b.1 - a.1) * (p.2.num - a.2 * p.2.den) * p.1.den -
  (b.2 - a.2) * (p.1.num - a.1 * p.1.den) * p.2.den

theorem orientQ_toQ_num (a b : Pt) (p : QPt) :
    (orientQ (toQ a) (toQ b) p).num = orientQNum a b p := by
  unfold orientQ toQ qOfInt qSub qMul orientQNum
  dsimp
  simp [Int.mul_one, Int.one_mul]

theorem qLt_orientQ_zero_iff (a b : Pt) (p : QPt) :
    qLt (orientQ (toQ a) (toQ b) p) q0 ↔ orientQNum a b p < 0 := by
  unfold qLt q0
  rw [orientQ_toQ_num]
  simp [Int.mul_one, Int.zero_mul]

theorem qLt_zero_orientQ_iff (a b : Pt) (p : QPt) :
    qLt q0 (orientQ (toQ a) (toQ b) p) ↔ 0 < orientQNum a b p := by
  unfold qLt q0
  rw [orientQ_toQ_num]
  simp [Int.mul_one, Int.zero_mul]

theorem qEq_orientQ_zero_iff (a b : Pt) (p : QPt) :
    qEq (orientQ (toQ a) (toQ b) p) q0 ↔ orientQNum a b p = 0 := by
  unfold qEq q0
  rw [orientQ_toQ_num]
  simp [Int.mul_one, Int.zero_mul]

theorem qLe_toQ_iff (z : Int) (q : RatQ) : qLe (qOfInt z) q ↔ z * q.den ≤ q.num := by
  unfold qLe qOfInt; simp [Int.mul_one]

theorem qLe_of_toQ_iff (q : RatQ) (z : Int) : qLe q (qOfInt z) ↔ q.num ≤ z * q.den := by
  unfold qLe qOfInt; simp [Int.mul_one]

theorem qLt_toQ_iff (z : Int) (q : RatQ) : qLt (qOfInt z) q ↔ z * q.den < q.num := by
  unfold qLt qOfInt; simp [Int.mul_one]

theorem qLt_of_toQ_iff (q : RatQ) (z : Int) : qLt q (qOfInt z) ↔ q.num < z * q.den := by
  unfold qLt qOfInt; simp [Int.mul_one]

theorem qEq_toQ_iff (q : RatQ) (z : Int) : qEq q (qOfInt z) ↔ q.num = z * q.den := by
  unfold qEq qOfInt; simp [Int.mul_one]

/-- Bilinearity of orientQNum along lerpQ of integer vertices. -/
theorem orientQNum_lerp (a b u v : Pt) (t : RatQ) :
    orientQNum a b (lerpQ (toQ u) (toQ v) t) =
      t.den * t.den * t.den * ((t.den - t.num) * orientI a b u + t.num * orientI a b v) := by
  unfold orientQNum lerpQ toQ qOfInt qAdd qSub qMul q1 orientI
  dsimp
  -- Pure polynomial identity in Int!
  have h1 : ∀ x y : Int, (1 * t.den - t.num * 1) * x * (t.den * 1) + t.num * y * (1 * t.den * 1) =
            t.den * ((t.den - t.num) * x + t.num * y) := by
    intro x y
    simp only [Int.one_mul, Int.mul_one]
    rw [Int.mul_add, Int.mul_comm t.den ((t.den - t.num) * x), Int.mul_comm t.den (t.num * y)]
  have h2 : 1 * t.den * 1 * (t.den * 1) = t.den * t.den := by simp [Int.one_mul, Int.mul_one]
  rw [h1 u.2 v.2, h1 u.1 v.1, h2]
  have h3 : ∀ z c : Int, t.den * ((t.den - t.num) * z + t.num * c) - a.2 * (t.den * t.den) =
            t.den * ((t.den - t.num) * (z - a.2) + t.num * (c - a.2)) := by
    intro z c
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub]
    have ha : (t.den - t.num) * a.2 + t.num * a.2 = t.den * a.2 := by
      rw [Int.sub_mul, Int.sub_add_cancel]
    have hb : t.den * ((t.den - t.num) * a.2) + t.den * (t.num * a.2) = a.2 * (t.den * t.den) := by
      rw [← Int.mul_add, ha, ← Int.mul_assoc, Int.mul_comm]
    omega
  have h4 : ∀ z c : Int, t.den * ((t.den - t.num) * z + t.num * c) - a.1 * (t.den * t.den) =
            t.den * ((t.den - t.num) * (z - a.1) + t.num * (c - a.1)) := by
    intro z c
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub]
    have ha : (t.den - t.num) * a.1 + t.num * a.1 = t.den * a.1 := by
      rw [Int.sub_mul, Int.sub_add_cancel]
    have hb : t.den * ((t.den - t.num) * a.1) + t.den * (t.num * a.1) = a.1 * (t.den * t.den) := by
      rw [← Int.mul_add, ha, ← Int.mul_assoc, Int.mul_comm]
    omega
  rw [h3 u.2 v.2, h4 u.1 v.1]
  have hfac : ∀ A B C D : Int,
      A * (t.den * B) * (t.den * t.den) - C * (t.den * D) * (t.den * t.den) =
      t.den * t.den * t.den * (A * B - C * D) := by
    intro A B C D
    have hL : A * (t.den * B) * (t.den * t.den) = t.den * t.den * t.den * (A * B) := by
      calc A * (t.den * B) * (t.den * t.den)
          = (t.den * (A * B)) * (t.den * t.den) := by rw [Int.mul_left_comm A t.den B]
        _ = t.den * (t.den * t.den) * (A * B) := by rw [Int.mul_right_comm t.den (A * B)]
        _ = t.den * t.den * t.den * (A * B) := by rw [← Int.mul_assoc t.den t.den t.den]
    have hR : C * (t.den * D) * (t.den * t.den) = t.den * t.den * t.den * (C * D) := by
      calc C * (t.den * D) * (t.den * t.den)
          = (t.den * (C * D)) * (t.den * t.den) := by rw [Int.mul_left_comm C t.den D]
        _ = t.den * (t.den * t.den) * (C * D) := by rw [Int.mul_right_comm t.den (C * D)]
        _ = t.den * t.den * t.den * (C * D) := by rw [← Int.mul_assoc t.den t.den t.den]
    rw [hL, hR, ← Int.mul_sub]
  rw [hfac]
  congr 1
  -- Remaining identity: dx * (s * uy + t * vy) - dy * (s * ux + t * vx) = s * (dx*uy - dy*ux) + t * (dx*vy - dy*vx)
  have hlin : ∀ dx dy s r ux uy vx vy : Int,
      dx * (s * uy + r * vy) - dy * (s * ux + r * vx) =
      s * (dx * uy - dy * ux) + r * (dx * vy - dy * vx) := by
    intro dx dy s r ux uy vx vy
    rw [Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub]
    rw [Int.mul_left_comm dx s uy, Int.mul_left_comm dx r vy,
        Int.mul_left_comm dy s ux, Int.mul_left_comm dy r vx]
    omega
  exact hlin (b.1 - a.1) (b.2 - a.2) (t.den - t.num) t.num (u.1 - a.1) (u.2 - a.2) (v.1 - a.1) (v.2 - a.2)

theorem orientQNum_lerp_pos_iff (a b u v : Pt) (t : RatQ) :
    0 < orientQNum a b (lerpQ (toQ u) (toQ v) t) ↔
      0 < (t.den - t.num) * orientI a b u + t.num * orientI a b v := by
  rw [orientQNum_lerp]
  have hd3 : 0 < t.den * t.den * t.den := Int.mul_pos (Int.mul_pos t.hden t.hden) t.hden
  constructor
  · intro h
    by_cases hle : (t.den - t.num) * orientI a b u + t.num * orientI a b v ≤ 0
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hd3) hle
      omega
    · omega
  · intro h
    exact Int.mul_pos hd3 h

theorem orientQNum_lerp_neg_iff (a b u v : Pt) (t : RatQ) :
    orientQNum a b (lerpQ (toQ u) (toQ v) t) < 0 ↔
      (t.den - t.num) * orientI a b u + t.num * orientI a b v < 0 := by
  rw [orientQNum_lerp]
  have hd3 : 0 < t.den * t.den * t.den := Int.mul_pos (Int.mul_pos t.hden t.hden) t.hden
  constructor
  · intro h
    by_cases hge : 0 ≤ (t.den - t.num) * orientI a b u + t.num * orientI a b v
    · have := Int.mul_nonneg (Int.le_of_lt hd3) hge
      omega
    · omega
  · intro h
    have := Int.mul_neg_of_pos_of_neg hd3 h
    exact this

/-- Coordinates of lerpQ (toQ u) (toQ v) t simplified to a single denominator t.den. -/
theorem lerpQ_x_qLe_int (u v : Pt) (t : RatQ) (z : Int) :
    qLe (lerpQ (toQ u) (toQ v) t).1 (qOfInt z) ↔
      (t.den - t.num) * u.1 + t.num * v.1 ≤ z * t.den := by
  unfold qLe lerpQ toQ qOfInt qAdd qSub qMul q1
  dsimp
  have h1 : ((1 * t.den - t.num * 1) * u.1 * (t.den * 1) + t.num * v.1 * (1 * t.den * 1)) * 1 =
            t.den * ((t.den - t.num) * u.1 + t.num * v.1) := by
    simp only [Int.one_mul, Int.mul_one]
    rw [Int.mul_add, Int.mul_comm t.den ((t.den - t.num) * u.1), Int.mul_comm t.den (t.num * v.1)]
  have h2 : z * (1 * t.den * 1 * (t.den * 1)) = t.den * (z * t.den) := by
    simp only [Int.one_mul, Int.mul_one]
    rw [Int.mul_left_comm]
  rw [h1, h2]
  constructor
  · intro h; exact Int.le_of_mul_le_mul_left h t.hden
  · intro h; exact Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt t.hden)

theorem lerpQ_x_int_qLe (u v : Pt) (t : RatQ) (z : Int) :
    qLe (qOfInt z) (lerpQ (toQ u) (toQ v) t).1 ↔
      z * t.den ≤ (t.den - t.num) * u.1 + t.num * v.1 := by
  unfold qLe lerpQ toQ qOfInt qAdd qSub qMul q1
  dsimp
  have h1 : ((1 * t.den - t.num * 1) * u.1 * (t.den * 1) + t.num * v.1 * (1 * t.den * 1)) * 1 =
            t.den * ((t.den - t.num) * u.1 + t.num * v.1) := by
    simp only [Int.one_mul, Int.mul_one]
    rw [Int.mul_add, Int.mul_comm t.den ((t.den - t.num) * u.1), Int.mul_comm t.den (t.num * v.1)]
  have h2 : z * (1 * t.den * 1 * (t.den * 1)) = t.den * (z * t.den) := by
    simp only [Int.one_mul, Int.mul_one]
    rw [Int.mul_left_comm]
  rw [h1, h2]
  constructor
  · intro h; exact Int.le_of_mul_le_mul_left h t.hden
  · intro h; exact Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt t.hden)

theorem lerpQ_x_qLt_int (u v : Pt) (t : RatQ) (z : Int) :
    qLt (lerpQ (toQ u) (toQ v) t).1 (qOfInt z) ↔
      (t.den - t.num) * u.1 + t.num * v.1 < z * t.den := by
  unfold qLt lerpQ toQ qOfInt qAdd qSub qMul q1
  dsimp
  have h1 : ((1 * t.den - t.num * 1) * u.1 * (t.den * 1) + t.num * v.1 * (1 * t.den * 1)) * 1 =
            t.den * ((t.den - t.num) * u.1 + t.num * v.1) := by
    simp only [Int.one_mul, Int.mul_one]
    rw [Int.mul_add, Int.mul_comm t.den ((t.den - t.num) * u.1), Int.mul_comm t.den (t.num * v.1)]
  have h2 : z * (1 * t.den * 1 * (t.den * 1)) = t.den * (z * t.den) := by
    simp only [Int.one_mul, Int.mul_one]
    rw [Int.mul_left_comm]
  rw [h1, h2]
  constructor
  · intro h; exact Int.lt_of_mul_lt_mul_left h (Int.le_of_lt t.hden)
  · intro h; exact Int.mul_lt_mul_of_pos_left h t.hden

/-- Explicit integer coordinates of our simple (4*m + r)-gon P(f). -/
def polyN (m r : Nat) : Int := 3 * (m : Int) + (r : Int)

def polyC (m r : Nat) : Int :=
  2 * polyN m r * polyN m r

def ptW (k : Nat) : Pt :=
  ((k : Int), -((k : Int) * (k : Int)))

def ptT (m r j : Nat) : Pt :=
  (2 * (m : Int) + 1 + (j : Int),
   polyC m r * (((m + r - j : Nat) : Int)) - ((j : Int) * (j : Int)))

def pocketSlope (m r : Nat) (f : Code m) (i : Nat) : Int :=
  let v := codeVal f i
  let k := 2 * i + 1
  let dy := (ptT m r v).2 - (ptW k).2
  let dx := (ptT m r v).1 - (ptW k).1
  dy / dx + 1

def ptB (m r : Nat) (f : Code m) (i : Nat) : Pt :=
  (2 * (i : Int), (ptW (2 * i + 1)).2 - pocketSlope m r f i)

def polyOf (m r : Nat) (f : Code m) (u : Fin (4 * m + r)) : Pt :=
  if u.val < 3 * m then
    if u.val % 3 = 1 then ptB m r f (u.val / 3)
    else ptW (wPos m r u)
  else ptT m r (tPos m r u)

theorem polyOf_mkW (m r : Nat) (f : Code m) (k : Nat) (hk : k < 2 * m) :
    polyOf m r f (mkW m r k hk) = ptW k := by
  unfold polyOf
  have h1 : (mkW m r k hk).val < 3 * m := by unfold mkW; dsimp; omega
  have h2 : (mkW m r k hk).val % 3 ≠ 1 := by unfold mkW; dsimp; omega
  simp [h1, h2, wPos_mkW]

theorem polyOf_mkB (m r : Nat) (f : Code m) (i : Nat) (hi : i < m) :
    polyOf m r f (mkB m r i hi) = ptB m r f i := by
  unfold polyOf mkB; dsimp
  have h1 : 3 * i + 1 < 3 * m := by omega
  have h2 : (3 * i + 1) % 3 = 1 := by omega
  simp [h1, h2]
  congr 1; omega

theorem polyOf_mkT (m r : Nat) (f : Code m) (j : Nat) (hj : j < m + r) :
    polyOf m r f (mkT m r j hj) = ptT m r j := by
  unfold polyOf mkT tPos; dsimp
  have h1 : ¬ (4 * m + r - 1 - j < 3 * m) := by omega
  simp [h1]
  congr 1; omega

/-! ### Key Slope & Orientation Lemmas for `polyOf m r f` -/

theorem ptT_y_pos {m r j : Nat} (hm : 3 ≤ m) (hj : j < m + r) :
    polyN m r * polyN m r < (ptT m r j).2 := by
  unfold ptT polyC
  dsimp
  have hmj : (1 : Int) ≤ (((m + r - j : Nat) : Int)) := by omega
  have hN : (1 : Int) ≤ polyN m r := by unfold polyN; omega
  have hN2 : 0 < polyN m r * polyN m r := Int.mul_pos (by omega) (by omega)
  have hC1 : 2 * polyN m r * polyN m r ≤
             2 * polyN m r * polyN m r * (((m + r - j : Nat) : Int)) := by
    have := Int.mul_le_mul_of_nonneg_left hmj (show 0 ≤ 2 * polyN m r * polyN m r by
      rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.le_of_lt hN2))
    simpa [Int.mul_one] using this
  have hjN : (j : Int) < polyN m r := by unfold polyN; omega
  have hj2 : (j : Int) * (j : Int) < polyN m r * polyN m r := by
    have h1 := Int.mul_lt_mul_of_pos_right hjN (show (0 : Int) < polyN m r by omega)
    have h2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hjN) (show (0 : Int) ≤ (j : Int) by omega)
    omega
  have hmul : 2 * polyN m r * polyN m r = 2 * (polyN m r * polyN m r) := Int.mul_assoc _ _ _
  omega

theorem pocketSlope_pos {m r : Nat} (hm : 3 ≤ m) (f : Code m) (i : Nat) (hi : i < m) :
    1 ≤ pocketSlope m r f i := by
  unfold pocketSlope codeVal
  dsimp
  simp [hi]
  have hv : (f ⟨i, hi⟩).val + 1 < m + r := by have := (f ⟨i, hi⟩).isLt; omega
  have hdy : 0 ≤ (ptT m r ((f ⟨i, hi⟩).val + 1)).2 - (ptW (2 * i + 1)).2 := by
    have h1 := ptT_y_pos hm hv
    have h2 : (ptW (2 * i + 1)).2 ≤ 0 := by
      unfold ptW; dsimp
      have := Int.mul_nonneg (show (0 : Int) ≤ 2 * (i : Int) + 1 by omega)
                             (show (0 : Int) ≤ 2 * (i : Int) + 1 by omega)
      omega
    have h3 : 0 < polyN m r * polyN m r := Int.mul_pos (by unfold polyN; omega) (by unfold polyN; omega)
    omega
  have hdx : 0 < (ptT m r ((f ⟨i, hi⟩).val + 1)).1 - (ptW (2 * i + 1)).1 := by
    unfold ptT ptW; dsimp; omega
  have hdiv : 0 ≤ ((ptT m r ((f ⟨i, hi⟩).val + 1)).2 - (ptW (2 * i + 1)).2) /
                  ((ptT m r ((f ⟨i, hi⟩).val + 1)).1 - (ptW (2 * i + 1)).1) :=
    Int.ediv_nonneg hdy (Int.le_of_lt hdx)
  omega

theorem orientI_B_W_T_eq (m r : Nat) (f : Code m) (i j : Nat) :
    orientI (ptB m r f i) (ptW (2 * i + 1)) (ptT m r j) =
      ((ptT m r j).2 - (ptW (2 * i + 1)).2) -
      pocketSlope m r f i * ((ptT m r j).1 - (ptW (2 * i + 1)).1) := by
  unfold orientI ptB
  dsimp
  have hx1 : (ptW (2 * i + 1)).1 - 2 * (i : Int) = 1 := by unfold ptW; dsimp; omega
  have hy1 : (ptW (2 * i + 1)).2 - ((ptW (2 * i + 1)).2 - pocketSlope m r f i) = pocketSlope m r f i := by omega
  have hx2 : (ptT m r j).1 - 2 * (i : Int) = ((ptT m r j).1 - (ptW (2 * i + 1)).1) + 1 := by
    unfold ptT ptW; dsimp; omega
  rw [hx1, hy1, hx2, Int.one_mul, Int.mul_add, Int.mul_one]
  omega

theorem orientI_B_W_T_pos {m r : Nat} (hm : 3 ≤ m) (f : Code m) {i j : Nat}
    (hi : i < m) (hj : j < codeVal f i) :
    0 < orientI (ptB m r f i) (ptW (2 * i + 1)) (ptT m r j) := by
  rw [orientI_B_W_T_eq]
  let v := codeVal f i
  have hv_lt : v < m := by unfold v codeVal; simp [hi]; have := (f ⟨i, hi⟩).isLt; omega
  let k := 2 * i + 1
  let dx_v := (ptT m r v).1 - (ptW k).1
  let dy_v := (ptT m r v).2 - (ptW k).2
  let dx_j := (ptT m r j).1 - (ptW k).1
  let dy_j := (ptT m r j).2 - (ptW k).2
  let s := pocketSlope m r f i
  have hs_eq : s = dy_v / dx_v + 1 := rfl
  have hdxv_pos : 0 < dx_v := by unfold dx_v ptT ptW k; dsimp; omega
  have hdxv_le : dx_v ≤ polyN m r := by unfold dx_v ptT ptW k polyN; dsimp; omega
  have hdxj_lt : dx_j < dx_v := by unfold dx_j dx_v ptT ptW k; dsimp; omega
  have hs_pos : 1 ≤ s := pocketSlope_pos hm f i hi
  have hs_dxv : s * dx_v ≤ dy_v + dx_v := by
    rw [hs_eq, Int.add_mul, Int.one_mul]
    have hdiv := Int.mul_ediv_add_emod dy_v dx_v
    have hmod := Int.emod_nonneg dy_v (Int.ne_of_gt hdxv_pos)
    rw [Int.mul_comm] at hdiv
    omega
  have hs_dxj : s * dx_j ≤ s * dx_v :=
    Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hdxj_lt) (by omega)
  have hdy_gap : dy_v + polyC m r ≤ dy_j := by
    unfold dy_j dy_v ptT polyC; dsimp
    have hstep : ((m + r - v : Nat) : Int) + 1 ≤ ((m + r - j : Nat) : Int) := by omega
    have hCpos : 0 ≤ 2 * polyN m r * polyN m r := by
      rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by unfold polyN; omega) (by unfold polyN; omega))
    have h1 := Int.mul_le_mul_of_nonneg_left hstep hCpos
    rw [Int.mul_add, Int.mul_one] at h1
    have hjv : (j : Int) * (j : Int) ≤ (v : Int) * (v : Int) := by
      have hle : (j : Int) ≤ (v : Int) := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left hle (show (0 : Int) ≤ (j : Int) by omega)
      have h3 := Int.mul_le_mul_of_nonneg_right hle (show (0 : Int) ≤ (v : Int) by omega)
      omega
    omega
  have hC_gt : dx_v < polyC m r := by
    unfold polyC
    have hN : (1 : Int) ≤ polyN m r := by unfold polyN; omega
    have hN2 : polyN m r ≤ polyN m r * polyN m r := by
      have := Int.mul_le_mul_of_nonneg_left hN (show (0 : Int) ≤ polyN m r by omega)
      simpa [Int.mul_one] using this
    rw [Int.mul_assoc]; omega
  change 0 < dy_j - s * dx_j
  omega

theorem orientI_B_W_T_neg {m r : Nat} (hm : 3 ≤ m) (f : Code m) {i j : Nat}
    (hi : i < m) (hj1 : codeVal f i ≤ j) (hj2 : j < m + r) :
    orientI (ptB m r f i) (ptW (2 * i + 1)) (ptT m r j) < 0 := by
  rw [orientI_B_W_T_eq]
  let v := codeVal f i
  have hv_lt : v < m := by unfold v codeVal; simp [hi]; have := (f ⟨i, hi⟩).isLt; omega
  let k := 2 * i + 1
  let dx_v := (ptT m r v).1 - (ptW k).1
  let dy_v := (ptT m r v).2 - (ptW k).2
  let dx_j := (ptT m r j).1 - (ptW k).1
  let dy_j := (ptT m r j).2 - (ptW k).2
  let s := pocketSlope m r f i
  have hs_eq : s = dy_v / dx_v + 1 := rfl
  have hdxv_pos : 0 < dx_v := by unfold dx_v ptT ptW k; dsimp; omega
  have hdx_le : dx_v ≤ dx_j := by unfold dx_v dx_j ptT ptW k; dsimp; omega
  have hs_pos : 1 ≤ s := pocketSlope_pos hm f i hi
  have hs_dxv_gt : dy_v < s * dx_v := by
    rw [hs_eq, Int.add_mul, Int.one_mul]
    have hdiv := Int.mul_ediv_add_emod dy_v dx_v
    have hmod := Int.emod_lt_of_pos dy_v hdxv_pos
    rw [Int.mul_comm] at hdiv
    omega
  have hs_dxj : s * dx_v ≤ s * dx_j := Int.mul_le_mul_of_nonneg_left hdx_le (by omega)
  have hdy_le : dy_j ≤ dy_v := by
    unfold dy_j dy_v ptT polyC; dsimp
    have hstep : ((m + r - j : Nat) : Int) ≤ ((m + r - v : Nat) : Int) := by omega
    have hCpos : 0 ≤ 2 * polyN m r * polyN m r := by
      rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by unfold polyN; omega) (by unfold polyN; omega))
    have h1 := Int.mul_le_mul_of_nonneg_left hstep hCpos
    have hvj : (v : Int) * (v : Int) ≤ (j : Int) * (j : Int) := by
      have hle : (v : Int) ≤ (j : Int) := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left hle (show (0 : Int) ≤ (v : Int) by omega)
      have h3 := Int.mul_le_mul_of_nonneg_right hle (show (0 : Int) ≤ (j : Int) by omega)
      omega
    omega
  change dy_j - s * dx_j < 0
  omega

/-! ### Global Upper-Chain Concavity & Lower-Envelope Inequalities -/

/-- For any two integers a <= b, a^2 <= b^2 when 0 <= a. -/
theorem sq_le_sq_of_le {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have h1 := Int.mul_le_mul_of_nonneg_left hab ha
  have h2 := Int.mul_le_mul_of_nonneg_right hab (show 0 ≤ b by omega)
  omega

theorem sq_lt_sq_of_lt {a b : Int} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  have h1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hab) ha
  have h2 := Int.mul_lt_mul_of_pos_right hab (show 0 < b by omega)
  omega

/-- Every point on W[k] (k < 2m) has y <= 0, and every B[i] (i < m) has y < y(W[2i+1]) < y(W[2i]) <= 0. -/
theorem ptW_y_le_zero (k : Nat) : (ptW k).2 ≤ 0 := by
  unfold ptW; dsimp
  have := Int.mul_nonneg (show (0 : Int) ≤ (k : Int) by omega) (show (0 : Int) ≤ (k : Int) by omega)
  omega

theorem ptB_y_lt_ptW {m r : Nat} (hm : 3 ≤ m) (f : Code m) {i : Nat} (hi : i < m) :
    (ptB m r f i).2 < (ptW (2 * i + 1)).2 ∧ (ptW (2 * i + 1)).2 < (ptW (2 * i)).2 := by
  have hs := @pocketSlope_pos m r hm f i hi
  constructor
  · unfold ptB; dsimp; omega
  · unfold ptW; dsimp
    have := sq_lt_sq_of_lt (show (0 : Int) ≤ 2 * (i : Int) by omega) (show 2 * (i : Int) < 2 * (i : Int) + 1 by omega)
    omega

/-- Upper-chain edge W[0] -> T[0]: every vertex of polyOf lies on or below it (orientI <= 0). -/
theorem orientI_W0_T0_le {m r : Nat} (hm : 3 ≤ m) (f : Code m) (u : Fin (4 * m + r)) :
    orientI (ptW 0) (ptT m r 0) (polyOf m r f u) ≤ 0 := by
  have hT0_pos : 0 < (ptT m r 0).2 := by
    have h1 := ptT_y_pos hm (show 0 < m + r by omega)
    have h2 : 0 < polyN m r * polyN m r := Int.mul_pos (by unfold polyN; omega) (by unfold polyN; omega)
    omega
  unfold orientI ptW; dsimp
  simp only [Int.sub_zero]
  unfold polyOf
  split
  · split
    · -- B[i]: x >= 0, y < 0
      rename_i hlt hmod
      have hi : u.val / 3 < m := by omega
      have hB := @ptB_y_lt_ptW m r hm f (u.val / 3) hi
      have hW0 := ptW_y_le_zero (2 * (u.val / 3))
      have hx : 0 ≤ (ptB m r f (u.val / 3)).1 := by unfold ptB; dsimp; omega
      have h1 := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (ptT m r 0).1 by unfold ptT; dsimp; omega)
                   (show (ptB m r f (u.val / 3)).2 ≤ 0 by omega)
      have h2 := Int.mul_nonneg (Int.le_of_lt hT0_pos) hx
      omega
    · -- W[k]: x >= 0, y <= 0
      have hy := ptW_y_le_zero (wPos m r u)
      have hx : 0 ≤ (ptW (wPos m r u)).1 := by unfold ptW; dsimp; omega
      have h1 := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (ptT m r 0).1 by unfold ptT; dsimp; omega) hy
      have h2 := Int.mul_nonneg (Int.le_of_lt hT0_pos) hx
      omega
  · -- T[j]: x = 2m+1+j >= 2m+1 = x(T0), y = Y_j <= Y_0
    have hj : tPos m r u < m + r := by unfold tPos; omega
    have hx : (ptT m r 0).1 ≤ (ptT m r (tPos m r u)).1 := by unfold ptT; dsimp; omega
    have hy : (ptT m r (tPos m r u)).2 ≤ (ptT m r 0).2 := by
      unfold ptT polyC; dsimp
      have hCpos : 0 ≤ 2 * polyN m r * polyN m r := by
        rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by unfold polyN; omega) (by unfold polyN; omega))
      have h1 := Int.mul_le_mul_of_nonneg_left (show ((m + r - tPos m r u : Nat) : Int) ≤ (m : Int) + (r : Int) by omega) hCpos
      have h2 := Int.mul_nonneg (show (0 : Int) ≤ (tPos m r u : Int) by omega) (show (0 : Int) ≤ (tPos m r u : Int) by omega)
      omega
    have h1 := Int.mul_le_mul_of_nonneg_left hy (show 0 ≤ (ptT m r 0).1 by unfold ptT; dsimp; omega)
    have h2 := Int.mul_le_mul_of_nonneg_left hx (Int.le_of_lt hT0_pos)
    rw [Int.mul_comm (ptT m r 0).2 (ptT m r 0).1] at h2
    omega

/-- Upper-chain edge T[j] -> T[j+1] (j + 1 < m + r): every vertex of polyOf lies on or below it (orientI <= 0). -/
theorem orientI_Tj_Tsucc_le {m r j : Nat} (hm : 3 ≤ m) (hj : j + 1 < m + r)
    (f : Code m) (u : Fin (4 * m + r)) :
    orientI (ptT m r j) (ptT m r (j + 1)) (polyOf m r f u) ≤ 0 := by
  have hdx : (ptT m r (j + 1)).1 - (ptT m r j).1 = 1 := by unfold ptT; dsimp; omega
  have hdy : (ptT m r (j + 1)).2 - (ptT m r j).2 = -(polyC m r + 2 * (j : Int) + 1) := by
    unfold ptT; dsimp
    have hstep : ((m + r - (j + 1) : Nat) : Int) = ((m + r - j : Nat) : Int) - 1 := by omega
    rw [hstep, Int.mul_sub, Int.mul_one]
    have hsq : ((j : Int) + 1) * ((j : Int) + 1) = (j : Int) * (j : Int) + 2 * (j : Int) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    rw [hsq]
    omega
  unfold orientI
  rw [hdx, hdy, Int.one_mul]
  unfold polyOf
  split
  · have hCpos : 0 < polyC m r + 2 * (j : Int) + 1 := by
      unfold polyC
      have := Int.mul_pos (show 0 < polyN m r by unfold polyN; omega) (show 0 < polyN m r by unfold polyN; omega)
      rw [Int.mul_assoc]; omega
    have hYj : 0 < (ptT m r j).2 := by
      have h1 := ptT_y_pos hm (by omega)
      have h2 := Int.mul_pos (show 0 < polyN m r by unfold polyN; omega) (show 0 < polyN m r by unfold polyN; omega)
      omega
    split
    · rename_i hlt hmod
      have hi : u.val / 3 < m := by omega
      have hB := @ptB_y_lt_ptW m r hm f (u.val / 3) hi
      have hW0 := ptW_y_le_zero (2 * (u.val / 3))
      have hpx : (ptB m r f (u.val / 3)).1 < (ptT m r j).1 := by unfold ptB ptT; dsimp; omega
      have hmul := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hCpos) (show (ptB m r f (u.val / 3)).1 - (ptT m r j).1 ≤ 0 by omega)
      rw [Int.neg_mul]; omega
    · rename_i hlt hmod
      have hw : wPos m r u < 2 * m := by unfold wPos; omega
      have hpy := ptW_y_le_zero (wPos m r u)
      have hpx : (ptW (wPos m r u)).1 < (ptT m r j).1 := by unfold ptW ptT; dsimp; omega
      have hmul := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hCpos) (show (ptW (wPos m r u)).1 - (ptT m r j).1 ≤ 0 by omega)
      rw [Int.neg_mul]; omega
  · let q := tPos m r u
    have hq_lt : q < m + r := by unfold q tPos; omega
    have hpx : (ptT m r q).1 - (ptT m r j).1 = (q : Int) - (j : Int) := by unfold ptT; dsimp; omega
    have hpy : (ptT m r q).2 - (ptT m r j).2 =
               polyC m r * ((j : Int) - (q : Int)) - ((q : Int) * (q : Int) - (j : Int) * (j : Int)) := by
      unfold ptT; dsimp
      have hdiff : ((m + r - q : Nat) : Int) - ((m + r - j : Nat) : Int) = (j : Int) - (q : Int) := by omega
      rw [← hdiff, Int.mul_sub]; omega
    rw [hpx, hpy, Int.neg_mul]
    have hid : polyC m r * ((j : Int) - (q : Int)) - ((q : Int) * (q : Int) - (j : Int) * (j : Int)) +
               (polyC m r + 2 * (j : Int) + 1) * ((q : Int) - (j : Int)) =
               -(((q : Int) - (j : Int)) * ((q : Int) - (j : Int) - 1)) := by
      have h1 : polyC m r * ((j : Int) - (q : Int)) + polyC m r * ((q : Int) - (j : Int)) = 0 := by
        rw [← Int.mul_add]
        have hz : ((j : Int) - (q : Int)) + ((q : Int) - (j : Int)) = 0 := by omega
        rw [hz, Int.mul_zero]
      have h2 : (polyC m r + 2 * (j : Int) + 1) * ((q : Int) - (j : Int)) =
                polyC m r * ((q : Int) - (j : Int)) + (2 * (j : Int) + 1) * ((q : Int) - (j : Int)) := by
        rw [Int.add_assoc, Int.add_mul]
      have h3 : ((q : Int) - (j : Int)) * ((q : Int) - (j : Int) - 1) =
                (q : Int) * (q : Int) - 2 * (j : Int) * (q : Int) + (j : Int) * (j : Int) - ((q : Int) - (j : Int)) := by
        rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hcomm : (q : Int) * (j : Int) = (j : Int) * (q : Int) := Int.mul_comm _ _
        have h2j : 2 * (j : Int) * (q : Int) = (j : Int) * (q : Int) + (j : Int) * (q : Int) := by
          rw [Int.mul_assoc, Int.two_mul]
        omega
      have h4 : (2 * (j : Int) + 1) * ((q : Int) - (j : Int)) =
                2 * (j : Int) * (q : Int) - 2 * (j : Int) * (j : Int) + ((q : Int) - (j : Int)) := by
        rw [Int.add_mul, Int.one_mul, Int.mul_sub]
      have h2jj : 2 * (j : Int) * (j : Int) = (j : Int) * (j : Int) + (j : Int) * (j : Int) := by
        rw [Int.mul_assoc, Int.two_mul]
      omega
    have hnonneg : 0 ≤ ((q : Int) - (j : Int)) * ((q : Int) - (j : Int) - 1) := by
      by_cases hqj : j < q
      · exact Int.mul_nonneg (by omega) (by omega)
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    omega

/-- Strict concavity of W[k] = (k, -k^2): for any k < k' < k'', orientI W[k] W[k'] W[k''] < 0. -/
theorem orientI_W_concave (a b c : Nat) (hab : a < b) (hbc : b < c) :
    orientI (ptW a) (ptW b) (ptW c) < 0 := by
  unfold orientI ptW; dsimp
  have hid : ((b : Int) - (a : Int)) * (-((c : Int) * (c : Int)) - -((a : Int) * (a : Int))) -
             (-((b : Int) * (b : Int)) - -((a : Int) * (a : Int))) * ((c : Int) - (a : Int)) =
             -(((b : Int) - (a : Int)) * ((c : Int) - (a : Int)) * ((c : Int) - (b : Int))) := by
    have h1 : -((c : Int) * (c : Int)) - -((a : Int) * (a : Int)) =
              -(((c : Int) - (a : Int)) * ((c : Int) + (a : Int))) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (a : Int) (c : Int)]; omega
    have h2 : -((b : Int) * (b : Int)) - -((a : Int) * (a : Int)) =
              -(((b : Int) - (a : Int)) * ((b : Int) + (a : Int))) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (a : Int) (b : Int)]; omega
    rw [h1, h2, Int.mul_neg, Int.neg_mul]
    have h3 : ((b : Int) - (a : Int)) * (((c : Int) - (a : Int)) * ((c : Int) + (a : Int))) =
              ((b : Int) - (a : Int)) * ((c : Int) - (a : Int)) * ((c : Int) + (a : Int)) :=
      (Int.mul_assoc _ _ _).symm
    have h4 : ((b : Int) - (a : Int)) * ((b : Int) + (a : Int)) * ((c : Int) - (a : Int)) =
              ((b : Int) - (a : Int)) * ((c : Int) - (a : Int)) * ((b : Int) + (a : Int)) :=
      Int.mul_right_comm _ _ _
    rw [h3, h4]
    have h5 : ((b : Int) - (a : Int)) * ((c : Int) - (a : Int)) * ((c : Int) + (a : Int)) -
              ((b : Int) - (a : Int)) * ((c : Int) - (a : Int)) * ((b : Int) + (a : Int)) =
              ((b : Int) - (a : Int)) * ((c : Int) - (a : Int)) * ((c : Int) - (b : Int)) := by
      rw [← Int.mul_sub]; congr 1; omega
    omega
  rw [hid]
  have hp := Int.mul_pos (Int.mul_pos (show 0 < (b : Int) - (a : Int) by omega)
                                      (show 0 < (c : Int) - (a : Int) by omega))
                         (show 0 < (c : Int) - (b : Int) by omega)
  omega

/-- Every W[k] (k < 2m-1) and T[j] (j < m+r-1) lies strictly ABOVE the lower-right edge W[2m-1] -> T[M-1]. -/
theorem orientI_Wlast_Tlast_W_pos {m r k : Nat} (hm : 3 ≤ m) (hk : k < 2 * m - 1) :
    0 < orientI (ptW (2 * m - 1)) (ptT m r (m + r - 1)) (ptW k) := by
  unfold orientI ptW ptT; dsimp
  have hdx1 : 0 < 2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int) - ((2 * m - 1 : Nat) : Int) := by omega
  have hdy2 : 0 < -((k : Int) * (k : Int)) - -(((2 * m - 1 : Nat) : Int) * ((2 * m - 1 : Nat) : Int)) := by
    have := sq_lt_sq_of_lt (show (0 : Int) ≤ (k : Int) by omega) (show (k : Int) < ((2 * m - 1 : Nat) : Int) by omega)
    omega
  have hdy1 : 0 < (ptT m r (m + r - 1)).2 - (ptW (2 * m - 1)).2 := by
    have h1 := ptT_y_pos hm (show m + r - 1 < m + r by omega)
    have h2 := ptW_y_le_zero (2 * m - 1)
    have h3 := Int.mul_pos (show 0 < polyN m r by unfold polyN; omega) (show 0 < polyN m r by unfold polyN; omega)
    omega
  have hdx2 : (k : Int) - ((2 * m - 1 : Nat) : Int) < 0 := by omega
  unfold ptT ptW at hdy1; dsimp at hdy1
  have hA := Int.mul_pos hdx1 hdy2
  have hB := Int.mul_neg_of_pos_of_neg hdy1 hdx2
  omega

theorem orientI_Wlast_Tlast_T_pos {m r j : Nat} (hm : 3 ≤ m) (hj : j + 1 < m + r) :
    0 < orientI (ptW (2 * m - 1)) (ptT m r (m + r - 1)) (ptT m r j) := by
  -- Use orientI a b c = orientI a b (b + (c - b)) = (b.1 - a.1)*(c.2 - b.2) - (b.2 - a.2)*(c.1 - b.1) > 0
  -- since b.1 - a.1 > 0, c.2 - b.2 > 0, b.2 - a.2 > 0, c.1 - b.1 < 0!
  have hid : ∀ a b c : Pt, orientI a b c = (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) := by
    intro a b c; unfold orientI
    have h1 : c.2 - a.2 = (c.2 - b.2) + (b.2 - a.2) := by omega
    have h2 : c.1 - a.1 = (c.1 - b.1) + (b.1 - a.1) := by omega
    rw [h1, h2, Int.mul_add, Int.mul_add, Int.mul_comm (b.2 - a.2) (b.1 - a.1)]; omega
  rw [hid]
  have hdx1 : 0 < (ptT m r (m + r - 1)).1 - (ptW (2 * m - 1)).1 := by unfold ptT ptW; dsimp; omega
  have hdy1 : 0 < (ptT m r (m + r - 1)).2 - (ptW (2 * m - 1)).2 := by
    have h1 := ptT_y_pos hm (show m + r - 1 < m + r by omega)
    have h2 := ptW_y_le_zero (2 * m - 1)
    have h3 := Int.mul_pos (show 0 < polyN m r by unfold polyN; omega) (show 0 < polyN m r by unfold polyN; omega)
    omega
  have hdx2 : (ptT m r j).1 - (ptT m r (m + r - 1)).1 < 0 := by unfold ptT; dsimp; omega
  have hdy2 : 0 < (ptT m r j).2 - (ptT m r (m + r - 1)).2 := by
    unfold ptT polyC; dsimp
    have hstep : (1 : Int) + 1 ≤ ((m + r - j : Nat) : Int) := by omega
    have hlast : ((m + r - (m + r - 1) : Nat) : Int) = 1 := by omega
    rw [hlast, Int.mul_one]
    have hCpos : 0 < 2 * polyN m r * polyN m r := by
      rw [Int.mul_assoc]; exact Int.mul_pos (by omega) (Int.mul_pos (by unfold polyN; omega) (by unfold polyN; omega))
    have h1 := Int.mul_le_mul_of_nonneg_left hstep (Int.le_of_lt hCpos)
    rw [Int.mul_add, Int.mul_one] at h1
    have hsq := sq_lt_sq_of_lt (show (0 : Int) ≤ (j : Int) by omega) (show (j : Int) < ((m + r - 1 : Nat) : Int) by omega)
    omega
  have hA := Int.mul_pos hdx1 hdy2
  have hB := Int.mul_neg_of_pos_of_neg hdy1 hdx2
  omega

/-- Every W[k] (k < 2m) and T[j] (j < m+r) lies strictly ABOVE W[q] -> W[q+1] (except endpoints),
    specifically: for T[j], orientI W[q] W[q+1] T[j] > 0! -/
theorem orientI_Wstep_T_pos {m r q j : Nat} (hm : 3 ≤ m) (_hq : q + 1 < 2 * m) (hj : j < m + r) :
    0 < orientI (ptW q) (ptW (q + 1)) (ptT m r j) := by
  unfold orientI ptW; dsimp
  have hdx : ((q : Int) + 1) - (q : Int) = 1 := by omega
  have hdy : -(((q : Int) + 1) * ((q : Int) + 1)) - -((q : Int) * (q : Int)) = -(2 * (q : Int) + 1) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  rw [hdx, hdy, Int.one_mul, Int.neg_mul]
  have hYj : 0 < (ptT m r j).2 := by
    have h1 := ptT_y_pos hm hj
    have h2 := Int.mul_pos (show 0 < polyN m r by unfold polyN; omega) (show 0 < polyN m r by unfold polyN; omega)
    omega
  have hWq : (ptW q).2 ≤ 0 := ptW_y_le_zero q
  unfold ptW at hWq; dsimp at hWq
  have hdx2 : 0 < (ptT m r j).1 - (q : Int) := by unfold ptT; dsimp; omega
  have hpos := Int.mul_pos (show 0 < 2 * (q : Int) + 1 by omega) hdx2
  omega

/-! ### Simplicity of `polyOf m r f` -/

theorem int_eq_zero_of_mul_right {x y : Int} (hy : y ≠ 0) (h : x * y = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with hx | hy0
  · exact hx
  · exact absurd hy0 hy

theorem int_eq_zero_of_mul_left {x y : Int} (hx : x ≠ 0) (h : x * y = 0) : y = 0 := by
  rcases Int.mul_eq_zero.mp h with hx0 | hy
  · exact absurd hx0 hx
  · exact hy

/-- If p lies on segment [a, b] with a.1 != b.1 and p.1 = a.1, then p = a (and similarly for b). -/
theorem onSeg_eq_left_of_x {a b : Pt} {p : QPt} (hne : a.1 ≠ b.1)
    (hon : OnSeg (toQ a) (toQ b) p) (hx : qEq p.1 (qOfInt a.1)) : ptEq p (toQ a) := by
  refine ⟨hx, ?_⟩
  have hor := (qEq_orientQ_zero_iff a b p).mp hon.1
  have hx' := (qEq_toQ_iff p.1 a.1).mp hx
  unfold orientQNum at hor
  rw [hx', Int.sub_self, Int.mul_zero, Int.zero_mul, Int.sub_zero] at hor
  have h1 : (b.1 - a.1) * (p.2.num - a.2 * p.2.den) = 0 :=
    int_eq_zero_of_mul_right (Int.ne_of_gt p.1.hden) hor
  have h2 : p.2.num - a.2 * p.2.den = 0 :=
    int_eq_zero_of_mul_left (by omega) h1
  exact (qEq_toQ_iff p.2 a.2).mpr (by omega)

theorem onSeg_eq_right_of_x {a b : Pt} {p : QPt} (hne : a.1 ≠ b.1)
    (hon : OnSeg (toQ a) (toQ b) p) (hx : qEq p.1 (qOfInt b.1)) : ptEq p (toQ b) := by
  refine ⟨hx, ?_⟩
  have hor := (qEq_orientQ_zero_iff a b p).mp hon.1
  have hx' := (qEq_toQ_iff p.1 b.1).mp hx
  unfold orientQNum at hor
  rw [hx'] at hor
  have hsub : b.1 * p.1.den - a.1 * p.1.den = (b.1 - a.1) * p.1.den := (Int.sub_mul b.1 a.1 p.1.den).symm
  rw [hsub] at hor
  have hfac : (b.1 - a.1) * (p.2.num - a.2 * p.2.den) * p.1.den -
              (b.2 - a.2) * ((b.1 - a.1) * p.1.den) * p.2.den =
              ((b.1 - a.1) * p.1.den) * (p.2.num - b.2 * p.2.den) := by
    have hL : (b.1 - a.1) * (p.2.num - a.2 * p.2.den) * p.1.den =
              ((b.1 - a.1) * p.1.den) * (p.2.num - a.2 * p.2.den) := Int.mul_right_comm _ _ _
    have hR : (b.2 - a.2) * ((b.1 - a.1) * p.1.den) * p.2.den =
              ((b.1 - a.1) * p.1.den) * ((b.2 - a.2) * p.2.den) := by
      rw [Int.mul_comm (b.2 - a.2) ((b.1 - a.1) * p.1.den), Int.mul_assoc]
    rw [hL, hR, ← Int.mul_sub]
    congr 1
    rw [Int.sub_mul]; omega
  rw [hfac] at hor
  have hnz : (b.1 - a.1) * p.1.den ≠ 0 :=
    Int.mul_ne_zero (by omega) (Int.ne_of_gt p.1.hden)
  have h2 : p.2.num - b.2 * p.2.den = 0 := int_eq_zero_of_mul_left hnz hor
  exact (qEq_toQ_iff p.2 b.2).mpr (by omega)

/-- If two segments [a, b] and [b, c] are non-collinear (orientI a b c != 0), their only common point is b. -/
theorem onSeg_noncollinear_shared {a b c : Pt} {p : QPt} (hnc : orientI a b c ≠ 0)
    (h1 : OnSeg (toQ a) (toQ b) p) (h2 : OnSeg (toQ b) (toQ c) p) : ptEq p (toQ b) := by
  have hor1 := (qEq_orientQ_zero_iff a b p).mp h1.1
  have hor2 := (qEq_orientQ_zero_iff b c p).mp h2.1
  unfold orientQNum at hor1 hor2
  let X := (p.1.num - b.1 * p.1.den) * p.2.den
  let Y := (p.2.num - b.2 * p.2.den) * p.1.den
  have heq1 : (b.1 - a.1) * Y = (b.2 - a.2) * X := by
    have hpy : (p.2.num - a.2 * p.2.den) = (p.2.num - b.2 * p.2.den) + (b.2 - a.2) * p.2.den := by
      rw [Int.sub_mul]; omega
    have hpx : (p.1.num - a.1 * p.1.den) = (p.1.num - b.1 * p.1.den) + (b.1 - a.1) * p.1.den := by
      rw [Int.sub_mul]; omega
    rw [hpy, hpx] at hor1
    rw [Int.mul_add, Int.add_mul, Int.mul_add, Int.add_mul] at hor1
    have hcancel : (b.1 - a.1) * ((b.2 - a.2) * p.2.den) * p.1.den =
                   (b.2 - a.2) * ((b.1 - a.1) * p.1.den) * p.2.den := by
      calc (b.1 - a.1) * ((b.2 - a.2) * p.2.den) * p.1.den
          = ((b.1 - a.1) * (b.2 - a.2)) * (p.2.den * p.1.den) := by
              rw [← Int.mul_assoc (b.1 - a.1) (b.2 - a.2) p.2.den, Int.mul_assoc]
        _ = ((b.2 - a.2) * (b.1 - a.1)) * (p.1.den * p.2.den) := by
              rw [Int.mul_comm (b.1 - a.1) (b.2 - a.2), Int.mul_comm p.2.den p.1.den]
        _ = (b.2 - a.2) * ((b.1 - a.1) * p.1.den) * p.2.den := by
              rw [← Int.mul_assoc, Int.mul_assoc (b.2 - a.2) (b.1 - a.1) p.1.den]
    dsimp [X, Y]
    rw [← Int.mul_assoc, ← Int.mul_assoc]
    omega
  have heq2 : (c.1 - b.1) * Y = (c.2 - b.2) * X := by
    dsimp [X, Y]
    rw [← Int.mul_assoc, ← Int.mul_assoc]
    omega
  have hdet : orientI a b c = (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) := by
    unfold orientI
    have h1' : c.2 - a.2 = (c.2 - b.2) + (b.2 - a.2) := by omega
    have h2' : c.1 - a.1 = (c.1 - b.1) + (b.1 - a.1) := by omega
    rw [h1', h2', Int.mul_add, Int.mul_add, Int.mul_comm (b.2 - a.2) (b.1 - a.1)]; omega
  have hX0 : orientI a b c * X = 0 := by
    rw [hdet, Int.sub_mul, Int.mul_assoc, Int.mul_assoc, ← heq2]
    have hcomm : (b.1 - a.1) * ((c.1 - b.1) * Y) = (c.1 - b.1) * ((b.1 - a.1) * Y) := by
      rw [Int.mul_left_comm]
    rw [hcomm, heq1, ← Int.mul_assoc, Int.mul_comm (c.1 - b.1) (b.2 - a.2), Int.mul_assoc]
    omega
  have hY0 : orientI a b c * Y = 0 := by
    rw [hdet, Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
    have h1' : (b.1 - a.1) * ((c.2 - b.2) * Y) = (c.2 - b.2) * ((b.1 - a.1) * Y) := Int.mul_left_comm _ _ _
    have h2' : (b.2 - a.2) * ((c.1 - b.1) * Y) = (b.2 - a.2) * ((c.2 - b.2) * X) := by rw [heq2]
    rw [h1', heq1, h2', Int.mul_left_comm (c.2 - b.2) (b.2 - a.2) X]
    omega
  have hXz : X = 0 := int_eq_zero_of_mul_left hnc hX0
  have hYz : Y = 0 := int_eq_zero_of_mul_left hnc hY0
  have hx : p.1.num - b.1 * p.1.den = 0 := int_eq_zero_of_mul_right (Int.ne_of_gt p.2.hden) hXz
  have hy : p.2.num - b.2 * p.2.den = 0 := int_eq_zero_of_mul_right (Int.ne_of_gt p.1.hden) hYz
  exact ⟨(qEq_toQ_iff p.1 b.1).mpr (by omega), (qEq_toQ_iff p.2 b.2).mpr (by omega)⟩

/-- Sign of orientQNum is invariant under ptEq. -/
theorem orientQNum_pos_of_ptEq {c d : Pt} {p q : QPt} (heq : ptEq p q) (hp : 0 < orientQNum c d q) :
    0 < orientQNum c d p := by
  have h1 : orientQNum c d p * (q.1.den * q.2.den) = orientQNum c d q * (p.1.den * p.2.den) := by
    unfold orientQNum
    have hx : p.1.num * q.1.den = q.1.num * p.1.den := heq.1
    have hy : p.2.num * q.2.den = q.2.num * p.2.den := heq.2
    have hpy : (p.2.num - c.2 * p.2.den) * q.2.den = (q.2.num - c.2 * q.2.den) * p.2.den := by
      rw [Int.sub_mul, Int.sub_mul, hy]; have : c.2 * p.2.den * q.2.den = c.2 * q.2.den * p.2.den := by ac_rfl
      omega
    have hpx : (p.1.num - c.1 * p.1.den) * q.1.den = (q.1.num - c.1 * q.1.den) * p.1.den := by
      rw [Int.sub_mul, Int.sub_mul, hx]; have : c.1 * p.1.den * q.1.den = c.1 * q.1.den * p.1.den := by ac_rfl
      omega
    have hA : (d.1 - c.1) * (p.2.num - c.2 * p.2.den) * p.1.den * (q.1.den * q.2.den) =
              (d.1 - c.1) * (q.2.num - c.2 * q.2.den) * q.1.den * (p.1.den * p.2.den) := by
      calc (d.1 - c.1) * (p.2.num - c.2 * p.2.den) * p.1.den * (q.1.den * q.2.den)
          = (d.1 - c.1) * ((p.2.num - c.2 * p.2.den) * q.2.den) * (p.1.den * q.1.den) := by ac_rfl
        _ = (d.1 - c.1) * ((q.2.num - c.2 * q.2.den) * p.2.den) * (p.1.den * q.1.den) := by rw [hpy]
        _ = (d.1 - c.1) * (q.2.num - c.2 * q.2.den) * q.1.den * (p.1.den * p.2.den) := by ac_rfl
    have hB : (d.2 - c.2) * (p.1.num - c.1 * p.1.den) * p.2.den * (q.1.den * q.2.den) =
              (d.2 - c.2) * (q.1.num - c.1 * q.1.den) * q.2.den * (p.1.den * p.2.den) := by
      calc (d.2 - c.2) * (p.1.num - c.1 * p.1.den) * p.2.den * (q.1.den * q.2.den)
          = (d.2 - c.2) * ((p.1.num - c.1 * p.1.den) * q.1.den) * (p.2.den * q.2.den) := by ac_rfl
        _ = (d.2 - c.2) * ((q.1.num - c.1 * q.1.den) * p.1.den) * (p.2.den * q.2.den) := by rw [hpx]
        _ = (d.2 - c.2) * (q.1.num - c.1 * q.1.den) * q.2.den * (p.1.den * p.2.den) := by ac_rfl
    rw [Int.sub_mul _ _ (q.1.den * q.2.den), Int.sub_mul _ _ (p.1.den * p.2.den), hA, hB]
  have hR : 0 < orientQNum c d q * (p.1.den * p.2.den) :=
    Int.mul_pos hp (Int.mul_pos p.1.hden p.2.hden)
  rw [← h1] at hR
  by_cases hle : orientQNum c d p ≤ 0
  · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt (Int.mul_pos q.1.hden q.2.hden))
    omega
  · omega

/-- Every point on a non-vertical segment [a, b] with a.1 != b.1 is lerpQ a b t for some 0 <= t <= 1. -/
theorem onSeg_exists_lerp_of_x_ne {a b : Pt} {p : QPt} (hax : a.1 ≠ b.1)
    (hon : OnSeg (toQ a) (toQ b) p) :
    ∃ t : RatQ, qLe q0 t ∧ qLe t q1 ∧ ptEq p (lerpQ (toQ a) (toQ b) t) := by
  by_cases hlt : a.1 < b.1
  · have hmin : qMin (qOfInt a.1) (qOfInt b.1) = qOfInt a.1 := by unfold qMin qLe qOfInt; simp; omega
    have hmax : qMax (qOfInt a.1) (qOfInt b.1) = qOfInt b.1 := by unfold qMax qLe qOfInt; simp; omega
    have hlo := (qLe_toQ_iff a.1 p.1).mp (hmin ▸ hon.2.1)
    have hhi := (qLe_of_toQ_iff p.1 b.1).mp (hmax ▸ hon.2.2.1)
    let t : RatQ := ⟨p.1.num - a.1 * p.1.den, (b.1 - a.1) * p.1.den, Int.mul_pos (by omega) p.1.hden⟩
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · unfold qLe q0 t; dsimp; omega
    · unfold qLe q1 t; dsimp; have : (b.1 - a.1) * p.1.den = b.1 * p.1.den - a.1 * p.1.den := Int.sub_mul _ _ _; omega
    · unfold qEq lerpQ toQ qOfInt qAdd qSub qMul q1 t; dsimp
      simp only [Int.one_mul, Int.mul_one]
      have hdiff : (b.1 - a.1) * p.1.den - (p.1.num - a.1 * p.1.den) = b.1 * p.1.den - p.1.num := by
        rw [Int.sub_mul]; omega
      rw [hdiff]
      have hsum : (b.1 * p.1.den - p.1.num) * a.1 + (p.1.num - a.1 * p.1.den) * b.1 = (b.1 - a.1) * p.1.num := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_comm p.1.num a.1, Int.mul_comm p.1.num b.1]
        have hba : b.1 * p.1.den * a.1 = a.1 * p.1.den * b.1 := by ac_rfl
        have hsub : b.1 * p.1.num - a.1 * p.1.num = (b.1 - a.1) * p.1.num := (Int.sub_mul _ _ _).symm
        omega
      rw [← Int.add_mul, hsum]; ac_rfl
    · have hor := (qEq_orientQ_zero_iff a b p).mp hon.1
      unfold orientQNum at hor
      unfold qEq lerpQ toQ qOfInt qAdd qSub qMul q1 t; dsimp
      simp only [Int.one_mul, Int.mul_one]
      have hdiff : (b.1 - a.1) * p.1.den - (p.1.num - a.1 * p.1.den) = b.1 * p.1.den - p.1.num := by
        rw [Int.sub_mul]; omega
      rw [hdiff, ← Int.add_mul]
      have hsum : ((b.1 * p.1.den - p.1.num) * a.2 + (p.1.num - a.1 * p.1.den) * b.2) * p.2.den =
                  (b.1 - a.1) * p.1.den * p.2.num := by
        have hba : (b.1 * p.1.den - p.1.num) * a.2 + (p.1.num - a.1 * p.1.den) * b.2 =
                   (b.1 - a.1) * p.1.den * a.2 + (b.2 - a.2) * (p.1.num - a.1 * p.1.den) := by
          have hC : (b.1 * p.1.den - p.1.num) + (p.1.num - a.1 * p.1.den) = (b.1 - a.1) * p.1.den := by
            rw [Int.sub_mul]; omega
          have h1 : (b.1 * p.1.den - p.1.num) * a.2 + (p.1.num - a.1 * p.1.den) * a.2 = (b.1 - a.1) * p.1.den * a.2 := by
            rw [← Int.add_mul, hC]
          have h2 : (p.1.num - a.1 * p.1.den) * b.2 - (p.1.num - a.1 * p.1.den) * a.2 =
                    (b.2 - a.2) * (p.1.num - a.1 * p.1.den) := by
            rw [← Int.mul_sub, Int.mul_comm]
          omega
        rw [hba, Int.add_mul]
        have hor' : (b.2 - a.2) * (p.1.num - a.1 * p.1.den) * p.2.den =
                    (b.1 - a.1) * (p.2.num - a.2 * p.2.den) * p.1.den := by omega
        rw [hor', Int.mul_sub (b.1 - a.1)]
        have h3 : ((b.1 - a.1) * p.2.num - (b.1 - a.1) * (a.2 * p.2.den)) * p.1.den =
                  (b.1 - a.1) * p.2.num * p.1.den - (b.1 - a.1) * (a.2 * p.2.den) * p.1.den := Int.sub_mul _ _ _
        have h1 : (b.1 - a.1) * p.1.den * a.2 * p.2.den = (b.1 - a.1) * (a.2 * p.2.den) * p.1.den := by ac_rfl
        have h2 : (b.1 - a.1) * p.2.num * p.1.den = (b.1 - a.1) * p.1.den * p.2.num := by ac_rfl
        omega
      calc p.2.num * ((b.1 - a.1) * p.1.den * ((b.1 - a.1) * p.1.den))
          = ((b.1 - a.1) * p.1.den * p.2.num) * ((b.1 - a.1) * p.1.den) := by ac_rfl
        _ = (((b.1 * p.1.den - p.1.num) * a.2 + (p.1.num - a.1 * p.1.den) * b.2) * p.2.den) * ((b.1 - a.1) * p.1.den) := by
              rw [hsum]
        _ = ((b.1 * p.1.den - p.1.num) * a.2 + (p.1.num - a.1 * p.1.den) * b.2) * ((b.1 - a.1) * p.1.den) * p.2.den := by ac_rfl
  · have hgt : b.1 < a.1 := by omega
    have hmin : qMin (qOfInt a.1) (qOfInt b.1) = qOfInt b.1 := by unfold qMin qLe qOfInt; simp; omega
    have hmax : qMax (qOfInt a.1) (qOfInt b.1) = qOfInt a.1 := by unfold qMax qLe qOfInt; simp; omega
    have hlo := (qLe_toQ_iff b.1 p.1).mp (hmin ▸ hon.2.1)
    have hhi := (qLe_of_toQ_iff p.1 a.1).mp (hmax ▸ hon.2.2.1)
    let t : RatQ := ⟨a.1 * p.1.den - p.1.num, (a.1 - b.1) * p.1.den, Int.mul_pos (by omega) p.1.hden⟩
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · unfold qLe q0 t; dsimp; omega
    · unfold qLe q1 t; dsimp; have : (a.1 - b.1) * p.1.den = a.1 * p.1.den - b.1 * p.1.den := Int.sub_mul _ _ _; omega
    · unfold qEq lerpQ toQ qOfInt qAdd qSub qMul q1 t; dsimp
      simp only [Int.one_mul, Int.mul_one]
      have hdiff : (a.1 - b.1) * p.1.den - (a.1 * p.1.den - p.1.num) = p.1.num - b.1 * p.1.den := by
        rw [Int.sub_mul]; omega
      rw [hdiff]
      have hsum : (p.1.num - b.1 * p.1.den) * a.1 + (a.1 * p.1.den - p.1.num) * b.1 = (a.1 - b.1) * p.1.num := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_comm p.1.num a.1, Int.mul_comm p.1.num b.1]
        have hab : b.1 * p.1.den * a.1 = a.1 * p.1.den * b.1 := by ac_rfl
        have hsub : a.1 * p.1.num - b.1 * p.1.num = (a.1 - b.1) * p.1.num := (Int.sub_mul _ _ _).symm
        omega
      rw [← Int.add_mul, hsum]; ac_rfl
    · have hor := (qEq_orientQ_zero_iff a b p).mp hon.1
      unfold orientQNum at hor
      unfold qEq lerpQ toQ qOfInt qAdd qSub qMul q1 t; dsimp
      simp only [Int.one_mul, Int.mul_one]
      have hdiff : (a.1 - b.1) * p.1.den - (a.1 * p.1.den - p.1.num) = p.1.num - b.1 * p.1.den := by
        rw [Int.sub_mul]; omega
      rw [hdiff, ← Int.add_mul]
      have hsum : ((p.1.num - b.1 * p.1.den) * a.2 + (a.1 * p.1.den - p.1.num) * b.2) * p.2.den =
                  (a.1 - b.1) * p.1.den * p.2.num := by
        have hba : (p.1.num - b.1 * p.1.den) * a.2 + (a.1 * p.1.den - p.1.num) * b.2 =
                   (a.1 - b.1) * p.1.den * a.2 + (b.2 - a.2) * (a.1 * p.1.den - p.1.num) := by
          have hC : (p.1.num - b.1 * p.1.den) + (a.1 * p.1.den - p.1.num) = (a.1 - b.1) * p.1.den := by
            rw [Int.sub_mul]; omega
          have h1 : (p.1.num - b.1 * p.1.den) * a.2 + (a.1 * p.1.den - p.1.num) * a.2 = (a.1 - b.1) * p.1.den * a.2 := by
            rw [← Int.add_mul, hC]
          have h2 : (a.1 * p.1.den - p.1.num) * b.2 - (a.1 * p.1.den - p.1.num) * a.2 =
                    (b.2 - a.2) * (a.1 * p.1.den - p.1.num) := by
            rw [← Int.mul_sub, Int.mul_comm]
          omega
        rw [hba, Int.add_mul]
        have hor' : (b.2 - a.2) * (a.1 * p.1.den - p.1.num) * p.2.den =
                    (a.1 - b.1) * (p.2.num - a.2 * p.2.den) * p.1.den := by
          have h1 : a.1 * p.1.den - p.1.num = -(p.1.num - a.1 * p.1.den) := by omega
          have h2 : a.1 - b.1 = -(b.1 - a.1) := by omega
          rw [h1, h2, Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.neg_mul]; omega
        rw [hor', Int.mul_sub (a.1 - b.1)]
        have h3 : ((a.1 - b.1) * p.2.num - (a.1 - b.1) * (a.2 * p.2.den)) * p.1.den =
                  (a.1 - b.1) * p.2.num * p.1.den - (a.1 - b.1) * (a.2 * p.2.den) * p.1.den := Int.sub_mul _ _ _
        have h1 : (a.1 - b.1) * p.1.den * a.2 * p.2.den = (a.1 - b.1) * (a.2 * p.2.den) * p.1.den := by ac_rfl
        have h2 : (a.1 - b.1) * p.2.num * p.1.den = (a.1 - b.1) * p.1.den * p.2.num := by ac_rfl
        omega
      calc p.2.num * ((a.1 - b.1) * p.1.den * ((a.1 - b.1) * p.1.den))
          = ((a.1 - b.1) * p.1.den * p.2.num) * ((a.1 - b.1) * p.1.den) := by ac_rfl
        _ = (((p.1.num - b.1 * p.1.den) * a.2 + (a.1 * p.1.den - p.1.num) * b.2) * p.2.den) * ((a.1 - b.1) * p.1.den) := by
              rw [hsum]
        _ = ((p.1.num - b.1 * p.1.den) * a.2 + (a.1 * p.1.den - p.1.num) * b.2) * ((a.1 - b.1) * p.1.den) * p.2.den := by ac_rfl

/-- If p is on non-vertical segment [a, b] and orientI c d a > 0, orientI c d b > 0, then orientQNum c d p > 0! -/
theorem orientQNum_pos_onSeg_nonvert {a b c d : Pt} {p : QPt} (hax : a.1 ≠ b.1)
    (hon : OnSeg (toQ a) (toQ b) p)
    (ha : 0 < orientI c d a) (hb : 0 < orientI c d b) :
    0 < orientQNum c d p := by
  obtain ⟨t, ht0, ht1, hpt⟩ := onSeg_exists_lerp_of_x_ne hax hon
  apply orientQNum_pos_of_ptEq hpt
  rw [orientQNum_lerp_pos_iff]
  unfold qLe q0 at ht0; unfold qLe q1 at ht1; dsimp at ht0 ht1
  have htn : 0 ≤ t.num := by omega
  have htd : 0 ≤ t.den - t.num := by omega
  have h1 := Int.mul_nonneg htd (Int.le_of_lt ha)
  have h2 := Int.mul_nonneg htn (Int.le_of_lt hb)
  by_cases h0 : t.num = 0
  · have hpos : 0 < t.den - t.num := by have := t.hden; omega
    have := Int.mul_pos hpos ha; omega
  · have := Int.mul_pos (show 0 < t.num by omega) hb; omega

/-! ### Edge Classification and Simplicity Proof `polyOf_isSimple` -/

theorem nextIdx_eq_succ {n : Nat} (e : Fin n) (hlt : e.val + 1 < n) :
    nextIdx e = ⟨e.val + 1, hlt⟩ := by
  ext; unfold nextIdx; dsimp; exact Nat.mod_eq_of_lt hlt

theorem nextIdx_eq_zero {n : Nat} (e : Fin n) (heq : e.val + 1 = n) :
    nextIdx e = ⟨0, by omega⟩ := by
  ext; unfold nextIdx; dsimp; rw [heq, Nat.mod_self]

theorem polyOf_edge_0 (m r : Nat) (f : Code m) (e : Fin (4 * m + r))
    (h1 : e.val < 3 * m) (h2 : e.val % 3 = 0) :
    polyOf m r f e = ptW (2 * (e.val / 3)) ∧
    polyOf m r f (nextIdx e) = ptB m r f (e.val / 3) := by
  constructor
  · unfold polyOf wPos; simp [h1, h2]
  · rw [nextIdx_eq_succ e (by omega)]
    unfold polyOf; dsimp
    have h1' : e.val + 1 < 3 * m := by omega
    have h2' : (e.val + 1) % 3 = 1 := by omega
    simp [h1', h2']; congr 1; omega

theorem polyOf_edge_1 (m r : Nat) (f : Code m) (e : Fin (4 * m + r))
    (h1 : e.val < 3 * m) (h2 : e.val % 3 = 1) :
    polyOf m r f e = ptB m r f (e.val / 3) ∧
    polyOf m r f (nextIdx e) = ptW (2 * (e.val / 3) + 1) := by
  constructor
  · unfold polyOf; simp [h1, h2]
  · rw [nextIdx_eq_succ e (by omega)]
    unfold polyOf wPos; dsimp
    have h1' : e.val + 1 < 3 * m := by omega
    have h2' : (e.val + 1) % 3 ≠ 1 := by omega
    simp [h1', h2']; congr 1; omega

theorem polyOf_edge_2 (m r : Nat) (f : Code m) (e : Fin (4 * m + r))
    (h1 : e.val + 1 < 3 * m) (h2 : e.val % 3 = 2) :
    polyOf m r f e = ptW (2 * (e.val / 3) + 1) ∧
    polyOf m r f (nextIdx e) = ptW (2 * (e.val / 3) + 2) := by
  constructor
  · unfold polyOf wPos; have hlt : e.val < 3 * m := by omega
    have hne : e.val % 3 ≠ 1 := by omega
    simp [hlt, hne]; congr 1; omega
  · rw [nextIdx_eq_succ e (by omega)]
    unfold polyOf wPos; dsimp
    have h2' : (e.val + 1) % 3 ≠ 1 := by omega
    simp [h1, h2']; congr 1; omega

theorem polyOf_edge_3 (m r : Nat) (_hm : 3 ≤ m) (f : Code m) (e : Fin (4 * m + r))
    (h1 : e.val + 1 = 3 * m) :
    polyOf m r f e = ptW (2 * m - 1) ∧
    polyOf m r f (nextIdx e) = ptT m r (m + r - 1) := by
  constructor
  · unfold polyOf wPos
    have hlt : e.val < 3 * m := by omega
    have hne : e.val % 3 ≠ 1 := by omega
    simp [hlt, hne]; congr 1; omega
  · rw [nextIdx_eq_succ e (by omega)]
    unfold polyOf tPos; dsimp
    have hge : ¬ (e.val + 1 < 3 * m) := by omega
    simp [hge]; congr 1; omega

theorem polyOf_edge_4 (m r : Nat) (f : Code m) (e : Fin (4 * m + r))
    (h1 : 3 * m ≤ e.val) (h2 : e.val + 1 < 4 * m + r) :
    polyOf m r f e = ptT m r (tPos m r e) ∧
    polyOf m r f (nextIdx e) = ptT m r (tPos m r e - 1) := by
  constructor
  · unfold polyOf
    have hge : ¬ (e.val < 3 * m) := by omega
    simp [hge]
  · rw [nextIdx_eq_succ e h2]
    unfold polyOf tPos; dsimp
    have hge : ¬ (e.val + 1 < 3 * m) := by omega
    simp [hge]
    congr 1

theorem polyOf_edge_5 (m r : Nat) (_hm : 3 ≤ m) (f : Code m) (e : Fin (4 * m + r))
    (h1 : e.val + 1 = 4 * m + r) :
    polyOf m r f e = ptT m r 0 ∧
    polyOf m r f (nextIdx e) = ptW 0 := by
  constructor
  · unfold polyOf tPos
    have hge : ¬ (e.val < 3 * m) := by omega
    simp [hge]
    congr 1; omega
  · rw [nextIdx_eq_zero e h1]
    unfold polyOf wPos; dsimp
    have hlt : 0 < 3 * m := by omega
    simp [hlt]

theorem polyOf_injective {m r : Nat} (hm : 3 ≤ m) (f : Code m) :
    ∀ u v : Fin (4 * m + r), u ≠ v → polyOf m r f u ≠ polyOf m r f v := by
  intro u v hne heq
  apply hne
  unfold polyOf at heq
  by_cases hu : u.val < 3 * m <;> by_cases hv : v.val < 3 * m
  · simp [hu, hv] at heq
    by_cases hum : u.val % 3 = 1 <;> by_cases hvm : v.val % 3 = 1
    · simp [hum, hvm] at heq
      have hx := congrArg Prod.fst heq; unfold ptB at hx; dsimp at hx
      ext; omega
    · simp [hum, hvm] at heq
      have hx := congrArg Prod.fst heq
      unfold ptB ptW wPos at hx; dsimp at hx
      have hi : u.val / 3 < m := by omega
      have hlt := (@ptB_y_lt_ptW m r hm f (u.val / 3) hi).1
      have hlt2 := (@ptB_y_lt_ptW m r hm f (u.val / 3) hi).2
      have hw : wPos m r v = 2 * (u.val / 3) := by unfold wPos; omega
      rw [hw] at heq
      have hy := congrArg Prod.snd heq
      omega
    · simp [hum, hvm] at heq
      have hx := congrArg Prod.fst heq
      unfold ptB ptW wPos at hx; dsimp at hx
      have hi : v.val / 3 < m := by omega
      have hlt := (@ptB_y_lt_ptW m r hm f (v.val / 3) hi).1
      have hlt2 := (@ptB_y_lt_ptW m r hm f (v.val / 3) hi).2
      have hw : wPos m r u = 2 * (v.val / 3) := by unfold wPos; omega
      rw [hw] at heq
      have hy := congrArg Prod.snd heq
      omega
    · simp [hum, hvm] at heq
      have hx := congrArg Prod.fst heq; unfold ptW wPos at hx; dsimp at hx
      ext; omega
  · simp [hu, hv] at heq
    have hx := congrArg Prod.fst heq
    by_cases hum : u.val % 3 = 1
    · simp [hum] at hx; unfold ptB ptT tPos at hx; dsimp at hx; omega
    · simp [hum] at hx; unfold ptW ptT wPos tPos at hx; dsimp at hx; omega
  · simp [hu, hv] at heq
    have hx := congrArg Prod.fst heq
    by_cases hvm : v.val % 3 = 1
    · simp [hvm] at hx; unfold ptB ptT tPos at hx; dsimp at hx; omega
    · simp [hvm] at hx; unfold ptW ptT wPos tPos at hx; dsimp at hx; omega
  · simp [hu, hv] at heq
    have hx := congrArg Prod.fst heq; unfold ptT tPos at hx; dsimp at hx
    ext; omega

theorem sumFin_congr {n m : Nat} (h : n = m) (f : Fin n → Int) (g : Fin m → Int)
    (hfg : ∀ (i : Nat) (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) :
    sumFin f = sumFin g := by
  subst h
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumFin
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i hi => hfg i (Nat.lt_succ_of_lt hi)),
        hfg k (Nat.lt_succ_self k)]

/-- Helper: splitting sumFin on A + B. -/
theorem sumFin_add (A B : Nat) (g : Fin (A + B) → Int) :
    sumFin g =
      sumFin (fun i : Fin A => g ⟨i.val, by omega⟩) +
      sumFin (fun i : Fin B => g ⟨A + i.val, by omega⟩) := by
  induction B with
  | zero =>
    change sumFin g = sumFin (fun i : Fin A => g ⟨i.val, by omega⟩) + 0
    rw [Int.add_zero]
    exact sumFin_congr (Nat.add_zero A) g (fun i : Fin A => g ⟨i.val, by omega⟩) (fun _ _ => rfl)
  | succ k ih =>
    have hstep : sumFin (fun i : Fin (A + (k + 1)) => g i) =
                 sumFin (fun i : Fin (A + k) => g ⟨i.val, by omega⟩) + g ⟨A + k, by omega⟩ := rfl
    have hstepB : sumFin (fun i : Fin (k + 1) => g ⟨A + i.val, by omega⟩) =
                  sumFin (fun i : Fin k => g ⟨A + i.val, by omega⟩) + g ⟨A + k, by omega⟩ := rfl
    rw [hstep, hstepB, ih (fun i : Fin (A + k) => g ⟨i.val, by omega⟩)]
    dsimp; omega

theorem sumFin_ge_of_pointwise {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    unfold sumFin
    have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i => h _)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem sumFin_const {n : Nat} (c : Int) : sumFin (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    unfold sumFin; rw [ih]
    have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]

/-- Positive signed area (CCW) of polyOf m r f. -/
theorem polyOf_signedArea2_pos {m r : Nat} (hm : 3 ≤ m) (f : Code m) :
    0 < signedArea2 (polyOf m r f) := by
  unfold signedArea2
  let ea : Fin (4 * m + r) → Int := fun i =>
    let a := polyOf m r f i
    let b := polyOf m r f (nextIdx i)
    a.1 * b.2 - b.1 * a.2
  change 0 < sumFin ea
  -- Split at 3*m: lower part (0 .. 3m-1) and upper part (3m .. 4m+r-1)
  have hsplit_main : sumFin ea =
      sumFin (fun i : Fin (3 * m) => ea ⟨i.val, by omega⟩) +
      sumFin (fun i : Fin (m + r) => ea ⟨3 * m + i.val, by omega⟩) := by
    rw [sumFin_congr (show 4 * m + r = 3 * m + (m + r) by omega) ea (fun i => ea ⟨i.val, by omega⟩) (fun _ _ => rfl)]
    exact sumFin_add (3 * m) (m + r) _
  rw [hsplit_main]
  -- 1. Lower part >= -8 * m^3:
  have hlow : -((8 : Int) * (m : Int) * (m : Int) * (m : Int)) ≤
              sumFin (fun i : Fin (3 * m) => ea ⟨i.val, by omega⟩) := by
    have aux : ∀ (k : Nat) (hk : k ≤ m),
        -((8 : Int) * (k : Int) * (m : Int) * (m : Int)) ≤
        sumFin (fun i : Fin (3 * k) => ea ⟨i.val, by omega⟩) := by
      intro k
      induction k with
      | zero => intro _; simp [sumFin]
      | succ k ih =>
        intro hk
        have hstep : sumFin (fun i : Fin (3 * (k + 1)) => ea ⟨i.val, by omega⟩) =
                     sumFin (fun i : Fin (3 * k) => ea ⟨i.val, by omega⟩) +
                     ea ⟨3 * k, by omega⟩ + ea ⟨3 * k + 1, by omega⟩ + ea ⟨3 * k + 2, by omega⟩ := by
          rw [sumFin_congr (show 3 * (k + 1) = 3 * k + 3 by omega) _ (fun i : Fin (3 * k + 3) => ea ⟨i.val, by omega⟩) (fun _ _ => rfl)]
          rfl
        rw [hstep]
        have hprev := ih (by omega)
        -- Pair ea(3k) + ea(3k+1) >= -4 * m^2:
        have hpair : -((4 : Int) * (m : Int) * (m : Int)) ≤
                     ea ⟨3 * k, by omega⟩ + ea ⟨3 * k + 1, by omega⟩ := by
          have he0 := polyOf_edge_0 m r f ⟨3 * k, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have he1 := polyOf_edge_1 m r f ⟨3 * k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          dsimp [ea]
          rw [he0.1, he0.2, he1.1, he1.2]
          have hd0 : (3 * k) / 3 = k := by omega
          have hd1 : (3 * k + 1) / 3 = k := by omega
          rw [hd0, hd1]
          unfold ptB; unfold ptW; dsimp
          have hs := @pocketSlope_pos m r hm f k (by omega)
          -- Algebra: 2k * yB - 2k * yW0 + 2k * yW1 - (2k+1) * yB = 2k*(yW1 - yW0) - yB
          -- = 2k*(-(2k+1)^2 + (2k)^2) + (2k+1)^2 + s = -2k*(4k+1) + (4k^2 + 4k + 1) + s = -4k^2 + 2k + 1 + s >= -4*m^2!
          have hsq1 : (2 * (k : Int) + 1) * (2 * (k : Int) + 1) = 4 * (k : Int) * (k : Int) + 4 * (k : Int) + 1 := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
            have : 2 * (k : Int) * (2 * (k : Int)) = 4 * (k : Int) * (k : Int) := by
              calc 2 * (k : Int) * (2 * (k : Int)) = (2 * 2) * (k : Int) * (k : Int) := by ac_rfl
                _ = 4 * (k : Int) * (k : Int) := rfl
            omega
          have hsq0 : (2 * (k : Int)) * (2 * (k : Int)) = 4 * (k : Int) * (k : Int) := by
            calc 2 * (k : Int) * (2 * (k : Int)) = (2 * 2) * (k : Int) * (k : Int) := by ac_rfl
              _ = 4 * (k : Int) * (k : Int) := rfl
          have hkm : (k : Int) * (k : Int) ≤ (m : Int) * (m : Int) :=
            sq_le_sq_of_le (by omega) (by omega)
          have h4km : 4 * (k : Int) * (k : Int) ≤ 4 * (m : Int) * (m : Int) := by
            rw [Int.mul_assoc 4 (k : Int), Int.mul_assoc 4 (m : Int)]
            exact Int.mul_le_mul_of_nonneg_left hkm (by omega)
          -- Simplify the linear combination:
          have hcomb :
              2 * (k : Int) * (-((2 * (k : Int) + 1) * (2 * (k : Int) + 1)) - pocketSlope m r f k) -
              2 * (k : Int) * -(2 * (k : Int) * (2 * (k : Int))) +
              (2 * (k : Int) * -((2 * (k : Int) + 1) * (2 * (k : Int) + 1)) -
               (2 * (k : Int) + 1) * (-((2 * (k : Int) + 1) * (2 * (k : Int) + 1)) - pocketSlope m r f k)) =
              2 * (k : Int) * (-(4 * (k : Int) + 1)) + (4 * (k : Int) * (k : Int) + 4 * (k : Int) + 1) +
              pocketSlope m r f k := by
            rw [hsq1, hsq0]
            rw [Int.add_mul (2 * (k : Int)) 1, Int.one_mul]
            rw [Int.mul_sub, Int.mul_neg, Int.mul_neg, Int.mul_neg]
            have h8 : 2 * (k : Int) * (4 * (k : Int) * (k : Int) + 4 * (k : Int) + 1) -
                      2 * (k : Int) * (4 * (k : Int) * (k : Int)) =
                      2 * (k : Int) * (4 * (k : Int) + 1) := by
              rw [Int.add_assoc (4 * (k : Int) * (k : Int)), Int.mul_add]; omega
            omega
          have h2k4 : 2 * (k : Int) * (-(4 * (k : Int) + 1)) = -(8 * (k : Int) * (k : Int) + 2 * (k : Int)) := by
            rw [Int.mul_neg, Int.mul_add, Int.mul_one]
            have : 2 * (k : Int) * (4 * (k : Int)) = 8 * (k : Int) * (k : Int) := by
              calc 2 * (k : Int) * (4 * (k : Int)) = (2 * 4) * (k : Int) * (k : Int) := by ac_rfl
                _ = 8 * (k : Int) * (k : Int) := rfl
            omega
          have h84 : 8 * (k : Int) * (k : Int) = 2 * (4 * (k : Int) * (k : Int)) := by
            calc 8 * (k : Int) * (k : Int) = (2 * 4) * (k : Int) * (k : Int) := rfl
              _ = 2 * (4 * (k : Int) * (k : Int)) := by ac_rfl
          rw [hcomb, h2k4]
          omega
        -- Third edge ea(3k+2) >= -4 * m^2:
        have hthird : -((4 : Int) * (m : Int) * (m : Int)) ≤ ea ⟨3 * k + 2, by omega⟩ := by
          by_cases hlast : 3 * k + 2 + 1 = 3 * m
          · have he3 := polyOf_edge_3 m r hm f ⟨3 * k + 2, by omega⟩ hlast
            dsimp [ea]; rw [he3.1, he3.2]
            have hTpos : 0 < (ptT m r (m + r - 1)).2 := by
              have h1 := ptT_y_pos hm (show m + r - 1 < m + r by omega)
              have h2 := Int.mul_pos (show 0 < polyN m r by unfold polyN; omega) (show 0 < polyN m r by unfold polyN; omega)
              omega
            have h1 := Int.mul_nonneg (show 0 ≤ (ptW (2 * m - 1)).1 by unfold ptW; dsimp; omega) (Int.le_of_lt hTpos)
            have h2 := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (ptT m r (m + r - 1)).1 by unfold ptT; dsimp; omega) (ptW_y_le_zero (2 * m - 1))
            have h4m : 0 ≤ (4 : Int) * (m : Int) * (m : Int) := by
              rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
            omega
          · have he2 := polyOf_edge_2 m r f ⟨3 * k + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            dsimp [ea]; rw [he2.1, he2.2]
            have hd2 : (3 * k + 2) / 3 = k := by omega
            rw [hd2]
            unfold ptW; dsimp
            -- (2k+1)*(-(2k+2)^2) - (2k+2)*(-(2k+1)^2) = -(2k+1)*(2k+2) >= -(2m)*(2m) = -4*m^2
            have hid : (2 * (k : Int) + 1) * -((2 * (k : Int) + 2) * (2 * (k : Int) + 2)) -
                       (2 * (k : Int) + 2) * -((2 * (k : Int) + 1) * (2 * (k : Int) + 1)) =
                       -((2 * (k : Int) + 1) * (2 * (k : Int) + 2)) := by
              rw [Int.mul_neg, Int.mul_neg]
              have hA : (2 * (k : Int) + 1) * ((2 * (k : Int) + 2) * (2 * (k : Int) + 2)) =
                        ((2 * (k : Int) + 1) * (2 * (k : Int) + 2)) * (2 * (k : Int) + 2) := (Int.mul_assoc _ _ _).symm
              have hB : (2 * (k : Int) + 2) * ((2 * (k : Int) + 1) * (2 * (k : Int) + 1)) =
                        ((2 * (k : Int) + 1) * (2 * (k : Int) + 2)) * (2 * (k : Int) + 1) := by ac_rfl
              rw [hA, hB]
              have hC : ((2 * (k : Int) + 1) * (2 * (k : Int) + 2)) * (2 * (k : Int) + 2) -
                        ((2 * (k : Int) + 1) * (2 * (k : Int) + 2)) * (2 * (k : Int) + 1) =
                        ((2 * (k : Int) + 1) * (2 * (k : Int) + 2)) * 1 := by
                rw [← Int.mul_sub]; congr 1; omega
              rw [Int.mul_one] at hC; omega
            rw [hid]
            have hle1 : 2 * (k : Int) + 1 ≤ 2 * (m : Int) := by omega
            have hle2 : 2 * (k : Int) + 2 ≤ 2 * (m : Int) := by omega
            have hmul : (2 * (k : Int) + 1) * (2 * (k : Int) + 2) ≤ (2 * (m : Int)) * (2 * (m : Int)) := by
              have ha := Int.mul_le_mul_of_nonneg_left hle2 (show 0 ≤ 2 * (k : Int) + 1 by omega)
              have hb := Int.mul_le_mul_of_nonneg_right hle1 (show 0 ≤ 2 * (m : Int) by omega)
              omega
            have h4m : (2 * (m : Int)) * (2 * (m : Int)) = 4 * (m : Int) * (m : Int) := by
              calc (2 * (m : Int)) * (2 * (m : Int)) = (2 * 2) * (m : Int) * (m : Int) := by ac_rfl
                _ = 4 * (m : Int) * (m : Int) := rfl
            omega
        have hstep8 : (8 : Int) * ((k + 1 : Nat) : Int) * (m : Int) * (m : Int) =
                      (8 : Int) * (k : Int) * (m : Int) * (m : Int) +
                      (4 : Int) * (m : Int) * (m : Int) + (4 : Int) * (m : Int) * (m : Int) := by
          have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
          rw [hc, Int.mul_add, Int.mul_one, Int.add_mul, Int.add_mul]
          have : 8 * (m : Int) * (m : Int) = 4 * (m : Int) * (m : Int) + 4 * (m : Int) * (m : Int) := by
            rw [← Int.add_mul, ← Int.add_mul]; rfl
          omega
        omega
    exact aux m (Nat.le_refl m)
  -- 2. Upper part > 8 * m^3:
  have hup_nonneg : ∀ i : Fin (m + r), 0 ≤ ea ⟨3 * m + i.val, by omega⟩ := by
    intro i
    by_cases hlast : 3 * m + i.val + 1 = 4 * m + r
    · have he5 := polyOf_edge_5 m r hm f ⟨3 * m + i.val, by omega⟩ hlast
      dsimp [ea]; rw [he5.1, he5.2]; unfold ptW; dsimp; simp
    · have he4 := polyOf_edge_4 m r f ⟨3 * m + i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      dsimp [ea]; rw [he4.1, he4.2]
      let j := tPos m r ⟨3 * m + i.val, by omega⟩ - 1
      have hj_eq : tPos m r ⟨3 * m + i.val, by omega⟩ = j + 1 := by unfold j tPos; dsimp; omega
      have hj_lt : j + 1 < m + r := by unfold j tPos; dsimp; omega
      have hj_sub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
      rw [hj_eq, hj_sub]
      have hx : (ptT m r (j + 1)).1 = (ptT m r j).1 + 1 := by unfold ptT; dsimp; omega
      have hy_pos : 0 < (ptT m r (j + 1)).2 := by
        have h1 := ptT_y_pos hm hj_lt
        have h2 := Int.mul_pos (show 0 < polyN m r by unfold polyN; omega) (show 0 < polyN m r by unfold polyN; omega)
        omega
      have hy_gt : (ptT m r (j + 1)).2 < (ptT m r j).2 := by
        unfold ptT polyC; dsimp
        have hstep : ((m + r - (j + 1) : Nat) : Int) + 1 = ((m + r - j : Nat) : Int) := by omega
        rw [← hstep, Int.mul_add (2 * polyN m r * polyN m r), Int.mul_one]
        have hN : (1 : Int) ≤ polyN m r := by unfold polyN; omega
        have hCgt : 2 * (j : Int) + 1 < 2 * polyN m r * polyN m r := by
          have hjN : (j : Int) + 1 < polyN m r := by unfold polyN; omega
          have hN2 : polyN m r ≤ polyN m r * polyN m r := by
            have := Int.mul_le_mul_of_nonneg_left hN (show 0 ≤ polyN m r by omega)
            simpa [Int.mul_one] using this
          rw [Int.mul_assoc]; omega
        have hsq : ((j : Int) + 1) * ((j : Int) + 1) = (j : Int) * (j : Int) + 2 * (j : Int) + 1 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
        rw [hsq]; omega
      rw [hx, Int.add_mul, Int.one_mul]
      have h1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hy_gt) (show 0 ≤ (ptT m r j).1 by unfold ptT; dsimp; omega)
      omega
  -- Specifically, index 0 of upper part (3*m, T[M-1] -> T[M-2]) contributes > 8 * m^3!
  have hup0 : (8 : Int) * (m : Int) * (m : Int) * (m : Int) < ea ⟨3 * m, by omega⟩ := by
    have he4 := polyOf_edge_4 m r f ⟨3 * m, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    dsimp [ea]; rw [he4.1, he4.2]
    let j := tPos m r ⟨3 * m, by omega⟩ - 1
    have hj_eq : tPos m r ⟨3 * m, by omega⟩ = j + 1 := by unfold j tPos; dsimp; omega
    have hj_lt : j + 1 < m + r := by unfold j tPos; dsimp; omega
    have hj_sub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
    rw [hj_eq, hj_sub]
    have hx : (ptT m r (j + 1)).1 = (ptT m r j).1 + 1 := by unfold ptT; dsimp; omega
    have hx_ge : 2 * (m : Int) < (ptT m r j).1 := by unfold ptT; dsimp; omega
    have hy_pos : 0 < (ptT m r (j + 1)).2 := by
      have h1 := ptT_y_pos hm hj_lt
      have h2 := Int.mul_pos (show 0 < polyN m r by unfold polyN; omega) (show 0 < polyN m r by unfold polyN; omega)
      omega
    have hy_diff : polyC m r < (ptT m r j).2 - (ptT m r (j + 1)).2 := by
      unfold ptT; dsimp
      have hstep : ((m + r - (j + 1) : Nat) : Int) + 1 = ((m + r - j : Nat) : Int) := by omega
      rw [← hstep, Int.mul_add (polyC m r), Int.mul_one]
      have hsq : ((j : Int) + 1) * ((j : Int) + 1) = (j : Int) * (j : Int) + 2 * (j : Int) + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
      rw [hsq]; omega
    -- (X_j + 1)*Y_j - X_j*Y_{j+1} = X_j*(Y_j - Y_{j+1}) + Y_j > 2m * polyC m r >= 36 m^3 > 8 m^3!
    rw [hx, Int.add_mul, Int.one_mul]
    have h1 : (ptT m r j).1 * (ptT m r j).2 - (ptT m r j).1 * (ptT m r (j + 1)).2 =
              (ptT m r j).1 * ((ptT m r j).2 - (ptT m r (j + 1)).2) := (Int.mul_sub _ _ _).symm
    have hCge : 18 * (m : Int) * (m : Int) ≤ polyC m r := by
      unfold polyC polyN
      have h3m : 3 * (m : Int) ≤ 3 * (m : Int) + (r : Int) := by omega
      have hsq := sq_le_sq_of_le (show 0 ≤ 3 * (m : Int) by omega) h3m
      have h9 : 3 * (m : Int) * (3 * (m : Int)) = 9 * (m : Int) * (m : Int) := by
        calc 3 * (m : Int) * (3 * (m : Int)) = (3 * 3) * (m : Int) * (m : Int) := by ac_rfl
          _ = 9 * (m : Int) * (m : Int) := rfl
      rw [Int.mul_assoc 2, Int.mul_assoc 18]
      have h2 := Int.mul_le_mul_of_nonneg_left hsq (show (0 : Int) ≤ 2 by omega)
      rw [h9] at h2
      have h18 : 2 * (9 * (m : Int) * (m : Int)) = 18 * ((m : Int) * (m : Int)) := by ac_rfl
      omega
    have h2 : (2 * (m : Int)) * (18 * (m : Int) * (m : Int)) < (ptT m r j).1 * ((ptT m r j).2 - (ptT m r (j + 1)).2) := by
      have ha := Int.mul_lt_mul_of_pos_left (show 18 * (m : Int) * (m : Int) < (ptT m r j).2 - (ptT m r (j + 1)).2 by omega)
                 (show 0 < (ptT m r j).1 by omega)
      have hb := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hx_ge)
                 (show 0 ≤ 18 * (m : Int) * (m : Int) by
                   rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega)))
      omega
    have h36 : (2 * (m : Int)) * (18 * (m : Int) * (m : Int)) = 36 * (m : Int) * (m : Int) * (m : Int) := by
      calc (2 * (m : Int)) * (18 * (m : Int) * (m : Int)) = (2 * 18) * (m : Int) * (m : Int) * (m : Int) := by ac_rfl
        _ = 36 * (m : Int) * (m : Int) * (m : Int) := rfl
    have hm3 : 0 < (m : Int) * (m : Int) * (m : Int) := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
    have h36_8 : 8 * (m : Int) * (m : Int) * (m : Int) < 36 * (m : Int) * (m : Int) * (m : Int) := by
      have ha : 8 * (m : Int) * (m : Int) * (m : Int) = 8 * ((m : Int) * (m : Int) * (m : Int)) := by ac_rfl
      have hb : 36 * (m : Int) * (m : Int) * (m : Int) = 36 * ((m : Int) * (m : Int) * (m : Int)) := by ac_rfl
      rw [ha, hb]; omega
    have hn0 : 0 ≤ 18 * (m : Int) * (m : Int) := by
      rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    have hgoal : (ptT m r j).1 * (ptT m r j).2 + (ptT m r j).2 - (ptT m r j).1 * (ptT m r (j + 1)).2 =
                 (ptT m r j).1 * ((ptT m r j).2 - (ptT m r (j + 1)).2) + (ptT m r j).2 := by omega
    rw [hgoal]; omega
  -- Combine hup_nonneg and hup0 to get sumFin upper > 8 * m^3!
  have hup_sum : (8 : Int) * (m : Int) * (m : Int) * (m : Int) <
                 sumFin (fun i : Fin (m + r) => ea ⟨3 * m + i.val, by omega⟩) := by
    have hsp : sumFin (fun i : Fin (m + r) => ea ⟨3 * m + i.val, by omega⟩) =
               sumFin (fun i : Fin 1 => ea ⟨3 * m + i.val, by omega⟩) +
               sumFin (fun i : Fin (m + r - 1) => ea ⟨3 * m + (1 + i.val), by omega⟩) := by
      rw [sumFin_congr (show m + r = 1 + (m + r - 1) by omega) _
            (fun i : Fin (1 + (m + r - 1)) => ea ⟨3 * m + i.val, by omega⟩) (fun _ _ => rfl)]
      exact sumFin_add 1 (m + r - 1) _
    rw [hsp]
    have hfirst : sumFin (fun i : Fin 1 => ea ⟨3 * m + i.val, by omega⟩) = ea ⟨3 * m, by omega⟩ := by
      unfold sumFin; simp [sumFin]
    have hrest : 0 ≤ sumFin (fun i : Fin (m + r - 1) => ea ⟨3 * m + (1 + i.val), by omega⟩) := by
      have h0 := sumFin_ge_of_pointwise (fun _ : Fin (m + r - 1) => (0 : Int))
                   (fun i => ea ⟨3 * m + (1 + i.val), by omega⟩)
                   (fun i => hup_nonneg ⟨1 + i.val, by omega⟩)
      rw [sumFin_const, Int.mul_zero] at h0
      exact h0
    rw [hfirst]; omega
  omega

/-- Closed x-interval [xL e, xR e] of edge e of polyOf m r f. -/
def edgeXL (m r : Nat) (e : Fin (4 * m + r)) : Int :=
  if e.val < 3 * m then
    if e.val % 3 = 0 then 2 * ((e.val / 3 : Nat) : Int)
    else if e.val % 3 = 1 then 2 * ((e.val / 3 : Nat) : Int)
    else 2 * ((e.val / 3 : Nat) : Int) + 1
  else if e.val + 1 = 4 * m + r then 0
  else 2 * (m : Int) + 1 + ((tPos m r e - 1 : Nat) : Int)

def edgeXR (m r : Nat) (e : Fin (4 * m + r)) : Int :=
  if e.val < 3 * m then
    if e.val % 3 = 0 then 2 * ((e.val / 3 : Nat) : Int)
    else if e.val % 3 = 1 then 2 * ((e.val / 3 : Nat) : Int) + 1
    else if e.val + 1 = 3 * m then 2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int)
    else 2 * ((e.val / 3 : Nat) : Int) + 2
  else if e.val + 1 = 4 * m + r then 2 * (m : Int) + 1
  else 2 * (m : Int) + 1 + ((tPos m r e : Nat) : Int)

theorem onSeg_x_bounds {m r : Nat} (hm : 3 ≤ m) (f : Code m) (e : Fin (4 * m + r)) {p : QPt}
    (hon : OnSeg (toQ (polyOf m r f e)) (toQ (polyOf m r f (nextIdx e))) p) :
    qLe (qOfInt (edgeXL m r e)) p.1 ∧ qLe p.1 (qOfInt (edgeXR m r e)) := by
  have h1 := hon.2.1
  have h2 := hon.2.2.1
  by_cases hlt : e.val < 3 * m
  · by_cases hm0 : e.val % 3 = 0
    · have he := polyOf_edge_0 m r f e hlt hm0
      rw [he.1, he.2] at h1 h2
      unfold edgeXL edgeXR; simp [hlt, hm0]
      unfold toQ ptW ptB at h1 h2; unfold qMin at h1; unfold qMax at h2; unfold qLe qOfInt at h1 h2 ⊢; dsimp at h1 h2 ⊢
      simp at h1 h2; omega
    · by_cases hm1 : e.val % 3 = 1
      · have he := polyOf_edge_1 m r f e hlt hm1
        rw [he.1, he.2] at h1 h2
        unfold edgeXL edgeXR; simp [hlt, hm1]
        unfold toQ ptW ptB at h1 h2; unfold qMin at h1; unfold qMax at h2; unfold qLe qOfInt at h1 h2 ⊢; dsimp at h1 h2 ⊢
        have hle : 2 * ((e.val : Int) / 3) ≤ 2 * ((e.val : Int) / 3) + 1 := by omega
        simp [hle] at h1 h2; omega
      · by_cases hlast : e.val + 1 = 3 * m
        · have he := polyOf_edge_3 m r hm f e hlast
          rw [he.1, he.2] at h1 h2
          unfold edgeXL edgeXR; simp [hlt, hm0, hm1, hlast]
          unfold toQ ptW ptT at h1 h2; unfold qMin at h1; unfold qMax at h2; unfold qLe qOfInt at h1 h2 ⊢; dsimp at h1 h2 ⊢
          have hle : ((2 * m - 1 : Nat) : Int) ≤ 2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int) := by omega
          simp [hle] at h1 h2
          have heq : 2 * ((e.val : Int) / 3) + 1 = ((2 * m - 1 : Nat) : Int) := by omega
          rw [heq]; omega
        · have he := polyOf_edge_2 m r f e (by omega) (by omega)
          rw [he.1, he.2] at h1 h2
          unfold edgeXL edgeXR; simp [hlt, hm0, hm1, hlast]
          unfold toQ ptW at h1 h2; unfold qMin at h1; unfold qMax at h2; unfold qLe qOfInt at h1 h2 ⊢; dsimp at h1 h2 ⊢
          simp at h1 h2; omega
  · by_cases hlast : e.val + 1 = 4 * m + r
    · have he := polyOf_edge_5 m r hm f e hlast
      rw [he.1, he.2] at h1 h2
      unfold edgeXL edgeXR; simp [hlt, hlast]
      unfold toQ ptT ptW at h1 h2; unfold qMin at h1; unfold qMax at h2; unfold qLe qOfInt at h1 h2 ⊢; dsimp at h1 h2 ⊢
      have hnot : ¬ (2 * (m : Int) + 1 ≤ 0) := by omega
      simp [hnot] at h1 h2; omega
    · have he := polyOf_edge_4 m r f e (by omega) (by omega)
      rw [he.1, he.2] at h1 h2
      unfold edgeXL edgeXR; simp [hlt, hlast]
      unfold toQ ptT at h1 h2; unfold qMin at h1; unfold qMax at h2; unfold qLe qOfInt at h1 h2 ⊢; dsimp at h1 h2 ⊢
      have hnot : ¬ (2 * (m : Int) + 1 + (tPos m r e : Int) ≤ 2 * (m : Int) + 1 + ((tPos m r e - 1 : Nat) : Int)) := by
        unfold tPos; omega
      simp [hnot] at h1 h2; omega

theorem ptW_y_neg (k : Nat) (hk : 0 < k) : (ptW k).2 < 0 := by
  unfold ptW; dsimp
  have := Int.mul_pos (show (0 : Int) < (k : Int) by omega) (show (0 : Int) < (k : Int) by omega)
  omega

theorem ptW_y_strict_dec (k : Nat) : (ptW (k + 1)).2 < (ptW k).2 := by
  unfold ptW; dsimp
  have := sq_lt_sq_of_lt (show (0 : Int) ≤ (k : Int) by omega) (show (k : Int) < (k : Int) + 1 by omega)
  omega

/-- Every point on a lower edge e with 1 <= e < 3m - 1 has strictly negative y-coordinate (p.2 < 0). -/
theorem onSeg_lower_y_neg {m r : Nat} (hm : 3 ≤ m) (f : Code m) (e : Fin (4 * m + r))
    (h1 : 1 ≤ e.val) (h2 : e.val + 1 < 3 * m) {p : QPt}
    (hon : OnSeg (toQ (polyOf m r f e)) (toQ (polyOf m r f (nextIdx e))) p) :
    qLt p.2 q0 := by
  have hy := hon.2.2.2.2
  have hlt : e.val < 3 * m := by omega
  by_cases hm0 : e.val % 3 = 0
  · have he := polyOf_edge_0 m r f e hlt hm0
    rw [he.1, he.2] at hy
    have hB := @ptB_y_lt_ptW m r hm f (e.val / 3) (by omega)
    have hW := ptW_y_neg (2 * (e.val / 3)) (by omega)
    have hmax : qMax (qOfInt (ptW (2 * (e.val / 3))).2) (qOfInt (ptB m r f (e.val / 3)).2) =
                qOfInt (ptW (2 * (e.val / 3))).2 := by unfold qMax qLe qOfInt; simp; omega
    rw [toQ, toQ] at hy; dsimp at hy; rw [hmax] at hy
    have hy' := (qLe_of_toQ_iff p.2 _).mp hy
    have hmul := Int.mul_neg_of_neg_of_pos hW p.2.hden
    unfold qLt q0; dsimp; omega
  · by_cases hm1 : e.val % 3 = 1
    · have he := polyOf_edge_1 m r f e hlt hm1
      rw [he.1, he.2] at hy
      have hB := @ptB_y_lt_ptW m r hm f (e.val / 3) (by omega)
      have hW := ptW_y_neg (2 * (e.val / 3) + 1) (by omega)
      have hmax : qMax (qOfInt (ptB m r f (e.val / 3)).2) (qOfInt (ptW (2 * (e.val / 3) + 1)).2) =
                  qOfInt (ptW (2 * (e.val / 3) + 1)).2 := by unfold qMax qLe qOfInt; simp; omega
      rw [toQ, toQ] at hy; dsimp at hy; rw [hmax] at hy
      have hy' := (qLe_of_toQ_iff p.2 _).mp hy
      have hmul := Int.mul_neg_of_neg_of_pos hW p.2.hden
      unfold qLt q0; dsimp; omega
    · have he := polyOf_edge_2 m r f e h2 (by omega)
      rw [he.1, he.2] at hy
      have hW1 := ptW_y_neg (2 * (e.val / 3) + 1) (by omega)
      have hW2 : (ptW (2 * (e.val / 3) + 2)).2 < (ptW (2 * (e.val / 3) + 1)).2 := by
        simpa [Nat.add_assoc] using ptW_y_strict_dec (2 * (e.val / 3) + 1)
      have hmax : qMax (qOfInt (ptW (2 * (e.val / 3) + 1)).2) (qOfInt (ptW (2 * (e.val / 3) + 2)).2) =
                  qOfInt (ptW (2 * (e.val / 3) + 1)).2 := by unfold qMax qLe qOfInt; simp; omega
      rw [toQ, toQ] at hy; dsimp at hy; rw [hmax] at hy
      have hy' := (qLe_of_toQ_iff p.2 _).mp hy
      have hmul := Int.mul_neg_of_neg_of_pos hW1 p.2.hden
      unfold qLt q0; dsimp; omega

/-- Every point on an upper edge e >= 3m has y >= 0. -/
theorem onSeg_upper_y_nonneg {m r : Nat} (hm : 3 ≤ m) (f : Code m) (e : Fin (4 * m + r))
    (h1 : 3 * m ≤ e.val) {p : QPt}
    (hon : OnSeg (toQ (polyOf m r f e)) (toQ (polyOf m r f (nextIdx e))) p) :
    qLe q0 p.2 := by
  have hy := hon.2.2.2.1
  by_cases hlast : e.val + 1 = 4 * m + r
  · have he := polyOf_edge_5 m r hm f e hlast
    rw [he.1, he.2] at hy
    have hT0 : 0 < (ptT m r 0).2 := by
      have h1' := ptT_y_pos hm (show 0 < m + r by omega)
      have h2' := Int.mul_pos (show 0 < polyN m r by unfold polyN; omega) (show 0 < polyN m r by unfold polyN; omega)
      omega
    have hmin : qMin (qOfInt (ptT m r 0).2) (qOfInt (ptW 0).2) = q0 := by
      unfold qMin qLe qOfInt ptW q0; simp; omega
    rw [toQ, toQ] at hy; dsimp at hy; rw [hmin] at hy; exact hy
  · have he := polyOf_edge_4 m r f e h1 (by omega)
    rw [he.1, he.2] at hy
    have hTa : 0 < (ptT m r (tPos m r e)).2 := by
      have h1' := ptT_y_pos hm (show tPos m r e < m + r by unfold tPos; omega)
      have h2' := Int.mul_pos (show 0 < polyN m r by unfold polyN; omega) (show 0 < polyN m r by unfold polyN; omega)
      omega
    have hTb : 0 < (ptT m r (tPos m r e - 1)).2 := by
      have h1' := ptT_y_pos hm (show tPos m r e - 1 < m + r by unfold tPos; omega)
      have h2' := Int.mul_pos (show 0 < polyN m r by unfold polyN; omega) (show 0 < polyN m r by unfold polyN; omega)
      omega
    rw [toQ, toQ] at hy; dsimp at hy
    unfold qMin at hy
    split at hy
    · exact qLe_trans (by unfold qLe q0 qOfInt; dsimp; omega) hy
    · exact qLe_trans (by unfold qLe q0 qOfInt; dsimp; omega) hy

theorem polyOf_nonAdjDisjoint {m r : Nat} (hm : 3 ≤ m) (f : Code m) :
    ∀ i j : Fin (4 * m + r), ¬ adjIdx (4 * m + r) i j → ∀ p : QPt,
      ¬ (OnSeg (toQ (polyOf m r f i)) (toQ (polyOf m r f (nextIdx i))) p ∧
         OnSeg (toQ (polyOf m r f j)) (toQ (polyOf m r f (nextIdx j))) p) := by
  intro i j hnadj p ⟨hi, hj⟩
  have hxi := onSeg_x_bounds hm f i hi
  have hxj := onSeg_x_bounds hm f j hj
  have hxi' : edgeXL m r i * p.1.den ≤ p.1.num ∧ p.1.num ≤ edgeXR m r i * p.1.den :=
    ⟨(qLe_toQ_iff _ _).mp hxi.1, (qLe_of_toQ_iff _ _).mp hxi.2⟩
  have hxj' : edgeXL m r j * p.1.den ≤ p.1.num ∧ p.1.num ≤ edgeXR m r j * p.1.den :=
    ⟨(qLe_toQ_iff _ _).mp hxj.1, (qLe_of_toQ_iff _ _).mp hxj.2⟩
  have hx_overlap : edgeXL m r i ≤ edgeXR m r j ∧ edgeXL m r j ≤ edgeXR m r i := by
    constructor
    · exact Int.le_of_mul_le_mul_right (by omega) p.1.hden
    · exact Int.le_of_mul_le_mul_right (by omega) p.1.hden
  -- Extract ¬ (i = j), ¬ (nextIdx i = j), ¬ (nextIdx j = i) in terms of Nat values!
  have hne : i.val ≠ j.val := fun h => hnadj (Or.inl (Fin.ext h))
  have hne1 : (i.val + 1) % (4 * m + r) ≠ j.val := fun h => hnadj (Or.inr (Or.inl (Fin.ext h)))
  have hne2 : (j.val + 1) % (4 * m + r) ≠ i.val := fun h => hnadj (Or.inr (Or.inr (Fin.ext h)))
  -- Helper for lower vs upper (with i < 3m and 3m <= j):
  have hLU : ∀ (a b : Fin (4 * m + r)), a.val < 3 * m → 3 * m ≤ b.val →
      ¬ adjIdx (4 * m + r) a b →
      OnSeg (toQ (polyOf m r f a)) (toQ (polyOf m r f (nextIdx a))) p →
      OnSeg (toQ (polyOf m r f b)) (toQ (polyOf m r f (nextIdx b))) p →
      edgeXL m r a ≤ edgeXR m r b → edgeXL m r b ≤ edgeXR m r a → False := by
    intro a b ha hb hnab hona honb hox1 hox2
    by_cases ha0 : a.val = 0
    · -- a = 0 => edgeXR a = 0, so edgeXL b <= 0 => b = 4m + r - 1, contradicting ¬ adjIdx a b!
      have hXR : edgeXR m r a = 0 := by
        unfold edgeXR; have h0lt : 0 < 3 * m := by omega
        simp [ha0, h0lt]
      by_cases hbl : b.val + 1 = 4 * m + r
      · apply hnab; right; right; ext; unfold nextIdx; dsimp; rw [hbl, Nat.mod_self]; omega
      · have hXL : 2 * (m : Int) + 1 ≤ edgeXL m r b := by
          unfold edgeXL; have hge : ¬ (b.val < 3 * m) := by omega
          simp [hge, hbl]; omega
        omega
    · by_cases hal : a.val + 1 = 3 * m
      · -- a = 3m - 1 (W[2m-1] -> T[M-1]), b >= 3m with b != 3m (since ¬ adjIdx a b)!
        have hbne : b.val ≠ 3 * m := by
          intro h; apply hnab; right; left; ext; unfold nextIdx; dsimp
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hea := polyOf_edge_3 m r hm f a hal
        rw [hea.1, hea.2] at hona
        have hor0 := (qEq_orientQ_zero_iff (ptW (2 * m - 1)) (ptT m r (m + r - 1)) p).mp hona.1
        by_cases hbl : b.val + 1 = 4 * m + r
        · have heb := polyOf_edge_5 m r hm f b hbl
          rw [heb.1, heb.2] at honb
          have hpos := orientQNum_pos_onSeg_nonvert
            (by unfold ptT ptW; dsimp; omega) honb
            (orientI_Wlast_Tlast_T_pos hm (by omega))
            (orientI_Wlast_Tlast_W_pos hm (by omega))
          omega
        · have heb := polyOf_edge_4 m r f b hb (by omega)
          rw [heb.1, heb.2] at honb
          have hpos := orientQNum_pos_onSeg_nonvert
            (by unfold ptT; dsimp; unfold tPos; omega) honb
            (orientI_Wlast_Tlast_T_pos hm (by unfold tPos; omega))
            (orientI_Wlast_Tlast_T_pos hm (by unfold tPos; omega))
          omega
      · -- 1 <= a < 3m - 1: p.2 < 0 on a, p.2 >= 0 on b!
        have hneg := onSeg_lower_y_neg hm f a (by omega) (by omega) hona
        have hpos := onSeg_upper_y_nonneg hm f b hb honb
        exact not_qLt_of_qLe hpos hneg
  by_cases hiL : i.val < 3 * m <;> by_cases hjL : j.val < 3 * m
  · -- Both lower: x-intervals disjoint except connector (3k-1) vs rising (3k+1) touching at x = 2k!
    have hstep1 : i.val + 1 ≠ j.val := by
      intro h; apply hne1; rw [Nat.mod_eq_of_lt (by omega)]; exact h
    have hstep2 : j.val + 1 ≠ i.val := by
      intro h; apply hne2; rw [Nat.mod_eq_of_lt (by omega)]; exact h
    have hConnRise : ∀ (a b : Fin (4 * m + r)), a.val < 3 * m → b.val < 3 * m →
        a.val % 3 = 2 → b.val % 3 = 1 → a.val + 2 = b.val →
        OnSeg (toQ (polyOf m r f a)) (toQ (polyOf m r f (nextIdx a))) p →
        OnSeg (toQ (polyOf m r f b)) (toQ (polyOf m r f (nextIdx b))) p →
        qLe (qOfInt (edgeXL m r a)) p.1 ∧ qLe p.1 (qOfInt (edgeXR m r a)) →
        qLe (qOfInt (edgeXL m r b)) p.1 ∧ qLe p.1 (qOfInt (edgeXR m r b)) → False := by
      intro a b ha hb ha2 hb1 hab hona honb hxa hxb
      have hea := polyOf_edge_2 m r f a (by omega) ha2
      have heb := polyOf_edge_1 m r f b hb hb1
      have hdiv : a.val / 3 + 1 = b.val / 3 := by omega
      have hXRa : edgeXR m r a = 2 * ((b.val / 3 : Nat) : Int) := by
        unfold edgeXR; have h0 : a.val % 3 ≠ 0 := by omega
        have h1' : a.val % 3 ≠ 1 := by omega
        have hl : a.val + 1 ≠ 3 * m := by omega
        simp [ha, h0, h1', hl]; omega
      have hXLb : edgeXL m r b = 2 * ((b.val / 3 : Nat) : Int) := by
        unfold edgeXL; simp [hb, hb1]
      rw [hXRa] at hxa; rw [hXLb] at hxb
      have hxeq : qEq p.1 (qOfInt (2 * ((b.val / 3 : Nat) : Int))) := qEq_of_qLe_of_qLe hxa.2 hxb.1
      rw [hea.1, hea.2] at hona
      rw [heb.1, heb.2] at honb
      have hpW := onSeg_eq_right_of_x (by unfold ptW; dsimp; omega) hona
        (by unfold ptW; dsimp; exact qEq_trans hxeq (by unfold qEq qOfInt; dsimp; omega))
      have hpB := onSeg_eq_left_of_x (by unfold ptB ptW; dsimp; omega) honb
        (by unfold ptB; dsimp; exact hxeq)
      have heqY : qEq (toQ (ptW (2 * (a.val / 3) + 2))).2 (toQ (ptB m r f (b.val / 3))).2 :=
        qEq_trans (qEq_symm hpW.2) hpB.2
      unfold toQ qEq qOfInt at heqY; dsimp at heqY
      have hW_eq : 2 * (a.val / 3) + 2 = 2 * (b.val / 3) := by omega
      rw [hW_eq] at heqY
      have hlt := @ptB_y_lt_ptW m r hm f (b.val / 3) (by omega)
      omega
    by_cases hcr1 : i.val % 3 = 2 ∧ j.val % 3 = 1 ∧ i.val + 2 = j.val
    · exact hConnRise i j hiL hjL hcr1.1 hcr1.2.1 hcr1.2.2 hi hj hxi hxj
    · by_cases hcr2 : j.val % 3 = 2 ∧ i.val % 3 = 1 ∧ j.val + 2 = i.val
      · exact hConnRise j i hjL hiL hcr2.1 hcr2.2.1 hcr2.2.2 hj hi hxj hxi
      · unfold edgeXL edgeXR at hx_overlap
        simp [hiL, hjL] at hx_overlap
        by_cases him0 : i.val % 3 = 0 <;> by_cases hjm0 : j.val % 3 = 0 <;>
        by_cases him1 : i.val % 3 = 1 <;> by_cases hjm1 : j.val % 3 = 1 <;>
        by_cases hil : i.val + 1 = 3 * m <;> by_cases hjl : j.val + 1 = 3 * m <;>
          simp [him0, hjm0, him1, hjm1, hil, hjl] at hx_overlap <;> omega
  · exact hLU i j hiL (by omega) hnadj hi hj hx_overlap.1 hx_overlap.2
  · exact hLU j i hjL (by omega) (fun h => hnadj (by rcases h with rfl | h1 | h2; exact Or.inl rfl; exact Or.inr (Or.inr h1); exact Or.inr (Or.inl h2)))
      hj hi hx_overlap.2 hx_overlap.1
  · -- Both upper: x-intervals disjoint!
    have hstep1 : (i.val + 1) ≠ j.val := by
      intro h; apply hne1; rw [Nat.mod_eq_of_lt (by omega)]; exact h
    have hstep2 : (j.val + 1) ≠ i.val := by
      intro h; apply hne2; rw [Nat.mod_eq_of_lt (by omega)]; exact h
    unfold edgeXL edgeXR tPos at hx_overlap
    simp [hiL, hjL] at hx_overlap
    by_cases hil : i.val + 1 = 4 * m + r <;> by_cases hjl : j.val + 1 = 4 * m + r <;>
      simp [hil, hjl] at hx_overlap <;> omega

theorem polyOf_adjOnlyShared {m r : Nat} (hm : 3 ≤ m) (f : Code m) :
    ∀ i : Fin (4 * m + r), ∀ p : QPt,
      OnSeg (toQ (polyOf m r f i)) (toQ (polyOf m r f (nextIdx i))) p →
      OnSeg (toQ (polyOf m r f (nextIdx i))) (toQ (polyOf m r f (nextIdx (nextIdx i)))) p →
      ptEq p (toQ (polyOf m r f (nextIdx i))) := by
  intro i p h1 h2
  have hx1 := onSeg_x_bounds hm f i h1
  have hx2 := onSeg_x_bounds hm f (nextIdx i) h2
  -- Helper: if edgeXR i = x0 and edgeXL (nextIdx i) = x0 (or reversed) and edge e has distinct x, done!
  by_cases hi3m : i.val + 1 = 3 * m
  · -- Edge 3m-1 (W[2m-1] -> T[M-1]) and Edge 3m (T[M-1] -> T[M-2]): non-collinear!
    have he1 := polyOf_edge_3 m r hm f i hi3m
    have he2 := polyOf_edge_4 m r f (nextIdx i) (by unfold nextIdx; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                  (by unfold nextIdx; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have htpos : tPos m r (nextIdx i) = m + r - 1 := by
      unfold tPos nextIdx; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [he1.1, he1.2] at h1
    rw [he2.1, he2.2, htpos] at h2
    rw [he1.2]
    have hpos := orientI_Wlast_Tlast_T_pos hm (show m + r - 1 - 1 + 1 < m + r by omega)
    exact onSeg_noncollinear_shared (Int.ne_of_gt hpos) h1 h2
  · by_cases hiL : i.val < 3 * m
    · by_cases hm0 : i.val % 3 = 0
      · -- Edge 3k (vertical at 2k) and Edge 3k+1 (non-vertical [2k, 2k+1]): meet at x = 2k!
        have he1 := polyOf_edge_0 m r f i hiL hm0
        have hnx : (nextIdx i).val = i.val + 1 := by
          rw [nextIdx_eq_succ i (by omega)]
        have he2 := polyOf_edge_1 m r f (nextIdx i) (by omega) (by omega)
        have hdiv : (nextIdx i).val / 3 = i.val / 3 := by omega
        have hxL : edgeXL m r i = 2 * ((i.val / 3 : Nat) : Int) := by unfold edgeXL; simp [hiL, hm0]
        have hxR : edgeXR m r i = 2 * ((i.val / 3 : Nat) : Int) := by unfold edgeXR; simp [hiL, hm0]
        rw [hxL] at hx1; rw [hxR] at hx1
        have hxeq : qEq p.1 (qOfInt (ptB m r f (i.val / 3)).1) := by
          unfold ptB; dsimp; exact qEq_of_qLe_of_qLe hx1.2 hx1.1
        rw [he2.1, he2.2, hdiv] at h2
        rw [he1.2]
        exact onSeg_eq_left_of_x (by unfold ptB ptW; dsimp; omega) h2 hxeq
      · by_cases hm1 : i.val % 3 = 1
        · -- Edge 3k+1 ([2k, 2k+1]) and Edge 3k+2 ([2k+1, 2k+2] or [2m-1, 2m+M]): meet at x = 2k+1!
          have he1 := polyOf_edge_1 m r f i hiL hm1
          have hxR : edgeXR m r i = 2 * ((i.val / 3 : Nat) : Int) + 1 := by unfold edgeXR; simp [hiL, hm1]
          have hxL2 : edgeXL m r (nextIdx i) = 2 * ((i.val / 3 : Nat) : Int) + 1 := by
            rw [nextIdx_eq_succ i (by omega)]
            unfold edgeXL; dsimp
            have h1' : i.val + 1 < 3 * m := by omega
            have h2' : (i.val + 1) % 3 ≠ 0 := by omega
            have h3' : (i.val + 1) % 3 ≠ 1 := by omega
            simp [h1', h2', h3']; omega
          rw [hxR] at hx1; rw [hxL2] at hx2
          have hxeq : qEq p.1 (qOfInt (ptW (2 * (i.val / 3) + 1)).1) := by
            unfold ptW; dsimp; exact qEq_of_qLe_of_qLe hx1.2 hx2.1
          rw [he1.1, he1.2] at h1
          rw [he1.2]
          exact onSeg_eq_right_of_x (by unfold ptB ptW; dsimp; omega) h1 hxeq
        · -- Edge 3k+2 (k < m-1, [2k+1, 2k+2]) and Edge 3(k+1) ({2k+2}): meet at x = 2k+2!
          have he1 := polyOf_edge_2 m r f i (by omega) (by omega)
          have hxR : edgeXR m r i = 2 * ((i.val / 3 : Nat) : Int) + 2 := by
            unfold edgeXR; simp [hiL, hm0, hm1, hi3m]
          have hxL2 : edgeXL m r (nextIdx i) = 2 * ((i.val / 3 : Nat) : Int) + 2 := by
            rw [nextIdx_eq_succ i (by omega)]
            unfold edgeXL; dsimp
            have h1' : i.val + 1 < 3 * m := by omega
            have h2' : (i.val + 1) % 3 = 0 := by omega
            simp [h1', h2']; omega
          rw [hxR] at hx1; rw [hxL2] at hx2
          have hxeq : qEq p.1 (qOfInt (ptW (2 * (i.val / 3) + 2)).1) := by
            unfold ptW; dsimp; exact qEq_of_qLe_of_qLe hx1.2 hx2.1
          rw [he1.1, he1.2] at h1
          rw [he1.2]
          exact onSeg_eq_right_of_x (by unfold ptW; dsimp; omega) h1 hxeq
    · by_cases hil : i.val + 1 = 4 * m + r
      · -- Edge 4m+r-1 (T[0] -> W[0], [0, 2m+1]) and Edge 0 (W[0] -> B[0], {0}): meet at x = 0!
        have he1 := polyOf_edge_5 m r hm f i hil
        have hxR2 : edgeXR m r (nextIdx i) = 0 := by
          rw [nextIdx_eq_zero i hil]; unfold edgeXR; dsimp
          have : 0 < 3 * m := by omega
          simp [this]
        have hxL2 : edgeXL m r (nextIdx i) = 0 := by
          rw [nextIdx_eq_zero i hil]; unfold edgeXL; dsimp
          have : 0 < 3 * m := by omega
          simp [this]
        rw [hxL2, hxR2] at hx2
        have hxeq : qEq p.1 (qOfInt (ptW 0).1) := by
          unfold ptW; dsimp; exact qEq_of_qLe_of_qLe hx2.2 hx2.1
        rw [he1.1, he1.2] at h1
        rw [he1.2]
        exact onSeg_eq_right_of_x (by unfold ptT ptW; dsimp; omega) h1 hxeq
      · -- Edge 3m+k (T[j+1] -> T[j], [X_j, X_{j+1}]) and next edge (on [*, X_j]): meet at x = X_j!
        have he1 := polyOf_edge_4 m r f i (by omega) (by omega)
        have hxL1 : edgeXL m r i = 2 * (m : Int) + 1 + ((tPos m r i - 1 : Nat) : Int) := by
          unfold edgeXL; simp [hiL, hil]
        have hxR2 : edgeXR m r (nextIdx i) = 2 * (m : Int) + 1 + ((tPos m r i - 1 : Nat) : Int) := by
          rw [nextIdx_eq_succ i (by omega)]
          unfold edgeXR tPos; dsimp
          have hge : ¬ (i.val + 1 < 3 * m) := by omega
          by_cases hnlast : i.val + 1 + 1 = 4 * m + r
          · simp [hge, hnlast]; omega
          · simp [hge, hnlast]; omega
        rw [hxL1] at hx1; rw [hxR2] at hx2
        have hxeq : qEq p.1 (qOfInt (ptT m r (tPos m r i - 1)).1) := by
          unfold ptT; dsimp; exact qEq_of_qLe_of_qLe hx2.2 hx1.1
        rw [he1.1, he1.2] at h1
        rw [he1.2]
        exact onSeg_eq_right_of_x (by unfold ptT tPos; dsimp; omega) h1 hxeq

theorem polyOf_isSimple {m r : Nat} (hm : 3 ≤ m) (f : Code m) :
    IsSimplePolygon (polyOf m r f) where
  hn := by omega
  injective := polyOf_injective hm f
  ccw := polyOf_signedArea2_pos hm f
  nonAdjDisjoint := polyOf_nonAdjDisjoint hm f
  adjOnlyShared := polyOf_adjOnlyShared hm f

/-! ### Section 4d: Exact Ray-Casting and Visibility Characterization -/

theorem countFin_eq_zero_of {n : Nat} {g : Fin n → Bool}
    (h : ∀ i : Fin n, g i = false) : countFin g = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold countFin
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]
    rfl

theorem countFin_eq_one_of_unique {n : Nat} {g : Fin n → Bool} (e0 : Fin n)
    (ht : g e0 = true) (hf : ∀ i : Fin n, i ≠ e0 → g i = false) : countFin g = 1 := by
  induction n with
  | zero => exact Fin.elim0 e0
  | succ k ih =>
    unfold countFin
    by_cases hlast : e0.val = k
    · have heq : e0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      rw [← heq, ht]
      have hzero : countFin (fun i : Fin k => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 :=
        countFin_eq_zero_of fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      rw [hzero]; simp
    · have hlt : e0.val < k := by omega
      have hflast : g ⟨k, Nat.lt_succ_self k⟩ = false :=
        hf ⟨k, Nat.lt_succ_self k⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      rw [hflast]
      have hrec := ih ⟨e0.val, hlt⟩ ht fun i hne =>
        hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (by intro h; apply hne; ext; have := congrArg Fin.val h; dsimp at this; exact this)
      rw [hrec]; simp

theorem countFin_eq_two_of_unique_pair {n : Nat} {g : Fin n → Bool} (e1 e2 : Fin n)
    (hne : e1 ≠ e2) (ht1 : g e1 = true) (ht2 : g e2 = true)
    (hf : ∀ i : Fin n, i ≠ e1 → i ≠ e2 → g i = false) : countFin g = 2 := by
  induction n with
  | zero => exact Fin.elim0 e1
  | succ k ih =>
    unfold countFin
    by_cases h1 : e1.val = k
    · have heq1 : e1 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h1
      have h2lt : e2.val < k := by
        have : e2.val ≠ k := fun h => hne (Fin.ext (by omega))
        omega
      rw [← heq1, ht1]
      have hrec := countFin_eq_one_of_unique (g := fun i : Fin k => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        ⟨e2.val, h2lt⟩ ht2 fun i hi =>
          hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; apply hi; ext; have := congrArg Fin.val h; dsimp at this; exact this)
      rw [hrec]; simp
    · by_cases h2 : e2.val = k
      · have heq2 : e2 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h2
        have h1lt : e1.val < k := by omega
        rw [← heq2, ht2]
        have hrec := countFin_eq_one_of_unique (g := fun i : Fin k => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          ⟨e1.val, h1lt⟩ ht1 fun i hi =>
            hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
              (by intro h; apply hi; ext; have := congrArg Fin.val h; dsimp at this; exact this)
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        rw [hrec]; simp
      · have h1lt : e1.val < k := by omega
        have h2lt : e2.val < k := by omega
        have hflast : g ⟨k, Nat.lt_succ_self k⟩ = false :=
          hf ⟨k, Nat.lt_succ_self k⟩
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        rw [hflast]
        have hrec := ih ⟨e1.val, h1lt⟩ ⟨e2.val, h2lt⟩
          (by intro h; apply hne; ext; have := congrArg Fin.val h; dsimp at this; exact this)
          ht1 ht2 fun i hi1 hi2 =>
            hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
              (by intro h; apply hi1; ext; have := congrArg Fin.val h; dsimp at this; exact this)
              (by intro h; apply hi2; ext; have := congrArg Fin.val h; dsimp at this; exact this)
        rw [hrec]; simp

/-- Helper: orientQNum sign iff orientQ sign. -/
theorem qLt_q0_orientQ_iff (a b : Pt) (p : QPt) :
    qLt q0 (orientQ (toQ a) (toQ b) p) ↔ 0 < orientQNum a b p := by
  unfold orientQ orientQNum toQ qLt q0 qSub qMul qOfInt; dsimp
  simp only [Int.zero_mul, Int.mul_one, Int.one_mul]

theorem qLt_orientQ_q0_iff (a b : Pt) (p : QPt) :
    qLt (orientQ (toQ a) (toQ b) p) q0 ↔ orientQNum a b p < 0 := by
  unfold orientQ orientQNum toQ qLt q0 qSub qMul qOfInt; dsimp
  simp only [Int.zero_mul, Int.mul_one, Int.one_mul]

/-- RayCrossesEdge for a left-to-right edge (a.1 < b.1). -/
theorem rayCrosses_ltr_iff {a b : Pt} (hab : a.1 < b.1) (p : QPt) :
    RayCrossesEdge (toQ a) (toQ b) p ↔
      qLe (qOfInt a.1) p.1 ∧ qLt p.1 (qOfInt b.1) ∧ orientQNum a b p < 0 := by
  unfold RayCrossesEdge toQ; dsimp
  rw [show orientQ (qOfInt a.1, qOfInt a.2) (qOfInt b.1, qOfInt b.2) p = orientQ (toQ a) (toQ b) p from rfl]
  rw [qLt_orientQ_q0_iff]
  constructor
  · intro h
    rcases h with h1 | h2
    · exact h1
    · exfalso
      have hle := (qLe_toQ_iff b.1 p.1).mp h2.1
      have hlt : p.1.num < a.1 * p.1.den := by
        unfold qLt qOfInt at h2; dsimp at h2; omega
      have hmul : a.1 * p.1.den < b.1 * p.1.den := Int.mul_lt_mul_of_pos_right hab p.1.hden
      omega
  · intro h; exact Or.inl h

/-- RayCrossesEdge for a right-to-left edge (b.1 < a.1). -/
theorem rayCrosses_rtl_iff {a b : Pt} (hba : b.1 < a.1) (p : QPt) :
    RayCrossesEdge (toQ a) (toQ b) p ↔
      qLe (qOfInt b.1) p.1 ∧ qLt p.1 (qOfInt a.1) ∧ 0 < orientQNum a b p := by
  unfold RayCrossesEdge toQ; dsimp
  rw [show orientQ (qOfInt a.1, qOfInt a.2) (qOfInt b.1, qOfInt b.2) p = orientQ (toQ a) (toQ b) p from rfl]
  rw [qLt_q0_orientQ_iff]
  constructor
  · intro h
    rcases h with h1 | h2
    · exfalso
      have hle := (qLe_toQ_iff a.1 p.1).mp h1.1
      have hlt : p.1.num < b.1 * p.1.den := by
        unfold qLt qOfInt at h1; dsimp at h1; omega
      have hmul : b.1 * p.1.den < a.1 * p.1.den := Int.mul_lt_mul_of_pos_right hba p.1.hden
      omega
    · exact h2
  · intro h; exact Or.inr h

/-- RayCrossesEdge is always false for a vertical edge (a.1 = b.1). -/
theorem not_rayCrosses_vert {a b : Pt} (hab : a.1 = b.1) (p : QPt) :
    ¬ RayCrossesEdge (toQ a) (toQ b) p := by
  unfold RayCrossesEdge toQ; dsimp
  intro h; rcases h with h1 | h2
  · have h1a := (qLe_toQ_iff a.1 p.1).mp h1.1
    have h1b := h1.2.1; unfold qLt qOfInt at h1b; dsimp at h1b; rw [hab] at h1a; omega
  · have h2a := (qLe_toQ_iff b.1 p.1).mp h2.1
    have h2b := h2.2.1; unfold qLt qOfInt at h2b; dsimp at h2b; rw [hab] at h2b; omega

/-- If a.1 != b.1, edgeXL <= p.1 <= edgeXR, and orientQNum a b p = 0, then OnSeg (toQ a) (toQ b) p! -/
theorem onSeg_of_orient_zero_nonvert {a b : Pt} (hneq : a.1 ≠ b.1) {p : QPt}
    (hor : orientQNum a b p = 0)
    (hx1 : qLe (qMin (qOfInt a.1) (qOfInt b.1)) p.1)
    (hx2 : qLe p.1 (qMax (qOfInt a.1) (qOfInt b.1))) :
    OnSeg (toQ a) (toQ b) p := by
  refine ⟨(qEq_orientQ_zero_iff a b p).mpr hor, hx1, hx2, ?_, ?_⟩
  · -- qMin a.2 b.2 <= p.2
    -- From orientQNum a b p = 0: (b.1 - a.1)*(p.2.num - a.2*p.2.den)*p.1.den = (b.2 - a.2)*(p.1.num - a.1*p.1.den)*p.2.den
    -- Also (b.1 - a.1)*(p.2.num - b.2*p.2.den)*p.1.den = (b.2 - a.2)*(p.1.num - b.1*p.1.den)*p.2.den
    unfold orientQNum at hor
    have h1 : (b.1 - a.1) * (p.2.num - a.2 * p.2.den) * p.1.den =
              (b.2 - a.2) * (p.1.num - a.1 * p.1.den) * p.2.den := by omega
    have h2 : (b.1 - a.1) * (p.2.num - b.2 * p.2.den) * p.1.den =
              (b.2 - a.2) * (p.1.num - b.1 * p.1.den) * p.2.den := by
      have hid : (b.1 - a.1) * (p.2.num - b.2 * p.2.den) * p.1.den =
          (b.1 - a.1) * (p.2.num - a.2 * p.2.den) * p.1.den - (b.1 - a.1) * (b.2 - a.2) * p.2.den * p.1.den := by
        rw [show p.2.num - b.2 * p.2.den = (p.2.num - a.2 * p.2.den) - (b.2 - a.2) * p.2.den by
          rw [Int.sub_mul]; omega]
        rw [Int.mul_sub, Int.sub_mul]; ac_rfl
      have hid2 : (b.2 - a.2) * (p.1.num - b.1 * p.1.den) * p.2.den =
          (b.2 - a.2) * (p.1.num - a.1 * p.1.den) * p.2.den - (b.1 - a.1) * (b.2 - a.2) * p.2.den * p.1.den := by
        rw [show p.1.num - b.1 * p.1.den = (p.1.num - a.1 * p.1.den) - (b.1 - a.1) * p.1.den by
          rw [Int.sub_mul]; omega]
        rw [Int.mul_sub, Int.sub_mul]; ac_rfl
      omega
    have hxd := p.1.hden
    have hyd := p.2.hden
    unfold qMin at hx1 ⊢; unfold qMax at hx2; unfold toQ; unfold qLe qOfInt at hx1 hx2 ⊢; dsimp at hx1 hx2 ⊢
    by_cases hax : a.1 ≤ b.1
    · simp [hax] at hx1 hx2
      have hpos : 0 < (b.1 - a.1) * p.1.den := Int.mul_pos (by omega) hxd
      by_cases hay : a.2 ≤ b.2
      · simp [hay]
        have hnn : 0 ≤ (b.2 - a.2) * (p.1.num - a.1 * p.1.den) * p.2.den :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have hnn' : 0 ≤ (b.1 - a.1) * p.1.den * (p.2.num - a.2 * p.2.den) := by
          have : (b.1 - a.1) * p.1.den * (p.2.num - a.2 * p.2.den) = (b.1 - a.1) * (p.2.num - a.2 * p.2.den) * p.1.den := by ac_rfl
          omega
        have := Int.nonneg_of_mul_nonneg_right hnn' hpos; omega
      · simp [hay]
        have hnn : 0 ≤ (a.2 - b.2) * (b.1 * p.1.den - p.1.num) * p.2.den :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have heq : (b.2 - a.2) * (p.1.num - b.1 * p.1.den) = (a.2 - b.2) * (b.1 * p.1.den - p.1.num) := by
          rw [show b.2 - a.2 = -(a.2 - b.2) by omega, show p.1.num - b.1 * p.1.den = -(b.1 * p.1.den - p.1.num) by omega, Int.neg_mul_neg]
        have hnn' : 0 ≤ (b.1 - a.1) * p.1.den * (p.2.num - b.2 * p.2.den) := by
          have : (b.1 - a.1) * p.1.den * (p.2.num - b.2 * p.2.den) = (b.1 - a.1) * (p.2.num - b.2 * p.2.den) * p.1.den := by ac_rfl
          rw [this, h2, heq]; exact hnn
        have := Int.nonneg_of_mul_nonneg_right hnn' hpos; omega
    · simp [hax] at hx1 hx2
      have hpos : 0 < (a.1 - b.1) * p.1.den := Int.mul_pos (by omega) hxd
      by_cases hay : a.2 ≤ b.2
      · simp [hay]
        have hnn : 0 ≤ (b.2 - a.2) * (a.1 * p.1.den - p.1.num) * p.2.den :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have hnn' : 0 ≤ (a.1 - b.1) * p.1.den * (p.2.num - a.2 * p.2.den) := by
          have hs1 : (a.1 - b.1) * p.1.den * (p.2.num - a.2 * p.2.den) = -((b.1 - a.1) * (p.2.num - a.2 * p.2.den) * p.1.den) := by
            rw [show b.1 - a.1 = -(a.1 - b.1) by omega, Int.neg_mul, Int.neg_mul, Int.neg_neg]; ac_rfl
          have hs2 : -((b.2 - a.2) * (p.1.num - a.1 * p.1.den) * p.2.den) = (b.2 - a.2) * (a.1 * p.1.den - p.1.num) * p.2.den := by
            rw [show p.1.num - a.1 * p.1.den = -(a.1 * p.1.den - p.1.num) by omega, Int.mul_neg, Int.neg_mul, Int.neg_neg]
          rw [hs1, h1, hs2]; exact hnn
        have := Int.nonneg_of_mul_nonneg_right hnn' hpos; omega
      · simp [hay]
        have hnn : 0 ≤ (a.2 - b.2) * (p.1.num - b.1 * p.1.den) * p.2.den :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have hnn' : 0 ≤ (a.1 - b.1) * p.1.den * (p.2.num - b.2 * p.2.den) := by
          have hs1 : (a.1 - b.1) * p.1.den * (p.2.num - b.2 * p.2.den) = -((b.1 - a.1) * (p.2.num - b.2 * p.2.den) * p.1.den) := by
            rw [show b.1 - a.1 = -(a.1 - b.1) by omega, Int.neg_mul, Int.neg_mul, Int.neg_neg]; ac_rfl
          have hs2 : -((b.2 - a.2) * (p.1.num - b.1 * p.1.den) * p.2.den) = (a.2 - b.2) * (p.1.num - b.1 * p.1.den) * p.2.den := by
            rw [show b.2 - a.2 = -(a.2 - b.2) by omega, Int.neg_mul, Int.neg_mul, Int.neg_neg]
          rw [hs1, h2, hs2]; exact hnn
        have := Int.nonneg_of_mul_nonneg_right hnn' hpos; omega
  · -- p.2 <= qMax a.2 b.2
    unfold orientQNum at hor
    have h1 : (b.1 - a.1) * (p.2.num - a.2 * p.2.den) * p.1.den =
              (b.2 - a.2) * (p.1.num - a.1 * p.1.den) * p.2.den := by omega
    have h2 : (b.1 - a.1) * (p.2.num - b.2 * p.2.den) * p.1.den =
              (b.2 - a.2) * (p.1.num - b.1 * p.1.den) * p.2.den := by
      have hid : (b.1 - a.1) * (p.2.num - b.2 * p.2.den) * p.1.den =
          (b.1 - a.1) * (p.2.num - a.2 * p.2.den) * p.1.den - (b.1 - a.1) * (b.2 - a.2) * p.2.den * p.1.den := by
        rw [show p.2.num - b.2 * p.2.den = (p.2.num - a.2 * p.2.den) - (b.2 - a.2) * p.2.den by
          rw [Int.sub_mul]; omega]
        rw [Int.mul_sub, Int.sub_mul]; ac_rfl
      have hid2 : (b.2 - a.2) * (p.1.num - b.1 * p.1.den) * p.2.den =
          (b.2 - a.2) * (p.1.num - a.1 * p.1.den) * p.2.den - (b.1 - a.1) * (b.2 - a.2) * p.2.den * p.1.den := by
        rw [show p.1.num - b.1 * p.1.den = (p.1.num - a.1 * p.1.den) - (b.1 - a.1) * p.1.den by
          rw [Int.sub_mul]; omega]
        rw [Int.mul_sub, Int.sub_mul]; ac_rfl
      omega
    have hxd := p.1.hden
    have hyd := p.2.hden
    unfold qMax at hx2 ⊢; unfold qMin at hx1; unfold toQ; unfold qLe qOfInt at hx1 hx2 ⊢; dsimp at hx1 hx2 ⊢
    by_cases hax : a.1 ≤ b.1
    · simp [hax] at hx1 hx2
      have hpos : 0 < (b.1 - a.1) * p.1.den := Int.mul_pos (by omega) hxd
      by_cases hay : a.2 ≤ b.2
      · simp [hay]
        have hnn : 0 ≤ (b.2 - a.2) * (b.1 * p.1.den - p.1.num) * p.2.den :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have hnn' : 0 ≤ (b.1 - a.1) * p.1.den * (b.2 * p.2.den - p.2.num) := by
          have hs1 : (b.1 - a.1) * p.1.den * (b.2 * p.2.den - p.2.num) = -((b.1 - a.1) * (p.2.num - b.2 * p.2.den) * p.1.den) := by
            rw [show p.2.num - b.2 * p.2.den = -(b.2 * p.2.den - p.2.num) by omega, Int.mul_neg, Int.neg_mul, Int.neg_neg]; ac_rfl
          have hs2 : -((b.2 - a.2) * (p.1.num - b.1 * p.1.den) * p.2.den) = (b.2 - a.2) * (b.1 * p.1.den - p.1.num) * p.2.den := by
            rw [show p.1.num - b.1 * p.1.den = -(b.1 * p.1.den - p.1.num) by omega, Int.mul_neg, Int.neg_mul, Int.neg_neg]
          rw [hs1, h2, hs2]; exact hnn
        have := Int.nonneg_of_mul_nonneg_right hnn' hpos; omega
      · simp [hay]
        have hnn : 0 ≤ (a.2 - b.2) * (p.1.num - a.1 * p.1.den) * p.2.den :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have hnn' : 0 ≤ (b.1 - a.1) * p.1.den * (a.2 * p.2.den - p.2.num) := by
          have hs1 : (b.1 - a.1) * p.1.den * (a.2 * p.2.den - p.2.num) = -((b.1 - a.1) * (p.2.num - a.2 * p.2.den) * p.1.den) := by
            rw [show p.2.num - a.2 * p.2.den = -(a.2 * p.2.den - p.2.num) by omega, Int.mul_neg, Int.neg_mul, Int.neg_neg]; ac_rfl
          have hs2 : -((b.2 - a.2) * (p.1.num - a.1 * p.1.den) * p.2.den) = (a.2 - b.2) * (p.1.num - a.1 * p.1.den) * p.2.den := by
            rw [show b.2 - a.2 = -(a.2 - b.2) by omega, Int.neg_mul, Int.neg_mul, Int.neg_neg]
          rw [hs1, h1, hs2]; exact hnn
        have := Int.nonneg_of_mul_nonneg_right hnn' hpos; omega
    · simp [hax] at hx1 hx2
      have hpos : 0 < (a.1 - b.1) * p.1.den := Int.mul_pos (by omega) hxd
      by_cases hay : a.2 ≤ b.2
      · simp [hay]
        have hnn : 0 ≤ (b.2 - a.2) * (p.1.num - b.1 * p.1.den) * p.2.den :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have hnn' : 0 ≤ (a.1 - b.1) * p.1.den * (b.2 * p.2.den - p.2.num) := by
          have hs1 : (a.1 - b.1) * p.1.den * (b.2 * p.2.den - p.2.num) = (b.1 - a.1) * (p.2.num - b.2 * p.2.den) * p.1.den := by
            rw [show b.1 - a.1 = -(a.1 - b.1) by omega, show p.2.num - b.2 * p.2.den = -(b.2 * p.2.den - p.2.num) by omega, Int.neg_mul_neg]; ac_rfl
          rw [hs1, h2]; exact hnn
        have := Int.nonneg_of_mul_nonneg_right hnn' hpos; omega
      · simp [hay]
        have hnn : 0 ≤ (a.2 - b.2) * (a.1 * p.1.den - p.1.num) * p.2.den :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        have hnn' : 0 ≤ (a.1 - b.1) * p.1.den * (a.2 * p.2.den - p.2.num) := by
          have hs1 : (a.1 - b.1) * p.1.den * (a.2 * p.2.den - p.2.num) = (b.1 - a.1) * (p.2.num - a.2 * p.2.den) * p.1.den := by
            rw [show b.1 - a.1 = -(a.1 - b.1) by omega, show p.2.num - a.2 * p.2.den = -(a.2 * p.2.den - p.2.num) by omega, Int.neg_mul_neg]; ac_rfl
          have hs2 : (b.2 - a.2) * (p.1.num - a.1 * p.1.den) = (a.2 - b.2) * (a.1 * p.1.den - p.1.num) := by
            rw [show b.2 - a.2 = -(a.2 - b.2) by omega, show p.1.num - a.1 * p.1.den = -(a.1 * p.1.den - p.1.num) by omega, Int.neg_mul_neg]
          rw [hs1, h1, hs2]; exact hnn
        have := Int.nonneg_of_mul_nonneg_right hnn' hpos; omega

/-- Every upper edge e >= 3m goes right-to-left with [edgeXL e, edgeXR e]. -/
theorem polyOf_upper_x_endpoints {m r : Nat} (hm : 3 ≤ m) (f : Code m) (e : Fin (4 * m + r))
    (he : 3 * m ≤ e.val) :
    (polyOf m r f (nextIdx e)).1 = edgeXL m r e ∧ (polyOf m r f e).1 = edgeXR m r e ∧
    edgeXL m r e < edgeXR m r e := by
  by_cases hlast : e.val + 1 = 4 * m + r
  · have hed := polyOf_edge_5 m r hm f e hlast
    rw [hed.1, hed.2]; unfold edgeXL edgeXR ptT ptW
    have hge : ¬ (e.val < 3 * m) := by omega
    simp [hge, hlast]; omega
  · have hed := polyOf_edge_4 m r f e he (by omega)
    rw [hed.1, hed.2]; unfold edgeXL edgeXR ptT
    have hge : ¬ (e.val < 3 * m) := by omega
    simp [hge, hlast]; unfold tPos; omega

/-- Every lower non-vertical edge e < 3m (e % 3 != 0) goes left-to-right with [edgeXL e, edgeXR e]. -/
theorem polyOf_lower_nonvert_x_endpoints {m r : Nat} (hm : 3 ≤ m) (f : Code m) (e : Fin (4 * m + r))
    (he : e.val < 3 * m) (h0 : e.val % 3 ≠ 0) :
    (polyOf m r f e).1 = edgeXL m r e ∧ (polyOf m r f (nextIdx e)).1 = edgeXR m r e ∧
    edgeXL m r e < edgeXR m r e := by
  by_cases h1 : e.val % 3 = 1
  · have hed := polyOf_edge_1 m r f e he h1
    rw [hed.1, hed.2]; unfold edgeXL edgeXR ptB ptW
    simp [he, h1]; omega
  · by_cases hlast : e.val + 1 = 3 * m
    · have hed := polyOf_edge_3 m r hm f e hlast
      rw [hed.1, hed.2]; unfold edgeXL edgeXR ptW ptT
      simp [he, h0, h1, hlast]; omega
    · have hed := polyOf_edge_2 m r f e (by omega) (by omega)
      rw [hed.1, hed.2]; unfold edgeXL edgeXR ptW
      simp [he, h0, h1, hlast]

/-- Existence of a unique upper edge e >= 3m with edgeXL e <= p.1 < edgeXR e for 0 <= p.1 < 2m + 1 + (M - 1). -/
theorem exists_unique_upper_edge {m r : Nat} (hm : 3 ≤ m) (p : QPt)
    (hx0 : qLe (qOfInt 0) p.1) (hxR : qLt p.1 (qOfInt (2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int)))) :
    ∃ e : Fin (4 * m + r), 3 * m ≤ e.val ∧
      qLe (qOfInt (edgeXL m r e)) p.1 ∧ qLt p.1 (qOfInt (edgeXR m r e)) ∧
      ∀ e' : Fin (4 * m + r), 3 * m ≤ e'.val →
        qLe (qOfInt (edgeXL m r e')) p.1 → qLt p.1 (qOfInt (edgeXR m r e')) → e' = e := by
  have hx0' : 0 ≤ p.1.num := by have := (qLe_toQ_iff 0 p.1).mp hx0; omega
  have hxR' : p.1.num < (2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int)) * p.1.den := by
    unfold qLt qOfInt at hxR; dsimp at hxR; omega
  have hden := p.1.hden
  -- Uniqueness helper for any two upper edges covering p.1:
  have huniq : ∀ e1 e2 : Fin (4 * m + r), 3 * m ≤ e1.val → 3 * m ≤ e2.val →
      qLe (qOfInt (edgeXL m r e1)) p.1 → qLt p.1 (qOfInt (edgeXR m r e1)) →
      qLe (qOfInt (edgeXL m r e2)) p.1 → qLt p.1 (qOfInt (edgeXR m r e2)) → e1 = e2 := by
    intro e1 e2 h1 h2 hl1 hr1 hl2 hr2
    have hl1' := (qLe_toQ_iff _ _).mp hl1
    have hl2' := (qLe_toQ_iff _ _).mp hl2
    have hr1' : p.1.num < edgeXR m r e1 * p.1.den := by unfold qLt qOfInt at hr1; dsimp at hr1; omega
    have hr2' : p.1.num < edgeXR m r e2 * p.1.den := by unfold qLt qOfInt at hr2; dsimp at hr2; omega
    have hlt1 : edgeXL m r e1 < edgeXR m r e2 :=
      Int.lt_of_mul_lt_mul_right (show edgeXL m r e1 * p.1.den < edgeXR m r e2 * p.1.den by omega) (by omega)
    have hlt2 : edgeXL m r e2 < edgeXR m r e1 :=
      Int.lt_of_mul_lt_mul_right (show edgeXL m r e2 * p.1.den < edgeXR m r e1 * p.1.den by omega) (by omega)
    unfold edgeXL edgeXR tPos at hlt1 hlt2
    have hge1 : ¬ (e1.val < 3 * m) := by omega
    have hge2 : ¬ (e2.val < 3 * m) := by omega
    by_cases ha : e1.val + 1 = 4 * m + r <;> by_cases hb : e2.val + 1 = 4 * m + r
    · ext; omega
    · simp [hge1, hge2, ha, hb] at hlt1 hlt2; omega
    · simp [hge1, hge2, ha, hb] at hlt1 hlt2; omega
    · simp [hge1, hge2, ha, hb] at hlt1 hlt2; ext; omega
  by_cases hlt2m1 : p.1.num < (2 * (m : Int) + 1) * p.1.den
  · refine ⟨⟨4 * m + r - 1, by omega⟩, by dsimp; omega, ?_, ?_, fun e' he' hl' hr' => huniq e' _ he' (by dsimp; omega) hl' hr' ?_ ?_⟩
    · unfold edgeXL; dsimp; have hge : ¬ (4 * m + r - 1 < 3 * m) := by omega
      have hlast : 4 * m + r - 1 + 1 = 4 * m + r := by omega
      simp [hge, hlast]; exact hx0
    · unfold edgeXR; dsimp; have hge : ¬ (4 * m + r - 1 < 3 * m) := by omega
      have hlast : 4 * m + r - 1 + 1 = 4 * m + r := by omega
      simp [hge, hlast]; unfold qLt qOfInt; dsimp; omega
    · unfold edgeXL; dsimp; have hge : ¬ (4 * m + r - 1 < 3 * m) := by omega
      have hlast : 4 * m + r - 1 + 1 = 4 * m + r := by omega
      simp [hge, hlast]; exact hx0
    · unfold edgeXR; dsimp; have hge : ¬ (4 * m + r - 1 < 3 * m) := by omega
      have hlast : 4 * m + r - 1 + 1 = 4 * m + r := by omega
      simp [hge, hlast]; unfold qLt qOfInt; dsimp; omega
  · -- 2m + 1 <= p.1 < 2m + 1 + (M - 1): let k = floor(p.1) - (2m + 1)
    let fl : Int := p.1.num / p.1.den
    have hfl_mul : fl * p.1.den ≤ p.1.num ∧ p.1.num < (fl + 1) * p.1.den := by
      have hmod := Int.mul_ediv_add_emod p.1.num p.1.den
      have hmod_ge : 0 ≤ p.1.num % p.1.den := Int.emod_nonneg p.1.num (by omega)
      have hmod_lt : p.1.num % p.1.den < p.1.den := Int.emod_lt_of_pos p.1.num hden
      have hcomm : p.1.den * (p.1.num / p.1.den) = fl * p.1.den := Int.mul_comm _ _
      rw [Int.add_mul, Int.one_mul]; omega
    have hfl_ge : 2 * (m : Int) + 1 ≤ fl := by
      have : (2 * (m : Int) + 1) * p.1.den < (fl + 1) * p.1.den := by omega
      have := Int.lt_of_mul_lt_mul_right this (by omega); omega
    have hfl_lt : fl < 2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int) := by
      have : fl * p.1.den < (2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int)) * p.1.den := by omega
      exact Int.lt_of_mul_lt_mul_right this (by omega)
    let j : Nat := (fl - (2 * (m : Int) + 1)).toNat
    have hj_val : (j : Int) = fl - (2 * (m : Int) + 1) := by omega
    have hj_lt : j < m + r - 1 := by omega
    let e0 : Fin (4 * m + r) := ⟨4 * m + r - 2 - j, by omega⟩
    have hge : ¬ (e0.val < 3 * m) := by dsimp [e0]; omega
    have hnl : ¬ (e0.val + 1 = 4 * m + r) := by dsimp [e0]; omega
    have htpos : tPos m r e0 = j + 1 := by unfold tPos; dsimp [e0]; omega
    have hXL : edgeXL m r e0 = fl := by
      unfold edgeXL; simp [hge, hnl, htpos]; omega
    have hXR : edgeXR m r e0 = fl + 1 := by
      unfold edgeXR; simp [hge, hnl, htpos]; omega
    have hl0 : qLe (qOfInt (edgeXL m r e0)) p.1 := by rw [hXL]; exact (qLe_toQ_iff _ _).mpr hfl_mul.1
    have hr0 : qLt p.1 (qOfInt (edgeXR m r e0)) := by rw [hXR]; unfold qLt qOfInt; dsimp; omega
    exact ⟨e0, by dsimp [e0]; omega, hl0, hr0, fun e' he' hl' hr' => huniq e' e0 he' (by dsimp [e0]; omega) hl' hr' hl0 hr0⟩

/-- Master positive ray-casting lemma: if 0 <= p.1 < 2m + 1 + (M - 1) and p is on or above every
    lower non-vertical edge spanning p.1 and on or below every upper edge spanning p.1, then InPoly P p! -/
theorem inPoly_of_between {m r : Nat} (hm : 3 ≤ m) (f : Code m) {p : QPt}
    (hx0 : qLe (qOfInt 0) p.1)
    (hxR : qLt p.1 (qOfInt (2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int))))
    (hLow : ∀ e : Fin (4 * m + r), e.val < 3 * m → e.val % 3 ≠ 0 →
      qLe (qOfInt (edgeXL m r e)) p.1 → qLt p.1 (qOfInt (edgeXR m r e)) →
      0 ≤ orientQNum (polyOf m r f e) (polyOf m r f (nextIdx e)) p)
    (hUp : ∀ e : Fin (4 * m + r), 3 * m ≤ e.val →
      qLe (qOfInt (edgeXL m r e)) p.1 → qLt p.1 (qOfInt (edgeXR m r e)) →
      0 ≤ orientQNum (polyOf m r f e) (polyOf m r f (nextIdx e)) p) :
    InPoly (polyOf m r f) p := by
  by_cases hbd : OnBoundary (polyOf m r f) p
  · exact Or.inl hbd
  · right
    refine ⟨hbd, ?_⟩
    obtain ⟨eTop, heTop, hlTop, hrTop, huniqTop⟩ := exists_unique_upper_edge hm p hx0 hxR
    have hrc : rayCount (polyOf m r f) p = 1 := by
      unfold rayCount
      apply countFin_eq_one_of_unique eTop
      · -- RayCrossesEdge holds for eTop
        have hep := polyOf_upper_x_endpoints hm f eTop heTop
        have hor_nn := hUp eTop heTop hlTop hrTop
        have hor_ne : orientQNum (polyOf m r f eTop) (polyOf m r f (nextIdx eTop)) p ≠ 0 := by
          intro hor0
          apply hbd
          refine ⟨eTop, onSeg_of_orient_zero_nonvert (by omega) hor0 ?_ ?_⟩
          · rw [hep.1, hep.2.1]; unfold qMin qLe qOfInt; dsimp
            have hnot : ¬ (edgeXR m r eTop ≤ edgeXL m r eTop) := by omega
            simp [hnot]; exact (qLe_toQ_iff _ _).mp hlTop
          · rw [hep.1, hep.2.1]; unfold qMax qLe qOfInt; dsimp
            have hnot : ¬ (edgeXR m r eTop ≤ edgeXL m r eTop) := by omega
            simp [hnot]; unfold qLt qOfInt at hrTop; dsimp at hrTop; omega
        have hcross : RayCrossesEdge (toQ (polyOf m r f eTop)) (toQ (polyOf m r f (nextIdx eTop))) p := by
          rw [rayCrosses_rtl_iff (by omega), hep.1, hep.2.1]
          exact ⟨hlTop, hrTop, by omega⟩
        simp [hcross]
      · -- RayCrossesEdge fails for all e != eTop
        intro e hne
        have hnot : ¬ RayCrossesEdge (toQ (polyOf m r f e)) (toQ (polyOf m r f (nextIdx e))) p := by
          by_cases heL : e.val < 3 * m
          · by_cases hm0 : e.val % 3 = 0
            · have hed := polyOf_edge_0 m r f e heL hm0
              rw [hed.1, hed.2]; exact not_rayCrosses_vert (by unfold ptW ptB; dsimp) p
            · have hep := polyOf_lower_nonvert_x_endpoints hm f e heL hm0
              rw [rayCrosses_ltr_iff (by omega), hep.1, hep.2.1]
              intro ⟨hl, hr, hneg⟩
              have := hLow e heL hm0 hl hr
              omega
          · have hep := polyOf_upper_x_endpoints hm f e (by omega)
            rw [rayCrosses_rtl_iff (by omega), hep.1, hep.2.1]
            intro ⟨hl, hr, _⟩
            exact hne (huniqTop e (by omega) hl hr)
        simp [hnot]
    rw [hrc]

/-- Master negative ray-casting lemma: if 0 < p.1 <= 2m - 1, p.2 < 0, p.1 is not an even integer 2i,
    and there is a lower non-vertical edge eBot spanning p.1 with orientQNum < 0 (and if p.1 = 2k+1
    then p.2 < y(W[2k+1])), then ¬ InPoly P p! -/
theorem not_inPoly_of_below_lower {m r : Nat} (hm : 3 ≤ m) (f : Code m) {p : QPt}
    (hx0 : qLt (qOfInt 0) p.1)
    (hxR : qLe p.1 (qOfInt (2 * (m : Int) - 1)))
    (hy_neg : qLt p.2 q0)
    (hnot_even : ∀ i : Nat, i < m → ¬ qEq p.1 (qOfInt (2 * (i : Int))))
    (eBot : Fin (4 * m + r)) (heBot : eBot.val < 3 * m) (heBot0 : eBot.val % 3 ≠ 0)
    (hlBot : qLe (qOfInt (edgeXL m r eBot)) p.1) (hrBot : qLt p.1 (qOfInt (edgeXR m r eBot)))
    (horBot : orientQNum (polyOf m r f eBot) (polyOf m r f (nextIdx eBot)) p < 0)
    (hodd : ∀ k : Nat, k < m → qEq p.1 (qOfInt (2 * (k : Int) + 1)) →
      qLt p.2 (qOfInt (ptW (2 * k + 1)).2)) :
    ¬ InPoly (polyOf m r f) p := by
  have hx0' : 0 < p.1.num := by unfold qLt qOfInt at hx0; dsimp at hx0; omega
  have hxR' : p.1.num ≤ (2 * (m : Int) - 1) * p.1.den := (qLe_of_toQ_iff _ _).mp hxR
  have hden := p.1.hden
  -- Step 1: p is NOT on the boundary!
  have hnbd : ¬ OnBoundary (polyOf m r f) p := by
    intro ⟨e, hon⟩
    by_cases heL : e.val < 3 * m
    · have hxe := onSeg_x_bounds hm f e hon
      have hxe1 := (qLe_toQ_iff _ _).mp hxe.1
      have hxe2 := (qLe_of_toQ_iff _ _).mp hxe.2
      by_cases hm0 : e.val % 3 = 0
      · -- Vertical edge at x = 2 * (e / 3)
        have hXL : edgeXL m r e = 2 * ((e.val / 3 : Nat) : Int) := by unfold edgeXL; simp [heL, hm0]
        have hXR : edgeXR m r e = 2 * ((e.val / 3 : Nat) : Int) := by unfold edgeXR; simp [heL, hm0]
        rw [hXL] at hxe1; rw [hXR] at hxe2
        exact hnot_even (e.val / 3) (by omega) (by
          unfold qEq qOfInt; dsimp
          rw [show (2 * ((e.val : Int) / 3)) = 2 * ((e.val / 3 : Nat) : Int) by omega]; omega)
      · -- Non-vertical lower edge e: compare with eBot!
        by_cases heq : e = eBot
        · rw [heq] at hon
          have := (qEq_orientQ_zero_iff _ _ _).mp hon.1
          omega
        · -- e != eBot, both non-vertical lower edges, and p.1 in [edgeXL e, edgeXR e] ∩ [edgeXL eBot, edgeXR eBot)
          -- The ONLY way they can overlap is p.1 = edgeXR e = edgeXL eBot!
          have hlB := (qLe_toQ_iff _ _).mp hlBot
          have hrB : p.1.num < edgeXR m r eBot * p.1.den := by unfold qLt qOfInt at hrBot; dsimp at hrBot; omega
          have hlt1 : edgeXL m r e < edgeXR m r eBot :=
            Int.lt_of_mul_lt_mul_right (show edgeXL m r e * p.1.den < edgeXR m r eBot * p.1.den by omega) (by omega)
          have hle2 : edgeXL m r eBot ≤ edgeXR m r e := Int.le_of_mul_le_mul_right (by omega) hden
          -- Since both are non-vertical lower edges and e != eBot, either e < eBot or e > eBot.
          -- For lower non-vertical edges, intervals are [0,1],[1,2],[2,3],[3,4],...,[2m-1, 2m+M]!
          -- So edgeXL e < edgeXR eBot and edgeXL eBot <= edgeXR e with e != eBot forces edgeXR e = edgeXL eBot!
          have htouch : edgeXR m r e = edgeXL m r eBot := by
            unfold edgeXL edgeXR at hlt1 hle2 ⊢
            simp [heL, heBot, hm0, heBot0] at hlt1 hle2 ⊢
            have hne_val : e.val ≠ eBot.val := fun h => heq (Fin.ext h)
            by_cases hm1 : e.val % 3 = 1 <;> by_cases hb1 : eBot.val % 3 = 1 <;>
            by_cases hel : e.val + 1 = 3 * m <;> by_cases hbl : eBot.val + 1 = 3 * m <;>
              simp [hm1, hb1, hel, hbl] at hlt1 hle2 ⊢ <;> omega
          have hpx : p.1.num = edgeXR m r e * p.1.den := by rw [htouch] at hxe2 ⊢; omega
          -- Check parity of edgeXR e: if even (2k), contradicts hnot_even; if odd (2k+1), contradicts hodd!
          by_cases hm1 : e.val % 3 = 1
          · -- e = 3k + 1: edgeXR e = 2k + 1, so p.1 = 2k + 1, and OnSeg forces p = W[2k+1], contradicting hodd!
            have hed := polyOf_edge_1 m r f e heL hm1
            have hXR : edgeXR m r e = 2 * ((e.val / 3 : Nat) : Int) + 1 := by unfold edgeXR; simp [heL, hm1]
            rw [hXR] at hpx
            have hpeq : qEq p.1 (qOfInt (2 * ((e.val / 3 : Nat) : Int) + 1)) := by
              unfold qEq qOfInt; dsimp
              rw [show (2 * ((e.val : Int) / 3) + 1) = 2 * ((e.val / 3 : Nat) : Int) + 1 by omega]; omega
            rw [hed.1, hed.2] at hon
            have hpW := onSeg_eq_right_of_x (by unfold ptB ptW; dsimp; omega) hon
              (by unfold ptW; dsimp; exact qEq_trans hpeq (by unfold qEq qOfInt; dsimp))
            have hltW := hodd (e.val / 3) (by omega) hpeq
            have hy_eq : p.2.num = (ptW (2 * (e.val / 3) + 1)).2 * p.2.den := by
              have := hpW.2; unfold toQ qEq qOfInt at this; dsimp at this; omega
            unfold qLt qOfInt at hltW; dsimp at hltW; omega
          · by_cases hel : e.val + 1 = 3 * m
            · -- e = 3m - 1 has edgeXL = 2m - 1, so edgeXL eBot = edgeXR e = 2m + M, contradicting p.1 <= 2m - 1!
              have hXR : edgeXR m r e = 2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int) := by
                unfold edgeXR; simp [heL, hm0, hm1, hel]
              rw [hXR] at hpx
              have : (2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int)) * p.1.den ≤ (2 * (m : Int) - 1) * p.1.den := by omega
              have := Int.le_of_mul_le_mul_right this hden; omega
            · -- e = 3k + 2 (k < m - 1): edgeXR e = 2(k + 1), contradicting hnot_even!
              have hXR : edgeXR m r e = 2 * (((e.val / 3 + 1 : Nat) : Int)) := by
                unfold edgeXR; simp [heL, hm0, hm1, hel]; omega
              rw [hXR] at hpx
              exact hnot_even (e.val / 3 + 1) (by omega) (by
                unfold qEq qOfInt; dsimp
                rw [show 2 * ((e.val : Int) / 3 + 1) = 2 * (((e.val / 3 + 1 : Nat) : Int)) by omega]; omega)
    · -- Upper edge: p.2 >= 0, contradicting hy_neg!
      have hnn := onSeg_upper_y_nonneg hm f e (by omega) hon
      exact not_qLt_of_qLe hnn hy_neg
  -- Step 2: rayCount = 2 (the unique crossing edges are eBot and eTop = 4m + r - 1)!
  intro hin
  rcases hin with hbd | ⟨_, hodd_rc⟩
  · exact hnbd hbd
  · let eTop : Fin (4 * m + r) := ⟨4 * m + r - 1, by omega⟩
    have hne_bt : eBot ≠ eTop := by intro h; have := congrArg Fin.val h; dsimp [eTop] at this; omega
    have hrc : rayCount (polyOf m r f) p = 2 := by
      unfold rayCount
      apply countFin_eq_two_of_unique_pair eBot eTop hne_bt
      · -- eBot crosses
        have hep := polyOf_lower_nonvert_x_endpoints hm f eBot heBot heBot0
        have hcross : RayCrossesEdge (toQ (polyOf m r f eBot)) (toQ (polyOf m r f (nextIdx eBot))) p := by
          rw [rayCrosses_ltr_iff (by omega), hep.1, hep.2.1]
          exact ⟨hlBot, hrBot, horBot⟩
        simp [hcross]
      · -- eTop = 4m + r - 1 (T[0] -> W[0]) crosses!
        have hed := polyOf_edge_5 m r hm f eTop (by dsimp [eTop]; omega)
        have hT0 : 0 < (ptT m r 0).2 := by
          have h1' := ptT_y_pos hm (show 0 < m + r by omega)
          have h2' := Int.mul_pos (show 0 < polyN m r by unfold polyN; omega) (show 0 < polyN m r by unfold polyN; omega)
          omega
        have horTop : 0 < orientQNum (ptT m r 0) (ptW 0) p := by
          unfold orientQNum ptT ptW; dsimp
          have hp2 : p.2.num < 0 := by unfold qLt q0 at hy_neg; dsimp at hy_neg; omega
          let X0 : Int := 2 * (m : Int) + 1
          let Y0 : Int := polyC m r * ((m + r : Nat) : Int)
          have hY0 : 0 < Y0 := by unfold ptT at hT0; dsimp at hT0; dsimp [Y0]; omega
          have hA : 0 < X0 * (-p.2.num) * p.1.den := Int.mul_pos (Int.mul_pos (by dsimp [X0]; omega) (by omega)) hden
          have hB : 0 < Y0 * p.1.num * p.2.den := Int.mul_pos (Int.mul_pos hY0 hx0') p.2.hden
          have hgoal : (-X0) * (p.2.num - Y0 * p.2.den) * p.1.den - (-Y0) * (p.1.num - X0 * p.1.den) * p.2.den =
              X0 * (-p.2.num) * p.1.den + Y0 * p.1.num * p.2.den := by
            have hL : (-X0) * (p.2.num - Y0 * p.2.den) * p.1.den =
                X0 * (-p.2.num) * p.1.den + X0 * Y0 * p.2.den * p.1.den := by
              rw [Int.neg_mul, Int.neg_mul, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_mul, Int.mul_assoc X0 Y0]
              omega
            have hR : (-Y0) * (p.1.num - X0 * p.1.den) * p.2.den =
                -(Y0 * p.1.num * p.2.den) + X0 * Y0 * p.2.den * p.1.den := by
              rw [Int.neg_mul, Int.neg_mul, Int.mul_sub, Int.sub_mul]
              have hc : Y0 * (X0 * p.1.den) * p.2.den = X0 * Y0 * p.2.den * p.1.den := by ac_rfl
              omega
            omega
          simp only [Int.add_zero, Int.zero_sub, Int.sub_zero]
          change 0 < (-X0) * (p.2.num - Y0 * p.2.den) * p.1.den - (-Y0) * (p.1.num - X0 * p.1.den) * p.2.den
          omega
        have hcross : RayCrossesEdge (toQ (polyOf m r f eTop)) (toQ (polyOf m r f (nextIdx eTop))) p := by
          rw [hed.1, hed.2, rayCrosses_rtl_iff (by unfold ptT ptW; dsimp; omega)]
          refine ⟨?_, ?_, horTop⟩
          · unfold ptW; dsimp; exact (qLe_toQ_iff 0 p.1).mpr (by omega)
          · unfold ptT qLt qOfInt; dsimp
            have : (2 * (m : Int) - 1) * p.1.den < (2 * (m : Int) + 1 + 0) * p.1.den :=
              Int.mul_lt_mul_of_pos_right (by omega) hden
            omega
        simp [hcross]
      · -- Every other edge e != eBot, e != eTop does NOT cross!
        intro e hne1 hne2
        have hnot : ¬ RayCrossesEdge (toQ (polyOf m r f e)) (toQ (polyOf m r f (nextIdx e))) p := by
          by_cases heL : e.val < 3 * m
          · by_cases hm0 : e.val % 3 = 0
            · have hed := polyOf_edge_0 m r f e heL hm0
              rw [hed.1, hed.2]; exact not_rayCrosses_vert (by unfold ptW ptB; dsimp) p
            · have hep := polyOf_lower_nonvert_x_endpoints hm f e heL hm0
              rw [rayCrosses_ltr_iff (by omega), hep.1, hep.2.1]
              intro ⟨hl, hr, _⟩
              -- Disjoint half-open intervals [edgeXL, edgeXR) for distinct lower non-vertical edges!
              have hl1 := (qLe_toQ_iff _ _).mp hl
              have hl2 := (qLe_toQ_iff _ _).mp hlBot
              have hr1 : p.1.num < edgeXR m r e * p.1.den := by unfold qLt qOfInt at hr; dsimp at hr; omega
              have hr2 : p.1.num < edgeXR m r eBot * p.1.den := by unfold qLt qOfInt at hrBot; dsimp at hrBot; omega
              have hlt1 : edgeXL m r e < edgeXR m r eBot :=
                Int.lt_of_mul_lt_mul_right (show edgeXL m r e * p.1.den < edgeXR m r eBot * p.1.den by omega) (by omega)
              have hlt2 : edgeXL m r eBot < edgeXR m r e :=
                Int.lt_of_mul_lt_mul_right (show edgeXL m r eBot * p.1.den < edgeXR m r e * p.1.den by omega) (by omega)
              have hne_val : e.val ≠ eBot.val := fun h => hne1 (Fin.ext h)
              unfold edgeXL edgeXR at hlt1 hlt2
              simp [heL, heBot, hm0, heBot0] at hlt1 hlt2
              by_cases hm1 : e.val % 3 = 1 <;> by_cases hb1 : eBot.val % 3 = 1 <;>
              by_cases hel : e.val + 1 = 3 * m <;> by_cases hbl : eBot.val + 1 = 3 * m <;>
                simp [hm1, hb1, hel, hbl] at hlt1 hlt2 <;> omega
          · -- Upper edge e != eTop has edgeXL >= 2m + 1 > 2m - 1 >= p.1!
            have hep := polyOf_upper_x_endpoints hm f e (by omega)
            rw [rayCrosses_rtl_iff (by omega), hep.1, hep.2.1]
            intro ⟨hl, _, _⟩
            have hnl : e.val + 1 ≠ 4 * m + r := by
              intro h; apply hne2; ext; dsimp [eTop]; omega
            have hXL : 2 * (m : Int) + 1 ≤ edgeXL m r e := by
              unfold edgeXL; simp [heL, hnl]; omega
            have hl' := (qLe_toQ_iff _ _).mp hl
            have : (2 * (m : Int) + 1) * p.1.den ≤ (2 * (m : Int) - 1) * p.1.den := by
              have := Int.mul_le_mul_of_nonneg_right hXL (by omega : 0 ≤ p.1.den); omega
            have := Int.le_of_mul_le_mul_right this hden; omega
        simp [hnot]
    rw [hrc] at hodd_rc
    omega

/-! #### Positive visibility (`targetAdj_imp_visible`) -/

theorem polyOf_val_W0 (m r : Nat) (f : Code m) (u : Fin (4 * m + r)) (hu : u.val < 3 * m) (h0 : u.val % 3 = 0) :
    polyOf m r f u = ptW (2 * (u.val / 3)) := by
  unfold polyOf wPos; simp [hu, h0]

theorem polyOf_val_W1 (m r : Nat) (f : Code m) (u : Fin (4 * m + r)) (hu : u.val < 3 * m) (h2 : u.val % 3 = 2) :
    polyOf m r f u = ptW (2 * (u.val / 3) + 1) := by
  unfold polyOf wPos; simp [hu, h2]

theorem polyOf_val_B (m r : Nat) (f : Code m) (u : Fin (4 * m + r)) (hu : u.val < 3 * m) (h1 : u.val % 3 = 1) :
    polyOf m r f u = ptB m r f (u.val / 3) := by
  unfold polyOf; simp [hu, h1]

theorem polyOf_val_T (m r : Nat) (f : Code m) (u : Fin (4 * m + r)) (hu : 3 * m ≤ u.val) :
    polyOf m r f u = ptT m r (tPos m r u) := by
  unfold polyOf; have hge : ¬ (u.val < 3 * m) := by omega
  simp [hge]

theorem ptW_y_le_of_le {a b : Nat} (hab : a ≤ b) : (ptW b).2 ≤ (ptW a).2 := by
  by_cases heq : a = b
  · rw [heq]; exact Int.le_refl _
  · unfold ptW; dsimp
    have := sq_lt_sq_of_lt (show (0 : Int) ≤ (a : Int) by omega) (show (a : Int) < (b : Int) by omega)
    omega

theorem orientQNum_lerp_nonneg_of (a b u v : Pt) {t : RatQ} (ht0 : qLe q0 t) (ht1 : qLe t q1)
    (hu : 0 ≤ orientI a b u) (hv : 0 ≤ orientI a b v) :
    0 ≤ orientQNum a b (lerpQ (toQ u) (toQ v) t) := by
  rw [orientQNum_lerp]
  have hd3 : 0 < t.den * t.den * t.den := Int.mul_pos (Int.mul_pos t.hden t.hden) t.hden
  unfold qLe q0 at ht0; unfold qLe q1 at ht1; dsimp at ht0 ht1
  have h1 := Int.mul_nonneg (show 0 ≤ t.den - t.num by omega) hu
  have h2 := Int.mul_nonneg (show 0 ≤ t.num by omega) hv
  exact Int.mul_nonneg (Int.le_of_lt hd3) (by omega)

theorem lerpQ_symm_ptEq (a b : Pt) (t : RatQ) :
    ptEq (lerpQ (toQ a) (toQ b) t) (lerpQ (toQ b) (toQ a) (qSub q1 t)) := by
  unfold ptEq qEq lerpQ toQ qOfInt qAdd qSub qMul q1; dsimp
  simp only [Int.one_mul, Int.mul_one]
  constructor
  · have h1 : (t.den - t.num) * a.1 * t.den + t.num * b.1 * t.den =
        t.den * ((t.den - t.num) * a.1 + t.num * b.1) := by
      rw [Int.mul_add, Int.mul_comm t.den ((t.den - t.num) * a.1), Int.mul_comm t.den (t.num * b.1)]
    have h2 : (t.den - (t.den - t.num)) * b.1 * t.den + (t.den - t.num) * a.1 * t.den =
        t.den * ((t.den - t.num) * a.1 + t.num * b.1) := by
      have : t.den - (t.den - t.num) = t.num := by omega
      rw [this, Int.mul_add, Int.mul_comm t.den ((t.den - t.num) * a.1), Int.mul_comm t.den (t.num * b.1), Int.add_comm]
    rw [h1, h2]
  · have h1 : (t.den - t.num) * a.2 * t.den + t.num * b.2 * t.den =
        t.den * ((t.den - t.num) * a.2 + t.num * b.2) := by
      rw [Int.mul_add, Int.mul_comm t.den ((t.den - t.num) * a.2), Int.mul_comm t.den (t.num * b.2)]
    have h2 : (t.den - (t.den - t.num)) * b.2 * t.den + (t.den - t.num) * a.2 * t.den =
        t.den * ((t.den - t.num) * a.2 + t.num * b.2) := by
      have : t.den - (t.den - t.num) = t.num := by omega
      rw [this, Int.mul_add, Int.mul_comm t.den ((t.den - t.num) * a.2), Int.mul_comm t.den (t.num * b.2), Int.add_comm]
    rw [h1, h2]

theorem orientQNum_mul_congr {a b : Pt} {p q : QPt} (hpq : ptEq p q) :
    orientQNum a b q * (p.1.den * p.2.den) = orientQNum a b p * (q.1.den * q.2.den) := by
  unfold orientQNum; have hx := hpq.1; have hy := hpq.2; unfold qEq at hx hy
  rw [Int.sub_mul _ _ (p.1.den * p.2.den), Int.sub_mul _ _ (q.1.den * q.2.den)]
  have h1 : (b.1 - a.1) * (q.2.num - a.2 * q.2.den) * q.1.den * (p.1.den * p.2.den) =
      (b.1 - a.1) * (p.2.num - a.2 * p.2.den) * p.1.den * (q.1.den * q.2.den) := by
    have hy' : (q.2.num - a.2 * q.2.den) * p.2.den = (p.2.num - a.2 * p.2.den) * q.2.den := by
      rw [Int.sub_mul, Int.sub_mul]
      have hc : a.2 * q.2.den * p.2.den = a.2 * p.2.den * q.2.den := by ac_rfl
      omega
    calc (b.1 - a.1) * (q.2.num - a.2 * q.2.den) * q.1.den * (p.1.den * p.2.den)
        = (b.1 - a.1) * ((q.2.num - a.2 * q.2.den) * p.2.den) * (p.1.den * q.1.den) := by ac_rfl
      _ = (b.1 - a.1) * ((p.2.num - a.2 * p.2.den) * q.2.den) * (p.1.den * q.1.den) := by rw [hy']
      _ = (b.1 - a.1) * (p.2.num - a.2 * p.2.den) * p.1.den * (q.1.den * q.2.den) := by ac_rfl
  have h2 : (b.2 - a.2) * (q.1.num - a.1 * q.1.den) * q.2.den * (p.1.den * p.2.den) =
      (b.2 - a.2) * (p.1.num - a.1 * p.1.den) * p.2.den * (q.1.den * q.2.den) := by
    have hx' : (q.1.num - a.1 * q.1.den) * p.1.den = (p.1.num - a.1 * p.1.den) * q.1.den := by
      rw [Int.sub_mul, Int.sub_mul]
      have hc : a.1 * q.1.den * p.1.den = a.1 * p.1.den * q.1.den := by ac_rfl
      omega
    calc (b.2 - a.2) * (q.1.num - a.1 * q.1.den) * q.2.den * (p.1.den * p.2.den)
        = (b.2 - a.2) * ((q.1.num - a.1 * q.1.den) * p.1.den) * (p.2.den * q.2.den) := by ac_rfl
      _ = (b.2 - a.2) * ((p.1.num - a.1 * p.1.den) * q.1.den) * (p.2.den * q.2.den) := by rw [hx']
      _ = (b.2 - a.2) * (p.1.num - a.1 * p.1.den) * p.2.den * (q.1.den * q.2.den) := by ac_rfl
  rw [h1, h2]

theorem onSeg_congr {a b : Pt} {p q : QPt} (hpq : ptEq p q) (h : OnSeg (toQ a) (toQ b) p) :
    OnSeg (toQ a) (toQ b) q := by
  have hx := hpq.1; have hy := hpq.2
  have hqLe_l : ∀ x y z : RatQ, qEq x y → qLe x z → qLe y z := by
    intro x y z hxy hxz
    unfold qEq qLe at *
    have h1 : y.num * z.den * x.den = x.num * z.den * y.den := by
      calc y.num * z.den * x.den = (y.num * x.den) * z.den := by ac_rfl
        _ = (x.num * y.den) * z.den := by rw [← hxy]
        _ = x.num * z.den * y.den := by ac_rfl
    have h2 : x.num * z.den * y.den ≤ z.num * x.den * y.den :=
      Int.mul_le_mul_of_nonneg_right hxz (Int.le_of_lt y.hden)
    have h3 : z.num * x.den * y.den = z.num * y.den * x.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right (by omega) x.hden
  have hqLe_r : ∀ x y z : RatQ, qEq y z → qLe x y → qLe x z := by
    intro x y z hyz hxy
    unfold qEq qLe at *
    have h1 : x.num * z.den * y.den ≤ y.num * x.den * z.den := by
      have := Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt z.hden)
      have hc : x.num * z.den * y.den = x.num * y.den * z.den := by ac_rfl
      omega
    have h2 : y.num * x.den * z.den = z.num * x.den * y.den := by
      calc y.num * x.den * z.den = (y.num * z.den) * x.den := by ac_rfl
        _ = (z.num * y.den) * x.den := by rw [hyz]
        _ = z.num * x.den * y.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right (by omega) y.hden
  refine ⟨?_, hqLe_r _ _ _ hx h.2.1, hqLe_l _ _ _ hx h.2.2.1, hqLe_r _ _ _ hy h.2.2.2.1, hqLe_l _ _ _ hy h.2.2.2.2⟩
  rw [qEq_orientQ_zero_iff]
  have hor0 := (qEq_orientQ_zero_iff a b p).mp h.1
  have hmul := orientQNum_mul_congr (a := a) (b := b) hpq
  rw [hor0, Int.zero_mul] at hmul
  exact int_eq_zero_of_mul_right (Int.ne_of_gt (Int.mul_pos p.1.hden p.2.hden)) hmul

theorem rayCrosses_congr {a b : Pt} {p q : QPt} (hpq : ptEq p q) :
    RayCrossesEdge (toQ a) (toQ b) p ↔ RayCrossesEdge (toQ a) (toQ b) q := by
  have hle_iff : ∀ z : Int, qLe (qOfInt z) p.1 ↔ qLe (qOfInt z) q.1 := by
    intro z; unfold qLe qOfInt; dsimp; have hx := hpq.1; unfold qEq at hx
    constructor <;> intro h
    · have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt q.1.hden)
      have h1 : z * q.1.den * p.1.den = z * p.1.den * q.1.den := by ac_rfl
      have h2 : p.1.num * 1 * q.1.den = q.1.num * 1 * p.1.den := by simp only [Int.mul_one]; exact hx
      exact Int.le_of_mul_le_mul_right (by omega) p.1.hden
    · have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt p.1.hden)
      have h1 : z * p.1.den * q.1.den = z * q.1.den * p.1.den := by ac_rfl
      have h2 : q.1.num * 1 * p.1.den = p.1.num * 1 * q.1.den := by simp only [Int.mul_one]; exact hx.symm
      exact Int.le_of_mul_le_mul_right (by omega) q.1.hden
  have hlt_iff : ∀ z : Int, qLt p.1 (qOfInt z) ↔ qLt q.1 (qOfInt z) := by
    intro z; unfold qLt qOfInt; dsimp; have hx := hpq.1; unfold qEq at hx
    constructor <;> intro h
    · have := Int.mul_lt_mul_of_pos_right h q.1.hden
      have h1 : q.1.num * 1 * p.1.den = p.1.num * 1 * q.1.den := by simp only [Int.mul_one]; exact hx.symm
      have h2 : z * q.1.den * p.1.den = z * p.1.den * q.1.den := by ac_rfl
      exact Int.lt_of_mul_lt_mul_right (show q.1.num * 1 * p.1.den < z * q.1.den * p.1.den by omega) (Int.le_of_lt p.1.hden)
    · have := Int.mul_lt_mul_of_pos_right h p.1.hden
      have h1 : p.1.num * 1 * q.1.den = q.1.num * 1 * p.1.den := by simp only [Int.mul_one]; exact hx
      have h2 : z * p.1.den * q.1.den = z * q.1.den * p.1.den := by ac_rfl
      exact Int.lt_of_mul_lt_mul_right (show p.1.num * 1 * q.1.den < z * p.1.den * q.1.den by omega) (Int.le_of_lt q.1.hden)
  have hor_mul := orientQNum_mul_congr (a := a) (b := b) hpq
  have hp_pos : 0 < p.1.den * p.2.den := Int.mul_pos p.1.hden p.2.hden
  have hq_pos : 0 < q.1.den * q.2.den := Int.mul_pos q.1.hden q.2.hden
  have hor_neg : orientQNum a b p < 0 ↔ orientQNum a b q < 0 := by
    constructor <;> intro h
    · by_cases hge : 0 ≤ orientQNum a b q
      · have h1 := Int.mul_nonneg hge (Int.le_of_lt hp_pos)
        have h2 := Int.mul_neg_of_neg_of_pos h hq_pos; omega
      · omega
    · by_cases hge : 0 ≤ orientQNum a b p
      · have h1 := Int.mul_nonneg hge (Int.le_of_lt hq_pos)
        have h2 := Int.mul_neg_of_neg_of_pos h hp_pos; omega
      · omega
  have hor_pos : 0 < orientQNum a b p ↔ 0 < orientQNum a b q := by
    constructor <;> intro h
    · by_cases hle : orientQNum a b q ≤ 0
      · have h1 := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hp_pos)
        have h2 := Int.mul_pos h hq_pos; omega
      · omega
    · by_cases hle : orientQNum a b p ≤ 0
      · have h1 := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hq_pos)
        have h2 := Int.mul_pos h hp_pos; omega
      · omega
  by_cases hlt : a.1 < b.1
  · rw [rayCrosses_ltr_iff hlt, rayCrosses_ltr_iff hlt, hle_iff, hlt_iff, hor_neg]
  · by_cases hgt : b.1 < a.1
    · rw [rayCrosses_rtl_iff hgt, rayCrosses_rtl_iff hgt, hle_iff, hlt_iff, hor_pos]
    · have heq : a.1 = b.1 := by omega
      constructor <;> intro h <;> exfalso <;> exact not_rayCrosses_vert heq _ h

theorem inPoly_congr {n : Nat} {P : Fin n → Pt} {p q : QPt} (hpq : ptEq p q) (h : InPoly P p) :
    InPoly P q := by
  have hbd_iff : OnBoundary P p ↔ OnBoundary P q := by
    constructor <;> intro ⟨i, hi⟩
    · exact ⟨i, onSeg_congr hpq hi⟩
    · exact ⟨i, onSeg_congr ⟨qEq_symm hpq.1, qEq_symm hpq.2⟩ hi⟩
  have hrc_eq : rayCount P p = rayCount P q := by
    unfold rayCount
    congr 1; funext i
    by_cases hc : RayCrossesEdge (toQ (P i)) (toQ (P (nextIdx i))) p
    · have hc' := (rayCrosses_congr hpq).mp hc; simp [hc, hc']
    · have hc' : ¬ RayCrossesEdge (toQ (P i)) (toQ (P (nextIdx i))) q := fun h' => hc ((rayCrosses_congr hpq).mpr h')
      simp [hc, hc']
  rcases h with hbd | ⟨hnbd, hrc⟩
  · exact Or.inl (hbd_iff.mp hbd)
  · exact Or.inr ⟨fun h => hnbd (hbd_iff.mpr h), by rw [← hrc_eq]; exact hrc⟩

theorem visible_symm {n : Nat} {P : Fin n → Pt} {u v : Fin n} (h : Visible P u v) : Visible P v u := by
  refine ⟨fun heq => h.1 heq.symm, fun t ht0 ht1 => ?_⟩
  let t' := qSub q1 t
  have ht'0 : qLe q0 t' := by unfold qLe q1 at ht1; dsimp [t']; unfold qLe q0 qSub q1; dsimp at ht1 ⊢; omega
  have ht'1 : qLe t' q1 := by unfold qLe q0 at ht0; dsimp [t']; unfold qLe qSub q1; dsimp at ht0 ⊢; omega
  have hin := h.2 t' ht'0 ht'1
  have hsym := lerpQ_symm_ptEq (P v) (P u) t
  exact inPoly_congr ⟨qEq_symm hsym.1, qEq_symm hsym.2⟩ hin

theorem lerpQ_onSeg_self (a b : Pt) {t : RatQ} (ht0 : qLe q0 t) (ht1 : qLe t q1) :
    OnSeg (toQ a) (toQ b) (lerpQ (toQ a) (toQ b) t) := by
  have hor : orientQNum a b (lerpQ (toQ a) (toQ b) t) = 0 := by
    rw [orientQNum_lerp]
    have ha : orientI a b a = 0 := by unfold orientI; omega
    have hb : orientI a b b = 0 := by unfold orientI; rw [Int.mul_comm (b.1 - a.1) (b.2 - a.2)]; omega
    rw [ha, hb]; simp
  unfold qLe q0 at ht0; unfold qLe q1 at ht1; dsimp at ht0 ht1
  have ht0' : 0 ≤ t.num := by omega
  have ht1' : t.num ≤ t.den := by omega
  have hlin_lo : ∀ x y : Int, x ≤ y → x * t.den ≤ (t.den - t.num) * x + t.num * y := by
    intro x y hxy
    have := Int.mul_le_mul_of_nonneg_left hxy ht0'
    rw [Int.sub_mul, Int.mul_comm t.den x]; omega
  have hlin_lo2 : ∀ x y : Int, y ≤ x → y * t.den ≤ (t.den - t.num) * x + t.num * y := by
    intro x y hyx
    have h1 := Int.mul_le_mul_of_nonneg_left hyx (show 0 ≤ t.den - t.num by omega)
    rw [Int.sub_mul] at h1; rw [Int.mul_comm y t.den]; omega
  have hlin_hi : ∀ x y : Int, x ≤ y → (t.den - t.num) * x + t.num * y ≤ y * t.den := by
    intro x y hxy
    have h1 := Int.mul_le_mul_of_nonneg_left hxy (show 0 ≤ t.den - t.num by omega)
    rw [Int.sub_mul, Int.sub_mul] at h1; rw [Int.sub_mul, Int.mul_comm y t.den]; omega
  have hlin_hi2 : ∀ x y : Int, y ≤ x → (t.den - t.num) * x + t.num * y ≤ x * t.den := by
    intro x y hyx
    have := Int.mul_le_mul_of_nonneg_left hyx ht0'
    rw [Int.sub_mul, Int.mul_comm t.den x]; omega
  refine ⟨(qEq_orientQ_zero_iff a b _).mpr hor, ?_, ?_, ?_, ?_⟩
  · by_cases hab : a.1 ≤ b.1
    · have hm : qMin (toQ a).1 (toQ b).1 = qOfInt a.1 := by unfold qMin toQ qLe qOfInt; dsimp; simp [hab]
      rw [hm, lerpQ_x_int_qLe]; exact hlin_lo a.1 b.1 hab
    · have hm : qMin (toQ a).1 (toQ b).1 = qOfInt b.1 := by unfold qMin toQ qLe qOfInt; dsimp; simp [hab]
      rw [hm, lerpQ_x_int_qLe]; exact hlin_lo2 a.1 b.1 (by omega)
  · by_cases hab : a.1 ≤ b.1
    · have hm : qMax (toQ a).1 (toQ b).1 = qOfInt b.1 := by unfold qMax toQ qLe qOfInt; dsimp; simp [hab]
      rw [hm, lerpQ_x_qLe_int]; exact hlin_hi a.1 b.1 hab
    · have hm : qMax (toQ a).1 (toQ b).1 = qOfInt a.1 := by unfold qMax toQ qLe qOfInt; dsimp; simp [hab]
      rw [hm, lerpQ_x_qLe_int]; exact hlin_hi2 a.1 b.1 (by omega)
  · have hly : ∀ z : Int, qLe (qOfInt z) (lerpQ (toQ a) (toQ b) t).2 ↔
        z * t.den ≤ (t.den - t.num) * a.2 + t.num * b.2 := by
      intro z; unfold qLe lerpQ toQ qOfInt qAdd qSub qMul q1; dsimp
      simp only [Int.one_mul, Int.mul_one]
      have h1 : (t.den - t.num) * a.2 * t.den + t.num * b.2 * t.den =
          t.den * ((t.den - t.num) * a.2 + t.num * b.2) := by
        rw [Int.mul_add, Int.mul_comm t.den ((t.den - t.num) * a.2), Int.mul_comm t.den (t.num * b.2)]
      have h2 : z * (t.den * t.den) = t.den * (z * t.den) := by ac_rfl
      rw [h1, h2]
      constructor
      · intro h; exact Int.le_of_mul_le_mul_left h t.hden
      · intro h; exact Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt t.hden)
    by_cases hab : a.2 ≤ b.2
    · have hm : qMin (toQ a).2 (toQ b).2 = qOfInt a.2 := by unfold qMin toQ qLe qOfInt; dsimp; simp [hab]
      rw [hm, hly]; exact hlin_lo a.2 b.2 hab
    · have hm : qMin (toQ a).2 (toQ b).2 = qOfInt b.2 := by unfold qMin toQ qLe qOfInt; dsimp; simp [hab]
      rw [hm, hly]; exact hlin_lo2 a.2 b.2 (by omega)
  · have hly : ∀ z : Int, qLe (lerpQ (toQ a) (toQ b) t).2 (qOfInt z) ↔
        (t.den - t.num) * a.2 + t.num * b.2 ≤ z * t.den := by
      intro z; unfold qLe lerpQ toQ qOfInt qAdd qSub qMul q1; dsimp
      simp only [Int.one_mul, Int.mul_one]
      have h1 : (t.den - t.num) * a.2 * t.den + t.num * b.2 * t.den =
          t.den * ((t.den - t.num) * a.2 + t.num * b.2) := by
        rw [Int.mul_add, Int.mul_comm t.den ((t.den - t.num) * a.2), Int.mul_comm t.den (t.num * b.2)]
      have h2 : z * (t.den * t.den) = t.den * (z * t.den) := by ac_rfl
      rw [h1, h2]
      constructor
      · intro h; exact Int.le_of_mul_le_mul_left h t.hden
      · intro h; exact Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt t.hden)
    by_cases hab : a.2 ≤ b.2
    · have hm : qMax (toQ a).2 (toQ b).2 = qOfInt b.2 := by unfold qMax toQ qLe qOfInt; dsimp; simp [hab]
      rw [hm, hly]; exact hlin_hi a.2 b.2 hab
    · have hm : qMax (toQ a).2 (toQ b).2 = qOfInt a.2 := by unfold qMax toQ qLe qOfInt; dsimp; simp [hab]
      rw [hm, hly]; exact hlin_hi2 a.2 b.2 (by omega)

theorem visible_of_edge {n : Nat} (hn : 2 ≤ n) (P : Fin n → Pt) (e : Fin n) :
    Visible P e (nextIdx e) := by
  refine ⟨?_, fun t ht0 ht1 => Or.inl ⟨e, lerpQ_onSeg_self (P e) (P (nextIdx e)) ht0 ht1⟩⟩
  intro h; have := congrArg Fin.val h; unfold nextIdx at this; dsimp at this
  by_cases hl : e.val + 1 = n
  · rw [hl, Nat.mod_self] at this; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at this; omega

/-- Helper: every vertex of polyOf lies on or below every upper edge (orientI >= 0). -/
theorem polyOf_vertex_below_upper {m r : Nat} (hm : 3 ≤ m) (f : Code m)
    (e u : Fin (4 * m + r)) (he : 3 * m ≤ e.val) :
    0 ≤ orientI (polyOf m r f e) (polyOf m r f (nextIdx e)) (polyOf m r f u) := by
  have hor_flip : ∀ a b c : Pt, orientI a b c = -orientI b a c := by
    intro a b c; unfold orientI
    have ha : (b.1 - a.1) * (c.2 - a.2) = (b.1 - a.1) * (c.2 - b.2) + (b.1 - a.1) * (b.2 - a.2) := by
      rw [← Int.mul_add]; congr 1; omega
    have hb : (b.2 - a.2) * (c.1 - a.1) = (b.2 - a.2) * (c.1 - b.1) + (b.2 - a.2) * (b.1 - a.1) := by
      rw [← Int.mul_add]; congr 1; omega
    have hc : (b.1 - a.1) * (b.2 - a.2) = (b.2 - a.2) * (b.1 - a.1) := Int.mul_comm _ _
    have hd : (a.1 - b.1) * (c.2 - b.2) = -((b.1 - a.1) * (c.2 - b.2)) := by
      rw [show a.1 - b.1 = -(b.1 - a.1) by omega, Int.neg_mul]
    have he' : (a.2 - b.2) * (c.1 - b.1) = -((b.2 - a.2) * (c.1 - b.1)) := by
      rw [show a.2 - b.2 = -(b.2 - a.2) by omega, Int.neg_mul]
    omega
  by_cases hlast : e.val + 1 = 4 * m + r
  · have hed := polyOf_edge_5 m r hm f e hlast
    rw [hed.1, hed.2, hor_flip]
    have := orientI_W0_T0_le hm f u; omega
  · have hed := polyOf_edge_4 m r f e he (by omega)
    rw [hed.1, hed.2, hor_flip]
    let j := tPos m r e - 1
    have htj : j + 1 < m + r := by dsimp [j]; unfold tPos; omega
    have hteq : tPos m r e = j + 1 := by dsimp [j]; unfold tPos; omega
    have hteq2 : tPos m r e - 1 = j := rfl
    rw [hteq2, hteq]
    have := orientI_Tj_Tsucc_le hm htj f u; omega

/-- Helper: if p.1 < 2i + 1 and p.2 >= W[2i+1].2, then 0 <= orientQNum B[i] W[2i+1] p. -/
theorem orientQNum_B_W_nonneg_of_y_ge {m r : Nat} (hm : 3 ≤ m) (f : Code m) {i : Nat} (hi : i < m)
    {p : QPt} (hx : qLt p.1 (qOfInt (2 * (i : Int) + 1)))
    (hy : qLe (qOfInt (ptW (2 * i + 1)).2) p.2) :
    0 ≤ orientQNum (ptB m r f i) (ptW (2 * i + 1)) p := by
  have hx' : p.1.num < (2 * (i : Int) + 1) * p.1.den := by unfold qLt qOfInt at hx; dsimp at hx; omega
  have hy' : (ptW (2 * i + 1)).2 * p.2.den ≤ p.2.num := (qLe_toQ_iff _ _).mp hy
  have hs := @pocketSlope_pos m r hm f i hi
  unfold orientQNum ptB; dsimp
  have hwx : (ptW (2 * i + 1)).1 = 2 * (i : Int) + 1 := by unfold ptW; dsimp
  rw [hwx]
  have h1 : 0 ≤ (p.2.num - (ptW (2 * i + 1)).2 * p.2.den) * p.1.den :=
    Int.mul_nonneg (by omega) (Int.le_of_lt p.1.hden)
  have h2 : 0 < pocketSlope m r f i * ((2 * (i : Int) + 1) * p.1.den - p.1.num) * p.2.den :=
    Int.mul_pos (Int.mul_pos hs (by omega)) p.2.hden
  have hid : (2 * (i : Int) + 1 - 2 * (i : Int)) *
      (p.2.num - ((ptW (2 * i + 1)).2 - pocketSlope m r f i) * p.2.den) * p.1.den -
      ((ptW (2 * i + 1)).2 - ((ptW (2 * i + 1)).2 - pocketSlope m r f i)) *
      (p.1.num - 2 * (i : Int) * p.1.den) * p.2.den =
      (p.2.num - (ptW (2 * i + 1)).2 * p.2.den) * p.1.den +
      pocketSlope m r f i * ((2 * (i : Int) + 1) * p.1.den - p.1.num) * p.2.den := by
    have ha : (2 * (i : Int) + 1 - 2 * (i : Int)) = 1 := by omega
    have hb : ((ptW (2 * i + 1)).2 - ((ptW (2 * i + 1)).2 - pocketSlope m r f i)) = pocketSlope m r f i := by omega
    rw [ha, hb, Int.one_mul, Int.sub_mul ((ptW (2 * i + 1)).2) (pocketSlope m r f i) p.2.den]
    rw [show p.2.num - ((ptW (2 * i + 1)).2 * p.2.den - pocketSlope m r f i * p.2.den) =
        (p.2.num - (ptW (2 * i + 1)).2 * p.2.den) + pocketSlope m r f i * p.2.den by omega]
    have hd : (2 * (i : Int) + 1) * p.1.den = 2 * (i : Int) * p.1.den + p.1.den := by rw [Int.add_mul, Int.one_mul]
    rw [hd, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_add, Int.sub_mul, Int.add_mul]
    have hc : pocketSlope m r f i * p.2.den * p.1.den = pocketSlope m r f i * p.1.den * p.2.den := by ac_rfl
    omega
  omega

/-- Helper: if 2i + 1 <= p.1 and p.2 >= W[2i+1].2, then 0 <= orientQNum W[2i+1] W[2i+2] p. -/
theorem orientQNum_Wstep_nonneg_of_y_ge (i : Nat) {p : QPt}
    (hx : qLe (qOfInt (2 * (i : Int) + 1)) p.1)
    (hy : qLe (qOfInt (ptW (2 * i + 1)).2) p.2) :
    0 ≤ orientQNum (ptW (2 * i + 1)) (ptW (2 * i + 2)) p := by
  have hx' : (2 * (i : Int) + 1) * p.1.den ≤ p.1.num := (qLe_toQ_iff _ _).mp hx
  have hy' : (ptW (2 * i + 1)).2 * p.2.den ≤ p.2.num := (qLe_toQ_iff _ _).mp hy
  have hdec : (ptW (2 * i + 2)).2 < (ptW (2 * i + 1)).2 := by
    simpa [Nat.add_assoc] using ptW_y_strict_dec (2 * i + 1)
  unfold orientQNum
  have hx1 : (ptW (2 * i + 1)).1 = 2 * (i : Int) + 1 := by unfold ptW; dsimp
  have hx2 : (ptW (2 * i + 2)).1 = 2 * (i : Int) + 2 := by unfold ptW; dsimp
  rw [hx1, hx2]
  have h1 : 0 ≤ (p.2.num - (ptW (2 * i + 1)).2 * p.2.den) * p.1.den :=
    Int.mul_nonneg (by omega) (Int.le_of_lt p.1.hden)
  have h2 : 0 ≤ ((ptW (2 * i + 1)).2 - (ptW (2 * i + 2)).2) * (p.1.num - (2 * (i : Int) + 1) * p.1.den) * p.2.den :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.le_of_lt p.2.hden)
  have ha : (2 * (i : Int) + 2 - (2 * (i : Int) + 1)) = 1 := by omega
  have hb : ((ptW (2 * i + 2)).2 - (ptW (2 * i + 1)).2) = -((ptW (2 * i + 1)).2 - (ptW (2 * i + 2)).2) := by omega
  rw [ha, hb, Int.one_mul, Int.neg_mul, Int.neg_mul]; omega

/-- Helper: if u or v is T[M-1] (index 3*m) and p.1 = 2m + 1 + (M - 1), then p is on boundary! -/
theorem inPoly_of_max_x {m r : Nat} (hm : 3 ≤ m) (f : Code m) {u v : Fin (4 * m + r)}
    {t : RatQ} (ht0 : qLe q0 t) (ht1 : qLe t q1)
    (hmax : ¬ qLt (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1
                  (qOfInt (2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int)))) :
    InPoly (polyOf m r f) (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t) := by
  let xmax : Int := 2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int)
  have hle_max : ∀ w : Fin (4 * m + r), (polyOf m r f w).1 ≤ xmax := by
    intro w
    by_cases hwL : w.val < 3 * m
    · by_cases hm0 : w.val % 3 = 0
      · rw [polyOf_val_W0 m r f w hwL hm0]; unfold ptW; dsimp [xmax]; omega
      · by_cases hm1 : w.val % 3 = 1
        · rw [polyOf_val_B m r f w hwL hm1]; unfold ptB; dsimp [xmax]; omega
        · rw [polyOf_val_W1 m r f w hwL (by omega)]; unfold ptW; dsimp [xmax]; omega
    · rw [polyOf_val_T m r f w (by omega)]; unfold ptT tPos; dsimp [xmax]; omega
  have heq_Tlast : ∀ w : Fin (4 * m + r), (polyOf m r f w).1 = xmax → w = ⟨3 * m, by omega⟩ := by
    intro w hw
    by_cases hwL : w.val < 3 * m
    · exfalso
      by_cases hm0 : w.val % 3 = 0
      · rw [polyOf_val_W0 m r f w hwL hm0] at hw; unfold ptW at hw; dsimp [xmax] at hw; omega
      · by_cases hm1 : w.val % 3 = 1
        · rw [polyOf_val_B m r f w hwL hm1] at hw; unfold ptB at hw; dsimp [xmax] at hw; omega
        · rw [polyOf_val_W1 m r f w hwL (by omega)] at hw; unfold ptW at hw; dsimp [xmax] at hw; omega
    · rw [polyOf_val_T m r f w (by omega)] at hw; unfold ptT tPos at hw; dsimp [xmax] at hw
      ext; dsimp; omega
  have hge : qLe (qOfInt xmax) (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1 := by
    unfold qLt at hmax; unfold qLe; dsimp [xmax] at hmax ⊢; omega
  have hge' := (lerpQ_x_int_qLe _ _ _ _).mp hge
  have hu_le := hle_max u
  have hv_le := hle_max v
  unfold qLe q0 at ht0; unfold qLe q1 at ht1; dsimp at ht0 ht1
  have h1 := Int.mul_le_mul_of_nonneg_left hu_le (show 0 ≤ t.den - t.num by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left hv_le (show 0 ≤ t.num by omega)
  have hsum : (t.den - t.num) * xmax + t.num * xmax = xmax * t.den := by
    rw [← Int.add_mul, show t.den - t.num + t.num = t.den by omega, Int.mul_comm]
  have h_eq : (t.den - t.num) * (xmax - (polyOf m r f u).1) + t.num * (xmax - (polyOf m r f v).1) = 0 := by
    rw [Int.mul_sub, Int.mul_sub]; omega
  have ha_nn : 0 ≤ (t.den - t.num) * (xmax - (polyOf m r f u).1) :=
    Int.mul_nonneg (by omega) (by omega)
  have hb_nn : 0 ≤ t.num * (xmax - (polyOf m r f v).1) :=
    Int.mul_nonneg (by omega) (by omega)
  -- Either t.num = 0 (p = P u, on boundary!) or t.num = t.den (p = P v, on boundary!)
  -- or both (P u).1 = xmax and (P v).1 = xmax (so u = v = 3m, p = P u, on boundary!)
  have hvert_bd : ∀ w : Fin (4 * m + r), OnBoundary (polyOf m r f) (toQ (polyOf m r f w)) := by
    intro w; refine ⟨w, ?_⟩
    have h0 := lerpQ_onSeg_self (polyOf m r f w) (polyOf m r f (nextIdx w)) (qLe_refl q0) (by unfold qLe q0 q1; dsimp; omega)
    have hpeq : ptEq (lerpQ (toQ (polyOf m r f w)) (toQ (polyOf m r f (nextIdx w))) q0) (toQ (polyOf m r f w)) := by
      unfold ptEq qEq lerpQ toQ q0 q1 qAdd qSub qMul qOfInt; dsimp; omega
    exact onSeg_congr hpeq h0
  by_cases ht0_eq : t.num = 0
  · have hpeq : ptEq (toQ (polyOf m r f u)) (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t) := by
      unfold ptEq qEq lerpQ toQ qAdd qSub qMul q1 qOfInt; dsimp
      rw [ht0_eq]; simp only [Int.zero_mul, Int.add_zero, Int.sub_zero, Int.one_mul, Int.mul_one]
      constructor <;> ac_rfl
    exact inPoly_congr hpeq (Or.inl (hvert_bd u))
  · by_cases ht1_eq : t.num = t.den
    · have hpeq : ptEq (toQ (polyOf m r f v)) (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t) := by
        unfold ptEq qEq lerpQ toQ qAdd qSub qMul q1 qOfInt; dsimp
        rw [ht1_eq]; simp only [Int.one_mul, Int.mul_one, Int.sub_self, Int.zero_mul, Int.zero_add]
        constructor <;> ac_rfl
      exact inPoly_congr hpeq (Or.inl (hvert_bd v))
    · -- 0 < t.num < t.den => both u and v equal ⟨3*m, _⟩, so P u = P v and lerpQ = P u!
      have hu_eq : xmax - (polyOf m r f u).1 = 0 :=
        int_eq_zero_of_mul_left (show t.den - t.num ≠ 0 by omega) (by omega)
      have hv_eq : xmax - (polyOf m r f v).1 = 0 :=
        int_eq_zero_of_mul_left (show t.num ≠ 0 by omega) (by omega)
      have huv : u = v := (heq_Tlast u (by omega)).trans (heq_Tlast v (by omega)).symm
      rw [huv]
      have hpeq : ptEq (toQ (polyOf m r f v)) (lerpQ (toQ (polyOf m r f v)) (toQ (polyOf m r f v)) t) := by
        unfold ptEq qEq lerpQ toQ qAdd qSub qMul q1 qOfInt; dsimp
        simp only [Int.one_mul, Int.mul_one]
        constructor
        · rw [← Int.add_mul, ← Int.add_mul, show t.den - t.num + t.num = t.den by omega]; ac_rfl
        · rw [← Int.add_mul, ← Int.add_mul, show t.den - t.num + t.num = t.den by omega]; ac_rfl
      exact inPoly_congr hpeq (Or.inl (hvert_bd v))

/-- Helper: every vertex has 0 <= x, so lerpQ has 0 <= p.1. -/
theorem polyOf_lerp_x_nonneg {m r : Nat} (f : Code m) (u v : Fin (4 * m + r))
    {t : RatQ} (ht0 : qLe q0 t) (ht1 : qLe t q1) :
    qLe (qOfInt 0) (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1 := by
  have hx_nn : ∀ w : Fin (4 * m + r), 0 ≤ (polyOf m r f w).1 := by
    intro w
    by_cases hwL : w.val < 3 * m
    · by_cases hm0 : w.val % 3 = 0
      · rw [polyOf_val_W0 m r f w hwL hm0]; unfold ptW; dsimp; omega
      · by_cases hm1 : w.val % 3 = 1
        · rw [polyOf_val_B m r f w hwL hm1]; unfold ptB; dsimp; omega
        · rw [polyOf_val_W1 m r f w hwL (by omega)]; unfold ptW; dsimp; omega
    · rw [polyOf_val_T m r f w (by omega)]; unfold ptT; dsimp; omega
  rw [lerpQ_x_int_qLe]
  unfold qLe q0 at ht0; unfold qLe q1 at ht1; dsimp at ht0 ht1
  have h1 := Int.mul_nonneg (show 0 ≤ t.den - t.num by omega) (hx_nn u)
  have h2 := Int.mul_nonneg (show 0 ≤ t.num by omega) (hx_nn v)
  omega

theorem orientI_self_right (a b : Pt) : orientI a b b = 0 := by
  unfold orientI; rw [Int.mul_comm (b.1 - a.1) (b.2 - a.2)]; omega

/-- Positive visibility: T[j1] sees T[j2] for all j1 != j2. -/
theorem visible_T_T {m r : Nat} (hm : 3 ≤ m) (f : Code m) {u v : Fin (4 * m + r)}
    (hu : isT m r u = true) (hv : isT m r v = true) (hne : u ≠ v) :
    Visible (polyOf m r f) u v := by
  unfold isT at hu hv; rw [decide_eq_true_eq] at hu hv
  refine ⟨hne, fun t ht0 ht1 => ?_⟩
  by_cases hmax : qLt (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1
                      (qOfInt (2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int)))
  · apply inPoly_of_between hm f (polyOf_lerp_x_nonneg f u v ht0 ht1) hmax
    · intro e heL hm0 hl hr
      -- Since both u and v are T-vertices, p.1 >= 2m + 1, so only edge 3m - 1 spans p.1!
      have hge2m1 : qLe (qOfInt (2 * (m : Int) + 1)) (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1 := by
        rw [lerpQ_x_int_qLe, polyOf_val_T m r f u hu, polyOf_val_T m r f v hv]
        unfold ptT; dsimp
        unfold qLe q0 at ht0; unfold qLe q1 at ht1; dsimp at ht0 ht1
        have h1 := Int.mul_le_mul_of_nonneg_left (show 2 * (m : Int) + 1 ≤ 2 * (m : Int) + 1 + (tPos m r u : Int) by omega) (show 0 ≤ t.den - t.num by omega)
        have h2 := Int.mul_le_mul_of_nonneg_left (show 2 * (m : Int) + 1 ≤ 2 * (m : Int) + 1 + (tPos m r v : Int) by omega) (show 0 ≤ t.num by omega)
        have hsum : (t.den - t.num) * (2 * (m : Int) + 1) + t.num * (2 * (m : Int) + 1) = (2 * (m : Int) + 1) * t.den := by
          rw [← Int.add_mul, show t.den - t.num + t.num = t.den by omega, Int.mul_comm]
        omega
      have hel : e.val + 1 = 3 * m := by
        have h1 := (qLe_toQ_iff _ _).mp hge2m1
        have h2 : (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1.num <
            edgeXR m r e * (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1.den := by
          unfold qLt qOfInt at hr; dsimp at hr; omega
        have hlt := Int.lt_of_mul_lt_mul_right
          (show (2 * (m : Int) + 1) * (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1.den <
                edgeXR m r e * (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1.den by omega)
          (Int.le_of_lt (lerpQ _ _ _).1.hden)
        unfold edgeXR at hlt; simp [heL, hm0] at hlt
        by_cases h1' : e.val % 3 = 1 <;> by_cases hl' : e.val + 1 = 3 * m <;> simp [h1', hl'] at hlt <;> omega
      have hed := polyOf_edge_3 m r hm f e hel
      rw [hed.1, hed.2]
      apply orientQNum_lerp_nonneg_of _ _ _ _ ht0 ht1
      · rw [polyOf_val_T m r f u hu]
        by_cases hlast : tPos m r u = m + r - 1
        · rw [hlast, orientI_self_right]; omega
        · exact Int.le_of_lt (orientI_Wlast_Tlast_T_pos hm (by unfold tPos at hlast ⊢; omega))
      · rw [polyOf_val_T m r f v hv]
        by_cases hlast : tPos m r v = m + r - 1
        · rw [hlast, orientI_self_right]; omega
        · exact Int.le_of_lt (orientI_Wlast_Tlast_T_pos hm (by unfold tPos at hlast ⊢; omega))
    · intro e heU _ _
      exact orientQNum_lerp_nonneg_of _ _ _ _ ht0 ht1
        (polyOf_vertex_below_upper hm f e u heU) (polyOf_vertex_below_upper hm f e v heU)
  · exact inPoly_of_max_x hm f ht0 ht1 hmax

/-- Positive visibility: W[k] sees T[j] for all k < 2m, j < M. -/
theorem visible_W_T {m r : Nat} (hm : 3 ≤ m) (f : Code m) {u v : Fin (4 * m + r)}
    (hu : isW m r u = true) (hv : isT m r v = true) :
    Visible (polyOf m r f) u v := by
  have hne : u ≠ v := by
    intro h; subst h; unfold isW at hu; unfold isT at hv; rw [decide_eq_true_eq] at hu hv; omega
  have hu_pt : polyOf m r f u = ptW (wPos m r u) := by
    unfold isW at hu; rw [decide_eq_true_eq] at hu; unfold wPos
    by_cases hm0 : u.val % 3 = 0
    · rw [polyOf_val_W0 m r f u hu.1 hm0]; congr 1; omega
    · rw [polyOf_val_W1 m r f u hu.1 (by omega)]; congr 1; omega
  have hu_lt : wPos m r u < 2 * m := by
    unfold isW at hu; rw [decide_eq_true_eq] at hu; unfold wPos; omega
  unfold isT at hv; rw [decide_eq_true_eq] at hv
  refine ⟨hne, fun t ht0 ht1 => ?_⟩
  by_cases hmax : qLt (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1
                      (qOfInt (2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int)))
  · apply inPoly_of_between hm f (polyOf_lerp_x_nonneg f u v ht0 ht1) hmax
    · intro e heL hm0 hl hr
      -- Helper: if wPos u <= k < 2m, then lerpQ.2 >= (ptW k).2!
      have hp_y_ge : ∀ k : Nat, wPos m r u ≤ k → k < 2 * m →
          qLe (qOfInt (ptW k).2) (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).2 := by
        intro k hwk hk
        have hW_y : (ptW k).2 ≤ (polyOf m r f u).2 := by
          rw [hu_pt]; exact ptW_y_le_of_le hwk
        have hT_y : (ptW k).2 ≤ (polyOf m r f v).2 := by
          rw [polyOf_val_T m r f v hv]
          have hTpos := ptT_y_pos hm (show tPos m r v < m + r by unfold tPos; omega)
          have hN2 := Int.mul_pos (show 0 < polyN m r by unfold polyN; omega) (show 0 < polyN m r by unfold polyN; omega)
          have hWn : (ptW k).2 ≤ 0 := by unfold ptW; dsimp; have := Int.mul_nonneg (show (0 : Int) ≤ (k : Int) by omega) (show (0 : Int) ≤ (k : Int) by omega); omega
          omega
        unfold qLe lerpQ toQ qOfInt qAdd qSub qMul q1; dsimp
        simp only [Int.one_mul, Int.mul_one]
        unfold qLe q0 at ht0; unfold qLe q1 at ht1; dsimp at ht0 ht1
        have h1 := Int.mul_le_mul_of_nonneg_left hW_y (show 0 ≤ t.den - t.num by omega)
        have h2 := Int.mul_le_mul_of_nonneg_left hT_y (show 0 ≤ t.num by omega)
        have hsum : (ptW k).2 * (t.den * t.den) =
            t.den * ((t.den - t.num) * (ptW k).2 + t.num * (ptW k).2) := by
          rw [← Int.add_mul, show t.den - t.num + t.num = t.den by omega]; ac_rfl
        have hrhs : (t.den - t.num) * (polyOf m r f u).2 * t.den + t.num * (polyOf m r f v).2 * t.den =
            t.den * ((t.den - t.num) * (polyOf m r f u).2 + t.num * (polyOf m r f v).2) := by
          rw [Int.mul_add, Int.mul_comm t.den ((t.den - t.num) * _), Int.mul_comm t.den (t.num * _)]
        rw [hsum, hrhs]
        exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt t.hden)
      -- Helper: if p.1 < b and b <= 2m + 1, then wPos u < b!
      have hw_lt_of_x_lt : ∀ b : Nat, b ≤ 2 * m + 1 →
          qLt (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1 (qOfInt (b : Int)) →
          wPos m r u < b := by
        intro b hb hltb
        by_cases hge_w : b ≤ wPos m r u
        · exfalso
          have hge : qLe (qOfInt (b : Int)) (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1 := by
            rw [lerpQ_x_int_qLe, hu_pt, polyOf_val_T m r f v hv]
            unfold ptW ptT; dsimp
            unfold qLe q0 at ht0; unfold qLe q1 at ht1; dsimp at ht0 ht1
            have h1 := Int.mul_le_mul_of_nonneg_left (show (b : Int) ≤ (wPos m r u : Int) by omega) (show 0 ≤ t.den - t.num by omega)
            have h2 := Int.mul_le_mul_of_nonneg_left (show (b : Int) ≤ 2 * (m : Int) + 1 + (tPos m r v : Int) by omega) (show 0 ≤ t.num by omega)
            have hsum : (t.den - t.num) * (b : Int) + t.num * (b : Int) = (b : Int) * t.den := by
              rw [← Int.add_mul, show t.den - t.num + t.num = t.den by omega, Int.mul_comm]
            omega
          exact not_qLt_of_qLe hge hltb
        · omega
      by_cases hm1 : e.val % 3 = 1
      · have hed := polyOf_edge_1 m r f e heL hm1
        have hXR : edgeXR m r e = ((2 * (e.val / 3) + 1 : Nat) : Int) := by unfold edgeXR; simp [heL, hm1]
        rw [hXR] at hr
        have hw_le : wPos m r u ≤ 2 * (e.val / 3) + 1 := Nat.le_of_lt (hw_lt_of_x_lt (2 * (e.val / 3) + 1) (by omega) hr)
        rw [hed.1, hed.2]
        exact orientQNum_B_W_nonneg_of_y_ge hm f (by omega)
          (by simpa [show ((2 * (e.val / 3) + 1 : Nat) : Int) = 2 * ((e.val / 3 : Nat) : Int) + 1 by omega] using hr)
          (hp_y_ge (2 * (e.val / 3) + 1) hw_le (by omega))
      · by_cases hel : e.val + 1 = 3 * m
        · have hed := polyOf_edge_3 m r hm f e hel
          rw [hed.1, hed.2]
          apply orientQNum_lerp_nonneg_of _ _ _ _ ht0 ht1
          · rw [hu_pt]
            by_cases hlast : wPos m r u = 2 * m - 1
            · rw [hlast]; unfold orientI; omega
            · exact Int.le_of_lt (orientI_Wlast_Tlast_W_pos hm (by omega))
          · rw [polyOf_val_T m r f v hv]
            by_cases hlast : tPos m r v = m + r - 1
            · rw [hlast, orientI_self_right]; omega
            · exact Int.le_of_lt (orientI_Wlast_Tlast_T_pos hm (by unfold tPos at hlast ⊢; omega))
        · have hed := polyOf_edge_2 m r f e (by omega) (by omega)
          have hXL : edgeXL m r e = 2 * ((e.val / 3 : Nat) : Int) + 1 := by unfold edgeXL; simp [heL, hm0, hm1]
          have hXR : edgeXR m r e = ((2 * (e.val / 3) + 2 : Nat) : Int) := by unfold edgeXR; simp [heL, hm0, hm1, hel]
          rw [hXL] at hl; rw [hXR] at hr
          have hw_le : wPos m r u ≤ 2 * (e.val / 3) + 1 := by
            have := hw_lt_of_x_lt (2 * (e.val / 3) + 2) (by omega) hr; omega
          rw [hed.1, hed.2]
          exact orientQNum_Wstep_nonneg_of_y_ge (e.val / 3) hl (hp_y_ge (2 * (e.val / 3) + 1) hw_le (by omega))
    · intro e heU _ _
      exact orientQNum_lerp_nonneg_of _ _ _ _ ht0 ht1
        (polyOf_vertex_below_upper hm f e u heU) (polyOf_vertex_below_upper hm f e v heU)
  · exact inPoly_of_max_x hm f ht0 ht1 hmax

/-- Positive visibility: B[i] sees T[j] when j < codeVal f i. -/
theorem visible_B_T {m r : Nat} (hm : 3 ≤ m) (f : Code m) {u v : Fin (4 * m + r)}
    (hu : isB m r u = true) (hv : isT m r v = true) (hvis : tPos m r v < codeVal f (u.val / 3)) :
    Visible (polyOf m r f) u v := by
  have hne : u ≠ v := by
    intro h; subst h; unfold isB at hu; unfold isT at hv; rw [decide_eq_true_eq] at hu hv; omega
  unfold isB at hu; rw [decide_eq_true_eq] at hu
  unfold isT at hv; rw [decide_eq_true_eq] at hv
  let i := u.val / 3
  let j := tPos m r v
  have hi : i < m := by dsimp [i]; omega
  have hj : j < m + r := by dsimp [j]; unfold tPos; omega
  have hu_pt : polyOf m r f u = ptB m r f i := polyOf_val_B m r f u hu.1 hu.2
  have hv_pt : polyOf m r f v = ptT m r j := polyOf_val_T m r f v hv
  have hor_BWT : 0 < orientI (ptB m r f i) (ptW (2 * i + 1)) (ptT m r j) :=
    orientI_B_W_T_pos hm f hi hvis
  refine ⟨hne, fun t ht0 ht1 => ?_⟩
  by_cases hmax : qLt (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1
                      (qOfInt (2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int)))
  · apply inPoly_of_between hm f (polyOf_lerp_x_nonneg f u v ht0 ht1) hmax
    · intro e heL hm0 hl hr
      -- Note: lerp.1 >= B[i].1 = 2i, so edgeXR e > 2i => e.val / 3 >= i!
      have hx_ge_2i : qLe (qOfInt (2 * (i : Int))) (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1 := by
        rw [lerpQ_x_int_qLe, hu_pt, hv_pt]; unfold ptB ptT; dsimp
        unfold qLe q0 at ht0; unfold qLe q1 at ht1; dsimp at ht0 ht1
        have h1 := Int.mul_le_mul_of_nonneg_left (show 2 * (i : Int) ≤ 2 * (m : Int) + 1 + (j : Int) by omega) (show 0 ≤ t.num by omega)
        rw [Int.sub_mul, Int.mul_comm t.den (2 * (i : Int))]; omega
      have he_div_ge : i ≤ e.val / 3 := by
        have h1 := (qLe_toQ_iff _ _).mp hx_ge_2i
        have h2 : (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1.num <
            edgeXR m r e * (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1.den := by
          unfold qLt qOfInt at hr; dsimp at hr; omega
        have hlt := Int.lt_of_mul_lt_mul_right
          (show 2 * (i : Int) * (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1.den <
                edgeXR m r e * (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1.den by omega)
          (Int.le_of_lt (lerpQ _ _ _).1.hden)
        unfold edgeXR at hlt; simp [heL, hm0] at hlt
        by_cases hm1 : e.val % 3 = 1 <;> by_cases hel : e.val + 1 = 3 * m <;> simp [hm1, hel] at hlt <;> omega
      -- Key helper: whenever p.1 >= 2i + 1, we have p.2 > W[2i+1].2!
      have hp_above_Wi : qLe (qOfInt (2 * (i : Int) + 1)) (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1 →
          qLe (qOfInt (ptW (2 * i + 1)).2) (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).2 := by
        intro hx2i1
        rw [lerpQ_x_int_qLe, hu_pt, hv_pt] at hx2i1
        unfold ptB ptT at hx2i1; dsimp at hx2i1
        let dx : Int := 2 * (m : Int) + 1 + (j : Int) - 2 * (i : Int)
        have hdx : 0 < dx := by dsimp [dx]; omega
        have ht_dx : t.den ≤ t.num * dx := by
          have : (t.den - t.num) * (2 * (i : Int)) + t.num * (2 * (m : Int) + 1 + (j : Int)) =
              2 * (i : Int) * t.den + t.num * dx := by
            dsimp [dx]; rw [Int.sub_mul, Int.mul_sub]; have : t.den * (2 * (i : Int)) = 2 * (i : Int) * t.den := Int.mul_comm _ _
            omega
          have : (2 * (i : Int) + 1) * t.den = 2 * (i : Int) * t.den + t.den := by rw [Int.add_mul, Int.one_mul]
          omega
        -- (p.2 - yW) * dx >= orientI B[i] W[2i+1] T[j] > 0!
        have hdy : 0 < (ptT m r j).2 - (ptB m r f i).2 := by
          have hTpos := ptT_y_pos hm hj
          have hN2 := Int.mul_pos (show 0 < polyN m r by unfold polyN; omega) (show 0 < polyN m r by unfold polyN; omega)
          have hBneg := @ptB_y_lt_ptW m r hm f i hi
          have hWn := ptW_y_neg (2 * i + 1) (by omega)
          omega
        have hor_exp : orientI (ptB m r f i) (ptW (2 * i + 1)) (ptT m r j) =
            ((ptT m r j).2 - (ptB m r f i).2) - ((ptW (2 * i + 1)).2 - (ptB m r f i).2) * dx := by
          unfold orientI ptB ptW ptT; dsimp [dx]
          have h1 : (2 * (i : Int) + 1 - 2 * (i : Int)) = 1 := by omega
          rw [h1, Int.one_mul]
        have hmul_dy : t.den * ((ptT m r j).2 - (ptB m r f i).2) ≤ t.num * dx * ((ptT m r j).2 - (ptB m r f i).2) :=
          Int.mul_le_mul_of_nonneg_right ht_dx (Int.le_of_lt hdy)
        have hmain : (ptW (2 * i + 1)).2 * t.den * dx ≤
            ((t.den - t.num) * (ptB m r f i).2 + t.num * (ptT m r j).2) * dx := by
          have hid : ((t.den - t.num) * (ptB m r f i).2 + t.num * (ptT m r j).2) * dx -
              (ptW (2 * i + 1)).2 * t.den * dx =
              t.num * dx * ((ptT m r j).2 - (ptB m r f i).2) -
              t.den * (((ptW (2 * i + 1)).2 - (ptB m r f i).2) * dx) := by
            have h1 : (t.den - t.num) * (ptB m r f i).2 + t.num * (ptT m r j).2 =
                t.den * (ptB m r f i).2 + t.num * ((ptT m r j).2 - (ptB m r f i).2) := by
              rw [Int.sub_mul, Int.mul_sub]; omega
            rw [h1, Int.add_mul]
            have h2 : t.num * ((ptT m r j).2 - (ptB m r f i).2) * dx =
                t.num * dx * ((ptT m r j).2 - (ptB m r f i).2) := by ac_rfl
            have h3 : t.den * (ptB m r f i).2 * dx - (ptW (2 * i + 1)).2 * t.den * dx =
                -(t.den * (((ptW (2 * i + 1)).2 - (ptB m r f i).2) * dx)) := by
              rw [Int.sub_mul ((ptW (2 * i + 1)).2) (ptB m r f i).2 dx, Int.mul_sub t.den _ _]
              have ha : t.den * (ptB m r f i).2 * dx = t.den * ((ptB m r f i).2 * dx) := by ac_rfl
              have hb : (ptW (2 * i + 1)).2 * t.den * dx = t.den * ((ptW (2 * i + 1)).2 * dx) := by ac_rfl
              omega
            rw [h2]; omega
          have hpos_t : 0 < t.den * orientI (ptB m r f i) (ptW (2 * i + 1)) (ptT m r j) :=
            Int.mul_pos t.hden hor_BWT
          rw [hor_exp, Int.mul_sub] at hpos_t
          omega
        have hle_num : (ptW (2 * i + 1)).2 * t.den ≤ (t.den - t.num) * (ptB m r f i).2 + t.num * (ptT m r j).2 :=
          Int.le_of_mul_le_mul_right hmain hdx
        rw [hu_pt, hv_pt]
        unfold qLe lerpQ toQ qOfInt qAdd qSub qMul q1; dsimp
        simp only [Int.one_mul, Int.mul_one]
        have h1 : (ptW (2 * i + 1)).2 * (t.den * t.den) = t.den * ((ptW (2 * i + 1)).2 * t.den) := by ac_rfl
        have h2 : (t.den - t.num) * (ptB m r f i).2 * t.den + t.num * (ptT m r j).2 * t.den =
            t.den * ((t.den - t.num) * (ptB m r f i).2 + t.num * (ptT m r j).2) := by
          rw [Int.mul_add, Int.mul_comm t.den ((t.den - t.num) * _), Int.mul_comm t.den (t.num * _)]
        rw [h1, h2]
        exact Int.mul_le_mul_of_nonneg_left hle_num (Int.le_of_lt t.hden)
      by_cases hm1 : e.val % 3 = 1
      · -- Edge 3k + 1: B[k] -> W[2k+1] with k >= i!
        have hed := polyOf_edge_1 m r f e heL hm1
        by_cases hki : e.val / 3 = i
        · -- k = i: orientI B[i] W[2i+1] B[i] = 0 and orientI B[i] W[2i+1] T[j] > 0!
          rw [hed.1, hed.2, hki]
          apply orientQNum_lerp_nonneg_of _ _ _ _ ht0 ht1
          · rw [hu_pt]; unfold orientI; omega
          · rw [hv_pt]; exact Int.le_of_lt hor_BWT
        · -- k > i: p.1 >= 2k >= 2i + 2 > 2i + 1, so p.2 >= W[2i+1].2 >= W[2k+1].2!
          have hXL : edgeXL m r e = 2 * ((e.val / 3 : Nat) : Int) := by unfold edgeXL; simp [heL, hm1]
          have hXR : edgeXR m r e = 2 * ((e.val / 3 : Nat) : Int) + 1 := by unfold edgeXR; simp [heL, hm1]
          rw [hXL] at hl; rw [hXR] at hr
          have hx2i1 : qLe (qOfInt (2 * (i : Int) + 1)) (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1 :=
            qLe_trans (by unfold qLe qOfInt; dsimp; omega) hl
          have hp_y := hp_above_Wi hx2i1
          have hW_dec : qLe (qOfInt (ptW (2 * (e.val / 3) + 1)).2) (qOfInt (ptW (2 * i + 1)).2) := by
            unfold qLe qOfInt; dsimp
            have := ptW_y_le_of_le (show 2 * i + 1 ≤ 2 * (e.val / 3) + 1 by omega)
            omega
          rw [hed.1, hed.2]
          exact orientQNum_B_W_nonneg_of_y_ge hm f (by omega) hr (qLe_trans hW_dec hp_y)
      · by_cases hel : e.val + 1 = 3 * m
        · -- Edge 3m - 1: W[2m-1] -> T[M-1], p.1 >= 2m - 1 >= 2i + 1!
          have hed := polyOf_edge_3 m r hm f e hel
          have hXL : edgeXL m r e = 2 * (m : Int) - 1 := by unfold edgeXL; simp [heL, hm0, hm1]; omega
          rw [hXL] at hl
          have hx2i1 : qLe (qOfInt (2 * (i : Int) + 1)) (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1 :=
            qLe_trans (by unfold qLe qOfInt; dsimp; omega) hl
          rw [lerpQ_x_int_qLe, hu_pt, hv_pt] at hx2i1
          unfold ptB ptT at hx2i1; dsimp at hx2i1
          let dx : Int := 2 * (m : Int) + 1 + (j : Int) - 2 * (i : Int)
          have hdx : 1 < dx := by dsimp [dx]; omega
          have ht_dx : t.den ≤ t.num * dx := by
            have h1 : (t.den - t.num) * (2 * (i : Int)) + t.num * (2 * (m : Int) + 1 + (j : Int)) =
                2 * (i : Int) * t.den + t.num * dx := by
              dsimp [dx]; rw [Int.sub_mul, Int.mul_sub]
              have : t.den * (2 * (i : Int)) = 2 * (i : Int) * t.den := Int.mul_comm _ _
              omega
            have h2 : (2 * (i : Int) + 1) * t.den = 2 * (i : Int) * t.den + t.den := by rw [Int.add_mul, Int.one_mul]
            omega
          let A : Int := orientI (ptW (2 * m - 1)) (ptT m r (m + r - 1)) (ptB m r f i)
          let B : Int := orientI (ptW (2 * m - 1)) (ptT m r (m + r - 1)) (ptT m r j)
          have hB_nn : 0 ≤ B := by
            dsimp [B]
            by_cases hjl : j = m + r - 1
            · rw [hjl, orientI_self_right]; omega
            · exact Int.le_of_lt (orientI_Wlast_Tlast_T_pos hm (by omega))
          have hQ0_nn : 0 ≤ (dx - 1) * A + B := by
            have hW_nn : 0 ≤ orientI (ptW (2 * m - 1)) (ptT m r (m + r - 1)) (ptW (2 * i + 1)) := by
              by_cases hwl : 2 * i + 1 = 2 * m - 1
              · rw [hwl]; unfold orientI; omega
              · exact Int.le_of_lt (orientI_Wlast_Tlast_W_pos hm (by omega))
            have hid : (dx - 1) * A + B - dx * orientI (ptW (2 * m - 1)) (ptT m r (m + r - 1)) (ptW (2 * i + 1)) =
                ((ptT m r (m + r - 1)).1 - (ptW (2 * m - 1)).1) * orientI (ptB m r f i) (ptW (2 * i + 1)) (ptT m r j) := by
              dsimp [A, B]; unfold orientI
              have hxe : (dx - 1) * (ptB m r f i).1 + (ptT m r j).1 = dx * (ptW (2 * i + 1)).1 := by
                unfold ptB ptT ptW; dsimp [dx]
                rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_one]
                omega
              have hye : (dx - 1) * (ptB m r f i).2 + (ptT m r j).2 - dx * (ptW (2 * i + 1)).2 =
                  orientI (ptB m r f i) (ptW (2 * i + 1)) (ptT m r j) := by
                unfold orientI
                have h1 : (ptW (2 * i + 1)).1 - (ptB m r f i).1 = 1 := by unfold ptW ptB; dsimp; omega
                have h2 : (ptT m r j).1 - (ptB m r f i).1 = dx := by unfold ptT ptB; dsimp [dx]
                rw [h1, h2, Int.one_mul, Int.sub_mul dx 1 _, Int.one_mul, Int.sub_mul ((ptW (2 * i + 1)).2) _ dx]
                have hc1 : (ptW (2 * i + 1)).2 * dx = dx * (ptW (2 * i + 1)).2 := Int.mul_comm _ _
                have hc2 : (ptB m r f i).2 * dx = dx * (ptB m r f i).2 := Int.mul_comm _ _
                omega
              let X := (ptT m r (m + r - 1)).1 - (ptW (2 * m - 1)).1
              let Y := (ptT m r (m + r - 1)).2 - (ptW (2 * m - 1)).2
              let ax := (ptW (2 * m - 1)).1
              let ay := (ptW (2 * m - 1)).2
              have hL : (dx - 1) * (X * ((ptB m r f i).2 - ay) - Y * ((ptB m r f i).1 - ax)) +
                  (X * ((ptT m r j).2 - ay) - Y * ((ptT m r j).1 - ax)) -
                  dx * (X * ((ptW (2 * i + 1)).2 - ay) - Y * ((ptW (2 * i + 1)).1 - ax)) =
                  X * ((dx - 1) * (ptB m r f i).2 + (ptT m r j).2 - dx * (ptW (2 * i + 1)).2) -
                  Y * ((dx - 1) * (ptB m r f i).1 + (ptT m r j).1 - dx * (ptW (2 * i + 1)).1) := by
                have e1 : (dx - 1) * (X * ((ptB m r f i).2 - ay) - Y * ((ptB m r f i).1 - ax)) =
                    X * ((dx - 1) * (ptB m r f i).2) - X * ((dx - 1) * ay) -
                    (Y * ((dx - 1) * (ptB m r f i).1) - Y * ((dx - 1) * ax)) := by
                  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
                  have ha : (dx - 1) * (X * (ptB m r f i).2) = X * ((dx - 1) * (ptB m r f i).2) := by ac_rfl
                  have hb : (dx - 1) * (X * ay) = X * ((dx - 1) * ay) := by ac_rfl
                  have hc : (dx - 1) * (Y * (ptB m r f i).1) = Y * ((dx - 1) * (ptB m r f i).1) := by ac_rfl
                  have hd : (dx - 1) * (Y * ax) = Y * ((dx - 1) * ax) := by ac_rfl
                  omega
                have e2 : X * ((ptT m r j).2 - ay) - Y * ((ptT m r j).1 - ax) =
                    X * (ptT m r j).2 - X * ay - (Y * (ptT m r j).1 - Y * ax) := by
                  rw [Int.mul_sub, Int.mul_sub]
                have e3 : dx * (X * ((ptW (2 * i + 1)).2 - ay) - Y * ((ptW (2 * i + 1)).1 - ax)) =
                    X * (dx * (ptW (2 * i + 1)).2) - X * (dx * ay) -
                    (Y * (dx * (ptW (2 * i + 1)).1) - Y * (dx * ax)) := by
                  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
                  have ha : dx * (X * (ptW (2 * i + 1)).2) = X * (dx * (ptW (2 * i + 1)).2) := by ac_rfl
                  have hb : dx * (X * ay) = X * (dx * ay) := by ac_rfl
                  have hc : dx * (Y * (ptW (2 * i + 1)).1) = Y * (dx * (ptW (2 * i + 1)).1) := by ac_rfl
                  have hd : dx * (Y * ax) = Y * (dx * ax) := by ac_rfl
                  omega
                have e4 : X * ((dx - 1) * (ptB m r f i).2 + (ptT m r j).2 - dx * (ptW (2 * i + 1)).2) =
                    X * ((dx - 1) * (ptB m r f i).2) + X * (ptT m r j).2 - X * (dx * (ptW (2 * i + 1)).2) := by
                  rw [Int.mul_sub, Int.mul_add]
                have e5 : Y * ((dx - 1) * (ptB m r f i).1 + (ptT m r j).1 - dx * (ptW (2 * i + 1)).1) =
                    Y * ((dx - 1) * (ptB m r f i).1) + Y * (ptT m r j).1 - Y * (dx * (ptW (2 * i + 1)).1) := by
                  rw [Int.mul_sub, Int.mul_add]
                have h9 : X * ((dx - 1) * ay) + X * ay = X * (dx * ay) := by
                  rw [← Int.mul_add]; congr 1; rw [Int.sub_mul, Int.one_mul]; omega
                have h10 : Y * ((dx - 1) * ax) + Y * ax = Y * (dx * ax) := by
                  rw [← Int.mul_add]; congr 1; rw [Int.sub_mul, Int.one_mul]; omega
                omega
              change (dx - 1) * (X * ((ptB m r f i).2 - ay) - Y * ((ptB m r f i).1 - ax)) +
                  (X * ((ptT m r j).2 - ay) - Y * ((ptT m r j).1 - ax)) -
                  dx * (X * ((ptW (2 * i + 1)).2 - ay) - Y * ((ptW (2 * i + 1)).1 - ax)) =
                  X * orientI (ptB m r f i) (ptW (2 * i + 1)) (ptT m r j)
              rw [hL, hye, hxe, Int.sub_self, Int.mul_zero, Int.sub_zero]
            have hXpos : 0 < (ptT m r (m + r - 1)).1 - (ptW (2 * m - 1)).1 := by unfold ptT ptW; dsimp; omega
            have hprod := Int.mul_pos hXpos hor_BWT
            have hWprod := Int.mul_nonneg (by omega : 0 ≤ dx) hW_nn
            omega
          unfold qLe q0 at ht0; unfold qLe q1 at ht1; dsimp at ht0 ht1
          have hcomb : (dx - 1) * ((t.den - t.num) * A + t.num * B) =
              (t.den - t.num) * ((dx - 1) * A + B) + (t.num * dx - t.den) * B := by
            have h1 : (dx - 1) * ((t.den - t.num) * A + t.num * B) =
                (t.den - t.num) * ((dx - 1) * A) + dx * (t.num * B) - t.num * B := by
              rw [Int.mul_add, Int.sub_mul dx 1 (t.num * B), Int.one_mul]
              have hc : (dx - 1) * ((t.den - t.num) * A) = (t.den - t.num) * ((dx - 1) * A) := by ac_rfl
              omega
            have h2 : (t.den - t.num) * ((dx - 1) * A + B) + (t.num * dx - t.den) * B =
                (t.den - t.num) * ((dx - 1) * A) + dx * (t.num * B) - t.num * B := by
              rw [Int.mul_add, Int.sub_mul (t.num * dx) t.den B, Int.sub_mul t.den t.num B]
              have hc : t.num * dx * B = dx * (t.num * B) := by ac_rfl
              omega
            omega
          have hnn1 := Int.mul_nonneg (show 0 ≤ t.den - t.num by omega) hQ0_nn
          have hnn2 := Int.mul_nonneg (show 0 ≤ t.num * dx - t.den by omega) hB_nn
          have hlin : 0 ≤ (t.den - t.num) * A + t.num * B :=
            Int.nonneg_of_mul_nonneg_right (by omega) (by omega : 0 < dx - 1)
          rw [hed.1, hed.2, hu_pt, hv_pt, orientQNum_lerp]
          have hd3 : 0 < t.den * t.den * t.den := Int.mul_pos (Int.mul_pos t.hden t.hden) t.hden
          exact Int.mul_nonneg (Int.le_of_lt hd3) hlin
        · -- Edge 3k + 2 (k < m - 1, k >= i): W[2k+1] -> W[2k+2], p.1 >= 2k + 1 >= 2i + 1!
          have hed := polyOf_edge_2 m r f e (by omega) (by omega)
          have hXL : edgeXL m r e = 2 * ((e.val / 3 : Nat) : Int) + 1 := by
            unfold edgeXL; simp [heL, hm0, hm1]
          rw [hXL] at hl
          have hx2i1 : qLe (qOfInt (2 * (i : Int) + 1)) (lerpQ (toQ (polyOf m r f u)) (toQ (polyOf m r f v)) t).1 :=
            qLe_trans (by unfold qLe qOfInt; dsimp; omega) hl
          have hp_y := hp_above_Wi hx2i1
          have hW_dec : qLe (qOfInt (ptW (2 * (e.val / 3) + 1)).2) (qOfInt (ptW (2 * i + 1)).2) := by
            unfold qLe qOfInt; dsimp
            have := ptW_y_le_of_le (show 2 * i + 1 ≤ 2 * (e.val / 3) + 1 by omega)
            omega
          rw [hed.1, hed.2]
          exact orientQNum_Wstep_nonneg_of_y_ge (e.val / 3) hl (qLe_trans hW_dec hp_y)
    · intro e heU _ _
      exact orientQNum_lerp_nonneg_of _ _ _ _ ht0 ht1
        (polyOf_vertex_below_upper hm f e u heU) (polyOf_vertex_below_upper hm f e v heU)
  · exact inPoly_of_max_x hm f ht0 ht1 hmax

/-- All positive visibility edges of targetAdj m r f are visible in polyOf m r f! -/
theorem targetAdj_imp_visible {m r : Nat} (hm : 3 ≤ m) (f : Code m) (u v : Fin (4 * m + r))
    (h : targetAdj m r f u v = true) : Visible (polyOf m r f) u v := by
  unfold targetAdj at h
  by_cases huv : u == v
  · simp [huv] at h
  · simp [huv] at h
    have hne : u ≠ v := fun heq => huv (by rw [heq]; simp)
    by_cases hTT : isT m r u = true ∧ isT m r v = true
    · exact visible_T_T hm f hTT.1 hTT.2 hne
    · by_cases hWT : isW m r u = true ∧ isT m r v = true
      · exact visible_W_T hm f hWT.1 hWT.2
      · by_cases hTW : isT m r u = true ∧ isW m r v = true
        · exact visible_symm (visible_W_T hm f hTW.2 hTW.1)
        · by_cases hWW : isW m r u = true ∧ isW m r v = true
          · -- Adjacent W-vertices: wPos u + 1 = wPos v or vice versa!
            have hTu : isT m r u = false := by
              have := hWW.1; unfold isW at this; rw [decide_eq_true_eq] at this
              unfold isT; rw [decide_eq_false_iff_not]; omega
            have hTv : isT m r v = false := by
              have := hWW.2; unfold isW at this; rw [decide_eq_true_eq] at this
              unfold isT; rw [decide_eq_false_iff_not]; omega
            simp [hTu, hTv, hWW.1, hWW.2] at h
            -- Note: two W-vertices with wPos differing by 1 are ALWAYS adjacent on the polygon ONLY if
            -- the smaller one is odd (W[2k+1] -> W[2k+2]), wait: what about W[2k] and W[2k+1]?!
            -- WAIT A SECOND!! W[2k] and W[2k+1] are NOT a polygon edge — they span across pocket B[k]!!
            -- Check visibility of (W[2k], W[2k+1])!
            have hW_adj : ∀ a b : Fin (4 * m + r), isW m r a = true → isW m r b = true →
                wPos m r a + 1 = wPos m r b → Visible (polyOf m r f) a b := by
              intro a b ha hb hstep
              have ha' := ha; have hb' := hb
              unfold isW at ha hb; rw [decide_eq_true_eq] at ha hb
              have hab_ne : a ≠ b := by intro heq; subst heq; omega
              by_cases hmod : a.val % 3 = 2
              · -- a = 3k + 2 (W[2k+1]), b = 3(k+1) (W[2k+2]): polygon edge!
                have hnext : nextIdx a = b := by
                  ext; unfold nextIdx; dsimp
                  rw [Nat.mod_eq_of_lt (by omega)]
                  unfold wPos at hstep; omega
                rw [← hnext]
                exact visible_of_edge (by omega) (polyOf m r f) a
              · -- a = 3k (W[2k]), b = 3k + 2 (W[2k+1]): segment goes [2k, 2k+1] directly above B[k] -> W[2k+1]!
                have ha0 : a.val % 3 = 0 := by omega
                have hb2 : b.val % 3 = 2 := by unfold wPos at hstep; omega
                have hdiv : b.val / 3 = a.val / 3 := by unfold wPos at hstep; omega
                let k : Nat := a.val / 3
                have hk : k < m := by dsimp [k]; omega
                have ha_pt : polyOf m r f a = ptW (2 * k) := polyOf_val_W0 m r f a ha.1 ha0
                have hb_pt : polyOf m r f b = ptW (2 * k + 1) := by
                  rw [polyOf_val_W1 m r f b hb.1 (by omega), hdiv]
                refine ⟨hab_ne, fun t ht0 ht1 => ?_⟩
                have hxmax : qLt (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t).1
                    (qOfInt (2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int))) := by
                  have hle : qLe (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t).1
                      (qOfInt (2 * (k : Int) + 1)) := by
                    rw [lerpQ_x_qLe_int, ha_pt, hb_pt]; unfold ptW; dsimp
                    unfold qLe q0 at ht0; unfold qLe q1 at ht1; dsimp at ht0 ht1
                    have h1' := Int.mul_le_mul_of_nonneg_left (show 2 * (k : Int) ≤ 2 * (k : Int) + 1 by omega) (show 0 ≤ t.den - t.num by omega)
                    have hsum : (t.den - t.num) * (2 * (k : Int) + 1) + t.num * (2 * (k : Int) + 1) =
                        (2 * (k : Int) + 1) * t.den := by
                      rw [← Int.add_mul, show t.den - t.num + t.num = t.den by omega, Int.mul_comm]
                    omega
                  have h1' := (qLe_of_toQ_iff _ _).mp hle
                  have h2' := Int.mul_lt_mul_of_pos_right
                    (show 2 * (k : Int) + 1 < 2 * (m : Int) + 1 + ((m + r - 1 : Nat) : Int) by omega)
                    (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t).1.hden
                  unfold qLt qOfInt; dsimp; omega
                by_cases ht1_eq : t.num = t.den
                · -- t = 1 => p = P b (on boundary!)
                  have hpeq : ptEq (toQ (polyOf m r f b)) (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t) := by
                    unfold ptEq qEq lerpQ toQ qAdd qSub qMul q1 qOfInt; dsimp
                    rw [ht1_eq]; simp only [Int.one_mul, Int.mul_one, Int.sub_self, Int.zero_mul, Int.zero_add]
                    constructor <;> ac_rfl
                  have hbd : OnBoundary (polyOf m r f) (toQ (polyOf m r f b)) := by
                    refine ⟨b, ?_⟩
                    have h0 := lerpQ_onSeg_self (polyOf m r f b) (polyOf m r f (nextIdx b)) (qLe_refl q0) (by unfold qLe q0 q1; dsimp; omega)
                    have hp0 : ptEq (lerpQ (toQ (polyOf m r f b)) (toQ (polyOf m r f (nextIdx b))) q0) (toQ (polyOf m r f b)) := by
                      unfold ptEq qEq lerpQ toQ q0 q1 qAdd qSub qMul qOfInt; dsimp; omega
                    exact onSeg_congr hp0 h0
                  exact inPoly_congr hpeq (Or.inl hbd)
                · apply inPoly_of_between hm f (polyOf_lerp_x_nonneg f a b ht0 ht1) hxmax
                  · intro e heL hm0 hl hr
                    have hge2k : qLe (qOfInt (2 * (k : Int))) (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t).1 := by
                      rw [lerpQ_x_int_qLe, ha_pt, hb_pt]; unfold ptW; dsimp
                      unfold qLe q0 at ht0; unfold qLe q1 at ht1; dsimp at ht0 ht1
                      have h2' := Int.mul_le_mul_of_nonneg_left (show 2 * (k : Int) ≤ 2 * (k : Int) + 1 by omega) (show 0 ≤ t.num by omega)
                      have hsum : (t.den - t.num) * (2 * (k : Int)) + t.num * (2 * (k : Int)) =
                          2 * (k : Int) * t.den := by
                        rw [← Int.add_mul, show t.den - t.num + t.num = t.den by omega, Int.mul_comm]
                      omega
                    have hlt2k1 : qLt (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t).1 (qOfInt (2 * (k : Int) + 1)) := by
                      unfold qLt lerpQ toQ qOfInt qAdd qSub qMul q1; dsimp
                      simp only [Int.one_mul, Int.mul_one]
                      rw [ha_pt, hb_pt]; unfold ptW; dsimp
                      unfold qLe q0 at ht0; unfold qLe q1 at ht1; dsimp at ht0 ht1
                      have h1' : (t.den - t.num) * (2 * (k : Int)) * t.den + t.num * (2 * (k : Int) + 1) * t.den =
                          t.den * ((t.den - t.num) * (2 * (k : Int)) + t.num * (2 * (k : Int) + 1)) := by
                        rw [← Int.add_mul, Int.mul_comm _ t.den]
                      have h2' : (2 * (k : Int) + 1) * (t.den * t.den) =
                          t.den * ((2 * (k : Int) + 1) * t.den) := by ac_rfl
                      have hlt_in : (t.den - t.num) * (2 * (k : Int)) + t.num * (2 * (k : Int) + 1) <
                          (2 * (k : Int) + 1) * t.den := by
                        rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.add_mul, Int.one_mul]
                        have : t.den * (2 * (k : Int)) = 2 * (k : Int) * t.den := Int.mul_comm _ _
                        omega
                      rw [h1', h2']
                      exact Int.mul_lt_mul_of_pos_left hlt_in t.hden
                    have he_eq : e.val % 3 = 1 ∧ e.val / 3 = k := by
                      have h1' := (qLe_toQ_iff _ _).mp hl
                      have h2' := (qLe_toQ_iff _ _).mp hge2k
                      have h3' : (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t).1.num <
                          edgeXR m r e * (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t).1.den := by
                        unfold qLt qOfInt at hr; dsimp at hr; omega
                      have h4' : (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t).1.num <
                          (2 * (k : Int) + 1) * (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t).1.den := by
                        unfold qLt qOfInt at hlt2k1; dsimp at hlt2k1; omega
                      have hltA := Int.lt_of_mul_lt_mul_right
                        (show edgeXL m r e * (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t).1.den <
                              (2 * (k : Int) + 1) * (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t).1.den by omega)
                        (Int.le_of_lt (lerpQ _ _ _).1.hden)
                      have hltB := Int.lt_of_mul_lt_mul_right
                        (show 2 * (k : Int) * (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t).1.den <
                              edgeXR m r e * (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t).1.den by omega)
                        (Int.le_of_lt (lerpQ _ _ _).1.hden)
                      unfold edgeXL at hltA; unfold edgeXR at hltB; simp [heL, hm0] at hltA hltB
                      by_cases hm1 : e.val % 3 = 1 <;> by_cases hel : e.val + 1 = 3 * m <;> simp [hm1, hel] at hltA hltB <;> omega
                    have hed := polyOf_edge_1 m r f e heL he_eq.1
                    rw [hed.1, hed.2, he_eq.2]
                    have hp_y : qLe (qOfInt (ptW (2 * k + 1)).2)
                        (lerpQ (toQ (polyOf m r f a)) (toQ (polyOf m r f b)) t).2 := by
                      rw [ha_pt, hb_pt]
                      have hdec := ptW_y_strict_dec (2 * k)
                      unfold qLe lerpQ toQ qOfInt qAdd qSub qMul q1; dsimp
                      simp only [Int.one_mul, Int.mul_one]
                      unfold qLe q0 at ht0; unfold qLe q1 at ht1; dsimp at ht0 ht1
                      have h1' := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hdec) (show 0 ≤ t.den - t.num by omega)
                      have hsum : (ptW (2 * k + 1)).2 * (t.den * t.den) =
                          t.den * ((t.den - t.num) * (ptW (2 * k + 1)).2 + t.num * (ptW (2 * k + 1)).2) := by
                        rw [← Int.add_mul, show t.den - t.num + t.num = t.den by omega]; ac_rfl
                      have hrhs : (t.den - t.num) * (ptW (2 * k)).2 * t.den + t.num * (ptW (2 * k + 1)).2 * t.den =
                          t.den * ((t.den - t.num) * (ptW (2 * k)).2 + t.num * (ptW (2 * k + 1)).2) := by
                        rw [Int.mul_add, Int.mul_comm t.den ((t.den - t.num) * _), Int.mul_comm t.den (t.num * _)]
                      rw [hsum, hrhs]
                      exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt t.hden)
                    exact orientQNum_B_W_nonneg_of_y_ge hm f hk hlt2k1 hp_y
                  · intro e heU _ _
                    exact orientQNum_lerp_nonneg_of _ _ _ _ ht0 ht1
                      (polyOf_vertex_below_upper hm f e a heU) (polyOf_vertex_below_upper hm f e b heU)
            rcases h with h1 | h2
            · exact hW_adj u v hWW.1 hWW.2 h1
            · exact visible_symm (hW_adj v u hWW.2 hWW.1 h2)
          · -- Remaining cases: split by exact vertex type (W, B, T) for u and v!
            have hpart : ∀ x : Fin (4 * m + r),
                (isW m r x = true ∧ isB m r x = false ∧ isT m r x = false) ∨
                (isB m r x = true ∧ isW m r x = false ∧ isT m r x = false) ∨
                (isT m r x = true ∧ isW m r x = false ∧ isB m r x = false) := by
              intro x
              by_cases hL : x.val < 3 * m
              · by_cases hm1 : x.val % 3 = 1
                · right; left; unfold isB isW isT; rw [decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
                · left; unfold isB isW isT; rw [decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
              · right; right; unfold isB isW isT; rw [decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
            rcases hpart u with ⟨huW, huB, huT⟩ | ⟨huB, huW, huT⟩ | ⟨huT, huW, huB⟩ <;>
            rcases hpart v with ⟨hvW, hvB, hvT⟩ | ⟨hvB, hvW, hvT⟩ | ⟨hvT, hvW, hvB⟩
            · exact absurd ⟨huW, hvW⟩ hWW
            · -- (W, B)
              simp [huW, huB, huT, hvW, hvB, hvT] at h
              unfold isW at huW; unfold isB at hvB; rw [decide_eq_true_eq] at huW hvB
              by_cases hu0 : u.val % 3 = 0
              · have hnext : nextIdx u = v := by ext; unfold nextIdx; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
                rw [← hnext]; exact visible_of_edge (by omega) (polyOf m r f) u
              · have hnext : nextIdx v = u := by ext; unfold nextIdx; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
                rw [← hnext]; exact visible_symm (visible_of_edge (by omega) (polyOf m r f) v)
            · exact absurd ⟨huW, hvT⟩ hWT
            · -- (B, W)
              simp [huW, huB, huT, hvW, hvT] at h
              unfold isB at huB; unfold isW at hvW; rw [decide_eq_true_eq] at huB hvW
              by_cases hv0 : v.val % 3 = 0
              · have hnext : nextIdx v = u := by ext; unfold nextIdx; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
                rw [← hnext]; exact visible_symm (visible_of_edge (by omega) (polyOf m r f) v)
              · have hnext : nextIdx u = v := by ext; unfold nextIdx; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
                rw [← hnext]; exact visible_of_edge (by omega) (polyOf m r f) u
            · -- (B, B): targetAdj is false!
              simp [huW, huB, huT, hvW, hvB, hvT] at h
            · -- (B, T)
              simp [huW, huB, huT, hvW, hvB, hvT] at h
              exact visible_B_T hm f huB hvT h
            · exact absurd ⟨huT, hvW⟩ hTW
            · -- (T, B)
              simp [huW, huB, huT, hvW, hvB, hvT] at h
              exact visible_symm (visible_B_T hm f hvB huT h)
            · exact absurd ⟨huT, hvT⟩ hTT

/-! #### Negative visibility (`visible_imp_targetAdj`) and Exact Visibility Characterization -/

theorem orientI_Wstep_W_neg (a c : Nat) (h1 : c ≠ a) (h2 : c ≠ a + 1) :
    orientI (ptW a) (ptW (a + 1)) (ptW c) < 0 := by
  by_cases hlt : c < a
  · have hcc := orientI_W_concave c a (a + 1) hlt (by omega)
    unfold orientI at hcc ⊢
    let xa := (ptW a).1; let ya := (ptW a).2
    let xb := (ptW (a + 1)).1; let yb := (ptW (a + 1)).2
    let xc := (ptW c).1; let yc := (ptW c).2
    have hcyc : (xb - xa) * (yc - ya) - (yb - ya) * (xc - xa) =
        (xa - xc) * (yb - yc) - (ya - yc) * (xb - xc) := by
      have e1 : (xb - xa) * (yc - ya) = xb * yc - xb * ya - (xa * yc - xa * ya) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e2 : (yb - ya) * (xc - xa) = yb * xc - yb * xa - (ya * xc - ya * xa) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e3 : (xa - xc) * (yb - yc) = xa * yb - xa * yc - (xc * yb - xc * yc) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e4 : (ya - yc) * (xb - xc) = ya * xb - ya * xc - (yc * xb - yc * xc) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c1 : xb * yc = yc * xb := Int.mul_comm _ _
      have c2 : xb * ya = ya * xb := Int.mul_comm _ _
      have c3 : xa * ya = ya * xa := Int.mul_comm _ _
      have c4 : yb * xc = xc * yb := Int.mul_comm _ _
      have c5 : yb * xa = xa * yb := Int.mul_comm _ _
      have c6 : xc * yc = yc * xc := Int.mul_comm _ _
      omega
    change (xb - xa) * (yc - ya) - (yb - ya) * (xc - xa) < 0
    change (xa - xc) * (yb - yc) - (ya - yc) * (xb - xc) < 0 at hcc
    omega
  · exact orientI_W_concave a (a + 1) c (by omega) (by omega)

/-- Helper: orientI (W[a]) (W[a+1]) (W[c]) <= 0 for all a, c. -/
theorem orientI_Wstep_W_nonpos (a c : Nat) :
    orientI (ptW a) (ptW (a + 1)) (ptW c) ≤ 0 := by
  by_cases h1 : c = a
  · rw [h1]; unfold orientI; omega
  · by_cases h2 : c = a + 1
    · rw [h2, orientI_self_right]; omega
    · exact Int.le_of_lt (orientI_Wstep_W_neg a c h1 h2)

/-- Helper A: negative visibility at half-integer x = 2k + 3/2 on connector edge 3k + 2 (k < m - 1). -/
theorem not_visible_at_half_int {m r : Nat} (hm : 3 ≤ m) (f : Code m) {u v : Fin (4 * m + r)}
    (k : Nat) (hk : k + 1 < m)
    (ha_x : (polyOf m r f u).1 ≤ 2 * (k : Int) + 1)
    (hb_x : 2 * (k : Int) + 2 ≤ (polyOf m r f v).1)
    (ha_y : (polyOf m r f u).2 ≤ 0) (hb_y : (polyOf m r f v).2 < 0)
    (hor_a : orientI (ptW (2 * k + 1)) (ptW (2 * k + 2)) (polyOf m r f u) ≤ 0)
    (hor_b : orientI (ptW (2 * k + 1)) (ptW (2 * k + 2)) (polyOf m r f v) ≤ 0)
    (hor_strict : orientI (ptW (2 * k + 1)) (ptW (2 * k + 2)) (polyOf m r f u) < 0 ∨
                  orientI (ptW (2 * k + 1)) (ptW (2 * k + 2)) (polyOf m r f v) < 0) :
    ¬ Visible (polyOf m r f) u v := by
  intro Hvis
  let a := polyOf m r f u
  let b := polyOf m r f v
  have hax : a.1 ≤ 2 * (k : Int) + 1 := ha_x
  have hbx : 2 * (k : Int) + 2 ≤ b.1 := hb_x
  have hay : a.2 ≤ 0 := ha_y
  have hby : b.2 < 0 := hb_y
  let t : RatQ := ⟨4 * (k : Int) + 3 - 2 * a.1, 2 * (b.1 - a.1), by omega⟩
  have ht0 : qLe q0 t := by unfold qLe q0; dsimp [t]; omega
  have ht1 : qLe t q1 := by unfold qLe q1; dsimp [t]; omega
  have hin := Hvis.2 t ht0 ht1
  -- Exact x-coordinate of p = lerpQ a b t is (4k + 3) / 2!
  have hp_x : qEq (lerpQ (toQ a) (toQ b) t).1 ⟨4 * (k : Int) + 3, 2, by omega⟩ := by
    unfold qEq lerpQ toQ qOfInt qAdd qSub qMul q1; dsimp [t]
    simp only [Int.one_mul, Int.mul_one]
    have hnum : (2 * (b.1 - a.1) - (4 * (k : Int) + 3 - 2 * a.1)) * a.1 + (4 * (k : Int) + 3 - 2 * a.1) * b.1 =
        (4 * (k : Int) + 3) * (b.1 - a.1) := by
      have h1 : 2 * (b.1 - a.1) - (4 * (k : Int) + 3 - 2 * a.1) = 2 * b.1 - (4 * (k : Int) + 3) := by omega
      rw [h1, Int.sub_mul, Int.sub_mul, Int.mul_sub]
      have c1 : 2 * b.1 * a.1 = 2 * a.1 * b.1 := by ac_rfl
      omega
    have hL : ((2 * (b.1 - a.1) - (4 * (k : Int) + 3 - 2 * a.1)) * a.1 * (2 * (b.1 - a.1)) +
        (4 * (k : Int) + 3 - 2 * a.1) * b.1 * (2 * (b.1 - a.1))) * 2 =
        ((2 * (b.1 - a.1) - (4 * (k : Int) + 3 - 2 * a.1)) * a.1 + (4 * (k : Int) + 3 - 2 * a.1) * b.1) *
        (2 * (b.1 - a.1) * 2) := by
      rw [← Int.add_mul, Int.mul_assoc]
    rw [hL, hnum]; ac_rfl
  -- Helper: any integer z satisfies p.1 != z (since 2*z != 4k + 3)!
  have hp_not_int : ∀ z : Int, ¬ qEq (lerpQ (toQ a) (toQ b) t).1 (qOfInt z) := by
    intro z hz
    have htr := qEq_trans (qEq_symm hp_x) hz
    unfold qEq qOfInt at htr; dsimp at htr; omega
  have hp_x_gt0 : qLt (qOfInt 0) (lerpQ (toQ a) (toQ b) t).1 := by
    unfold qLt qOfInt; dsimp; unfold qEq at hp_x; dsimp at hp_x
    have := Int.mul_pos (show (0 : Int) < 4 * (k : Int) + 3 by omega) (lerpQ (toQ a) (toQ b) t).1.hden
    omega
  have hp_x_leR : qLe (lerpQ (toQ a) (toQ b) t).1 (qOfInt (2 * (m : Int) - 1)) := by
    unfold qLe qOfInt; dsimp; unfold qEq at hp_x; dsimp at hp_x
    have h1 := Int.mul_le_mul_of_nonneg_right (show 4 * (k : Int) + 3 ≤ 2 * (2 * (m : Int) - 1) by omega)
      (Int.le_of_lt (lerpQ (toQ a) (toQ b) t).1.hden)
    have h2 : 2 * (2 * (m : Int) - 1) * (lerpQ (toQ a) (toQ b) t).1.den =
        2 * ((2 * (m : Int) - 1) * (lerpQ (toQ a) (toQ b) t).1.den) := by ac_rfl
    omega
  have hp_y_neg : qLt (lerpQ (toQ a) (toQ b) t).2 q0 := by
    unfold qLt q0 lerpQ toQ qOfInt qAdd qSub qMul q1; dsimp [t]
    simp only [Int.one_mul, Int.mul_one, Int.zero_mul]
    have h1 := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * (b.1 - a.1) - (4 * (k : Int) + 3 - 2 * a.1) by omega) hay
    have h2 := Int.mul_neg_of_pos_of_neg (show 0 < 4 * (k : Int) + 3 - 2 * a.1 by omega) hby
    have h3 : ((2 * (b.1 - a.1) - (4 * (k : Int) + 3 - 2 * a.1)) * a.2 + (4 * (k : Int) + 3 - 2 * a.1) * b.2) * (2 * (b.1 - a.1)) < 0 :=
      Int.mul_neg_of_neg_of_pos (by omega) (by omega)
    rw [Int.add_mul] at h3; exact h3
  let eBot : Fin (4 * m + r) := ⟨3 * k + 2, by omega⟩
  have heBot_lt : eBot.val < 3 * m := by dsimp [eBot]; omega
  have heBot0 : eBot.val % 3 ≠ 0 := by dsimp [eBot]; omega
  have hed := polyOf_edge_2 m r f eBot (by dsimp [eBot]; omega) (by dsimp [eBot]; omega)
  have hdiv : eBot.val / 3 = k := by dsimp [eBot]; omega
  have hXL : edgeXL m r eBot = 2 * (k : Int) + 1 := by
    unfold edgeXL; dsimp [eBot]
    have h1 : 3 * k + 2 < 3 * m := by omega
    simp [h1]; omega
  have hXR : edgeXR m r eBot = 2 * (k : Int) + 2 := by
    unfold edgeXR; dsimp [eBot]
    have h1 : 3 * k + 2 < 3 * m := by omega
    have h4 : 3 * k + 2 + 1 ≠ 3 * m := by omega
    simp [h1, h4]; omega
  have hlBot : qLe (qOfInt (edgeXL m r eBot)) (lerpQ (toQ a) (toQ b) t).1 := by
    rw [hXL]; unfold qLe qOfInt; dsimp; unfold qEq at hp_x; dsimp at hp_x
    have h1 := Int.mul_le_mul_of_nonneg_right (show 2 * (2 * (k : Int) + 1) ≤ 4 * (k : Int) + 3 by omega)
      (Int.le_of_lt (lerpQ (toQ a) (toQ b) t).1.hden)
    have h2 : 2 * (2 * (k : Int) + 1) * (lerpQ (toQ a) (toQ b) t).1.den =
        2 * ((2 * (k : Int) + 1) * (lerpQ (toQ a) (toQ b) t).1.den) := by ac_rfl
    omega
  have hrBot : qLt (lerpQ (toQ a) (toQ b) t).1 (qOfInt (edgeXR m r eBot)) := by
    rw [hXR]; unfold qLt qOfInt; dsimp; unfold qEq at hp_x; dsimp at hp_x
    have h1 := Int.mul_lt_mul_of_pos_right (show 4 * (k : Int) + 3 < 2 * (2 * (k : Int) + 2) by omega)
      (lerpQ (toQ a) (toQ b) t).1.hden
    have h2 : 2 * (2 * (k : Int) + 2) * (lerpQ (toQ a) (toQ b) t).1.den =
        2 * ((2 * (k : Int) + 2) * (lerpQ (toQ a) (toQ b) t).1.den) := by ac_rfl
    omega
  have horBot : orientQNum (polyOf m r f eBot) (polyOf m r f (nextIdx eBot)) (lerpQ (toQ a) (toQ b) t) < 0 := by
    rw [hed.1, hed.2, hdiv, orientQNum_lerp_neg_iff]
    dsimp [t]
    have htA : 0 < 2 * (b.1 - a.1) - (4 * (k : Int) + 3 - 2 * a.1) := by omega
    have htB : 0 < 4 * (k : Int) + 3 - 2 * a.1 := by omega
    have ha_or : orientI (ptW (2 * k + 1)) (ptW (2 * k + 2)) a ≤ 0 := hor_a
    have hb_or : orientI (ptW (2 * k + 1)) (ptW (2 * k + 2)) b ≤ 0 := hor_b
    rcases hor_strict with hA | hB
    · have hA' : orientI (ptW (2 * k + 1)) (ptW (2 * k + 2)) a < 0 := hA
      have h1 := Int.mul_neg_of_pos_of_neg htA hA'
      have h2 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt htB) hb_or
      omega
    · have hB' : orientI (ptW (2 * k + 1)) (ptW (2 * k + 2)) b < 0 := hB
      have h1 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt htA) ha_or
      have h2 := Int.mul_neg_of_pos_of_neg htB hB'
      omega
  exact not_inPoly_of_below_lower hm f hp_x_gt0 hp_x_leR hp_y_neg
    (fun i _ => hp_not_int (2 * (i : Int))) eBot heBot_lt heBot0 hlBot hrBot horBot
    (fun j _ heq => absurd heq (hp_not_int (2 * (j : Int) + 1))) hin

/-- Helper B: negative visibility from B[i] to any vertex v with (P v).1 > 2i + 1 and orientI B[i] W[2i+1] (P v) < 0! -/
theorem not_visible_B_at_odd {m r : Nat} (hm : 3 ≤ m) (f : Code m) {u v : Fin (4 * m + r)}
    (hu : isB m r u = true)
    (hb_x : 2 * ((u.val / 3 : Nat) : Int) + 1 < (polyOf m r f v).1)
    (hor_neg : orientI (ptB m r f (u.val / 3)) (ptW (2 * (u.val / 3) + 1)) (polyOf m r f v) < 0) :
    ¬ Visible (polyOf m r f) u v := by
  intro Hvis
  unfold isB at hu; rw [decide_eq_true_eq] at hu
  let i := u.val / 3
  have hi : i < m := by dsimp [i]; omega
  have hu_pt : polyOf m r f u = ptB m r f i := polyOf_val_B m r f u hu.1 hu.2
  let a := ptB m r f i
  let b := polyOf m r f v
  have ha_x : a.1 = 2 * (i : Int) := rfl
  let dx : Int := b.1 - 2 * (i : Int)
  have hdx : 1 < dx := by dsimp [dx, b]; omega
  let t : RatQ := ⟨1, dx, by omega⟩
  have ht0 : qLe q0 t := by unfold qLe q0; dsimp [t]; omega
  have ht1 : qLe t q1 := by unfold qLe q1; dsimp [t]; omega
  have hin := Hvis.2 t ht0 ht1
  rw [hu_pt] at hin
  -- p.1 = 2i + 1 exactly!
  have hp_x : qEq (lerpQ (toQ a) (toQ b) t).1 (qOfInt (2 * (i : Int) + 1)) := by
    unfold qEq lerpQ toQ qOfInt qAdd qSub qMul q1; dsimp [t, a]
    simp only [Int.one_mul, Int.mul_one]
    have hnum : (dx - 1) * (2 * (i : Int)) + b.1 = (2 * (i : Int) + 1) * dx := by
      have hdx_eq : dx = b.1 - 2 * (i : Int) := rfl
      rw [Int.sub_mul, Int.one_mul, Int.add_mul, Int.one_mul, Int.mul_comm dx (2 * (i : Int))]; omega
    have hL : (dx - 1) * (2 * (i : Int)) * dx + b.1 * dx = ((dx - 1) * (2 * (i : Int)) + b.1) * dx := by
      rw [Int.add_mul]
    change (dx - 1) * (2 * (i : Int)) * dx + b.1 * dx = (2 * (i : Int) + 1) * (dx * dx)
    rw [hL, hnum]; ac_rfl
  -- p.2 < W[2i+1].2 (since (p.2 - W[2i+1].2) * dx = orientI B[i] W[2i+1] b < 0)!
  have hp_y_lt_W : qLt (lerpQ (toQ a) (toQ b) t).2 (qOfInt (ptW (2 * i + 1)).2) := by
    unfold qLt lerpQ toQ qOfInt qAdd qSub qMul q1; dsimp [t]
    simp only [Int.one_mul, Int.mul_one]
    have hnum : (dx - 1) * a.2 + b.2 - (ptW (2 * i + 1)).2 * dx =
        orientI (ptB m r f i) (ptW (2 * i + 1)) b := by
      unfold orientI; dsimp [a]
      have h1 : (ptW (2 * i + 1)).1 - (ptB m r f i).1 = 1 := by unfold ptW ptB; dsimp; omega
      have h2 : b.1 - (ptB m r f i).1 = dx := by unfold ptB; dsimp [dx]
      rw [h1, h2, Int.one_mul, Int.sub_mul dx 1 _, Int.one_mul, Int.sub_mul ((ptW (2 * i + 1)).2) _ dx]
      have hc1 : (ptB m r f i).2 * dx = dx * (ptB m r f i).2 := Int.mul_comm _ _
      omega
    have hor_b : orientI (ptB m r f i) (ptW (2 * i + 1)) b < 0 := hor_neg
    have hlt_in : (dx - 1) * a.2 + b.2 < (ptW (2 * i + 1)).2 * dx := by omega
    have hL : (dx - 1) * a.2 * dx + b.2 * dx = ((dx - 1) * a.2 + b.2) * dx := by rw [Int.add_mul]
    have hR : (ptW (2 * i + 1)).2 * (dx * dx) = ((ptW (2 * i + 1)).2 * dx) * dx := by ac_rfl
    rw [hL, hR]
    exact Int.mul_lt_mul_of_pos_right hlt_in (by omega)
  have hp_y_neg : qLt (lerpQ (toQ a) (toQ b) t).2 q0 := by
    have hWn := ptW_y_neg (2 * i + 1) (by omega)
    unfold qLt qOfInt at hp_y_lt_W; unfold qLt q0; dsimp at hp_y_lt_W ⊢
    have hmul := Int.mul_neg_of_neg_of_pos hWn (lerpQ (toQ a) (toQ b) t).2.hden
    omega
  have hp_x_gt0 : qLt (qOfInt 0) (lerpQ (toQ a) (toQ b) t).1 := by
    unfold qEq qOfInt at hp_x; unfold qLt qOfInt; dsimp at hp_x ⊢
    have := Int.mul_pos (show (0 : Int) < 2 * (i : Int) + 1 by omega) (lerpQ (toQ a) (toQ b) t).1.hden
    omega
  have hp_x_leR : qLe (lerpQ (toQ a) (toQ b) t).1 (qOfInt (2 * (m : Int) - 1)) := by
    unfold qEq qOfInt at hp_x; unfold qLe qOfInt; dsimp at hp_x ⊢
    have := Int.mul_le_mul_of_nonneg_right (show 2 * (i : Int) + 1 ≤ 2 * (m : Int) - 1 by omega)
      (Int.le_of_lt (lerpQ (toQ a) (toQ b) t).1.hden)
    omega
  have hp_not_even : ∀ k : Nat, k < m → ¬ qEq (lerpQ (toQ a) (toQ b) t).1 (qOfInt (2 * (k : Int))) := by
    intro k _ heq
    have htr := qEq_trans (qEq_symm hp_x) heq
    unfold qEq qOfInt at htr; dsimp at htr; omega
  have hp_odd : ∀ k : Nat, k < m → qEq (lerpQ (toQ a) (toQ b) t).1 (qOfInt (2 * (k : Int) + 1)) →
      qLt (lerpQ (toQ a) (toQ b) t).2 (qOfInt (ptW (2 * k + 1)).2) := by
    intro k _ heq
    have htr := qEq_trans (qEq_symm hp_x) heq
    unfold qEq qOfInt at htr; dsimp at htr
    have hki : k = i := by omega
    rw [hki]; exact hp_y_lt_W
  let eBot : Fin (4 * m + r) := ⟨3 * i + 2, by omega⟩
  have heBot_lt : eBot.val < 3 * m := by dsimp [eBot]; omega
  have heBot0 : eBot.val % 3 ≠ 0 := by dsimp [eBot]; omega
  have hXL : edgeXL m r eBot = 2 * (i : Int) + 1 := by
    unfold edgeXL; dsimp [eBot]
    have h1 : 3 * i + 2 < 3 * m := by omega
    simp [h1]; omega
  have hXR_gt : 2 * (i : Int) + 1 < edgeXR m r eBot := by
    unfold edgeXR; dsimp [eBot]
    have h1 : 3 * i + 2 < 3 * m := by omega
    by_cases hl : 3 * i + 2 + 1 = 3 * m <;> simp [h1, hl] <;> omega
  have hlBot : qLe (qOfInt (edgeXL m r eBot)) (lerpQ (toQ a) (toQ b) t).1 := by
    rw [hXL]; unfold qEq qOfInt at hp_x; unfold qLe qOfInt; dsimp at hp_x ⊢; omega
  have hrBot : qLt (lerpQ (toQ a) (toQ b) t).1 (qOfInt (edgeXR m r eBot)) := by
    unfold qEq qOfInt at hp_x; unfold qLt qOfInt; dsimp at hp_x ⊢
    have := Int.mul_lt_mul_of_pos_right hXR_gt (lerpQ (toQ a) (toQ b) t).1.hden
    omega
  have horBot : orientQNum (polyOf m r f eBot) (polyOf m r f (nextIdx eBot)) (lerpQ (toQ a) (toQ b) t) < 0 := by
    have hep := polyOf_lower_nonvert_x_endpoints hm f eBot heBot_lt heBot0
    have heBot_pt : polyOf m r f eBot = ptW (2 * i + 1) := by
      rw [polyOf_val_W1 m r f eBot heBot_lt (by dsimp [eBot]; omega)]; congr 1; dsimp [eBot]; omega
    rw [heBot_pt]
    unfold orientQNum
    have hpx_eq : (lerpQ (toQ a) (toQ b) t).1.num - (ptW (2 * i + 1)).1 * (lerpQ (toQ a) (toQ b) t).1.den = 0 := by
      unfold qEq qOfInt at hp_x; unfold ptW; dsimp at hp_x ⊢; omega
    rw [hpx_eq, Int.mul_zero, Int.zero_mul, Int.sub_zero]
    have hdx_e : 0 < (polyOf m r f (nextIdx eBot)).1 - (ptW (2 * i + 1)).1 := by
      rw [hep.2.1]; unfold ptW; dsimp; omega
    have hdy_p : (lerpQ (toQ a) (toQ b) t).2.num - (ptW (2 * i + 1)).2 * (lerpQ (toQ a) (toQ b) t).2.den < 0 := by
      unfold qLt qOfInt at hp_y_lt_W; dsimp at hp_y_lt_W; omega
    exact Int.mul_neg_of_neg_of_pos (Int.mul_neg_of_pos_of_neg hdx_e hdy_p) (lerpQ (toQ a) (toQ b) t).1.hden
  exact not_inPoly_of_below_lower hm f hp_x_gt0 hp_x_leR hp_y_neg
    hp_not_even eBot heBot_lt heBot0 hlBot hrBot horBot hp_odd hin

/-- Helper: orientI (B[i]) (W[2i+1]) q < 0 whenever q.1 > 2i + 1 and q.2 <= W[2i+1].2! -/
theorem orientI_B_W_neg_of_right_below {m r : Nat} (hm : 3 ≤ m) (f : Code m) {i : Nat} (hi : i < m)
    {q : Pt} (hx : 2 * (i : Int) + 1 < q.1) (hy : q.2 ≤ (ptW (2 * i + 1)).2) :
    orientI (ptB m r f i) (ptW (2 * i + 1)) q < 0 := by
  have hs := @pocketSlope_pos m r hm f i hi
  unfold orientI ptB; dsimp
  have hwx : (ptW (2 * i + 1)).1 = 2 * (i : Int) + 1 := by unfold ptW; dsimp
  rw [hwx]
  have h1 : 2 * (i : Int) + 1 - 2 * (i : Int) = 1 := by omega
  have h2 : (ptW (2 * i + 1)).2 - ((ptW (2 * i + 1)).2 - pocketSlope m r f i) = pocketSlope m r f i := by omega
  rw [h1, h2, Int.one_mul]
  have hmul : pocketSlope m r f i < pocketSlope m r f i * (q.1 - 2 * (i : Int)) := by
    have := Int.mul_lt_mul_of_pos_left (show (1 : Int) < q.1 - 2 * (i : Int) by omega) hs
    rw [Int.mul_one] at this; exact this
  omega

/-- All non-edges of targetAdj m r f are non-visible in polyOf m r f! -/
theorem visible_imp_targetAdj {m r : Nat} (hm : 3 ≤ m) (f : Code m) (u v : Fin (4 * m + r))
    (h : Visible (polyOf m r f) u v) : targetAdj m r f u v = true := by
  by_cases ht : targetAdj m r f u v = true
  · exact ht
  · exfalso
    have hf : targetAdj m r f u v = false := by cases h' : targetAdj m r f u v <;> simp_all
    have hne : u ≠ v := h.1
    have hbeq : (u == v) = false := by
      cases h' : (u == v)
      · rfl
      · exfalso; exact hne (eq_of_beq h')
    have hpart : ∀ x : Fin (4 * m + r),
        (isW m r x = true ∧ isB m r x = false ∧ isT m r x = false) ∨
        (isB m r x = true ∧ isW m r x = false ∧ isT m r x = false) ∨
        (isT m r x = true ∧ isW m r x = false ∧ isB m r x = false) := by
      intro x
      by_cases hL : x.val < 3 * m
      · by_cases hm1 : x.val % 3 = 1
        · right; left; unfold isB isW isT; rw [decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
        · left; unfold isB isW isT; rw [decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
      · right; right; unfold isB isW isT; rw [decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
    have hW_pt : ∀ x : Fin (4 * m + r), isW m r x = true → polyOf m r f x = ptW (wPos m r x) := by
      intro x hx; unfold isW at hx; rw [decide_eq_true_eq] at hx; unfold wPos
      by_cases hm0 : x.val % 3 = 0
      · rw [polyOf_val_W0 m r f x hx.1 hm0]; congr 1; omega
      · rw [polyOf_val_W1 m r f x hx.1 (by omega)]; congr 1; omega
    -- Helper for (W, W) with wPos a + 2 <= wPos b:
    have hWW_not : ∀ a b : Fin (4 * m + r), isW m r a = true → isW m r b = true →
        wPos m r a + 2 ≤ wPos m r b → ¬ Visible (polyOf m r f) a b := by
      intro a b ha hb hgap
      have ha_pt := hW_pt a ha; have hb_pt := hW_pt b hb
      unfold isW at ha hb; rw [decide_eq_true_eq] at ha hb
      have hb_lt : wPos m r b < 2 * m := by unfold wPos; omega
      let k : Nat := wPos m r a / 2
      have hk : k + 1 < m := by dsimp [k]; omega
      apply not_visible_at_half_int hm f k hk
      · rw [ha_pt]; unfold ptW; dsimp [k]; omega
      · rw [hb_pt]; unfold ptW; dsimp [k]; omega
      · rw [ha_pt]; exact ptW_y_le_of_le (Nat.zero_le _)
      · rw [hb_pt]; exact ptW_y_neg (wPos m r b) (by omega)
      · rw [ha_pt]; simpa [Nat.add_assoc] using orientI_Wstep_W_nonpos (2 * k + 1) (wPos m r a)
      · rw [hb_pt]; simpa [Nat.add_assoc] using orientI_Wstep_W_nonpos (2 * k + 1) (wPos m r b)
      · by_cases hev : wPos m r a % 2 = 0
        · left; rw [ha_pt]; simpa [Nat.add_assoc] using orientI_Wstep_W_neg (2 * k + 1) (wPos m r a) (by dsimp [k]; omega) (by dsimp [k]; omega)
        · right; rw [hb_pt]; simpa [Nat.add_assoc] using orientI_Wstep_W_neg (2 * k + 1) (wPos m r b) (by dsimp [k]; omega) (by dsimp [k]; omega)
    -- Helper for (B, W) with a.val / 3 != b.val / 3:
    have hBW_not : ∀ a b : Fin (4 * m + r), isB m r a = true → isW m r b = true →
        a.val / 3 ≠ b.val / 3 → ¬ Visible (polyOf m r f) a b := by
      intro a b ha hb hdiv_ne
      have hb_pt := hW_pt b hb
      have ha' := ha
      unfold isB at ha'; rw [decide_eq_true_eq] at ha'
      have hb' := hb
      unfold isW at hb'; rw [decide_eq_true_eq] at hb'
      by_cases hlt : b.val / 3 < a.val / 3
      · -- W[wPos b] is to the LEFT of B[a/3]: use Helper A on k = a/3 - 1 with (b, a)!
        intro hvis
        have hvis' := visible_symm hvis
        let i := a.val / 3
        let k := i - 1
        have hi : i < m := by dsimp [i]; omega
        have hk : k + 1 < m := by dsimp [k, i]; omega
        have ha_pt : polyOf m r f a = ptB m r f i := polyOf_val_B m r f a ha'.1 ha'.2
        have h2k1 : 2 * k + 1 = 2 * i - 1 := by dsimp [k, i]; omega
        have h2k2 : 2 * k + 2 = 2 * i := by dsimp [k, i]; omega
        have hor_B : orientI (ptW (2 * k + 1)) (ptW (2 * k + 2)) (ptB m r f i) < 0 := by
          have hltB := @ptB_y_lt_ptW m r hm f i hi
          have h1 : (ptW (2 * k + 2)).1 - (ptW (2 * k + 1)).1 = 1 := by unfold ptW; dsimp; omega
          have h2 : (ptB m r f i).1 - (ptW (2 * k + 1)).1 = 1 := by unfold ptB ptW; dsimp [k, i]; omega
          have heqW : (ptW (2 * k + 2)).2 = (ptW (2 * i)).2 := by rw [h2k2]
          unfold orientI; rw [h1, h2, heqW, Int.one_mul, Int.mul_one]
          omega
        exact not_visible_at_half_int hm f k hk
          (by rw [hb_pt]; unfold ptW wPos; dsimp [k, i]; omega)
          (by rw [ha_pt]; unfold ptB; dsimp [k, i]; omega)
          (by rw [hb_pt]; exact ptW_y_le_of_le (Nat.zero_le _))
          (by rw [ha_pt]; have hltB := @ptB_y_lt_ptW m r hm f i hi; have hle0 := ptW_y_le_of_le (Nat.zero_le (2 * i)); have h0 : (ptW 0).2 = 0 := rfl; omega)
          (by rw [hb_pt]; simpa [Nat.add_assoc] using orientI_Wstep_W_nonpos (2 * k + 1) (wPos m r b))
          (by rw [ha_pt]; exact Int.le_of_lt hor_B)
          (Or.inr (by rw [ha_pt]; exact hor_B))
          hvis'
      · -- W[wPos b] is to the RIGHT of B[a/3]: wPos b >= 2*(a/3) + 2, use Helper B!
        apply not_visible_B_at_odd hm f ha
        · rw [hb_pt]; unfold ptW wPos; dsimp; omega
        · rw [hb_pt]
          exact orientI_B_W_neg_of_right_below hm f (by omega)
            (by unfold ptW wPos; dsimp; omega)
            (ptW_y_le_of_le (by unfold wPos; omega))
    -- Helper for (B, B) with a.val / 3 < b.val / 3:
    have hBB_not : ∀ a b : Fin (4 * m + r), isB m r a = true → isB m r b = true →
        a.val / 3 < b.val / 3 → ¬ Visible (polyOf m r f) a b := by
      intro a b ha hb hlt
      have hb' := hb; unfold isB at hb'; rw [decide_eq_true_eq] at hb'
      have ha' := ha; unfold isB at ha'; rw [decide_eq_true_eq] at ha'
      have hb_pt : polyOf m r f b = ptB m r f (b.val / 3) := polyOf_val_B m r f b hb'.1 hb'.2
      apply not_visible_B_at_odd hm f ha
      · rw [hb_pt]; unfold ptB; dsimp; omega
      · rw [hb_pt]
        have hltB := @ptB_y_lt_ptW m r hm f (b.val / 3) (by omega)
        have hleW := ptW_y_le_of_le (show 2 * (a.val / 3) + 1 ≤ 2 * (b.val / 3) by omega)
        exact orientI_B_W_neg_of_right_below hm f (by omega) (by unfold ptB; dsimp; omega) (by omega)
    -- Helper for (B, T) with codeVal f (a/3) <= tPos b:
    have hBT_not : ∀ a b : Fin (4 * m + r), isB m r a = true → isT m r b = true →
        codeVal f (a.val / 3) ≤ tPos m r b → ¬ Visible (polyOf m r f) a b := by
      intro a b ha hb hge
      have ha' := ha; unfold isB at ha'; rw [decide_eq_true_eq] at ha'
      have hb' := hb; unfold isT at hb'; rw [decide_eq_true_eq] at hb'
      have hb_pt : polyOf m r f b = ptT m r (tPos m r b) := polyOf_val_T m r f b hb'
      apply not_visible_B_at_odd hm f ha
      · rw [hb_pt]; unfold ptT; dsimp; omega
      · rw [hb_pt]
        exact orientI_B_W_T_neg hm f (by omega) hge (by unfold tPos; omega)
    -- Dispatch all 9 vertex-type pairs!
    rcases hpart u with ⟨huW, huB, huT⟩ | ⟨huB, huW, huT⟩ | ⟨huT, huW, huB⟩ <;>
    rcases hpart v with ⟨hvW, hvB, hvT⟩ | ⟨hvB, hvW, hvT⟩ | ⟨hvT, hvW, hvB⟩
    · -- (W, W)
      unfold targetAdj at hf; simp [hbeq, huW, huT, hvW, hvT] at hf
      have hne_pos : wPos m r u ≠ wPos m r v := by
        intro heq; apply hne
        have h1 := mkW_wPos m r u huW
        have h2 := mkW_wPos m r v hvW
        rw [← h1, ← h2]; congr 1
      by_cases hlt : wPos m r u < wPos m r v
      · exact hWW_not u v huW hvW (by omega) h
      · exact hWW_not v u hvW huW (by omega) (visible_symm h)
    · -- (W, B)
      unfold targetAdj at hf; simp [hbeq, huW, huB, huT, hvW, hvB, hvT] at hf
      exact hBW_not v u hvB huW (by omega) (visible_symm h)
    · -- (W, T): targetAdj = true!
      unfold targetAdj at hf; simp [hbeq, huW, huT, hvT] at hf
    · -- (B, W)
      unfold targetAdj at hf; simp [hbeq, huW, huB, huT, hvW, hvT] at hf
      exact hBW_not u v huB hvW hf h
    · -- (B, B)
      have hne_div : u.val / 3 ≠ v.val / 3 := by
        intro heq; apply hne; ext
        unfold isB at huB hvB; rw [decide_eq_true_eq] at huB hvB; omega
      by_cases hlt : u.val / 3 < v.val / 3
      · exact hBB_not u v huB hvB hlt h
      · exact hBB_not v u hvB huB (by omega) (visible_symm h)
    · -- (B, T)
      unfold targetAdj at hf; simp [hbeq, huW, huB, huT, hvW, hvB, hvT] at hf
      exact hBT_not u v huB hvT hf h
    · -- (T, W): targetAdj = true!
      unfold targetAdj at hf; simp [hbeq, huT, hvW, hvT] at hf
    · -- (T, B)
      unfold targetAdj at hf; simp [hbeq, huW, huB, huT, hvW, hvB, hvT] at hf
      exact hBT_not v u hvB huT hf (visible_symm h)
    · -- (T, T): targetAdj = true!
      unfold targetAdj at hf; simp [hbeq, huT, hvT] at hf

/-- Exact visibility graph characterization of polyOf m r f! -/
theorem polyOf_vis_iff_target {m r : Nat} (hm : 3 ≤ m) (f : Code m) (u v : Fin (4 * m + r)) :
    Visible (polyOf m r f) u v ↔ targetAdj m r f u v = true :=
  ⟨visible_imp_targetAdj hm f u v, targetAdj_imp_visible hm f u v⟩

/-! ## Section 5: Main Super-Exponential Counting Theorems -/

theorem nodup_get_inj {α : Type} : ∀ {l : List α}, l.Nodup → ∀ a b : Fin l.length, l.get a = l.get b → a = b := by
  intro l hnd
  induction l with
  | nil => intro a; exact Fin.elim0 a
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    intro a b heq
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b' =>
        exfalso; apply hnd.1
        have : xs.get b' = x := heq.symm
        rw [← this]; exact List.get_mem xs b'
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        exfalso; apply hnd.1
        have : xs.get a' = x := heq
        rw [← this]; exact List.get_mem xs a'
      | succ b' =>
        congr 1; exact ih hnd.2 a' b' heq

/-- Main Theorem: For every m >= 3 and r : Nat (covering every n = 4*m + r >= 12),
    there exists an explicit family of K simple n-gons with integer coordinates
    whose vertex visibility graphs are pairwise non-isomorphic, with 2 * K >= (m - 1)^m. -/
theorem main_counting_theorem (m r : Nat) (hm : 3 ≤ m) :
    ∃ (K : Nat) (polys : Fin K → (Fin (4 * m + r) → Pt)),
      2 * K ≥ (m - 1) ^ m ∧
      (∀ a : Fin K, IsSimplePolygon (polys a)) ∧
      (∀ a b : Fin K, a ≠ b → ¬ GraphIso (VisGraph (polys a)) (VisGraph (polys b))) := by
  let L := canonCodes m
  refine ⟨L.length, fun a => polyOf m r (L.get a), two_mul_canonCodes_ge m,
    fun a => polyOf_isSimple hm (L.get a), ?_⟩
  intro a b hab hiso
  have hget_ne : L.get a ≠ L.get b := fun heq => hab (nodup_get_inj (canonCodes_nodup m) a b heq)
  have hne_pair := canonCodes_distinct_nonrev (List.get_mem L a) (List.get_mem L b) hget_ne
  obtain ⟨φ, hinj, hsurj, hpres⟩ := hiso
  have hpres_target : ∀ u v : Fin (4 * m + r),
      targetAdj m r (L.get a) u v = targetAdj m r (L.get b) (φ u) (φ v) := fun u v =>
    Bool.eq_iff_iff.mpr
      ((polyOf_vis_iff_target hm (L.get a) u v).symm.trans
        ((hpres u v).trans (polyOf_vis_iff_target hm (L.get b) (φ u) (φ v))))
  have hrig := targetAdj_iso_imp_eq_or_rev hm (L.get a) (L.get b) φ hinj hsurj hpres_target
  rcases hrig with heq | hrev
  · exact hne_pair.1 heq
  · exact hne_pair.2 hrev

/-- Super-exponential dominance: for every base c >= 1 and every m >= 2*c^4 + 2, r < 4,
    our lower bound K strictly exceeds c^(4*m + r), beating every single-exponential bound! -/
theorem beats_any_exponential (c m r : Nat) (hc : 1 ≤ c) (hm : 2 * c ^ 4 + 2 ≤ m) (hr : r < 4) :
    ∃ (K : Nat) (polys : Fin K → (Fin (4 * m + r) → Pt)),
      c ^ (4 * m + r) < K ∧
      (∀ a : Fin K, IsSimplePolygon (polys a)) ∧
      (∀ a b : Fin K, a ≠ b → ¬ GraphIso (VisGraph (polys a)) (VisGraph (polys b))) := by
  have hm3 : 3 ≤ m := by
    have h1 : 1 ≤ c ^ 4 := Nat.one_le_pow 4 c (by omega)
    omega
  obtain ⟨K, polys, hcount, hsimp, hnoniso⟩ := main_counting_theorem m r hm3
  refine ⟨K, polys, ?_, hsimp, hnoniso⟩
  have h2pow_gt : ∀ k : Nat, k < 2 ^ k := by
    intro k; induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have hc4_pos : 1 ≤ c ^ 4 := Nat.one_le_pow 4 c (by omega)
  have h1 : c ^ (4 * m + r) ≤ (c ^ 4) ^ (m + 1) := by
    have hle : c ^ (4 * m + r) ≤ c ^ (4 * m + 4) := Nat.pow_le_pow_right hc (by omega)
    have heq : c ^ (4 * m + 4) = (c ^ 4) ^ (m + 1) := by
      rw [← Nat.pow_mul]; congr 1
    omega
  have h2 : 2 * (c ^ 4) < 2 ^ m := by
    have := h2pow_gt m
    omega
  have h3 : (2 * c ^ 4) ^ m ≤ (m - 1) ^ m := Nat.pow_le_pow_left (by omega) m
  have h4 : (2 * c ^ 4) ^ m = 2 ^ m * (c ^ 4) ^ m := Nat.mul_pow 2 (c ^ 4) m
  have h5 : (c ^ 4) ^ (m + 1) = (c ^ 4) ^ m * c ^ 4 := Nat.pow_succ (c ^ 4) m
  have h6 : 2 * ((c ^ 4) ^ m * c ^ 4) < 2 ^ m * (c ^ 4) ^ m := by
    have hpow_pos : 0 < (c ^ 4) ^ m := Nat.pow_pos hc4_pos
    have := Nat.mul_lt_mul_of_pos_right h2 hpow_pos
    have hc1 : 2 * ((c ^ 4) ^ m * c ^ 4) = 2 * c ^ 4 * (c ^ 4) ^ m := by
      rw [Nat.mul_comm ((c ^ 4) ^ m) (c ^ 4), Nat.mul_assoc]
    omega
  omega

/-- Direct strict improvement over Ghosh's 2^(n - 4) lower bound for all n = 4*m + r >= 72 (m >= 18, r < 4). -/
theorem beats_ghosh_bound (m r : Nat) (hm : 18 ≤ m) (hr : r < 4) :
    ∃ (K : Nat) (polys : Fin K → (Fin (4 * m + r) → Pt)),
      2 ^ (4 * m + r - 4) < K ∧
      (∀ a : Fin K, IsSimplePolygon (polys a)) ∧
      (∀ a b : Fin K, a ≠ b → ¬ GraphIso (VisGraph (polys a)) (VisGraph (polys b))) := by
  obtain ⟨K, polys, hcount, hsimp, hnoniso⟩ := main_counting_theorem m r (by omega)
  refine ⟨K, polys, ?_, hsimp, hnoniso⟩
  have h1 : 2 * 2 ^ (4 * m + r - 4) ≤ 2 ^ (4 * m) := by
    have heq : 2 * 2 ^ (4 * m + r - 4) = 2 ^ (4 * m + r - 4 + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [heq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (4 * m) = 16 ^ m := by
    have : (16 : Nat) = 2 ^ 4 := by decide
    rw [this, ← Nat.pow_mul]
  have h3 : 16 ^ m < 17 ^ m := by
    have hstep : ∀ k : Nat, 1 ≤ k → 16 ^ k < 17 ^ k := by
      intro k hk; induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · rw [hk0]; decide
        · have ih' := ih (by omega)
          rw [Nat.pow_succ, Nat.pow_succ]
          have hpos : 0 < 17 ^ k := Nat.pow_pos (by omega)
          have hmul : 16 ^ k * 16 < 17 ^ k * 16 := Nat.mul_lt_mul_of_pos_right ih' (by omega)
          omega
    exact hstep m (by omega)
  have h4 : 17 ^ m ≤ (m - 1) ^ m := Nat.pow_le_pow_left (by omega) m
  omega

end PolygonVisibilityCount

#print axioms PolygonVisibilityCount.main_counting_theorem
#print axioms PolygonVisibilityCount.beats_any_exponential
#print axioms PolygonVisibilityCount.beats_ghosh_bound


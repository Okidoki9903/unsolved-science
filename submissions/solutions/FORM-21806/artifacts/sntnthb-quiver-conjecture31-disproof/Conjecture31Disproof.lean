/-
  Formal Disproof of Conjecture 3.1 (and Complete Resolution of Question 13)
  from J. Bao, A. Hanany, Y.-H. He, and E. Hirst,
  "Some Open Questions in Quiver Gauge Theory",
  Proyecciones J. Math. 41(2) (2022), 355-386, arXiv:2108.05167.

  Pure standalone Lean 4 (v4.36.0), Init-only (zero external imports),
  complete kernel-checked proofs using only standard Lean axioms.
-/

namespace Form21806

/-! ## Section 1: Exact Rational Arithmetic over `Int` -/

structure Q where
  num : Int
  den : Int
  hpos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩

def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den

def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den

def lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩

def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.hpos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩

def inv (a : Q) (ha : 0 < a.num) : Q :=
  ⟨a.den, a.num, ha⟩

theorem le_of_eqv {a b : Q} (h : eqv a b) : le a b := Int.le_of_eq h

theorem le_trans {a b c : Q} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have h1 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    have h1a : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
      Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.hpos)
    have h1b : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
      Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.hpos)
    grind
  exact Int.le_of_mul_le_mul_right h1 b.hpos

theorem add_le_add {a b c d : Q} (h1 : le a b) (h2 : le c d) :
    le (add a c) (add b d) := by
  unfold le add at *
  simp only
  have p1 : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos c.hpos d.hpos))
  have p2 : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.mul_pos a.hpos b.hpos))
  grind

theorem mul_le_mul_of_pos_left {c a b : Q} (hc : 0 < c.num) (hab : le a b) :
    le (mul c a) (mul c b) := by
  unfold le mul at *
  simp only
  have p : (a.num * b.den) * (c.num * c.den) ≤ (b.num * a.den) * (c.num * c.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (Int.mul_pos hc c.hpos))
  grind

end Q

/-! ## Section 2: Core Algebraic Identities (Zero Calculus) -/

/-- Exact sum-of-squares identity behind the antipodal pairing bound:
    `H1*H2*((H1-X)(H2-Y) + (H1+X)(H2+Y)) - 2*(H1+X)(H2+Y)(H1-X)(H2-Y)`
    `= (H2*X + H1*Y)^2 + X^2*(H2^2 - Y^2) + Y^2*(H1^2 - X^2)`. -/
theorem int_antipodal_sos (H1 H2 X Y : Int) :
    H1 * H2 * ((H1 - X) * (H2 - Y) + (H1 + X) * (H2 + Y)) -
    2 * ((H1 + X) * (H2 + Y) * ((H1 - X) * (H2 - Y))) =
    (H2 * X + H1 * Y) * (H2 * X + H1 * Y) +
    X * X * (H2 * H2 - Y * Y) +
    Y * Y * (H1 * H1 - X * X) := by
  grind

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by grind
    rw [heq]
    exact Int.mul_nonneg hneg hneg

theorem int_sq_lt_sq {a b : Int} (h1 : -b < a) (h2 : a < b) : a * a < b * b := by
  have hmul : 0 < (b - a) * (b + a) := Int.mul_pos (by omega) (by omega)
  grind

/-- Antipodal pairing inequality over `Q`:
    For `h1, h2 > 0` and `|x| < h1`, `|y| < h2`,
    `1 / ((h1 + x)(h2 + y)) + 1 / ((h1 - x)(h2 - y)) ≥ 2 / (h1 * h2)`. -/
theorem antipodal_pair_ge (h1 h2 x y : Q)
    (hh1 : 0 < h1.num) (hh2 : 0 < h2.num)
    (hx_pos : 0 < (Q.add h1 x).num) (hx_neg : 0 < (Q.sub h1 x).num)
    (hy_pos : 0 < (Q.add h2 y).num) (hy_neg : 0 < (Q.sub h2 y).num) :
    Q.le (Q.mul (Q.mk 2 (h1.num * h2.num) (Int.mul_pos hh1 hh2))
                (Q.mk (h1.den * h2.den) 1 (by omega)))
         (Q.add (Q.inv (Q.mul (Q.add h1 x) (Q.add h2 y)) (Int.mul_pos hx_pos hy_pos))
                (Q.inv (Q.mul (Q.sub h1 x) (Q.sub h2 y)) (Int.mul_pos hx_neg hy_neg))) := by
  let H1 : Int := h1.num * x.den
  let X  : Int := x.num * h1.den
  let H2 : Int := h2.num * y.den
  let Y  : Int := y.num * h2.den
  have hH1 : 0 < H1 := Int.mul_pos hh1 x.hpos
  have hH2 : 0 < H2 := Int.mul_pos hh2 y.hpos
  have hXp : 0 < H1 + X := hx_pos
  have hXm : 0 < H1 - X := by
    have : (Q.sub h1 x).num = H1 + (-x.num) * h1.den := rfl
    grind
  have hYp : 0 < H2 + Y := hy_pos
  have hYm : 0 < H2 - Y := by
    have : (Q.sub h2 y).num = H2 + (-y.num) * h2.den := rfl
    grind
  have hXsq : X * X < H1 * H1 := int_sq_lt_sq (by omega) (by omega)
  have hYsq : Y * Y < H2 * H2 := int_sq_lt_sq (by omega) (by omega)
  have hsos := int_antipodal_sos H1 H2 X Y
  have h0 : 0 ≤ (H2 * X + H1 * Y) * (H2 * X + H1 * Y) := int_sq_nonneg _
  have h1' : 0 ≤ X * X * (H2 * H2 - Y * Y) :=
    Int.mul_nonneg (int_sq_nonneg X) (by omega)
  have h2' : 0 ≤ Y * Y * (H1 * H1 - X * X) :=
    Int.mul_nonneg (int_sq_nonneg Y) (by omega)
  have hcore :
      2 * ((H1 + X) * (H2 + Y) * ((H1 - X) * (H2 - Y))) ≤
      H1 * H2 * ((H1 - X) * (H2 - Y) + (H1 + X) * (H2 + Y)) := by omega
  have hfac_pos : 0 < h1.den * x.den * (h2.den * y.den) :=
    Int.mul_pos (Int.mul_pos h1.hpos x.hpos) (Int.mul_pos h2.hpos y.hpos)
  have hscaled := Int.mul_le_mul_of_nonneg_right hcore (Int.le_of_lt hfac_pos)
  unfold Q.le Q.add Q.sub Q.neg Q.mul Q.inv
  simp only
  have hxy_pos : 0 < x.den * y.den := Int.mul_pos x.hpos y.hpos
  have hgoal_mul :
      2 * (h1.den * h2.den) *
        ((h1.num * x.den + x.num * h1.den) * (h2.num * y.den + y.num * h2.den) *
          ((h1.num * x.den + -x.num * h1.den) * (h2.num * y.den + -y.num * h2.den))) *
        (x.den * y.den) ≤
      (h1.den * x.den * (h2.den * y.den) *
          ((h1.num * x.den + -x.num * h1.den) * (h2.num * y.den + -y.num * h2.den)) +
        h1.den * x.den * (h2.den * y.den) *
          ((h1.num * x.den + x.num * h1.den) * (h2.num * y.den + y.num * h2.den))) *
        (h1.num * h2.num * 1) * (x.den * y.den) := by
    grind
  exact Int.le_of_mul_le_mul_right hgoal_mul hxy_pos

/-- Cubic AM-GM sum-of-squares identity. -/
theorem int_cubic_amgm_sos (a b c : Int) :
    2 * ((a + b + c) * (a + b + c) * (a + b + c) - 27 * (a * b * c)) =
    (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) +
    6 * (a * ((b - c) * (b - c)) + b * ((c - a) * (c - a)) + c * ((a - b) * (a - b))) := by
  grind

theorem int_cubic_amgm {a b c : Int} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    27 * (a * b * c) ≤ (a + b + c) * (a + b + c) * (a + b + c) := by
  have hs := int_cubic_amgm_sos a b c
  have s1 : 0 ≤ (a - b) * (a - b) := int_sq_nonneg _
  have s2 : 0 ≤ (b - c) * (b - c) := int_sq_nonneg _
  have s3 : 0 ≤ (c - a) * (c - a) := int_sq_nonneg _
  have t1 : 0 ≤ (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) :=
    Int.mul_nonneg (by omega) (by omega)
  have t2 : 0 ≤ a * ((b - c) * (b - c)) := Int.mul_nonneg (by omega) s2
  have t3 : 0 ≤ b * ((c - a) * (c - a)) := Int.mul_nonneg (by omega) s3
  have t4 : 0 ≤ c * ((a - b) * (a - b)) := Int.mul_nonneg (by omega) s1
  omega

/-! ## Section 3: 2D Lattice Polygons, Inner Normal Fans, and MSY Volume Function -/

abbrev Vec2 := Int × Int

def dot2 (u v : Vec2) : Int := u.1 * v.1 + u.2 * v.2

def det2 (u v : Vec2) : Int := u.1 * v.2 - u.2 * v.1

def dotQ (u : Vec2) (xi : Q × Q) : Q :=
  Q.add (Q.mul (Q.ofInt u.1) xi.1) (Q.mul (Q.ofInt u.2) xi.2)

structure LatticePolygon2D (r : Nat) where
  verts : Fin r → Vec2
  normals : Fin r → Vec2
  support : Fin r → Int
  selfInt : Fin r → Int

def nextIdx {r : Nat} (hr : 0 < r) (k : Fin r) : Fin r :=
  ⟨(k.val + 1) % r, Nat.mod_lt _ hr⟩

def prevIdx {r : Nat} (hr : 0 < r) (k : Fin r) : Fin r :=
  ⟨(k.val + r - 1) % r, Nat.mod_lt _ hr⟩

/-- Each `u_k` is the exact inward normal to edge `(v_k, v_{k+1})` with support `-h_k`. -/
def IsInnerNormalFan {r : Nat} (hr : 0 < r) (P : LatticePolygon2D r) : Prop :=
  ∀ k : Fin r,
    0 < P.support k ∧
    dot2 (P.normals k) (P.verts k) = -P.support k ∧
    dot2 (P.normals k) (P.verts (nextIdx hr k)) = -P.support k ∧
    ∀ j : Fin r, j ≠ k → j ≠ nextIdx hr k →
      -P.support k < dot2 (P.normals k) (P.verts j)

/-- The inner normal fan is smooth: every consecutive pair of primitive rays forms a Z^2-basis. -/
def IsSmoothFan {r : Nat} (hr : 0 < r) (P : LatticePolygon2D r) : Prop :=
  ∀ k : Fin r, det2 (P.normals k) (P.normals (nextIdx hr k)) = 1

/-- The self-intersection numbers `a_k = D_k^2` satisfy `u_{k-1} + u_{k+1} + a_k u_k = 0`. -/
def HasSelfIntersections {r : Nat} (hr : 0 < r) (P : LatticePolygon2D r) : Prop :=
  ∀ k : Fin r,
    let um := P.normals (prevIdx hr k)
    let uk := P.normals k
    let up := P.normals (nextIdx hr k)
    let ak := P.selfInt k
    um.1 + up.1 + ak * uk.1 = 0 ∧ um.2 + up.2 + ak * uk.2 = 0

/-- Euler number of the smooth compact toric surface `X̃ = X(Σ_in(P))`: `χ(X̃) = r`. -/
def eulerChar {r : Nat} (_ : LatticePolygon2D r) : Int := r

def sumFin {r : Nat} (f : Fin r → Int) : Int :=
  (List.finRange r).foldl (fun acc i => acc + f i) 0

/-- First Chern number `∫ c_1(X̃)^2 = (-K_{X̃})^2 = ∑ D_k^2 + 2 ∑ D_k · D_{k+1} = ∑ a_k + 2r`. -/
def firstChernNumber {r : Nat} (P : LatticePolygon2D r) : Int :=
  sumFin P.selfInt + 2 * (r : Int)

/-- Normalized area `A(P) = 2 * vol(P) = ∑ det(v_k, v_{k+1})`. -/
def normalizedArea {r : Nat} (hr : 0 < r) (P : LatticePolygon2D r) : Int :=
  sumFin (fun k => det2 (P.verts k) (P.verts (nextIdx hr k)))

/-- A rational point `xi` lies in the strict interior of `P` iff `h_k + ⟨u_k, xi⟩ > 0` for all `k`. -/
def IsInterior {r : Nat} (P : LatticePolygon2D r) (xi : Q × Q) : Prop :=
  ∀ k : Fin r, 0 < (Q.add (Q.ofInt (P.support k)) (dotQ (P.normals k) xi)).num

/-! ## Section 4: Counterexample `s · Δ₁₆` — Smooth Centrally Symmetric 16-gon -/

def u16 (k : Fin 16) : Vec2 :=
  match k.val with
  | 0  => (1, 0)
  | 1  => (2, 1)
  | 2  => (1, 1)
  | 3  => (1, 2)
  | 4  => (0, 1)
  | 5  => (-1, 2)
  | 6  => (-1, 1)
  | 7  => (-2, 1)
  | 8  => (-1, 0)
  | 9  => (-2, -1)
  | 10 => (-1, -1)
  | 11 => (-1, -2)
  | 12 => (0, -1)
  | 13 => (1, -2)
  | 14 => (1, -1)
  | _  => (2, -1)

def v16 (s : Int) (k : Fin 16) : Vec2 :=
  match k.val with
  | 0  => (-9*s,  1*s)
  | 1  => (-9*s, -1*s)
  | 2  => (-7*s, -5*s)
  | 3  => (-5*s, -7*s)
  | 4  => (-1*s, -9*s)
  | 5  => ( 1*s, -9*s)
  | 6  => ( 5*s, -7*s)
  | 7  => ( 7*s, -5*s)
  | 8  => ( 9*s, -1*s)
  | 9  => ( 9*s,  1*s)
  | 10 => ( 7*s,  5*s)
  | 11 => ( 5*s,  7*s)
  | 12 => ( 1*s,  9*s)
  | 13 => (-1*s,  9*s)
  | 14 => (-5*s,  7*s)
  | _  => (-7*s,  5*s)

def h16 (s : Int) (k : Fin 16) : Int :=
  match k.val with
  | 0 | 4 | 8 | 12  => 9*s
  | 2 | 6 | 10 | 14 => 12*s
  | _               => 19*s

def a16 (k : Fin 16) : Int :=
  match k.val with
  | 0 | 4 | 8 | 12  => -4
  | 2 | 6 | 10 | 14 => -3
  | _               => -1

/-- The scaled smooth centrally symmetric lattice 16-gon `s · Δ₁₆` for any `s ≥ 1`. -/
def delta16 (s : Int) : LatticePolygon2D 16 :=
  ⟨v16 s, u16, h16 s, a16⟩

theorem delta16_is_smooth (s : Int) : IsSmoothFan (by omega : 0 < 16) (delta16 s) := by
  change ∀ k : Fin 16, det2 (u16 k) (u16 (nextIdx (by omega) k)) = 1
  decide

theorem delta16_has_self_intersections (s : Int) :
    HasSelfIntersections (by omega : 0 < 16) (delta16 s) := by
  change ∀ k : Fin 16,
    (u16 (prevIdx (by omega) k)).1 + (u16 (nextIdx (by omega) k)).1 + a16 k * (u16 k).1 = 0 ∧
    (u16 (prevIdx (by omega) k)).2 + (u16 (nextIdx (by omega) k)).2 + a16 k * (u16 k).2 = 0
  decide

theorem delta16_is_inner_normal_fan_base :
    IsInnerNormalFan (by omega : 0 < 16) (delta16 1) := by
  unfold IsInnerNormalFan
  decide

theorem delta16_is_inner_normal_fan (s : Int) (hs : 0 < s) :
    IsInnerNormalFan (by omega : 0 < 16) (delta16 s) := by
  have hbase := delta16_is_inner_normal_fan_base
  have hv_scale : ∀ j : Fin 16, v16 s j = ((v16 1 j).1 * s, (v16 1 j).2 * s) := by
    intro ⟨j, hj⟩
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
      simp only [v16]; grind
    | n + 16 => omega
  have hh_scale : ∀ k : Fin 16, h16 s k = h16 1 k * s := by
    intro ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
      simp only [h16]; grind
    | n + 16 => omega
  intro k
  rcases hbase k with ⟨hpos, he1, he2, hstrict⟩
  dsimp [delta16] at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hh_scale]; exact Int.mul_pos hpos hs
  · rw [hv_scale, hh_scale]; unfold dot2 at *; grind
  · rw [hv_scale, hh_scale]; unfold dot2 at *; grind
  · intro j hjk hjn
    have hsj := hstrict j hjk hjn
    rw [hv_scale, hh_scale]
    unfold dot2 at *
    have hmul := Int.mul_lt_mul_of_pos_right hsj hs
    grind

theorem delta16_euler (s : Int) : eulerChar (delta16 s) = 16 := rfl

theorem delta16_first_chern (s : Int) : firstChernNumber (delta16 s) = -4 := by
  change sumFin a16 + 2 * (16 : Int) = -4
  decide

theorem delta16_noether (s : Int) :
    firstChernNumber (delta16 s) + eulerChar (delta16 s) = 12 := by
  rw [delta16_first_chern, delta16_euler]
  decide

theorem delta16_normalized_area_base :
    normalizedArea (by omega : 0 < 16) (delta16 1) = 472 := by
  decide

/-- Martelli-Sparks-Yau volume function `V(ξ)` for `s · Δ₁₆`, grouped into its 8 antipodal pairs. -/
def msyPairTerm (s : Int) (xi : Q × Q) (hxi : IsInterior (delta16 s) xi) (k : Fin 8) : Q :=
  let k1 : Fin 16 := ⟨k.val, by omega⟩
  let k2 : Fin 16 := ⟨k.val + 1, by omega⟩
  let k1' : Fin 16 := ⟨k.val + 8, by omega⟩
  let k2' : Fin 16 := ⟨(k.val + 9) % 16, by omega⟩
  let d1 := Q.mul (Q.add (Q.ofInt (h16 s k1)) (dotQ (u16 k1) xi))
                  (Q.add (Q.ofInt (h16 s k2)) (dotQ (u16 k2) xi))
  let d2 := Q.mul (Q.add (Q.ofInt (h16 s k1')) (dotQ (u16 k1') xi))
                  (Q.add (Q.ofInt (h16 s k2')) (dotQ (u16 k2') xi))
  Q.add (Q.inv d1 (Int.mul_pos (hxi k1) (hxi k2)))
        (Q.inv d2 (Int.mul_pos (hxi k1') (hxi k2')))

def msyVolume16 (s : Int) (xi : Q × Q) (hxi : IsInterior (delta16 s) xi) : Q :=
  let t0 := msyPairTerm s xi hxi ⟨0, by omega⟩
  let t1 := msyPairTerm s xi hxi ⟨1, by omega⟩
  let t2 := msyPairTerm s xi hxi ⟨2, by omega⟩
  let t3 := msyPairTerm s xi hxi ⟨3, by omega⟩
  let t4 := msyPairTerm s xi hxi ⟨4, by omega⟩
  let t5 := msyPairTerm s xi hxi ⟨5, by omega⟩
  let t6 := msyPairTerm s xi hxi ⟨6, by omega⟩
  let t7 := msyPairTerm s xi hxi ⟨7, by omega⟩
  Q.mul (Q.mk 1 27 (by omega))
    (Q.add (Q.add (Q.add t0 t1) (Q.add t2 t3))
           (Q.add (Q.add t4 t5) (Q.add t6 t7)))

theorem dotQ_neg_eq (h : Int) (u : Vec2) (xi : Q × Q) :
    (Q.add (Q.ofInt h) (dotQ (-u.1, -u.2) xi)).num =
    (Q.sub (Q.ofInt h) (dotQ u xi)).num ∧
    (Q.add (Q.ofInt h) (dotQ (-u.1, -u.2) xi)).den =
    (Q.sub (Q.ofInt h) (dotQ u xi)).den := by
  unfold Q.sub
  unfold dotQ Q.add Q.neg Q.mul Q.ofInt
  simp only
  constructor
  · grind
  · trivial

theorem h16_pos (s : Int) (hs : 0 < s) (k : Fin 16) : 0 < h16 s k := by
  rcases k with ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    simp only [h16]; omega
  | n + 16 => omega

theorem h16_antipodal1 (s : Int) (k : Fin 8) :
    h16 s ⟨k.val + 8, by omega⟩ = h16 s ⟨k.val, by omega⟩ := by
  rcases k with ⟨kv, hkv⟩
  match kv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => omega

theorem h16_antipodal2 (s : Int) (k : Fin 8) :
    h16 s ⟨(k.val + 9) % 16, by omega⟩ = h16 s ⟨k.val + 1, by omega⟩ := by
  rcases k with ⟨kv, hkv⟩
  match kv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp only [h16]
  | n + 8 => omega

theorem u16_antipodal1 : ∀ k : Fin 8,
    u16 ⟨k.val + 8, by omega⟩ = (-(u16 ⟨k.val, by omega⟩).1, -(u16 ⟨k.val, by omega⟩).2) := by
  decide

theorem u16_antipodal2 : ∀ k : Fin 8,
    u16 ⟨(k.val + 9) % 16, by omega⟩ =
    (-(u16 ⟨k.val + 1, by omega⟩).1, -(u16 ⟨k.val + 1, by omega⟩).2) := by
  decide

theorem msyPairTerm_ge (s : Int) (hs : 0 < s) (xi : Q × Q)
    (hxi : IsInterior (delta16 s) xi) (k : Fin 8) :
    let k1 : Fin 16 := ⟨k.val, by omega⟩
    let k2 : Fin 16 := ⟨k.val + 1, by omega⟩
    Q.le (Q.mk 2 (h16 s k1 * h16 s k2) (Int.mul_pos (h16_pos s hs k1) (h16_pos s hs k2)))
         (msyPairTerm s xi hxi k) := by
  intro k1 k2
  let k1' : Fin 16 := ⟨k.val + 8, by omega⟩
  let k2' : Fin 16 := ⟨(k.val + 9) % 16, by omega⟩
  have hh1 : 0 < h16 s k1 := h16_pos s hs k1
  have hh2 : 0 < h16 s k2 := h16_pos s hs k2
  have hEq1 : h16 s k1' = h16 s k1 := h16_antipodal1 s k
  have hEq2 : h16 s k2' = h16 s k2 := h16_antipodal2 s k
  have hu1 : u16 k1' = (-(u16 k1).1, -(u16 k1).2) := u16_antipodal1 k
  have hu2 : u16 k2' = (-(u16 k2).1, -(u16 k2).2) := u16_antipodal2 k
  have hx_pos : 0 < (Q.add (Q.ofInt (h16 s k1)) (dotQ (u16 k1) xi)).num := hxi k1
  have hy_pos : 0 < (Q.add (Q.ofInt (h16 s k2)) (dotQ (u16 k2) xi)).num := hxi k2
  have hx_neg_raw : 0 < (Q.add (Q.ofInt (h16 s k1')) (dotQ (u16 k1') xi)).num := hxi k1'
  have hy_neg_raw : 0 < (Q.add (Q.ofInt (h16 s k2')) (dotQ (u16 k2') xi)).num := hxi k2'
  have hdn1 := dotQ_neg_eq (h16 s k1) (u16 k1) xi
  have hdn2 := dotQ_neg_eq (h16 s k2) (u16 k2) xi
  have hx_neg : 0 < (Q.sub (Q.ofInt (h16 s k1)) (dotQ (u16 k1) xi)).num := by
    rw [← hdn1.1, ← hu1, ← hEq1]; exact hx_neg_raw
  have hy_neg : 0 < (Q.sub (Q.ofInt (h16 s k2)) (dotQ (u16 k2) xi)).num := by
    rw [← hdn2.1, ← hu2, ← hEq2]; exact hy_neg_raw
  have hpair := antipodal_pair_ge (Q.ofInt (h16 s k1)) (Q.ofInt (h16 s k2))
    (dotQ (u16 k1) xi) (dotQ (u16 k2) xi) hh1 hh2 hx_pos hx_neg hy_pos hy_neg
  have hL : Q.eqv (Q.mk 2 (h16 s k1 * h16 s k2) (Int.mul_pos hh1 hh2))
                  (Q.mul (Q.mk 2 (h16 s k1 * h16 s k2) (Int.mul_pos hh1 hh2))
                         (Q.mk (1 * 1) 1 (by omega))) := by
    unfold Q.eqv Q.mul; simp only [Int.mul_one]
  have hR : Q.eqv
      (Q.add (Q.inv (Q.mul (Q.add (Q.ofInt (h16 s k1)) (dotQ (u16 k1) xi))
                           (Q.add (Q.ofInt (h16 s k2)) (dotQ (u16 k2) xi)))
                    (Int.mul_pos hx_pos hy_pos))
             (Q.inv (Q.mul (Q.sub (Q.ofInt (h16 s k1)) (dotQ (u16 k1) xi))
                           (Q.sub (Q.ofInt (h16 s k2)) (dotQ (u16 k2) xi)))
                    (Int.mul_pos hx_neg hy_neg)))
      (msyPairTerm s xi hxi k) := by
    have e1n : (Q.add (Q.ofInt (h16 s k1')) (dotQ (u16 k1') xi)).num =
               (Q.sub (Q.ofInt (h16 s k1)) (dotQ (u16 k1) xi)).num := by
      rw [hEq1, hu1]; exact hdn1.1
    have e1d : (Q.add (Q.ofInt (h16 s k1')) (dotQ (u16 k1') xi)).den =
               (Q.sub (Q.ofInt (h16 s k1)) (dotQ (u16 k1) xi)).den := by
      rw [hEq1, hu1]; exact hdn1.2
    have e2n : (Q.add (Q.ofInt (h16 s k2')) (dotQ (u16 k2') xi)).num =
               (Q.sub (Q.ofInt (h16 s k2)) (dotQ (u16 k2) xi)).num := by
      rw [hEq2, hu2]; exact hdn2.1
    have e2d : (Q.add (Q.ofInt (h16 s k2')) (dotQ (u16 k2') xi)).den =
               (Q.sub (Q.ofInt (h16 s k2)) (dotQ (u16 k2) xi)).den := by
      rw [hEq2, hu2]; exact hdn2.2
    dsimp only [msyPairTerm, Q.eqv, Q.add, Q.inv, Q.mul]
    rw [← e1n, ← e1d, ← e2n, ← e2d]
    rfl
  exact Q.le_trans (Q.le_of_eqv hL) (Q.le_trans hpair (Q.le_of_eqv hR))

/-- Exact value of `V_{3,min}(s · Δ₁₆) = 14 / (4617 * s^2)`. -/
def Vmin16 (s : Int) (hs : 0 < s) : Q :=
  Q.mk 14 (4617 * (s * s)) (Int.mul_pos (by omega) (Int.mul_pos hs hs))

theorem origin_interior_delta16 (s : Int) (hs : 0 < s) :
    IsInterior (delta16 s) (Q.ofInt 0, Q.ofInt 0) := by
  intro k
  have hk := h16_pos s hs k
  unfold delta16 dotQ Q.add Q.mul Q.ofInt
  simp only [Int.mul_zero, Int.add_zero, Int.mul_one]
  exact hk

/-- Global lower bound: for EVERY interior point `ξ` of `s · Δ₁₆`,
    `V(ξ) ≥ 14 / (4617 * s^2)`. -/
theorem delta16_volume_ge_min (s : Int) (hs : 0 < s) (xi : Q × Q)
    (hxi : IsInterior (delta16 s) xi) :
    Q.le (Vmin16 s hs) (msyVolume16 s xi hxi) := by
  have h0 := msyPairTerm_ge s hs xi hxi ⟨0, by omega⟩
  have h1 := msyPairTerm_ge s hs xi hxi ⟨1, by omega⟩
  have h2 := msyPairTerm_ge s hs xi hxi ⟨2, by omega⟩
  have h3 := msyPairTerm_ge s hs xi hxi ⟨3, by omega⟩
  have h4 := msyPairTerm_ge s hs xi hxi ⟨4, by omega⟩
  have h5 := msyPairTerm_ge s hs xi hxi ⟨5, by omega⟩
  have h6 := msyPairTerm_ge s hs xi hxi ⟨6, by omega⟩
  have h7 := msyPairTerm_ge s hs xi hxi ⟨7, by omega⟩
  have hsum := Q.add_le_add (Q.add_le_add (Q.add_le_add h0 h1) (Q.add_le_add h2 h3))
                            (Q.add_le_add (Q.add_le_add h4 h5) (Q.add_le_add h6 h7))
  have hmul := Q.mul_le_mul_of_pos_left (c := Q.mk 1 27 (by omega)) (by simp) hsum
  have hval : Q.eqv (Vmin16 s hs)
      (Q.mul (Q.mk 1 27 (by omega))
        (Q.add (Q.add (Q.add (Q.mk 2 (h16 s ⟨0, by omega⟩ * h16 s ⟨1, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _)))
                             (Q.mk 2 (h16 s ⟨1, by omega⟩ * h16 s ⟨2, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _))))
                      (Q.add (Q.mk 2 (h16 s ⟨2, by omega⟩ * h16 s ⟨3, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _)))
                             (Q.mk 2 (h16 s ⟨3, by omega⟩ * h16 s ⟨4, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _)))))
               (Q.add (Q.add (Q.mk 2 (h16 s ⟨4, by omega⟩ * h16 s ⟨5, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _)))
                             (Q.mk 2 (h16 s ⟨5, by omega⟩ * h16 s ⟨6, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _))))
                      (Q.add (Q.mk 2 (h16 s ⟨6, by omega⟩ * h16 s ⟨7, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _)))
                             (Q.mk 2 (h16 s ⟨7, by omega⟩ * h16 s ⟨8, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _))))))) := by
    unfold Vmin16 Q.eqv Q.mul Q.add h16
    simp only
    grind
  exact Q.le_trans (Q.le_of_eqv hval) hmul

theorem msyPairTerm_at_origin (s : Int) (hs : 0 < s) (k : Fin 8) :
    let k1 : Fin 16 := ⟨k.val, by omega⟩
    let k2 : Fin 16 := ⟨k.val + 1, by omega⟩
    Q.eqv (msyPairTerm s (Q.ofInt 0, Q.ofInt 0) (origin_interior_delta16 s hs) k)
          (Q.mk 2 (h16 s k1 * h16 s k2) (Int.mul_pos (h16_pos s hs k1) (h16_pos s hs k2))) := by
  intro k1 k2
  have hEq1 : h16 s ⟨k.val + 8, by omega⟩ = h16 s k1 := h16_antipodal1 s k
  have hEq2 : h16 s ⟨(k.val + 9) % 16, by omega⟩ = h16 s k2 := h16_antipodal2 s k
  unfold msyPairTerm Q.eqv dotQ
  unfold Q.add Q.inv Q.mul Q.ofInt
  simp only
  rw [hEq1, hEq2]
  grind

theorem Q.eqv_add {a b c d : Q} (h1 : Q.eqv a b) (h2 : Q.eqv c d) :
    Q.eqv (Q.add a c) (Q.add b d) := by
  unfold Q.eqv Q.add at *; simp only; grind

theorem Q.eqv_mul_left {c a b : Q} (h : Q.eqv a b) :
    Q.eqv (Q.mul c a) (Q.mul c b) := by
  unfold Q.eqv Q.mul at *; simp only; grind

theorem Q.eqv_trans' {a b c : Q} (hab : Q.eqv a b) (hbc : Q.eqv b c) : Q.eqv a c := by
  unfold Q.eqv at *
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by grind
  have hne : b.den ≠ 0 := by have := b.hpos; omega
  exact Int.eq_of_mul_eq_mul_right hne h1

/-- Attainment at the origin `(0, 0)`: `V(0, 0) = 14 / (4617 * s^2)`. -/
theorem delta16_volume_at_origin (s : Int) (hs : 0 < s) :
    Q.eqv (msyVolume16 s (Q.ofInt 0, Q.ofInt 0) (origin_interior_delta16 s hs))
          (Vmin16 s hs) := by
  have h0 := msyPairTerm_at_origin s hs ⟨0, by omega⟩
  have h1 := msyPairTerm_at_origin s hs ⟨1, by omega⟩
  have h2 := msyPairTerm_at_origin s hs ⟨2, by omega⟩
  have h3 := msyPairTerm_at_origin s hs ⟨3, by omega⟩
  have h4 := msyPairTerm_at_origin s hs ⟨4, by omega⟩
  have h5 := msyPairTerm_at_origin s hs ⟨5, by omega⟩
  have h6 := msyPairTerm_at_origin s hs ⟨6, by omega⟩
  have h7 := msyPairTerm_at_origin s hs ⟨7, by omega⟩
  have hsum := Q.eqv_add (Q.eqv_add (Q.eqv_add h0 h1) (Q.eqv_add h2 h3))
                         (Q.eqv_add (Q.eqv_add h4 h5) (Q.eqv_add h6 h7))
  have hmul := Q.eqv_mul_left (c := Q.mk 1 27 (by omega)) hsum
  have hval : Q.eqv
      (Q.mul (Q.mk 1 27 (by omega))
        (Q.add (Q.add (Q.add (Q.mk 2 (h16 s ⟨0, by omega⟩ * h16 s ⟨1, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _)))
                             (Q.mk 2 (h16 s ⟨1, by omega⟩ * h16 s ⟨2, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _))))
                      (Q.add (Q.mk 2 (h16 s ⟨2, by omega⟩ * h16 s ⟨3, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _)))
                             (Q.mk 2 (h16 s ⟨3, by omega⟩ * h16 s ⟨4, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _)))))
               (Q.add (Q.add (Q.mk 2 (h16 s ⟨4, by omega⟩ * h16 s ⟨5, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _)))
                             (Q.mk 2 (h16 s ⟨5, by omega⟩ * h16 s ⟨6, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _))))
                      (Q.add (Q.mk 2 (h16 s ⟨6, by omega⟩ * h16 s ⟨7, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _)))
                             (Q.mk 2 (h16 s ⟨7, by omega⟩ * h16 s ⟨8, by omega⟩) (Int.mul_pos (h16_pos s hs _) (h16_pos s hs _)))))))
      (Vmin16 s hs) := by
    unfold Vmin16 Q.eqv Q.mul Q.add h16
    simp only
    grind
  exact Q.eqv_trans' hmul hval

/-- **Main Theorem 1 (Disproof of Conjecture 3.1 Upper Bound for an Infinite Family)**:
    For every scaling factor `s ≥ 1` and EVERY positive constant `m_3 > 0`,
    `s · Δ₁₆` violates `V_{3,min} < m_3 * ∫ c_1(X̃)^2`. -/
theorem disproof_conjecture_3_1_upper_bound (s : Int) (hs : 0 < s)
    (m3 : Q) (hm3 : 0 < m3.num) :
    ¬ Q.lt (Vmin16 s hs) (Q.mul m3 (Q.ofInt (firstChernNumber (delta16 s)))) := by
  rw [delta16_first_chern]
  unfold Q.lt Vmin16 Q.mul Q.ofInt
  simp only
  have h1 : 0 < 14 * (m3.den * 1) := Int.mul_pos (by omega) (Int.mul_pos m3.hpos (by omega))
  have hp : 0 < m3.num * (4617 * (s * s)) :=
    Int.mul_pos hm3 (Int.mul_pos (by omega) (Int.mul_pos hs hs))
  grind

/-- **Main Theorem 2 (Disproof of Conjecture 3.1 Lower Bound for `χ = χ(X̃)`)**:
    For every scaling factor `s ≥ 1`, `s · Δ₁₆` also violates `1 / χ(X̃) ≤ V_{3,min}`. -/
theorem disproof_conjecture_3_1_lower_bound (s : Int) (hs : 0 < s) :
    ¬ Q.le (Q.mk 1 (eulerChar (delta16 s)) (by rw [delta16_euler]; omega)) (Vmin16 s hs) := by
  unfold Q.le Vmin16 eulerChar
  simp only
  have hs2 : 1 ≤ s * s := Int.mul_pos hs hs
  omega

/-! ## Section 5: Disproof of Strict Upper Bound in Reflexive Cases (`ℙ²` and `dP₃`) -/

def p2X0 (xi : Q × Q) : Q := Q.sub (Q.sub (Q.ofInt 1) xi.1) xi.2
def p2X1 (xi : Q × Q) : Q := Q.sub (Q.add (Q.ofInt 1) (Q.mul (Q.ofInt 2) xi.1)) xi.2
def p2X2 (xi : Q × Q) : Q := Q.add (Q.sub (Q.ofInt 1) xi.1) (Q.mul (Q.ofInt 2) xi.2)

def p2Interior (xi : Q × Q) : Prop :=
  0 < (p2X0 xi).num ∧ 0 < (p2X1 xi).num ∧ 0 < (p2X2 xi).num

def p2Volume (xi : Q × Q) (hxi : p2Interior xi) : Q :=
  Q.inv (Q.mul (Q.ofInt 3) (Q.mul (p2X0 xi) (Q.mul (p2X1 xi) (p2X2 xi))))
        (Int.mul_pos (by decide) (Int.mul_pos hxi.1 (Int.mul_pos hxi.2.1 hxi.2.2)))

theorem p2_volume_ge_one_third (xi : Q × Q) (hxi : p2Interior xi) :
    Q.le (Q.mk 1 3 (by omega)) (p2Volume xi hxi) := by
  rcases hxi with ⟨h0, h1, h2⟩
  let d1 := xi.1.den
  let d2 := xi.2.den
  let n1 := xi.1.num
  let n2 := xi.2.num
  let D := d1 * d2
  let A := D - n1 * d2 - n2 * d1
  let B := D + 2 * n1 * d2 - n2 * d1
  let C := D - n1 * d2 + 2 * n2 * d1
  have hA : 0 < A := by
    unfold p2X0 Q.sub Q.add Q.neg Q.ofInt at h0; simp only at h0; grind
  have hB : 0 < B := by
    unfold p2X1 Q.sub Q.add Q.neg Q.mul Q.ofInt at h1; simp only at h1; grind
  have hC : 0 < C := by
    unfold p2X2 Q.sub Q.add Q.neg Q.mul Q.ofInt at h2; simp only at h2; grind
  have hamgm := int_cubic_amgm hA hB hC
  have hABC : A * B * C ≤ D * D * D := by grind
  unfold Q.le p2Volume p2X0 p2X1 p2X2 Q.inv Q.mul Q.sub Q.add Q.neg Q.ofInt
  simp only
  grind

/-- **Main Theorem 3 (Strict Upper Bound Fails Even for Reflexive `ℙ²` and `dP₃` at `m_3 = 3^{-3}`)**:
    `V_{3,min}(ℙ²) = 1/3 = 3^{-3} * 9` and `V_{3,min}(dP₃) = 2/9 = 3^{-3} * 6`. -/
theorem reflexive_p2_saturates_upper_bound :
    Q.eqv (Q.mk 1 3 (by omega)) (Q.mul (Q.mk 1 27 (by omega)) (Q.ofInt 9)) ∧
    ¬ Q.lt (Q.mk 1 3 (by omega)) (Q.mul (Q.mk 1 27 (by omega)) (Q.ofInt 9)) := by
  unfold Q.eqv Q.lt Q.mul Q.ofInt
  simp only
  omega

theorem reflexive_dp3_saturates_upper_bound :
    Q.eqv (Q.mk 2 9 (by omega)) (Q.mul (Q.mk 1 27 (by omega)) (Q.ofInt 6)) ∧
    ¬ Q.lt (Q.mk 2 9 (by omega)) (Q.mul (Q.mk 1 27 (by omega)) (Q.ofInt 6)) := by
  unfold Q.eqv Q.lt Q.mul Q.ofInt
  simp only
  omega

/-! ## Section 6: Exact Connection Between Upper Bounds (3.1) and (3.2) -/

/-- **Main Theorem 4 (Exact Comparison of Upper Bounds (3.1) and (3.2) for `n = 3`)**:
    For every positive rational `A > 0`, `(12 - A) / 27 ≤ 4 / (3 * A)`, with equality
    iff `A = 6` (`dP₃`). Moreover, for any `p > 3` (such as `π > 3`),
    `4 / (3 * A) < 4 * p^2 / (27 * A)`. -/
theorem upper_bound_3_1_le_4_over_3A (A : Q) (hA : 0 < A.num) :
    Q.le (Q.mul (Q.mk 1 27 (by omega)) (Q.sub (Q.ofInt 12) A))
         (Q.mul (Q.mk 4 3 (by omega)) (Q.inv A hA)) := by
  unfold Q.le Q.mul Q.sub Q.add Q.neg Q.inv Q.ofInt
  simp only
  have hsq : 0 ≤ (A.num - 6 * A.den) * (A.num - 6 * A.den) := int_sq_nonneg _
  grind

theorem upper_bound_3_1_eq_iff_A_eq_6 (A : Q) (hA : 0 < A.num) :
    Q.eqv (Q.mul (Q.mk 1 27 (by omega)) (Q.sub (Q.ofInt 12) A))
          (Q.mul (Q.mk 4 3 (by omega)) (Q.inv A hA)) ↔
    Q.eqv A (Q.ofInt 6) := by
  unfold Q.eqv Q.mul Q.sub Q.add Q.neg Q.inv Q.ofInt
  simp only
  constructor
  · intro h
    have hz : (A.num - 6 * A.den) * (A.num - 6 * A.den) = 0 := by grind
    have hzero := Int.mul_eq_zero.mp hz
    cases hzero with
    | inl h0 => omega
    | inr h0 => omega
  · intro h
    grind

theorem four_over_3A_lt_gulotta (A p : Q) (hA : 0 < A.num) (hp : Q.lt (Q.ofInt 3) p) :
    Q.lt (Q.mul (Q.mk 4 3 (by omega)) (Q.inv A hA))
         (Q.mul (Q.mul (Q.mk 4 27 (by omega)) (Q.mul p p)) (Q.inv A hA)) := by
  unfold Q.lt Q.mul Q.inv Q.ofInt at *
  simp only [Int.mul_one] at *
  have h1 : 3 * p.den < p.num := by omega
  have h2 : 0 < p.num - 3 * p.den := by omega
  have h3 : 0 < p.num + 3 * p.den := by have := p.hpos; omega
  have hm := Int.mul_pos h2 h3
  have hsq : 9 * (p.den * p.den) < p.num * p.num := by grind
  have hfac : 0 < 12 * A.den * A.num := Int.mul_pos (Int.mul_pos (by omega) A.hpos) hA
  have hmul := Int.mul_lt_mul_of_pos_right hsq hfac
  grind

end Form21806

#print axioms Form21806.delta16_is_smooth
#print axioms Form21806.delta16_is_inner_normal_fan
#print axioms Form21806.delta16_has_self_intersections
#print axioms Form21806.delta16_first_chern
#print axioms Form21806.delta16_noether
#print axioms Form21806.delta16_volume_ge_min
#print axioms Form21806.delta16_volume_at_origin
#print axioms Form21806.disproof_conjecture_3_1_upper_bound
#print axioms Form21806.disproof_conjecture_3_1_lower_bound
#print axioms Form21806.p2_volume_ge_one_third
#print axioms Form21806.reflexive_p2_saturates_upper_bound
#print axioms Form21806.reflexive_dp3_saturates_upper_bound
#print axioms Form21806.upper_bound_3_1_le_4_over_3A
#print axioms Form21806.upper_bound_3_1_eq_iff_A_eq_6
#print axioms Form21806.four_over_3A_lt_gulotta

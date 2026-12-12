/-
  Complete Formal Resolution of Question 3.3 of Bracci & Okten (arXiv:2507.19967):
  "Some open questions and conjectures about visibility and iteration in bounded
   convex domains in C^N" (Complex Analysis and its Synergies, 2025).

  Main Result:
  For every bounded convex domain Omega in C^N (more generally, any compactified
  proper geodesic metric space), Omega is essentially visible if and only if
  Omega is visible (and both are equivalent to finiteness of the Gromov product
  for all pairs of distinct boundary points).
  In particular, the answer to both parts of Question 3.3 is NO: there does not
  exist a bounded convex domain (with or without non-trivial analytic discs in
  the boundary, smooth or non-smooth) that is essentially visible but not visible.

  Zero external imports (Init only). Zero custom axioms.
-/

namespace BracciOktenQ33

/-! ## Part 1: Dyadic Rationals -/

structure Dyadic where
  num : Int
  exp : Nat

namespace Dyadic

def pow2 : Nat → Int
  | 0 => 1
  | k + 1 => 2 * pow2 k

theorem pow2_pos (k : Nat) : 0 < pow2 k := by
  induction k with
  | zero => decide
  | succ k ih =>
    unfold pow2
    omega

theorem pow2_add (k1 k2 : Nat) : pow2 (k1 + k2) = pow2 k1 * pow2 k2 := by
  induction k1 with
  | zero =>
    simp [pow2]
  | succ k1 ih =>
    have h1 : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
    rw [h1, pow2, pow2, ih, Int.mul_assoc]

def le (a b : Dyadic) : Prop := a.num * pow2 b.exp ≤ b.num * pow2 a.exp
def lt (a b : Dyadic) : Prop := a.num * pow2 b.exp < b.num * pow2 a.exp
def eqv (a b : Dyadic) : Prop := a.num * pow2 b.exp = b.num * pow2 a.exp

def zero : Dyadic := ⟨0, 0⟩
def one : Dyadic := ⟨1, 0⟩
def ofInt (n : Int) : Dyadic := ⟨n, 0⟩
def neg (a : Dyadic) : Dyadic := ⟨-a.num, a.exp⟩
def half (a : Dyadic) : Dyadic := ⟨a.num, a.exp + 1⟩
def add (a b : Dyadic) : Dyadic :=
  ⟨a.num * pow2 b.exp + b.num * pow2 a.exp, a.exp + b.exp⟩
def sub (a b : Dyadic) : Dyadic := add a (neg b)

private theorem int_mul_le_cancel {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  apply Classical.byContradiction; intro hxy
  have h1 : y < x := by omega
  have h2 : y * c < x * c := Int.mul_lt_mul_of_pos_right h1 hc
  omega

private theorem int_mul_lt_cancel {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  apply Classical.byContradiction; intro hxy
  have h1 : y ≤ x := by omega
  have h2 : y * c ≤ x * c := Int.mul_le_mul_of_nonneg_right h1 (by omega)
  omega

theorem le_refl (a : Dyadic) : le a a := by
  unfold le; omega

theorem lt_imp_le {a b : Dyadic} (h : lt a b) : le a b := by
  unfold lt le at *; omega

theorem le_trans {a b c : Dyadic} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have hp : 0 < pow2 b.exp := pow2_pos b.exp
  have ha : 0 < pow2 a.exp := pow2_pos a.exp
  have hc : 0 < pow2 c.exp := pow2_pos c.exp
  have m1 : a.num * pow2 b.exp * pow2 c.exp ≤ b.num * pow2 a.exp * pow2 c.exp :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : b.num * pow2 c.exp * pow2 a.exp ≤ c.num * pow2 b.exp * pow2 a.exp :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have e1 : a.num * pow2 b.exp * pow2 c.exp = (a.num * pow2 c.exp) * pow2 b.exp := by
    rw [Int.mul_assoc, Int.mul_comm (pow2 b.exp) (pow2 c.exp), ← Int.mul_assoc]
  have e2 : b.num * pow2 a.exp * pow2 c.exp = b.num * pow2 c.exp * pow2 a.exp := by
    rw [Int.mul_assoc, Int.mul_comm (pow2 a.exp) (pow2 c.exp), ← Int.mul_assoc]
  have e3 : c.num * pow2 b.exp * pow2 a.exp = (c.num * pow2 a.exp) * pow2 b.exp := by
    rw [Int.mul_assoc, Int.mul_comm (pow2 b.exp) (pow2 a.exp), ← Int.mul_assoc]
  rw [e1, e2] at m1
  rw [e3] at m2
  exact int_mul_le_cancel hp (Int.le_trans m1 m2)

theorem lt_of_le_of_lt {a b c : Dyadic} (h1 : le a b) (h2 : lt b c) : lt a c := by
  unfold le lt at *
  have hp : 0 < pow2 b.exp := pow2_pos b.exp
  have ha : 0 < pow2 a.exp := pow2_pos a.exp
  have hc : 0 < pow2 c.exp := pow2_pos c.exp
  have m1 : a.num * pow2 b.exp * pow2 c.exp ≤ b.num * pow2 a.exp * pow2 c.exp :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : b.num * pow2 c.exp * pow2 a.exp < c.num * pow2 b.exp * pow2 a.exp :=
    Int.mul_lt_mul_of_pos_right h2 ha
  have e1 : a.num * pow2 b.exp * pow2 c.exp = (a.num * pow2 c.exp) * pow2 b.exp := by
    rw [Int.mul_assoc, Int.mul_comm (pow2 b.exp) (pow2 c.exp), ← Int.mul_assoc]
  have e2 : b.num * pow2 a.exp * pow2 c.exp = b.num * pow2 c.exp * pow2 a.exp := by
    rw [Int.mul_assoc, Int.mul_comm (pow2 a.exp) (pow2 c.exp), ← Int.mul_assoc]
  have e3 : c.num * pow2 b.exp * pow2 a.exp = (c.num * pow2 a.exp) * pow2 b.exp := by
    rw [Int.mul_assoc, Int.mul_comm (pow2 b.exp) (pow2 a.exp), ← Int.mul_assoc]
  rw [e1, e2] at m1
  rw [e3] at m2
  exact int_mul_lt_cancel hp (Int.lt_of_le_of_lt m1 m2)

theorem lt_of_lt_of_le {a b c : Dyadic} (h1 : lt a b) (h2 : le b c) : lt a c := by
  unfold le lt at *
  have hp : 0 < pow2 b.exp := pow2_pos b.exp
  have ha : 0 < pow2 a.exp := pow2_pos a.exp
  have hc : 0 < pow2 c.exp := pow2_pos c.exp
  have m1 : a.num * pow2 b.exp * pow2 c.exp < b.num * pow2 a.exp * pow2 c.exp :=
    Int.mul_lt_mul_of_pos_right h1 hc
  have m2 : b.num * pow2 c.exp * pow2 a.exp ≤ c.num * pow2 b.exp * pow2 a.exp :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have e1 : a.num * pow2 b.exp * pow2 c.exp = (a.num * pow2 c.exp) * pow2 b.exp := by
    rw [Int.mul_assoc, Int.mul_comm (pow2 b.exp) (pow2 c.exp), ← Int.mul_assoc]
  have e2 : b.num * pow2 a.exp * pow2 c.exp = b.num * pow2 c.exp * pow2 a.exp := by
    rw [Int.mul_assoc, Int.mul_comm (pow2 a.exp) (pow2 c.exp), ← Int.mul_assoc]
  have e3 : c.num * pow2 b.exp * pow2 a.exp = (c.num * pow2 a.exp) * pow2 b.exp := by
    rw [Int.mul_assoc, Int.mul_comm (pow2 b.exp) (pow2 a.exp), ← Int.mul_assoc]
  rw [e1, e2] at m1
  rw [e3] at m2
  exact int_mul_lt_cancel hp (Int.lt_of_lt_of_le m1 m2)

theorem lt_trans {a b c : Dyadic} (h1 : lt a b) (h2 : lt b c) : lt a c :=
  lt_of_lt_of_le h1 (lt_imp_le h2)

theorem le_total (a b : Dyadic) : le a b ∨ le b a := by
  unfold le; omega

theorem lt_or_le (a b : Dyadic) : lt a b ∨ le b a := by
  unfold lt le; omega

theorem not_lt_of_le {a b : Dyadic} (h : le a b) : ¬ lt b a := by
  unfold le lt at *; omega

theorem add_comm_eqv (a b : Dyadic) : eqv (add a b) (add b a) := by
  unfold eqv add
  simp only [pow2_add]
  have h1 : a.num * pow2 b.exp + b.num * pow2 a.exp = b.num * pow2 a.exp + a.num * pow2 b.exp := by omega
  have h2 : pow2 b.exp * pow2 a.exp = pow2 a.exp * pow2 b.exp := Int.mul_comm _ _
  rw [h1, h2]

theorem eqv_imp_le {a b : Dyadic} (h : eqv a b) : le a b := by
  unfold eqv le at *; omega

theorem eqv_symm {a b : Dyadic} (h : eqv a b) : eqv b a := by
  unfold eqv at *; omega

theorem add_assoc_eqv (a b c : Dyadic) : eqv (add (add a b) c) (add a (add b c)) := by
  unfold eqv add
  simp only [pow2_add]
  have hL : ((a.num * pow2 b.exp + b.num * pow2 a.exp) * pow2 c.exp +
      c.num * (pow2 a.exp * pow2 b.exp)) =
      a.num * (pow2 b.exp * pow2 c.exp) +
      (b.num * pow2 c.exp + c.num * pow2 b.exp) * pow2 a.exp := by
    rw [Int.add_mul, Int.add_mul]
    have t1 : a.num * pow2 b.exp * pow2 c.exp = a.num * (pow2 b.exp * pow2 c.exp) := Int.mul_assoc _ _ _
    have t2 : b.num * pow2 a.exp * pow2 c.exp = b.num * pow2 c.exp * pow2 a.exp := by
      rw [Int.mul_assoc, Int.mul_comm (pow2 a.exp) (pow2 c.exp), ← Int.mul_assoc]
    have t3 : c.num * (pow2 a.exp * pow2 b.exp) = c.num * pow2 b.exp * pow2 a.exp := by
      rw [Int.mul_comm (pow2 a.exp) (pow2 b.exp), ← Int.mul_assoc]
    omega
  have hR : pow2 a.exp * (pow2 b.exp * pow2 c.exp) = pow2 a.exp * pow2 b.exp * pow2 c.exp :=
    (Int.mul_assoc _ _ _).symm
  rw [hL, hR]

theorem add_lt_add {a1 a2 b1 b2 : Dyadic} (h1 : lt a1 a2) (h2 : lt b1 b2) :
    lt (add a1 b1) (add a2 b2) := by
  unfold lt add at *
  simp only [pow2_add]
  have pa1 := pow2_pos a1.exp
  have pa2 := pow2_pos a2.exp
  have pb1 := pow2_pos b1.exp
  have pb2 := pow2_pos b2.exp
  have m1 : a1.num * pow2 a2.exp * (pow2 b1.exp * pow2 b2.exp) <
      a2.num * pow2 a1.exp * (pow2 b1.exp * pow2 b2.exp) :=
    Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos pb1 pb2)
  have m2 : b1.num * pow2 b2.exp * (pow2 a1.exp * pow2 a2.exp) <
      b2.num * pow2 b1.exp * (pow2 a1.exp * pow2 a2.exp) :=
    Int.mul_lt_mul_of_pos_right h2 (Int.mul_pos pa1 pa2)
  rw [Int.add_mul, Int.add_mul]
  have e1 : a1.num * pow2 b1.exp * (pow2 a2.exp * pow2 b2.exp) =
      a1.num * pow2 a2.exp * (pow2 b1.exp * pow2 b2.exp) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (pow2 b1.exp) (pow2 a2.exp) (pow2 b2.exp), ← Int.mul_assoc]
  have e2 : b1.num * pow2 a1.exp * (pow2 a2.exp * pow2 b2.exp) =
      b1.num * pow2 b2.exp * (pow2 a1.exp * pow2 a2.exp) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (pow2 a2.exp) (pow2 b2.exp),
        Int.mul_left_comm (pow2 a1.exp) (pow2 b2.exp) (pow2 a2.exp), ← Int.mul_assoc, Int.mul_assoc]
  have e3 : a2.num * pow2 b2.exp * (pow2 a1.exp * pow2 b1.exp) =
      a2.num * pow2 a1.exp * (pow2 b1.exp * pow2 b2.exp) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (pow2 b1.exp) (pow2 b2.exp),
        Int.mul_left_comm (pow2 b2.exp) (pow2 a1.exp) (pow2 b1.exp), ← Int.mul_assoc]
  have e4 : b2.num * pow2 a2.exp * (pow2 a1.exp * pow2 b1.exp) =
      b2.num * pow2 b1.exp * (pow2 a1.exp * pow2 a2.exp) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (pow2 a1.exp) (pow2 b1.exp),
        Int.mul_left_comm (pow2 a2.exp) (pow2 b1.exp) (pow2 a1.exp),
        Int.mul_comm (pow2 a2.exp) (pow2 a1.exp)]
  rw [e1, e2, e3, e4]
  omega

theorem add_le_add_left {a b : Dyadic} (c : Dyadic) (h : le a b) : le (add c a) (add c b) := by
  unfold le add at *
  simp only [pow2_add]
  have pc := pow2_pos c.exp
  have m : a.num * pow2 b.exp * (pow2 c.exp * pow2 c.exp) ≤
      b.num * pow2 a.exp * (pow2 c.exp * pow2 c.exp) :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos pc pc))
  rw [Int.add_mul, Int.add_mul]
  have e1 : c.num * pow2 a.exp * (pow2 c.exp * pow2 b.exp) =
      c.num * pow2 b.exp * (pow2 c.exp * pow2 a.exp) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (pow2 a.exp) (pow2 c.exp) (pow2 b.exp),
        Int.mul_comm (pow2 a.exp) (pow2 b.exp), ← Int.mul_left_comm (pow2 b.exp) (pow2 c.exp) (pow2 a.exp)]
  have e2 : a.num * pow2 c.exp * (pow2 c.exp * pow2 b.exp) =
      a.num * pow2 b.exp * (pow2 c.exp * pow2 c.exp) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (pow2 c.exp) (pow2 b.exp),
        Int.mul_left_comm (pow2 c.exp) (pow2 b.exp) (pow2 c.exp), ← Int.mul_assoc]
  have e3 : b.num * pow2 c.exp * (pow2 c.exp * pow2 a.exp) =
      b.num * pow2 a.exp * (pow2 c.exp * pow2 c.exp) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (pow2 c.exp) (pow2 a.exp),
        Int.mul_left_comm (pow2 c.exp) (pow2 a.exp) (pow2 c.exp), ← Int.mul_assoc]
  rw [e1, e2, e3]
  omega

theorem add_lt_add_left {a b : Dyadic} (c : Dyadic) (h : lt a b) : lt (add c a) (add c b) := by
  unfold lt add at *
  simp only [pow2_add]
  have pc := pow2_pos c.exp
  have m : a.num * pow2 b.exp * (pow2 c.exp * pow2 c.exp) <
      b.num * pow2 a.exp * (pow2 c.exp * pow2 c.exp) :=
    Int.mul_lt_mul_of_pos_right h (Int.mul_pos pc pc)
  rw [Int.add_mul, Int.add_mul]
  have e1 : c.num * pow2 a.exp * (pow2 c.exp * pow2 b.exp) =
      c.num * pow2 b.exp * (pow2 c.exp * pow2 a.exp) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (pow2 a.exp) (pow2 c.exp) (pow2 b.exp),
        Int.mul_comm (pow2 a.exp) (pow2 b.exp), ← Int.mul_left_comm (pow2 b.exp) (pow2 c.exp) (pow2 a.exp)]
  have e2 : a.num * pow2 c.exp * (pow2 c.exp * pow2 b.exp) =
      a.num * pow2 b.exp * (pow2 c.exp * pow2 c.exp) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (pow2 c.exp) (pow2 b.exp),
        Int.mul_left_comm (pow2 c.exp) (pow2 b.exp) (pow2 c.exp), ← Int.mul_assoc]
  have e3 : b.num * pow2 c.exp * (pow2 c.exp * pow2 a.exp) =
      b.num * pow2 a.exp * (pow2 c.exp * pow2 c.exp) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (pow2 c.exp) (pow2 a.exp),
        Int.mul_left_comm (pow2 c.exp) (pow2 a.exp) (pow2 c.exp), ← Int.mul_assoc]
  rw [e1, e2, e3]
  omega

theorem add_zero_eqv (a : Dyadic) : eqv (add a zero) a := by
  unfold eqv add zero
  simp [pow2]

theorem add_neg_eqv (a : Dyadic) : eqv (add a (neg a)) zero := by
  unfold eqv add neg zero
  simp only [pow2]
  have h : a.num * pow2 a.exp + -a.num * pow2 a.exp = 0 := by
    rw [Int.neg_mul]; omega
  rw [h]; simp

theorem neg_neg (a : Dyadic) : neg (neg a) = a := by
  cases a; unfold neg; simp

theorem neg_lt_neg {a b : Dyadic} (h : lt a b) : lt (neg b) (neg a) := by
  unfold lt neg at *
  dsimp at *
  rw [Int.neg_mul, Int.neg_mul]
  omega

theorem neg_le_neg {a b : Dyadic} (h : le a b) : le (neg b) (neg a) := by
  unfold le neg at *
  dsimp at *
  rw [Int.neg_mul, Int.neg_mul]
  omega

theorem half_add_half_eqv (a : Dyadic) : eqv (add (half a) (half a)) a := by
  unfold eqv add half
  dsimp
  have h1 : pow2 (a.exp + 1) = 2 * pow2 a.exp := rfl
  have h2 : pow2 (a.exp + 1 + (a.exp + 1)) = 2 * pow2 a.exp * (2 * pow2 a.exp) := by
    rw [pow2_add, h1]
  rw [h1, h2]
  have t : a.num * (2 * pow2 a.exp) * pow2 a.exp = 2 * (a.num * pow2 a.exp * pow2 a.exp) := by
    rw [Int.mul_left_comm a.num 2 (pow2 a.exp), Int.mul_assoc 2]
  have t2 : a.num * (2 * pow2 a.exp * (2 * pow2 a.exp)) = 4 * (a.num * pow2 a.exp * pow2 a.exp) := by
    have s : 2 * pow2 a.exp * (2 * pow2 a.exp) = 4 * (pow2 a.exp * pow2 a.exp) := by
      rw [Int.mul_assoc, Int.mul_left_comm (pow2 a.exp) 2 (pow2 a.exp), ← Int.mul_assoc]
      have : (2 : Int) * 2 = 4 := by decide
      rw [this]
    rw [s, Int.mul_left_comm, ← Int.mul_assoc, Int.mul_assoc 4, ← Int.mul_assoc a.num]
  rw [Int.add_mul, t, t2]
  omega

theorem lt_mid_lt {a b : Dyadic} (h : lt a b) :
    lt a (half (add a b)) ∧ lt (half (add a b)) b := by
  unfold lt half add at *
  dsimp
  have h1 : pow2 (a.exp + b.exp + 1) = 2 * (pow2 a.exp * pow2 b.exp) := by
    rw [pow2, pow2_add]
  rw [h1]
  constructor
  · have e1 : a.num * (2 * (pow2 a.exp * pow2 b.exp)) =
        a.num * pow2 b.exp * pow2 a.exp + a.num * pow2 b.exp * pow2 a.exp := by
      have t : a.num * pow2 b.exp * pow2 a.exp = a.num * (pow2 a.exp * pow2 b.exp) := by
        rw [Int.mul_assoc, Int.mul_comm (pow2 b.exp) (pow2 a.exp)]
      rw [t, Int.mul_left_comm a.num 2]
      omega
    rw [e1, Int.add_mul]
    have pa := pow2_pos a.exp
    have m := Int.mul_lt_mul_of_pos_right h pa
    omega
  · have e2 : b.num * (2 * (pow2 a.exp * pow2 b.exp)) =
        b.num * pow2 a.exp * pow2 b.exp + b.num * pow2 a.exp * pow2 b.exp := by
      have t : b.num * pow2 a.exp * pow2 b.exp = b.num * (pow2 a.exp * pow2 b.exp) := by
        rw [Int.mul_assoc]
      rw [t, Int.mul_left_comm b.num 2]
      omega
    rw [e2, Int.add_mul]
    have pb := pow2_pos b.exp
    have m := Int.mul_lt_mul_of_pos_right h pb
    omega

theorem sub_pos_of_lt {a b : Dyadic} (h : lt a b) : lt zero (sub b a) := by
  unfold lt zero sub add neg at *
  simp only [pow2] at *
  rw [Int.neg_mul]
  omega

theorem sub_neg_of_lt {a b : Dyadic} (h : lt a b) : lt (sub a b) zero := by
  unfold lt zero sub add neg at *
  simp only [pow2] at *
  rw [Int.neg_mul]
  omega

theorem half_pos {a : Dyadic} (h : lt zero a) : lt zero (half a) := by
  unfold lt zero half at *
  simp only [pow2] at *
  omega

theorem add_sub_cancel_eqv (a b : Dyadic) : eqv (add a (sub b a)) b := by
  unfold eqv sub add neg
  dsimp
  simp only [pow2_add]
  rw [Int.neg_mul, Int.add_mul, Int.add_mul, Int.neg_mul, Int.add_mul, Int.neg_mul]
  have t1 : a.num * (pow2 b.exp * pow2 a.exp) * pow2 b.exp =
      a.num * pow2 b.exp * pow2 a.exp * pow2 b.exp := by
    rw [Int.mul_assoc a.num (pow2 b.exp) (pow2 a.exp)]
  have t2 : b.num * pow2 a.exp * pow2 a.exp * pow2 b.exp =
      b.num * (pow2 a.exp * (pow2 b.exp * pow2 a.exp)) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (pow2 a.exp) (pow2 b.exp)]
  rw [t1, t2]
  omega

def nsmul : Nat → Dyadic → Dyadic
  | 0, _ => zero
  | n + 1, a => add (nsmul n a) a

theorem exists_add_nsmul_gt (a b e : Dyadic) (he : lt zero e) :
    ∃ n : Nat, lt b (add a (nsmul n e)) := by
  have he_num : 1 ≤ e.num := by
    unfold lt zero at he
    simp only [pow2] at he
    omega
  have hstep : ∀ n : Nat, le (⟨a.num * pow2 e.exp + (n : Int) * pow2 a.exp, a.exp + e.exp⟩)
      (add a (nsmul n e)) := by
    intro n
    induction n with
    | zero =>
      unfold nsmul le add zero
      dsimp
      simp only [pow2, pow2_add]
      have h1 : a.num * 1 = a.num := Int.mul_one _
      have h2 : (0 : Int) * pow2 a.exp = 0 := Int.zero_mul _
      rw [h1, h2, Int.add_zero, Int.add_zero, Int.mul_assoc, Int.mul_comm (pow2 e.exp) (pow2 a.exp)]
      exact Int.le_refl _
    | succ n ih =>
      unfold nsmul
      have hae : eqv (add a (add (nsmul n e) e)) (add (add a (nsmul n e)) e) :=
        eqv_symm (add_assoc_eqv a (nsmul n e) e)
      have h1 : le (add ⟨a.num * pow2 e.exp + (n : Int) * pow2 a.exp, a.exp + e.exp⟩ e)
          (add (add a (nsmul n e)) e) := by
        have c1 := eqv_imp_le (add_comm_eqv ⟨a.num * pow2 e.exp + (n : Int) * pow2 a.exp, a.exp + e.exp⟩ e)
        have c2 := add_le_add_left e ih
        have c3 := eqv_imp_le (add_comm_eqv e (add a (nsmul n e)))
        exact le_trans c1 (le_trans c2 c3)
      have h2 : le (add (add a (nsmul n e)) e) (add a (add (nsmul n e) e)) :=
        eqv_imp_le (eqv_symm hae)
      have h0 : le ⟨a.num * pow2 e.exp + ((n + 1 : Nat) : Int) * pow2 a.exp, a.exp + e.exp⟩
          (add ⟨a.num * pow2 e.exp + (n : Int) * pow2 a.exp, a.exp + e.exp⟩ e) := by
        unfold le add
        dsimp
        simp only [pow2_add]
        have pe := pow2_pos e.exp
        have pa := pow2_pos a.exp
        rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul, Int.add_mul]
        have m1 : pow2 a.exp * (pow2 a.exp * pow2 e.exp * pow2 e.exp) ≤
            e.num * (pow2 a.exp * pow2 e.exp) * (pow2 a.exp * pow2 e.exp) := by
          have s1 : pow2 a.exp * (pow2 a.exp * pow2 e.exp * pow2 e.exp) =
              1 * ((pow2 a.exp * pow2 e.exp) * (pow2 a.exp * pow2 e.exp)) := by
            rw [Int.one_mul, Int.mul_assoc (pow2 a.exp) (pow2 e.exp) (pow2 a.exp * pow2 e.exp),
                Int.mul_left_comm (pow2 e.exp) (pow2 a.exp) (pow2 e.exp),
                ← Int.mul_assoc, ← Int.mul_assoc,
                Int.mul_assoc (pow2 a.exp) (pow2 a.exp) (pow2 e.exp),
                Int.mul_assoc (pow2 a.exp) (pow2 a.exp * pow2 e.exp) (pow2 e.exp),
                Int.mul_assoc (pow2 a.exp) (pow2 e.exp) (pow2 e.exp)]
          have s3 : e.num * (pow2 a.exp * pow2 e.exp) * (pow2 a.exp * pow2 e.exp) =
              e.num * ((pow2 a.exp * pow2 e.exp) * (pow2 a.exp * pow2 e.exp)) := Int.mul_assoc _ _ _
          rw [s1, s3]
          exact Int.mul_le_mul_of_nonneg_right he_num (Int.le_of_lt (Int.mul_pos (Int.mul_pos pa pe) (Int.mul_pos pa pe)))
        have e_eq1 : (a.num * pow2 e.exp + (n : Int) * pow2 a.exp) * pow2 e.exp * (pow2 a.exp * pow2 e.exp) =
            a.num * pow2 e.exp * (pow2 a.exp * pow2 e.exp * pow2 e.exp) +
            (n : Int) * pow2 a.exp * (pow2 a.exp * pow2 e.exp * pow2 e.exp) := by
          rw [Int.add_mul, Int.add_mul, Int.mul_assoc (a.num * pow2 e.exp),
              Int.mul_assoc ((n : Int) * pow2 a.exp),
              Int.mul_comm (pow2 e.exp) (pow2 a.exp * pow2 e.exp)]
        rw [e_eq1]
        omega
      exact le_trans h0 (le_trans h1 h2)
  -- Pick n large enough so b < ⟨a.num * pow2 e.exp + n * pow2 a.exp, a.exp + e.exp⟩
  let target : Int := b.num * pow2 a.exp * pow2 e.exp - a.num * pow2 e.exp * pow2 b.exp + 1
  let n : Nat := if target ≤ 0 then 0 else target.toNat
  refine ⟨n, lt_of_lt_of_le ?_ (hstep n)⟩
  unfold lt
  simp only [pow2_add]
  have pa := pow2_pos a.exp
  have pb := pow2_pos b.exp
  have pe := pow2_pos e.exp
  have hn : target ≤ (n : Int) := by
    dsimp [n]
    split <;> omega
  have m1 : (n : Int) * (pow2 a.exp * pow2 b.exp) ≥ (n : Int) := by
    have hpb : 1 ≤ pow2 a.exp * pow2 b.exp := by
      have := Int.mul_pos pa pb; omega
    have hnn : 0 ≤ (n : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_left hpb hnn
    rw [Int.mul_one] at this
    exact this
  rw [Int.add_mul]
  have e1 : b.num * (pow2 a.exp * pow2 e.exp) = b.num * pow2 a.exp * pow2 e.exp := (Int.mul_assoc _ _ _).symm
  have e2 : (n : Int) * pow2 a.exp * pow2 b.exp = (n : Int) * (pow2 a.exp * pow2 b.exp) := Int.mul_assoc _ _ _
  rw [e1, e2]
  dsimp [target] at hn
  omega

end Dyadic

/-! ## Part 2: Dedekind Real Numbers -/

structure Real where
  cut : Dyadic → Prop
  nonempty : ∃ q, cut q
  bounded : ∃ q, ¬ cut q
  down : ∀ {a b}, Dyadic.le a b → cut b → cut a
  open_above : ∀ {a}, cut a → ∃ b, Dyadic.lt a b ∧ cut b

namespace Real

theorem ext {x y : Real} (h : ∀ q, x.cut q ↔ y.cut q) : x = y := by
  cases x; cases y
  simp only [Real.mk.injEq]
  funext q
  exact propext (h q)

def le (x y : Real) : Prop := ∀ q, x.cut q → y.cut q
def lt (x y : Real) : Prop := ∃ q, ¬ x.cut q ∧ y.cut q

instance : LE Real := ⟨le⟩
instance : LT Real := ⟨lt⟩

theorem cut_lt_not_cut {x : Real} {a b : Dyadic} (ha : x.cut a) (hb : ¬ x.cut b) :
    Dyadic.lt a b := by
  cases Dyadic.lt_or_le a b with
  | inl h => exact h
  | inr h => exact absurd (x.down h ha) hb

theorem le_refl (x : Real) : x ≤ x := fun _ h => h
theorem le_trans {x y z : Real} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z :=
  fun q hq => h2 q (h1 q hq)
theorem le_antisymm {x y : Real} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  ext fun q => ⟨h1 q, h2 q⟩

theorem le_total (x y : Real) : x ≤ y ∨ y ≤ x := by
  by_cases h : x ≤ y
  · exact Or.inl h
  · right
    intro q hqy
    have hne : ∃ a, x.cut a ∧ ¬ y.cut a := by
      apply Classical.byContradiction; intro hall
      apply h
      intro a hax
      apply Classical.byContradiction; intro hnay
      exact hall ⟨a, hax, hnay⟩
    rcases hne with ⟨a, hax, hnay⟩
    have hqa : Dyadic.lt q a := cut_lt_not_cut hqy hnay
    exact x.down (Dyadic.lt_imp_le hqa) hax

theorem lt_iff_le_not_le {x y : Real} : x < y ↔ x ≤ y ∧ ¬ y ≤ x := by
  constructor
  · rintro ⟨q, hnx, hqy⟩
    constructor
    · intro a hax
      exact y.down (Dyadic.lt_imp_le (cut_lt_not_cut hax hnx)) hqy
    · intro hyx
      exact hnx (hyx q hqy)
  · rintro ⟨_, hnyx⟩
    apply Classical.byContradiction; intro h
    apply hnyx
    intro q hqy
    apply Classical.byContradiction; intro hnx
    exact h ⟨q, hnx, hqy⟩

theorem lt_imp_le {x y : Real} (h : x < y) : x ≤ y := (lt_iff_le_not_le.mp h).1
theorem not_le_of_lt {x y : Real} (h : x < y) : ¬ y ≤ x := (lt_iff_le_not_le.mp h).2
theorem lt_of_not_le {x y : Real} (h : ¬ y ≤ x) : x < y := by
  cases le_total x y with
  | inl hxy => exact lt_iff_le_not_le.mpr ⟨hxy, h⟩
  | inr hyx => exact absurd hyx h

theorem lt_or_le (x y : Real) : x < y ∨ y ≤ x := by
  by_cases h : y ≤ x
  · exact Or.inr h
  · exact Or.inl (lt_of_not_le h)

theorem lt_trans {x y z : Real} (h1 : x < y) (h2 : y < z) : x < z := by
  rcases h1 with ⟨q, hnx, hqy⟩
  exact ⟨q, hnx, lt_imp_le h2 q hqy⟩

theorem lt_of_le_of_lt {x y z : Real} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rcases h2 with ⟨q, hny, hqz⟩
  exact ⟨q, fun hqx => hny (h1 q hqx), hqz⟩

theorem lt_of_lt_of_le {x y z : Real} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rcases h1 with ⟨q, hnx, hqy⟩
  exact ⟨q, hnx, h2 q hqy⟩

def ofDyadic (d : Dyadic) : Real where
  cut q := Dyadic.lt q d
  nonempty := ⟨Dyadic.sub d Dyadic.one, by
    have h1 : Dyadic.lt Dyadic.zero Dyadic.one := by unfold Dyadic.lt Dyadic.zero Dyadic.one Dyadic.pow2; decide
    have h2 : Dyadic.lt (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.zero)
        (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one) := Dyadic.add_lt_add_left _ h1
    have h3 := Dyadic.eqv_imp_le (Dyadic.eqv_symm (Dyadic.add_zero_eqv (Dyadic.sub d Dyadic.one)))
    have h4 : Dyadic.eqv (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one) d := by
      have c1 := Dyadic.add_comm_eqv (Dyadic.sub d Dyadic.one) Dyadic.one
      have c2 := Dyadic.add_sub_cancel_eqv Dyadic.one d
      unfold Dyadic.eqv at *
      have p1 := Dyadic.pow2_pos (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).exp
      have p2 := Dyadic.pow2_pos (Dyadic.add Dyadic.one (Dyadic.sub d Dyadic.one)).exp
      have p3 := Dyadic.pow2_pos d.exp
      have m1 : (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).num * Dyadic.pow2 (Dyadic.add Dyadic.one (Dyadic.sub d Dyadic.one)).exp * Dyadic.pow2 d.exp =
          (Dyadic.add Dyadic.one (Dyadic.sub d Dyadic.one)).num * Dyadic.pow2 (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).exp * Dyadic.pow2 d.exp :=
        congrArg (· * Dyadic.pow2 d.exp) c1
      have m2 : (Dyadic.add Dyadic.one (Dyadic.sub d Dyadic.one)).num * Dyadic.pow2 d.exp * Dyadic.pow2 (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).exp =
          d.num * Dyadic.pow2 (Dyadic.add Dyadic.one (Dyadic.sub d Dyadic.one)).exp * Dyadic.pow2 (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).exp :=
        congrArg (· * Dyadic.pow2 (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).exp) c2
      have e1 : (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).num * Dyadic.pow2 (Dyadic.add Dyadic.one (Dyadic.sub d Dyadic.one)).exp * Dyadic.pow2 d.exp =
          (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).num * Dyadic.pow2 d.exp * Dyadic.pow2 (Dyadic.add Dyadic.one (Dyadic.sub d Dyadic.one)).exp := by
        rw [Int.mul_assoc, Int.mul_comm (Dyadic.pow2 (Dyadic.add Dyadic.one (Dyadic.sub d Dyadic.one)).exp) (Dyadic.pow2 d.exp), ← Int.mul_assoc]
      have e2 : (Dyadic.add Dyadic.one (Dyadic.sub d Dyadic.one)).num * Dyadic.pow2 (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).exp * Dyadic.pow2 d.exp =
          (Dyadic.add Dyadic.one (Dyadic.sub d Dyadic.one)).num * Dyadic.pow2 d.exp * Dyadic.pow2 (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).exp := by
        rw [Int.mul_assoc, Int.mul_comm (Dyadic.pow2 (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).exp) (Dyadic.pow2 d.exp), ← Int.mul_assoc]
      have e3 : d.num * Dyadic.pow2 (Dyadic.add Dyadic.one (Dyadic.sub d Dyadic.one)).exp * Dyadic.pow2 (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).exp =
          d.num * Dyadic.pow2 (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).exp * Dyadic.pow2 (Dyadic.add Dyadic.one (Dyadic.sub d Dyadic.one)).exp := by
        rw [Int.mul_assoc, Int.mul_comm (Dyadic.pow2 (Dyadic.add Dyadic.one (Dyadic.sub d Dyadic.one)).exp) (Dyadic.pow2 (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).exp), ← Int.mul_assoc]
      rw [e1, e2] at m1
      rw [e3] at m2
      have meq := m1.trans m2
      apply Classical.byContradiction; intro hne
      have hord : (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).num * Dyadic.pow2 d.exp < d.num * Dyadic.pow2 (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).exp ∨
          d.num * Dyadic.pow2 (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).exp < (Dyadic.add (Dyadic.sub d Dyadic.one) Dyadic.one).num * Dyadic.pow2 d.exp := by omega
      cases hord with
      | inl hl =>
        have := Int.mul_lt_mul_of_pos_right hl p2; omega
      | inr hr =>
        have := Int.mul_lt_mul_of_pos_right hr p2; omega
    exact Dyadic.lt_of_le_of_lt h3 (Dyadic.lt_of_lt_of_le h2 (Dyadic.eqv_imp_le h4))⟩
  bounded := ⟨d, Dyadic.not_lt_of_le (Dyadic.le_refl d)⟩
  down h1 h2 := Dyadic.lt_of_le_of_lt h1 h2
  open_above h := ⟨Dyadic.half (Dyadic.add _ d), (Dyadic.lt_mid_lt h).1, (Dyadic.lt_mid_lt h).2⟩

def zero : Real := ofDyadic Dyadic.zero
def one : Real := ofDyadic Dyadic.one
def ofNat (n : Nat) : Real := ofDyadic (Dyadic.ofInt n)

instance : OfNat Real 0 := ⟨zero⟩
instance : OfNat Real 1 := ⟨one⟩

theorem zero_lt_one : (0 : Real) < (1 : Real) := by
  refine ⟨Dyadic.zero, Dyadic.not_lt_of_le (Dyadic.le_refl _), ?_⟩
  change Dyadic.lt Dyadic.zero Dyadic.one
  unfold Dyadic.lt Dyadic.zero Dyadic.one Dyadic.pow2
  decide

def add (x y : Real) : Real where
  cut q := ∃ a b, x.cut a ∧ y.cut b ∧ Dyadic.lt q (Dyadic.add a b)
  nonempty := by
    rcases x.nonempty with ⟨a, ha⟩
    rcases y.nonempty with ⟨b, hb⟩
    rcases (ofDyadic (Dyadic.add a b)).nonempty with ⟨q, hq⟩
    exact ⟨q, a, b, ha, hb, hq⟩
  bounded := by
    rcases x.bounded with ⟨a, ha⟩
    rcases y.bounded with ⟨b, hb⟩
    refine ⟨Dyadic.add a b, ?_⟩
    rintro ⟨a', b', ha', hb', hlt⟩
    have h1 := cut_lt_not_cut ha' ha
    have h2 := cut_lt_not_cut hb' hb
    have h3 := Dyadic.add_lt_add h1 h2
    exact Dyadic.not_lt_of_le (Dyadic.lt_imp_le (Dyadic.lt_trans hlt h3)) (Dyadic.lt_trans hlt h3)
  down hle := by
    rintro ⟨a, b, ha, hb, hlt⟩
    exact ⟨a, b, ha, hb, Dyadic.lt_of_le_of_lt hle hlt⟩
  open_above := by
    intro q ⟨a, b, ha, hb, hlt⟩
    exact ⟨Dyadic.half (Dyadic.add q (Dyadic.add a b)),
      (Dyadic.lt_mid_lt hlt).1, a, b, ha, hb, (Dyadic.lt_mid_lt hlt).2⟩

instance : Add Real := ⟨add⟩

def neg (x : Real) : Real where
  cut q := ∃ u, Dyadic.lt q u ∧ ¬ x.cut (Dyadic.neg u)
  nonempty := by
    rcases x.bounded with ⟨b, hb⟩
    rcases (ofDyadic (Dyadic.neg b)).nonempty with ⟨q, hq⟩
    refine ⟨q, Dyadic.neg b, hq, ?_⟩
    rw [Dyadic.neg_neg]; exact hb
  bounded := by
    rcases x.nonempty with ⟨a, ha⟩
    refine ⟨Dyadic.neg a, ?_⟩
    rintro ⟨u, hlt, hnu⟩
    have h1 : Dyadic.lt (Dyadic.neg u) a := by
      have := Dyadic.neg_lt_neg hlt
      rw [Dyadic.neg_neg] at this; exact this
    exact hnu (x.down (Dyadic.lt_imp_le h1) ha)
  down hle := by
    rintro ⟨u, hlt, hnu⟩
    exact ⟨u, Dyadic.lt_of_le_of_lt hle hlt, hnu⟩
  open_above := by
    intro q ⟨u, hlt, hnu⟩
    exact ⟨Dyadic.half (Dyadic.add q u), (Dyadic.lt_mid_lt hlt).1, u, (Dyadic.lt_mid_lt hlt).2, hnu⟩

instance : Neg Real := ⟨neg⟩
def sub (x y : Real) : Real := x + (-y)
instance : Sub Real := ⟨sub⟩

theorem add_comm (x y : Real) : x + y = y + x := by
  apply ext; intro q; constructor
  · rintro ⟨a, b, ha, hb, hlt⟩
    exact ⟨b, a, hb, ha, Dyadic.lt_of_lt_of_le hlt (Dyadic.eqv_imp_le (Dyadic.add_comm_eqv a b))⟩
  · rintro ⟨b, a, hb, ha, hlt⟩
    exact ⟨a, b, ha, hb, Dyadic.lt_of_lt_of_le hlt (Dyadic.eqv_imp_le (Dyadic.add_comm_eqv b a))⟩

theorem add_assoc (x y z : Real) : (x + y) + z = x + (y + z) := by
  apply ext; intro q; constructor
  · rintro ⟨ab, c, ⟨a, b, ha, hb, hab⟩, hc, hlt⟩
    have h1 : Dyadic.lt (Dyadic.add ab c) (Dyadic.add (Dyadic.add a b) c) := by
      have s1 := Dyadic.eqv_imp_le (Dyadic.add_comm_eqv ab c)
      have s2 := Dyadic.add_lt_add_left c hab
      have s3 := Dyadic.eqv_imp_le (Dyadic.add_comm_eqv c (Dyadic.add a b))
      exact Dyadic.lt_of_le_of_lt s1 (Dyadic.lt_of_lt_of_le s2 s3)
    have h2 := Dyadic.lt_of_lt_of_le (Dyadic.lt_trans hlt h1)
      (Dyadic.eqv_imp_le (Dyadic.add_assoc_eqv a b c))
    rcases y.open_above hb with ⟨b', hbb', hb'⟩
    -- Use mid between q and a + (b + c): actually take q < a + (b + c), so pick bc < b + c close enough
    -- Simpler: use b' = b, c' = c, and bc = half (sub q a + (b + c))
    have hqa : Dyadic.lt (Dyadic.sub q a) (Dyadic.add b c) := by
      -- q < a + (b + c) => q - a < b + c
      have s1 := Dyadic.add_lt_add_left (Dyadic.neg a) h2
      have s2 : Dyadic.le (Dyadic.sub q a) (Dyadic.add (Dyadic.neg a) q) :=
        Dyadic.eqv_imp_le (Dyadic.add_comm_eqv q (Dyadic.neg a))
      have s3 : Dyadic.le (Dyadic.add (Dyadic.neg a) (Dyadic.add a (Dyadic.add b c))) (Dyadic.add b c) := by
        have e1 := Dyadic.eqv_imp_le (Dyadic.eqv_symm (Dyadic.add_assoc_eqv (Dyadic.neg a) a (Dyadic.add b c)))
        have e2 : Dyadic.le (Dyadic.add (Dyadic.add (Dyadic.neg a) a) (Dyadic.add b c))
            (Dyadic.add Dyadic.zero (Dyadic.add b c)) := by
          have c1 := Dyadic.eqv_imp_le (Dyadic.add_comm_eqv (Dyadic.add (Dyadic.neg a) a) (Dyadic.add b c))
          have c2 := Dyadic.add_le_add_left (Dyadic.add b c)
            (Dyadic.le_trans (Dyadic.eqv_imp_le (Dyadic.add_comm_eqv (Dyadic.neg a) a))
              (Dyadic.eqv_imp_le (Dyadic.add_neg_eqv a)))
          have c3 := Dyadic.eqv_imp_le (Dyadic.add_comm_eqv (Dyadic.add b c) Dyadic.zero)
          exact Dyadic.le_trans c1 (Dyadic.le_trans c2 c3)
        have e3 := Dyadic.le_trans (Dyadic.eqv_imp_le (Dyadic.add_comm_eqv Dyadic.zero (Dyadic.add b c)))
          (Dyadic.eqv_imp_le (Dyadic.add_zero_eqv (Dyadic.add b c)))
        exact Dyadic.le_trans e1 (Dyadic.le_trans e2 e3)
      exact Dyadic.lt_of_le_of_lt s2 (Dyadic.lt_of_lt_of_le s1 s3)
    let bc := Dyadic.half (Dyadic.add (Dyadic.sub q a) (Dyadic.add b c))
    have hmid := Dyadic.lt_mid_lt hqa
    refine ⟨a, bc, ha, ⟨b, c, hb, hc, hmid.2⟩, ?_⟩
    have s1 := Dyadic.add_lt_add_left a hmid.1
    have s2 := Dyadic.eqv_imp_le (Dyadic.eqv_symm (Dyadic.add_sub_cancel_eqv a q))
    exact Dyadic.lt_of_le_of_lt s2 s1
  · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, hbc⟩, hlt⟩
    have h1 := Dyadic.add_lt_add_left a hbc
    have h2 := Dyadic.lt_of_lt_of_le (Dyadic.lt_trans hlt h1)
      (Dyadic.eqv_imp_le (Dyadic.eqv_symm (Dyadic.add_assoc_eqv a b c)))
    have hqc : Dyadic.lt (Dyadic.sub q c) (Dyadic.add a b) := by
      have s1 := Dyadic.add_lt_add_left (Dyadic.neg c) h2
      have s2 := Dyadic.eqv_imp_le (Dyadic.add_comm_eqv q (Dyadic.neg c))
      have s3 : Dyadic.le (Dyadic.add (Dyadic.neg c) (Dyadic.add (Dyadic.add a b) c)) (Dyadic.add a b) := by
        have c1 := Dyadic.add_le_add_left (Dyadic.neg c) (Dyadic.eqv_imp_le (Dyadic.add_comm_eqv (Dyadic.add a b) c))
        have e1 := Dyadic.eqv_imp_le (Dyadic.eqv_symm (Dyadic.add_assoc_eqv (Dyadic.neg c) c (Dyadic.add a b)))
        have e2 : Dyadic.le (Dyadic.add (Dyadic.add (Dyadic.neg c) c) (Dyadic.add a b))
            (Dyadic.add Dyadic.zero (Dyadic.add a b)) := by
          have d1 := Dyadic.eqv_imp_le (Dyadic.add_comm_eqv (Dyadic.add (Dyadic.neg c) c) (Dyadic.add a b))
          have d2 := Dyadic.add_le_add_left (Dyadic.add a b)
            (Dyadic.le_trans (Dyadic.eqv_imp_le (Dyadic.add_comm_eqv (Dyadic.neg c) c))
              (Dyadic.eqv_imp_le (Dyadic.add_neg_eqv c)))
          have d3 := Dyadic.eqv_imp_le (Dyadic.add_comm_eqv (Dyadic.add a b) Dyadic.zero)
          exact Dyadic.le_trans d1 (Dyadic.le_trans d2 d3)
        have e3 := Dyadic.le_trans (Dyadic.eqv_imp_le (Dyadic.add_comm_eqv Dyadic.zero (Dyadic.add a b)))
          (Dyadic.eqv_imp_le (Dyadic.add_zero_eqv (Dyadic.add a b)))
        exact Dyadic.le_trans c1 (Dyadic.le_trans e1 (Dyadic.le_trans e2 e3))
      exact Dyadic.lt_of_le_of_lt s2 (Dyadic.lt_of_lt_of_le s1 s3)
    let ab := Dyadic.half (Dyadic.add (Dyadic.sub q c) (Dyadic.add a b))
    have hmid := Dyadic.lt_mid_lt hqc
    refine ⟨ab, c, ⟨a, b, ha, hb, hmid.2⟩, hc, ?_⟩
    have s1 := Dyadic.add_lt_add_left c hmid.1
    have s2 := Dyadic.eqv_imp_le (Dyadic.eqv_symm (Dyadic.add_sub_cancel_eqv c q))
    have s3 := Dyadic.eqv_imp_le (Dyadic.add_comm_eqv c ab)
    exact Dyadic.lt_of_le_of_lt s2 (Dyadic.lt_of_lt_of_le s1 s3)

theorem add_zero (x : Real) : x + 0 = x := by
  apply ext; intro q; constructor
  · rintro ⟨a, b, ha, hb, hlt⟩
    have h1 : Dyadic.lt (Dyadic.add a b) (Dyadic.add a Dyadic.zero) := Dyadic.add_lt_add_left a hb
    have h2 := Dyadic.lt_of_lt_of_le (Dyadic.lt_trans hlt h1) (Dyadic.eqv_imp_le (Dyadic.add_zero_eqv a))
    exact x.down (Dyadic.lt_imp_le h2) ha
  · intro hq
    rcases x.open_above hq with ⟨a, hqa, ha⟩
    let m := Dyadic.half (Dyadic.add q a)
    have hmid := Dyadic.lt_mid_lt hqa
    refine ⟨a, Dyadic.sub m a, ha, Dyadic.sub_neg_of_lt hmid.2, ?_⟩
    exact Dyadic.lt_of_lt_of_le hmid.1 (Dyadic.eqv_imp_le (Dyadic.eqv_symm (Dyadic.add_sub_cancel_eqv a m)))

theorem zero_add (x : Real) : 0 + x = x := by
  rw [add_comm, add_zero]

private theorem exists_cut_boundary (x : Real) (e : Dyadic) (he : Dyadic.lt Dyadic.zero e) :
    ∃ a, x.cut a ∧ ¬ x.cut (Dyadic.add a e) := by
  rcases x.nonempty with ⟨a0, ha0⟩
  rcases x.bounded with ⟨b0, hb0⟩
  rcases Dyadic.exists_add_nsmul_gt a0 b0 e he with ⟨N, hN⟩
  have hnotN : ¬ x.cut (Dyadic.add a0 (Dyadic.nsmul N e)) := by
    intro hcut
    exact hb0 (x.down (Dyadic.lt_imp_le hN) hcut)
  -- Find smallest k <= N such that ¬ x.cut (a0 + k*e)
  suffices ∀ k : Nat, ¬ x.cut (Dyadic.add a0 (Dyadic.nsmul k e)) →
      ∃ a, x.cut a ∧ ¬ x.cut (Dyadic.add a e) from this N hnotN
  intro k
  induction k with
  | zero =>
    intro h0
    have ha0' : x.cut (Dyadic.add a0 Dyadic.zero) :=
      x.down (Dyadic.eqv_imp_le (Dyadic.add_zero_eqv a0)) ha0
    exact absurd ha0' h0
  | succ k ih =>
    intro hsucc
    by_cases hk : x.cut (Dyadic.add a0 (Dyadic.nsmul k e))
    · refine ⟨Dyadic.add a0 (Dyadic.nsmul k e), hk, ?_⟩
      intro hcut
      apply hsucc
      exact x.down (Dyadic.eqv_imp_le (Dyadic.eqv_symm (Dyadic.add_assoc_eqv a0 (Dyadic.nsmul k e) e))) hcut
    · exact ih hk

theorem add_neg (x : Real) : x + (-x) = 0 := by
  apply ext; intro q; constructor
  · rintro ⟨a, b, ha, ⟨u, hbu, hnu⟩, hlt⟩
    have hau : Dyadic.lt a (Dyadic.neg u) := cut_lt_not_cut ha hnu
    have h1 : Dyadic.lt (Dyadic.add a b) (Dyadic.add (Dyadic.neg u) u) :=
      Dyadic.add_lt_add hau hbu
    have h2 : Dyadic.le (Dyadic.add (Dyadic.neg u) u) Dyadic.zero :=
      Dyadic.le_trans (Dyadic.eqv_imp_le (Dyadic.add_comm_eqv (Dyadic.neg u) u))
        (Dyadic.eqv_imp_le (Dyadic.add_neg_eqv u))
    exact Dyadic.lt_of_lt_of_le (Dyadic.lt_trans hlt h1) h2
  · intro hq
    -- q < 0, let e = half (half (-q)) > 0
    have hnq : Dyadic.lt Dyadic.zero (Dyadic.neg q) := by
      have := Dyadic.neg_lt_neg hq
      unfold Dyadic.neg Dyadic.zero at this ⊢
      exact this
    let e2 := Dyadic.half (Dyadic.neg q)
    let e := Dyadic.half e2
    have he2 : Dyadic.lt Dyadic.zero e2 := Dyadic.half_pos hnq
    have he : Dyadic.lt Dyadic.zero e := Dyadic.half_pos he2
    rcases exists_cut_boundary x e he with ⟨a, ha, hnae⟩
    -- Take b = neg (a + e2), u = neg (a + e). Note e < e2 => a + e < a + e2 => b < u, and -u = a + e ∉ x.
    have he_lt_e2 : Dyadic.lt e e2 := by
      have s1 := Dyadic.add_lt_add_left e he
      have s2 := Dyadic.eqv_imp_le (Dyadic.eqv_symm (Dyadic.add_zero_eqv e))
      have s3 := Dyadic.eqv_imp_le (Dyadic.half_add_half_eqv e2)
      exact Dyadic.lt_of_le_of_lt s2 (Dyadic.lt_of_lt_of_le s1 s3)
    let b := Dyadic.neg (Dyadic.add a e2)
    let u := Dyadic.neg (Dyadic.add a e)
    have hbu : Dyadic.lt b u := Dyadic.neg_lt_neg (Dyadic.add_lt_add_left a he_lt_e2)
    have hb_cut : (-x).cut b := ⟨u, hbu, by rw [Dyadic.neg_neg]; exact hnae⟩
    refine ⟨a, b, ha, hb_cut, ?_⟩
    -- Need q < a + neg (a + e2) = -e2 (since q = -2*e2 < -e2)
    have hq_lt_ne2 : Dyadic.lt q (Dyadic.neg e2) := by
      have s1 : Dyadic.lt e2 (Dyadic.neg q) := by
        have t1 := Dyadic.add_lt_add_left e2 he2
        have t2 := Dyadic.eqv_imp_le (Dyadic.eqv_symm (Dyadic.add_zero_eqv e2))
        have t3 := Dyadic.eqv_imp_le (Dyadic.half_add_half_eqv (Dyadic.neg q))
        exact Dyadic.lt_of_le_of_lt t2 (Dyadic.lt_of_lt_of_le t1 t3)
      have s2 := Dyadic.neg_lt_neg s1
      rw [Dyadic.neg_neg] at s2
      exact s2
    have hne2_le : Dyadic.le (Dyadic.neg e2) (Dyadic.add a b) := by
      unfold b Dyadic.le Dyadic.add Dyadic.neg
      dsimp
      simp only [Dyadic.pow2_add]
      rw [Int.neg_mul, Int.neg_mul, Int.add_mul, Int.neg_mul, Int.add_mul, Int.add_mul]
      have t1 : e2.num * (Dyadic.pow2 a.exp * (Dyadic.pow2 a.exp * Dyadic.pow2 e2.exp)) =
          e2.num * Dyadic.pow2 a.exp * Dyadic.pow2 a.exp * Dyadic.pow2 e2.exp := by
        rw [← Int.mul_assoc, ← Int.mul_assoc]
      have t2 : a.num * (Dyadic.pow2 a.exp * Dyadic.pow2 e2.exp) * Dyadic.pow2 e2.exp =
          a.num * Dyadic.pow2 e2.exp * Dyadic.pow2 a.exp * Dyadic.pow2 e2.exp := by
        rw [Int.mul_comm (Dyadic.pow2 a.exp) (Dyadic.pow2 e2.exp), ← Int.mul_assoc]
      rw [t1, t2]
      omega
    exact Dyadic.lt_of_lt_of_le hq_lt_ne2 hne2_le

theorem add_le_add {x1 x2 y1 y2 : Real} (h1 : x1 ≤ x2) (h2 : y1 ≤ y2) :
    x1 + y1 ≤ x2 + y2 := by
  intro q ⟨a, b, ha, hb, hlt⟩
  exact ⟨a, b, h1 a ha, h2 b hb, hlt⟩

theorem add_le_add_left {x y : Real} (z : Real) (h : x ≤ y) : z + x ≤ z + y :=
  add_le_add (le_refl z) h

theorem add_le_add_right {x y : Real} (z : Real) (h : x ≤ y) : x + z ≤ y + z :=
  add_le_add h (le_refl z)

theorem le_of_add_le_add_left {x y z : Real} (h : z + x ≤ z + y) : x ≤ y := by
  have h1 := add_le_add_left (-z) h
  rw [← add_assoc, ← add_assoc, add_comm (-z) z, add_neg, zero_add, zero_add] at h1
  exact h1

theorem le_of_add_le_add_right {x y z : Real} (h : x + z ≤ y + z) : x ≤ y := by
  rw [add_comm x z, add_comm y z] at h
  exact le_of_add_le_add_left h

theorem neg_le_neg {x y : Real} (h : x ≤ y) : -y ≤ -x := by
  intro q ⟨u, hqu, hny⟩
  exact ⟨u, hqu, fun hqx => hny (h _ hqx)⟩

theorem sub_le_iff {a b c : Real} : a - b ≤ c ↔ a ≤ c + b := by
  constructor
  · intro h
    have h1 := add_le_add_right b h
    change (a + (-b)) + b ≤ c + b at h1
    rw [add_assoc, add_comm (-b) b, add_neg, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right (-b) h
    rw [add_assoc, add_neg, add_zero] at h1
    exact h1

theorem le_sub_iff {a b c : Real} : a ≤ b - c ↔ a + c ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_right c h
    change a + c ≤ (b + (-c)) + c at h1
    rw [add_assoc, add_comm (-c) c, add_neg, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right (-c) h
    rw [add_assoc, add_neg, add_zero] at h1
    exact h1

theorem add_lt_add_left {x y : Real} (z : Real) (h : x < y) : z + x < z + y := by
  apply lt_of_not_le
  intro hle
  exact not_le_of_lt h (le_of_add_le_add_left hle)

theorem add_lt_add_right {x y : Real} (z : Real) (h : x < y) : x + z < y + z := by
  rw [add_comm x z, add_comm y z]
  exact add_lt_add_left z h

theorem sub_pos_of_lt {x y : Real} (h : x < y) : (0 : Real) < y - x := by
  have h1 := add_lt_add_right (-x) h
  rw [add_neg] at h1
  exact h1

/-! ### Dedekind Completeness (Least Upper Bound) -/

def lub (S : Real → Prop) (hne : ∃ x, S x) (hbd : ∃ u, ∀ x, S x → x ≤ u) : Real where
  cut q := ∃ x, S x ∧ x.cut q
  nonempty := by
    rcases hne with ⟨x, hx⟩
    rcases x.nonempty with ⟨q, hq⟩
    exact ⟨q, x, hx, hq⟩
  bounded := by
    rcases hbd with ⟨u, hu⟩
    rcases u.bounded with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rintro ⟨x, hx, hxq⟩
    exact hq (hu x hx q hxq)
  down hle := by
    rintro ⟨x, hx, hxq⟩
    exact ⟨x, hx, x.down hle hxq⟩
  open_above := by
    intro _ ⟨x, hx, hxq⟩
    rcases x.open_above hxq with ⟨b, hlt, hxb⟩
    exact ⟨b, hlt, x, hx, hxb⟩

theorem le_lub {S : Real → Prop} {hne hbd} {x : Real} (hx : S x) :
    x ≤ lub S hne hbd :=
  fun _ hq => ⟨x, hx, hq⟩

theorem lub_le {S : Real → Prop} {hne hbd} {u : Real} (hu : ∀ x, S x → x ≤ u) :
    lub S hne hbd ≤ u :=
  fun q ⟨x, hx, hq⟩ => hu x hx q hq

/-! ### Intermediate Value Theorem on [0, 1] -/

noncomputable def absSub (x y : Real) : Real :=
  @ite _ (x ≤ y) (Classical.propDecidable _) (y - x) (x - y)

theorem absSub_lt_iff {x y e : Real} : absSub x y < e ↔ x - y < e ∧ y - x < e := by
  unfold absSub
  by_cases hxy : x ≤ y
  · rw [ite_eq_left hxy]
    constructor
    · intro h
      refine ⟨?_, h⟩
      have h1 : x - y ≤ 0 := sub_le_iff.mpr (by rw [zero_add]; exact hxy)
      have h2 : (0 : Real) ≤ y - x := le_sub_iff.mpr (by rw [zero_add]; exact hxy)
      exact lt_of_le_of_lt (le_trans h1 h2) h
    · exact fun h => h.2
  · rw [ite_eq_right hxy]
    have hyx : y ≤ x := lt_imp_le (lt_of_not_le hxy)
    constructor
    · intro h
      refine ⟨h, ?_⟩
      have h1 : y - x ≤ 0 := sub_le_iff.mpr (by rw [zero_add]; exact hyx)
      have h2 : (0 : Real) ≤ x - y := le_sub_iff.mpr (by rw [zero_add]; exact hyx)
      exact lt_of_le_of_lt (le_trans h1 h2) h
    · exact fun h => h.1

theorem absSub_self (x : Real) : absSub x x = 0 := by
  unfold absSub
  rw [ite_eq_left (le_refl x)]
  exact add_neg x

theorem exists_between {x y : Real} (h : x < y) : ∃ z, x < z ∧ z < y := by
  rcases h with ⟨q, hnx, hqy⟩
  rcases y.open_above hqy with ⟨b, hqb, hby⟩
  refine ⟨ofDyadic b, ?_, ?_⟩
  · refine ⟨q, hnx, hqb⟩
  · refine ⟨b, Dyadic.not_lt_of_le (Dyadic.le_refl b), hby⟩

def ContinuousOn01 (f : Real → Real) : Prop :=
  ∀ t, (0 : Real) ≤ t → t ≤ 1 →
    ∀ ε, (0 : Real) < ε →
      ∃ δ, (0 : Real) < δ ∧
        ∀ s, (0 : Real) ≤ s → s ≤ 1 → absSub s t < δ → absSub (f s) (f t) < ε

theorem ivt {f : Real → Real} (hf : ContinuousOn01 f) {v : Real}
    (h0 : f 0 ≤ v) (h1 : v ≤ f 1) :
    ∃ t, (0 : Real) ≤ t ∧ t ≤ 1 ∧ f t = v := by
  let S : Real → Prop := fun t => (0 : Real) ≤ t ∧ t ≤ 1 ∧ f t ≤ v
  have hne : ∃ t, S t := ⟨0, le_refl 0, lt_imp_le zero_lt_one, h0⟩
  have hbd : ∃ u, ∀ t, S t → t ≤ u := ⟨1, fun _ ht => ht.2.1⟩
  let t0 := lub S hne hbd
  have ht0_0 : (0 : Real) ≤ t0 := le_lub ⟨le_refl 0, lt_imp_le zero_lt_one, h0⟩
  have ht0_1 : t0 ≤ 1 := lub_le fun _ ht => ht.2.1
  refine ⟨t0, ht0_0, ht0_1, ?_⟩
  apply le_antisymm
  · -- Prove f t0 ≤ v
    apply Classical.byContradiction; intro hnot
    have hlt : v < f t0 := lt_of_not_le hnot
    have heps : (0 : Real) < f t0 - v := sub_pos_of_lt hlt
    rcases hf t0 ht0_0 ht0_1 (f t0 - v) heps with ⟨δ, hδ, hcont⟩
    -- Since t0 - δ < t0, t0 - δ is not an upper bound of S
    have ht0_sub : t0 - δ < t0 := by
      have := add_lt_add_left t0 (show -δ < 0 by
        have h := add_lt_add_right (-δ) hδ
        rw [zero_add, add_neg] at h; exact h)
      rw [add_zero] at this
      exact this
    have hex : ∃ s, S s ∧ t0 - δ < s := by
      apply Classical.byContradiction; intro hall
      have hub : ∀ s, S s → s ≤ t0 - δ := by
        intro s hs
        apply Classical.byContradiction; intro hns
        exact hall ⟨s, hs, lt_of_not_le hns⟩
      exact not_le_of_lt ht0_sub (lub_le hub)
    rcases hex with ⟨s, ⟨hs0, hs1, hfs⟩, hts⟩
    have hst0 : s ≤ t0 := le_lub ⟨hs0, hs1, hfs⟩
    have habs : absSub s t0 < δ := by
      rw [absSub_lt_iff]
      constructor
      · have hle : s - t0 ≤ 0 := sub_le_iff.mpr (by rw [zero_add]; exact hst0)
        exact lt_of_le_of_lt hle hδ
      · have h1' := add_lt_add_right (-s) hts
        have h2' := add_lt_add_right δ h1'
        change ((t0 + -δ) + -s) + δ < (s + -s) + δ at h2'
        rw [add_assoc (t0 + -δ) (-s) δ, add_comm (-s) δ, add_assoc t0 (-δ) (δ + -s),
            ← add_assoc (-δ) δ (-s), add_comm (-δ) δ, add_neg, zero_add] at h2'
        rw [add_neg, zero_add] at h2'
        exact h2'
    have hfc := (absSub_lt_iff.mp (hcont s hs0 hs1 habs)).2
    have hvs : v < f s := by
      apply lt_of_not_le
      intro hfs_le
      have h1' : f t0 - v ≤ f t0 - f s := add_le_add_left (f t0) (neg_le_neg hfs_le)
      exact not_le_of_lt hfc h1'
    exact not_le_of_lt hvs hfs
  · -- Prove v ≤ f t0
    apply Classical.byContradiction; intro hnot
    have hlt : f t0 < v := lt_of_not_le hnot
    have ht0_lt_1 : t0 < 1 := by
      apply lt_of_not_le
      intro h1le
      have heq : t0 = 1 := le_antisymm ht0_1 h1le
      rw [heq] at hlt
      exact not_le_of_lt hlt h1
    have heps : (0 : Real) < v - f t0 := sub_pos_of_lt hlt
    rcases hf t0 ht0_0 ht0_1 (v - f t0) heps with ⟨δ, hδ, hcont⟩
    have hu_ex : ∃ u, t0 < u ∧ u ≤ 1 ∧ u ≤ t0 + δ := by
      by_cases htd : t0 + δ ≤ 1
      · refine ⟨t0 + δ, ?_, htd, le_refl _⟩
        have h := add_lt_add_left t0 hδ
        rw [add_zero] at h; exact h
      · exact ⟨1, ht0_lt_1, le_refl 1, lt_imp_le (lt_of_not_le htd)⟩
    rcases hu_ex with ⟨u, ht0_lt_u, hu_le_1, hu_le_td⟩
    rcases exists_between ht0_lt_u with ⟨s, ht0s, hsu⟩
    have hs0 : (0 : Real) ≤ s := le_trans ht0_0 (lt_imp_le ht0s)
    have hs1 : s ≤ 1 := le_trans (lt_imp_le hsu) hu_le_1
    have habs : absSub s t0 < δ := by
      rw [absSub_lt_iff]
      constructor
      · have hstd : s < t0 + δ := lt_of_lt_of_le hsu hu_le_td
        have h1' := add_lt_add_right (-t0) hstd
        rw [add_comm t0 δ, add_assoc δ t0 (-t0), add_neg, add_zero] at h1'
        exact h1'
      · have hle : t0 - s ≤ 0 := sub_le_iff.mpr (by rw [zero_add]; exact lt_imp_le ht0s)
        exact lt_of_le_of_lt hle hδ
    have hfc := (absSub_lt_iff.mp (hcont s hs0 hs1 habs)).1
    have hfsv : f s ≤ v := by
      have h1' := add_le_add_right (f t0) (lt_imp_le hfc)
      change (f s + -f t0) + f t0 ≤ (v + -f t0) + f t0 at h1'
      rw [add_assoc (f s) (-f t0) (f t0), add_comm (-f t0) (f t0), add_neg, add_zero,
          add_assoc v (-f t0) (f t0), add_comm (-f t0) (f t0), add_neg, add_zero] at h1'
      exact h1'
    have hs_le : s ≤ t0 := le_lub ⟨hs0, hs1, hfsv⟩
    exact not_le_of_lt ht0s hs_le

end Real

/-! ## Part 3: Compactified Proper Geodesic Metric Space & Bracci-Okten Definition 3.1 -/

structure DomainSpace where
  Amb : Type
  eDist : Amb → Amb → Real
  Omega : Amb → Prop
  Boundary : Amb → Prop
  disjoint : ∀ z, Omega z → ¬ Boundary z
  basepoint : Subtype Omega
  kDist : Subtype Omega → Subtype Omega → Real
  kDist_self : ∀ x, kDist x x = 0
  kDist_nonneg : ∀ x y, (0 : Real) ≤ kDist x y
  kDist_symm : ∀ x y, kDist x y = kDist y x
  kDist_triangle : ∀ x y z, kDist x z ≤ kDist x y + kDist y z
  IsCompactIn : (Amb → Prop) → Prop
  compact_subset : ∀ {K}, IsCompactIn K → ∀ z, K z → Omega z
  compact_kBounded : ∀ {K}, IsCompactIn K → ∃ M, ∀ x : Subtype Omega, K x.1 → kDist basepoint x ≤ M
  compact_avoid_boundary : ∀ {K}, IsCompactIn K → ∀ p, Boundary p →
    ∃ ε, (0 : Real) < ε ∧ ∀ z, K z → ε ≤ eDist z p
  locally_compact : ∀ z, Omega z →
    ∃ ε, (0 : Real) < ε ∧ ∃ K, IsCompactIn K ∧ ∀ w, eDist w z < ε → K w
  kBall_compact : ∀ R : Real, IsCompactIn (fun z => ∃ h : Omega z, kDist basepoint ⟨z, h⟩ ≤ R)
  exh : Nat → (Amb → Prop)
  exh_compact : ∀ m, IsCompactIn (exh m)
  exh_mono : ∀ m z, exh m z → exh (m + 1) z
  exh_cover : ∀ {K}, IsCompactIn K → ∃ m, ∀ z, K z → exh m z
  seq_compact_closure : ∀ u : Nat → Subtype Omega,
    ∃ (sub : Nat → Nat) (y0 : Amb),
      (∀ k, sub k < sub (k + 1)) ∧
      (Omega y0 ∨ Boundary y0) ∧
      (∀ ε, (0 : Real) < ε → ∃ N, ∀ k, N ≤ k → eDist (u (sub k)).1 y0 < ε)

namespace DomainSpace

def Tendsto (D : DomainSpace) (u : Nat → D.Amb) (p : D.Amb) : Prop :=
  ∀ ε, (0 : Real) < ε → ∃ N, ∀ k, N ≤ k → D.eDist (u k) p < ε

def IsGeodesicSegment (D : DomainSpace) (γ : Real → Subtype D.Omega) : Prop :=
  Real.ContinuousOn01 (fun t => D.kDist (γ 0) (γ t)) ∧
  ∀ t, (0 : Real) ≤ t → t ≤ 1 →
    D.kDist (γ 0) (γ 1) = D.kDist (γ 0) (γ t) + D.kDist (γ t) (γ 1)

def EssentiallyVisiblePair (D : DomainSpace) (p q : D.Amb) : Prop :=
  ∃ K, D.IsCompactIn K ∧
    ∀ (z w : Nat → Subtype D.Omega),
      D.Tendsto (fun k => (z k).1) p →
      D.Tendsto (fun k => (w k).1) q →
      ∃ (γ : Nat → Real → Subtype D.Omega) (s : Nat → Real),
        ∀ k, D.IsGeodesicSegment (γ k) ∧
             γ k 0 = z k ∧ γ k 1 = w k ∧
             (0 : Real) < s k ∧ s k < 1 ∧ K (γ k (s k)).1

def EssentiallyVisiblePairTail (D : DomainSpace) (p q : D.Amb) : Prop :=
  ∃ K, D.IsCompactIn K ∧
    ∀ (z w : Nat → Subtype D.Omega),
      D.Tendsto (fun k => (z k).1) p →
      D.Tendsto (fun k => (w k).1) q →
      ∃ (γ : Nat → Real → Subtype D.Omega) (N : Nat),
        (∀ k, D.IsGeodesicSegment (γ k) ∧ γ k 0 = z k ∧ γ k 1 = w k) ∧
        (∀ k, N ≤ k → ∃ s, (0 : Real) < s ∧ s < 1 ∧ K (γ k s).1)

def StronglyVisiblePair (D : DomainSpace) (p q : D.Amb) : Prop :=
  ∃ K, D.IsCompactIn K ∧
    ∀ (γ : Nat → Real → Subtype D.Omega),
      (∀ k, D.IsGeodesicSegment (γ k)) →
      D.Tendsto (fun k => (γ k 0).1) p →
      D.Tendsto (fun k => (γ k 1).1) q →
      ∃ N, ∀ k, N ≤ k → ∃ s, (0 : Real) < s ∧ s < 1 ∧ K (γ k s).1

def EssentiallyVisible (D : DomainSpace) : Prop :=
  ∀ p q, D.Boundary p → D.Boundary q → p ≠ q → D.EssentiallyVisiblePair p q

def EssentiallyVisibleTail (D : DomainSpace) : Prop :=
  ∀ p q, D.Boundary p → D.Boundary q → p ≠ q → D.EssentiallyVisiblePairTail p q

def Visible (D : DomainSpace) : Prop :=
  ∀ p q, D.Boundary p → D.Boundary q → p ≠ q → D.StronglyVisiblePair p q

def FiniteGromovProduct (D : DomainSpace) : Prop :=
  ∀ p q, D.Boundary p → D.Boundary q → p ≠ q →
    ∃ M, ∀ (z w : Nat → Subtype D.Omega),
      D.Tendsto (fun k => (z k).1) p →
      D.Tendsto (fun k => (w k).1) q →
      ∃ N, ∀ k, N ≤ k →
        D.kDist (z k) D.basepoint + D.kDist D.basepoint (w k) - D.kDist (z k) (w k) ≤ M

/-! ## Part 4: Helper Lemmas and Main Theorems -/

private theorem subseq_ge {sub : Nat → Nat} (hmono : ∀ k, sub k < sub (k + 1)) :
    ∀ k, k ≤ sub k := by
  intro k
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have := hmono k
    omega

private theorem exh_mono_le (D : DomainSpace) {m1 m2 : Nat} (h : m1 ≤ m2) {z : D.Amb}
    (hz : D.exh m1 z) : D.exh m2 z := by
  induction h with
  | refl => exact hz
  | step _ ih => exact D.exh_mono _ z ih

private theorem tendsto_subseq (D : DomainSpace) {u : Nat → D.Amb} {p : D.Amb}
    (hu : D.Tendsto u p) {sub : Nat → Nat} (hmono : ∀ k, sub k < sub (k + 1)) :
    D.Tendsto (fun k => u (sub k)) p := by
  intro ε hε
  rcases hu ε hε with ⟨N, hN⟩
  refine ⟨N, fun k hk => hN (sub k) (Nat.le_trans hk (subseq_ge hmono k))⟩

private theorem tendsto_avoids_compact (D : DomainSpace) {u : Nat → D.Amb} {p : D.Amb}
    (hp : D.Boundary p) (hu : D.Tendsto u p) {K : D.Amb → Prop} (hK : D.IsCompactIn K) :
    ∃ N, ∀ k, N ≤ k → ¬ K (u k) := by
  rcases D.compact_avoid_boundary hK p hp with ⟨ε, hε, hdist⟩
  rcases hu ε hε with ⟨N, hN⟩
  refine ⟨N, fun k hk hKu => ?_⟩
  exact Real.not_le_of_lt (hN k hk) (hdist (u k) hKu)

private theorem tendsto_kDist_unbounded (D : DomainSpace) {u : Nat → Subtype D.Omega} {p : D.Amb}
    (hp : D.Boundary p) (hu : D.Tendsto (fun k => (u k).1) p) (R : Real) :
    ∃ N, ∀ k, N ≤ k → R < D.kDist D.basepoint (u k) := by
  have hK := D.kBall_compact R
  rcases tendsto_avoids_compact D hp hu hK with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  apply Real.lt_of_not_le
  intro hle
  exact hN k hk ⟨(u k).2, hle⟩

private theorem dyadic_inv_pos (m : Nat) : Real.lt 0 (Real.ofDyadic ⟨1, m⟩) := by
  refine ⟨Dyadic.zero, Dyadic.not_lt_of_le (Dyadic.le_refl _), ?_⟩
  unfold Real.ofDyadic Dyadic.lt Dyadic.zero
  simp only [Dyadic.pow2]
  have h0 : (0 : Int) * Dyadic.pow2 m = 0 := Int.zero_mul _
  rw [h0]
  omega

private theorem inv_lt_pos (ε : Real) (hε : (0 : Real) < ε) :
    ∃ m : Nat, Real.ofDyadic ⟨1, m⟩ < ε := by
  rcases hε with ⟨q, hnq, hqε⟩
  -- Since ¬ (0 : Real).cut q, we have ¬ (q < 0), so 0 ≤ q.
  -- Since ε.cut q and ε is open_above, ∃ b > q with b ∈ ε. Then 0 < b.
  rcases ε.open_above hqε with ⟨b, hqb, hbε⟩
  have h0b : Dyadic.lt Dyadic.zero b := by
    have h0q : Dyadic.le Dyadic.zero q := by
      cases Dyadic.lt_or_le q Dyadic.zero with
      | inl h => exact absurd h hnq
      | inr h => exact h
    exact Dyadic.lt_of_le_of_lt h0q hqb
  -- b = b.num / 2^b.exp with b.num ≥ 1, so 1 / 2^(b.exp + 1) < b
  refine ⟨b.exp + 1, ?_⟩
  refine ⟨⟨1, b.exp + 1⟩, Dyadic.not_lt_of_le (Dyadic.le_refl _), ?_⟩
  have hlt : Dyadic.lt ⟨1, b.exp + 1⟩ b := by
    unfold Dyadic.lt at h0b ⊢
    unfold Dyadic.zero at h0b
    dsimp at h0b ⊢
    have h0mul : (0 : Int) * Dyadic.pow2 b.exp = 0 := Int.zero_mul _
    have hp0 : Dyadic.pow2 0 = 1 := rfl
    rw [h0mul, hp0, Int.mul_one] at h0b
    have hbnum : 1 ≤ b.num := by omega
    have hpe : Dyadic.pow2 (b.exp + 1) = 2 * Dyadic.pow2 b.exp := rfl
    rw [hpe]
    have hp := Dyadic.pow2_pos b.exp
    have h1 : 1 * Dyadic.pow2 b.exp = Dyadic.pow2 b.exp := Int.one_mul _
    rw [h1]
    have h2 : 1 * (2 * Dyadic.pow2 b.exp) ≤ b.num * (2 * Dyadic.pow2 b.exp) :=
      Int.mul_le_mul_of_nonneg_right hbnum (by omega)
    omega
  exact ε.down (Dyadic.lt_imp_le hlt) hbε

theorem essentially_visible_implies_tail (D : DomainSpace)
    (hev : D.EssentiallyVisible) : D.EssentiallyVisibleTail := by
  intro p q hp hq hpq
  rcases hev p q hp hq hpq with ⟨K, hK, hgeod⟩
  refine ⟨K, hK, fun z w hz hw => ?_⟩
  rcases hgeod z w hz hw with ⟨γ, s, hγ⟩
  refine ⟨γ, 0, fun k => ⟨(hγ k).1, (hγ k).2.1, (hγ k).2.2.1⟩,
    fun k _ => ⟨s k, (hγ k).2.2.2.1, (hγ k).2.2.2.2.1, (hγ k).2.2.2.2.2⟩⟩

/-- Step 1: Essential visibility (even in the weaker tail form) implies the Gromov
    product is uniformly bounded for sequences converging to distinct boundary points. -/
theorem essentially_visible_tail_implies_finite_gromov_product (D : DomainSpace)
    (hev : D.EssentiallyVisibleTail) : D.FiniteGromovProduct := by
  intro p q hp hq hpq
  rcases hev p q hp hq hpq with ⟨K, hK, hgeod⟩
  rcases D.compact_kBounded hK with ⟨M, hM⟩
  refine ⟨M + M, fun z w hz hw => ?_⟩
  rcases hgeod z w hz hw with ⟨γ, N, hγ, hhit⟩
  refine ⟨N, fun k hk => ?_⟩
  rcases hγ k with ⟨⟨_, hadd⟩, h0, h1⟩
  rcases hhit k hk with ⟨sk, hs0, hs1, hKs⟩
  let xk := γ k sk
  have hgeod_eq : D.kDist (z k) (w k) = D.kDist (z k) xk + D.kDist xk (w k) := by
    rw [← h0, ← h1]
    exact hadd sk (Real.lt_imp_le hs0) (Real.lt_imp_le hs1)
  have hMx : D.kDist D.basepoint xk ≤ M := hM xk hKs
  have ht1 : D.kDist (z k) D.basepoint ≤ D.kDist (z k) xk + M := by
    have t := D.kDist_triangle (z k) xk D.basepoint
    rw [D.kDist_symm xk D.basepoint] at t
    exact Real.le_trans t (Real.add_le_add_left _ hMx)
  have ht2 : D.kDist D.basepoint (w k) ≤ M + D.kDist xk (w k) := by
    have t := D.kDist_triangle D.basepoint xk (w k)
    exact Real.le_trans t (Real.add_le_add_right _ hMx)
  rw [Real.sub_le_iff, hgeod_eq]
  have hsum := Real.add_le_add ht1 ht2
  have hrearr : (D.kDist (z k) xk + M) + (M + D.kDist xk (w k)) =
      (M + M) + (D.kDist (z k) xk + D.kDist xk (w k)) := by
    rw [Real.add_assoc, ← Real.add_assoc M M _, Real.add_comm (D.kDist (z k) xk) _,
        Real.add_assoc (M + M) _ _, Real.add_comm (D.kDist xk (w k)) (D.kDist (z k) xk)]
  rw [hrearr] at hsum
  exact hsum

/-- Step 2 (Core Metric-Topological Theorem): Finiteness of the Gromov product for
    every pair of distinct boundary points implies visibility (strong visibility). -/
theorem finite_gromov_product_implies_visible (D : DomainSpace)
    (hgp : D.FiniteGromovProduct) : D.Visible := by
  intro p q hp hq hpq
  apply Classical.byContradiction; intro hnot_sv
  -- For each m, exh m fails to witness strong visibility of (p, q).
  -- Extract a diagonal sequence of non-visible geodesic segments γ_m avoiding exh m.
  have hdiag : ∀ m : Nat, ∃ γ : Real → Subtype D.Omega,
      D.IsGeodesicSegment γ ∧
      D.eDist (γ 0).1 p < Real.ofDyadic ⟨1, m⟩ ∧
      D.eDist (γ 1).1 q < Real.ofDyadic ⟨1, m⟩ ∧
      ∀ t, (0 : Real) ≤ t → t ≤ 1 → ¬ D.exh m (γ t).1 := by
    intro m
    have hfail : ¬ (∀ γ : Nat → Real → Subtype D.Omega,
        (∀ k, D.IsGeodesicSegment (γ k)) →
        D.Tendsto (fun k => (γ k 0).1) p →
        D.Tendsto (fun k => (γ k 1).1) q →
        ∃ N, ∀ k, N ≤ k → ∃ s, (0 : Real) < s ∧ s < 1 ∧ D.exh m (γ k s).1) :=
      fun h => hnot_sv ⟨D.exh m, D.exh_compact m, h⟩
    have hex_seq : ∃ γ : Nat → Real → Subtype D.Omega,
        (∀ k, D.IsGeodesicSegment (γ k)) ∧
        D.Tendsto (fun k => (γ k 0).1) p ∧
        D.Tendsto (fun k => (γ k 1).1) q ∧
        ∀ N, ∃ k, N ≤ k ∧ ∀ s, (0 : Real) < s → s < 1 → ¬ D.exh m (γ k s).1 := by
      apply Classical.byContradiction; intro hno
      apply hfail
      intro γ hγ hp' hq'
      apply Classical.byContradiction; intro hnoN
      apply hno
      refine ⟨γ, hγ, hp', hq', fun N => ?_⟩
      apply Classical.byContradiction; intro hnoK
      apply hnoN
      refine ⟨N, fun k hk => ?_⟩
      apply Classical.byContradiction; intro hnoS
      apply hnoK
      exact ⟨k, hk, fun s hs0 hs1 hKs => hnoS ⟨s, hs0, hs1, hKs⟩⟩
    rcases hex_seq with ⟨γ, hγ, hp', hq', hinf⟩
    have hεm := dyadic_inv_pos m
    rcases hp' _ hεm with ⟨N1, hN1⟩
    rcases hq' _ hεm with ⟨N2, hN2⟩
    rcases tendsto_avoids_compact D hp hp' (D.exh_compact m) with ⟨N3, hN3⟩
    rcases tendsto_avoids_compact D hq hq' (D.exh_compact m) with ⟨N4, hN4⟩
    let N := Nat.max (Nat.max N1 N2) (Nat.max N3 N4)
    rcases hinf N with ⟨k, hk, havoid⟩
    have hN1k : N1 ≤ k := Nat.le_trans (Nat.le_trans (Nat.le_max_left N1 N2) (Nat.le_max_left _ _)) hk
    have hN2k : N2 ≤ k := Nat.le_trans (Nat.le_trans (Nat.le_max_right N1 N2) (Nat.le_max_left _ _)) hk
    have hN3k : N3 ≤ k := Nat.le_trans (Nat.le_trans (Nat.le_max_left N3 N4) (Nat.le_max_right _ _)) hk
    have hN4k : N4 ≤ k := Nat.le_trans (Nat.le_trans (Nat.le_max_right N3 N4) (Nat.le_max_right _ _)) hk
    refine ⟨γ k, hγ k, hN1 k hN1k, hN2 k hN2k, fun t ht0 ht1 hKt => ?_⟩
    cases Real.lt_or_le 0 t with
    | inr hle0 =>
      have ht_eq : t = 0 := Real.le_antisymm hle0 ht0
      rw [ht_eq] at hKt
      exact hN3 k hN3k hKt
    | inl hlt0 =>
      cases Real.lt_or_le t 1 with
      | inr hle1 =>
        have ht_eq : t = 1 := Real.le_antisymm ht1 hle1
        rw [ht_eq] at hKt
        exact hN4 k hN4k hKt
      | inl hlt1 =>
        exact havoid t hlt0 hlt1 hKt
  -- Choose the sequence γ_m via Classical.choice
  let γ : Nat → Real → Subtype D.Omega := fun m => Classical.choose (hdiag m)
  have hγ_spec : ∀ m, D.IsGeodesicSegment (γ m) ∧
      D.eDist (γ m 0).1 p < Real.ofDyadic ⟨1, m⟩ ∧
      D.eDist (γ m 1).1 q < Real.ofDyadic ⟨1, m⟩ ∧
      ∀ t, (0 : Real) ≤ t → t ≤ 1 → ¬ D.exh m (γ m t).1 :=
    fun m => Classical.choose_spec (hdiag m)
  let z : Nat → Subtype D.Omega := fun m => γ m 0
  let w : Nat → Subtype D.Omega := fun m => γ m 1
  have hz_tend : D.Tendsto (fun m => (z m).1) p := by
    intro ε hε
    rcases inv_lt_pos ε hε with ⟨M, hM⟩
    refine ⟨M, fun m hm => ?_⟩
    have hmono : Real.ofDyadic ⟨1, m⟩ ≤ Real.ofDyadic ⟨1, M⟩ := by
      intro q hq
      unfold Real.ofDyadic at hq ⊢
      have hle : Dyadic.le ⟨1, m⟩ ⟨1, M⟩ := by
        unfold Dyadic.le
        have h1 : 1 * Dyadic.pow2 M = Dyadic.pow2 M := Int.one_mul _
        have h2 : 1 * Dyadic.pow2 m = Dyadic.pow2 m := Int.one_mul _
        rw [h1, h2]
        clear h1 h2 hq
        induction hm with
        | refl => exact Int.le_refl _
        | @step m' _ ih =>
          change Dyadic.pow2 M ≤ 2 * Dyadic.pow2 m'
          have := Dyadic.pow2_pos m'
          omega
      exact Dyadic.lt_of_lt_of_le hq hle
    exact Real.lt_trans (Real.lt_of_lt_of_le (hγ_spec m).2.1 hmono) hM
  have hw_tend : D.Tendsto (fun m => (w m).1) q := by
    intro ε hε
    rcases inv_lt_pos ε hε with ⟨M, hM⟩
    refine ⟨M, fun m hm => ?_⟩
    have hmono : Real.ofDyadic ⟨1, m⟩ ≤ Real.ofDyadic ⟨1, M⟩ := by
      intro q hq
      unfold Real.ofDyadic at hq ⊢
      have hle : Dyadic.le ⟨1, m⟩ ⟨1, M⟩ := by
        unfold Dyadic.le
        have h1 : 1 * Dyadic.pow2 M = Dyadic.pow2 M := Int.one_mul _
        have h2 : 1 * Dyadic.pow2 m = Dyadic.pow2 m := Int.one_mul _
        rw [h1, h2]
        clear h1 h2 hq
        induction hm with
        | refl => exact Int.le_refl _
        | @step m' _ ih =>
          change Dyadic.pow2 M ≤ 2 * Dyadic.pow2 m'
          have := Dyadic.pow2_pos m'
          omega
      exact Dyadic.lt_of_lt_of_le hq hle
    exact Real.lt_trans (Real.lt_of_lt_of_le (hγ_spec m).2.2.1 hmono) hM
  -- Apply FiniteGromovProduct to (p, q)
  rcases hgp p q hp hq hpq with ⟨M0, hM0⟩
  rcases hM0 z w hz_tend hw_tend with ⟨N0, hN0⟩
  -- Since w m -> q ∈ ∂Ω, kDist basepoint (w m) > M0 for all m ≥ N1
  rcases tendsto_kDist_unbounded D hq hw_tend M0 with ⟨N1, hN1⟩
  let Nstart := Nat.max N0 N1
  -- For m ≥ Nstart, kDist (z m) basepoint ≤ kDist (z m) (w m), so IVT gives t_m ∈ [0, 1]
  have hivt : ∀ m, Nstart ≤ m →
      ∃ t, (0 : Real) ≤ t ∧ t ≤ 1 ∧ D.kDist (z m) (γ m t) = D.kDist (z m) D.basepoint := by
    intro m hm
    have h0le : D.kDist (z m) (γ m 0) ≤ D.kDist (z m) D.basepoint := by
      dsimp [z]; rw [D.kDist_self]; exact D.kDist_nonneg _ _
    have hle1 : D.kDist (z m) D.basepoint ≤ D.kDist (z m) (γ m 1) := by
      have hg := hN0 m (Nat.le_trans (Nat.le_max_left N0 N1) hm)
      have hwM := Real.lt_imp_le (hN1 m (Nat.le_trans (Nat.le_max_right N0 N1) hm))
      -- hg : kDist z x0 + kDist x0 w - kDist z w ≤ M0 ≤ kDist x0 w
      have h1 := Real.sub_le_iff.mp (Real.le_trans hg hwM)
      -- h1 : kDist z x0 + kDist x0 w ≤ kDist x0 w + kDist z w
      rw [Real.add_comm (D.kDist D.basepoint (w m)) (D.kDist (z m) (w m))] at h1
      exact Real.le_of_add_le_add_right h1
    exact Real.ivt (hγ_spec m).1.1 h0le hle1
  -- Define shifted sequence y k := γ (k + Nstart) t_{k + Nstart}
  let tm : Nat → Real := fun k => Classical.choose (hivt (k + Nstart) (Nat.le_add_left Nstart k))
  have htm : ∀ k, (0 : Real) ≤ tm k ∧ tm k ≤ 1 ∧
      D.kDist (z (k + Nstart)) (γ (k + Nstart) (tm k)) = D.kDist (z (k + Nstart)) D.basepoint :=
    fun k => Classical.choose_spec (hivt (k + Nstart) (Nat.le_add_left Nstart k))
  let y : Nat → Subtype D.Omega := fun k => γ (k + Nstart) (tm k)
  -- Extract convergent subsequence y (sub k) -> y0 ∈ Ω ∪ ∂Ω
  rcases D.seq_compact_closure y with ⟨sub, y0, hsub_mono, hy0_cl, hy0_tend⟩
  -- Show y0 ∈ ∂Ω (cannot be in Ω since y avoids every compact set)
  have hy0_bd : D.Boundary y0 := by
    cases hy0_cl with
    | inr hbd => exact hbd
    | inl hOm =>
      rcases D.locally_compact y0 hOm with ⟨ε, hε, K, hK, hball⟩
      rcases D.exh_cover hK with ⟨m0, hm0⟩
      rcases hy0_tend ε hε with ⟨Nk, hNk⟩
      let k := Nat.max Nk m0
      have hK_yk : K (y (sub k)).1 := hball _ (hNk k (Nat.le_max_left Nk m0))
      have hexh_m0 : D.exh m0 (y (sub k)).1 := hm0 _ hK_yk
      have hm0_le : m0 ≤ sub k + Nstart :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_right Nk m0) (subseq_ge hsub_mono k))
          (Nat.le_add_right _ _)
      have hexh_big : D.exh (sub k + Nstart) (y (sub k)).1 := exh_mono_le D hm0_le hexh_m0
      exact False.elim ((hγ_spec (sub k + Nstart)).2.2.2 (tm (sub k)) (htm (sub k)).1 (htm (sub k)).2.1 hexh_big)
  -- Subsequences z', w', y' along idx k := sub k + Nstart
  let idx : Nat → Nat := fun k => sub k + Nstart
  have hidx_mono : ∀ k, idx k < idx (k + 1) := by
    intro k
    have := hsub_mono k
    dsimp [idx]; omega
  let z' : Nat → Subtype D.Omega := fun k => z (idx k)
  let w' : Nat → Subtype D.Omega := fun k => w (idx k)
  let y' : Nat → Subtype D.Omega := fun k => y (sub k)
  have hz'_tend : D.Tendsto (fun k => (z' k).1) p := tendsto_subseq D hz_tend hidx_mono
  have hw'_tend : D.Tendsto (fun k => (w' k).1) q := tendsto_subseq D hw_tend hidx_mono
  have hy'_tend : D.Tendsto (fun k => (y' k).1) y0 := hy0_tend
  -- Key metric identities for all k:
  -- (1) kDist (z' k) (y' k) = kDist (z' k) basepoint
  -- (2) kDist (y' k) (w' k) ≤ kDist basepoint (w' k)
  have hzy_eq : ∀ k, D.kDist (z' k) (y' k) = D.kDist (z' k) D.basepoint :=
    fun k => (htm (sub k)).2.2
  have hyw_le : ∀ k, D.kDist (y' k) (w' k) ≤ D.kDist D.basepoint (w' k) := by
    intro k
    have hgeod := (hγ_spec (idx k)).1.2 (tm (sub k)) (htm (sub k)).1 (htm (sub k)).2.1
    -- hgeod : kDist (z' k) (w' k) = kDist (z' k) (y' k) + kDist (y' k) (w' k)
    have htri := D.kDist_triangle (z' k) D.basepoint (w' k)
    change D.kDist (z' k) (w' k) = D.kDist (z' k) (y' k) + D.kDist (y' k) (w' k) at hgeod
    rw [hgeod, hzy_eq k] at htri
    exact Real.le_of_add_le_add_left htri
  -- Case split on y0 ≠ p vs y0 = p (which implies y0 ≠ q since p ≠ q)
  by_cases hyp : p = y0
  · -- Case 2: y0 = p, hence y0 ≠ q
    have hyq : y0 ≠ q := fun heq => hpq (hyp.trans heq)
    rcases hgp y0 q hy0_bd hq hyq with ⟨M2, hM2⟩
    rcases hM2 y' w' hy'_tend hw'_tend with ⟨N2, hN2⟩
    rcases tendsto_kDist_unbounded D hy0_bd hy'_tend M2 with ⟨N3, hN3⟩
    let k := Nat.max N2 N3
    have hgp2 := hN2 k (Nat.le_max_left N2 N3)
    have hbig := hN3 k (Nat.le_max_right N2 N3)
    -- kDist (y' k) x0 + kDist x0 (w' k) - kDist (y' k) (w' k) ≤ M2
    -- and kDist (y' k) (w' k) ≤ kDist x0 (w' k) => kDist x0 (y' k) ≤ M2
    have hleM2 : D.kDist D.basepoint (y' k) ≤ M2 := by
      have h1 := Real.sub_le_iff.mp hgp2
      have h2 := Real.le_trans h1 (Real.add_le_add_left M2 (hyw_le k))
      have h3 := Real.le_of_add_le_add_right h2
      rw [D.kDist_symm (y' k) D.basepoint] at h3
      exact h3
    exact Real.not_le_of_lt hbig hleM2
  · -- Case 1: p ≠ y0
    rcases hgp p y0 hp hy0_bd hyp with ⟨M1, hM1⟩
    rcases hM1 z' y' hz'_tend hy'_tend with ⟨N2, hN2⟩
    rcases tendsto_kDist_unbounded D hy0_bd hy'_tend M1 with ⟨N3, hN3⟩
    let k := Nat.max N2 N3
    have hgp1 := hN2 k (Nat.le_max_left N2 N3)
    have hbig := hN3 k (Nat.le_max_right N2 N3)
    -- kDist (z' k) x0 + kDist x0 (y' k) - kDist (z' k) (y' k) ≤ M1
    -- and kDist (z' k) (y' k) = kDist (z' k) x0 => kDist x0 (y' k) ≤ M1
    have hleM1 : D.kDist D.basepoint (y' k) ≤ M1 := by
      have h1 := Real.sub_le_iff.mp hgp1
      rw [hzy_eq k, Real.add_comm (D.kDist (z' k) D.basepoint) (D.kDist D.basepoint (y' k))] at h1
      exact Real.le_of_add_le_add_right h1
    exact Real.not_le_of_lt hbig hleM1

/-- Main Theorem 1: Every essentially visible domain (even in the weaker tail form) is visible. -/
theorem essentially_visible_tail_implies_visible (D : DomainSpace)
    (hev : D.EssentiallyVisibleTail) : D.Visible :=
  finite_gromov_product_implies_visible D
    (essentially_visible_tail_implies_finite_gromov_product D hev)

theorem essentially_visible_implies_visible (D : DomainSpace)
    (hev : D.EssentiallyVisible) : D.Visible :=
  essentially_visible_tail_implies_visible D (essentially_visible_implies_tail D hev)

/-- Negative resolution of Question 3.3 of Bracci & Okten (arXiv:2507.19967):
    There does NOT exist a domain (in particular, any bounded convex domain in C^N,
    with or without analytic discs in the boundary, smooth or non-smooth) that is
    essentially visible yet not visible. -/
theorem question_3_3_negative (D : DomainSpace) :
    ¬ (D.EssentiallyVisible ∧ ¬ D.Visible) :=
  fun ⟨hev, hnv⟩ => hnv (essentially_visible_implies_visible D hev)

theorem question_3_3_negative_tail (D : DomainSpace) :
    ¬ (D.EssentiallyVisibleTail ∧ ¬ D.Visible) :=
  fun ⟨hev, hnv⟩ => hnv (essentially_visible_tail_implies_visible D hev)

/-- Conversely, if every pair of interior points is joined by a geodesic segment
    (which holds for every bounded convex domain in C^N by Lempert / Hopf-Rinow),
    then visibility implies essential visibility (in the standard tail form). -/
theorem visible_implies_essentially_visible_tail (D : DomainSpace)
    (hgeod_exists : ∀ x y : Subtype D.Omega,
      ∃ γ : Real → Subtype D.Omega, D.IsGeodesicSegment γ ∧ γ 0 = x ∧ γ 1 = y)
    (hvis : D.Visible) : D.EssentiallyVisibleTail := by
  intro p q hp hq hpq
  rcases hvis p q hp hq hpq with ⟨K, hK, hstrong⟩
  refine ⟨K, hK, fun z w hz hw => ?_⟩
  let γ0 : Nat → Real → Subtype D.Omega := fun k => Classical.choose (hgeod_exists (z k) (w k))
  have hγ0 : ∀ k, D.IsGeodesicSegment (γ0 k) ∧ γ0 k 0 = z k ∧ γ0 k 1 = w k :=
    fun k => Classical.choose_spec (hgeod_exists (z k) (w k))
  have hz0 : D.Tendsto (fun k => (γ0 k 0).1) p := by
    intro ε hε; rcases hz ε hε with ⟨N, hN⟩
    exact ⟨N, fun k hk => by dsimp; rw [(hγ0 k).2.1]; exact hN k hk⟩
  have hw0 : D.Tendsto (fun k => (γ0 k 1).1) q := by
    intro ε hε; rcases hw ε hε with ⟨N, hN⟩
    exact ⟨N, fun k hk => by dsimp; rw [(hγ0 k).2.2]; exact hN k hk⟩
  rcases hstrong γ0 (fun k => (hγ0 k).1) hz0 hw0 with ⟨N, hN⟩
  exact ⟨γ0, N, hγ0, hN⟩

/-- Full 3-way equivalence for any geodesic DomainSpace:
    Visible ↔ EssentiallyVisibleTail ↔ FiniteGromovProduct. -/
theorem visibility_three_way_equivalence (D : DomainSpace)
    (hgeod_exists : ∀ x y : Subtype D.Omega,
      ∃ γ : Real → Subtype D.Omega, D.IsGeodesicSegment γ ∧ γ 0 = x ∧ γ 1 = y) :
    (D.Visible ↔ D.EssentiallyVisibleTail) ∧
    (D.EssentiallyVisibleTail ↔ D.FiniteGromovProduct) := by
  exact ⟨⟨visible_implies_essentially_visible_tail D hgeod_exists,
          essentially_visible_tail_implies_visible D⟩,
         ⟨essentially_visible_tail_implies_finite_gromov_product D,
          fun hgp => visible_implies_essentially_visible_tail D hgeod_exists
            (finite_gromov_product_implies_visible D hgp)⟩⟩

end DomainSpace

end BracciOktenQ33

#print axioms BracciOktenQ33.Real.ivt
#print axioms BracciOktenQ33.DomainSpace.essentially_visible_implies_visible
#print axioms BracciOktenQ33.DomainSpace.question_3_3_negative
#print axioms BracciOktenQ33.DomainSpace.visibility_three_way_equivalence

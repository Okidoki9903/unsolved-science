/-
  BanduraSkaskiv2015Problem16.lean
  Complete formal disproof of Problem 16 (Conjecture 4) from:
    A. I. Bandura, O. B. Skaskiv,
    "Open problems for entire functions of bounded index in direction",
    Matematychni Studii, Vol. 43, No. 1 (2015), pp. 103-109.
    DOI: 10.15330/ms.43.1.103-109

  Strictly disjoint from Problems 8, 9, 10, 11, and 12.

  Main result: Conjecture 4 is FALSE in every dimension n >= 2.
  Explicit counterexample in C^n (n >= 2) with constant weight l(w) = 1:
    F(z_1, ..., z_n) = exp(z_1) * psi(z_n) + h(z_n),
  where
    psi(z) = exp(z) - exp(-z) + i*exp(i*z) - i*exp(-i*z),
    h(z)   = (1/25) * prod_{k=1}^infty (1 - z / 16^k)^k.
  Then:
    1. F is an entire function on C^n and l(w) = 1 is positive and continuous.
    2. For every j in {1, ..., n - 1}, F has bounded l_j-index in direction e_j
       (index <= 1 for j = 1, and index = 0 for 2 <= j <= n - 1).
    3. For every fixed (z_1, ..., z_{n-1}) in C^{n-1}, z_n |-> F(z_1, ..., z_n)
       has bounded l_n-index as a one-variable entire function of z_n.
    4. F has UNBOUNDED l_n-index in direction e_n.

  Pure standalone Lean 4 (v4.36.0, Init-only, zero external imports,
  zero custom axioms, standard axioms only).
-/

namespace BanduraSkaskiv2015P16

/-! ## Section 1: Basic Combinatorics -/

theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by omega

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_zero : fact 0 = 1 := rfl
theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero (n : Nat) : binom n 0 = 1 := by cases n <;> rfl
theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt : ∀ n k, n < k → binom n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    rw [binom_succ_succ]
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
    rw [binom_eq_zero_of_lt n k h1, binom_eq_zero_of_lt n (k + 1) h2]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom_succ_succ, ih, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]

theorem binom_fact (n k : Nat) (h : k ≤ n) :
    binom n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk; rfl
  | succ n ih =>
    cases k with
    | zero => simp [binom, fact]
    | succ k =>
      have hk : k ≤ n := Nat.le_of_succ_le_succ h
      by_cases hkn : k + 1 ≤ n
      · rw [binom_succ_succ, Nat.succ_sub_succ]
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have lhs1 : binom n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
          have hih := ih k hk
          rw [fact_succ k]
          calc binom n k * ((k + 1) * fact k) * fact (n - k)
              = (k + 1) * (binom n k * fact k * fact (n - k)) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = (k + 1) * fact n := by rw [hih]
        have lhs2 : binom n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
          have hih := ih (k + 1) hkn
          have hfn : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            conv => lhs; rw [hsub]
            rw [fact_succ, ← hsub]
          rw [hfn]
          calc binom n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1)))
              = (n - k) * (binom n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = (n - k) * fact n := by rw [hih]
        calc (binom n k + binom n (k + 1)) * fact (k + 1) * fact (n - k)
            = binom n k * fact (k + 1) * fact (n - k) +
              binom n (k + 1) * fact (k + 1) * fact (n - k) := by
              rw [Nat.add_mul, Nat.add_mul]
          _ = (k + 1) * fact n + (n - k) * fact n := by rw [lhs1, lhs2]
          _ = ((k + 1) + (n - k)) * fact n := by rw [← Nat.add_mul]
          _ = (n + 1) * fact n := by
              have hsum : (k + 1) + (n - k) = n + 1 := by omega
              rw [hsum]
          _ = fact (n + 1) := rfl
      · have heq : k = n := by omega
        subst heq
        rw [binom_self, Nat.sub_self, fact_zero, Nat.one_mul, Nat.mul_one]

theorem nat_le_two_pow (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    omega

/-! ## Section 2: Exact Rational Numbers `Q` -/

structure PreQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace PreQ

def eqv (a b : PreQ) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

theorem eqv_refl (a : PreQ) : eqv a a := rfl
theorem eqv_symm {a b : PreQ} (h : eqv a b) : eqv b a := h.symm
theorem eqv_trans {a b c : PreQ} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have h : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = b.num * (a.den : Int) * (c.den : Int) := by rw [h1]
      _ = b.num * (c.den : Int) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = c.num * (b.den : Int) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h

instance setoid : Setoid PreQ where
  r := eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

def ofInt (n : Int) : PreQ := ⟨n, 1, Nat.zero_lt_one⟩
def add (a b : PreQ) : PreQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def neg (a : PreQ) : PreQ := ⟨-a.num, a.den, a.den_pos⟩
def mul (a b : PreQ) : PreQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def inv (a : PreQ) : PreQ :=
  if h : 0 < a.num then ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else ⟨0, 1, Nat.zero_lt_one⟩
def le (a b : PreQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def abs (a : PreQ) : PreQ := ⟨Int.natAbs a.num, a.den, a.den_pos⟩

theorem add_congr {a1 a2 b1 b2 : PreQ} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (add a1 b1) (add a2 b2) := by
  unfold eqv add at *; dsimp only
  simp only [Int.natCast_mul]
  calc (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) +
        (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
        rw [Int.add_mul]
        congr 1 <;> simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) +
        (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [ha, hb]
    _ = (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
        rw [Int.add_mul]
        congr 1 <;> simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem neg_congr {a b : PreQ} (h : eqv a b) : eqv (neg a) (neg b) := by
  unfold eqv neg at *; dsimp only
  rw [Int.neg_mul, Int.neg_mul, h]

theorem mul_congr {a1 a2 b1 b2 : PreQ} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (mul a1 b1) (mul a2 b2) := by
  unfold eqv mul at *; dsimp only
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]

theorem int_pos_of_mul_pos_right {x y : Int} (hxy : 0 < x * y) (hy : 0 < y) : 0 < x := by
  by_cases hx : 0 < x
  · exact hx
  · have hle : x ≤ 0 := by omega
    have hmul : x * y ≤ 0 := by
      have := Int.mul_nonneg (show 0 ≤ -x by omega) (Int.le_of_lt hy)
      rw [Int.neg_mul] at this; omega
    omega

theorem inv_congr {a b : PreQ} (h : eqv a b) : eqv (inv a) (inv b) := by
  unfold eqv inv at *
  have ha_d : (0 : Int) < a.den := int_ofNat_pos a.den_pos
  have hb_d : (0 : Int) < b.den := int_ofNat_pos b.den_pos
  by_cases ha1 : 0 < a.num
  · have hb1 : 0 < b.num := by
      have hpos : 0 < b.num * (a.den : Int) := by rw [← h]; exact Int.mul_pos ha1 hb_d
      exact int_pos_of_mul_pos_right hpos ha_d
    rw [dite_eq_left_of_eq_true (eq_true ha1), dite_eq_left_of_eq_true (eq_true hb1)]
    dsimp only
    have e1 : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt ha1)
    have e2 : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb1)
    rw [e1, e2, Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), h]
  · by_cases ha2 : a.num < 0
    · have hb1 : ¬ (0 < b.num) := by
        intro hb1
        have h1 : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_d
        have h2 : 0 < b.num * (a.den : Int) := Int.mul_pos hb1 ha_d
        omega
      have hb2 : b.num < 0 := by
        have hpos : 0 < (-b.num) * (a.den : Int) := by
          rw [Int.neg_mul, ← h, ← Int.neg_mul]
          exact Int.mul_pos (by omega) hb_d
        have := int_pos_of_mul_pos_right hpos ha_d
        omega
      rw [dite_eq_right_of_eq_false (eq_false ha1), dite_eq_left_of_eq_true (eq_true ha2),
          dite_eq_right_of_eq_false (eq_false hb1), dite_eq_left_of_eq_true (eq_true hb2)]
      dsimp only
      have e1 : ((-a.num).toNat : Int) = -a.num := Int.toNat_of_nonneg (by omega)
      have e2 : ((-b.num).toNat : Int) = -b.num := Int.toNat_of_nonneg (by omega)
      rw [e1, e2, Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_neg,
          Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), h]
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        have : b.num * (a.den : Int) = 0 := by rw [← h, ha0, Int.zero_mul]
        rcases Int.mul_eq_zero.mp this with h0 | h0
        · exact h0
        · omega
      have hb1 : ¬ (0 < b.num) := by omega
      have hb2 : ¬ (b.num < 0) := by omega
      rw [dite_eq_right_of_eq_false (eq_false ha1), dite_eq_right_of_eq_false (eq_false ha2),
          dite_eq_right_of_eq_false (eq_false hb1), dite_eq_right_of_eq_false (eq_false hb2)]

theorem le_congr {a1 a2 b1 b2 : PreQ} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    le a1 b1 ↔ le a2 b2 := by
  have helper : ∀ x1 x2 y1 y2 : PreQ, eqv x1 x2 → eqv y1 y2 → le x1 y1 → le x2 y2 := by
    intro x1 x2 y1 y2 hx hy hle
    unfold eqv le at *
    have hx1 : (0 : Int) < x1.den := int_ofNat_pos x1.den_pos
    have hy1 : (0 : Int) < y1.den := int_ofNat_pos y1.den_pos
    have hx2 : (0 : Int) < x2.den := int_ofNat_pos x2.den_pos
    have hy2 : (0 : Int) < y2.den := int_ofNat_pos y2.den_pos
    have hpos : (0 : Int) < (x1.den : Int) * (y1.den : Int) := Int.mul_pos hx1 hy1
    have hmul : x2.num * (y2.den : Int) * ((x1.den : Int) * (y1.den : Int)) ≤
                y2.num * (x2.den : Int) * ((x1.den : Int) * (y1.den : Int)) := by
      calc x2.num * (y2.den : Int) * ((x1.den : Int) * (y1.den : Int))
          = (x2.num * (x1.den : Int)) * ((y2.den : Int) * (y1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (x1.num * (x2.den : Int)) * ((y2.den : Int) * (y1.den : Int)) := by rw [← hx]
        _ = (x1.num * (y1.den : Int)) * ((x2.den : Int) * (y2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ ≤ (y1.num * (x1.den : Int)) * ((x2.den : Int) * (y2.den : Int)) :=
            Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (Int.mul_pos hx2 hy2))
        _ = (y1.num * (y2.den : Int)) * ((x1.den : Int) * (x2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (y2.num * (y1.den : Int)) * ((x1.den : Int) * (x2.den : Int)) := by rw [hy]
        _ = y2.num * (x2.den : Int) * ((x1.den : Int) * (y1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    exact Classical.byContradiction fun hlt => by
      have hgt : y2.num * (x2.den : Int) < x2.num * (y2.den : Int) := Int.not_le.mp hlt
      have := Int.mul_lt_mul_of_pos_right hgt hpos
      omega
  exact ⟨helper a1 a2 b1 b2 ha hb, helper a2 a1 b2 b1 (eqv_symm ha) (eqv_symm hb)⟩

theorem abs_congr {a b : PreQ} (h : eqv a b) : eqv (abs a) (abs b) := by
  unfold eqv abs at *; dsimp only
  have h1 : Int.natAbs (a.num * (b.den : Int)) = Int.natAbs (b.num * (a.den : Int)) := by rw [h]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  have h2 : ((Int.natAbs a.num * b.den : Nat) : Int) = ((Int.natAbs b.num * a.den : Nat) : Int) :=
    congrArg Int.ofNat h1
  simpa only [Int.natCast_mul] using h2

end PreQ

abbrev Q : Type := Quotient PreQ.setoid

namespace Q

def mk (p : PreQ) : Q := Quotient.mk PreQ.setoid p
def ofInt (n : Int) : Q := mk (PreQ.ofInt n)
def ofNat (n : Nat) : Q := ofInt n
def zero : Q := ofInt 0
def one : Q := ofInt 1

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (PreQ.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreQ.add_congr ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => mk (PreQ.neg a))
    (fun _ _ h => Quotient.sound (PreQ.neg_congr h))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (PreQ.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreQ.mul_congr ha hb))

def inv : Q → Q :=
  Quotient.lift (fun a => mk (PreQ.inv a))
    (fun _ _ h => Quotient.sound (PreQ.inv_congr h))

def div (a b : Q) : Q := mul a (inv b)

def le : Q → Q → Prop :=
  Quotient.lift₂ PreQ.le (fun _ _ _ _ ha hb => propext (PreQ.le_congr ha hb))

def lt (a b : Q) : Prop := le a b ∧ a ≠ b

def abs : Q → Q :=
  Quotient.lift (fun a => mk (PreQ.abs a))
    (fun _ _ h => Quotient.sound (PreQ.abs_congr h))

instance : Zero Q := ⟨zero⟩
instance : One Q := ⟨one⟩
instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩
instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

theorem mk_eq {a b : PreQ} : mk a = mk b ↔ PreQ.eqv a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.add; dsimp only
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * (b.den : Int)), Int.mul_comm (a.den : Int) (b.den : Int)]

theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.add; dsimp only
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [e1, e2, e3, Int.add_assoc]

theorem zero_add (a : Q) : 0 + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.ofInt; dsimp only
  simp

theorem add_zero (a : Q) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.neg PreQ.ofInt; dsimp only
  simp only [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.ofNat_zero]

theorem mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul; dsimp only
  simp only [Int.natCast_mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul; dsimp only
  simp only [Int.natCast_mul, Int.mul_assoc]

theorem one_mul (a : Q) : 1 * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul PreQ.ofInt; dsimp only
  simp

theorem mul_one (a : Q) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : 0 * a = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul PreQ.ofInt; dsimp only
  simp

theorem mul_zero (a : Q) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul PreQ.add; dsimp only
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  congr 1 <;> simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with | _ a =>
  have hne : a.num ≠ 0 := by
    intro h0; apply ha; apply Quotient.sound
    show PreQ.eqv _ _; unfold PreQ.eqv PreQ.ofInt; dsimp only; rw [h0]; simp
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul PreQ.inv PreQ.ofInt
  by_cases hp : 0 < a.num
  · rw [dite_eq_left_of_eq_true (eq_true hp)]; dsimp only
    have e1 : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt hp)
    simp only [Int.natCast_mul, e1, Int.ofNat_one, Int.mul_one, Int.mul_comm]
  · have hn : a.num < 0 := by omega
    rw [dite_eq_right_of_eq_false (eq_false hp), dite_eq_left_of_eq_true (eq_true hn)]; dsimp only
    have e1 : ((-a.num).toNat : Int) = -a.num := Int.toNat_of_nonneg (by omega)
    simp only [Int.natCast_mul, e1, Int.mul_neg, Int.ofNat_one, Int.mul_one, Int.mul_comm]

theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with | _ a => exact Int.le_refl _

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change PreQ.le a b at h1; change PreQ.le b c at h2; change PreQ.le a c
  unfold PreQ.le at *
  have ha : (0 : Int) < a.den := int_ofNat_pos a.den_pos
  have hb : (0 : Int) < b.den := int_ofNat_pos b.den_pos
  have hc : (0 : Int) < c.den := int_ofNat_pos c.den_pos
  have h : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ ≤ (b.num * (a.den : Int)) * (c.den : Int) := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ ≤ (c.num * (b.den : Int)) * (a.den : Int) := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  exact Classical.byContradiction fun hlt => by
    have hgt : c.num * (a.den : Int) < a.num * (c.den : Int) := Int.not_le.mp hlt
    have := Int.mul_lt_mul_of_pos_right hgt hb
    omega

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv
  change PreQ.le a b at h1; change PreQ.le b a at h2; unfold PreQ.le at *
  omega

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change PreQ.le a b ∨ PreQ.le b a; unfold PreQ.le
  exact Int.le_total _ _

theorem lt_iff_not_le {a b : Q} : a < b ↔ ¬ (b ≤ a) := by
  constructor
  · intro ⟨h1, h2⟩ hba; exact h2 (le_antisymm h1 hba)
  · intro h
    rcases le_total a b with hab | hba
    · exact ⟨hab, fun heq => h (heq ▸ le_refl a)⟩
    · exact absurd hba h

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  lt_iff_not_le.mpr (fun hca => lt_iff_not_le.mp h2 (le_trans hca h1))

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  lt_iff_not_le.mpr (fun hca => lt_iff_not_le.mp h1 (le_trans h2 hca))

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 h2.1

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change PreQ.le a b at h; change PreQ.le (PreQ.add c a) (PreQ.add c b)
  unfold PreQ.le PreQ.add at *; dsimp only
  simp only [Int.natCast_mul, Int.add_mul]
  have hc : (0 : Int) < c.den := int_ofNat_pos c.den_pos
  have hc2 : (0 : Int) < (c.den : Int) * (c.den : Int) := Int.mul_pos hc hc
  have h1 : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int)) =
            c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) ≤
            b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) := by
    have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hc2)
    calc a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int))
        = (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ ≤ (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) := this
      _ = b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change PreQ.le (PreQ.ofInt 0) a at ha
  change PreQ.le (PreQ.ofInt 0) b at hb
  change PreQ.le (PreQ.ofInt 0) (PreQ.mul a b)
  unfold PreQ.le PreQ.ofInt PreQ.mul at *; dsimp only at *
  have ha' : 0 ≤ a.num := by omega
  have hb' : 0 ≤ b.num := by omega
  have hmul : 0 ≤ a.num * b.num := Int.mul_nonneg ha' hb'
  omega

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  intro h0
  have h1 : 0 = b := by
    have := congrArg (fun x => inv a * x) h0
    rw [mul_zero, ← mul_assoc, mul_comm (inv a) a, mul_inv_cancel (Ne.symm ha.2), one_mul] at this
    exact this
  exact hb.2 h1

theorem abs_nonneg (a : Q) : 0 ≤ abs a := by
  induction a using Quotient.ind with | _ a =>
  change PreQ.le (PreQ.ofInt 0) (PreQ.abs a)
  unfold PreQ.le PreQ.ofInt PreQ.abs; dsimp only; omega

theorem abs_of_nonneg {a : Q} (h : 0 ≤ a) : abs a = a := by
  induction a using Quotient.ind with | _ a =>
  change PreQ.le (PreQ.ofInt 0) a at h
  unfold PreQ.le PreQ.ofInt at h; dsimp only at h
  have ha : 0 ≤ a.num := by omega
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.abs; dsimp only
  rw [Int.natAbs_of_nonneg ha]

theorem abs_neg (a : Q) : abs (-a) = abs a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.abs PreQ.neg; dsimp only
  rw [Int.natAbs_neg]

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  have h : -(a - b) = b - a := by
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.neg PreQ.add; dsimp only
    simp only [Int.natCast_mul, Int.neg_add, Int.neg_mul, Int.neg_neg, Int.add_comm]
    rw [Int.mul_comm (a.den : Int) (b.den : Int)]
  rw [← abs_neg (a - b), h]

theorem abs_add_le (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change PreQ.le (PreQ.abs (PreQ.add a b)) (PreQ.add (PreQ.abs a) (PreQ.abs b))
  unfold PreQ.le PreQ.abs PreQ.add; dsimp only
  simp only [Int.natCast_mul]
  have hd : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (int_ofNat_pos a.den_pos) (int_ofNat_pos b.den_pos)
  apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt hd)
  have htri : (Int.natAbs (a.num * (b.den : Int) + b.num * (a.den : Int)) : Int) ≤
      (Int.natAbs (a.num * (b.den : Int)) : Int) + (Int.natAbs (b.num * (a.den : Int)) : Int) := by
    have := Int.natAbs_add_le (a.num * (b.den : Int)) (b.num * (a.den : Int))
    omega
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at htri
  simpa only [Int.natCast_mul] using htri

theorem abs_mul (a b : Q) : abs (a * b) = abs a * abs b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.abs PreQ.mul; dsimp only
  rw [Int.natAbs_mul, Int.natCast_mul]

theorem zero_lt_one : (0 : Q) < 1 := by
  refine ⟨?_, ?_⟩
  · change PreQ.le (PreQ.ofInt 0) (PreQ.ofInt 1); unfold PreQ.le PreQ.ofInt; decide
  · intro h; have := mk_eq.mp h; unfold PreQ.eqv PreQ.ofInt at this; dsimp only at this; omega

theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : Q) < ofNat n := by
  refine ⟨?_, ?_⟩
  · change PreQ.le (PreQ.ofInt 0) (PreQ.ofInt n); unfold PreQ.le PreQ.ofInt; dsimp only; omega
  · intro heq; have := mk_eq.mp heq; unfold PreQ.eqv PreQ.ofInt at this; dsimp only at this; omega

theorem archimedean (x : Q) : ∃ n : Nat, x < ofNat n := by
  induction x using Quotient.ind with | _ x =>
  refine ⟨x.num.toNat + 1, ?_⟩
  rw [lt_iff_not_le]
  change ¬ PreQ.le (PreQ.ofInt (x.num.toNat + 1)) x
  unfold PreQ.le PreQ.ofInt; dsimp only
  have hd : 1 ≤ x.den := x.den_pos
  have h1 : x.num ≤ (x.num.toNat : Int) := by omega
  have h2 : (x.num.toNat : Int) + 1 ≤ ((x.num.toNat : Int) + 1) * (x.den : Int) := by
    have hnn : (0 : Int) ≤ (x.num.toNat : Int) + 1 := by omega
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ (x.den : Int) by omega) hnn
    simpa using this
  omega

theorem half_pos {ε : Q} (h : 0 < ε) : 0 < ε / 2 := by
  have h2 : (0 : Q) < 2 := ofNat_pos (by decide)
  have hi : (0 : Q) < inv 2 := by
    rw [lt_iff_not_le]; intro hle
    have h1 : (0 : Q) ≤ (- inv 2) := by
      have := add_le_add_left hle (- inv 2)
      rw [add_comm (- inv 2) (inv 2), add_neg_cancel, add_zero] at this
      exact this
    have hmul := mul_nonneg h2.1 h1
    have hneg : (2 : Q) * (- inv 2) = -1 := by
      have : (2 : Q) * inv 2 + (2 : Q) * (- inv 2) = 0 := by
        rw [← left_distrib, add_neg_cancel, mul_zero]
      rw [mul_inv_cancel (Ne.symm h2.2)] at this
      have := congrArg (fun x => -1 + x) this
      rw [← add_assoc, add_comm (-1 : Q) 1, add_neg_cancel, zero_add, add_zero] at this
      exact this
    rw [hneg] at hmul
    have := add_le_add_left hmul 1
    rw [add_neg_cancel, add_zero] at this
    exact lt_iff_not_le.mp zero_lt_one this
  exact mul_pos h hi

theorem half_add_half (ε : Q) : ε / 2 + ε / 2 = ε := by
  have h2 : (2 : Q) ≠ 0 := Ne.symm (ofNat_pos (by decide)).2
  calc ε / 2 + ε / 2 = ε * inv 2 + ε * inv 2 := rfl
    _ = ε * (inv 2 + inv 2) := by rw [← left_distrib]
    _ = ε * ((1 + 1) * inv 2) := by rw [right_distrib, one_mul]
    _ = ε * (2 * inv 2) := by
        have h11 : (1 : Q) + 1 = 2 := by
          apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.ofInt; decide
        rw [h11]
    _ = ε * 1 := by rw [mul_inv_cancel h2]
    _ = ε := mul_one ε

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl
theorem div_eq_mul_inv (a b : Q) : a / b = a * inv b := rfl

theorem neg_add_cancel (a : Q) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a

theorem neg_neg (a : Q) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + ((-a) + a) := by rw [neg_add_cancel]
    _ = (-(-a) + (-a)) + a := by rw [← add_assoc]
    _ = 0 + a := by rw [neg_add_cancel]
    _ = a := zero_add a

theorem neg_add (a b : Q) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    calc (a + b) + ((-a) + (-b)) = a + (b + ((-a) + (-b))) := add_assoc _ _ _
      _ = a + ((b + (-b)) + (-a)) := by rw [add_comm (-a) (-b), ← add_assoc b (-b) (-a)]
      _ = a + (0 + (-a)) := by rw [add_neg_cancel]
      _ = a + (-a) := by rw [zero_add]
      _ = 0 := add_neg_cancel a
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [h]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := by rw [← add_assoc]
    _ = 0 + ((-a) + (-b)) := by rw [neg_add_cancel]
    _ = (-a) + (-b) := zero_add _

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by rw [← left_distrib, add_neg_cancel, mul_zero]
  calc a * (-b) = 0 + a * (-b) := (zero_add _).symm
    _ = (-(a * b) + a * b) + a * (-b) := by rw [neg_add_cancel]
    _ = -(a * b) + (a * b + a * (-b)) := add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by rw [mul_comm, mul_neg, mul_comm]

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  refine ⟨add_le_add_left h.1 c, fun heq => h.2 ?_⟩
  calc a = (-c) + (c + a) := by rw [← add_assoc, neg_add_cancel, zero_add]
    _ = (-c) + (c + b) := by rw [heq]
    _ = b := by rw [← add_assoc, neg_add_cancel, zero_add]

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have h3 : a + c < b + c := by rw [add_comm a c, add_comm b c]; exact add_lt_add_left h1 c
  exact lt_trans h3 (add_lt_add_left h2 b)

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have := add_le_add_left h ((-a) + (-b))
  have hl : (-a) + (-b) + a = -b := by
    rw [add_comm (-a) (-b), add_assoc, neg_add_cancel, add_zero]
  have hr : (-a) + (-b) + b = -a := by
    rw [add_assoc, neg_add_cancel, add_zero]
  rw [hl, hr] at this; exact this

theorem le_abs_self (a : Q) : a ≤ abs a := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]; exact le_refl a
  · exact le_trans h (abs_nonneg a)

theorem neg_le_abs_self (a : Q) : -a ≤ abs a := by
  rw [← abs_neg a]; exact le_abs_self (-a)

theorem abs_le {a b : Q} : abs a ≤ b ↔ (-b ≤ a ∧ a ≤ b) := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self a) h)
    rwa [neg_neg] at this
  · intro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha
    · rwa [abs_of_nonneg ha]
    · have hna : 0 ≤ -a := by
        have := neg_le_neg ha
        have h0 : -(0 : Q) = 0 := by
          apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.neg PreQ.ofInt; decide
        rwa [h0] at this
      rw [← abs_neg a, abs_of_nonneg hna]
      have := neg_le_neg h1
      rwa [neg_neg] at this

theorem abs_sub_le (a b c : Q) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    simp only [sub_eq_add_neg]
    calc a + (-c) = a + (0 + (-c)) := by rw [zero_add]
      _ = a + (((-b) + b) + (-c)) := by rw [neg_add_cancel]
      _ = a + ((-b) + (b + (-c))) := by rw [add_assoc]
      _ = (a + (-b)) + (b + (-c)) := by rw [← add_assoc]
  rw [h]; exact abs_add_le _ _

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl 0)

theorem abs_eq_zero {a : Q} : abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := le_abs_self a; rw [h] at h1
    have h2 := neg_le_abs_self a; rw [h] at h2
    have h3 : 0 ≤ a := by
      have := neg_le_neg h2
      have h0 : -(0 : Q) = 0 := by
        apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.neg PreQ.ofInt; decide
      rwa [neg_neg, h0] at this
    exact le_antisymm h1 h3
  · intro h; rw [h, abs_zero]

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hba : 0 ≤ b - a := by
    have := add_le_add_right h (-a)
    rwa [add_neg_cancel] at this
  have hmul := mul_nonneg hc hba
  have hdist : c * (b - a) = c * b - c * a := by
    simp only [sub_eq_add_neg]; rw [left_distrib, mul_neg]
  rw [hdist] at hmul
  have := add_le_add_right hmul (c * a)
  rw [zero_add] at this
  have hcancel : c * b - c * a + c * a = c * b := by
    simp only [sub_eq_add_neg]; rw [add_assoc, neg_add_cancel, add_zero]
  rwa [hcancel] at this

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  rw [lt_iff_not_le]; intro hle
  have h0 : -(0 : Q) = 0 := by
    apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.neg PreQ.ofInt; decide
  have h1 : 0 ≤ -(inv a) := by
    have := neg_le_neg hle; rwa [h0] at this
  have hmul := mul_nonneg ha.1 h1
  rw [mul_neg, mul_inv_cancel (Ne.symm ha.2)] at hmul
  have := add_le_add_left hmul 1
  rw [add_zero, add_neg_cancel] at this
  exact lt_iff_not_le.mp zero_lt_one this

theorem mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  refine ⟨mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => h.2 ?_⟩
  calc a = inv c * (c * a) := by rw [← mul_assoc, mul_comm (inv c) c, mul_inv_cancel (Ne.symm hc.2), one_mul]
    _ = inv c * (c * b) := by rw [heq]
    _ = b := by rw [← mul_assoc, mul_comm (inv c) c, mul_inv_cancel (Ne.symm hc.2), one_mul]

theorem mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

theorem sub_pos {a b : Q} : 0 < b - a ↔ a < b := by
  constructor
  · intro h
    have := add_lt_add_left h a
    rw [add_zero] at this
    have heq : a + (b - a) = b := by
      simp only [sub_eq_add_neg]; rw [add_comm b (-a), ← add_assoc, add_neg_cancel, zero_add]
    rwa [heq] at this
  · intro h
    have := add_lt_add_left h (-a)
    rw [neg_add_cancel] at this
    have heq : (-a) + b = b - a := by simp only [sub_eq_add_neg]; rw [add_comm]
    rwa [heq] at this


end Q

/-! ## Section 3: Cauchy Reals `R` -/

def IsCauchyQ (f : Nat → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (f m - f n) < ε

structure CauSeq where
  seq : Nat → Q
  cauchy : IsCauchyQ seq

namespace CauSeq

def eqv (f g : CauSeq) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (f.seq n - g.seq n) < ε

theorem eqv_refl (f : CauSeq) : eqv f f := fun ε hε =>
  ⟨0, fun n _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩

theorem eqv_symm {f g : CauSeq} (h : eqv f g) : eqv g f := fun ε hε => by
  rcases h ε hε with ⟨N, hN⟩
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem eqv_trans {f g h : CauSeq} (h1 : eqv f g) (h2 : eqv g h) : eqv f h := fun ε hε => by
  have hε2 : 0 < ε / 2 := Q.half_pos hε
  rcases h1 (ε / 2) hε2 with ⟨N1, hN1⟩
  rcases h2 (ε / 2) hε2 with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left N1 N2) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right N1 N2) hn
  have htri := Q.abs_sub_le (f.seq n) (g.seq n) (h.seq n)
  have hsum := Q.add_lt_add (hN1 n hn1) (hN2 n hn2)
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt htri hsum

instance setoid : Setoid CauSeq where
  r := eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

def const (q : Q) : CauSeq :=
  ⟨fun _ => q, fun ε hε => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩⟩

def add (f g : CauSeq) : CauSeq :=
  ⟨fun n => f.seq n + g.seq n, fun ε hε => by
    have hε2 := Q.half_pos hε
    rcases f.cauchy (ε / 2) hε2 with ⟨N1, hN1⟩
    rcases g.cauchy (ε / 2) hε2 with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have heq : (f.seq m + g.seq m) - (f.seq n + g.seq n) = (f.seq m - f.seq n) + (g.seq m - g.seq n) := by
      simp only [Q.sub_eq_add_neg]; rw [Q.neg_add]
      calc (f.seq m + g.seq m) + ((-f.seq n) + (-g.seq n))
          = f.seq m + (g.seq m + ((-f.seq n) + (-g.seq n))) := Q.add_assoc _ _ _
        _ = f.seq m + (((-f.seq n) + g.seq m) + (-g.seq n)) := by rw [← Q.add_assoc (g.seq m), Q.add_comm (g.seq m) (-f.seq n)]
        _ = f.seq m + ((-f.seq n) + (g.seq m + (-g.seq n))) := by rw [Q.add_assoc]
        _ = (f.seq m + (-f.seq n)) + (g.seq m + (-g.seq n)) := (Q.add_assoc _ _ _).symm
    rw [heq]
    have hsum := Q.add_lt_add (hN1 m n hm1 hn1) (hN2 m n hm2 hn2)
    rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum⟩

def neg (f : CauSeq) : CauSeq :=
  ⟨fun n => -f.seq n, fun ε hε => by
    rcases f.cauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : (-f.seq m) - (-f.seq n) = -(f.seq m - f.seq n) := by
      simp only [Q.sub_eq_add_neg]; rw [Q.neg_add, Q.neg_neg]
    rw [heq, Q.abs_neg]
    exact hN m n hm hn⟩

theorem bounded (f : CauSeq) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs (f.seq n) ≤ B := by
  rcases f.cauchy 1 Q.zero_lt_one with ⟨N, hN⟩
  have hfin : ∀ k : Nat, ∃ M : Q, 0 < M ∧ ∀ n : Nat, n ≤ k → Q.abs (f.seq n) ≤ M := by
    intro k
    induction k with
    | zero =>
      refine ⟨Q.abs (f.seq 0) + 1, Q.lt_of_le_of_lt (Q.abs_nonneg _) (by
        have := Q.add_lt_add_left Q.zero_lt_one (Q.abs (f.seq 0))
        rwa [Q.add_zero] at this), fun n hn => ?_⟩
      have h0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst h0
      have := Q.add_le_add_left Q.zero_lt_one.1 (Q.abs (f.seq 0))
      rwa [Q.add_zero] at this
    | succ k ih =>
      rcases ih with ⟨M, hMpos, hM⟩
      refine ⟨M + Q.abs (f.seq (k + 1)), Q.lt_of_lt_of_le hMpos (by
        have := Q.add_le_add_left (Q.abs_nonneg (f.seq (k + 1))) M
        rwa [Q.add_zero] at this), fun n hn => ?_⟩
      by_cases hnk : n ≤ k
      · exact Q.le_trans (hM n hnk) (by
          have := Q.add_le_add_left (Q.abs_nonneg (f.seq (k + 1))) M
          rwa [Q.add_zero] at this)
      · have heq : n = k + 1 := by omega
        subst heq
        have := Q.add_le_add_right hMpos.1 (Q.abs (f.seq (k + 1)))
        rwa [Q.zero_add] at this
  rcases hfin N with ⟨M, hMpos, hM⟩
  refine ⟨M + 1, Q.lt_trans hMpos (by
    have := Q.add_lt_add_left Q.zero_lt_one M; rwa [Q.add_zero] at this), fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q.le_trans (hM n hn) (by
      have := Q.add_le_add_left Q.zero_lt_one.1 M; rwa [Q.add_zero] at this)
  · have hge : N ≤ n := by omega
    have h1 := Q.abs_sub_le (f.seq n) (f.seq N) 0
    have hs1 : f.seq n - 0 = f.seq n := by
      simp only [Q.sub_eq_add_neg]
      have h0 : -(0 : Q) = 0 := by
        apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.neg PreQ.ofInt; decide
      rw [h0, Q.add_zero]
    have hs2 : f.seq N - 0 = f.seq N := by
      simp only [Q.sub_eq_add_neg]
      have h0 : -(0 : Q) = 0 := by
        apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.neg PreQ.ofInt; decide
      rw [h0, Q.add_zero]
    rw [hs1, hs2] at h1
    exact Q.le_trans h1 (by rw [Q.add_comm M 1]; exact Q.add_le_add (hN n N hge (Nat.le_refl N)).1 (hM N (Nat.le_refl N)))

def mul (f g : CauSeq) : CauSeq :=
  ⟨fun n => f.seq n * g.seq n, fun ε hε => by
    rcases bounded f with ⟨Bf, hBfpos, hBf⟩
    rcases bounded g with ⟨Bg, hBgpos, hBg⟩
    have hε2 := Q.half_pos hε
    have hεf := Q.div_pos hε2 hBgpos
    have hεg := Q.div_pos hε2 hBfpos
    rcases f.cauchy (ε / 2 / Bg) hεf with ⟨N1, hN1⟩
    rcases g.cauchy (ε / 2 / Bf) hεg with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hsplit : f.seq m * g.seq m - f.seq n * g.seq n =
        (f.seq m - f.seq n) * g.seq m + f.seq n * (g.seq m - g.seq n) := by
      simp only [Q.sub_eq_add_neg]
      rw [Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg]
      calc f.seq m * g.seq m + -(f.seq n * g.seq n)
          = f.seq m * g.seq m + (0 + -(f.seq n * g.seq n)) := by rw [Q.zero_add]
        _ = f.seq m * g.seq m + ((-(f.seq n * g.seq m) + f.seq n * g.seq m) + -(f.seq n * g.seq n)) := by
            rw [Q.neg_add_cancel]
        _ = (f.seq m * g.seq m + -(f.seq n * g.seq m)) + (f.seq n * g.seq m + -(f.seq n * g.seq n)) := by
            rw [Q.add_assoc, ← Q.add_assoc (f.seq m * g.seq m)]
    rw [hsplit]
    have ht1 : Q.abs ((f.seq m - f.seq n) * g.seq m) < ε / 2 := by
      rw [Q.abs_mul]
      have h1 := Q.mul_le_mul_of_nonneg_left (hBg m) (Q.abs_nonneg (f.seq m - f.seq n))
      have h2 := Q.mul_lt_mul_of_pos_right (hN1 m n hm1 hn1) hBgpos
      have h3 : (ε / 2 / Bg) * Bg = ε / 2 := by
        simp only [Q.div_eq_mul_inv]; rw [Q.mul_assoc, Q.mul_comm (Q.inv Bg) Bg, Q.mul_inv_cancel (Ne.symm hBgpos.2), Q.mul_one]
      rw [h3] at h2
      exact Q.lt_of_le_of_lt h1 h2
    have ht2 : Q.abs (f.seq n * (g.seq m - g.seq n)) < ε / 2 := by
      rw [Q.abs_mul]
      have h1 := Q.mul_le_mul_of_nonneg_right (hBf n) (Q.abs_nonneg (g.seq m - g.seq n))
      have h2 := Q.mul_lt_mul_of_pos_left (hN2 m n hm2 hn2) hBfpos
      have h3 : Bf * (ε / 2 / Bf) = ε / 2 := by
        simp only [Q.div_eq_mul_inv]; rw [Q.mul_comm Bf, Q.mul_assoc, Q.mul_comm (Q.inv Bf) Bf, Q.mul_inv_cancel (Ne.symm hBfpos.2), Q.mul_one]
      rw [h3] at h2
      exact Q.lt_of_le_of_lt h1 h2
    have hsum := Q.add_lt_add ht1 ht2
    rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum⟩

theorem add_congr {f1 f2 g1 g2 : CauSeq} (hf : eqv f1 f2) (hg : eqv g1 g2) :
    eqv (add f1 g1) (add f2 g2) := fun ε hε => by
  have hε2 := Q.half_pos hε
  rcases hf (ε / 2) hε2 with ⟨N1, hN1⟩
  rcases hg (ε / 2) hε2 with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  change Q.abs ((f1.seq n + g1.seq n) - (f2.seq n + g2.seq n)) < ε
  have heq : (f1.seq n + g1.seq n) - (f2.seq n + g2.seq n) = (f1.seq n - f2.seq n) + (g1.seq n - g2.seq n) := by
    simp only [Q.sub_eq_add_neg]; rw [Q.neg_add]
    calc (f1.seq n + g1.seq n) + ((-f2.seq n) + (-g2.seq n))
        = f1.seq n + (g1.seq n + ((-f2.seq n) + (-g2.seq n))) := Q.add_assoc _ _ _
      _ = f1.seq n + (((-f2.seq n) + g1.seq n) + (-g2.seq n)) := by rw [← Q.add_assoc (g1.seq n), Q.add_comm (g1.seq n) (-f2.seq n)]
      _ = f1.seq n + ((-f2.seq n) + (g1.seq n + (-g2.seq n))) := by rw [Q.add_assoc]
      _ = (f1.seq n + (-f2.seq n)) + (g1.seq n + (-g2.seq n)) := (Q.add_assoc _ _ _).symm
  rw [heq]
  have hsum := Q.add_lt_add (hN1 n hn1) (hN2 n hn2)
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum

theorem neg_congr {f g : CauSeq} (h : eqv f g) : eqv (neg f) (neg g) := fun ε hε => by
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs ((-f.seq n) - (-g.seq n)) < ε
  have heq : (-f.seq n) - (-g.seq n) = -(f.seq n - g.seq n) := by
    simp only [Q.sub_eq_add_neg]; rw [Q.neg_add, Q.neg_neg]
  rw [heq, Q.abs_neg]
  exact hN n hn

theorem mul_congr {f1 f2 g1 g2 : CauSeq} (hf : eqv f1 f2) (hg : eqv g1 g2) :
    eqv (mul f1 g1) (mul f2 g2) := fun ε hε => by
  rcases bounded g1 with ⟨Bg1, hBg1pos, hBg1⟩
  rcases bounded f2 with ⟨Bf2, hBf2pos, hBf2⟩
  have hε2 := Q.half_pos hε
  rcases hf (ε / 2 / Bg1) (Q.div_pos hε2 hBg1pos) with ⟨N1, hN1⟩
  rcases hg (ε / 2 / Bf2) (Q.div_pos hε2 hBf2pos) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  change Q.abs (f1.seq n * g1.seq n - f2.seq n * g2.seq n) < ε
  have hsplit : f1.seq n * g1.seq n - f2.seq n * g2.seq n =
      (f1.seq n - f2.seq n) * g1.seq n + f2.seq n * (g1.seq n - g2.seq n) := by
    simp only [Q.sub_eq_add_neg]
    rw [Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg]
    calc f1.seq n * g1.seq n + -(f2.seq n * g2.seq n)
        = f1.seq n * g1.seq n + (0 + -(f2.seq n * g2.seq n)) := by rw [Q.zero_add]
      _ = f1.seq n * g1.seq n + ((-(f2.seq n * g1.seq n) + f2.seq n * g1.seq n) + -(f2.seq n * g2.seq n)) := by
          rw [Q.neg_add_cancel]
      _ = (f1.seq n * g1.seq n + -(f2.seq n * g1.seq n)) + (f2.seq n * g1.seq n + -(f2.seq n * g2.seq n)) := by
          rw [Q.add_assoc, ← Q.add_assoc (f1.seq n * g1.seq n)]
  rw [hsplit]
  have ht1 : Q.abs ((f1.seq n - f2.seq n) * g1.seq n) < ε / 2 := by
    rw [Q.abs_mul]
    have h1 := Q.mul_le_mul_of_nonneg_left (hBg1 n) (Q.abs_nonneg (f1.seq n - f2.seq n))
    have h2 := Q.mul_lt_mul_of_pos_right (hN1 n hn1) hBg1pos
    have h3 : (ε / 2 / Bg1) * Bg1 = ε / 2 := by
      simp only [Q.div_eq_mul_inv]; rw [Q.mul_assoc, Q.mul_comm (Q.inv Bg1) Bg1, Q.mul_inv_cancel (Ne.symm hBg1pos.2), Q.mul_one]
    rw [h3] at h2
    exact Q.lt_of_le_of_lt h1 h2
  have ht2 : Q.abs (f2.seq n * (g1.seq n - g2.seq n)) < ε / 2 := by
    rw [Q.abs_mul]
    have h1 := Q.mul_le_mul_of_nonneg_right (hBf2 n) (Q.abs_nonneg (g1.seq n - g2.seq n))
    have h2 := Q.mul_lt_mul_of_pos_left (hN2 n hn2) hBf2pos
    have h3 : Bf2 * (ε / 2 / Bf2) = ε / 2 := by
      simp only [Q.div_eq_mul_inv]; rw [Q.mul_comm Bf2, Q.mul_assoc, Q.mul_comm (Q.inv Bf2) Bf2, Q.mul_inv_cancel (Ne.symm hBf2pos.2), Q.mul_one]
    rw [h3] at h2
    exact Q.lt_of_le_of_lt h1 h2
  have hsum := Q.add_lt_add ht1 ht2
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum

def pos (f : CauSeq) : Prop :=
  ∃ ε : Q, 0 < ε ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → ε ≤ f.seq n

theorem pos_congr {f g : CauSeq} (h : eqv f g) : pos f ↔ pos g := by
  have helper : ∀ x y : CauSeq, eqv x y → pos x → pos y := by
    intro x y hxy ⟨ε, hε, N1, hN1⟩
    have hε2 := Q.half_pos hε
    rcases hxy (ε / 2) hε2 with ⟨N2, hN2⟩
    refine ⟨ε / 2, hε2, Nat.max N1 N2, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hdiff := (Q.abs_le.mp (hN2 n hn2).1).2
    have hle1 := hN1 n hn1
    -- x n - y n ≤ ε / 2 and ε ≤ x n ⇒ ε / 2 ≤ y n
    have hstep : ε / 2 + (x.seq n - y.seq n) ≤ x.seq n := by
      have := Q.add_le_add_left hdiff (ε / 2)
      rw [Q.half_add_half] at this
      exact Q.le_trans this hle1
    have hstep2 := Q.add_le_add_right hstep (y.seq n - x.seq n)
    have hl : ε / 2 + (x.seq n - y.seq n) + (y.seq n - x.seq n) = ε / 2 := by
      simp only [Q.sub_eq_add_neg]
      rw [Q.add_assoc (ε / 2)]
      have h0 : (x.seq n + (-y.seq n)) + (y.seq n + (-x.seq n)) = 0 := by
        calc (x.seq n + (-y.seq n)) + (y.seq n + (-x.seq n))
            = x.seq n + (((-y.seq n) + y.seq n) + (-x.seq n)) := by rw [Q.add_assoc, ← Q.add_assoc (-y.seq n)]
          _ = x.seq n + (0 + (-x.seq n)) := by rw [Q.neg_add_cancel]
          _ = x.seq n + (-x.seq n) := by rw [Q.zero_add]
          _ = 0 := Q.add_neg_cancel _
      rw [h0, Q.add_zero]
    have hr : x.seq n + (y.seq n - x.seq n) = y.seq n := by
      simp only [Q.sub_eq_add_neg]; rw [Q.add_comm (y.seq n) (-x.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    rw [hl, hr] at hstep2
    exact hstep2
  exact ⟨helper f g h, helper g f (eqv_symm h)⟩

def lt (f g : CauSeq) : Prop := pos (add g (neg f))
def le (f g : CauSeq) : Prop := ¬ lt g f

theorem lt_congr {f1 f2 g1 g2 : CauSeq} (hf : eqv f1 f2) (hg : eqv g1 g2) :
    lt f1 g1 ↔ lt f2 g2 :=
  pos_congr (add_congr hg (neg_congr hf))

theorem le_congr {f1 f2 g1 g2 : CauSeq} (hf : eqv f1 f2) (hg : eqv g1 g2) :
    le f1 g1 ↔ le f2 g2 := by
  unfold le; rw [lt_congr hg hf]

end CauSeq

abbrev R : Type := Quotient CauSeq.setoid

namespace R

def mk (f : CauSeq) : R := Quotient.mk CauSeq.setoid f
def ofQ (q : Q) : R := mk (CauSeq.const q)
def ofInt (n : Int) : R := ofQ (Q.ofInt n)
def ofNat (n : Nat) : R := ofQ (Q.ofNat n)
def zero : R := ofQ 0
def one : R := ofQ 1

def add : R → R → R :=
  Quotient.lift₂ (fun f g => mk (CauSeq.add f g))
    (fun _ _ _ _ hf hg => Quotient.sound (CauSeq.add_congr hf hg))

def neg : R → R :=
  Quotient.lift (fun f => mk (CauSeq.neg f))
    (fun _ _ h => Quotient.sound (CauSeq.neg_congr h))

def sub (a b : R) : R := add a (neg b)

def mul : R → R → R :=
  Quotient.lift₂ (fun f g => mk (CauSeq.mul f g))
    (fun _ _ _ _ hf hg => Quotient.sound (CauSeq.mul_congr hf hg))

def lt : R → R → Prop :=
  Quotient.lift₂ CauSeq.lt (fun _ _ _ _ hf hg => propext (CauSeq.lt_congr hf hg))

def le : R → R → Prop :=
  Quotient.lift₂ CauSeq.le (fun _ _ _ _ hf hg => propext (CauSeq.le_congr hf hg))

instance : Zero R := ⟨zero⟩
instance : One R := ⟨one⟩
instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨sub⟩
instance : Mul R := ⟨mul⟩
instance : LE R := ⟨le⟩
instance : LT R := ⟨lt⟩
instance (n : Nat) : OfNat R n := ⟨ofNat n⟩

theorem mk_eq {f g : CauSeq} : mk f = mk g ↔ CauSeq.eqv f g :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem add_comm (a b : R) : a + b = b + a := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((f.seq n + g.seq n) - (g.seq n + f.seq n)) < ε
  rw [Q.add_comm (f.seq n) (g.seq n), Q.sub_self, Q.abs_zero]; exact hε

theorem add_assoc (a b c : R) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (((f.seq n + g.seq n) + h.seq n) - (f.seq n + (g.seq n + h.seq n))) < ε
  rw [Q.add_assoc, Q.sub_self, Q.abs_zero]; exact hε

theorem zero_add (a : R) : 0 + a = a := by
  induction a using Quotient.ind with | _ f =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((0 + f.seq n) - f.seq n) < ε
  rw [Q.zero_add, Q.sub_self, Q.abs_zero]; exact hε

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ f =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((f.seq n + (-f.seq n)) - 0) < ε
  rw [Q.add_neg_cancel, Q.sub_self, Q.abs_zero]; exact hε

theorem neg_add_cancel (a : R) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]
theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem sub_self (a : R) : a - a = 0 := add_neg_cancel a

theorem mul_comm (a b : R) : a * b = b * a := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((f.seq n * g.seq n) - (g.seq n * f.seq n)) < ε
  rw [Q.mul_comm, Q.sub_self, Q.abs_zero]; exact hε

theorem mul_assoc (a b c : R) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (((f.seq n * g.seq n) * h.seq n) - (f.seq n * (g.seq n * h.seq n))) < ε
  rw [Q.mul_assoc, Q.sub_self, Q.abs_zero]; exact hε

theorem one_mul (a : R) : 1 * a = a := by
  induction a using Quotient.ind with | _ f =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((1 * f.seq n) - f.seq n) < ε
  rw [Q.one_mul, Q.sub_self, Q.abs_zero]; exact hε

theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : R) : 0 * a = 0 := by
  induction a using Quotient.ind with | _ f =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((0 * f.seq n) - 0) < ε
  rw [Q.zero_mul, Q.sub_self, Q.abs_zero]; exact hε

theorem mul_zero (a : R) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((f.seq n * (g.seq n + h.seq n)) - (f.seq n * g.seq n + f.seq n * h.seq n)) < ε
  rw [Q.left_distrib, Q.sub_self, Q.abs_zero]; exact hε

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_neg (a : R) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + ((-a) + a) := by rw [neg_add_cancel]
    _ = (-(-a) + (-a)) + a := by rw [← add_assoc]
    _ = 0 + a := by rw [neg_add_cancel]
    _ = a := zero_add a

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    calc (a + b) + ((-a) + (-b)) = a + (b + ((-a) + (-b))) := add_assoc _ _ _
      _ = a + ((b + (-b)) + (-a)) := by rw [add_comm (-a) (-b), ← add_assoc b (-b) (-a)]
      _ = a + (0 + (-a)) := by rw [add_neg_cancel]
      _ = a + (-a) := by rw [zero_add]
      _ = 0 := add_neg_cancel a
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [h]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := by rw [← add_assoc]
    _ = 0 + ((-a) + (-b)) := by rw [neg_add_cancel]
    _ = (-a) + (-b) := zero_add _

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by rw [← left_distrib, add_neg_cancel, mul_zero]
  calc a * (-b) = 0 + a * (-b) := (zero_add _).symm
    _ = (-(a * b) + a * b) + a * (-b) := by rw [neg_add_cancel]
    _ = -(a * b) + (a * b + a * (-b)) := add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by rw [mul_comm, mul_neg, mul_comm]

theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q := by
  apply Quotient.sound; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((p + q) - (p + q)) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε

theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q := by
  apply Quotient.sound; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((p * q) - (p * q)) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε

theorem ofQ_neg (p : Q) : ofQ (-p) = -ofQ p := by
  apply Quotient.sound; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((-p) - (-p)) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε

theorem lt_irrefl (a : R) : ¬ (a < a) := by
  induction a using Quotient.ind with | _ f =>
  intro ⟨ε, hε, N, hN⟩
  have h1 := hN N (Nat.le_refl N)
  change ε ≤ f.seq N + (-f.seq N) at h1
  rw [Q.add_neg_cancel] at h1
  exact Q.lt_iff_not_le.mp hε h1

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  rcases h1 with ⟨ε1, hε1, N1, hN1⟩
  rcases h2 with ⟨ε2, hε2, N2, hN2⟩
  refine ⟨ε1 + ε2, Q.lt_trans hε1 (by
    have := Q.add_lt_add_left hε2 ε1; rwa [Q.add_zero] at this),
    Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hsum := Q.add_le_add (hN1 n hn1) (hN2 n hn2)
  change ε1 + ε2 ≤ (g.seq n + (-f.seq n)) + (h.seq n + (-g.seq n)) at hsum
  have heq : (g.seq n + (-f.seq n)) + (h.seq n + (-g.seq n)) = h.seq n + (-f.seq n) := by
    calc (g.seq n + (-f.seq n)) + (h.seq n + (-g.seq n))
        = ((-f.seq n) + g.seq n) + ((-g.seq n) + h.seq n) := by rw [Q.add_comm (g.seq n), Q.add_comm (h.seq n)]
      _ = (-f.seq n) + ((g.seq n + (-g.seq n)) + h.seq n) := by rw [Q.add_assoc, ← Q.add_assoc (g.seq n)]
      _ = (-f.seq n) + (0 + h.seq n) := by rw [Q.add_neg_cancel]
      _ = h.seq n + (-f.seq n) := by rw [Q.zero_add, Q.add_comm]
  rw [heq] at hsum; exact hsum

theorem lt_trichotomy (a b : R) : a < b ∨ a = b ∨ b < a := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  by_cases heq : CauSeq.eqv f g
  · exact Or.inr (Or.inl (Quotient.sound heq))
  · -- Not equivalent: there exists ε > 0 such that ∀ N, ∃ n ≥ N, |f n - g n| ≥ ε
    have hnot : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ε ≤ Q.abs (f.seq n - g.seq n) := by
      exact Classical.byContradiction fun h => heq fun ε hε =>
        Classical.byContradiction fun h2 => h ⟨ε, hε, fun N =>
          Classical.byContradiction fun h3 => h2 ⟨N, fun n hn =>
            Q.lt_iff_not_le.mpr fun hge => h3 ⟨n, hn, hge⟩⟩⟩
    rcases hnot with ⟨ε, hε, hinf⟩
    have hε4 : 0 < ε / 2 / 2 := Q.half_pos (Q.half_pos hε)
    rcases f.cauchy (ε / 2 / 2) hε4 with ⟨Nf, hNf⟩
    rcases g.cauchy (ε / 2 / 2) hε4 with ⟨Ng, hNg⟩
    rcases hinf (Nat.max Nf Ng) with ⟨n0, hn0, hbig⟩
    have hn0f : Nf ≤ n0 := Nat.le_trans (Nat.le_max_left _ _) hn0
    have hn0g : Ng ≤ n0 := Nat.le_trans (Nat.le_max_right _ _) hn0
    rcases Q.le_total 0 (f.seq n0 - g.seq n0) with hpos | hneg
    · -- f n0 - g n0 ≥ ε ⇒ b < a
      rw [Q.abs_of_nonneg hpos] at hbig
      right; right
      refine ⟨ε / 2, Q.half_pos hε, Nat.max Nf Ng, fun n hn => ?_⟩
      have hnf : Nf ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hng : Ng ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      have hf1 := (Q.abs_le.mp (hNf n n0 hnf hn0f).1).1
      have hg1 := (Q.abs_le.mp (hNg n0 n hn0g hng).1).1
      -- -(ε/4) ≤ f n - f n0 and -(ε/4) ≤ g n0 - g n
      have hsum := Q.add_le_add (Q.add_le_add hf1 hg1) hbig
      have hl : (-(ε / 2 / 2) + -(ε / 2 / 2)) + ε = ε / 2 := by
        rw [← Q.neg_add, Q.half_add_half]
        calc -(ε / 2) + ε = -(ε / 2) + (ε / 2 + ε / 2) := by rw [Q.half_add_half]
          _ = (-(ε / 2) + ε / 2) + ε / 2 := (Q.add_assoc _ _ _).symm
          _ = ε / 2 := by rw [Q.neg_add_cancel, Q.zero_add]
      have hr : ((f.seq n - f.seq n0) + (g.seq n0 - g.seq n)) + (f.seq n0 - g.seq n0) =
                f.seq n + (-g.seq n) := by
        simp only [Q.sub_eq_add_neg]
        calc ((f.seq n + (-f.seq n0)) + (g.seq n0 + (-g.seq n))) + (f.seq n0 + (-g.seq n0))
            = (f.seq n + (-f.seq n0)) + ((g.seq n0 + (-g.seq n)) + (f.seq n0 + (-g.seq n0))) := Q.add_assoc _ _ _
          _ = (f.seq n + (-f.seq n0)) + (((-g.seq n) + f.seq n0) + (g.seq n0 + (-g.seq n0))) := by
              congr 1
              calc (g.seq n0 + (-g.seq n)) + (f.seq n0 + (-g.seq n0))
                  = (-g.seq n) + (g.seq n0 + (f.seq n0 + (-g.seq n0))) := by rw [Q.add_comm (g.seq n0), Q.add_assoc]
                _ = (-g.seq n) + (f.seq n0 + (g.seq n0 + (-g.seq n0))) := by rw [← Q.add_assoc (g.seq n0), Q.add_comm (g.seq n0) (f.seq n0), Q.add_assoc (f.seq n0)]
                _ = ((-g.seq n) + f.seq n0) + (g.seq n0 + (-g.seq n0)) := (Q.add_assoc _ _ _).symm
          _ = (f.seq n + (-f.seq n0)) + ((-g.seq n) + f.seq n0) := by rw [Q.add_neg_cancel, Q.add_zero]
          _ = f.seq n + (((-f.seq n0) + f.seq n0) + (-g.seq n)) := by
              rw [Q.add_comm (-g.seq n) (f.seq n0), Q.add_assoc, ← Q.add_assoc (-f.seq n0)]
          _ = f.seq n + (-g.seq n) := by rw [Q.neg_add_cancel, Q.zero_add]
      rw [hl, hr] at hsum; exact hsum
    · -- g n0 - f n0 ≥ ε ⇒ a < b
      have hpos' : 0 ≤ g.seq n0 - f.seq n0 := by
        have h0 : -(0 : Q) = 0 := by
          apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.neg PreQ.ofInt; decide
        have := Q.neg_le_neg hneg
        rw [h0] at this
        have heq' : -(f.seq n0 - g.seq n0) = g.seq n0 - f.seq n0 := by
          simp only [Q.sub_eq_add_neg]; rw [Q.neg_add, Q.neg_neg, Q.add_comm]
        rwa [heq'] at this
      rw [Q.abs_sub_comm, Q.abs_of_nonneg hpos'] at hbig
      left
      refine ⟨ε / 2, Q.half_pos hε, Nat.max Nf Ng, fun n hn => ?_⟩
      have hnf : Nf ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hng : Ng ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      have hg1 := (Q.abs_le.mp (hNg n n0 hng hn0g).1).1
      have hf1 := (Q.abs_le.mp (hNf n0 n hn0f hnf).1).1
      have hsum := Q.add_le_add (Q.add_le_add hg1 hf1) hbig
      have hl : (-(ε / 2 / 2) + -(ε / 2 / 2)) + ε = ε / 2 := by
        rw [← Q.neg_add, Q.half_add_half]
        calc -(ε / 2) + ε = -(ε / 2) + (ε / 2 + ε / 2) := by rw [Q.half_add_half]
          _ = (-(ε / 2) + ε / 2) + ε / 2 := (Q.add_assoc _ _ _).symm
          _ = ε / 2 := by rw [Q.neg_add_cancel, Q.zero_add]
      have hr : ((g.seq n - g.seq n0) + (f.seq n0 - f.seq n)) + (g.seq n0 - f.seq n0) =
                g.seq n + (-f.seq n) := by
        simp only [Q.sub_eq_add_neg]
        calc ((g.seq n + (-g.seq n0)) + (f.seq n0 + (-f.seq n))) + (g.seq n0 + (-f.seq n0))
            = (g.seq n + (-g.seq n0)) + ((f.seq n0 + (-f.seq n)) + (g.seq n0 + (-f.seq n0))) := Q.add_assoc _ _ _
          _ = (g.seq n + (-g.seq n0)) + (((-f.seq n) + g.seq n0) + (f.seq n0 + (-f.seq n0))) := by
              congr 1
              calc (f.seq n0 + (-f.seq n)) + (g.seq n0 + (-f.seq n0))
                  = (-f.seq n) + (f.seq n0 + (g.seq n0 + (-f.seq n0))) := by rw [Q.add_comm (f.seq n0), Q.add_assoc]
                _ = (-f.seq n) + (g.seq n0 + (f.seq n0 + (-f.seq n0))) := by rw [← Q.add_assoc (f.seq n0), Q.add_comm (f.seq n0) (g.seq n0), Q.add_assoc (g.seq n0)]
                _ = ((-f.seq n) + g.seq n0) + (f.seq n0 + (-f.seq n0)) := (Q.add_assoc _ _ _).symm
          _ = (g.seq n + (-g.seq n0)) + ((-f.seq n) + g.seq n0) := by rw [Q.add_neg_cancel, Q.add_zero]
          _ = g.seq n + (((-g.seq n0) + g.seq n0) + (-f.seq n)) := by
              rw [Q.add_comm (-f.seq n) (g.seq n0), Q.add_assoc, ← Q.add_assoc (-g.seq n0)]
          _ = g.seq n + (-f.seq n) := by rw [Q.neg_add_cancel, Q.zero_add]
      rw [hl, hr] at hsum; exact hsum

theorem le_iff_not_lt {a b : R} : a ≤ b ↔ ¬ (b < a) := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  rfl

theorem lt_iff_not_le {a b : R} : a < b ↔ ¬ (b ≤ a) := by
  rw [le_iff_not_lt]; exact ⟨fun h hn => hn h, Classical.byContradiction⟩

theorem le_refl (a : R) : a ≤ a := le_iff_not_lt.mpr (lt_irrefl a)

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b :=
  le_iff_not_lt.mpr (fun hba => lt_irrefl a (lt_trans h hba))

theorem le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rw [le_iff_not_lt]; intro hca
  rcases lt_trichotomy a b with hab | hab | hba
  · exact le_iff_not_lt.mp h2 (lt_trans hca hab)
  · subst hab; exact le_iff_not_lt.mp h2 hca
  · exact le_iff_not_lt.mp h1 hba

theorem le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hba
  · exact absurd hab (le_iff_not_lt.mp h2)
  · exact hab
  · exact absurd hba (le_iff_not_lt.mp h1)

theorem le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  rcases lt_trichotomy a b with hab | hab | hba
  · exact Or.inl (le_of_lt hab)
  · subst hab; exact Or.inl (le_refl a)
  · exact Or.inr (le_of_lt hba)

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  lt_iff_not_le.mpr (fun hca => lt_iff_not_le.mp h2 (le_trans hca h1))

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  lt_iff_not_le.mpr (fun hca => lt_iff_not_le.mp h1 (le_trans h2 hca))

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ k =>
  rcases h with ⟨ε, hε, N, hN⟩
  refine ⟨ε, hε, N, fun n hn => ?_⟩
  change ε ≤ (k.seq n + g.seq n) + (-(k.seq n + f.seq n))
  rw [Q.neg_add]
  have heq : (k.seq n + g.seq n) + ((-k.seq n) + (-f.seq n)) = g.seq n + (-f.seq n) := by
    calc (k.seq n + g.seq n) + ((-k.seq n) + (-f.seq n))
        = (g.seq n + k.seq n) + ((-k.seq n) + (-f.seq n)) := by rw [Q.add_comm (k.seq n)]
      _ = g.seq n + ((k.seq n + (-k.seq n)) + (-f.seq n)) := by rw [Q.add_assoc, ← Q.add_assoc (k.seq n)]
      _ = g.seq n + (-f.seq n) := by rw [Q.add_neg_cancel, Q.zero_add]
  rw [heq]; exact hN n hn

theorem add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  rw [le_iff_not_lt]; intro hlt
  have h1 := add_lt_add_left hlt (-c)
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact le_iff_not_lt.mp h h1

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have h3 : a + c < b + c := by rw [add_comm a c, add_comm b c]; exact add_lt_add_left h1 c
  exact lt_trans h3 (add_lt_add_left h2 b)

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  rcases ha with ⟨ε1, hε1, N1, hN1⟩
  rcases hb with ⟨ε2, hε2, N2, hN2⟩
  refine ⟨ε1 * ε2, Q.mul_pos hε1 hε2, Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have h1 := hN1 n hn1; change ε1 ≤ f.seq n + (-0) at h1
  have h2 := hN2 n hn2; change ε2 ≤ g.seq n + (-0) at h2
  have h0 : -(0 : Q) = 0 := by
    apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.neg PreQ.ofInt; decide
  rw [h0, Q.add_zero] at h1 h2
  change ε1 * ε2 ≤ f.seq n * g.seq n + (-0)
  rw [h0, Q.add_zero]
  exact Q.le_trans (Q.mul_le_mul_of_nonneg_left h2 hε1.1)
    (Q.mul_le_mul_of_nonneg_right h1 (Q.le_trans hε2.1 h2))

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases lt_trichotomy 0 a with ha' | ha' | ha'
  · rcases lt_trichotomy 0 b with hb' | hb' | hb'
    · exact le_of_lt (mul_pos ha' hb')
    · rw [← hb', mul_zero]; exact le_refl 0
    · exact absurd hb' (le_iff_not_lt.mp hb)
  · rw [← ha', zero_mul]; exact le_refl 0
  · exact absurd ha' (le_iff_not_lt.mp ha)

theorem zero_lt_one : (0 : R) < 1 := by
  refine ⟨1, Q.zero_lt_one, 0, fun _ _ => ?_⟩
  change (1 : Q) ≤ 1 + (-0)
  have h0 : -(0 : Q) = 0 := by
    apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.neg PreQ.ofInt; decide
  rw [h0, Q.add_zero]; exact Q.le_refl 1

theorem ofQ_lt_iff {p q : Q} : ofQ p < ofQ q ↔ p < q := by
  constructor
  · intro ⟨ε, hε, N, hN⟩
    have h1 := hN N (Nat.le_refl N)
    change ε ≤ q + (-p) at h1
    exact Q.sub_pos.mp (Q.lt_of_lt_of_le hε h1)
  · intro hpq
    refine ⟨q - p, Q.sub_pos.mpr hpq, 0, fun _ _ => ?_⟩
    exact Q.le_refl (q - p)

theorem ofQ_le_iff {p q : Q} : ofQ p ≤ ofQ q ↔ p ≤ q := by
  rw [le_iff_not_lt, ofQ_lt_iff, Q.lt_iff_not_le]
  exact ⟨Classical.byContradiction, fun h hn => hn h⟩

theorem archimedean (x : R) : ∃ n : Nat, x < ofNat n := by
  induction x using Quotient.ind with | _ f =>
  rcases CauSeq.bounded f with ⟨B, _, hB⟩
  rcases Q.archimedean (B + 1) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  refine ⟨Q.ofNat n - (B + 1), Q.sub_pos.mpr hn, 0, fun k _ => ?_⟩
  change Q.ofNat n - (B + 1) ≤ Q.ofNat n + (-f.seq k)
  have h1 : f.seq k ≤ B + 1 :=
    Q.le_trans (Q.le_trans (Q.le_abs_self (f.seq k)) (hB k)) (by
      have := Q.add_le_add_left Q.zero_lt_one.1 B; rwa [Q.add_zero] at this)
  exact Q.add_le_add_left (Q.neg_le_neg h1) (Q.ofNat n)

theorem exists_rat_between {a b : R} (h : a < b) : ∃ q : Q, a < ofQ q ∧ ofQ q < b := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  rcases h with ⟨ε, hε, N0, hN0⟩
  have hε4 := Q.half_pos (Q.half_pos hε)
  rcases f.cauchy (ε / 2 / 2) hε4 with ⟨Nf, hNf⟩
  rcases g.cauchy (ε / 2 / 2) hε4 with ⟨Ng, hNg⟩
  let N := Nat.max N0 (Nat.max Nf Ng)
  have hN0' : N0 ≤ N := Nat.le_max_left _ _
  have hNf' : Nf ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hNg' : Ng ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  refine ⟨(f.seq N + g.seq N) / 2, ?_, ?_⟩
  · refine ⟨ε / 2 / 2, hε4, N, fun n hn => ?_⟩
    have hnf : Nf ≤ n := Nat.le_trans hNf' hn
    have hf1 := (Q.abs_le.mp (hNf n N hnf hNf').1).2
    -- f n - f N ≤ ε/4, and g N - f N ≥ ε
    have hgap := hN0 N hN0'
    change ε ≤ g.seq N + (-f.seq N) at hgap
    have hhalf : ε / 2 ≤ (f.seq N + g.seq N) / 2 - f.seq N := by
      have h2pos : (0 : Q) < 2 := Q.ofNat_pos (by decide)
      have heq : (f.seq N + g.seq N) / 2 - f.seq N = (g.seq N + (-f.seq N)) / 2 := by
        simp only [Q.sub_eq_add_neg, Q.div_eq_mul_inv]
        calc (f.seq N + g.seq N) * Q.inv 2 + (-f.seq N)
            = f.seq N * Q.inv 2 + g.seq N * Q.inv 2 + (-(f.seq N / 2 + f.seq N / 2)) := by
              rw [Q.right_distrib, Q.half_add_half]
          _ = f.seq N * Q.inv 2 + g.seq N * Q.inv 2 + (-(f.seq N * Q.inv 2) + -(f.seq N * Q.inv 2)) := by
              rw [Q.neg_add]; rfl
          _ = g.seq N * Q.inv 2 + -(f.seq N * Q.inv 2) := by
              rw [Q.add_comm (f.seq N * Q.inv 2) (g.seq N * Q.inv 2), Q.add_assoc,
                  ← Q.add_assoc (f.seq N * Q.inv 2), Q.add_neg_cancel, Q.zero_add]
          _ = (g.seq N + (-f.seq N)) * Q.inv 2 := by rw [Q.right_distrib, Q.neg_mul]
      rw [heq]; simp only [Q.div_eq_mul_inv]
      exact Q.mul_le_mul_of_nonneg_right hgap (Q.inv_pos h2pos).1
    change ε / 2 / 2 ≤ (f.seq N + g.seq N) / 2 + (-f.seq n)
    have hstep : ε / 2 / 2 + (f.seq n - f.seq N) ≤ (f.seq N + g.seq N) / 2 - f.seq N := by
      have := Q.add_le_add_left hf1 (ε / 2 / 2)
      rw [Q.half_add_half] at this
      exact Q.le_trans this hhalf
    have hstep2 := Q.add_le_add_right hstep (f.seq N - f.seq n)
    have hl : ε / 2 / 2 + (f.seq n - f.seq N) + (f.seq N - f.seq n) = ε / 2 / 2 := by
      simp only [Q.sub_eq_add_neg]; rw [Q.add_assoc (ε / 2 / 2)]
      have h0 : (f.seq n + (-f.seq N)) + (f.seq N + (-f.seq n)) = 0 := by
        rw [Q.add_assoc, ← Q.add_assoc (-f.seq N), Q.neg_add_cancel, Q.zero_add, Q.add_neg_cancel]
      rw [h0, Q.add_zero]
    have hr : (f.seq N + g.seq N) / 2 - f.seq N + (f.seq N - f.seq n) =
              (f.seq N + g.seq N) / 2 + (-f.seq n) := by
      simp only [Q.sub_eq_add_neg]; rw [Q.add_assoc, ← Q.add_assoc (-f.seq N), Q.neg_add_cancel, Q.zero_add]
    rw [hl, hr] at hstep2; exact hstep2
  · refine ⟨ε / 2 / 2, hε4, N, fun n hn => ?_⟩
    have hng : Ng ≤ n := Nat.le_trans hNg' hn
    have hg1 := (Q.abs_le.mp (hNg N n hNg' hng).1).2
    -- g N - g n ≤ ε/4
    have hgap := hN0 N hN0'
    change ε ≤ g.seq N + (-f.seq N) at hgap
    have hhalf : ε / 2 ≤ g.seq N - (f.seq N + g.seq N) / 2 := by
      have h2pos : (0 : Q) < 2 := Q.ofNat_pos (by decide)
      have heq : g.seq N - (f.seq N + g.seq N) / 2 = (g.seq N + (-f.seq N)) / 2 := by
        simp only [Q.sub_eq_add_neg, Q.div_eq_mul_inv]
        calc g.seq N + -((f.seq N + g.seq N) * Q.inv 2)
            = (g.seq N / 2 + g.seq N / 2) + (-(f.seq N * Q.inv 2) + -(g.seq N * Q.inv 2)) := by
              rw [Q.half_add_half, Q.right_distrib, Q.neg_add]
          _ = g.seq N * Q.inv 2 + -(f.seq N * Q.inv 2) := by
              change (g.seq N * Q.inv 2 + g.seq N * Q.inv 2) + (-(f.seq N * Q.inv 2) + -(g.seq N * Q.inv 2)) = _
              rw [Q.add_comm (-(f.seq N * Q.inv 2)), Q.add_assoc (g.seq N * Q.inv 2), ← Q.add_assoc (g.seq N * Q.inv 2) (-(g.seq N * Q.inv 2)),
                  Q.add_neg_cancel, Q.zero_add]
          _ = (g.seq N + (-f.seq N)) * Q.inv 2 := by rw [Q.right_distrib, Q.neg_mul]
      rw [heq]; simp only [Q.div_eq_mul_inv]
      exact Q.mul_le_mul_of_nonneg_right hgap (Q.inv_pos h2pos).1
    change ε / 2 / 2 ≤ g.seq n + (-((f.seq N + g.seq N) / 2))
    have hstep : ε / 2 / 2 + (g.seq N - g.seq n) ≤ g.seq N - (f.seq N + g.seq N) / 2 := by
      have := Q.add_le_add_left hg1 (ε / 2 / 2)
      rw [Q.half_add_half] at this
      exact Q.le_trans this hhalf
    have hstep2 := Q.add_le_add_right hstep (g.seq n - g.seq N)
    have hl : ε / 2 / 2 + (g.seq N - g.seq n) + (g.seq n - g.seq N) = ε / 2 / 2 := by
      simp only [Q.sub_eq_add_neg]; rw [Q.add_assoc (ε / 2 / 2)]
      have h0 : (g.seq N + (-g.seq n)) + (g.seq n + (-g.seq N)) = 0 := by
        rw [Q.add_assoc, ← Q.add_assoc (-g.seq n), Q.neg_add_cancel, Q.zero_add, Q.add_neg_cancel]
      rw [h0, Q.add_zero]
    have hr : g.seq N - (f.seq N + g.seq N) / 2 + (g.seq n - g.seq N) =
              g.seq n + (-((f.seq N + g.seq N) / 2)) := by
      simp only [Q.sub_eq_add_neg]
      calc (g.seq N + (-((f.seq N + g.seq N) / 2))) + (g.seq n + (-g.seq N))
          = ((-((f.seq N + g.seq N) / 2)) + g.seq N) + ((-g.seq N) + g.seq n) := by
            rw [Q.add_comm (g.seq N), Q.add_comm (g.seq n)]
        _ = (-((f.seq N + g.seq N) / 2)) + ((g.seq N + (-g.seq N)) + g.seq n) := by
            rw [Q.add_assoc, ← Q.add_assoc (g.seq N)]
        _ = g.seq n + (-((f.seq N + g.seq N) / 2)) := by rw [Q.add_neg_cancel, Q.zero_add, Q.add_comm]
    rw [hl, hr] at hstep2; exact hstep2

noncomputable def abs (x : R) : R := @ite _ (0 ≤ x) (Classical.propDecidable _) x (-x)
noncomputable def max (x y : R) : R := @ite _ (x ≤ y) (Classical.propDecidable _) y x

theorem abs_of_nonneg {x : R} (h : 0 ≤ x) : abs x = x := by
  unfold abs; split
  · rfl
  · next hn => exact absurd h hn

theorem abs_of_neg {x : R} (h : x < 0) : abs x = -x := by
  unfold abs; split
  · next hp => exact absurd hp (lt_iff_not_le.mp h)
  · rfl

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have := add_le_add_left h ((-a) + (-b))
  have hl : (-a) + (-b) + a = -b := by
    rw [add_comm (-a) (-b), add_assoc, neg_add_cancel, add_zero]
  have hr : (-a) + (-b) + b = -a := by
    rw [add_assoc, neg_add_cancel, add_zero]
  rw [hl, hr] at this; exact this

theorem neg_zero : -(0 : R) = 0 := by
  calc -(0 : R) = -(0 : R) + 0 := (add_zero _).symm
    _ = 0 := neg_add_cancel 0

theorem abs_nonneg (x : R) : 0 ≤ abs x := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]; exact h
  · have hx : x < 0 := lt_iff_not_le.mpr h
    rw [abs_of_neg hx]
    have := neg_le_neg (le_of_lt hx); rwa [neg_zero] at this

theorem le_abs_self (x : R) : x ≤ abs x := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]; exact le_refl x
  · exact le_trans (le_of_lt (lt_iff_not_le.mpr h)) (abs_nonneg x)

theorem abs_neg (x : R) : abs (-x) = abs x := by
  rcases lt_trichotomy 0 x with h | h | h
  · rw [abs_of_nonneg (le_of_lt h)]
    have hn : -x < 0 := by
      have := add_lt_add_left h (-x)
      rwa [add_zero, neg_add_cancel] at this
    rw [abs_of_neg hn, neg_neg]
  · rw [← h, neg_zero]
  · rw [abs_of_neg h]
    have hp : 0 ≤ -x := by
      have := neg_le_neg (le_of_lt h); rwa [neg_zero] at this
    rw [abs_of_nonneg hp]

theorem neg_le_abs_self (x : R) : -x ≤ abs x := by
  rw [← abs_neg x]; exact le_abs_self (-x)

theorem abs_le {a b : R} : abs a ≤ b ↔ (-b ≤ a ∧ a ≤ b) := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self a) h)
    rwa [neg_neg] at this
  · intro ⟨h1, h2⟩
    by_cases ha : 0 ≤ a
    · rwa [abs_of_nonneg ha]
    · rw [abs_of_neg (lt_iff_not_le.mpr ha)]
      have := neg_le_neg h1; rwa [neg_neg] at this

theorem abs_add_le (a b : R) : abs (a + b) ≤ abs a + abs b := by
  apply abs_le.mpr; constructor
  · rw [neg_add]
    have h1 := neg_le_neg (neg_le_abs_self a); rw [neg_neg] at h1
    have h2 := neg_le_neg (neg_le_abs_self b); rw [neg_neg] at h2
    exact add_le_add h1 h2
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_sub_comm (a b : R) : abs (a - b) = abs (b - a) := by
  have h : -(a - b) = b - a := by simp only [sub_eq_add_neg]; rw [neg_add, neg_neg, add_comm]
  rw [← abs_neg (a - b), h]

theorem abs_sub_le (a b c : R) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    simp only [sub_eq_add_neg]
    calc a + (-c) = a + (0 + (-c)) := by rw [zero_add]
      _ = a + (((-b) + b) + (-c)) := by rw [neg_add_cancel]
      _ = (a + (-b)) + (b + (-c)) := by rw [add_assoc, ← add_assoc a]
  rw [h]; exact abs_add_le _ _

theorem abs_mul (a b : R) : abs (a * b) = abs a * abs b := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
    · have hbn : b < 0 := lt_iff_not_le.mpr hb
      have hnb : 0 ≤ -b := by have := neg_le_neg (le_of_lt hbn); rwa [neg_zero] at this
      rw [abs_of_nonneg ha, abs_of_neg hbn, mul_neg]
      have hprod : 0 ≤ -(a * b) := by rw [← mul_neg]; exact mul_nonneg ha hnb
      rw [← abs_neg (a * b), abs_of_nonneg hprod]
  · have han : a < 0 := lt_iff_not_le.mpr ha
    have hna : 0 ≤ -a := by have := neg_le_neg (le_of_lt han); rwa [neg_zero] at this
    rw [abs_of_neg han]
    by_cases hb : 0 ≤ b
    · rw [abs_of_nonneg hb, neg_mul]
      have hprod : 0 ≤ -(a * b) := by rw [← neg_mul]; exact mul_nonneg hna hb
      rw [← abs_neg (a * b), abs_of_nonneg hprod]
    · have hbn : b < 0 := lt_iff_not_le.mpr hb
      have hnb : 0 ≤ -b := by have := neg_le_neg (le_of_lt hbn); rwa [neg_zero] at this
      rw [abs_of_neg hbn]
      have heq : (-a) * (-b) = a * b := by rw [neg_mul, mul_neg, neg_neg]
      rw [heq, abs_of_nonneg (heq ▸ mul_nonneg hna hnb)]

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl 0)

theorem abs_eq_zero {a : R} : abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := le_abs_self a; rw [h] at h1
    have h2 := neg_le_abs_self a; rw [h] at h2
    have h3 : 0 ≤ a := by have := neg_le_neg h2; rwa [neg_neg, neg_zero] at this
    exact le_antisymm h1 h3
  · intro h; rw [h, abs_zero]

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hba : 0 ≤ b - a := by
    have := add_le_add_right h (-a); rwa [add_neg_cancel] at this
  have hmul := mul_nonneg hc hba
  have hdist : c * (b - a) = c * b - c * a := by simp only [sub_eq_add_neg]; rw [left_distrib, mul_neg]
  rw [hdist] at hmul
  have := add_le_add_right hmul (c * a)
  rw [zero_add] at this
  have hc2 : c * b - c * a + c * a = c * b := by simp only [sub_eq_add_neg]; rw [add_assoc, neg_add_cancel, add_zero]
  rwa [hc2] at this

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hba : 0 < b - a := by
    have := add_lt_add_left h (-a)
    rw [neg_add_cancel, add_comm (-a) b] at this; exact this
  have hmul := mul_pos hc hba
  have hdist : c * (b - a) = c * b - c * a := by simp only [sub_eq_add_neg]; rw [left_distrib, mul_neg]
  rw [hdist] at hmul
  have := add_lt_add_left hmul (c * a)
  rw [add_zero] at this
  have hc2 : c * a + (c * b - c * a) = c * b := by
    simp only [sub_eq_add_neg]; rw [add_comm (c * b), ← add_assoc, add_neg_cancel, zero_add]
  rwa [hc2] at this

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem le_max_left (a b : R) : a ≤ max a b := by
  unfold max; split
  · assumption
  · exact le_refl a

theorem le_max_right (a b : R) : b ≤ max a b := by
  unfold max; split
  · exact le_refl b
  · next h => exact le_of_lt (lt_iff_not_le.mpr h)

theorem max_le {a b c : R} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  unfold max; split <;> assumption

-- Multiplicative inverse on R via Cauchy sequences
noncomputable def rep (a : R) : CauSeq := Classical.choose (Quotient.exists_rep a)
theorem rep_eq (a : R) : mk (rep a) = a := Classical.choose_spec (Quotient.exists_rep a)

noncomputable def inv (a : R) : R :=
  @dite _ (a = 0) (Classical.propDecidable _) (fun _ => 0) fun ha =>
    let f := rep a
    have hnot : ¬ CauSeq.eqv f (CauSeq.const 0) := by
      intro heq; apply ha
      rw [← rep_eq a]; exact Quotient.sound heq
    have hpos : ∃ δ : Q, 0 < δ ∧ ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n → δ ≤ Q.abs (f.seq n) := by
      have h1 : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ε ≤ Q.abs (f.seq n) := by
        exact Classical.byContradiction fun h => hnot fun ε hε =>
          Classical.byContradiction fun h2 => h ⟨ε, hε, fun N =>
            Classical.byContradiction fun h3 => h2 ⟨N, fun n hn => by
              change Q.abs (f.seq n - 0) < ε
              have h0 : f.seq n - 0 = f.seq n := by
                simp only [Q.sub_eq_add_neg]
                have hz : -(0 : Q) = 0 := by
                  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.neg PreQ.ofInt; decide
                rw [hz, Q.add_zero]
              rw [h0]
              exact Q.lt_iff_not_le.mpr fun hge => h3 ⟨n, hn, hge⟩⟩⟩
      rcases h1 with ⟨ε, hε, hinf⟩
      rcases f.cauchy (ε / 2) (Q.half_pos hε) with ⟨N0, hN0⟩
      rcases hinf N0 with ⟨n0, hn0, hbig⟩
      refine ⟨ε / 2, Q.half_pos hε, N0, fun n hn => ?_⟩
      have hd := (hN0 n0 n hn0 hn).1
      have htri := Q.abs_sub_le (f.seq n0) (f.seq n) 0
      have hz : -(0 : Q) = 0 := by
        apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.neg PreQ.ofInt; decide
      have hs1 : f.seq n0 - 0 = f.seq n0 := by simp only [Q.sub_eq_add_neg]; rw [hz, Q.add_zero]
      have hs2 : f.seq n - 0 = f.seq n := by simp only [Q.sub_eq_add_neg]; rw [hz, Q.add_zero]
      rw [hs1, hs2] at htri
      -- ε ≤ |f n0| ≤ |f n0 - f n| + |f n| ≤ ε/2 + |f n|
      have hle : ε ≤ ε / 2 + Q.abs (f.seq n) :=
        Q.le_trans hbig (Q.le_trans htri (Q.add_le_add_right hd _))
      have hsub := Q.add_le_add_left hle (-(ε / 2))
      have hl : -(ε / 2) + ε = ε / 2 := by
        calc -(ε / 2) + ε = -(ε / 2) + (ε / 2 + ε / 2) := by rw [Q.half_add_half]
          _ = (-(ε / 2) + ε / 2) + ε / 2 := (Q.add_assoc _ _ _).symm
          _ = ε / 2 := by rw [Q.neg_add_cancel, Q.zero_add]
      rw [hl, ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add] at hsub
      exact hsub
    mk ⟨fun n => Q.inv (f.seq n), fun ε hε => by
      rcases hpos with ⟨δ, hδ, N0, hN0⟩
      have hδ2 : 0 < δ * δ := Q.mul_pos hδ hδ
      rcases f.cauchy (ε * (δ * δ)) (Q.mul_pos hε hδ2) with ⟨N1, hN1⟩
      refine ⟨Nat.max N0 N1, fun m n hm hn => ?_⟩
      have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
      have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
      have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      have hfm_pos : 0 < Q.abs (f.seq m) := Q.lt_of_lt_of_le hδ (hN0 m hm0)
      have hfn_pos : 0 < Q.abs (f.seq n) := Q.lt_of_lt_of_le hδ (hN0 n hn0)
      have hfm_ne : f.seq m ≠ 0 := fun h0 => hfm_pos.2 (by rw [h0, Q.abs_zero])
      have hfn_ne : f.seq n ≠ 0 := fun h0 => hfn_pos.2 (by rw [h0, Q.abs_zero])
      have hdiff : Q.inv (f.seq m) - Q.inv (f.seq n) =
                   (f.seq n - f.seq m) * (Q.inv (f.seq m) * Q.inv (f.seq n)) := by
        simp only [Q.sub_eq_add_neg]
        rw [Q.right_distrib, Q.neg_mul]
        have t1 : f.seq n * (Q.inv (f.seq m) * Q.inv (f.seq n)) = Q.inv (f.seq m) := by
          rw [Q.mul_comm (Q.inv (f.seq m)), ← Q.mul_assoc, Q.mul_inv_cancel hfn_ne, Q.one_mul]
        have t2 : f.seq m * (Q.inv (f.seq m) * Q.inv (f.seq n)) = Q.inv (f.seq n) := by
          rw [← Q.mul_assoc, Q.mul_inv_cancel hfm_ne, Q.one_mul]
        rw [t1, t2]
      rw [hdiff, Q.abs_mul, Q.abs_mul]
      have hinv_abs : ∀ q : Q, q ≠ 0 → Q.abs (Q.inv q) = Q.inv (Q.abs q) := by
        intro q hq
        have hqabs : Q.abs q ≠ 0 := fun h0 => hq (Q.abs_eq_zero.mp h0)
        have h1 : Q.abs q * Q.abs (Q.inv q) = 1 := by
          rw [← Q.abs_mul, Q.mul_inv_cancel hq, Q.abs_of_nonneg Q.zero_lt_one.1]
        calc Q.abs (Q.inv q) = Q.inv (Q.abs q) * (Q.abs q * Q.abs (Q.inv q)) := by
              rw [← Q.mul_assoc, Q.mul_comm (Q.inv (Q.abs q)), Q.mul_inv_cancel hqabs, Q.one_mul]
          _ = Q.inv (Q.abs q) := by rw [h1, Q.mul_one]
      rw [hinv_abs _ hfm_ne, hinv_abs _ hfn_ne]
      have hinv_le : ∀ x y : Q, 0 < x → x ≤ y → Q.inv y ≤ Q.inv x := by
        intro x y hx hxy
        have hy : 0 < y := Q.lt_of_lt_of_le hx hxy
        have h1 := Q.mul_le_mul_of_nonneg_left hxy (Q.inv_pos hx).1
        rw [Q.mul_comm (Q.inv x) x, Q.mul_inv_cancel (Ne.symm hx.2)] at h1
        have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos hy).1
        rw [Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hy.2), Q.mul_one] at h2
        exact h2
      have hm_inv := hinv_le δ (Q.abs (f.seq m)) hδ (hN0 m hm0)
      have hn_inv := hinv_le δ (Q.abs (f.seq n)) hδ (hN0 n hn0)
      have hprod_inv : Q.inv (Q.abs (f.seq m)) * Q.inv (Q.abs (f.seq n)) ≤ Q.inv δ * Q.inv δ :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left hn_inv (Q.inv_pos hfm_pos).1)
          (Q.mul_le_mul_of_nonneg_right hm_inv (Q.inv_pos hδ).1)
      have hbound := Q.mul_le_mul_of_nonneg_left hprod_inv (Q.abs_nonneg (f.seq n - f.seq m))
      have hlt := Q.mul_lt_mul_of_pos_right (show Q.abs (f.seq n - f.seq m) < ε * (δ * δ) by rw [Q.abs_sub_comm]; exact hN1 m n hm1 hn1)
                    (Q.mul_pos (Q.inv_pos hδ) (Q.inv_pos hδ))
      have hcancel : ε * (δ * δ) * (Q.inv δ * Q.inv δ) = ε := by
        calc ε * (δ * δ) * (Q.inv δ * Q.inv δ)
            = ε * ((δ * Q.inv δ) * (δ * Q.inv δ)) := by
              rw [Q.mul_assoc ε, Q.mul_assoc δ, ← Q.mul_assoc δ (Q.inv δ),
                  Q.mul_comm (δ * Q.inv δ) (Q.inv δ), ← Q.mul_assoc δ]
          _ = ε := by rw [Q.mul_inv_cancel (Ne.symm hδ.2), Q.mul_one, Q.mul_one]
      rw [hcancel] at hlt
      exact Q.lt_of_le_of_lt hbound hlt⟩

noncomputable def div (a b : R) : R := a * inv b
noncomputable instance : Div R := ⟨div⟩

theorem mul_inv_cancel {a : R} (ha : a ≠ 0) : a * inv a = 1 := by
  unfold inv; rw [dite_eq_right_of_eq_false (eq_false ha)]
  conv => lhs; arg 1; rw [← rep_eq a]
  apply Quotient.sound
  let f := rep a
  have hnot : ¬ CauSeq.eqv f (CauSeq.const 0) := by
    intro heq; apply ha; rw [← rep_eq a]; exact Quotient.sound heq
  have hpos : ∃ δ : Q, 0 < δ ∧ ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n → δ ≤ Q.abs (f.seq n) := by
    have h1 : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ε ≤ Q.abs (f.seq n) := by
      exact Classical.byContradiction fun h => hnot fun ε hε =>
        Classical.byContradiction fun h2 => h ⟨ε, hε, fun N =>
          Classical.byContradiction fun h3 => h2 ⟨N, fun n hn => by
            change Q.abs (f.seq n - 0) < ε
            have hz : -(0 : Q) = 0 := by
              apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.neg PreQ.ofInt; decide
            have h0 : f.seq n - 0 = f.seq n := by simp only [Q.sub_eq_add_neg]; rw [hz, Q.add_zero]
            rw [h0]; exact Q.lt_iff_not_le.mpr fun hge => h3 ⟨n, hn, hge⟩⟩⟩
    rcases h1 with ⟨ε, hε, hinf⟩
    rcases f.cauchy (ε / 2) (Q.half_pos hε) with ⟨N0, hN0⟩
    rcases hinf N0 with ⟨n0, hn0, hbig⟩
    refine ⟨ε / 2, Q.half_pos hε, N0, fun n hn => ?_⟩
    have hd := (hN0 n0 n hn0 hn).1
    have htri := Q.abs_sub_le (f.seq n0) (f.seq n) 0
    have hz : -(0 : Q) = 0 := by
      apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.neg PreQ.ofInt; decide
    have hs1 : f.seq n0 - 0 = f.seq n0 := by simp only [Q.sub_eq_add_neg]; rw [hz, Q.add_zero]
    have hs2 : f.seq n - 0 = f.seq n := by simp only [Q.sub_eq_add_neg]; rw [hz, Q.add_zero]
    rw [hs1, hs2] at htri
    have hle : ε ≤ ε / 2 + Q.abs (f.seq n) :=
      Q.le_trans hbig (Q.le_trans htri (Q.add_le_add_right hd _))
    have hsub := Q.add_le_add_left hle (-(ε / 2))
    have hl : -(ε / 2) + ε = ε / 2 := by
      calc -(ε / 2) + ε = -(ε / 2) + (ε / 2 + ε / 2) := by rw [Q.half_add_half]
        _ = (-(ε / 2) + ε / 2) + ε / 2 := (Q.add_assoc _ _ _).symm
        _ = ε / 2 := by rw [Q.neg_add_cancel, Q.zero_add]
    rw [hl, ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add] at hsub
    exact hsub
  rcases hpos with ⟨δ, hδ, N0, hN0⟩
  intro ε hε
  refine ⟨N0, fun n hn => ?_⟩
  change Q.abs (f.seq n * Q.inv (f.seq n) - 1) < ε
  have hfn_pos : 0 < Q.abs (f.seq n) := Q.lt_of_lt_of_le hδ (hN0 n hn)
  have hfn_ne : f.seq n ≠ 0 := fun h0 => hfn_pos.2 (by rw [h0, Q.abs_zero])
  rw [Q.mul_inv_cancel hfn_ne, Q.sub_self, Q.abs_zero]
  exact hε

theorem inv_pos {a : R} (ha : 0 < a) : 0 < inv a := by
  rw [lt_iff_not_le]; intro hle
  have h1 : 0 ≤ -(inv a) := by have := neg_le_neg hle; rwa [neg_zero] at this
  have hmul := mul_nonneg (le_of_lt ha) h1
  have hne : a ≠ 0 := fun h0 => lt_irrefl 0 (by rw [h0] at ha; exact ha)
  rw [mul_neg, mul_inv_cancel hne] at hmul
  have := add_le_add_left hmul 1
  rw [add_zero, add_neg_cancel] at this
  exact lt_iff_not_le.mp zero_lt_one this

theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

theorem half_pos {ε : R} (h : 0 < ε) : 0 < ε / 2 :=
  div_pos h (ofQ_lt_iff.mpr (Q.ofNat_pos (show 0 < 2 by decide)))

theorem half_add_half (ε : R) : ε / 2 + ε / 2 = ε := by
  have h2pos : (0 : R) < 2 := ofQ_lt_iff.mpr (Q.ofNat_pos (show 0 < 2 by decide))
  have h2 : (2 : R) ≠ 0 := fun h0 => lt_irrefl 0 (by rw [h0] at h2pos; exact h2pos)
  have h11 : (1 : R) + 1 = 2 := by
    change ofQ 1 + ofQ 1 = ofQ 2
    rw [← ofQ_add]
    congr 1
  calc ε / 2 + ε / 2 = ε * inv 2 + ε * inv 2 := rfl
    _ = ε * (inv 2 + inv 2) := (left_distrib _ _ _).symm
    _ = ε * ((1 + 1) * inv 2) := by rw [right_distrib, one_mul]
    _ = ε * (2 * inv 2) := by rw [h11]
    _ = ε * 1 := by rw [mul_inv_cancel h2]
    _ = ε := mul_one ε

-- Cauchy completeness of R
def IsCauchyR (u : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (u m - u n) < ε

def TendstoR (u : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (u n - L) < ε

theorem tendstoR_unique {u : Nat → R} {L1 L2 : R}
    (h1 : TendstoR u L1) (h2 : TendstoR u L2) : L1 = L2 := by
  exact Classical.byContradiction fun hne => by
    have hpos : 0 < abs (L1 - L2) := by
      rcases lt_trichotomy 0 (abs (L1 - L2)) with hp | h0 | hn
      · exact hp
      · exfalso; apply hne
        have hsub : L1 - L2 = 0 := abs_eq_zero.mp h0.symm
        calc L1 = (L1 - L2) + L2 := by simp only [sub_eq_add_neg]; rw [add_assoc, neg_add_cancel, add_zero]
          _ = 0 + L2 := by rw [hsub]
          _ = L2 := zero_add L2
      · exact absurd hn (le_iff_not_lt.mp (abs_nonneg _))
    have hε := half_pos hpos
    rcases h1 _ hε with ⟨N1, hN1⟩
    rcases h2 _ hε with ⟨N2, hN2⟩
    let N := Nat.max N1 N2
    have htri := abs_sub_le L1 (u N) L2
    rw [abs_sub_comm L1 (u N)] at htri
    have hsum := add_lt_add (hN1 N (Nat.le_max_left _ _)) (hN2 N (Nat.le_max_right _ _))
    rw [half_add_half] at hsum
    exact lt_irrefl _ (lt_of_le_of_lt htri hsum)

noncomputable def approxQ (x : R) (n : Nat) : Q :=
  let hpos : (0 : R) < ofQ (Q.inv (Q.ofNat (n + 1))) :=
    ofQ_lt_iff.mpr (Q.inv_pos (Q.ofNat_pos (Nat.succ_pos n)))
  have hlt : x - ofQ (Q.inv (Q.ofNat (n + 1))) < x + ofQ (Q.inv (Q.ofNat (n + 1))) := by
    have h1 : x - ofQ (Q.inv (Q.ofNat (n + 1))) < x := by
      have := add_lt_add_left hpos (x - ofQ (Q.inv (Q.ofNat (n + 1))))
      have heq : (x - ofQ (Q.inv (Q.ofNat (n + 1)))) + ofQ (Q.inv (Q.ofNat (n + 1))) = x := by
        simp only [sub_eq_add_neg]; rw [add_assoc, neg_add_cancel, add_zero]
      rwa [add_zero, heq] at this
    have h2 : x < x + ofQ (Q.inv (Q.ofNat (n + 1))) := by
      have := add_lt_add_left hpos x; rwa [add_zero] at this
    exact lt_trans h1 h2
  Classical.choose (exists_rat_between hlt)

theorem approxQ_spec (x : R) (n : Nat) :
    abs (ofQ (approxQ x n) - x) < ofQ (Q.inv (Q.ofNat (n + 1))) := by
  let δ := ofQ (Q.inv (Q.ofNat (n + 1)))
  have hpos : (0 : R) < δ := ofQ_lt_iff.mpr (Q.inv_pos (Q.ofNat_pos (Nat.succ_pos n)))
  have hlt : x - δ < x + δ := by
    have h1 : x - δ < x := by
      have := add_lt_add_left hpos (x - δ)
      have heq : (x - δ) + δ = x := by simp only [sub_eq_add_neg]; rw [add_assoc, neg_add_cancel, add_zero]
      rwa [add_zero, heq] at this
    have h2 : x < x + δ := by have := add_lt_add_left hpos x; rwa [add_zero] at this
    exact lt_trans h1 h2
  have hspec := Classical.choose_spec (exists_rat_between hlt)
  change x - δ < ofQ (approxQ x n) ∧ ofQ (approxQ x n) < x + δ at hspec
  rcases hspec with ⟨hlo, hhi⟩
  have h1 : -δ < ofQ (approxQ x n) - x := by
    have := add_lt_add_left hlo (-x)
    have hl : (-x) + (x - δ) = -δ := by simp only [sub_eq_add_neg]; rw [← add_assoc, neg_add_cancel, zero_add]
    have hr : (-x) + ofQ (approxQ x n) = ofQ (approxQ x n) - x := by simp only [sub_eq_add_neg]; rw [add_comm]
    rwa [hl, hr] at this
  have h2 : ofQ (approxQ x n) - x < δ := by
    have := add_lt_add_left hhi (-x)
    have hl : (-x) + ofQ (approxQ x n) = ofQ (approxQ x n) - x := by simp only [sub_eq_add_neg]; rw [add_comm]
    have hr : (-x) + (x + δ) = δ := by rw [← add_assoc, neg_add_cancel, zero_add]
    rwa [hl, hr] at this
  by_cases hnn : 0 ≤ ofQ (approxQ x n) - x
  · rw [abs_of_nonneg hnn]; exact h2
  · rw [abs_of_neg (lt_iff_not_le.mpr hnn)]
    have := add_lt_add_left h1 (δ + -(ofQ (approxQ x n) - x))
    have hl : δ + -(ofQ (approxQ x n) - x) + (-δ) = -(ofQ (approxQ x n) - x) := by
      rw [add_comm δ, add_assoc, add_neg_cancel, add_zero]
    have hr : δ + -(ofQ (approxQ x n) - x) + (ofQ (approxQ x n) - x) = δ := by
      rw [add_assoc, neg_add_cancel, add_zero]
    rwa [hl, hr] at this

theorem ofQ_abs (q : Q) : ofQ (Q.abs q) = abs (ofQ q) := by
  by_cases h : 0 ≤ q
  · rw [Q.abs_of_nonneg h, abs_of_nonneg (ofQ_le_iff.mpr h)]
  · have hlt : q < 0 := Q.lt_iff_not_le.mpr h
    have hnq : 0 ≤ -q := by
      have := Q.neg_le_neg hlt.1
      have hz : -(0 : Q) = 0 := by
        apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.neg PreQ.ofInt; decide
      rwa [hz] at this
    rw [← Q.abs_neg q, Q.abs_of_nonneg hnq, ofQ_neg, abs_of_neg (ofQ_lt_iff.mpr hlt)]

theorem exists_nat_inv_lt {ε : R} (hε : 0 < ε) :
    ∃ N : Nat, ofQ (Q.inv (Q.ofNat (N + 1))) < ε := by
  rcases archimedean (inv ε) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have hN1 : inv ε < ofNat (N + 1) := by
    have h1 : ofNat N < ofNat (N + 1) := by
      apply ofQ_lt_iff.mpr
      rw [Q.lt_iff_not_le]; intro hle
      change PreQ.le (PreQ.ofInt (N + 1)) (PreQ.ofInt N) at hle
      unfold PreQ.le PreQ.ofInt at hle; dsimp only at hle; omega
    exact lt_trans hN h1
  have hNp : (0 : R) < ofNat (N + 1) := ofQ_lt_iff.mpr (Q.ofNat_pos (Nat.succ_pos N))
  have hmul := mul_lt_mul_of_pos_left hN1 hε
  have hne : ε ≠ 0 := fun h0 => lt_irrefl 0 (by rw [h0] at hε; exact hε)
  rw [mul_inv_cancel hne] at hmul
  have hinv_eq : ofQ (Q.inv (Q.ofNat (N + 1))) * ofNat (N + 1) = 1 := by
    change ofQ (Q.inv (Q.ofNat (N + 1))) * ofQ (Q.ofNat (N + 1)) = ofQ 1
    rw [← ofQ_mul, Q.mul_comm, Q.mul_inv_cancel (Ne.symm (Q.ofNat_pos (Nat.succ_pos N)).2)]
  have hmul2 := mul_lt_mul_of_pos_left hmul (ofQ_lt_iff.mpr (Q.inv_pos (Q.ofNat_pos (Nat.succ_pos N))))
  rw [mul_one, mul_comm ε, ← mul_assoc, hinv_eq, one_mul] at hmul2
  exact hmul2

theorem cauchy_complete (u : Nat → R) (hu : IsCauchyR u) : ∃ L : R, TendstoR u L := by
  let q : Nat → Q := fun n => approxQ (u n) n
  have hq : IsCauchyQ q := by
    intro ε hε
    have hεR : (0 : R) < ofQ ε := ofQ_lt_iff.mpr hε
    have hε3 : (0 : R) < ofQ ε / 2 / 2 := half_pos (half_pos hεR)
    rcases hu (ofQ ε / 2) (half_pos hεR) with ⟨N1, hN1⟩
    rcases exists_nat_inv_lt hε3 with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    apply ofQ_lt_iff.mp
    rw [ofQ_abs]
    have hsub : ofQ (q m - q n) = ofQ (q m) - ofQ (q n) := by
      simp only [Q.sub_eq_add_neg, sub_eq_add_neg]; rw [ofQ_add, ofQ_neg]
    rw [hsub]
    have htri1 := abs_sub_le (ofQ (q m)) (u m) (ofQ (q n))
    have htri2 := abs_sub_le (u m) (u n) (ofQ (q n))
    rw [abs_sub_comm (u n) (ofQ (q n))] at htri2
    have hinv_mono : ∀ k : Nat, N2 ≤ k → ofQ (Q.inv (Q.ofNat (k + 1))) ≤ ofQ (Q.inv (Q.ofNat (N2 + 1))) := by
      intro k hk
      apply ofQ_le_iff.mpr
      have h1 : Q.ofNat (N2 + 1) ≤ Q.ofNat (k + 1) := by
        change PreQ.le (PreQ.ofInt (N2 + 1)) (PreQ.ofInt (k + 1))
        unfold PreQ.le PreQ.ofInt; dsimp only; omega
      have hN2p := Q.ofNat_pos (Nat.succ_pos N2)
      have hkp := Q.ofNat_pos (Nat.succ_pos k)
      have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.inv_pos hN2p).1
      rw [Q.mul_comm (Q.inv _) (Q.ofNat (N2 + 1)), Q.mul_inv_cancel (Ne.symm hN2p.2)] at h2
      have h3 := Q.mul_le_mul_of_nonneg_right h2 (Q.inv_pos hkp).1
      rw [Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hkp.2), Q.mul_one] at h3
      exact h3
    have hm_err : abs (ofQ (q m) - u m) < ofQ ε / 2 / 2 :=
      lt_of_lt_of_le (approxQ_spec (u m) m) (le_trans (hinv_mono m hm2) (le_of_lt hN2))
    have hn_err : abs (ofQ (q n) - u n) < ofQ ε / 2 / 2 :=
      lt_of_lt_of_le (approxQ_spec (u n) n) (le_trans (hinv_mono n hn2) (le_of_lt hN2))
    have hmn : abs (u m - u n) < ofQ ε / 2 := hN1 m n hm1 hn1
    have hsum1 := add_lt_add hm_err hn_err
    rw [half_add_half] at hsum1
    have hsum2 := add_lt_add hsum1 hmn
    rw [half_add_half] at hsum2
    have htot : abs (ofQ (q m) - ofQ (q n)) ≤
        (abs (ofQ (q m) - u m) + abs (ofQ (q n) - u n)) + abs (u m - u n) := by
      have := le_trans htri1 (add_le_add_left htri2 _)
      calc abs (ofQ (q m) - ofQ (q n))
          ≤ abs (ofQ (q m) - u m) + (abs (u m - u n) + abs (ofQ (q n) - u n)) := this
        _ = (abs (ofQ (q m) - u m) + abs (ofQ (q n) - u n)) + abs (u m - u n) := by
            rw [add_comm (abs (u m - u n)), ← add_assoc]
    exact lt_of_le_of_lt htot hsum2
  let L : R := mk ⟨q, hq⟩
  refine ⟨L, fun ε hε => ?_⟩
  rcases exists_rat_between (half_pos hε) with ⟨δ, hδpos, hδlt⟩
  have hδQ : (0 : Q) < δ := ofQ_lt_iff.mp hδpos
  rcases hq (δ / 2) (Q.half_pos hδQ) with ⟨N1, hN1⟩
  rcases exists_nat_inv_lt (half_pos hε) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have htri := abs_sub_le (u n) (ofQ (q n)) L
  rw [abs_sub_comm (u n) (ofQ (q n))] at htri
  have herr1 : abs (ofQ (q n) - u n) < ε / 2 := by
    have hinv_mono : ofQ (Q.inv (Q.ofNat (n + 1))) ≤ ofQ (Q.inv (Q.ofNat (N2 + 1))) := by
      apply ofQ_le_iff.mpr
      have h1 : Q.ofNat (N2 + 1) ≤ Q.ofNat (n + 1) := by
        change PreQ.le (PreQ.ofInt (N2 + 1)) (PreQ.ofInt (n + 1))
        unfold PreQ.le PreQ.ofInt; dsimp only; omega
      have hN2p := Q.ofNat_pos (Nat.succ_pos N2)
      have hnp := Q.ofNat_pos (Nat.succ_pos n)
      have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.inv_pos hN2p).1
      rw [Q.mul_comm (Q.inv _) (Q.ofNat (N2 + 1)), Q.mul_inv_cancel (Ne.symm hN2p.2)] at h2
      have h3 := Q.mul_le_mul_of_nonneg_right h2 (Q.inv_pos hnp).1
      rw [Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hnp.2), Q.mul_one] at h3
      exact h3
    exact lt_of_lt_of_le (approxQ_spec (u n) n) (le_trans hinv_mono (le_of_lt hN2))
  have herr2 : abs (ofQ (q n) - L) < ε / 2 := by
    have hle : abs (ofQ (q n) - L) ≤ ofQ δ := by
      apply abs_le.mpr; constructor
      · -- -ofQ δ ≤ ofQ (q n) - L
        rw [le_iff_not_lt]; intro ⟨η, hη, N3, hN3⟩
        let m := Nat.max N1 N3
        have h1 := hN3 m (Nat.le_max_right _ _)
        change η ≤ (-δ) + (-(q n + (-q m))) at h1
        have h2 := (Q.abs_le.mp (hN1 n m hn1 (Nat.le_max_left _ _)).1).1
        -- -(δ/2) ≤ q n - q m, so -(q n - q m) ≤ δ/2
        have h3 : -(q n + (-q m)) ≤ δ / 2 := by
          have := Q.neg_le_neg h2; rwa [Q.neg_neg] at this
        have h4 : (-δ) + (-(q n + (-q m))) ≤ -(δ / 2) := by
          have := Q.add_le_add_left h3 (-δ)
          have hr : (-δ) + δ / 2 = -(δ / 2) := by
            calc (-δ) + δ / 2 = (-(δ / 2) + -(δ / 2)) + δ / 2 := by rw [← Q.neg_add, Q.half_add_half]
              _ = -(δ / 2) + (-(δ / 2) + δ / 2) := Q.add_assoc _ _ _
              _ = -(δ / 2) := by rw [Q.neg_add_cancel, Q.add_zero]
          rwa [hr] at this
        have h5 := Q.le_trans h1 h4
        have hneg : -(δ / 2) < 0 := by
          have := Q.add_lt_add_left (Q.half_pos hδQ) (-(δ / 2))
          rwa [Q.add_zero, Q.neg_add_cancel] at this
        exact Q.lt_iff_not_le.mp (Q.lt_trans hneg hη) h5
      · -- ofQ (q n) - L ≤ ofQ δ
        rw [le_iff_not_lt]; intro ⟨η, hη, N3, hN3⟩
        let m := Nat.max N1 N3
        have h1 := hN3 m (Nat.le_max_right _ _)
        change η ≤ (q n + (-q m)) + (-δ) at h1
        have h2 := (Q.abs_le.mp (hN1 n m hn1 (Nat.le_max_left _ _)).1).2
        have h4 : (q n + (-q m)) + (-δ) ≤ -(δ / 2) := by
          have := Q.add_le_add_right h2 (-δ)
          have hr : δ / 2 + (-δ) = -(δ / 2) := by
            rw [Q.add_comm]
            calc (-δ) + δ / 2 = (-(δ / 2) + -(δ / 2)) + δ / 2 := by rw [← Q.neg_add, Q.half_add_half]
              _ = -(δ / 2) + (-(δ / 2) + δ / 2) := Q.add_assoc _ _ _
              _ = -(δ / 2) := by rw [Q.neg_add_cancel, Q.add_zero]
          rwa [hr] at this
        have h5 := Q.le_trans h1 h4
        have hneg : -(δ / 2) < 0 := by
          have := Q.add_lt_add_left (Q.half_pos hδQ) (-(δ / 2))
          rwa [Q.add_zero, Q.neg_add_cancel] at this
        exact Q.lt_iff_not_le.mp (Q.lt_trans hneg hη) h5
    exact lt_of_le_of_lt hle hδlt
  have hsum := add_lt_add herr1 herr2
  rw [half_add_half] at hsum
  exact lt_of_le_of_lt htri hsum

noncomputable def rlim (u : Nat → R) (hu : IsCauchyR u) : R :=
  Classical.choose (cauchy_complete u hu)

theorem tendsto_rlim (u : Nat → R) (hu : IsCauchyR u) : TendstoR u (rlim u hu) :=
  Classical.choose_spec (cauchy_complete u hu)

/-! ### Additional Real Analysis Helpers: Limits, Monotone Convergence, Powers, `sqrt` -/

theorem div_eq_mul_inv (a b : R) : a / b = a * inv b := rfl

theorem ofNat_zero : ofNat 0 = 0 := rfl
theorem ofNat_one : ofNat 1 = 1 := rfl

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  change ofQ (Q.ofNat (m + n)) = ofQ (Q.ofNat m) + ofQ (Q.ofNat n)
  rw [← ofQ_add]; congr 1
  apply Quotient.sound; show PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.ofInt; dsimp only; omega

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  change ofQ (Q.ofNat (m * n)) = ofQ (Q.ofNat m) * ofQ (Q.ofNat n)
  rw [← ofQ_mul]; congr 1

theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : R) < ofNat n :=
  ofQ_lt_iff.mpr (Q.ofNat_pos h)

theorem ofNat_nonneg (n : Nat) : (0 : R) ≤ ofNat n := by
  cases n with
  | zero => exact le_refl 0
  | succ n => exact le_of_lt (ofNat_pos (Nat.succ_pos n))

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  apply ofQ_le_iff.mpr
  change PreQ.le (PreQ.ofInt m) (PreQ.ofInt n)
  unfold PreQ.le PreQ.ofInt; dsimp only; omega

def rpow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => rpow x n * x

theorem rpow_zero (x : R) : rpow x 0 = 1 := rfl
theorem rpow_succ (x : R) (n : Nat) : rpow x (n + 1) = rpow x n * x := rfl

theorem rpow_add (x : R) (m n : Nat) : rpow x (m + n) = rpow x m * rpow x n := by
  induction n with
  | zero => rw [Nat.add_zero, rpow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, rpow_succ, rpow_succ, ih, mul_assoc]

theorem rpow_nonneg {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ rpow x n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih => exact mul_nonneg ih hx

theorem rpow_pos {x : R} (hx : 0 < x) (n : Nat) : 0 < rpow x n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih hx

theorem rpow_le_rpow {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    rpow x n ≤ rpow y n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    rw [rpow_succ, rpow_succ]
    exact le_trans (mul_le_mul_of_nonneg_right ih hx)
      (mul_le_mul_of_nonneg_left hxy (rpow_nonneg (le_trans hx hxy) n))

theorem rpow_mul (x y : R) (n : Nat) : rpow (x * y) n = rpow x n * rpow y n := by
  induction n with
  | zero => rw [rpow_zero, rpow_zero, rpow_zero, mul_one]
  | succ n ih =>
    rw [rpow_succ, rpow_succ, rpow_succ, ih]
    calc rpow x n * rpow y n * (x * y)
        = rpow x n * (rpow y n * x) * y := by rw [mul_assoc, ← mul_assoc (rpow y n), ← mul_assoc]
      _ = rpow x n * (x * rpow y n) * y := by rw [mul_comm (rpow y n) x]
      _ = rpow x n * x * (rpow y n * y) := by rw [← mul_assoc (rpow x n), mul_assoc]

theorem rpow_ofNat (a n : Nat) : rpow (ofNat a) n = ofNat (a ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rpow_succ, ih, Nat.pow_succ, ofNat_mul]

theorem ofNat_inv_mul (n : Nat) (h : 0 < n) : ofNat n * inv (ofNat n) = 1 :=
  mul_inv_cancel (fun h0 => lt_irrefl 0 (by have hp := ofNat_pos h; rw [h0] at hp; exact hp))

theorem inv_le_inv {a b : R} (ha : 0 < a) (hab : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 := mul_le_mul_of_nonneg_left hab (le_of_lt (inv_pos ha))
  have hne_a : a ≠ 0 := fun h0 => lt_irrefl 0 (by rw [h0] at ha; exact ha)
  have hne_b : b ≠ 0 := fun h0 => lt_irrefl 0 (by rw [h0] at hb; exact hb)
  rw [mul_comm (inv a) a, mul_inv_cancel hne_a] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hb))
  rw [one_mul, mul_assoc, mul_inv_cancel hne_b, mul_one] at h2
  exact h2

theorem inv_mul_cancel_left {a : R} (ha : a ≠ 0) (b : R) : inv a * (a * b) = b := by
  rw [← mul_assoc, mul_comm (inv a) a, mul_inv_cancel ha, one_mul]

theorem div_mul_cancel {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_comm (inv b) b, mul_inv_cancel hb, mul_one]

theorem le_div_iff {a b c : R} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := fun h0 => lt_irrefl 0 (by rw [h0] at hc; exact hc)
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rwa [div_mul_cancel hne] at this
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel hne, mul_one] at this
    exact this

theorem div_le_iff {a b c : R} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne : c ≠ 0 := fun h0 => lt_irrefl 0 (by rw [h0] at hc; exact hc)
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rwa [div_mul_cancel hne] at this
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel hne, mul_one] at this
    exact this

theorem tendstoR_le {u v : Nat → R} {L1 L2 : R}
    (hu : TendstoR u L1) (hv : TendstoR v L2) (hle : ∀ n, u n ≤ v n) : L1 ≤ L2 := by
  rw [le_iff_not_lt]; intro hlt
  have hdiff : 0 < L1 - L2 := by
    have := add_lt_add_left hlt (-L2)
    rw [neg_add_cancel, add_comm (-L2) L1] at this; exact this
  have hε := half_pos hdiff
  rcases hu _ hε with ⟨N1, hN1⟩
  rcases hv _ hε with ⟨N2, hN2⟩
  let N := Nat.max N1 N2
  have h1 := (abs_le.mp (le_of_lt (hN1 N (Nat.le_max_left _ _)))).1
  have h2 := (abs_le.mp (le_of_lt (hN2 N (Nat.le_max_right _ _)))).2
  -- -(L1 - L2)/2 ≤ u N - L1  and  v N - L2 ≤ (L1 - L2)/2  and  u N ≤ v N
  have huN : L1 - (L1 - L2) / 2 ≤ u N := by
    have := add_le_add_left h1 L1
    have hr : L1 + (u N - L1) = u N := by
      simp only [sub_eq_add_neg]; rw [add_comm (u N), ← add_assoc, add_neg_cancel, zero_add]
    rwa [hr] at this
  have hvN : v N ≤ L2 + (L1 - L2) / 2 := by
    have := add_le_add_left h2 L2
    have hl : L2 + (v N - L2) = v N := by
      simp only [sub_eq_add_neg]; rw [add_comm (v N), ← add_assoc, add_neg_cancel, zero_add]
    rwa [hl] at this
  -- Actually strictly < because hN1, hN2 are strict!
  have huN_lt : L1 - (L1 - L2) / 2 < u N := by
    have hlt1 := hN1 N (Nat.le_max_left _ _)
    have hneg_lt : -((L1 - L2) / 2) < u N - L1 := by
      have h3 := lt_of_le_of_lt (neg_le_abs_self (u N - L1)) hlt1
      have h4 := add_lt_add_left h3 ((u N - L1) + -((L1 - L2) / 2))
      have hl' : (u N - L1) + -((L1 - L2) / 2) + -(u N - L1) = -((L1 - L2) / 2) := by
        rw [add_comm (u N - L1), add_assoc, add_neg_cancel, add_zero]
      have hr' : (u N - L1) + -((L1 - L2) / 2) + (L1 - L2) / 2 = u N - L1 := by
        rw [add_assoc, neg_add_cancel, add_zero]
      rwa [hl', hr'] at h4
    have := add_lt_add_left hneg_lt L1
    have hr : L1 + (u N - L1) = u N := by
      simp only [sub_eq_add_neg]; rw [add_comm (u N), ← add_assoc, add_neg_cancel, zero_add]
    rwa [hr] at this
  have hvN_lt : v N < L2 + (L1 - L2) / 2 := by
    have hlt2 := lt_of_le_of_lt (le_abs_self (v N - L2)) (hN2 N (Nat.le_max_right _ _))
    have := add_lt_add_left hlt2 L2
    have hl : L2 + (v N - L2) = v N := by
      simp only [sub_eq_add_neg]; rw [add_comm (v N), ← add_assoc, add_neg_cancel, zero_add]
    rwa [hl] at this
  have hmid : L2 + (L1 - L2) / 2 = L1 - (L1 - L2) / 2 := by
    have hadd : (L2 + (L1 - L2) / 2) + (L1 - L2) / 2 = L1 := by
      rw [add_assoc, half_add_half]; simp only [sub_eq_add_neg]
      rw [add_comm L1, ← add_assoc, add_neg_cancel, zero_add]
    calc L2 + (L1 - L2) / 2
        = (L2 + (L1 - L2) / 2) + ((L1 - L2) / 2 + -((L1 - L2) / 2)) := by rw [add_neg_cancel, add_zero]
      _ = ((L2 + (L1 - L2) / 2) + (L1 - L2) / 2) + -((L1 - L2) / 2) := (add_assoc _ _ _).symm
      _ = L1 - (L1 - L2) / 2 := by rw [hadd]; rfl
  rw [← hmid] at huN_lt
  exact lt_irrefl _ (lt_trans (lt_of_lt_of_le huN_lt (hle N)) hvN_lt)

theorem tendstoR_const (c : R) : TendstoR (fun _ => c) c :=
  fun ε hε => ⟨0, fun _ _ => by rw [sub_self, abs_zero]; exact hε⟩

theorem tendstoR_add {u v : Nat → R} {L1 L2 : R}
    (hu : TendstoR u L1) (hv : TendstoR v L2) :
    TendstoR (fun n => u n + v n) (L1 + L2) := fun ε hε => by
  rcases hu (ε / 2) (half_pos hε) with ⟨N1, hN1⟩
  rcases hv (ε / 2) (half_pos hε) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have heq : (u n + v n) - (L1 + L2) = (u n - L1) + (v n - L2) := by
    simp only [sub_eq_add_neg]; rw [neg_add]
    calc (u n + v n) + ((-L1) + (-L2))
        = u n + (v n + ((-L1) + (-L2))) := add_assoc _ _ _
      _ = u n + (((-L1) + v n) + (-L2)) := by rw [← add_assoc (v n), add_comm (v n) (-L1)]
      _ = (u n + (-L1)) + (v n + (-L2)) := by rw [add_assoc (-L1), ← add_assoc (u n)]
  rw [heq]
  have hsum := add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                          (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [half_add_half] at hsum
  exact lt_of_le_of_lt (abs_add_le _ _) hsum

theorem tendstoR_mul {u v : Nat → R} {L1 L2 : R}
    (hu : TendstoR u L1) (hv : TendstoR v L2) :
    TendstoR (fun n => u n * v n) (L1 * L2) := fun ε hε => by
  have hB1 : 0 < abs L1 + 1 := lt_of_le_of_lt (abs_nonneg L1) (by
    have := add_lt_add_left zero_lt_one (abs L1); rwa [add_zero] at this)
  have hB2 : 0 < abs L2 + 1 := lt_of_le_of_lt (abs_nonneg L2) (by
    have := add_lt_add_left zero_lt_one (abs L2); rwa [add_zero] at this)
  rcases hu (ε / 2 / (abs L2 + 1)) (div_pos (half_pos hε) hB2) with ⟨N1, hN1⟩
  rcases hv (ε / 2 / (abs L1 + 1)) (div_pos (half_pos hε) hB1) with ⟨N2, hN2⟩
  rcases hv 1 zero_lt_one with ⟨N3, hN3⟩
  refine ⟨Nat.max N1 (Nat.max N2 N3), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hv_bd : abs (v n) ≤ abs L2 + 1 := by
    have htri := abs_sub_le (v n) L2 0
    have hs1 : v n - 0 = v n := by simp only [sub_eq_add_neg]; rw [neg_zero, add_zero]
    have hs2 : L2 - 0 = L2 := by simp only [sub_eq_add_neg]; rw [neg_zero, add_zero]
    rw [hs1, hs2] at htri
    exact le_trans htri (by rw [add_comm (abs L2) 1]; exact add_le_add_right (le_of_lt (hN3 n hn3)) _)
  have hsplit : u n * v n - L1 * L2 = (u n - L1) * v n + L1 * (v n - L2) := by
    simp only [sub_eq_add_neg]; rw [right_distrib, left_distrib, neg_mul, mul_neg]
    calc u n * v n + -(L1 * L2)
        = u n * v n + ((-(L1 * v n) + L1 * v n) + -(L1 * L2)) := by rw [neg_add_cancel, zero_add]
      _ = (u n * v n + -(L1 * v n)) + (L1 * v n + -(L1 * L2)) := by rw [add_assoc, ← add_assoc (u n * v n)]
  rw [hsplit]
  have ht1 : abs ((u n - L1) * v n) < ε / 2 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hv_bd (abs_nonneg (u n - L1))
    have h2 := mul_lt_mul_of_pos_right (hN1 n hn1) hB2
    have hne : abs L2 + 1 ≠ 0 := fun h0 => lt_irrefl 0 (by rw [h0] at hB2; exact hB2)
    rw [div_mul_cancel hne] at h2
    exact lt_of_le_of_lt h1 h2
  have ht2 : abs (L1 * (v n - L2)) < ε / 2 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_right (show abs L1 ≤ abs L1 + 1 by
      have := add_le_add_left (le_of_lt zero_lt_one) (abs L1); rwa [add_zero] at this) (abs_nonneg (v n - L2))
    have h2 := mul_lt_mul_of_pos_left (hN2 n hn2) hB1
    have hne : abs L1 + 1 ≠ 0 := fun h0 => lt_irrefl 0 (by rw [h0] at hB1; exact hB1)
    rw [mul_comm (abs L1 + 1) (ε / 2 / (abs L1 + 1)), div_mul_cancel hne] at h2
    exact lt_of_le_of_lt h1 h2
  have hsum := add_lt_add ht1 ht2
  rw [half_add_half] at hsum
  exact lt_of_le_of_lt (abs_add_le _ _) hsum

-- Monotone nondecreasing bounded sequence is Cauchy!
theorem monotone_bounded_cauchy (u : Nat → R) (B : R)
    (hmono : ∀ n, u n ≤ u (n + 1)) (hbdd : ∀ n, u n ≤ B) : IsCauchyR u := by
  have hmono_le : ∀ m n, m ≤ n → u m ≤ u n := by
    intro m n hmn
    induction n with
    | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm; exact le_refl _
    | succ n ih =>
      by_cases h : m ≤ n
      · exact le_trans (ih h) (hmono n)
      · have heq : m = n + 1 := by omega
        subst heq; exact le_refl _
  intro ε hε
  exact Classical.byContradiction fun hnot => by
    -- If not Cauchy, we can recursively pick n_0 < n_1 < ... with u(n_{k+1}) - u(n_k) ≥ ε
    have hstep : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ ε ≤ u k - u N := by
      intro N
      exact Classical.byContradiction fun hno => hnot ⟨N, fun m n hm hn => by
        have hlt : ∀ j, N ≤ j → u j - u N < ε := fun j hj =>
          lt_iff_not_le.mpr fun hge => hno ⟨j, hj, hge⟩
        rcases Nat.le_total m n with hmn | hnm
        · have h1 : 0 ≤ u n - u m := by
            have := add_le_add_right (hmono_le m n hmn) (-u m)
            rwa [add_neg_cancel] at this
          rw [abs_sub_comm, abs_of_nonneg h1]
          have h2 : u n - u m ≤ u n - u N := by
            simp only [sub_eq_add_neg]; exact add_le_add_left (neg_le_neg (hmono_le N m hm)) (u n)
          exact lt_of_le_of_lt h2 (hlt n hn)
        · have h1 : 0 ≤ u m - u n := by
            have := add_le_add_right (hmono_le n m hnm) (-u n)
            rwa [add_neg_cancel] at this
          rw [abs_of_nonneg h1]
          have h2 : u m - u n ≤ u m - u N := by
            simp only [sub_eq_add_neg]; exact add_le_add_left (neg_le_neg (hmono_le N n hn)) (u m)
          exact lt_of_le_of_lt h2 (hlt m hm)⟩
    let idx : Nat → Nat := Nat.rec 0 (fun _ prev => Classical.choose (hstep prev))
    have hgrow : ∀ k : Nat, u 0 + ofNat k * ε ≤ u (idx k) := by
      intro k
      induction k with
      | zero => change u 0 + 0 * ε ≤ u 0; rw [zero_mul, add_zero]; exact le_refl _
      | succ k ih =>
        have hspec := (Classical.choose_spec (hstep (idx k))).2
        change ε ≤ u (idx (k + 1)) - u (idx k) at hspec
        have h1 : u (idx k) + ε ≤ u (idx (k + 1)) := by
          have := add_le_add_left hspec (u (idx k))
          have hr : u (idx k) + (u (idx (k + 1)) - u (idx k)) = u (idx (k + 1)) := by
            simp only [sub_eq_add_neg]; rw [add_comm (u (idx (k + 1))), ← add_assoc, add_neg_cancel, zero_add]
          rwa [hr] at this
        have h2 : u 0 + ofNat (k + 1) * ε = (u 0 + ofNat k * ε) + ε := by
          rw [ofNat_add, right_distrib, ofNat_one, one_mul, add_assoc]
        rw [h2]; exact le_trans (add_le_add_right ih ε) h1
    rcases archimedean ((B - u 0) / ε) with ⟨K, hK⟩
    have hmul := mul_lt_mul_of_pos_right hK hε
    have hne : ε ≠ 0 := fun h0 => lt_irrefl 0 (by rw [h0] at hε; exact hε)
    rw [div_mul_cancel hne] at hmul
    have hltB : B < u 0 + ofNat K * ε := by
      have := add_lt_add_left hmul (u 0)
      have hl : u 0 + (B - u 0) = B := by
        simp only [sub_eq_add_neg]; rw [add_comm B, ← add_assoc, add_neg_cancel, zero_add]
      rwa [hl] at this
    exact lt_irrefl B (lt_of_lt_of_le hltB (le_trans (hgrow K) (hbdd (idx K))))

-- Square root via bisection on [0, x + 1]
noncomputable def sqrtInterval (x : R) : Nat → R × R
  | 0 => (0, x + 1)
  | n + 1 =>
    let p := sqrtInterval x n
    let m := (p.1 + p.2) / 2
    @ite _ (m * m ≤ x) (Classical.propDecidable _) (m, p.2) (p.1, m)

theorem sqrtInterval_inv {x : R} (hx : 0 ≤ x) (n : Nat) :
    let p := sqrtInterval x n
    0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 * p.1 ≤ x ∧ x ≤ p.2 * p.2 ∧
    (p.2 - p.1) * rpow 2 n = x + 1 := by
  induction n with
  | zero =>
    dsimp only [sqrtInterval, rpow]
    have hx1 : 0 ≤ x + 1 := add_le_add hx (le_of_lt zero_lt_one) |> fun h => by rwa [zero_add] at h
    have hsub : x + 1 - 0 = x + 1 := by simp only [sub_eq_add_neg]; rw [neg_zero, add_zero]
    refine ⟨le_refl 0, hx1, ?_, ?_, ?_⟩
    · rw [zero_mul]; exact hx
    · have h1 : (x + 1) * (x + 1) = ((x * x + x) + x) + 1 := by
        rw [right_distrib, left_distrib, left_distrib, mul_one, one_mul, mul_one, ← add_assoc]
      have hxx : 0 ≤ x * x := mul_nonneg hx hx
      have h2 : x ≤ x * x + x := by
        have := add_le_add_right hxx x; rwa [zero_add] at this
      have h3 : x * x + x ≤ (x * x + x) + x := by
        have := add_le_add_left hx (x * x + x); rwa [add_zero] at this
      have h4 : (x * x + x) + x ≤ ((x * x + x) + x) + 1 := by
        have := add_le_add_left (le_of_lt zero_lt_one) ((x * x + x) + x); rwa [add_zero] at this
      rw [h1]; exact le_trans h2 (le_trans h3 h4)
    · rw [hsub, mul_one]
  | succ n ih =>
    rcases ih with ⟨ha0, hab, ha2, hb2, hlen⟩
    dsimp only [sqrtInterval]
    let a := (sqrtInterval x n).1
    let b := (sqrtInterval x n).2
    let m := (a + b) / 2
    have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by decide)
    have h2ne : (2 : R) ≠ 0 := fun h0 => lt_irrefl 0 (by rw [h0] at h2pos; exact h2pos)
    have ham : a ≤ m := by
      apply (le_div_iff h2pos).mpr
      have h2a : a * 2 = a + a := by
        have h11 : (2 : R) = 1 + 1 := by
          change ofNat (1 + 1) = 1 + 1; rw [ofNat_add]; rfl
        rw [h11, left_distrib, mul_one]
      rw [h2a]; exact add_le_add_left hab a
    have hmb : m ≤ b := by
      apply (div_le_iff h2pos).mpr
      have h2b : b * 2 = b + b := by
        have h11 : (2 : R) = 1 + 1 := by
          change ofNat (1 + 1) = 1 + 1; rw [ofNat_add]; rfl
        rw [h11, left_distrib, mul_one]
      rw [h2b]; exact add_le_add_right hab b
    have hbm : (b - m) * 2 = b - a := by
      have hm2 : m * 2 = a + b := div_mul_cancel h2ne
      have h2b : b * 2 = b + b := by
        have h11 : (2 : R) = 1 + 1 := by change ofNat (1 + 1) = 1 + 1; rw [ofNat_add]; rfl
        rw [h11, left_distrib, mul_one]
      simp only [sub_eq_add_neg]; rw [right_distrib, neg_mul, hm2, h2b, neg_add]
      calc (b + b) + ((-a) + (-b)) = b + (b + ((-b) + (-a))) := by rw [add_assoc, add_comm (-a) (-b)]
        _ = b + ((b + (-b)) + (-a)) := by rw [← add_assoc b (-b)]
        _ = b + (-a) := by rw [add_neg_cancel, zero_add]
    have hma : (m - a) * 2 = b - a := by
      have hm2 : m * 2 = a + b := div_mul_cancel h2ne
      have h2a : a * 2 = a + a := by
        have h11 : (2 : R) = 1 + 1 := by change ofNat (1 + 1) = 1 + 1; rw [ofNat_add]; rfl
        rw [h11, left_distrib, mul_one]
      simp only [sub_eq_add_neg]; rw [right_distrib, neg_mul, hm2, h2a, neg_add]
      calc (a + b) + ((-a) + (-a)) = b + (a + ((-a) + (-a))) := by rw [add_comm a b, add_assoc]
        _ = b + ((a + (-a)) + (-a)) := by rw [← add_assoc a (-a)]
        _ = b + (-a) := by rw [add_neg_cancel, zero_add]
    split
    · next hle =>
      refine ⟨le_trans ha0 ham, hmb, hle, hb2, ?_⟩
      rw [rpow_succ, mul_comm (rpow 2 n) 2, ← mul_assoc, hbm, hlen]
    · next hgt =>
      refine ⟨ha0, ham, ha2, le_of_lt (lt_iff_not_le.mpr hgt), ?_⟩
      rw [rpow_succ, mul_comm (rpow 2 n) 2, ← mul_assoc, hma, hlen]

theorem sqrtInterval_mono {x : R} (hx : 0 ≤ x) (n : Nat) :
    (sqrtInterval x n).1 ≤ (sqrtInterval x (n + 1)).1 := by
  rcases sqrtInterval_inv hx n with ⟨_, hab, _, _, _⟩
  dsimp only [sqrtInterval]
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by decide)
  split
  · apply (le_div_iff h2pos).mpr
    have h11 : (2 : R) = 1 + 1 := by change ofNat (1 + 1) = 1 + 1; rw [ofNat_add]; rfl
    rw [h11, left_distrib, mul_one]; exact add_le_add_left hab _
  · exact le_refl _

noncomputable def sqrt (x : R) : R :=
  @dite _ (0 ≤ x) (Classical.propDecidable _)
    (fun hx => rlim (fun n => (sqrtInterval x n).1)
      (monotone_bounded_cauchy (fun n => (sqrtInterval x n).1) (x + 1)
        (sqrtInterval_mono hx)
        (fun n => by
          have h := sqrtInterval_inv hx n
          have hle : (sqrtInterval x n).2 ≤ x + 1 := by
            clear h
            induction n with
            | zero => exact le_refl _
            | succ k ih =>
              rcases sqrtInterval_inv hx k with ⟨_, hab, _, _, _⟩
              dsimp only [sqrtInterval]
              split
              · exact ih
              · have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by decide)
                have hmb : ((sqrtInterval x k).1 + (sqrtInterval x k).2) / 2 ≤ (sqrtInterval x k).2 := by
                  apply (div_le_iff h2pos).mpr
                  have h11 : (2 : R) = 1 + 1 := by change ofNat (1 + 1) = 1 + 1; rw [ofNat_add]; rfl
                  rw [h11, left_distrib, mul_one]; exact add_le_add_right hab _
                exact le_trans hmb ih
          exact le_trans h.2.1 hle)))
    (fun _ => 0)

theorem sqrt_nonneg (x : R) : 0 ≤ sqrt x := by
  unfold sqrt; split
  · next hx =>
    exact tendstoR_le (tendstoR_const 0) (tendsto_rlim _ _) (fun n => (sqrtInterval_inv hx n).1)
  · exact le_refl 0

theorem sqrt_mul_self {x : R} (hx : 0 ≤ x) : sqrt x * sqrt x = x := by
  have hcau : IsCauchyR (fun n => (sqrtInterval x n).1) :=
    monotone_bounded_cauchy (fun n => (sqrtInterval x n).1) (x + 1) (sqrtInterval_mono hx) (fun n => by
      have h := sqrtInterval_inv hx n
      have hle : (sqrtInterval x n).2 ≤ x + 1 := by
        clear h
        induction n with
        | zero => exact le_refl _
        | succ k ih =>
          rcases sqrtInterval_inv hx k with ⟨_, hab, _, _, _⟩
          dsimp only [sqrtInterval]
          split
          · exact ih
          · have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by decide)
            have hmb : ((sqrtInterval x k).1 + (sqrtInterval x k).2) / 2 ≤ (sqrtInterval x k).2 := by
              apply (div_le_iff h2pos).mpr
              have h11 : (2 : R) = 1 + 1 := by change ofNat (1 + 1) = 1 + 1; rw [ofNat_add]; rfl
              rw [h11, left_distrib, mul_one]; exact add_le_add_right hab _
            exact le_trans hmb ih
      exact le_trans h.2.1 hle)
  have hdef : sqrt x = rlim (fun n => (sqrtInterval x n).1) hcau := by
    unfold sqrt; rw [dite_eq_left_of_eq_true (eq_true hx)]
  rw [hdef]
  let s := rlim (fun n => (sqrtInterval x n).1) hcau
  have ha_tend : TendstoR (fun n => (sqrtInterval x n).1) s := tendsto_rlim _ hcau
  have hb_tend : TendstoR (fun n => (sqrtInterval x n).2) s := by
    intro ε hε
    rcases ha_tend (ε / 2) (half_pos hε) with ⟨N1, hN1⟩
    rcases archimedean ((x + 1) / (ε / 2)) with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have htri := abs_sub_le (sqrtInterval x n).2 (sqrtInterval x n).1 s
    have hinv := sqrtInterval_inv hx n
    have hdiff_nn : 0 ≤ (sqrtInterval x n).2 - (sqrtInterval x n).1 := by
      have := add_le_add_right hinv.2.1 (-(sqrtInterval x n).1)
      rwa [add_neg_cancel] at this
    rw [abs_of_nonneg hdiff_nn] at htri
    have h2n_gt : ofNat N2 < rpow 2 n := by
      change ofNat N2 < rpow (ofNat 2) n
      rw [rpow_ofNat]
      have hpow : N2 < 2 ^ n := by
        have h1 : n + 1 ≤ 2 ^ n := nat_le_two_pow n
        omega
      have hltQ : Q.ofNat N2 < Q.ofNat (2 ^ n) := by
        have helper : ∀ a b : Nat, a < b → Q.ofNat a < Q.ofNat b := fun a b hab => by
          rw [Q.lt_iff_not_le]; intro hle
          change PreQ.le (PreQ.ofInt b) (PreQ.ofInt a) at hle
          unfold PreQ.le PreQ.ofInt at hle; dsimp only at hle; omega
        exact helper N2 (2 ^ n) hpow
      exact ofQ_lt_iff.mpr hltQ
    have h2n_pos : (0 : R) < rpow 2 n := rpow_pos (ofNat_pos (show 0 < 2 by decide)) n
    have h2n_ne : rpow 2 n ≠ 0 := fun h0 => lt_irrefl 0 (by rw [h0] at h2n_pos; exact h2n_pos)
    have hlt_x1 : (x + 1) / (ε / 2) < rpow 2 n := lt_trans hN2 h2n_gt
    have hmul := mul_lt_mul_of_pos_right hlt_x1 (half_pos hε)
    have hε2_ne : ε / 2 ≠ 0 := fun h0 => lt_irrefl 0 (by have hp := half_pos hε; rw [h0] at hp; exact hp)
    rw [div_mul_cancel hε2_ne] at hmul
    rw [← hinv.2.2.2.2] at hmul
    have hdiff_lt : (sqrtInterval x n).2 - (sqrtInterval x n).1 < ε / 2 := by
      have h1 := mul_lt_mul_of_pos_right hmul (inv_pos h2n_pos)
      rw [mul_assoc, mul_inv_cancel h2n_ne, mul_one, mul_comm (rpow 2 n), mul_assoc,
          mul_inv_cancel h2n_ne, mul_one] at h1
      exact h1
    have hsum := add_lt_add hdiff_lt (hN1 n hn1)
    rw [half_add_half] at hsum
    exact lt_of_le_of_lt htri hsum
  have hle1 : s * s ≤ x :=
    tendstoR_le (tendstoR_mul ha_tend ha_tend) (tendstoR_const x) (fun n => (sqrtInterval_inv hx n).2.2.1)
  have hle2 : x ≤ s * s :=
    tendstoR_le (tendstoR_const x) (tendstoR_mul hb_tend hb_tend) (fun n => (sqrtInterval_inv hx n).2.2.2.1)
  exact le_antisymm hle1 hle2

theorem sqrt_sq {x : R} (hx : 0 ≤ x) : sqrt (x * x) = x := by
  have hsq : sqrt (x * x) * sqrt (x * x) = x * x := sqrt_mul_self (mul_nonneg hx hx)
  have hs0 : 0 ≤ sqrt (x * x) := sqrt_nonneg (x * x)
  rcases lt_trichotomy (sqrt (x * x)) x with hlt | heq | hgt
  · have h1 := mul_lt_mul_of_pos_left hlt (lt_of_le_of_lt hs0 hlt)
    have h2 := mul_le_mul_of_nonneg_right (le_of_lt hlt) hs0
    exact absurd hsq (fun h => lt_irrefl _ (h ▸ lt_of_le_of_lt h2 h1))
  · exact heq
  · have h1 := mul_lt_mul_of_pos_left hgt (lt_of_le_of_lt hx hgt)
    have h2 := mul_le_mul_of_nonneg_right (le_of_lt hgt) hx
    exact absurd (by have hlt3 := lt_of_le_of_lt h2 h1; rwa [hsq] at hlt3) (lt_irrefl (x * x))

theorem sqrt_le_sqrt {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) : sqrt x ≤ sqrt y := by
  have hy : 0 ≤ y := le_trans hx hxy
  rw [le_iff_not_lt]; intro hgt
  have hs0 : 0 ≤ sqrt y := sqrt_nonneg y
  have h1 := mul_lt_mul_of_pos_left hgt (lt_of_le_of_lt hs0 hgt)
  have h2 := mul_le_mul_of_nonneg_right (le_of_lt hgt) hs0
  have hsq_lt : sqrt y * sqrt y < sqrt x * sqrt x := lt_of_le_of_lt h2 h1
  rw [sqrt_mul_self hy, sqrt_mul_self hx] at hsq_lt
  exact lt_irrefl x (lt_of_le_of_lt hxy hsq_lt)

theorem sqrt_mul {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : sqrt (x * y) = sqrt x * sqrt y := by
  have hnn : 0 ≤ sqrt x * sqrt y := mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)
  have hsq : (sqrt x * sqrt y) * (sqrt x * sqrt y) = x * y := by
    calc (sqrt x * sqrt y) * (sqrt x * sqrt y)
        = (sqrt x * sqrt x) * (sqrt y * sqrt y) := by
          rw [mul_assoc, ← mul_assoc (sqrt y), mul_comm (sqrt y) (sqrt x), mul_assoc (sqrt x), ← mul_assoc]
      _ = x * y := by rw [sqrt_mul_self hx, sqrt_mul_self hy]
  rw [← hsq, sqrt_sq hnn]

end R

/-! ## Section 4: Complex Numbers `C` -/

structure C where
  re : R
  im : R

namespace C

def ofR (x : R) : C := ⟨x, 0⟩
def ofNat (n : Nat) : C := ofR (R.ofNat n)
def zero : C := ⟨0, 0⟩
def one : C := ⟨1, 0⟩
def I : C := ⟨0, 1⟩

def add (z w : C) : C := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : C) : C := ⟨-z.re, -z.im⟩
def sub (z w : C) : C := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : C) : C := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : C) : C := ⟨z.re, -z.im⟩
def normSq (z : C) : R := z.re * z.re + z.im * z.im
noncomputable def cabs (z : C) : R := R.sqrt (normSq z)

instance : Zero C := ⟨zero⟩
instance : One C := ⟨one⟩
instance : Add C := ⟨add⟩
instance : Neg C := ⟨neg⟩
instance : Sub C := ⟨sub⟩
instance : Mul C := ⟨mul⟩
instance (n : Nat) : OfNat C n := ⟨ofNat n⟩

theorem ext {z w : C} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

theorem add_comm (z w : C) : z + w = w + z :=
  ext (R.add_comm _ _) (R.add_comm _ _)

theorem add_assoc (a b c : C) : a + b + c = a + (b + c) :=
  ext (R.add_assoc _ _ _) (R.add_assoc _ _ _)

theorem zero_add (z : C) : 0 + z = z :=
  ext (R.zero_add _) (R.zero_add _)

theorem add_zero (z : C) : z + 0 = z :=
  ext (R.add_zero _) (R.add_zero _)

theorem add_neg_cancel (z : C) : z + (-z) = 0 :=
  ext (R.add_neg_cancel _) (R.add_neg_cancel _)

theorem neg_add_cancel (z : C) : (-z) + z = 0 := by rw [add_comm, add_neg_cancel]
theorem sub_eq_add_neg (z w : C) : z - w = z + (-w) := rfl
theorem sub_self (z : C) : z - z = 0 := add_neg_cancel z

theorem mul_comm (z w : C) : z * w = w * z := by
  apply ext
  · change z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [R.mul_comm z.re w.re, R.mul_comm z.im w.im]
  · change z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [R.mul_comm z.re w.im, R.mul_comm z.im w.re, R.add_comm]

theorem one_mul (z : C) : 1 * z = z := by
  apply ext
  · change 1 * z.re - 0 * z.im = z.re
    simp only [R.sub_eq_add_neg]; rw [R.one_mul, R.zero_mul, R.neg_zero, R.add_zero]
  · change 1 * z.im + 0 * z.re = z.im
    rw [R.one_mul, R.zero_mul, R.add_zero]

theorem mul_one (z : C) : z * 1 = z := by rw [mul_comm, one_mul]
theorem zero_mul (z : C) : 0 * z = 0 := by
  apply ext
  · change 0 * z.re - 0 * z.im = 0
    simp only [R.sub_eq_add_neg]; rw [R.zero_mul, R.zero_mul, R.neg_zero, R.add_zero]
  · change 0 * z.im + 0 * z.re = 0
    rw [R.zero_mul, R.zero_mul, R.add_zero]
theorem mul_zero (z : C) : z * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : C) : a * (b + c) = a * b + a * c := by
  apply ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
           (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    simp only [R.sub_eq_add_neg]; rw [R.left_distrib, R.left_distrib, R.neg_add]
    calc (a.re * b.re + a.re * c.re) + (-(a.im * b.im) + -(a.im * c.im))
        = a.re * b.re + (a.re * c.re + (-(a.im * b.im) + -(a.im * c.im))) := R.add_assoc _ _ _
      _ = a.re * b.re + ((-(a.im * b.im) + a.re * c.re) + -(a.im * c.im)) := by
          rw [← R.add_assoc (a.re * c.re), R.add_comm (a.re * c.re)]
      _ = (a.re * b.re + -(a.im * b.im)) + (a.re * c.re + -(a.im * c.im)) := by
          rw [R.add_assoc (-(a.im * b.im)), ← R.add_assoc (a.re * b.re)]
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
           (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [R.left_distrib, R.left_distrib]
    calc (a.re * b.im + a.re * c.im) + (a.im * b.re + a.im * c.re)
        = a.re * b.im + (a.re * c.im + (a.im * b.re + a.im * c.re)) := R.add_assoc _ _ _
      _ = a.re * b.im + ((a.im * b.re + a.re * c.im) + a.im * c.re) := by
          rw [← R.add_assoc (a.re * c.im), R.add_comm (a.re * c.im)]
      _ = (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re) := by
          rw [R.add_assoc (a.im * b.re), ← R.add_assoc (a.re * b.im)]

theorem right_distrib (a b c : C) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : C) : a * b * c = a * (b * c) := by
  apply ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
           a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    simp only [R.sub_eq_add_neg]
    rw [R.right_distrib, R.right_distrib, R.left_distrib, R.left_distrib,
        R.neg_mul, R.mul_neg, R.neg_add, R.neg_add,
        R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc]
    -- Both sides are a.re*b.re*c.re + -(a.im*b.im*c.re) + -(a.re*b.im*c.im) + -(a.im*b.re*c.im)
    calc (a.re * (b.re * c.re) + -(a.im * (b.im * c.re))) + (-(a.re * (b.im * c.im)) + -(a.im * (b.re * c.im)))
        = a.re * (b.re * c.re) + (-(a.im * (b.im * c.re)) + (-(a.re * (b.im * c.im)) + -(a.im * (b.re * c.im)))) := R.add_assoc _ _ _
      _ = a.re * (b.re * c.re) + ((-(a.re * (b.im * c.im)) + -(a.im * (b.im * c.re))) + -(a.im * (b.re * c.im))) := by
          rw [← R.add_assoc (-(a.im * (b.im * c.re))), R.add_comm (-(a.im * (b.im * c.re)))]
      _ = (a.re * (b.re * c.re) + -(a.re * (b.im * c.im))) + (-(a.im * (b.re * c.im)) + -(a.im * (b.im * c.re))) := by
          rw [R.add_assoc (-(a.re * (b.im * c.im))), ← R.add_assoc (a.re * (b.re * c.re)),
              R.add_comm (-(a.im * (b.im * c.re)))]
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
           a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    simp only [R.sub_eq_add_neg]
    rw [R.right_distrib, R.right_distrib, R.left_distrib, R.left_distrib,
        R.neg_mul, R.mul_neg, R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc]
    calc (a.re * (b.re * c.im) + -(a.im * (b.im * c.im))) + (a.re * (b.im * c.re) + a.im * (b.re * c.re))
        = a.re * (b.re * c.im) + (-(a.im * (b.im * c.im)) + (a.re * (b.im * c.re) + a.im * (b.re * c.re))) := R.add_assoc _ _ _
      _ = a.re * (b.re * c.im) + ((a.re * (b.im * c.re) + -(a.im * (b.im * c.im))) + a.im * (b.re * c.re)) := by
          rw [← R.add_assoc (-(a.im * (b.im * c.im))), R.add_comm (-(a.im * (b.im * c.im)))]
      _ = (a.re * (b.re * c.im) + a.re * (b.im * c.re)) + (a.im * (b.re * c.re) + -(a.im * (b.im * c.im))) := by
          rw [R.add_assoc (a.re * (b.im * c.re)), ← R.add_assoc (a.re * (b.re * c.im)),
              R.add_comm (-(a.im * (b.im * c.im)))]

theorem mul_neg (z w : C) : z * (-w) = -(z * w) := by
  have h : z * w + z * (-w) = 0 := by rw [← left_distrib, add_neg_cancel, mul_zero]
  calc z * (-w) = (-(z * w) + z * w) + z * (-w) := by rw [neg_add_cancel, zero_add]
    _ = -(z * w) + (z * w + z * (-w)) := add_assoc _ _ _
    _ = -(z * w) := by rw [h, add_zero]

theorem neg_mul (z w : C) : (-z) * w = -(z * w) := by rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg (z : C) : -(-z) = z := ext (R.neg_neg _) (R.neg_neg _)
theorem neg_add (z w : C) : -(z + w) = (-z) + (-w) := ext (R.neg_add _ _) (R.neg_add _ _)

theorem ofR_add (x y : R) : ofR (x + y) = ofR x + ofR y := ext rfl (R.add_zero 0).symm
theorem ofR_mul (x y : R) : ofR (x * y) = ofR x * ofR y := by
  apply ext
  · change x * y = x * y - 0 * 0; simp only [R.sub_eq_add_neg]; rw [R.zero_mul, R.neg_zero, R.add_zero]
  · change 0 = x * 0 + 0 * y; rw [R.mul_zero, R.zero_mul, R.add_zero]
theorem ofR_neg (x : R) : ofR (-x) = -ofR x := ext rfl R.neg_zero.symm

def cpow (z : C) : Nat → C
  | 0 => 1
  | n + 1 => cpow z n * z

theorem cpow_zero (z : C) : cpow z 0 = 1 := rfl
theorem cpow_succ (z : C) (n : Nat) : cpow z (n + 1) = cpow z n * z := rfl

theorem normSq_nonneg (z : C) : 0 ≤ normSq z := by
  have hsq : ∀ r : R, 0 ≤ r * r := fun r => by
    rcases R.le_total 0 r with h | h
    · exact R.mul_nonneg h h
    · have hnr : 0 ≤ -r := by have := R.neg_le_neg h; rwa [R.neg_zero] at this
      have := R.mul_nonneg hnr hnr
      rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
  exact R.add_le_add (hsq z.re) (hsq z.im) |> fun h => by rwa [R.add_zero] at h

theorem normSq_mul (z w : C) : normSq (z * w) = normSq z * normSq w := by
  unfold normSq
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
         (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
         (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  let a := z.re; let b := z.im; let c := w.re; let d := w.im
  -- (ac - bd)^2 + (ad + bc)^2 = a^2c^2 + b^2d^2 + a^2d^2 + b^2c^2
  have h1 : (a * c - b * d) * (a * c - b * d) =
      (a * a) * (c * c) + (b * b) * (d * d) + (-(a * b * c * d) + -(a * b * c * d)) := by
    simp only [R.sub_eq_add_neg]
    rw [R.right_distrib, R.left_distrib, R.left_distrib, R.neg_mul, R.mul_neg, R.neg_mul, R.mul_neg, R.neg_neg]
    have e1 : (a * c) * (a * c) = (a * a) * (c * c) := by
      rw [R.mul_assoc a c, ← R.mul_assoc c a, R.mul_comm c a, R.mul_assoc a c, ← R.mul_assoc]
    have e2 : (b * d) * (b * d) = (b * b) * (d * d) := by
      rw [R.mul_assoc b d, ← R.mul_assoc d b, R.mul_comm d b, R.mul_assoc b d, ← R.mul_assoc]
    have e3 : (a * c) * (b * d) = a * b * c * d := by
      rw [R.mul_assoc a c, ← R.mul_assoc c b, R.mul_comm c b, ← R.mul_assoc a (b * c) d, ← R.mul_assoc a b c]
    have e4 : (b * d) * (a * c) = a * b * c * d := by rw [R.mul_comm, e3]
    rw [e1, e2, e3, e4]
    calc ((a * a) * (c * c) + -(a * b * c * d)) + (-(a * b * c * d) + (b * b) * (d * d))
        = (a * a) * (c * c) + (-(a * b * c * d) + (-(a * b * c * d) + (b * b) * (d * d))) := R.add_assoc _ _ _
      _ = (a * a) * (c * c) + ((b * b) * (d * d) + (-(a * b * c * d) + -(a * b * c * d))) := by
          rw [R.add_comm (-(a * b * c * d)) ((b * b) * (d * d)), ← R.add_assoc (-(a * b * c * d)),
              R.add_comm (-(a * b * c * d)) ((b * b) * (d * d)), R.add_assoc ((b * b) * (d * d))]
      _ = (a * a) * (c * c) + (b * b) * (d * d) + (-(a * b * c * d) + -(a * b * c * d)) := (R.add_assoc _ _ _).symm
  have h2 : (a * d + b * c) * (a * d + b * c) =
      (a * a) * (d * d) + (b * b) * (c * c) + (a * b * c * d + a * b * c * d) := by
    rw [R.right_distrib, R.left_distrib, R.left_distrib]
    have e1 : (a * d) * (a * d) = (a * a) * (d * d) := by
      rw [R.mul_assoc a d, ← R.mul_assoc d a, R.mul_comm d a, R.mul_assoc a d, ← R.mul_assoc]
    have e2 : (b * c) * (b * c) = (b * b) * (c * c) := by
      rw [R.mul_assoc b c, ← R.mul_assoc c b, R.mul_comm c b, R.mul_assoc b c, ← R.mul_assoc]
    have e3 : (a * d) * (b * c) = a * b * c * d := by
      rw [R.mul_assoc a d, ← R.mul_assoc d b, R.mul_comm d b, R.mul_assoc b d, R.mul_comm d c, ← R.mul_assoc b c, ← R.mul_assoc a (b * c), ← R.mul_assoc a b c]
    have e4 : (b * c) * (a * d) = a * b * c * d := by rw [R.mul_comm, e3]
    rw [e1, e2, e3, e4]
    calc ((a * a) * (d * d) + a * b * c * d) + (a * b * c * d + (b * b) * (c * c))
        = (a * a) * (d * d) + (a * b * c * d + (a * b * c * d + (b * b) * (c * c))) := R.add_assoc _ _ _
      _ = (a * a) * (d * d) + ((b * b) * (c * c) + (a * b * c * d + a * b * c * d)) := by
          rw [R.add_comm (a * b * c * d) ((b * b) * (c * c)), ← R.add_assoc (a * b * c * d),
              R.add_comm (a * b * c * d) ((b * b) * (c * c)), R.add_assoc ((b * b) * (c * c))]
      _ = (a * a) * (d * d) + (b * b) * (c * c) + (a * b * c * d + a * b * c * d) := (R.add_assoc _ _ _).symm
  rw [h1, h2, R.right_distrib, R.left_distrib, R.left_distrib]
  let X := (a * a) * (c * c) + (b * b) * (d * d)
  let Y := (a * a) * (d * d) + (b * b) * (c * c)
  let T := a * b * c * d + a * b * c * d
  have hnegT : -(a * b * c * d) + -(a * b * c * d) = -T := (R.neg_add _ _).symm
  rw [hnegT]
  have hcancel : (X + (-T)) + (Y + T) = X + Y := by
    calc (X + (-T)) + (Y + T) = X + ((-T) + (Y + T)) := R.add_assoc X (-T) (Y + T)
      _ = X + (Y + ((-T) + T)) := by rw [← R.add_assoc (-T) Y T, R.add_comm (-T) Y, R.add_assoc Y (-T) T]
      _ = X + Y := by rw [R.neg_add_cancel, R.add_zero]
  rw [hcancel]
  calc ((a * a) * (c * c) + (b * b) * (d * d)) + ((a * a) * (d * d) + (b * b) * (c * c))
      = (a * a) * (c * c) + ((b * b) * (d * d) + ((a * a) * (d * d) + (b * b) * (c * c))) := R.add_assoc _ _ _
    _ = (a * a) * (c * c) + (((a * a) * (d * d) + (b * b) * (d * d)) + (b * b) * (c * c)) := by
        rw [← R.add_assoc ((b * b) * (d * d)), R.add_comm ((b * b) * (d * d))]
    _ = ((a * a) * (c * c) + (a * a) * (d * d)) + ((b * b) * (c * c) + (b * b) * (d * d)) := by
        rw [R.add_assoc ((a * a) * (d * d)), ← R.add_assoc ((a * a) * (c * c)), R.add_comm ((b * b) * (d * d))]
    _ = ((a * a) * (c * c) + (b * b) * (c * c)) + ((a * a) * (d * d) + (b * b) * (d * d)) := by
        calc ((a * a) * (c * c) + (a * a) * (d * d)) + ((b * b) * (c * c) + (b * b) * (d * d))
            = (a * a) * (c * c) + ((a * a) * (d * d) + ((b * b) * (c * c) + (b * b) * (d * d))) := R.add_assoc _ _ _
          _ = (a * a) * (c * c) + (((b * b) * (c * c) + (a * a) * (d * d)) + (b * b) * (d * d)) := by
              rw [← R.add_assoc ((a * a) * (d * d)), R.add_comm ((a * a) * (d * d))]
          _ = ((a * a) * (c * c) + (b * b) * (c * c)) + ((a * a) * (d * d) + (b * b) * (d * d)) := by
              rw [R.add_assoc ((b * b) * (c * c)), ← R.add_assoc ((a * a) * (c * c))]
    _ = ((a * a) * (c * c) + (a * a) * (d * d)) + ((b * b) * (c * c) + (b * b) * (d * d)) := by
        calc ((a * a) * (c * c) + (b * b) * (c * c)) + ((a * a) * (d * d) + (b * b) * (d * d))
            = (a * a) * (c * c) + ((b * b) * (c * c) + ((a * a) * (d * d) + (b * b) * (d * d))) := R.add_assoc _ _ _
          _ = (a * a) * (c * c) + (((a * a) * (d * d) + (b * b) * (c * c)) + (b * b) * (d * d)) := by
              rw [← R.add_assoc ((b * b) * (c * c)), R.add_comm ((b * b) * (c * c))]
          _ = ((a * a) * (c * c) + (a * a) * (d * d)) + ((b * b) * (c * c) + (b * b) * (d * d)) := by
              rw [R.add_assoc ((a * a) * (d * d)), ← R.add_assoc ((a * a) * (c * c))]

theorem cabs_nonneg (z : C) : 0 ≤ cabs z := R.sqrt_nonneg _

theorem cabs_mul (z w : C) : cabs (z * w) = cabs z * cabs w := by
  unfold cabs; rw [normSq_mul, R.sqrt_mul (normSq_nonneg z) (normSq_nonneg w)]

theorem cabs_zero : cabs 0 = 0 := by
  unfold cabs normSq
  change R.sqrt (0 * 0 + 0 * 0) = 0
  rw [R.zero_mul, R.add_zero]
  have h := R.sqrt_sq (R.le_refl 0)
  rwa [R.zero_mul] at h

theorem cabs_one : cabs 1 = 1 := by
  unfold cabs normSq
  change R.sqrt (1 * 1 + 0 * 0) = 1
  rw [R.zero_mul, R.add_zero, R.sqrt_sq (R.le_of_lt R.zero_lt_one)]

theorem cabs_ofR (x : R) : cabs (ofR x) = R.abs x := by
  unfold cabs normSq ofR; dsimp only
  rw [R.zero_mul, R.add_zero]
  have hsq : x * x = R.abs x * R.abs x := by
    rw [← R.abs_mul, R.abs_of_nonneg (by
      rcases R.le_total 0 x with h | h
      · exact R.mul_nonneg h h
      · have hnx : 0 ≤ -x := by have := R.neg_le_neg h; rwa [R.neg_zero] at this
        have := R.mul_nonneg hnx hnx; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this)]
  rw [hsq, R.sqrt_sq (R.abs_nonneg x)]

theorem cabs_neg (z : C) : cabs (-z) = cabs z := by
  unfold cabs normSq; change R.sqrt ((-z.re) * (-z.re) + (-z.im) * (-z.im)) = _
  rw [R.neg_mul, R.mul_neg, R.neg_neg, R.neg_mul, R.mul_neg, R.neg_neg]

theorem cabs_sub_comm (z w : C) : cabs (z - w) = cabs (w - z) := by
  have h : -(z - w) = w - z := by rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]; rfl
  rw [← cabs_neg (z - w), h]

theorem abs_re_le_cabs (z : C) : R.abs z.re ≤ cabs z := by
  have h1 : R.abs z.re * R.abs z.re ≤ normSq z := by
    rw [← R.abs_mul]
    have hsq : 0 ≤ z.re * z.re := by
      rcases R.le_total 0 z.re with h | h
      · exact R.mul_nonneg h h
      · have hnr : 0 ≤ -z.re := by have := R.neg_le_neg h; rwa [R.neg_zero] at this
        have := R.mul_nonneg hnr hnr; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
    rw [R.abs_of_nonneg hsq]
    have him : 0 ≤ z.im * z.im := by
      rcases R.le_total 0 z.im with h | h
      · exact R.mul_nonneg h h
      · have hnr : 0 ≤ -z.im := by have := R.neg_le_neg h; rwa [R.neg_zero] at this
        have := R.mul_nonneg hnr hnr; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
    have := R.add_le_add_left him (z.re * z.re); rwa [R.add_zero] at this
  have h2 := R.sqrt_le_sqrt (R.mul_nonneg (R.abs_nonneg z.re) (R.abs_nonneg z.re)) h1
  rwa [R.sqrt_sq (R.abs_nonneg z.re)] at h2

theorem abs_im_le_cabs (z : C) : R.abs z.im ≤ cabs z := by
  have h1 : R.abs z.im * R.abs z.im ≤ normSq z := by
    rw [← R.abs_mul]
    have hsq : 0 ≤ z.im * z.im := by
      rcases R.le_total 0 z.im with h | h
      · exact R.mul_nonneg h h
      · have hnr : 0 ≤ -z.im := by have := R.neg_le_neg h; rwa [R.neg_zero] at this
        have := R.mul_nonneg hnr hnr; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
    rw [R.abs_of_nonneg hsq]
    have hre : 0 ≤ z.re * z.re := by
      rcases R.le_total 0 z.re with h | h
      · exact R.mul_nonneg h h
      · have hnr : 0 ≤ -z.re := by have := R.neg_le_neg h; rwa [R.neg_zero] at this
        have := R.mul_nonneg hnr hnr; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
    have := R.add_le_add_right hre (z.im * z.im); rwa [R.zero_add] at this
  have h2 := R.sqrt_le_sqrt (R.mul_nonneg (R.abs_nonneg z.im) (R.abs_nonneg z.im)) h1
  rwa [R.sqrt_sq (R.abs_nonneg z.im)] at h2

theorem cabs_add_le (z w : C) : cabs (z + w) ≤ cabs z + cabs w := by
  -- Prove normSq (z + w) ≤ (cabs z + cabs w)^2
  have hcs : z.re * w.re + z.im * w.im ≤ cabs z * cabs w := by
    have h1 : (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) ≤ normSq z * normSq w := by
      -- normSq z * normSq w - (a c + b d)^2 = (a d - b c)^2 ≥ 0
      let a := z.re; let b := z.im; let c := w.re; let d := w.im
      have hdiff : (a * d - b * c) * (a * d - b * c) ≥ 0 := by
        rcases R.le_total 0 (a * d - b * c) with h | h
        · exact R.mul_nonneg h h
        · have hn : 0 ≤ -(a * d - b * c) := by have := R.neg_le_neg h; rwa [R.neg_zero] at this
          have := R.mul_nonneg hn hn; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
      have hid : (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) =
                 (a * a + b * b) * (c * c + d * d) := by
        have hm := normSq_mul ⟨a, b⟩ ⟨c, -d⟩
        unfold normSq at hm
        change (a * c - b * (-d)) * (a * c - b * (-d)) + (a * (-d) + b * c) * (a * (-d) + b * c) =
               (a * a + b * b) * (c * c + (-d) * (-d)) at hm
        have e1 : a * c - b * (-d) = a * c + b * d := by
          simp only [R.sub_eq_add_neg]; rw [R.mul_neg, R.neg_neg]
        have e2 : (a * (-d) + b * c) * (a * (-d) + b * c) = (a * d - b * c) * (a * d - b * c) := by
          have hneg : a * (-d) + b * c = -(a * d - b * c) := by
            simp only [R.sub_eq_add_neg]; rw [R.mul_neg, R.neg_add, R.neg_neg, R.add_comm]
          rw [hneg, R.neg_mul, R.mul_neg, R.neg_neg]
        have e3 : (-d) * (-d) = d * d := by rw [R.neg_mul, R.mul_neg, R.neg_neg]
        rw [e1, e2, e3] at hm; exact hm
      have := R.add_le_add_left hdiff ((a * c + b * d) * (a * c + b * d))
      rw [R.add_zero, hid] at this; exact this
    have h2 := R.sqrt_le_sqrt (by
      rcases R.le_total 0 (z.re * w.re + z.im * w.im) with h | h
      · exact R.mul_nonneg h h
      · have hn : 0 ≤ -(z.re * w.re + z.im * w.im) := by have := R.neg_le_neg h; rwa [R.neg_zero] at this
        have := R.mul_nonneg hn hn; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this) h1
    rw [R.sqrt_mul (normSq_nonneg z) (normSq_nonneg w)] at h2
    have h3 : R.abs (z.re * w.re + z.im * w.im) ≤ cabs z * cabs w := by
      have hsq : (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) =
                 R.abs (z.re * w.re + z.im * w.im) * R.abs (z.re * w.re + z.im * w.im) := by
        rw [← R.abs_mul, R.abs_of_nonneg (by
          rcases R.le_total 0 (z.re * w.re + z.im * w.im) with h | h
          · exact R.mul_nonneg h h
          · have hn : 0 ≤ -(z.re * w.re + z.im * w.im) := by have := R.neg_le_neg h; rwa [R.neg_zero] at this
            have := R.mul_nonneg hn hn; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this)]
      rw [hsq, R.sqrt_sq (R.abs_nonneg _)] at h2; exact h2
    exact R.le_trans (R.le_abs_self _) h3
  have hsq_le : normSq (z + w) ≤ (cabs z + cabs w) * (cabs z + cabs w) := by
    unfold normSq; change (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) ≤ _
    have hl : (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) =
        (normSq z + normSq w) + ((z.re * w.re + z.im * w.im) + (z.re * w.re + z.im * w.im)) := by
      unfold normSq
      rw [R.right_distrib, R.left_distrib, R.left_distrib, R.right_distrib, R.left_distrib, R.left_distrib,
          R.mul_comm w.re z.re, R.mul_comm w.im z.im]
      let a := z.re * z.re; let b := z.im * z.im; let c := w.re * w.re; let d := w.im * w.im
      let u := z.re * w.re; let v := z.im * w.im
      have step1 : (a + u) + (u + c) = (a + c) + (u + u) := by
        calc (a + u) + (u + c) = a + (u + (u + c)) := R.add_assoc _ _ _
          _ = a + ((c + u) + u) := by rw [R.add_comm u c, ← R.add_assoc u c u, R.add_comm u c]
          _ = (a + c) + (u + u) := by rw [R.add_assoc c u u, ← R.add_assoc a c]
      have step2 : (b + v) + (v + d) = (b + d) + (v + v) := by
        calc (b + v) + (v + d) = b + (v + (v + d)) := R.add_assoc _ _ _
          _ = b + ((d + v) + v) := by rw [R.add_comm v d, ← R.add_assoc v d v, R.add_comm v d]
          _ = (b + d) + (v + v) := by rw [R.add_assoc d v v, ← R.add_assoc b d]
      rw [step1, step2]
      calc ((a + c) + (u + u)) + ((b + d) + (v + v))
          = (a + c) + ((u + u) + ((b + d) + (v + v))) := R.add_assoc _ _ _
        _ = (a + c) + (((b + d) + (u + u)) + (v + v)) := by
            rw [← R.add_assoc (u + u), R.add_comm (u + u) (b + d)]
        _ = ((a + c) + (b + d)) + ((u + u) + (v + v)) := by
            rw [R.add_assoc (b + d), ← R.add_assoc (a + c)]
        _ = ((a + b) + (c + d)) + ((u + v) + (u + v)) := by
            congr 1
            · calc (a + c) + (b + d) = a + (c + (b + d)) := R.add_assoc _ _ _
                _ = a + ((b + c) + d) := by rw [← R.add_assoc c b d, R.add_comm c b]
                _ = (a + b) + (c + d) := by rw [R.add_assoc b c d, ← R.add_assoc a b]
            · calc (u + u) + (v + v) = u + (u + (v + v)) := R.add_assoc _ _ _
                _ = u + ((v + u) + v) := by rw [← R.add_assoc u v v, R.add_comm u v]
                _ = (u + v) + (u + v) := by rw [R.add_assoc v u v, ← R.add_assoc u v]
    have hr : (cabs z + cabs w) * (cabs z + cabs w) =
        (normSq z + normSq w) + (cabs z * cabs w + cabs z * cabs w) := by
      rw [R.right_distrib, R.left_distrib, R.left_distrib, R.mul_comm (cabs w) (cabs z)]
      have hsz : cabs z * cabs z = normSq z := R.sqrt_mul_self (normSq_nonneg z)
      have hsw : cabs w * cabs w = normSq w := R.sqrt_mul_self (normSq_nonneg w)
      rw [hsz, hsw]
      calc (normSq z + cabs z * cabs w) + (cabs z * cabs w + normSq w)
          = normSq z + (cabs z * cabs w + (cabs z * cabs w + normSq w)) := R.add_assoc _ _ _
        _ = normSq z + ((normSq w + cabs z * cabs w) + cabs z * cabs w) := by
            rw [R.add_comm (cabs z * cabs w) (normSq w), ← R.add_assoc (cabs z * cabs w) (normSq w),
                R.add_comm (cabs z * cabs w) (normSq w)]
        _ = (normSq z + normSq w) + (cabs z * cabs w + cabs z * cabs w) := by
            rw [R.add_assoc (normSq w), ← R.add_assoc (normSq z)]
    rw [hl, hr]
    exact R.add_le_add_left (R.add_le_add hcs hcs) _
  have hfinal := R.sqrt_le_sqrt (normSq_nonneg (z + w)) hsq_le
  rwa [R.sqrt_sq (R.add_le_add (cabs_nonneg z) (cabs_nonneg w) |> fun h => by rwa [R.add_zero] at h)] at hfinal

theorem cabs_sub_le (a b c : C) : cabs (a - c) ≤ cabs (a - b) + cabs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    calc a + (-c) = a + (((-b) + b) + (-c)) := by rw [neg_add_cancel, zero_add]
      _ = (a + (-b)) + (b + (-c)) := by rw [add_assoc (-b), ← add_assoc a]
  rw [h]; exact cabs_add_le _ _

theorem cabs_eq_zero {z : C} : cabs z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hr := abs_re_le_cabs z; rw [h] at hr
    have hi := abs_im_le_cabs z; rw [h] at hi
    exact ext (R.abs_eq_zero.mp (R.le_antisymm hr (R.abs_nonneg _)))
              (R.abs_eq_zero.mp (R.le_antisymm hi (R.abs_nonneg _)))
  · intro h; rw [h, cabs_zero]

theorem cabs_le_abs_re_add_abs_im (z : C) : cabs z ≤ R.abs z.re + R.abs z.im := by
  have hz : z = ofR z.re + ofR z.im * I := by
    apply ext
    · change z.re = z.re + (z.im * 0 - 0 * 1)
      simp only [R.sub_eq_add_neg]; rw [R.mul_zero, R.zero_mul, R.neg_zero, R.add_zero, R.add_zero]
    · change z.im = 0 + (z.im * 1 + 0 * 0)
      rw [R.mul_one, R.zero_mul, R.add_zero, R.zero_add]
  have hI : cabs I = 1 := by
    unfold cabs normSq I; dsimp only
    rw [R.zero_mul, R.zero_add, R.sqrt_sq (R.le_of_lt R.zero_lt_one)]
  calc cabs z = cabs (ofR z.re + ofR z.im * I) := by rw [← hz]
    _ ≤ cabs (ofR z.re) + cabs (ofR z.im * I) := cabs_add_le _ _
    _ = R.abs z.re + R.abs z.im := by rw [cabs_ofR, cabs_mul, cabs_ofR, hI, R.mul_one]

theorem cabs_cpow (z : C) (n : Nat) : cabs (cpow z n) = R.rpow (cabs z) n := by
  induction n with
  | zero => exact cabs_one
  | succ n ih => rw [cpow_succ, R.rpow_succ, cabs_mul, ih]

-- Complex Cauchy completeness
def IsCauchyC (u : Nat → C) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → cabs (u m - u n) < ε

def TendstoC (u : Nat → C) (L : C) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → cabs (u n - L) < ε

theorem cauchy_complete_C (u : Nat → C) (hu : IsCauchyC u) : ∃ L : C, TendstoC u L := by
  have hre : R.IsCauchyR (fun n => (u n).re) := fun ε hε => by
    rcases hu ε hε with ⟨N, hN⟩
    exact ⟨N, fun m n hm hn => R.lt_of_le_of_lt (abs_re_le_cabs (u m - u n)) (hN m n hm hn)⟩
  have him : R.IsCauchyR (fun n => (u n).im) := fun ε hε => by
    rcases hu ε hε with ⟨N, hN⟩
    exact ⟨N, fun m n hm hn => R.lt_of_le_of_lt (abs_im_le_cabs (u m - u n)) (hN m n hm hn)⟩
  let L : C := ⟨R.rlim _ hre, R.rlim _ him⟩
  refine ⟨L, fun ε hε => ?_⟩
  rcases R.tendsto_rlim _ hre (ε / 2) (R.half_pos hε) with ⟨N1, hN1⟩
  rcases R.tendsto_rlim _ him (ε / 2) (R.half_pos hε) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := cabs_le_abs_re_add_abs_im (u n - L)
  have hsum := R.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                            (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [R.half_add_half] at hsum
  exact R.lt_of_le_of_lt h1 hsum

noncomputable def clim (u : Nat → C) (hu : IsCauchyC u) : C :=
  Classical.choose (cauchy_complete_C u hu)

theorem tendsto_clim (u : Nat → C) (hu : IsCauchyC u) : TendstoC u (clim u hu) :=
  Classical.choose_spec (cauchy_complete_C u hu)

theorem tendstoC_unique {u : Nat → C} {L1 L2 : C}
    (h1 : TendstoC u L1) (h2 : TendstoC u L2) : L1 = L2 := by
  apply ext
  · exact R.tendstoR_unique
      (fun ε hε => by rcases h1 ε hε with ⟨N, hN⟩; exact ⟨N, fun n hn => R.lt_of_le_of_lt (abs_re_le_cabs (u n - L1)) (hN n hn)⟩)
      (fun ε hε => by rcases h2 ε hε with ⟨N, hN⟩; exact ⟨N, fun n hn => R.lt_of_le_of_lt (abs_re_le_cabs (u n - L2)) (hN n hn)⟩)
  · exact R.tendstoR_unique
      (fun ε hε => by rcases h1 ε hε with ⟨N, hN⟩; exact ⟨N, fun n hn => R.lt_of_le_of_lt (abs_im_le_cabs (u n - L1)) (hN n hn)⟩)
      (fun ε hε => by rcases h2 ε hε with ⟨N, hN⟩; exact ⟨N, fun n hn => R.lt_of_le_of_lt (abs_im_le_cabs (u n - L2)) (hN n hn)⟩)

theorem tendstoC_cabs {u : Nat → C} {L : C} (h : TendstoC u L) :
    R.TendstoR (fun n => cabs (u n)) (cabs L) := fun ε hε => by
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h1 : cabs (u n) - cabs L ≤ cabs (u n - L) := by
    have htri := cabs_add_le (u n - L) L
    have heq : (u n - L) + L = u n := by
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    rw [heq] at htri
    have := R.add_le_add_right htri (-cabs L)
    rwa [R.add_assoc, R.add_neg_cancel, R.add_zero] at this
  have h2 : cabs L - cabs (u n) ≤ cabs (u n - L) := by
    have htri := cabs_add_le (L - u n) (u n)
    have heq : (L - u n) + u n = L := by
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    rw [heq, cabs_sub_comm] at htri
    have := R.add_le_add_right htri (-cabs (u n))
    rwa [R.add_assoc, R.add_neg_cancel, R.add_zero] at this
  have habs : R.abs (cabs (u n) - cabs L) ≤ cabs (u n - L) := by
    apply R.abs_le.mpr; refine ⟨?_, h1⟩
    have := R.neg_le_neg h2
    have heq : -(cabs L - cabs (u n)) = cabs (u n) - cabs L := by
      simp only [R.sub_eq_add_neg]; rw [R.neg_add, R.neg_neg, R.add_comm]
    rwa [heq] at this
  exact R.lt_of_le_of_lt habs (hN n hn)

end C

/-! ## Section 5: Finite Sums, Series, Complex Derivatives, Power Series, and `exp` -/

def finSumR (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => finSumR f n + f n

def finSumC (f : Nat → C) : Nat → C
  | 0 => 0
  | n + 1 => finSumC f n + f n

theorem finSumR_zero (f : Nat → R) : finSumR f 0 = 0 := rfl
theorem finSumR_succ (f : Nat → R) (n : Nat) : finSumR f (n + 1) = finSumR f n + f n := rfl
theorem finSumC_zero (f : Nat → C) : finSumC f 0 = 0 := rfl
theorem finSumC_succ (f : Nat → C) (n : Nat) : finSumC f (n + 1) = finSumC f n + f n := rfl

theorem finSumR_nonneg {f : Nat → R} (hf : ∀ k, 0 ≤ f k) (n : Nat) : 0 ≤ finSumR f n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ n ih =>
    rw [finSumR_succ]
    exact R.add_le_add ih (hf n) |> fun h => by rwa [R.add_zero] at h

theorem finSumR_mono {f : Nat → R} (hf : ∀ k, 0 ≤ f k) (n : Nat) :
    finSumR f n ≤ finSumR f (n + 1) := by
  rw [finSumR_succ]
  have := R.add_le_add_left (hf n) (finSumR f n)
  rwa [R.add_zero] at this

theorem finSumR_le_finSumR {f g : Nat → R} (h : ∀ k, f k ≤ g k) (n : Nat) :
    finSumR f n ≤ finSumR g n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ n ih => rw [finSumR_succ, finSumR_succ]; exact R.add_le_add ih (h n)

theorem finSumR_add (f g : Nat → R) (n : Nat) :
    finSumR (fun k => f k + g k) n = finSumR f n + finSumR g n := by
  induction n with
  | zero => exact (R.add_zero 0).symm
  | succ n ih =>
    rw [finSumR_succ, finSumR_succ, finSumR_succ, ih]
    calc (finSumR f n + finSumR g n) + (f n + g n)
        = finSumR f n + (finSumR g n + (f n + g n)) := R.add_assoc _ _ _
      _ = finSumR f n + ((f n + finSumR g n) + g n) := by
          rw [← R.add_assoc (finSumR g n), R.add_comm (finSumR g n) (f n)]
      _ = (finSumR f n + f n) + (finSumR g n + g n) := by
          rw [R.add_assoc (f n), ← R.add_assoc (finSumR f n)]

theorem finSumR_mul_left (c : R) (f : Nat → R) (n : Nat) :
    finSumR (fun k => c * f k) n = c * finSumR f n := by
  induction n with
  | zero => exact (R.mul_zero c).symm
  | succ n ih => rw [finSumR_succ, finSumR_succ, ih, R.left_distrib]

theorem finSumC_add (f g : Nat → C) (n : Nat) :
    finSumC (fun k => f k + g k) n = finSumC f n + finSumC g n := by
  induction n with
  | zero => exact (C.add_zero 0).symm
  | succ n ih =>
    rw [finSumC_succ, finSumC_succ, finSumC_succ, ih]
    calc (finSumC f n + finSumC g n) + (f n + g n)
        = finSumC f n + (finSumC g n + (f n + g n)) := C.add_assoc _ _ _
      _ = finSumC f n + ((f n + finSumC g n) + g n) := by
          rw [← C.add_assoc (finSumC g n), C.add_comm (finSumC g n) (f n)]
      _ = (finSumC f n + f n) + (finSumC g n + g n) := by
          rw [C.add_assoc (f n), ← C.add_assoc (finSumC f n)]

theorem finSumC_sub (f g : Nat → C) (n : Nat) :
    finSumC (fun k => f k - g k) n = finSumC f n - finSumC g n := by
  induction n with
  | zero =>
    rw [finSumC_zero, finSumC_zero, finSumC_zero, C.sub_self]
  | succ n ih =>
    rw [finSumC_succ, finSumC_succ, finSumC_succ, ih]
    simp only [C.sub_eq_add_neg]; rw [C.neg_add]
    calc (finSumC f n + -finSumC g n) + (f n + -g n)
        = finSumC f n + ((-finSumC g n) + (f n + -g n)) := C.add_assoc _ _ _
      _ = finSumC f n + ((f n + -finSumC g n) + -g n) := by
          rw [← C.add_assoc (-finSumC g n), C.add_comm (-finSumC g n) (f n)]
      _ = (finSumC f n + f n) + (-finSumC g n + -g n) := by
          rw [C.add_assoc (f n), ← C.add_assoc (finSumC f n)]

theorem finSumC_mul_left (c : C) (f : Nat → C) (n : Nat) :
    finSumC (fun k => c * f k) n = c * finSumC f n := by
  induction n with
  | zero => exact (C.mul_zero c).symm
  | succ n ih => rw [finSumC_succ, finSumC_succ, ih, C.left_distrib]

theorem cabs_finSumC_le (f : Nat → C) (n : Nat) :
    C.cabs (finSumC f n) ≤ finSumR (fun k => C.cabs (f k)) n := by
  induction n with
  | zero => rw [finSumC_zero, finSumR_zero, C.cabs_zero]; exact R.le_refl 0
  | succ n ih =>
    rw [finSumC_succ, finSumR_succ]
    exact R.le_trans (C.cabs_add_le _ _) (R.add_le_add_right ih _)

theorem finSumC_diff_le (f : Nat → C) (m n : Nat) (h : n ≤ m) :
    C.cabs (finSumC f m - finSumC f n) ≤ finSumR (fun k => C.cabs (f k)) m - finSumR (fun k => C.cabs (f k)) n := by
  induction m with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn; rw [C.sub_self, C.cabs_zero, R.sub_self]; exact R.le_refl 0
  | succ m ih =>
    by_cases hnm : n ≤ m
    · have hstep : finSumC f (m + 1) - finSumC f n = (finSumC f m - finSumC f n) + f m := by
        rw [finSumC_succ]; simp only [C.sub_eq_add_neg]
        rw [C.add_comm (finSumC f m) (f m), C.add_assoc, C.add_comm (f m)]
      have hstepR : finSumR (fun k => C.cabs (f k)) (m + 1) - finSumR (fun k => C.cabs (f k)) n =
          (finSumR (fun k => C.cabs (f k)) m - finSumR (fun k => C.cabs (f k)) n) + C.cabs (f m) := by
        rw [finSumR_succ]; simp only [R.sub_eq_add_neg]
        rw [R.add_comm (finSumR _ m) (C.cabs (f m)), R.add_assoc, R.add_comm (C.cabs (f m))]
      rw [hstep, hstepR]
      exact R.le_trans (C.cabs_add_le _ _) (R.add_le_add_right (ih hnm) _)
    · have heq : n = m + 1 := by omega
      subst heq; rw [C.sub_self, C.cabs_zero, R.sub_self]; exact R.le_refl 0

theorem finSumR_diff_le {f g : Nat → R} (hfg : ∀ k, f k ≤ g k) (m n : Nat) (h : n ≤ m) :
    finSumR f m - finSumR f n ≤ finSumR g m - finSumR g n := by
  induction m with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn; rw [R.sub_self, R.sub_self]; exact R.le_refl 0
  | succ m ih =>
    by_cases hnm : n ≤ m
    · have hs1 : finSumR f (m + 1) - finSumR f n = (finSumR f m - finSumR f n) + f m := by
        rw [finSumR_succ]; simp only [R.sub_eq_add_neg]
        rw [R.add_comm (finSumR f m) (f m), R.add_assoc, R.add_comm (f m)]
      have hs2 : finSumR g (m + 1) - finSumR g n = (finSumR g m - finSumR g n) + g m := by
        rw [finSumR_succ]; simp only [R.sub_eq_add_neg]
        rw [R.add_comm (finSumR g m) (g m), R.add_assoc, R.add_comm (g m)]
      rw [hs1, hs2]; exact R.add_le_add (ih hnm) (hfg m)
    · have heq : n = m + 1 := by omega
      subst heq; rw [R.sub_self, R.sub_self]; exact R.le_refl 0

theorem series_cauchy_of_dom (u : Nat → C) (b : Nat → R) (B : R)
    (hb : ∀ k, 0 ≤ b k) (hdom : ∀ k, C.cabs (u k) ≤ b k) (hbdd : ∀ n, finSumR b n ≤ B) :
    C.IsCauchyC (fun n => finSumC u n) := by
  have hbcau : R.IsCauchyR (fun n => finSumR b n) :=
    R.monotone_bounded_cauchy (fun n => finSumR b n) B (finSumR_mono hb) hbdd
  intro ε hε
  rcases hbcau ε hε with ⟨N, hN⟩
  refine ⟨N, fun m n hm hn => ?_⟩
  rcases Nat.le_total n m with hnm | hmn
  · have h1 := finSumC_diff_le u m n hnm
    have h2 := finSumR_diff_le hdom m n hnm
    have h3 : finSumR b m - finSumR b n ≤ R.abs (finSumR b m - finSumR b n) := R.le_abs_self _
    exact R.lt_of_le_of_lt (R.le_trans h1 (R.le_trans h2 h3)) (hN m n hm hn)
  · rw [C.cabs_sub_comm]
    have h1 := finSumC_diff_le u n m hmn
    have h2 := finSumR_diff_le hdom n m hmn
    have h3 : finSumR b n - finSumR b m ≤ R.abs (finSumR b n - finSumR b m) := R.le_abs_self _
    exact R.lt_of_le_of_lt (R.le_trans h1 (R.le_trans h2 h3)) (hN n m hn hm)

noncomputable def cseries (u : Nat → C) (b : Nat → R) (B : R)
    (hb : ∀ k, 0 ≤ b k) (hdom : ∀ k, C.cabs (u k) ≤ b k) (hbdd : ∀ n, finSumR b n ≤ B) : C :=
  C.clim (fun n => finSumC u n) (series_cauchy_of_dom u b B hb hdom hbdd)

theorem tendsto_cseries (u : Nat → C) (b : Nat → R) (B : R)
    (hb : ∀ k, 0 ≤ b k) (hdom : ∀ k, C.cabs (u k) ≤ b k) (hbdd : ∀ n, finSumR b n ≤ B) :
    C.TendstoC (fun n => finSumC u n) (cseries u b B hb hdom hbdd) :=
  C.tendsto_clim _ _

theorem cabs_cseries_le (u : Nat → C) (b : Nat → R) (B : R)
    (hb : ∀ k, 0 ≤ b k) (hdom : ∀ k, C.cabs (u k) ≤ b k) (hbdd : ∀ n, finSumR b n ≤ B) :
    C.cabs (cseries u b B hb hdom hbdd) ≤ B := by
  exact R.tendstoR_le (C.tendstoC_cabs (tendsto_cseries u b B hb hdom hbdd)) (R.tendstoR_const B)
    (fun n => R.le_trans (cabs_finSumC_le u n) (R.le_trans (finSumR_le_finSumR hdom n) (hbdd n)))

/-! ### Complex Differentiability (`HasCDerivAt`) -/

def HasCDerivAt (f : C → C) (f' z : C) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
    ∀ w : C, C.cabs (w - z) < δ →
      C.cabs (f w - f z - f' * (w - z)) ≤ ε * C.cabs (w - z)

theorem HasCDerivAt.unique {f : C → C} {d1 d2 z : C}
    (h1 : HasCDerivAt f d1 z) (h2 : HasCDerivAt f d2 z) : d1 = d2 := by
  exact Classical.byContradiction fun hne => by
    have hpos : 0 < C.cabs (d1 - d2) := by
      rcases R.lt_trichotomy 0 (C.cabs (d1 - d2)) with hp | h0 | hn
      · exact hp
      · exfalso; apply hne
        have hsub : d1 - d2 = 0 := C.cabs_eq_zero.mp h0.symm
        calc d1 = (d1 - d2) + d2 := by rw [C.sub_eq_add_neg, C.add_assoc, C.neg_add_cancel, C.add_zero]
          _ = d2 := by rw [hsub, C.zero_add]
      · exact absurd hn (R.le_iff_not_lt.mp (C.cabs_nonneg _))
    have hε := R.half_pos (R.half_pos hpos)
    rcases h1 _ hε with ⟨δ1, hδ1, hD1⟩
    rcases h2 _ hε with ⟨δ2, hδ2, hD2⟩
    let δ := @ite _ (δ1 ≤ δ2) (Classical.propDecidable _) δ1 δ2
    have hδpos : 0 < δ := by unfold δ; split <;> assumption
    have hδle1 : δ ≤ δ1 := by unfold δ; split; exact R.le_refl _; next h => exact R.le_of_lt (R.lt_iff_not_le.mpr h)
    have hδle2 : δ ≤ δ2 := by unfold δ; split; assumption; exact R.le_refl _
    let t := δ / 2
    have htpos : 0 < t := R.half_pos hδpos
    have htlt : t < δ := by
      have := R.add_lt_add_left htpos t; rwa [R.add_zero, R.half_add_half] at this
    let w : C := z + C.ofR t
    have hwz : w - z = C.ofR t := by
      show (z + C.ofR t) - z = C.ofR t
      rw [C.sub_eq_add_neg, C.add_comm z (C.ofR t), C.add_assoc, C.add_neg_cancel, C.add_zero]
    have hcwz : C.cabs (w - z) = t := by
      rw [hwz, C.cabs_ofR, R.abs_of_nonneg (R.le_of_lt htpos)]
    have hle1 := hD1 w (R.lt_of_lt_of_le (hcwz ▸ htlt) hδle1)
    have hle2 := hD2 w (R.lt_of_lt_of_le (hcwz ▸ htlt) hδle2)
    have hdiff : (d2 - d1) * (w - z) =
        (f w - f z - d1 * (w - z)) - (f w - f z - d2 * (w - z)) := by
      simp only [C.sub_eq_add_neg]; rw [C.right_distrib, C.neg_mul, C.neg_add, C.neg_neg]
      let X := f w + -f z
      let Y := d1 * (w - z)
      let Z := d2 * (w - z)
      calc Z + -Y = (X + -X) + (Z + -Y) := by rw [C.add_neg_cancel, C.zero_add]
        _ = (X + -Y) + (-X + Z) := by
            calc (X + -X) + (Z + -Y) = X + (-X + (Z + -Y)) := C.add_assoc _ _ _
              _ = X + ((-Y + Z) + -X) := by rw [C.add_comm (-X), C.add_comm Z (-Y)]
              _ = (X + -Y) + (Z + -X) := by rw [C.add_assoc (-Y) Z (-X), ← C.add_assoc X (-Y)]
              _ = (X + -Y) + (-X + Z) := by rw [C.add_comm Z (-X)]
    have htri : C.cabs ((d2 - d1) * (w - z)) ≤ C.cabs (d1 - d2) / 2 * t := by
      rw [hdiff]
      have h1' := C.cabs_add_le (f w - f z - d1 * (w - z)) (-(f w - f z - d2 * (w - z)))
      rw [C.cabs_neg] at h1'
      have h2' := R.add_le_add hle1 hle2
      rw [← R.right_distrib, R.half_add_half, hcwz] at h2'
      exact R.le_trans h1' h2'
    rw [C.cabs_mul, C.cabs_sub_comm, hcwz] at htri
    have hstrict : C.cabs (d1 - d2) / 2 * t < C.cabs (d1 - d2) * t := by
      have hhalf : C.cabs (d1 - d2) / 2 < C.cabs (d1 - d2) := by
        have := R.add_lt_add_left (R.half_pos hpos) (C.cabs (d1 - d2) / 2)
        rwa [R.add_zero, R.half_add_half] at this
      exact R.mul_lt_mul_of_pos_right hhalf htpos
    exact R.lt_irrefl _ (R.lt_of_le_of_lt htri hstrict)

theorem HasCDerivAt.const (c z : C) : HasCDerivAt (fun _ => c) 0 z := fun ε hε =>
  ⟨1, R.zero_lt_one, fun w _ => by
    rw [C.sub_self, C.zero_mul, C.sub_self, C.cabs_zero]
    exact R.mul_nonneg (R.le_of_lt hε) (C.cabs_nonneg _)⟩

theorem HasCDerivAt.id (z : C) : HasCDerivAt (fun w => w) 1 z := fun ε hε =>
  ⟨1, R.zero_lt_one, fun w _ => by
    rw [C.one_mul, C.sub_self, C.cabs_zero]
    exact R.mul_nonneg (R.le_of_lt hε) (C.cabs_nonneg _)⟩

theorem HasCDerivAt.add {f g : C → C} {f' g' z : C}
    (hf : HasCDerivAt f f' z) (hg : HasCDerivAt g g' z) :
    HasCDerivAt (fun w => f w + g w) (f' + g') z := fun ε hε => by
  rcases hf (ε / 2) (R.half_pos hε) with ⟨δ1, hδ1, hD1⟩
  rcases hg (ε / 2) (R.half_pos hε) with ⟨δ2, hδ2, hD2⟩
  let δ := @ite _ (δ1 ≤ δ2) (Classical.propDecidable _) δ1 δ2
  have hδpos : 0 < δ := by unfold δ; split <;> assumption
  have hδ1' : δ ≤ δ1 := by unfold δ; split; exact R.le_refl _; next h => exact R.le_of_lt (R.lt_iff_not_le.mpr h)
  have hδ2' : δ ≤ δ2 := by unfold δ; split; assumption; exact R.le_refl _
  refine ⟨δ, hδpos, fun w hw => ?_⟩
  have heq : (f w + g w) - (f z + g z) - (f' + g') * (w - z) =
      (f w - f z - f' * (w - z)) + (g w - g z - g' * (w - z)) := by
    simp only [C.sub_eq_add_neg]; rw [C.right_distrib, C.neg_add, C.neg_add]
    let a1 := f w; let b1 := g w; let a2 := -f z; let b2 := -g z
    let a3 := -(f' * (w - z)); let b3 := -(g' * (w - z))
    calc (a1 + b1) + (a2 + b2) + (a3 + b3)
        = ((a1 + a2) + (b1 + b2)) + (a3 + b3) := by
          congr 1
          calc (a1 + b1) + (a2 + b2) = a1 + (b1 + (a2 + b2)) := C.add_assoc _ _ _
            _ = a1 + ((a2 + b1) + b2) := by rw [← C.add_assoc b1 a2 b2, C.add_comm b1 a2]
            _ = (a1 + a2) + (b1 + b2) := by rw [C.add_assoc a2 b1 b2, ← C.add_assoc a1 a2]
      _ = (a1 + a2) + ((b1 + b2) + (a3 + b3)) := C.add_assoc _ _ _
      _ = (a1 + a2) + ((a3 + (b1 + b2)) + b3) := by rw [← C.add_assoc (b1 + b2) a3 b3, C.add_comm (b1 + b2) a3]
      _ = ((a1 + a2) + a3) + ((b1 + b2) + b3) := by rw [C.add_assoc a3 (b1 + b2) b3, ← C.add_assoc (a1 + a2) a3]
  rw [heq]
  have h1 := hD1 w (R.lt_of_lt_of_le hw hδ1')
  have h2 := hD2 w (R.lt_of_lt_of_le hw hδ2')
  have hsum := R.add_le_add h1 h2
  rw [← R.right_distrib, R.half_add_half] at hsum
  exact R.le_trans (C.cabs_add_le _ _) hsum

theorem HasCDerivAt.neg {f : C → C} {f' z : C} (hf : HasCDerivAt f f' z) :
    HasCDerivAt (fun w => -f w) (-f') z := fun ε hε => by
  rcases hf ε hε with ⟨δ, hδ, hD⟩
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have heq : (-f w) - (-f z) - (-f') * (w - z) = -(f w - f z - f' * (w - z)) := by
    simp only [C.sub_eq_add_neg]; rw [C.neg_mul, C.neg_add, C.neg_add, C.neg_neg, C.neg_neg]
  rw [heq, C.cabs_neg]; exact hD w hw

theorem HasCDerivAt.sub {f g : C → C} {f' g' z : C}
    (hf : HasCDerivAt f f' z) (hg : HasCDerivAt g g' z) :
    HasCDerivAt (fun w => f w - g w) (f' - g') z := by
  have hfun : (fun w => f w - g w) = (fun w => f w + -g w) := funext fun w => C.sub_eq_add_neg _ _
  rw [hfun, C.sub_eq_add_neg]
  exact HasCDerivAt.add hf (HasCDerivAt.neg hg)

theorem HasCDerivAt.const_mul {f : C → C} {f' z : C} (c : C) (hf : HasCDerivAt f f' z) :
    HasCDerivAt (fun w => c * f w) (c * f') z := fun ε hε => by
  have hB : 0 < C.cabs c + 1 := R.lt_of_le_of_lt (C.cabs_nonneg c) (by
    have := R.add_lt_add_left R.zero_lt_one (C.cabs c); rwa [R.add_zero] at this)
  rcases hf (ε / (C.cabs c + 1)) (R.div_pos hε hB) with ⟨δ, hδ, hD⟩
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have heq : c * f w - c * f z - (c * f') * (w - z) = c * (f w - f z - f' * (w - z)) := by
    have h1 : c * (f w - f z - f' * (w - z)) = c * (f w - f z) - c * (f' * (w - z)) := by
      rw [C.sub_eq_add_neg, C.left_distrib, C.mul_neg]; rfl
    have h2 : c * (f w - f z) = c * f w - c * f z := by
      rw [C.sub_eq_add_neg, C.left_distrib, C.mul_neg]; rfl
    rw [h1, h2, C.mul_assoc]
  rw [heq, C.cabs_mul]
  have h1 := R.mul_le_mul_of_nonneg_left (hD w hw) (C.cabs_nonneg c)
  have h2 : C.cabs c * (ε / (C.cabs c + 1) * C.cabs (w - z)) ≤
            (C.cabs c + 1) * (ε / (C.cabs c + 1) * C.cabs (w - z)) := by
    apply R.mul_le_mul_of_nonneg_right
    · have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (C.cabs c); rwa [R.add_zero] at this
    · exact R.mul_nonneg (R.le_of_lt (R.div_pos hε hB)) (C.cabs_nonneg _)
  have hne : C.cabs c + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hB; exact hB)
  rw [← R.mul_assoc (C.cabs c + 1), R.mul_comm (C.cabs c + 1) (ε / (C.cabs c + 1)), R.div_mul_cancel hne] at h2
  exact R.le_trans h1 h2

theorem HasCDerivAt.mul_sub_const {g : C → C} {g' a z : C} (hg : HasCDerivAt g g' z) :
    HasCDerivAt (fun w => (w - a) * g w) ((z - a) * g' + g z) z := fun ε hε => by
  -- (w-a)g(w) - (z-a)g(z) - ((z-a)g' + g(z))(w-z)
  -- = (z-a)(g(w) - g(z) - g'(w-z)) + (w-z)(g(w) - g(z))
  have hB1 : 0 < C.cabs (z - a) + 1 := R.lt_of_le_of_lt (C.cabs_nonneg _) (by
    have := R.add_lt_add_left R.zero_lt_one (C.cabs (z - a)); rwa [R.add_zero] at this)
  rcases hg (ε / 2 / (C.cabs (z - a) + 1)) (R.div_pos (R.half_pos hε) hB1) with ⟨δ1, hδ1, hD1⟩
  rcases hg 1 R.zero_lt_one with ⟨δ2, hδ2, hD2⟩
  have hB2 : 0 < C.cabs g' + 1 := R.lt_of_le_of_lt (C.cabs_nonneg _) (by
    have := R.add_lt_add_left R.zero_lt_one (C.cabs g'); rwa [R.add_zero] at this)
  let δ3 := ε / 2 / (C.cabs g' + 1)
  have hδ3 : 0 < δ3 := R.div_pos (R.half_pos hε) hB2
  let δ12 := @ite _ (δ1 ≤ δ2) (Classical.propDecidable _) δ1 δ2
  let δ := @ite _ (δ12 ≤ δ3) (Classical.propDecidable _) δ12 δ3
  have hδ12_pos : 0 < δ12 := by unfold δ12; split <;> assumption
  have hδpos : 0 < δ := by unfold δ; split <;> assumption
  have hδle12 : δ ≤ δ12 := by unfold δ; split; exact R.le_refl _; next h => exact R.le_of_lt (R.lt_iff_not_le.mpr h)
  have hδle1 : δ ≤ δ1 := R.le_trans hδle12 (by unfold δ12; split; exact R.le_refl _; next h => exact R.le_of_lt (R.lt_iff_not_le.mpr h))
  have hδle2 : δ ≤ δ2 := R.le_trans hδle12 (by unfold δ12; split; assumption; exact R.le_refl _)
  have hδle3 : δ ≤ δ3 := by unfold δ; split; assumption; exact R.le_refl _
  refine ⟨δ, hδpos, fun w hw => ?_⟩
  have heq : (w - a) * g w - (z - a) * g z - ((z - a) * g' + g z) * (w - z) =
      (z - a) * (g w - g z - g' * (w - z)) + (w - z) * (g w - g z) := by
    have hwa : w - a = (z - a) + (w - z) := by
      simp only [C.sub_eq_add_neg]
      calc w + (-a) = (w + (-z)) + (z + (-a)) := by
            rw [C.add_assoc w (-z), ← C.add_assoc (-z) z (-a), C.neg_add_cancel, C.zero_add]
        _ = (z + (-a)) + (w + (-z)) := C.add_comm _ _
    rw [hwa, C.right_distrib, C.right_distrib]
    have h1 : (z - a) * (g w - g z - g' * (w - z)) = (z - a) * g w - (z - a) * g z - (z - a) * g' * (w - z) := by
      calc (z - a) * (g w - g z - g' * (w - z))
          = (z - a) * ((g w - g z) + -(g' * (w - z))) := rfl
        _ = (z - a) * (g w - g z) + -((z - a) * (g' * (w - z))) := by rw [C.left_distrib, C.mul_neg]
        _ = ((z - a) * g w + -((z - a) * g z)) + -((z - a) * g' * (w - z)) := by
            rw [C.sub_eq_add_neg (g w) (g z), C.left_distrib, C.mul_neg, C.mul_assoc]
    have h2 : (w - z) * (g w - g z) = (w - z) * g w - g z * (w - z) := by
      calc (w - z) * (g w - g z) = (w - z) * (g w + -(g z)) := rfl
        _ = (w - z) * g w + -((w - z) * g z) := by rw [C.left_distrib, C.mul_neg]
        _ = (w - z) * g w - g z * (w - z) := by rw [C.mul_comm (w - z) (g z)]; rfl
    rw [h1, h2]
    simp only [C.sub_eq_add_neg]; rw [C.neg_add]
    let A := (z + -a) * g w; let B := (w + -z) * g w; let D := -((z + -a) * g z)
    let E := -((z + -a) * g' * (w + -z)); let F := -(g z * (w + -z))
    calc (A + B) + D + (E + F) = ((A + D) + B) + (E + F) := by
          congr 1; rw [C.add_assoc A B D, C.add_comm B D, ← C.add_assoc A D B]
      _ = (A + D) + (B + (E + F)) := C.add_assoc _ _ _
      _ = (A + D) + ((E + B) + F) := by rw [← C.add_assoc B E F, C.add_comm B E]
      _ = ((A + D) + E) + (B + F) := by rw [C.add_assoc E B F, ← C.add_assoc (A + D) E]
  rw [heq]
  have ht1 : C.cabs ((z - a) * (g w - g z - g' * (w - z))) ≤ ε / 2 * C.cabs (w - z) := by
    rw [C.cabs_mul]
    have h1 := R.mul_le_mul_of_nonneg_left (hD1 w (R.lt_of_lt_of_le hw hδle1)) (C.cabs_nonneg (z - a))
    have h2 : C.cabs (z - a) * (ε / 2 / (C.cabs (z - a) + 1) * C.cabs (w - z)) ≤
              (C.cabs (z - a) + 1) * (ε / 2 / (C.cabs (z - a) + 1) * C.cabs (w - z)) := by
      apply R.mul_le_mul_of_nonneg_right
      · have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (C.cabs (z - a)); rwa [R.add_zero] at this
      · exact R.mul_nonneg (R.le_of_lt (R.div_pos (R.half_pos hε) hB1)) (C.cabs_nonneg _)
    have hne : C.cabs (z - a) + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hB1; exact hB1)
    rw [← R.mul_assoc (C.cabs (z - a) + 1), R.mul_comm (C.cabs (z - a) + 1) (ε / 2 / (C.cabs (z - a) + 1)), R.div_mul_cancel hne] at h2
    exact R.le_trans h1 h2
  have ht2 : C.cabs ((w - z) * (g w - g z)) ≤ ε / 2 * C.cabs (w - z) := by
    rw [C.cabs_mul]
    have hgw : C.cabs (g w - g z) ≤ (C.cabs g' + 1) * C.cabs (w - z) := by
      have hsplit : g w - g z = (g w - g z - g' * (w - z)) + g' * (w - z) := by
        simp only [C.sub_eq_add_neg]; rw [C.add_assoc, C.neg_add_cancel, C.add_zero]
      rw [hsplit]
      have h1 := hD2 w (R.lt_of_lt_of_le hw hδle2)
      rw [R.one_mul] at h1
      have h2 := C.cabs_add_le (g w - g z - g' * (w - z)) (g' * (w - z))
      rw [C.cabs_mul] at h2
      have h3 := R.add_le_add_right h1 (C.cabs g' * C.cabs (w - z))
      have h4 : C.cabs (w - z) + C.cabs g' * C.cabs (w - z) = (C.cabs g' + 1) * C.cabs (w - z) := by
        rw [R.right_distrib, R.one_mul, R.add_comm]
      rw [h4] at h3
      exact R.le_trans h2 h3
    have h1 := R.mul_le_mul_of_nonneg_left hgw (C.cabs_nonneg (w - z))
    have h2 : C.cabs (w - z) * ((C.cabs g' + 1) * C.cabs (w - z)) ≤
              δ3 * ((C.cabs g' + 1) * C.cabs (w - z)) :=
      R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.lt_of_lt_of_le hw hδle3))
        (R.mul_nonneg (R.le_of_lt hB2) (C.cabs_nonneg _))
    have hne : C.cabs g' + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hB2; exact hB2)
    have hsimp : δ3 * ((C.cabs g' + 1) * C.cabs (w - z)) = ε / 2 * C.cabs (w - z) := by
      unfold δ3; rw [← R.mul_assoc, R.div_mul_cancel hne]
    rw [hsimp] at h2
    exact R.le_trans h1 h2
  have hsum := R.add_le_add ht1 ht2
  rw [← R.right_distrib, R.half_add_half] at hsum
  exact R.le_trans (C.cabs_add_le _ _) hsum

theorem HasCDerivAt.comp_linear {f : C → C} {f' : C} (a b t : C)
    (hf : HasCDerivAt f f' (a + b * t)) :
    HasCDerivAt (fun s => f (a + b * s)) (f' * b) t := fun ε hε => by
  have hB : 0 < C.cabs b + 1 := R.lt_of_le_of_lt (C.cabs_nonneg b) (by
    have := R.add_lt_add_left R.zero_lt_one (C.cabs b); rwa [R.add_zero] at this)
  rcases hf (ε / (C.cabs b + 1)) (R.div_pos hε hB) with ⟨δ1, hδ1, hD1⟩
  refine ⟨δ1 / (C.cabs b + 1), R.div_pos hδ1 hB, fun s hs => ?_⟩
  have hdiff : (a + b * s) - (a + b * t) = b * (s - t) := by
    simp only [C.sub_eq_add_neg]; rw [C.left_distrib, C.mul_neg, C.neg_add]
    calc (a + b * s) + ((-a) + -(b * t))
        = (a + (-a)) + (b * s + -(b * t)) := by
          rw [C.add_assoc a (b * s), ← C.add_assoc (b * s) (-a), C.add_comm (b * s) (-a),
              C.add_assoc (-a) (b * s), ← C.add_assoc a (-a)]
      _ = b * s + -(b * t) := by rw [C.add_neg_cancel, C.zero_add]
  have hlt : C.cabs ((a + b * s) - (a + b * t)) < δ1 := by
    rw [hdiff, C.cabs_mul]
    have h1 : C.cabs b * C.cabs (s - t) ≤ (C.cabs b + 1) * C.cabs (s - t) := by
      apply R.mul_le_mul_of_nonneg_right _ (C.cabs_nonneg _)
      have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (C.cabs b); rwa [R.add_zero] at this
    have h2 := R.mul_lt_mul_of_pos_left hs hB
    have hne : C.cabs b + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hB; exact hB)
    rw [R.mul_comm (C.cabs b + 1) (δ1 / (C.cabs b + 1)), R.div_mul_cancel hne] at h2
    exact R.lt_of_le_of_lt h1 h2
  have hstep := hD1 (a + b * s) hlt
  rw [hdiff, ← C.mul_assoc, C.cabs_mul] at hstep
  have h2 : ε / (C.cabs b + 1) * (C.cabs b * C.cabs (s - t)) ≤
            ε / (C.cabs b + 1) * ((C.cabs b + 1) * C.cabs (s - t)) := by
    apply R.mul_le_mul_of_nonneg_left _ (R.le_of_lt (R.div_pos hε hB))
    apply R.mul_le_mul_of_nonneg_right _ (C.cabs_nonneg _)
    have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (C.cabs b); rwa [R.add_zero] at this
  have hne : C.cabs b + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hB; exact hB)
  rw [← R.mul_assoc (ε / (C.cabs b + 1)) (C.cabs b + 1), R.div_mul_cancel hne] at h2
  exact R.le_trans hstep h2

/-! ### Iterated Complex Derivatives and Zero Multiplicity -/

def HasIterCDeriv (f : C → C) (D : Nat → C → C) : Prop :=
  D 0 = f ∧ ∀ k z, HasCDerivAt (D k) (D (k + 1) z) z

theorem HasIterCDeriv.unique {f : C → C} {D1 D2 : Nat → C → C}
    (h1 : HasIterCDeriv f D1) (h2 : HasIterCDeriv f D2) :
    ∀ k z, D1 k z = D2 k z := by
  intro k
  induction k with
  | zero => intro z; rw [h1.1, h2.1]
  | succ k ih =>
    intro z
    have hfun : D1 k = D2 k := funext ih
    have hd1 := h1.2 k z
    rw [hfun] at hd1
    exact HasCDerivAt.unique hd1 (h2.2 k z)

theorem HasIterCDeriv.add {f g : C → C} {Df Dg : Nat → C → C}
    (hf : HasIterCDeriv f Df) (hg : HasIterCDeriv g Dg) :
    HasIterCDeriv (fun z => f z + g z) (fun k z => Df k z + Dg k z) := by
  refine ⟨funext fun z => by dsimp only; rw [hf.1, hg.1], fun k z => HasCDerivAt.add (hf.2 k z) (hg.2 k z)⟩

theorem HasIterCDeriv.neg {f : C → C} {Df : Nat → C → C} (hf : HasIterCDeriv f Df) :
    HasIterCDeriv (fun z => -f z) (fun k z => -Df k z) := by
  refine ⟨funext fun z => by dsimp only; rw [hf.1], fun k z => HasCDerivAt.neg (hf.2 k z)⟩

theorem HasIterCDeriv.const_mul (c : C) {f : C → C} {Df : Nat → C → C} (hf : HasIterCDeriv f Df) :
    HasIterCDeriv (fun z => c * f z) (fun k z => c * Df k z) := by
  refine ⟨funext fun z => by dsimp only; rw [hf.1], fun k z => HasCDerivAt.const_mul c (hf.2 k z)⟩

-- Key lemma: multiplying by (z - a) shifts derivatives cleanly!
def mulSubIter (a : C) (Dg : Nat → C → C) : Nat → C → C
  | 0, z => (z - a) * Dg 0 z
  | k + 1, z => (z - a) * Dg (k + 1) z + C.ofNat (k + 1) * Dg k z

theorem HasIterCDeriv.mul_sub (a : C) {g : C → C} {Dg : Nat → C → C} (hg : HasIterCDeriv g Dg) :
    HasIterCDeriv (fun z => (z - a) * g z) (mulSubIter a Dg) := by
  refine ⟨funext fun z => by unfold mulSubIter; rw [hg.1], fun k z => ?_⟩
  cases k with
  | zero =>
    change HasCDerivAt (fun w => (w - a) * Dg 0 w) ((z - a) * Dg 1 z + C.ofNat 1 * Dg 0 z) z
    have h := HasCDerivAt.mul_sub_const (a := a) (hg.2 0 z)
    have h1 : C.ofNat 1 * Dg 0 z = Dg 0 z := C.one_mul _
    rwa [h1]
  | succ k =>
    change HasCDerivAt (fun w => (w - a) * Dg (k + 1) w + C.ofNat (k + 1) * Dg k w)
      ((z - a) * Dg (k + 2) z + C.ofNat (k + 2) * Dg (k + 1) z) z
    have h1 := HasCDerivAt.mul_sub_const (a := a) (hg.2 (k + 1) z)
    have h2 := HasCDerivAt.const_mul (C.ofNat (k + 1)) (hg.2 k z)
    have hsum := HasCDerivAt.add h1 h2
    have heq : ((z - a) * Dg (k + 2) z + Dg (k + 1) z) + C.ofNat (k + 1) * Dg (k + 1) z =
        (z - a) * Dg (k + 2) z + C.ofNat (k + 2) * Dg (k + 1) z := by
      rw [C.add_assoc]
      congr 1
      have h1_mul : Dg (k + 1) z = C.ofNat 1 * Dg (k + 1) z := (C.one_mul _).symm
      conv => lhs; arg 1; rw [h1_mul]
      rw [← C.right_distrib, C.add_comm (C.ofNat 1)]
      congr 1
      unfold C.ofNat; rw [← C.ofR_add, ← R.ofNat_add]
    rwa [heq] at hsum

-- Inductive zero multiplicity for (z - a)^d * g(z) at z = a!
theorem mul_cpow_sub_iter (a : C) (d : Nat) {g : C → C} {Dg : Nat → C → C}
    (hg : HasIterCDeriv g Dg) :
    ∃ Dh : Nat → C → C, HasIterCDeriv (fun z => C.cpow (z - a) d * g z) Dh ∧
      (∀ k, k < d → Dh k a = 0) ∧ Dh d a = C.ofNat (fact d) * g a := by
  induction d with
  | zero =>
    refine ⟨Dg, ?_, fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
    · refine ⟨funext fun z => by rw [C.cpow_zero, C.one_mul, hg.1], hg.2⟩
    · rw [fact_zero, hg.1]; exact (C.one_mul (g a)).symm
  | succ d ih =>
    rcases ih with ⟨Dh, hDh, hzero, hval⟩
    refine ⟨mulSubIter a Dh, ?_, ?_, ?_⟩
    · have hmul := HasIterCDeriv.mul_sub a hDh
      have hfun : (fun z => C.cpow (z - a) (d + 1) * g z) =
                  (fun z => (z - a) * (C.cpow (z - a) d * g z)) := funext fun z => by
        rw [C.cpow_succ, C.mul_comm (C.cpow (z - a) d) (z - a), C.mul_assoc]
      rw [hfun]; exact hmul
    · intro k hk
      cases k with
      | zero => change (a - a) * Dh 0 a = 0; rw [C.sub_self, C.zero_mul]
      | succ k =>
        change (a - a) * Dh (k + 1) a + C.ofNat (k + 1) * Dh k a = 0
        rw [C.sub_self, C.zero_mul, C.zero_add, hzero k (Nat.lt_of_succ_lt_succ hk), C.mul_zero]
    · change (a - a) * Dh (d + 1) a + C.ofNat (d + 1) * Dh d a = _
      rw [C.sub_self, C.zero_mul, C.zero_add, hval, ← C.mul_assoc]
      congr 1
      unfold C.ofNat; rw [← C.ofR_mul, ← R.ofNat_mul, fact_succ]

/-! ### Global Power Series and Term-by-Term Differentiation -/

theorem cpow_sub_deriv_bound (z w : C) (r : R) (hz : C.cabs z ≤ r) (hwz : C.cabs (w - z) ≤ 1)
    (n : Nat) :
    C.cabs (C.cpow w n - C.cpow z n - C.ofNat n * C.cpow z (n - 1) * (w - z)) ≤
      C.cabs (w - z) * C.cabs (w - z) * R.rpow (r + 2) n := by
  -- Use induction on n!
  have hr0 : 0 ≤ r := R.le_trans (C.cabs_nonneg z) hz
  have h1r : 1 ≤ r + 2 := by
    have h0 : (0 : R) ≤ r + 1 := R.add_le_add hr0 (R.le_of_lt R.zero_lt_one) |> fun h => by rwa [R.add_zero] at h
    have h2 : r + 2 = (r + 1) + 1 := by
      have : (2 : R) = 1 + 1 := by change R.ofNat (1 + 1) = 1 + 1; rw [R.ofNat_add]; rfl
      rw [this, R.add_assoc]
    rw [h2]; have := R.add_le_add_right h0 1; rwa [R.zero_add] at this
  have hw_le : C.cabs w ≤ r + 1 := by
    have hsplit : w = z + (w - z) := by
      rw [C.sub_eq_add_neg, C.add_comm w (-z), ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    rw [hsplit]
    exact R.le_trans (C.cabs_add_le z (w - z)) (R.add_le_add hz hwz)
  have hdiff_pow : ∀ k : Nat, C.cabs (C.cpow w k - C.cpow z k) ≤
      C.cabs (w - z) * (R.ofNat k * R.rpow (r + 1) (k - 1)) := by
    intro k
    induction k with
    | zero =>
      rw [C.cpow_zero, C.cpow_zero, C.sub_self, C.cabs_zero]; change 0 ≤ C.cabs (w - z) * (0 * R.rpow (r + 1) 0); rw [R.zero_mul, R.mul_zero]
      exact R.le_refl 0
    | succ k ihk =>
      have hsplit : C.cpow w (k + 1) - C.cpow z (k + 1) =
          (C.cpow w k - C.cpow z k) * w + C.cpow z k * (w - z) := by
        rw [C.cpow_succ, C.cpow_succ]
        simp only [C.sub_eq_add_neg]
        rw [C.right_distrib, C.left_distrib, C.neg_mul, C.mul_neg]
        calc C.cpow w k * w + -(C.cpow z k * z)
            = C.cpow w k * w + ((-(C.cpow z k * w) + C.cpow z k * w) + -(C.cpow z k * z)) := by
              rw [C.neg_add_cancel, C.zero_add]
          _ = (C.cpow w k * w + -(C.cpow z k * w)) + (C.cpow z k * w + -(C.cpow z k * z)) := by
              rw [C.add_assoc, ← C.add_assoc (C.cpow w k * w)]
      rw [hsplit]
      have ht1 : C.cabs ((C.cpow w k - C.cpow z k) * w) ≤
          C.cabs (w - z) * (R.ofNat k * R.rpow (r + 1) k) := by
        rw [C.cabs_mul]
        have h1 := R.mul_le_mul_of_nonneg_right ihk (C.cabs_nonneg w)
        have h2 := R.mul_le_mul_of_nonneg_left hw_le
          (R.mul_nonneg (C.cabs_nonneg (w - z)) (R.mul_nonneg (R.ofNat_nonneg k) (R.rpow_nonneg (R.le_trans hr0 (by
            have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) r; rwa [R.add_zero] at this)) (k - 1))))
        have h3 : R.ofNat k * R.rpow (r + 1) (k - 1) * (r + 1) = R.ofNat k * R.rpow (r + 1) k := by
          cases k with
          | zero => change 0 * R.rpow (r + 1) 0 * (r + 1) = 0 * R.rpow (r + 1) 0; rw [R.zero_mul, R.zero_mul]
          | succ j =>
            simp only [Nat.add_sub_cancel]
            rw [R.mul_assoc, ← R.rpow_succ]
        rw [R.mul_assoc (C.cabs (w - z)) (R.ofNat k * R.rpow (r + 1) (k - 1)) (r + 1), h3] at h2
        exact R.le_trans h1 h2
      have ht2 : C.cabs (C.cpow z k * (w - z)) ≤ C.cabs (w - z) * R.rpow (r + 1) k := by
        rw [C.cabs_mul, R.mul_comm, C.cabs_cpow]
        apply R.mul_le_mul_of_nonneg_left _ (C.cabs_nonneg _)
        exact R.rpow_le_rpow (C.cabs_nonneg z) (R.le_trans hz (by
          have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) r; rwa [R.add_zero] at this)) k
      have hsum := R.add_le_add ht1 ht2
      have hcomb : C.cabs (w - z) * (R.ofNat k * R.rpow (r + 1) k) + C.cabs (w - z) * R.rpow (r + 1) k =
          C.cabs (w - z) * (R.ofNat (k + 1) * R.rpow (r + 1) k) := by
        rw [← R.left_distrib, R.ofNat_add, R.ofNat_one, R.right_distrib, R.one_mul]
      rw [hcomb] at hsum
      simp only [Nat.add_sub_cancel]
      exact R.le_trans (C.cabs_add_le _ _) hsum
  -- Now prove the main bound by induction on n using (r + 2)^n ≥ (n + 1)(r + 1)^(n-1)
  have hbinom_bound : ∀ k : Nat, R.ofNat (k + 1) * R.rpow (r + 1) k ≤ R.rpow (r + 2) (k + 1) := by
    intro k
    have hr1 : 0 ≤ r + 1 := R.add_le_add hr0 (R.le_of_lt R.zero_lt_one) |> fun h => by rwa [R.add_zero] at h
    induction k with
    | zero =>
      change 1 * 1 ≤ R.rpow (r + 2) 1; rw [R.mul_one, R.rpow_succ, R.rpow_zero, R.one_mul]; exact h1r
    | succ k ihk =>
      have h1 : R.rpow (r + 2) (k + 2) = R.rpow (r + 2) (k + 1) * (r + 1) + R.rpow (r + 2) (k + 1) := by
        have h2 : r + 2 = (r + 1) + 1 := by
          have : (2 : R) = 1 + 1 := by change R.ofNat (1 + 1) = 1 + 1; rw [R.ofNat_add]; rfl
          rw [this, R.add_assoc]
        rw [R.rpow_succ (r + 2) (k + 1), h2, R.left_distrib, R.mul_one]
      have ha : R.ofNat (k + 1) * R.rpow (r + 1) (k + 1) ≤ R.rpow (r + 2) (k + 1) * (r + 1) := by
        rw [R.rpow_succ (r + 1) k, ← R.mul_assoc]
        exact R.mul_le_mul_of_nonneg_right ihk hr1
      have hb : R.rpow (r + 1) (k + 1) ≤ R.rpow (r + 2) (k + 1) := by
        apply R.rpow_le_rpow hr1 _ (k + 1)
        have h2 : r + 2 = (r + 1) + 1 := by
          have : (2 : R) = 1 + 1 := by change R.ofNat (1 + 1) = 1 + 1; rw [R.ofNat_add]; rfl
          rw [this, R.add_assoc]
        rw [h2]; have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (r + 1); rwa [R.add_zero] at this
      rw [h1, R.ofNat_add, R.ofNat_one, R.right_distrib, R.one_mul]
      exact R.add_le_add ha hb
  induction n with
  | zero =>
    rw [C.cpow_zero, C.cpow_zero, C.sub_self]
    change C.cabs (0 - C.ofR 0 * C.cpow z 0 * (w - z)) ≤ _
    have h0 : C.ofR 0 = 0 := rfl
    rw [h0, C.zero_mul, C.zero_mul, C.sub_self, C.cabs_zero]
    exact R.mul_nonneg (R.mul_nonneg (C.cabs_nonneg _) (C.cabs_nonneg _)) (R.rpow_nonneg (R.le_trans (R.le_of_lt R.zero_lt_one) h1r) 0)
  | succ n ihn =>
    cases n with
    | zero =>
      change C.cabs (C.cpow w 1 - C.cpow z 1 - C.ofNat 1 * C.cpow z 0 * (w - z)) ≤ _
      have hw1 : C.cpow w 1 = w := by rw [C.cpow_succ, C.cpow_zero, C.one_mul]
      have hz1 : C.cpow z 1 = z := by rw [C.cpow_succ, C.cpow_zero, C.one_mul]
      have hc1 : C.ofNat 1 * C.cpow z 0 = 1 := by rw [C.cpow_zero, C.mul_one]; rfl
      rw [hw1, hz1, hc1, C.one_mul, C.sub_self, C.cabs_zero]
      exact R.mul_nonneg (R.mul_nonneg (C.cabs_nonneg _) (C.cabs_nonneg _))
        (R.rpow_nonneg (R.le_trans (R.le_of_lt R.zero_lt_one) h1r) 1)
    | succ m =>
      -- n = m + 2:
      -- w^{m+2} - z^{m+2} - (m+2) z^{m+1} (w-z)
      -- = z * (w^{m+1} - z^{m+1} - (m+1) z^m (w-z)) + (w - z) * (w^{m+1} - z^{m+1})
      have hsplit : C.cpow w (m + 2) - C.cpow z (m + 2) - C.ofNat (m + 2) * C.cpow z (m + 1) * (w - z) =
          z * (C.cpow w (m + 1) - C.cpow z (m + 1) - C.ofNat (m + 1) * C.cpow z m * (w - z)) +
          (w - z) * (C.cpow w (m + 1) - C.cpow z (m + 1)) := by
        have hstep1 : C.cpow w (m + 2) = z * C.cpow w (m + 1) + (w - z) * C.cpow w (m + 1) := by
          rw [C.cpow_succ, C.mul_comm (C.cpow w (m + 1)) w, ← C.right_distrib]
          congr 1; simp only [C.sub_eq_add_neg]; rw [C.add_comm w (-z), ← C.add_assoc z (-z) w, C.add_neg_cancel, C.zero_add]
        have hstep2 : C.cpow z (m + 2) = z * C.cpow z (m + 1) := by
          rw [C.cpow_succ, C.mul_comm]
        have hstep3 : C.ofNat (m + 2) * C.cpow z (m + 1) * (w - z) =
            z * (C.ofNat (m + 1) * C.cpow z m * (w - z)) + (w - z) * C.cpow z (m + 1) := by
          have hm : C.ofNat (m + 2) = C.ofNat (m + 1) + 1 := by
            change C.ofR (R.ofNat (m + 2)) = C.ofR (R.ofNat (m + 1)) + C.ofR (R.ofNat 1)
            rw [← C.ofR_add, ← R.ofNat_add]
          rw [hm, C.right_distrib, C.one_mul, C.right_distrib, C.mul_comm (C.cpow z (m + 1)) (w - z)]
          congr 1
          rw [C.cpow_succ, C.mul_comm (C.cpow z m) z, ← C.mul_assoc (C.ofNat (m + 1)) z,
              C.mul_comm (C.ofNat (m + 1)) z, C.mul_assoc z, C.mul_assoc z]
        have hr1 : z * (C.cpow w (m + 1) - C.cpow z (m + 1) - C.ofNat (m + 1) * C.cpow z m * (w - z)) =
            z * C.cpow w (m + 1) - z * C.cpow z (m + 1) - z * (C.ofNat (m + 1) * C.cpow z m * (w - z)) := by
          calc z * (C.cpow w (m + 1) - C.cpow z (m + 1) - C.ofNat (m + 1) * C.cpow z m * (w - z))
              = z * ((C.cpow w (m + 1) - C.cpow z (m + 1)) + -(C.ofNat (m + 1) * C.cpow z m * (w - z))) := rfl
            _ = z * (C.cpow w (m + 1) - C.cpow z (m + 1)) + -(z * (C.ofNat (m + 1) * C.cpow z m * (w - z))) := by
                rw [C.left_distrib, C.mul_neg]
            _ = (z * C.cpow w (m + 1) + -(z * C.cpow z (m + 1))) + -(z * (C.ofNat (m + 1) * C.cpow z m * (w - z))) := by
                rw [C.sub_eq_add_neg (C.cpow w (m + 1)) (C.cpow z (m + 1)), C.left_distrib, C.mul_neg]
        have hr2 : (w - z) * (C.cpow w (m + 1) - C.cpow z (m + 1)) =
            (w - z) * C.cpow w (m + 1) - (w - z) * C.cpow z (m + 1) := by
          calc (w - z) * (C.cpow w (m + 1) - C.cpow z (m + 1))
              = (w - z) * (C.cpow w (m + 1) + -(C.cpow z (m + 1))) := rfl
            _ = (w - z) * C.cpow w (m + 1) + -((w - z) * C.cpow z (m + 1)) := by
                rw [C.left_distrib, C.mul_neg]
        rw [hstep1, hstep2, hstep3, hr1, hr2]
        simp only [C.sub_eq_add_neg]; rw [C.neg_add]
        let A := z * C.cpow w (m + 1); let B := (w + -z) * C.cpow w (m + 1)
        let D := -(z * C.cpow z (m + 1)); let E := -(z * (C.ofNat (m + 1) * C.cpow z m * (w + -z)))
        let F := -((w + -z) * C.cpow z (m + 1))
        calc (A + B) + D + (E + F) = ((A + D) + B) + (E + F) := by
              congr 1; rw [C.add_assoc A B D, C.add_comm B D, ← C.add_assoc A D B]
          _ = (A + D) + (B + (E + F)) := C.add_assoc _ _ _
          _ = (A + D) + ((E + B) + F) := by rw [← C.add_assoc B E F, C.add_comm B E]
          _ = ((A + D) + E) + (B + F) := by rw [C.add_assoc E B F, ← C.add_assoc (A + D) E]
      simp only [Nat.add_sub_cancel] at ihn ⊢
      rw [hsplit]
      have ht1 : C.cabs (z * (C.cpow w (m + 1) - C.cpow z (m + 1) - C.ofNat (m + 1) * C.cpow z m * (w - z))) ≤
          C.cabs (w - z) * C.cabs (w - z) * (R.rpow (r + 2) (m + 1) * (r + 1)) := by
        rw [C.cabs_mul]
        have h1 := R.mul_le_mul_of_nonneg_left ihn (C.cabs_nonneg z)
        have hz1 : C.cabs z ≤ r + 1 := R.le_trans hz (by
          have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) r; rwa [R.add_zero] at this)
        have h2 := R.mul_le_mul_of_nonneg_right hz1
          (R.mul_nonneg (R.mul_nonneg (C.cabs_nonneg (w - z)) (C.cabs_nonneg (w - z)))
            (R.rpow_nonneg (R.le_trans (R.le_of_lt R.zero_lt_one) h1r) (m + 1)))
        have hre : (r + 1) * (C.cabs (w - z) * C.cabs (w - z) * R.rpow (r + 2) (m + 1)) =
            C.cabs (w - z) * C.cabs (w - z) * (R.rpow (r + 2) (m + 1) * (r + 1)) := by
          rw [R.mul_comm (r + 1), R.mul_assoc]
        rw [hre] at h2
        exact R.le_trans h1 h2
      have ht2 : C.cabs ((w - z) * (C.cpow w (m + 1) - C.cpow z (m + 1))) ≤
          C.cabs (w - z) * C.cabs (w - z) * R.rpow (r + 2) (m + 1) := by
        rw [C.cabs_mul]
        have h1 := R.mul_le_mul_of_nonneg_left (hdiff_pow (m + 1)) (C.cabs_nonneg (w - z))
        simp only [Nat.add_sub_cancel] at h1
        rw [← R.mul_assoc] at h1
        exact R.le_trans h1 (R.mul_le_mul_of_nonneg_left (hbinom_bound m)
          (R.mul_nonneg (C.cabs_nonneg _) (C.cabs_nonneg _)))
      have hsum := R.add_le_add ht1 ht2
      have hcomb : C.cabs (w - z) * C.cabs (w - z) * (R.rpow (r + 2) (m + 1) * (r + 1)) +
                   C.cabs (w - z) * C.cabs (w - z) * R.rpow (r + 2) (m + 1) =
                   C.cabs (w - z) * C.cabs (w - z) * R.rpow (r + 2) (m + 2) := by
        rw [← R.left_distrib]
        congr 1
        have h2 : r + 2 = (r + 1) + 1 := by
          have : (2 : R) = 1 + 1 := by change R.ofNat (1 + 1) = 1 + 1; rw [R.ofNat_add]; rfl
          rw [this, R.add_assoc]
        calc R.rpow (r + 2) (m + 1) * (r + 1) + R.rpow (r + 2) (m + 1)
            = R.rpow (r + 2) (m + 1) * (r + 1) + R.rpow (r + 2) (m + 1) * 1 := by rw [R.mul_one]
          _ = R.rpow (r + 2) (m + 1) * ((r + 1) + 1) := (R.left_distrib _ _ _).symm
          _ = R.rpow (r + 2) (m + 2) := by rw [← h2]; rfl
      rw [hcomb] at hsum
      exact R.le_trans (C.cabs_add_le _ _) hsum

-- Entire power series structure
structure EntireSeries where
  coeff : Nat → C
  dom : Nat → R
  dom_nonneg : ∀ n, 0 ≤ dom n
  coeff_le : ∀ n, C.cabs (coeff n) ≤ dom n
  bound : R → R
  bound_spec : ∀ r : R, 0 ≤ r → ∀ N : Nat, finSumR (fun n => dom n * R.rpow r n) N ≤ bound r

namespace EntireSeries

noncomputable def eval (s : EntireSeries) (z : C) : C :=
  cseries (fun n => s.coeff n * C.cpow z n)
    (fun n => s.dom n * R.rpow (C.cabs z) n)
    (s.bound (C.cabs z))
    (fun n => R.mul_nonneg (s.dom_nonneg n) (R.rpow_nonneg (C.cabs_nonneg z) n))
    (fun n => by rw [C.cabs_mul, C.cabs_cpow]; exact R.mul_le_mul_of_nonneg_right (s.coeff_le n) (R.rpow_nonneg (C.cabs_nonneg z) n))
    (s.bound_spec (C.cabs z) (C.cabs_nonneg z))

theorem tendsto_eval (s : EntireSeries) (z : C) :
    C.TendstoC (fun N => finSumC (fun n => s.coeff n * C.cpow z n) N) (s.eval z) :=
  tendsto_cseries _ _ _ _ _ _

theorem cabs_eval_le (s : EntireSeries) (z : C) :
    C.cabs (s.eval z) ≤ s.bound (C.cabs z) :=
  cabs_cseries_le _ _ _ _ _ _

-- Formal derivative of an entire power series is again an EntireSeries!
def deriv (s : EntireSeries) : EntireSeries where
  coeff n := C.ofNat (n + 1) * s.coeff (n + 1)
  dom n := R.ofNat (n + 1) * s.dom (n + 1)
  dom_nonneg n := R.mul_nonneg (R.ofNat_nonneg (n + 1)) (s.dom_nonneg (n + 1))
  coeff_le n := by
    rw [C.cabs_mul]; unfold C.ofNat; rw [C.cabs_ofR, R.abs_of_nonneg (R.ofNat_nonneg (n + 1))]
    exact R.mul_le_mul_of_nonneg_left (s.coeff_le (n + 1)) (R.ofNat_nonneg (n + 1))
  bound r := s.bound (r + 1)
  bound_spec r hr N := by
    have h1 : finSumR (fun n => R.ofNat (n + 1) * s.dom (n + 1) * R.rpow r n) N ≤
              finSumR (fun n => s.dom (n + 1) * R.rpow (r + 1) (n + 1)) N := by
      apply finSumR_le_finSumR; intro n
      rw [R.mul_comm (R.ofNat (n + 1)) (s.dom (n + 1)), R.mul_assoc]
      apply R.mul_le_mul_of_nonneg_left _ (s.dom_nonneg (n + 1))
      -- (n + 1) * r^n ≤ (r + 1)^{n + 1}
      clear s N
      induction n with
      | zero =>
        change 1 * 1 ≤ R.rpow (r + 1) 1
        rw [R.mul_one, R.rpow_succ, R.rpow_zero, R.one_mul]
        have := R.add_le_add_right hr 1; rwa [R.zero_add] at this
      | succ k ihk =>
        rw [R.rpow_succ (r + 1) (k + 1), R.left_distrib, R.mul_one]
        have ha : R.ofNat (k + 1) * R.rpow r (k + 1) ≤ R.rpow (r + 1) (k + 1) * r := by
          rw [R.rpow_succ, ← R.mul_assoc]
          exact R.mul_le_mul_of_nonneg_right ihk hr
        have hb : R.rpow r (k + 1) ≤ R.rpow (r + 1) (k + 1) :=
          R.rpow_le_rpow hr (by have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) r; rwa [R.add_zero] at this) (k + 1)
        rw [R.ofNat_add, R.ofNat_one, R.right_distrib, R.one_mul]
        exact R.add_le_add ha hb
    have h2 : finSumR (fun n => s.dom (n + 1) * R.rpow (r + 1) (n + 1)) N ≤
              finSumR (fun n => s.dom n * R.rpow (r + 1) n) (N + 1) := by
      have hshift : ∀ M, finSumR (fun n => s.dom n * R.rpow (r + 1) n) (M + 1) =
          s.dom 0 * R.rpow (r + 1) 0 + finSumR (fun n => s.dom (n + 1) * R.rpow (r + 1) (n + 1)) M := by
        intro M
        induction M with
        | zero => rw [finSumR_succ, finSumR_zero, finSumR_zero, R.zero_add, R.add_zero]
        | succ M ihM => rw [finSumR_succ, ihM, finSumR_succ, R.add_assoc]
      rw [hshift N]
      have h0 : 0 ≤ s.dom 0 * R.rpow (r + 1) 0 :=
        R.mul_nonneg (s.dom_nonneg 0) (R.rpow_nonneg (R.add_le_add hr (R.le_of_lt R.zero_lt_one) |> fun h => by rwa [R.add_zero] at h) 0)
      have := R.add_le_add_right h0 (finSumR (fun n => s.dom (n + 1) * R.rpow (r + 1) (n + 1)) N)
      rwa [R.zero_add] at this
    have hr1 : 0 ≤ r + 1 := R.add_le_add hr (R.le_of_lt R.zero_lt_one) |> fun h => by rwa [R.add_zero] at h
    exact R.le_trans h1 (R.le_trans h2 (s.bound_spec (r + 1) hr1 (N + 1)))

def iterDeriv (s : EntireSeries) : Nat → EntireSeries
  | 0 => s
  | k + 1 => (iterDeriv s k).deriv

theorem hasCDerivAt_eval (s : EntireSeries) (z : C) :
    HasCDerivAt s.eval (s.deriv.eval z) z := by
  intro ε hε
  let r := C.cabs z
  have hr0 : 0 ≤ r := C.cabs_nonneg z
  have hr2 : 0 ≤ r + 2 := R.add_le_add hr0 (R.ofNat_nonneg 2) |> fun h => by rwa [R.add_zero] at h
  have hBnn : 0 ≤ s.bound (r + 2) := R.le_trans (R.le_refl 0) (s.bound_spec (r + 2) hr2 0)
  have hBpos : 0 < s.bound (r + 2) + 1 := R.lt_of_le_of_lt hBnn (by
    have := R.add_lt_add_left R.zero_lt_one (s.bound (r + 2)); rwa [R.add_zero] at this)
  let δ1 := ε / (s.bound (r + 2) + 1)
  have hδ1 : 0 < δ1 := R.div_pos hε hBpos
  let δ := @ite _ (1 ≤ δ1) (Classical.propDecidable _) (1 : R) δ1
  have hδpos : 0 < δ := by unfold δ; split; exact R.zero_lt_one; exact hδ1
  have hδle1 : δ ≤ 1 := by unfold δ; split; exact R.le_refl _; next h => exact R.le_of_lt (R.lt_iff_not_le.mpr h)
  have hδle2 : δ ≤ δ1 := by unfold δ; split; assumption; exact R.le_refl _
  refine ⟨δ, hδpos, fun w hw => ?_⟩
  have hwz1 : C.cabs (w - z) ≤ 1 := R.le_of_lt (R.lt_of_lt_of_le hw hδle1)
  -- Show |eval w - eval z - deriv.eval z * (w - z)| ≤ |w - z|^2 * bound (r + 2)
  have hbound_lim : C.cabs (s.eval w - s.eval z - s.deriv.eval z * (w - z)) ≤
      C.cabs (w - z) * C.cabs (w - z) * s.bound (r + 2) := by
    let u : Nat → C := fun N =>
      finSumC (fun n => s.coeff n * C.cpow w n) (N + 1) -
      finSumC (fun n => s.coeff n * C.cpow z n) (N + 1) -
      finSumC (fun n => s.deriv.coeff n * C.cpow z n) N * (w - z)
    have htend : C.TendstoC u (s.eval w - s.eval z - s.deriv.eval z * (w - z)) := by
      intro η hη
      have hη3 := R.half_pos (R.half_pos hη)
      have hB3 : 0 < C.cabs (w - z) + 1 := R.lt_of_le_of_lt (C.cabs_nonneg _) (by
        have := R.add_lt_add_left R.zero_lt_one (C.cabs (w - z)); rwa [R.add_zero] at this)
      rcases s.tendsto_eval w (η / 2 / 2) hη3 with ⟨N1, hN1⟩
      rcases s.tendsto_eval z (η / 2 / 2) hη3 with ⟨N2, hN2⟩
      rcases s.deriv.tendsto_eval z (η / 2 / (C.cabs (w - z) + 1)) (R.div_pos (R.half_pos hη) hB3) with ⟨N3, hN3⟩
      refine ⟨Nat.max N1 (Nat.max N2 N3), fun N hN => ?_⟩
      have h1 := hN1 (N + 1) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans hN (Nat.le_succ N)))
      have h2 := hN2 (N + 1) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans hN (Nat.le_succ N))))
      have h3 := hN3 N (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hN))
      have hsplit : u N - (s.eval w - s.eval z - s.deriv.eval z * (w - z)) =
          ((finSumC (fun n => s.coeff n * C.cpow w n) (N + 1) - s.eval w) -
           (finSumC (fun n => s.coeff n * C.cpow z n) (N + 1) - s.eval z)) -
          (finSumC (fun n => s.deriv.coeff n * C.cpow z n) N - s.deriv.eval z) * (w - z) := by
        unfold u
        have hc : (finSumC (fun n => s.deriv.coeff n * C.cpow z n) N - s.deriv.eval z) * (w - z) = finSumC (fun n => s.deriv.coeff n * C.cpow z n) N * (w - z) - s.deriv.eval z * (w - z) := by rw [C.sub_eq_add_neg, C.right_distrib, C.neg_mul]; rfl
        rw [hc]; simp only [C.sub_eq_add_neg]; rw [C.neg_add, C.neg_add, C.neg_add, C.neg_add, C.neg_neg, C.neg_neg]
        let a1 := finSumC (fun n => s.coeff n * C.cpow w n) (N + 1)
        let b1 := finSumC (fun n => s.coeff n * C.cpow z n) (N + 1)
        let c1 := finSumC (fun n => s.deriv.coeff n * C.cpow z n) N * (w + -z)
        let a2 := s.eval w; let b2 := s.eval z; let c2 := s.deriv.eval z * (w + -z)
        -- Both sides are a1 + -b1 + -c1 + -a2 + b2 + c2
        have swap4 : ∀ x1 x2 y1 y2 : C, (x1 + x2) + (y1 + y2) = (x1 + y1) + (x2 + y2) := fun x1 x2 y1 y2 => by
          calc (x1 + x2) + (y1 + y2) = x1 + (x2 + (y1 + y2)) := C.add_assoc _ _ _
            _ = x1 + ((y1 + x2) + y2) := by rw [← C.add_assoc x2 y1 y2, C.add_comm x2 y1]
            _ = (x1 + y1) + (x2 + y2) := by rw [C.add_assoc y1 x2 y2, ← C.add_assoc x1 y1]
        calc (a1 + -b1 + -c1) + (-a2 + b2 + c2)
            = ((a1 + -b1) + (-a2 + b2)) + (-c1 + c2) := swap4 (a1 + -b1) (-c1) (-a2 + b2) c2
          _ = ((a1 + -a2) + (-b1 + b2)) + (-c1 + c2) := by rw [swap4 a1 (-b1) (-a2) b2]
          _ = ((a1 + -a2) + (-b1 + b2)) + (-c1 + c2) := rfl
      rw [hsplit]
      have ha : C.cabs ((finSumC (fun n => s.coeff n * C.cpow w n) (N + 1) - s.eval w) -
                        (finSumC (fun n => s.coeff n * C.cpow z n) (N + 1) - s.eval z)) < η / 2 := by
        have htri := C.cabs_add_le (finSumC (fun n => s.coeff n * C.cpow w n) (N + 1) - s.eval w)
                                   (-(finSumC (fun n => s.coeff n * C.cpow z n) (N + 1) - s.eval z))
        rw [C.cabs_neg] at htri
        have hsum := R.add_lt_add h1 h2; rw [R.half_add_half] at hsum
        exact R.lt_of_le_of_lt htri hsum
      have hb : C.cabs ((finSumC (fun n => s.deriv.coeff n * C.cpow z n) N - s.deriv.eval z) * (w - z)) < η / 2 := by
        rw [C.cabs_mul]
        have h1' := R.mul_le_mul_of_nonneg_left (show C.cabs (w - z) ≤ C.cabs (w - z) + 1 by
          have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (C.cabs (w - z)); rwa [R.add_zero] at this) (C.cabs_nonneg (finSumC (fun n => s.deriv.coeff n * C.cpow z n) N - s.deriv.eval z))
        have h2' := R.mul_lt_mul_of_pos_right h3 hB3
        have hne : C.cabs (w - z) + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hB3; exact hB3)
        rw [R.div_mul_cancel hne] at h2'
        exact R.lt_of_le_of_lt h1' h2'
      have htri := C.cabs_add_le
        ((finSumC (fun n => s.coeff n * C.cpow w n) (N + 1) - s.eval w) -
         (finSumC (fun n => s.coeff n * C.cpow z n) (N + 1) - s.eval z))
        (-((finSumC (fun n => s.deriv.coeff n * C.cpow z n) N - s.deriv.eval z) * (w - z)))
      rw [C.cabs_neg] at htri
      have hsum := R.add_lt_add ha hb; rw [R.half_add_half] at hsum
      exact R.lt_of_le_of_lt htri hsum
    have hle_u : ∀ N, C.cabs (u N) ≤ C.cabs (w - z) * C.cabs (w - z) * s.bound (r + 2) := by
      intro N
      have hu_eq : u N = finSumC (fun n => s.coeff n * (C.cpow w n - C.cpow z n - C.ofNat n * C.cpow z (n - 1) * (w - z))) (N + 1) := by
        unfold u
        have hshift : finSumC (fun n => s.coeff n * (C.ofNat n * C.cpow z (n - 1) * (w - z))) (N + 1) =
            finSumC (fun n => s.deriv.coeff n * C.cpow z n) N * (w - z) := by
          rw [C.mul_comm _ (w - z), ← finSumC_mul_left]
          induction N with
          | zero =>
            rw [finSumC_succ, finSumC_zero, finSumC_zero, C.zero_add]
            have h0 : C.ofNat 0 = 0 := rfl
            rw [h0, C.zero_mul, C.zero_mul, C.mul_zero]
          | succ M ihM =>
            rw [finSumC_succ, ihM, finSumC_succ]
            congr 1
            simp only [Nat.add_sub_cancel]
            change s.coeff (M + 1) * (C.ofNat (M + 1) * C.cpow z M * (w - z)) =
                   (w - z) * (C.ofNat (M + 1) * s.coeff (M + 1) * C.cpow z M)
            rw [C.mul_comm (w - z), ← C.mul_assoc (s.coeff (M + 1)), ← C.mul_assoc (s.coeff (M + 1)),
                C.mul_comm (s.coeff (M + 1)) (C.ofNat (M + 1))]
        rw [← hshift, ← finSumC_sub, ← finSumC_sub]
        -- termwise equality
        have hterm : ∀ n, s.coeff n * C.cpow w n - s.coeff n * C.cpow z n -
            s.coeff n * (C.ofNat n * C.cpow z (n - 1) * (w - z)) =
            s.coeff n * (C.cpow w n - C.cpow z n - C.ofNat n * C.cpow z (n - 1) * (w - z)) := fun n => by
          have h1 : s.coeff n * (C.cpow w n - C.cpow z n - C.ofNat n * C.cpow z (n - 1) * (w - z)) =
              s.coeff n * (C.cpow w n - C.cpow z n) - s.coeff n * (C.ofNat n * C.cpow z (n - 1) * (w - z)) := by
            rw [C.sub_eq_add_neg, C.left_distrib, C.mul_neg]; rfl
          have h2 : s.coeff n * (C.cpow w n - C.cpow z n) = s.coeff n * C.cpow w n - s.coeff n * C.cpow z n := by
            rw [C.sub_eq_add_neg, C.left_distrib, C.mul_neg]; rfl
          rw [h1, h2]
        clear hshift
        induction (N + 1) with
        | zero => rfl
        | succ K ihK => rw [finSumC_succ, finSumC_succ, ihK, hterm]
      rw [hu_eq]
      have h1 := cabs_finSumC_le (fun n => s.coeff n * (C.cpow w n - C.cpow z n - C.ofNat n * C.cpow z (n - 1) * (w - z))) (N + 1)
      have h2 : finSumR (fun n => C.cabs (s.coeff n * (C.cpow w n - C.cpow z n - C.ofNat n * C.cpow z (n - 1) * (w - z)))) (N + 1) ≤
          finSumR (fun n => (C.cabs (w - z) * C.cabs (w - z)) * (s.dom n * R.rpow (r + 2) n)) (N + 1) := by
        apply finSumR_le_finSumR; intro n
        rw [C.cabs_mul]
        have ha := R.mul_le_mul_of_nonneg_left (cpow_sub_deriv_bound z w r (R.le_refl r) hwz1 n) (C.cabs_nonneg (s.coeff n))
        have hb := R.mul_le_mul_of_nonneg_right (s.coeff_le n)
          (R.mul_nonneg (R.mul_nonneg (C.cabs_nonneg (w - z)) (C.cabs_nonneg (w - z))) (R.rpow_nonneg hr2 n))
        have hre : s.dom n * (C.cabs (w - z) * C.cabs (w - z) * R.rpow (r + 2) n) =
            (C.cabs (w - z) * C.cabs (w - z)) * (s.dom n * R.rpow (r + 2) n) := by
          rw [← R.mul_assoc, R.mul_comm (s.dom n), R.mul_assoc]
        rw [hre] at hb
        exact R.le_trans ha hb
      rw [finSumR_mul_left] at h2
      exact R.le_trans h1 (R.le_trans h2 (R.mul_le_mul_of_nonneg_left (s.bound_spec (r + 2) hr2 (N + 1))
        (R.mul_nonneg (C.cabs_nonneg _) (C.cabs_nonneg _))))
    exact R.tendstoR_le (C.tendstoC_cabs htend) (R.tendstoR_const _) hle_u
  have hstep1 : C.cabs (w - z) * C.cabs (w - z) * s.bound (r + 2) ≤
      (δ1 * (s.bound (r + 2) + 1)) * C.cabs (w - z) := by
    have h1 : C.cabs (w - z) * C.cabs (w - z) * s.bound (r + 2) =
        (C.cabs (w - z) * s.bound (r + 2)) * C.cabs (w - z) := by
      rw [R.mul_assoc (C.cabs (w - z)), R.mul_comm (C.cabs (w - z)) (s.bound (r + 2)),
          ← R.mul_assoc (C.cabs (w - z)) (s.bound (r + 2)), R.mul_comm (s.bound (r + 2)) (C.cabs (w - z))]
    rw [h1]
    apply R.mul_le_mul_of_nonneg_right _ (C.cabs_nonneg _)
    have ha := R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.lt_of_lt_of_le hw hδle2)) hBnn
    have hb := R.mul_le_mul_of_nonneg_left (show s.bound (r + 2) ≤ s.bound (r + 2) + 1 by
      have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (s.bound (r + 2)); rwa [R.add_zero] at this) (R.le_of_lt hδ1)
    exact R.le_trans ha hb
  have hne : s.bound (r + 2) + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hBpos; exact hBpos)
  have hcancel : δ1 * (s.bound (r + 2) + 1) = ε := R.div_mul_cancel hne
  rw [hcancel] at hstep1
  exact R.le_trans hbound_lim hstep1

theorem hasIterCDeriv_eval (s : EntireSeries) :
    HasIterCDeriv s.eval (fun k => (s.iterDeriv k).eval) :=
  ⟨rfl, fun k z => hasCDerivAt_eval (s.iterDeriv k) z⟩

end EntireSeries

/-! ### Exponential Series `cexp` and `rexp` -/

theorem fact_bound_geom (r : R) (hr : 0 ≤ r) :
    ∃ B : R, ∀ N : Nat, finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow r n) N ≤ B := by
  rcases R.archimedean (r + 1) with ⟨K, hK⟩
  -- For n ≥ 2K, r^n / n! ≤ r^{2K}/(2K)! * (1/2)^{n - 2K}
  -- Actually simpler: for n ≥ M where M = 2K + 1, r / (n+1) ≤ 1/2
  let M := 2 * K + 1
  have hrM : r ≤ R.ofNat M / 2 := by
    have h1 : r < R.ofNat K := by
      have h0 : r < r + 1 := by have := R.add_lt_add_left R.zero_lt_one r; rwa [R.add_zero] at this
      exact R.lt_trans h0 hK
    have h2 : R.ofNat K ≤ R.ofNat M / 2 := by
      have h2pos : (0 : R) < 2 := R.ofNat_pos (show 0 < 2 by decide)
      apply (R.le_div_iff h2pos).mpr
      change R.ofNat K * R.ofNat 2 ≤ R.ofNat M
      rw [← R.ofNat_mul]
      exact R.ofNat_le_ofNat (by omega)
    exact R.le_of_lt (R.lt_of_lt_of_le h1 h2)
  have htail : ∀ j : Nat, R.inv (R.ofNat (fact (M + j))) * R.rpow r (M + j) ≤
      (R.inv (R.ofNat (fact M)) * R.rpow r M) * R.rpow (R.inv 2) j := by
    intro j
    induction j with
    | zero => rw [Nat.add_zero, R.rpow_zero, R.mul_one]; exact R.le_refl _
    | succ j ihj =>
      have hstep : R.inv (R.ofNat (fact (M + (j + 1)))) * R.rpow r (M + (j + 1)) =
          (R.inv (R.ofNat (fact (M + j))) * R.rpow r (M + j)) * (r * R.inv (R.ofNat (M + j + 1))) := by
        rw [Nat.add_succ, fact_succ, R.ofNat_mul, R.rpow_succ]
        have hne1 : R.ofNat (M + j + 1) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (Nat.succ_pos (M + j)); rw [h0] at hp; exact hp)
        have hne2 : R.ofNat (fact (M + j)) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (fact_pos (M + j)); rw [h0] at hp; exact hp)
        have hinv_mul : R.inv (R.ofNat (M + j + 1) * R.ofNat (fact (M + j))) =
            R.inv (R.ofNat (M + j + 1)) * R.inv (R.ofNat (fact (M + j))) := by
          have hprod_ne : R.ofNat (M + j + 1) * R.ofNat (fact (M + j)) ≠ 0 := fun h0 => by
            have hp := R.mul_pos (R.ofNat_pos (Nat.succ_pos (M + j))) (R.ofNat_pos (fact_pos (M + j)))
            rw [h0] at hp; exact R.lt_irrefl 0 hp
          have h1 : (R.ofNat (M + j + 1) * R.ofNat (fact (M + j))) *
                    (R.inv (R.ofNat (M + j + 1)) * R.inv (R.ofNat (fact (M + j)))) = 1 := by
            calc (R.ofNat (M + j + 1) * R.ofNat (fact (M + j))) *
                 (R.inv (R.ofNat (M + j + 1)) * R.inv (R.ofNat (fact (M + j))))
                = (R.ofNat (M + j + 1) * R.inv (R.ofNat (M + j + 1))) *
                  (R.ofNat (fact (M + j)) * R.inv (R.ofNat (fact (M + j)))) := by
                  rw [R.mul_assoc, ← R.mul_assoc (R.ofNat (fact (M + j))),
                      R.mul_comm (R.ofNat (fact (M + j))) (R.inv (R.ofNat (M + j + 1))),
                      R.mul_assoc (R.inv (R.ofNat (M + j + 1))), ← R.mul_assoc]
              _ = 1 := by rw [R.mul_inv_cancel hne1, R.mul_inv_cancel hne2, R.mul_one]
          calc R.inv (R.ofNat (M + j + 1) * R.ofNat (fact (M + j)))
              = R.inv (R.ofNat (M + j + 1) * R.ofNat (fact (M + j))) * 1 := (R.mul_one _).symm
            _ = R.inv (R.ofNat (M + j + 1) * R.ofNat (fact (M + j))) *
                ((R.ofNat (M + j + 1) * R.ofNat (fact (M + j))) *
                 (R.inv (R.ofNat (M + j + 1)) * R.inv (R.ofNat (fact (M + j))))) := by rw [h1]
            _ = R.inv (R.ofNat (M + j + 1)) * R.inv (R.ofNat (fact (M + j))) :=
                R.inv_mul_cancel_left hprod_ne _
        rw [hinv_mul]
        let a := R.inv (R.ofNat (M + j + 1)); let b := R.inv (R.ofNat (fact (M + j))); let c := R.rpow r (M + j)
        calc a * b * (c * r) = b * (a * (c * r)) := by rw [R.mul_comm a b, R.mul_assoc]
          _ = b * (c * (r * a)) := by rw [R.mul_comm a (c * r), R.mul_assoc c r a]
          _ = b * c * (r * a) := (R.mul_assoc b c (r * a)).symm
      rw [hstep, R.rpow_succ (R.inv 2) j, ← R.mul_assoc ((R.inv (R.ofNat (fact M))) * R.rpow r M)]
      have hrat : r * R.inv (R.ofNat (M + j + 1)) ≤ R.inv 2 := by
        have hMpos : (0 : R) < R.ofNat M := R.ofNat_pos (by omega)
        have hMle : R.ofNat M ≤ R.ofNat (M + j + 1) := R.ofNat_le_ofNat (by omega)
        have hinv := R.inv_le_inv hMpos hMle
        have h1 := R.mul_le_mul_of_nonneg_left hinv hr
        have h2 := R.mul_le_mul_of_nonneg_right hrM (R.le_of_lt (R.inv_pos hMpos))
        have hMne : R.ofNat M ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hMpos; exact hMpos)
        rw [R.div_eq_mul_inv, R.mul_comm (R.ofNat M), R.mul_assoc, R.mul_inv_cancel hMne, R.mul_one] at h2
        exact R.le_trans h1 h2
      have hnn1 : 0 ≤ R.inv (R.ofNat (fact (M + j))) * R.rpow r (M + j) :=
        R.mul_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos _)))) (R.rpow_nonneg hr _)
      have hnn2 : 0 ≤ r * R.inv (R.ofNat (M + j + 1)) :=
        R.mul_nonneg hr (R.le_of_lt (R.inv_pos (R.ofNat_pos (Nat.succ_pos _))))
      exact R.le_trans (R.mul_le_mul_of_nonneg_right ihj hnn2)
        (R.mul_le_mul_of_nonneg_left hrat (R.mul_nonneg (R.mul_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos M)))) (R.rpow_nonneg hr M))
          (R.rpow_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 2 by decide)))) j)))
  -- Sum of (1/2)^j is ≤ 2
  have hgeom : ∀ L : Nat, finSumR (fun j => R.rpow (R.inv 2) j) L ≤ 2 := by
    intro L
    -- Exact telescoping sum:
    have hexact : finSumR (fun j => R.rpow (R.inv 2) j) L + 2 * R.rpow (R.inv 2) L = 2 := by
      induction L with
      | zero => rw [finSumR_zero, R.zero_add, R.rpow_zero, R.mul_one]
      | succ n ihn =>
        rw [finSumR_succ, R.add_assoc, R.rpow_succ]
        have h2ne : (2 : R) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp : (0 : R) < 2 := R.ofNat_pos (show 0 < 2 by decide); rw [h0] at hp; exact hp)
        have hstep : R.rpow (R.inv 2) n + 2 * (R.rpow (R.inv 2) n * R.inv 2) = 2 * R.rpow (R.inv 2) n := by
          rw [R.mul_comm (R.rpow (R.inv 2) n) (R.inv 2), ← R.mul_assoc 2, R.mul_inv_cancel h2ne, R.one_mul]
          have h11 : (2 : R) = 1 + 1 := by change R.ofNat (1 + 1) = 1 + 1; rw [R.ofNat_add]; rfl
          rw [h11, R.right_distrib, R.one_mul]
        rw [hstep]; exact ihn
    have hnn : 0 ≤ 2 * R.rpow (R.inv 2) L :=
      R.mul_nonneg (R.ofNat_nonneg 2) (R.rpow_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 2 by decide)))) L)
    have := R.add_le_add_left hnn (finSumR (fun j => R.rpow (R.inv 2) j) L)
    rwa [R.add_zero, hexact] at this
  let C0 := R.inv (R.ofNat (fact M)) * R.rpow r M
  have hC0 : 0 ≤ C0 := R.mul_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos M)))) (R.rpow_nonneg hr M)
  refine ⟨finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow r n) M + C0 * 2, fun N => ?_⟩
  by_cases hNM : N ≤ M
  · have hmono : finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow r n) N ≤
                 finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow r n) M := by
      have hterm_nn : ∀ k, 0 ≤ R.inv (R.ofNat (fact k)) * R.rpow r k := fun k =>
        R.mul_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k)))) (R.rpow_nonneg hr k)
      have hmono_gen : ∀ a b : Nat, a ≤ b →
          finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow r n) a ≤
          finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow r n) b := fun a b hab => by
        induction b with
        | zero => have h0 : a = 0 := Nat.eq_zero_of_le_zero hab; subst h0; exact R.le_refl _
        | succ k ihk =>
          by_cases hak : a ≤ k
          · exact R.le_trans (ihk hak) (finSumR_mono hterm_nn k)
          · have heq : a = k + 1 := by omega
            subst heq; exact R.le_refl _
      exact hmono_gen N M hNM
    have := R.add_le_add_left (R.mul_nonneg hC0 (R.ofNat_nonneg 2)) (finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow r n) M)
    rw [R.add_zero] at this
    exact R.le_trans hmono this
  · have hgt : M ≤ N := by omega
    let L := N - M
    have hNL : N = M + L := by omega
    rw [hNL]
    have hsplit : ∀ K, finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow r n) (M + K) =
        finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow r n) M +
        finSumR (fun j => R.inv (R.ofNat (fact (M + j))) * R.rpow r (M + j)) K := by
      intro K
      induction K with
      | zero => rw [Nat.add_zero, finSumR_zero, R.add_zero]
      | succ K ihK => rw [Nat.add_succ M K, finSumR_succ, ihK, R.add_assoc, ← finSumR_succ]
    rw [hsplit L]
    apply R.add_le_add_left
    have h1 := finSumR_le_finSumR htail L
    rw [finSumR_mul_left] at h1
    exact R.le_trans h1 (R.mul_le_mul_of_nonneg_left (hgeom L) hC0)

noncomputable def expSeries : EntireSeries where
  coeff n := C.ofR (R.inv (R.ofNat (fact n)))
  dom n := R.inv (R.ofNat (fact n))
  dom_nonneg n := R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos n)))
  coeff_le n := by rw [C.cabs_ofR, R.abs_of_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos n))))]; exact R.le_refl _
  bound r := @dite _ (0 ≤ r) (Classical.propDecidable _)
    (fun hr => Classical.choose (fact_bound_geom r hr)) (fun _ => 0)
  bound_spec r hr N := by
    rw [dite_eq_left_of_eq_true (eq_true hr)]
    exact Classical.choose_spec (fact_bound_geom r hr) N

noncomputable def cexp (z : C) : C := expSeries.eval z
noncomputable def rexp (x : R) : R := (cexp (C.ofR x)).re

theorem cexp_deriv (z : C) : HasCDerivAt cexp (cexp z) z := by
  have h := expSeries.hasCDerivAt_eval z
  have heq : expSeries.deriv.eval z = expSeries.eval z := by
    apply C.tendstoC_unique (expSeries.deriv.tendsto_eval z)
    have hterm : ∀ n, expSeries.deriv.coeff n = expSeries.coeff n := fun n => by
      change C.ofNat (n + 1) * C.ofR (R.inv (R.ofNat (fact (n + 1)))) = C.ofR (R.inv (R.ofNat (fact n)))
      unfold C.ofNat; rw [← C.ofR_mul]; congr 1
      rw [fact_succ, R.ofNat_mul]
      have hne1 : R.ofNat (n + 1) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (Nat.succ_pos n); rw [h0] at hp; exact hp)
      have hne2 : R.ofNat (fact n) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (fact_pos n); rw [h0] at hp; exact hp)
      have hne12 : R.ofNat (n + 1) * R.ofNat (fact n) ≠ 0 := fun h0 => R.lt_irrefl 0 (by
        have hp := R.mul_pos (R.ofNat_pos (Nat.succ_pos n)) (R.ofNat_pos (fact_pos n)); rw [h0] at hp; exact hp)
      have h1 : (R.ofNat (n + 1) * R.ofNat (fact n)) * (R.ofNat (n + 1) * R.inv (R.ofNat (n + 1) * R.ofNat (fact n))) =
                (R.ofNat (n + 1) * R.ofNat (fact n)) * R.inv (R.ofNat (fact n)) := by
        rw [R.mul_comm (R.ofNat (n + 1)) (R.inv _), ← R.mul_assoc, R.mul_inv_cancel hne12, R.one_mul,
            R.mul_assoc, R.mul_inv_cancel hne2, R.mul_one]
      calc R.ofNat (n + 1) * R.inv (R.ofNat (n + 1) * R.ofNat (fact n))
          = R.inv (R.ofNat (n + 1) * R.ofNat (fact n)) *
            ((R.ofNat (n + 1) * R.ofNat (fact n)) * (R.ofNat (n + 1) * R.inv (R.ofNat (n + 1) * R.ofNat (fact n)))) :=
            (R.inv_mul_cancel_left hne12 _).symm
        _ = R.inv (R.ofNat (n + 1) * R.ofNat (fact n)) *
            ((R.ofNat (n + 1) * R.ofNat (fact n)) * R.inv (R.ofNat (fact n))) := by rw [h1]
        _ = R.inv (R.ofNat (fact n)) := R.inv_mul_cancel_left hne12 _
    have hfun : (fun N => finSumC (fun n => expSeries.deriv.coeff n * C.cpow z n) N) =
                (fun N => finSumC (fun n => expSeries.coeff n * C.cpow z n) N) := funext fun N => by
      induction N with
      | zero => rfl
      | succ N ihN => rw [finSumC_succ, finSumC_succ, ihN, hterm]
    rw [hfun]; exact expSeries.tendsto_eval z
  rwa [heq] at h

/-! ## Section 6: Properties of `cexp`, `rexp`, and the Dominating Function `phi` / `psi` -/

theorem cexp_zero : cexp 0 = 1 := by
  apply C.tendstoC_unique (expSeries.tendsto_eval 0)
  intro ε hε
  refine ⟨1, fun N hN => ?_⟩
  have hsum : finSumC (fun n => expSeries.coeff n * C.cpow 0 n) N = 1 := by
    cases N with
    | zero => omega
    | succ M =>
      clear hN
      induction M with
      | zero =>
        rw [finSumC_succ, finSumC_zero, C.zero_add, C.cpow_zero, C.mul_one]
        change C.ofR (R.inv (R.ofNat 1)) = 1
        have h1 : R.inv (R.ofNat 1) = 1 := by
          have h := R.mul_inv_cancel (show (1 : R) ≠ 0 from fun h0 => R.lt_irrefl 0 (by have hz := R.zero_lt_one; rw [h0] at hz; exact hz))
          rwa [R.one_mul] at h
        rw [h1]; rfl
      | succ M ihM =>
        rw [finSumC_succ, ihM, C.cpow_succ, C.mul_zero, C.mul_zero, C.add_zero]
  dsimp only; rw [hsum, C.sub_self, C.cabs_zero]; exact hε

-- Binomial theorem for C
theorem cpow_add_binom (z w : C) (n : Nat) :
    C.cpow (z + w) n = finSumC (fun k => C.ofNat (binom n k) * C.cpow z k * C.cpow w (n - k)) (n + 1) := by
  induction n with
  | zero =>
    rw [C.cpow_zero, finSumC_succ, finSumC_zero, C.zero_add, binom_zero, C.cpow_zero, C.cpow_zero, C.mul_one]
    exact (C.one_mul 1).symm
  | succ n ih =>
    rw [C.cpow_succ, ih, C.left_distrib]
    -- Split sum_{k=0}^{n+1} binom(n+1, k) z^k w^{n+1-k} = z * sum + w * sum
    have hz : finSumC (fun k => C.ofNat (binom n k) * C.cpow z k * C.cpow w (n - k)) (n + 1) * z =
              finSumC (fun k => C.ofNat (binom n k) * C.cpow z (k + 1) * C.cpow w (n - k)) (n + 1) := by
      rw [C.mul_comm, ← finSumC_mul_left]
      have hterm : ∀ k, z * (C.ofNat (binom n k) * C.cpow z k * C.cpow w (n - k)) =
          C.ofNat (binom n k) * C.cpow z (k + 1) * C.cpow w (n - k) := fun k => by
        rw [C.cpow_succ, ← C.mul_assoc z, C.mul_comm z (C.ofNat (binom n k) * C.cpow z k),
            C.mul_assoc (C.ofNat (binom n k)) (C.cpow z k) z]
      clear ih
      induction (n + 1) with
      | zero => rfl
      | succ m ihm => rw [finSumC_succ, finSumC_succ, ihm, hterm]
    have hw : finSumC (fun k => C.ofNat (binom n k) * C.cpow z k * C.cpow w (n - k)) (n + 1) * w =
              finSumC (fun k => C.ofNat (binom n k) * C.cpow z k * C.cpow w (n + 1 - k)) (n + 1) := by
      rw [C.mul_comm, ← finSumC_mul_left]
      have hterm : ∀ k, k ≤ n → w * (C.ofNat (binom n k) * C.cpow z k * C.cpow w (n - k)) =
          C.ofNat (binom n k) * C.cpow z k * C.cpow w (n + 1 - k) := fun k hk => by
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub, C.cpow_succ, C.mul_comm w, C.mul_assoc]
      clear ih hz
      suffices ∀ m, m ≤ n + 1 →
          finSumC (fun k => w * (C.ofNat (binom n k) * C.cpow z k * C.cpow w (n - k))) m =
          finSumC (fun k => C.ofNat (binom n k) * C.cpow z k * C.cpow w (n + 1 - k)) m from this (n + 1) (Nat.le_refl _)
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm => rw [finSumC_succ, finSumC_succ, ihm (by omega), hterm m (by omega)]
    rw [hz, hw]
    -- Now combine: sum_{k=0}^{n+1} binom(n+1, k) z^k w^{n+1-k}
    -- = w^{n+1} + sum_{k=0}^{n} (binom(n,k) + binom(n,k+1)) z^{k+1} w^{n-k}
    have hshift : ∀ f : Nat → C, ∀ m : Nat,
        finSumC f (m + 1) = f 0 + finSumC (fun k => f (k + 1)) m := fun f m => by
      induction m with
      | zero => rw [finSumC_succ, finSumC_zero, finSumC_zero, C.zero_add, C.add_zero]
      | succ m ihm => rw [finSumC_succ, ihm, finSumC_succ, C.add_assoc]
    rw [hshift _ (n + 1), hshift (fun k => C.ofNat (binom n k) * C.cpow z k * C.cpow w (n + 1 - k)) n]
    have h0eq : C.ofNat (binom (n + 1) 0) * C.cpow z 0 * C.cpow w (n + 1 - 0) =
                C.ofNat (binom n 0) * C.cpow z 0 * C.cpow w (n + 1 - 0) := by
      rw [binom_zero, binom_zero]
    rw [h0eq]
    have hsplit : finSumC (fun k => C.ofNat (binom (n + 1) (k + 1)) * C.cpow z (k + 1) * C.cpow w (n + 1 - (k + 1))) (n + 1) =
        finSumC (fun k => C.ofNat (binom n k) * C.cpow z (k + 1) * C.cpow w (n - k)) (n + 1) +
        finSumC (fun k => C.ofNat (binom n (k + 1)) * C.cpow z (k + 1) * C.cpow w (n + 1 - (k + 1))) n := by
      have hlast : finSumC (fun k => C.ofNat (binom n (k + 1)) * C.cpow z (k + 1) * C.cpow w (n + 1 - (k + 1))) (n + 1) =
                   finSumC (fun k => C.ofNat (binom n (k + 1)) * C.cpow z (k + 1) * C.cpow w (n + 1 - (k + 1))) n := by
        rw [finSumC_succ, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]
        have h0 : C.ofNat 0 = 0 := rfl
        rw [h0, C.zero_mul, C.zero_mul, C.add_zero]
      rw [← hlast, ← finSumC_add]
      have hterm : ∀ k, C.ofNat (binom (n + 1) (k + 1)) * C.cpow z (k + 1) * C.cpow w (n + 1 - (k + 1)) =
          C.ofNat (binom n k) * C.cpow z (k + 1) * C.cpow w (n - k) +
          C.ofNat (binom n (k + 1)) * C.cpow z (k + 1) * C.cpow w (n + 1 - (k + 1)) := fun k => by
        rw [binom_succ_succ, Nat.succ_sub_succ]
        have hadd : C.ofNat (binom n k + binom n (k + 1)) = C.ofNat (binom n k) + C.ofNat (binom n (k + 1)) := by
          unfold C.ofNat; rw [← C.ofR_add, ← R.ofNat_add]
        rw [hadd, C.right_distrib, C.right_distrib]
      clear hlast ih hz hw h0eq hshift
      suffices ∀ m, finSumC (fun k => C.ofNat (binom (n + 1) (k + 1)) * C.cpow z (k + 1) * C.cpow w (n + 1 - (k + 1))) m =
          finSumC (fun k => C.ofNat (binom n k) * C.cpow z (k + 1) * C.cpow w (n - k) +
                            C.ofNat (binom n (k + 1)) * C.cpow z (k + 1) * C.cpow w (n + 1 - (k + 1))) m from this (n + 1)
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => rw [finSumC_succ, finSumC_succ, ihm, hterm]
    rw [hsplit]
    rw [C.add_comm (finSumC (fun k => C.ofNat (binom n k) * C.cpow z (k + 1) * C.cpow w (n - k)) (n + 1)),
        C.add_assoc, C.add_comm (finSumC (fun k => C.ofNat (binom n k) * C.cpow z (k + 1) * C.cpow w (n - k)) (n + 1))]

theorem cexp_add (z w : C) : cexp (z + w) = cexp z * cexp w := by
  -- Proof via Cauchy product of partial sums!
  let S (u : C) (N : Nat) : C := finSumC (fun n => expSeries.coeff n * C.cpow u n) N
  have hterm_eq : ∀ n, expSeries.coeff n * C.cpow (z + w) n =
      finSumC (fun k => (expSeries.coeff k * C.cpow z k) * (expSeries.coeff (n - k) * C.cpow w (n - k))) (n + 1) := by
    intro n
    rw [cpow_add_binom z w n, ← finSumC_mul_left]
    suffices ∀ m, m ≤ n + 1 →
        finSumC (fun k => expSeries.coeff n * (C.ofNat (binom n k) * C.cpow z k * C.cpow w (n - k))) m =
        finSumC (fun k => (expSeries.coeff k * C.cpow z k) * (expSeries.coeff (n - k) * C.cpow w (n - k))) m from
      this (n + 1) (Nat.le_refl _)
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [finSumC_succ, finSumC_succ, ihm (by omega)]
      congr 1
      have hmn : m ≤ n := by omega
      have hcoef : expSeries.coeff n * C.ofNat (binom n m) = expSeries.coeff m * expSeries.coeff (n - m) := by
        change C.ofR (R.inv (R.ofNat (fact n))) * C.ofR (R.ofNat (binom n m)) =
               C.ofR (R.inv (R.ofNat (fact m))) * C.ofR (R.inv (R.ofNat (fact (n - m))))
        rw [← C.ofR_mul, ← C.ofR_mul]; congr 1
        have hbf := binom_fact n m hmn
        have hfn : R.ofNat (fact n) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (fact_pos n); rw [h0] at hp; exact hp)
        have hfm : R.ofNat (fact m) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (fact_pos m); rw [h0] at hp; exact hp)
        have hfnm : R.ofNat (fact (n - m)) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (fact_pos (n - m)); rw [h0] at hp; exact hp)
        have heqR : R.ofNat (binom n m) * R.ofNat (fact m) * R.ofNat (fact (n - m)) = R.ofNat (fact n) := by
          rw [← R.ofNat_mul, ← R.ofNat_mul, hbf]
        -- Multiply both sides by fact n * fact m * fact (n - m)
        have hmul_eq : R.ofNat (fact n) * (R.inv (R.ofNat (fact n)) * R.ofNat (binom n m)) =
                       R.ofNat (fact n) * (R.inv (R.ofNat (fact m)) * R.inv (R.ofNat (fact (n - m)))) := by
          rw [← R.mul_assoc, R.mul_inv_cancel hfn, R.one_mul]
          rw [← heqR]
          calc R.ofNat (binom n m)
              = R.ofNat (binom n m) * (R.ofNat (fact m) * R.inv (R.ofNat (fact m))) *
                (R.ofNat (fact (n - m)) * R.inv (R.ofNat (fact (n - m)))) := by
                rw [R.mul_inv_cancel hfm, R.mul_inv_cancel hfnm, R.mul_one, R.mul_one]
            _ = R.ofNat (binom n m) * R.ofNat (fact m) * R.ofNat (fact (n - m)) *
                (R.inv (R.ofNat (fact m)) * R.inv (R.ofNat (fact (n - m)))) := by
                rw [← R.mul_assoc (R.ofNat (binom n m)), R.mul_assoc (R.ofNat (binom n m) * R.ofNat (fact m)),
                    ← R.mul_assoc (R.inv (R.ofNat (fact m))), R.mul_comm (R.inv (R.ofNat (fact m))) (R.ofNat (fact (n - m))),
                    R.mul_assoc (R.ofNat (fact (n - m))), ← R.mul_assoc]
        calc R.inv (R.ofNat (fact n)) * R.ofNat (binom n m)
            = R.inv (R.ofNat (fact n)) * (R.ofNat (fact n) * (R.inv (R.ofNat (fact n)) * R.ofNat (binom n m))) :=
              (R.inv_mul_cancel_left hfn _).symm
          _ = R.inv (R.ofNat (fact n)) * (R.ofNat (fact n) * (R.inv (R.ofNat (fact m)) * R.inv (R.ofNat (fact (n - m))))) := by
              rw [hmul_eq]
          _ = R.inv (R.ofNat (fact m)) * R.inv (R.ofNat (fact (n - m))) := R.inv_mul_cancel_left hfn _
      calc expSeries.coeff n * (C.ofNat (binom n m) * C.cpow z m * C.cpow w (n - m))
          = (expSeries.coeff n * C.ofNat (binom n m)) * C.cpow z m * C.cpow w (n - m) := by
            rw [← C.mul_assoc, ← C.mul_assoc]
        _ = (expSeries.coeff m * expSeries.coeff (n - m)) * C.cpow z m * C.cpow w (n - m) := by rw [hcoef]
        _ = (expSeries.coeff m * C.cpow z m) * (expSeries.coeff (n - m) * C.cpow w (n - m)) := by
            rw [C.mul_assoc (expSeries.coeff m) (expSeries.coeff (n - m)) (C.cpow z m),
                C.mul_comm (expSeries.coeff (n - m)) (C.cpow z m),
                ← C.mul_assoc (expSeries.coeff m) (C.cpow z m) (expSeries.coeff (n - m)),
                C.mul_assoc (expSeries.coeff m * C.cpow z m)]
  -- Now show |S z N * S w N - S (z + w) N| → 0
  have hprod_tend : C.TendstoC (fun N => S z N * S w N) (cexp z * cexp w) := by
    intro ε hε
    have hBz : 0 < C.cabs (cexp z) + 1 := R.lt_of_le_of_lt (C.cabs_nonneg _) (by
      have := R.add_lt_add_left R.zero_lt_one (C.cabs (cexp z)); rwa [R.add_zero] at this)
    have hBw : 0 < C.cabs (cexp w) + 1 := R.lt_of_le_of_lt (C.cabs_nonneg _) (by
      have := R.add_lt_add_left R.zero_lt_one (C.cabs (cexp w)); rwa [R.add_zero] at this)
    rcases expSeries.tendsto_eval z (ε / 2 / (C.cabs (cexp w) + 1)) (R.div_pos (R.half_pos hε) hBw) with ⟨N1, hN1⟩
    rcases expSeries.tendsto_eval w (ε / 2 / (C.cabs (cexp z) + 1)) (R.div_pos (R.half_pos hε) hBz) with ⟨N2, hN2⟩
    rcases expSeries.tendsto_eval w 1 R.zero_lt_one with ⟨N3, hN3⟩
    refine ⟨Nat.max N1 (Nat.max N2 N3), fun N hN => ?_⟩
    have hn1 : N1 ≤ N := Nat.le_trans (Nat.le_max_left _ _) hN
    have hn2 : N2 ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hN)
    have hn3 : N3 ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hN)
    have hSw_bd : C.cabs (S w N) ≤ C.cabs (cexp w) + 1 := by
      have htri := C.cabs_sub_le (S w N) (cexp w) 0
      have hs1 : S w N - 0 = S w N := by rw [C.sub_eq_add_neg]; change S w N + ⟨-0, -0⟩ = S w N; rw [R.neg_zero]; exact C.add_zero _
      have hs2 : cexp w - 0 = cexp w := by rw [C.sub_eq_add_neg]; change cexp w + ⟨-0, -0⟩ = cexp w; rw [R.neg_zero]; exact C.add_zero _
      rw [hs1, hs2] at htri
      exact R.le_trans htri (by rw [R.add_comm (C.cabs (cexp w)) 1]; exact R.add_le_add_right (R.le_of_lt (hN3 N hn3)) _)
    have hsplit : S z N * S w N - cexp z * cexp w =
        (S z N - cexp z) * S w N + cexp z * (S w N - cexp w) := by
      have h1 : (S z N - cexp z) * S w N = S z N * S w N - cexp z * S w N := by
        rw [C.sub_eq_add_neg, C.right_distrib, C.neg_mul]; rfl
      have h2 : cexp z * (S w N - cexp w) = cexp z * S w N - cexp z * cexp w := by
        rw [C.sub_eq_add_neg, C.left_distrib, C.mul_neg]; rfl
      rw [h1, h2]; simp only [C.sub_eq_add_neg]
      rw [C.add_assoc (S z N * S w N), ← C.add_assoc (-(cexp z * S w N)), C.neg_add_cancel, C.zero_add]
    rw [hsplit]
    have ht1 : C.cabs ((S z N - cexp z) * S w N) < ε / 2 := by
      rw [C.cabs_mul]
      have h1 := R.mul_le_mul_of_nonneg_left hSw_bd (C.cabs_nonneg (S z N - cexp z))
      have h2 := R.mul_lt_mul_of_pos_right (hN1 N hn1) hBw
      have hne : C.cabs (cexp w) + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hBw; exact hBw)
      rw [R.div_mul_cancel hne] at h2
      exact R.lt_of_le_of_lt h1 h2
    have ht2 : C.cabs (cexp z * (S w N - cexp w)) < ε / 2 := by
      rw [C.cabs_mul]
      have h1 := R.mul_le_mul_of_nonneg_right (show C.cabs (cexp z) ≤ C.cabs (cexp z) + 1 by
        have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (C.cabs (cexp z)); rwa [R.add_zero] at this) (C.cabs_nonneg (S w N - cexp w))
      have h2 := R.mul_lt_mul_of_pos_left (hN2 N hn2) hBz
      have hne : C.cabs (cexp z) + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hBz; exact hBz)
      rw [R.mul_comm (C.cabs (cexp z) + 1) (ε / 2 / (C.cabs (cexp z) + 1)), R.div_mul_cancel hne] at h2
      exact R.lt_of_le_of_lt h1 h2
    have hsum := R.add_lt_add ht1 ht2; rw [R.half_add_half] at hsum
    exact R.lt_of_le_of_lt (C.cabs_add_le _ _) hsum
  -- Show S (z + w) N and S z N * S w N have difference bounded by tail of exp(|z|+|w|)
  have hdiff_le : ∀ N : Nat,
      C.cabs (S z N * S w N - S (z + w) N) ≤
        finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow (C.cabs z + C.cabs w) n) (2 * N) -
        finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow (C.cabs z + C.cabs w) n) N := by
    intro N
    -- Notice S z N * S w N = sum_{j < N} sum_{k < N} a_j b_k, and
    -- S (z+w) N = sum_{j+k < N} a_j b_k.
    -- So S z N * S w N - S (z+w) N = sum_{j < N} sum_{N - j ≤ k < N} a_j b_k!
    let a (j : Nat) : C := expSeries.coeff j * C.cpow z j
    let b (k : Nat) : C := expSeries.coeff k * C.cpow w k
    have hdiag : ∀ M : Nat, S (z + w) M =
        finSumC (fun j => a j * finSumC b (M - j)) M := by
      intro M
      induction M with
      | zero => rfl
      | succ M ihM =>
        change S (z + w) M + expSeries.coeff M * C.cpow (z + w) M = _
        rw [ihM, hterm_eq M, finSumC_succ (fun j => a j * finSumC b (M + 1 - j)) M]
        have hstep : finSumC (fun j => a j * finSumC b (M + 1 - j)) M =
            finSumC (fun j => a j * finSumC b (M - j)) M +
            finSumC (fun j => a j * b (M - j)) M := by
          rw [← finSumC_add]
          suffices ∀ L, L ≤ M →
              finSumC (fun j => a j * finSumC b (M + 1 - j)) L =
              finSumC (fun j => a j * finSumC b (M - j) + a j * b (M - j)) L from this M (Nat.le_refl _)
          intro L hL
          induction L with
          | zero => rfl
          | succ L ihL =>
            rw [finSumC_succ, finSumC_succ, ihL (by omega)]
            congr 1
            have hsub : M + 1 - L = (M - L) + 1 := by omega
            rw [hsub, finSumC_succ, C.left_distrib]
        have h1 : M + 1 - M = 1 := by omega
        have hb1 : finSumC b 1 = b 0 := by rw [finSumC_succ, finSumC_zero, C.zero_add]
        rw [hstep, h1, hb1, finSumC_succ (fun k => a k * b (M - k)) M, Nat.sub_self, C.add_assoc]
    have hprod_eq : S z N * S w N = finSumC (fun j => a j * finSumC b N) N := by
      change finSumC a N * finSumC b N = _
      rw [C.mul_comm, ← finSumC_mul_left]
      clear hdiag
      suffices ∀ L, finSumC (fun j => finSumC b N * a j) L = finSumC (fun j => a j * finSumC b N) L from this N
      intro L
      induction L with
      | zero => rfl
      | succ M ihM => rw [finSumC_succ, finSumC_succ, ihM, C.mul_comm]
    rw [hprod_eq, hdiag N, ← finSumC_sub]
    have hcab : C.cabs (finSumC (fun j => a j * finSumC b N - a j * finSumC b (N - j)) N) ≤
        finSumR (fun j => C.cabs (a j) * (finSumR (fun k => C.cabs (b k)) N - finSumR (fun k => C.cabs (b k)) (N - j))) N := by
      have h1 := cabs_finSumC_le (fun j => a j * finSumC b N - a j * finSumC b (N - j)) N
      apply R.le_trans h1
      apply finSumR_le_finSumR; intro j
      have hfactor : a j * finSumC b N - a j * finSumC b (N - j) = a j * (finSumC b N - finSumC b (N - j)) := by
        calc a j * finSumC b N - a j * finSumC b (N - j)
            = a j * finSumC b N + -(a j * finSumC b (N - j)) := rfl
          _ = a j * (finSumC b N + -finSumC b (N - j)) := by rw [C.left_distrib, C.mul_neg]
      rw [hfactor, C.cabs_mul]
      exact R.mul_le_mul_of_nonneg_left (finSumC_diff_le b N (N - j) (Nat.sub_le N j)) (C.cabs_nonneg _)
    -- And the RHS is ≤ sum_{j<2N} |a_j| * sum_{k<2N-j} |b_k| - sum_{j<N} |a_j| * sum_{k<N-j} |b_k|
    -- = sum_{n=N}^{2N-1} (|z|+|w|)^n / n!
    let ra (j : Nat) : R := R.inv (R.ofNat (fact j)) * R.rpow (C.cabs z) j
    let rb (k : Nat) : R := R.inv (R.ofNat (fact k)) * R.rpow (C.cabs w) k
    have ha_eq : ∀ j, C.cabs (a j) = ra j := fun j => by
      change C.cabs (C.ofR (R.inv (R.ofNat (fact j))) * C.cpow z j) = _
      rw [C.cabs_mul, C.cabs_ofR, C.cabs_cpow, R.abs_of_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos j))))]
    have hb_eq : ∀ k, C.cabs (b k) = rb k := fun k => by
      change C.cabs (C.ofR (R.inv (R.ofNat (fact k))) * C.cpow w k) = _
      rw [C.cabs_mul, C.cabs_ofR, C.cabs_cpow, R.abs_of_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k))))]
    have hdiagR : ∀ M : Nat,
        finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow (C.cabs z + C.cabs w) n) M =
        finSumR (fun j => ra j * finSumR rb (M - j)) M := by
      intro M
      -- Same identity over R using C.ofR!
      have htermR : ∀ n, R.inv (R.ofNat (fact n)) * R.rpow (C.cabs z + C.cabs w) n =
          finSumR (fun k => ra k * rb (n - k)) (n + 1) := by
        intro n
        -- Wait: hterm_eq is for the fixed z, w in context! Let's prove directly by R-binomial:
        have hpowR : ∀ m, R.rpow (C.cabs z + C.cabs w) m =
            finSumR (fun k => R.ofNat (binom m k) * R.rpow (C.cabs z) k * R.rpow (C.cabs w) (m - k)) (m + 1) := by
          intro m
          have hC' := cpow_add_binom (C.ofR (C.cabs z)) (C.ofR (C.cabs w)) m
          have hre_cpow : ∀ x : R, ∀ k : Nat, (C.cpow (C.ofR x) k) = C.ofR (R.rpow x k) := fun x k => by
            induction k with
            | zero => rfl
            | succ k ihk => rw [C.cpow_succ, R.rpow_succ, ihk, C.ofR_mul]
          have hre_sum : ∀ f : Nat → R, ∀ L : Nat, (finSumC (fun k => C.ofR (f k)) L) = C.ofR (finSumR f L) := fun f L => by
            induction L with
            | zero => rfl
            | succ L ihL => rw [finSumC_succ, finSumR_succ, ihL, C.ofR_add]
          rw [← C.ofR_add, hre_cpow] at hC'
          have hfun : (fun k => C.ofNat (binom m k) * C.cpow (C.ofR (C.cabs z)) k * C.cpow (C.ofR (C.cabs w)) (m - k)) =
                      (fun k => C.ofR (R.ofNat (binom m k) * R.rpow (C.cabs z) k * R.rpow (C.cabs w) (m - k))) := funext fun k => by
            rw [hre_cpow, hre_cpow]; unfold C.ofNat; rw [← C.ofR_mul, ← C.ofR_mul]
          rw [hfun, hre_sum] at hC'
          exact congrArg C.re hC'
        rw [hpowR n, ← finSumR_mul_left]
        suffices ∀ L, L ≤ n + 1 →
            finSumR (fun k => R.inv (R.ofNat (fact n)) * (R.ofNat (binom n k) * R.rpow (C.cabs z) k * R.rpow (C.cabs w) (n - k))) L =
            finSumR (fun k => ra k * rb (n - k)) L from this (n + 1) (Nat.le_refl _)
        intro L hL
        induction L with
        | zero => rfl
        | succ L ihL =>
          rw [finSumR_succ, finSumR_succ, ihL (by omega)]
          congr 1
          have hLn : L ≤ n := by omega
          have hbf := binom_fact n L hLn
          have hfn : R.ofNat (fact n) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (fact_pos n); rw [h0] at hp; exact hp)
          have hfL : R.ofNat (fact L) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (fact_pos L); rw [h0] at hp; exact hp)
          have hfnL : R.ofNat (fact (n - L)) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (fact_pos (n - L)); rw [h0] at hp; exact hp)
          have heqR : R.ofNat (binom n L) * R.ofNat (fact L) * R.ofNat (fact (n - L)) = R.ofNat (fact n) := by
            rw [← R.ofNat_mul, ← R.ofNat_mul, hbf]
          have hcoef : R.inv (R.ofNat (fact n)) * R.ofNat (binom n L) =
                       R.inv (R.ofNat (fact L)) * R.inv (R.ofNat (fact (n - L))) := by
            have hmul_eq : R.ofNat (fact n) * (R.inv (R.ofNat (fact n)) * R.ofNat (binom n L)) =
                           R.ofNat (fact n) * (R.inv (R.ofNat (fact L)) * R.inv (R.ofNat (fact (n - L)))) := by
              rw [← R.mul_assoc, R.mul_inv_cancel hfn, R.one_mul, ← heqR]
              calc R.ofNat (binom n L)
                  = R.ofNat (binom n L) * (R.ofNat (fact L) * R.inv (R.ofNat (fact L))) *
                    (R.ofNat (fact (n - L)) * R.inv (R.ofNat (fact (n - L)))) := by
                    rw [R.mul_inv_cancel hfL, R.mul_inv_cancel hfnL, R.mul_one, R.mul_one]
                _ = R.ofNat (binom n L) * R.ofNat (fact L) * R.ofNat (fact (n - L)) *
                    (R.inv (R.ofNat (fact L)) * R.inv (R.ofNat (fact (n - L)))) := by
                    rw [← R.mul_assoc (R.ofNat (binom n L)), R.mul_assoc (R.ofNat (binom n L) * R.ofNat (fact L)),
                        ← R.mul_assoc (R.inv (R.ofNat (fact L))), R.mul_comm (R.inv (R.ofNat (fact L))) (R.ofNat (fact (n - L))),
                        R.mul_assoc (R.ofNat (fact (n - L))), ← R.mul_assoc]
            calc R.inv (R.ofNat (fact n)) * R.ofNat (binom n L)
                = R.inv (R.ofNat (fact n)) * (R.ofNat (fact n) * (R.inv (R.ofNat (fact n)) * R.ofNat (binom n L))) :=
                  (R.inv_mul_cancel_left hfn _).symm
              _ = R.inv (R.ofNat (fact n)) * (R.ofNat (fact n) * (R.inv (R.ofNat (fact L)) * R.inv (R.ofNat (fact (n - L))))) := by
                  rw [hmul_eq]
              _ = R.inv (R.ofNat (fact L)) * R.inv (R.ofNat (fact (n - L))) := R.inv_mul_cancel_left hfn _
          show R.inv (R.ofNat (fact n)) * (R.ofNat (binom n L) * R.rpow (C.cabs z) L * R.rpow (C.cabs w) (n - L)) =
               (R.inv (R.ofNat (fact L)) * R.rpow (C.cabs z) L) * (R.inv (R.ofNat (fact (n - L))) * R.rpow (C.cabs w) (n - L))
          calc R.inv (R.ofNat (fact n)) * (R.ofNat (binom n L) * R.rpow (C.cabs z) L * R.rpow (C.cabs w) (n - L))
              = (R.inv (R.ofNat (fact n)) * R.ofNat (binom n L)) * R.rpow (C.cabs z) L * R.rpow (C.cabs w) (n - L) := by
                rw [← R.mul_assoc, ← R.mul_assoc]
            _ = (R.inv (R.ofNat (fact L)) * R.inv (R.ofNat (fact (n - L)))) * R.rpow (C.cabs z) L * R.rpow (C.cabs w) (n - L) := by
                rw [hcoef]
            _ = (R.inv (R.ofNat (fact L)) * R.rpow (C.cabs z) L) * (R.inv (R.ofNat (fact (n - L))) * R.rpow (C.cabs w) (n - L)) := by
                rw [R.mul_assoc (R.inv (R.ofNat (fact L))) (R.inv (R.ofNat (fact (n - L)))) (R.rpow (C.cabs z) L),
                    R.mul_comm (R.inv (R.ofNat (fact (n - L)))) (R.rpow (C.cabs z) L),
                    ← R.mul_assoc (R.inv (R.ofNat (fact L))) (R.rpow (C.cabs z) L) (R.inv (R.ofNat (fact (n - L)))),
                    R.mul_assoc (R.inv (R.ofNat (fact L)) * R.rpow (C.cabs z) L)]
      induction M with
      | zero => rfl
      | succ M ihM =>
        rw [finSumR_succ, ihM, htermR M, finSumR_succ (fun j => ra j * finSumR rb (M + 1 - j)) M]
        have hstep : finSumR (fun j => ra j * finSumR rb (M + 1 - j)) M =
            finSumR (fun j => ra j * finSumR rb (M - j)) M + finSumR (fun j => ra j * rb (M - j)) M := by
          rw [← finSumR_add]
          suffices ∀ L, L ≤ M →
              finSumR (fun j => ra j * finSumR rb (M + 1 - j)) L =
              finSumR (fun j => ra j * finSumR rb (M - j) + ra j * rb (M - j)) L from this M (Nat.le_refl _)
          intro L hL
          induction L with
          | zero => rfl
          | succ L ihL =>
            rw [finSumR_succ, finSumR_succ, ihL (by omega)]
            congr 1
            have hsub : M + 1 - L = (M - L) + 1 := by omega
            rw [hsub, finSumR_succ, R.left_distrib]
        have h1 : M + 1 - M = 1 := by omega
        have hrb1 : finSumR rb 1 = rb 0 := by rw [finSumR_succ, finSumR_zero, R.zero_add]
        rw [hstep, h1, hrb1, finSumR_succ (fun k => ra k * rb (M - k)) M, Nat.sub_self, R.add_assoc]
    rw [hdiagR (2 * N), hdiagR N]
    have hfun_eq : finSumR (fun j => C.cabs (a j) * (finSumR (fun k => C.cabs (b k)) N - finSumR (fun k => C.cabs (b k)) (N - j))) N =
        finSumR (fun j => ra j * finSumR rb N) N - finSumR (fun j => ra j * finSumR rb (N - j)) N := by
      have hrb : (fun k => C.cabs (b k)) = rb := funext hb_eq
      rw [hrb]
      clear hcab hdiag hprod_eq hdiagR
      suffices ∀ L, finSumR (fun j => C.cabs (a j) * (finSumR rb N - finSumR rb (N - j))) L =
          finSumR (fun j => ra j * finSumR rb N) L - finSumR (fun j => ra j * finSumR rb (N - j)) L from this N
      intro L
      induction L with
      | zero => rw [finSumR_zero, finSumR_zero, finSumR_zero, R.sub_self]
      | succ L ihL =>
        rw [finSumR_succ, finSumR_succ, finSumR_succ, ihL, ha_eq L]
        have h1 : ra L * (finSumR rb N - finSumR rb (N - L)) = ra L * finSumR rb N - ra L * finSumR rb (N - L) := by
          rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg]; rfl
        rw [h1]; simp only [R.sub_eq_add_neg]; rw [R.neg_add]
        let x1 := finSumR (fun j => ra j * finSumR rb N) L
        let y1 := finSumR (fun j => ra j * finSumR rb (N - j)) L
        let x2 := ra L * finSumR rb N
        let y2 := ra L * finSumR rb (N - L)
        calc (x1 + -y1) + (x2 + -y2) = x1 + (-y1 + (x2 + -y2)) := R.add_assoc _ _ _
          _ = x1 + ((x2 + -y1) + -y2) := by rw [← R.add_assoc (-y1) x2 (-y2), R.add_comm (-y1) x2]
          _ = (x1 + x2) + (-y1 + -y2) := by rw [R.add_assoc x2 (-y1) (-y2), ← R.add_assoc x1 x2]
    rw [hfun_eq] at hcab
    apply R.le_trans hcab
    -- Suffices finSumR (fun j => ra j * finSumR rb N) N ≤ finSumR (fun j => ra j * finSumR rb (2 * N - j)) (2 * N)
    have hstep1 : finSumR (fun j => ra j * finSumR rb N) N ≤
                  finSumR (fun j => ra j * finSumR rb (2 * N - j)) N := by
      suffices ∀ L, L ≤ N →
          finSumR (fun j => ra j * finSumR rb N) L ≤ finSumR (fun j => ra j * finSumR rb (2 * N - j)) L from this N (Nat.le_refl _)
      intro L hL
      induction L with
      | zero => exact R.le_refl 0
      | succ L ihL =>
        rw [finSumR_succ, finSumR_succ]
        apply R.add_le_add (ihL (by omega))
        apply R.mul_le_mul_of_nonneg_left _ (R.mul_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos L)))) (R.rpow_nonneg (C.cabs_nonneg z) L))
        have hrb_nn : ∀ k, 0 ≤ rb k := fun k =>
          R.mul_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k)))) (R.rpow_nonneg (C.cabs_nonneg w) k)
        have hmono : ∀ a b, a ≤ b → finSumR rb a ≤ finSumR rb b := fun a b hab => by
          induction b with
          | zero => have h0 : a = 0 := Nat.eq_zero_of_le_zero hab; subst h0; exact R.le_refl _
          | succ k ihk =>
            by_cases hak : a ≤ k
            · exact R.le_trans (ihk hak) (finSumR_mono hrb_nn k)
            · have heq : a = k + 1 := by omega
              subst heq; exact R.le_refl _
        exact hmono N (2 * N - L) (by omega)
    have hstep2 : finSumR (fun j => ra j * finSumR rb (2 * N - j)) N ≤
                  finSumR (fun j => ra j * finSumR rb (2 * N - j)) (2 * N) := by
      have hnn : ∀ j, 0 ≤ ra j * finSumR rb (2 * N - j) := fun j =>
        R.mul_nonneg (R.mul_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos j)))) (R.rpow_nonneg (C.cabs_nonneg z) j))
          (finSumR_nonneg (fun k => R.mul_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k)))) (R.rpow_nonneg (C.cabs_nonneg w) k)) _)
      have hmono : ∀ a b, a ≤ b → finSumR (fun j => ra j * finSumR rb (2 * N - j)) a ≤
                                   finSumR (fun j => ra j * finSumR rb (2 * N - j)) b := fun a b hab => by
        induction b with
        | zero => have h0 : a = 0 := Nat.eq_zero_of_le_zero hab; subst h0; exact R.le_refl _
        | succ k ihk =>
          by_cases hak : a ≤ k
          · exact R.le_trans (ihk hak) (finSumR_mono hnn k)
          · have heq : a = k + 1 := by omega
            subst heq; exact R.le_refl _
      exact hmono N (2 * N) (by omega)
    simp only [R.sub_eq_add_neg]
    exact R.add_le_add_right (R.le_trans hstep1 hstep2) _
  -- Now conclude cexp (z + w) = cexp z * cexp w by uniqueness of limits!
  apply C.tendstoC_unique (expSeries.tendsto_eval (z + w))
  intro ε hε
  rcases hprod_tend (ε / 2) (R.half_pos hε) with ⟨N1, hN1⟩
  have hrcau : R.IsCauchyR (fun N => finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow (C.cabs z + C.cabs w) n) N) := by
    have hrnn : 0 ≤ C.cabs z + C.cabs w := R.add_le_add (C.cabs_nonneg z) (C.cabs_nonneg w) |> fun h => by rwa [R.add_zero] at h
    rcases fact_bound_geom (C.cabs z + C.cabs w) hrnn with ⟨B, hB⟩
    exact R.monotone_bounded_cauchy _ B
      (finSumR_mono (fun n => R.mul_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos n)))) (R.rpow_nonneg hrnn n))) hB
  rcases hrcau (ε / 2) (R.half_pos hε) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun N hN => ?_⟩
  have hn1 : N1 ≤ N := Nat.le_trans (Nat.le_max_left _ _) hN
  have hn2 : N2 ≤ N := Nat.le_trans (Nat.le_max_right _ _) hN
  have htri := C.cabs_sub_le (S (z + w) N) (S z N * S w N) (cexp z * cexp w)
  rw [C.cabs_sub_comm (S (z + w) N) (S z N * S w N)] at htri
  have hdiff : C.cabs (S z N * S w N - S (z + w) N) < ε / 2 :=
    R.lt_of_le_of_lt (R.le_trans (hdiff_le N) (R.le_abs_self _)) (hN2 (2 * N) N (by omega) hn2)
  have hsum := R.add_lt_add hdiff (hN1 N hn1)
  rw [R.half_add_half] at hsum
  exact R.lt_of_le_of_lt htri hsum

theorem cexp_conj (z : C) : C.conj (cexp z) = cexp (C.conj z) := by
  have hconj_add : ∀ a b : C, C.conj (a + b) = C.conj a + C.conj b := fun a b =>
    C.ext rfl (R.neg_add _ _)
  have hconj_mul : ∀ a b : C, C.conj (a * b) = C.conj a * C.conj b := fun a b => by
    apply C.ext
    · change a.re * b.re - a.im * b.im = a.re * b.re - (-a.im) * (-b.im)
      rw [R.neg_mul, R.mul_neg, R.neg_neg]
    · change -(a.re * b.im + a.im * b.re) = a.re * (-b.im) + (-a.im) * b.re
      rw [R.neg_add, R.mul_neg, R.neg_mul]
  have hconj_cpow : ∀ u : C, ∀ n : Nat, C.conj (C.cpow u n) = C.cpow (C.conj u) n := fun u n => by
    induction n with
    | zero => exact C.ext rfl R.neg_zero
    | succ n ihn => rw [C.cpow_succ, C.cpow_succ, hconj_mul, ihn]
  have hconj_cabs : ∀ u : C, C.cabs (C.conj u) = C.cabs u := fun u => by
    unfold C.cabs C.normSq C.conj; dsimp only
    rw [R.neg_mul, R.mul_neg, R.neg_neg]
  apply C.tendstoC_unique (u := fun N => finSumC (fun n => expSeries.coeff n * C.cpow (C.conj z) n) N)
  · intro ε hε
    rcases expSeries.tendsto_eval z ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hsum_eq : finSumC (fun k => expSeries.coeff k * C.cpow (C.conj z) k) n =
                   C.conj (finSumC (fun k => expSeries.coeff k * C.cpow z k) n) := by
      clear hn hN
      induction n with
      | zero => exact (C.ext (z := C.conj 0) (w := 0) rfl R.neg_zero).symm
      | succ k ihk =>
        rw [finSumC_succ, finSumC_succ, hconj_add, ihk, hconj_mul, hconj_cpow]
        have hc : expSeries.coeff k = C.conj (expSeries.coeff k) :=
          (C.ext (z := C.conj (expSeries.coeff k)) (w := expSeries.coeff k) rfl R.neg_zero).symm
        rw [← hc]
    dsimp only
    rw [hsum_eq]
    have hsub : C.conj (finSumC (fun k => expSeries.coeff k * C.cpow z k) n) - C.conj (cexp z) =
                C.conj (finSumC (fun k => expSeries.coeff k * C.cpow z k) n - cexp z) := by
      apply C.ext
      · rfl
      · change (-(finSumC (fun k => expSeries.coeff k * C.cpow z k) n).im) - (-(cexp z).im) =
               -((finSumC (fun k => expSeries.coeff k * C.cpow z k) n).im - (cexp z).im)
        simp only [R.sub_eq_add_neg]; rw [R.neg_add, R.neg_neg]
    rw [hsub, hconj_cabs]; exact hN n hn
  · exact expSeries.tendsto_eval (C.conj z)

theorem cexp_ofR (x : R) : cexp (C.ofR x) = C.ofR (rexp x) := by
  apply C.ext
  · rfl
  have him0 : (cexp (C.ofR x)).im = 0 := by
    apply R.tendstoR_unique (u := fun _ => (0 : R))
    · intro ε hε
      rcases expSeries.tendsto_eval (C.ofR x) ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have hterm0 : (finSumC (fun k => expSeries.coeff k * C.cpow (C.ofR x) k) n).im = 0 := by
        have hre_cpow : ∀ k, C.cpow (C.ofR x) k = C.ofR (R.rpow x k) := fun k => by
          induction k with
          | zero => rfl
          | succ k ihk => rw [C.cpow_succ, R.rpow_succ, ihk, C.ofR_mul]
        clear hn hN
        induction n with
        | zero => rfl
        | succ k ihk =>
          rw [finSumC_succ]
          change (finSumC (fun k => expSeries.coeff k * C.cpow (C.ofR x) k) k).im +
                 (expSeries.coeff k * C.cpow (C.ofR x) k).im = 0
          rw [ihk, R.zero_add, hre_cpow k]
          change (C.ofR (R.inv (R.ofNat (fact k))) * C.ofR (R.rpow x k)).im = 0
          rw [← C.ofR_mul]; rfl
      have h1 := R.lt_of_le_of_lt (C.abs_im_le_cabs (finSumC (fun k => expSeries.coeff k * C.cpow (C.ofR x) k) n - cexp (C.ofR x))) (hN n hn)
      change R.abs ((finSumC (fun k => expSeries.coeff k * C.cpow (C.ofR x) k) n).im - (cexp (C.ofR x)).im) < ε at h1
      rwa [hterm0] at h1
    · exact R.tendstoR_const 0
  exact him0

theorem rexp_zero : rexp 0 = 1 := by
  unfold rexp
  have h0 : C.ofR 0 = 0 := rfl
  rw [h0, cexp_zero]; rfl

theorem rexp_add (x y : R) : rexp (x + y) = rexp x * rexp y := by
  have h := cexp_add (C.ofR x) (C.ofR y)
  rw [← C.ofR_add, cexp_ofR, cexp_ofR, cexp_ofR, ← C.ofR_mul] at h
  exact congrArg C.re h

theorem rexp_ge_one_add {x : R} (hx : 0 ≤ x) : 1 + x ≤ rexp x := by
  have htend : R.TendstoR (fun N => finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow x n) N) (rexp x) := by
    intro ε hε
    rcases expSeries.tendsto_eval (C.ofR x) ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hre : (finSumC (fun k => expSeries.coeff k * C.cpow (C.ofR x) k) n).re =
               finSumR (fun k => R.inv (R.ofNat (fact k)) * R.rpow x k) n := by
      have hcp : ∀ k, C.cpow (C.ofR x) k = C.ofR (R.rpow x k) := fun k => by
        induction k with
        | zero => rfl
        | succ k ihk => rw [C.cpow_succ, R.rpow_succ, ihk, C.ofR_mul]
      clear hn hN
      induction n with
      | zero => rfl
      | succ k ihk =>
        rw [finSumC_succ, finSumR_succ]
        change (finSumC (fun k => expSeries.coeff k * C.cpow (C.ofR x) k) k).re +
               (expSeries.coeff k * C.cpow (C.ofR x) k).re = _
        rw [ihk, hcp k]; change _ + (C.ofR (R.inv (R.ofNat (fact k))) * C.ofR (R.rpow x k)).re = _
        rw [← C.ofR_mul]; rfl
    have h1 := R.lt_of_le_of_lt (C.abs_re_le_cabs (finSumC (fun k => expSeries.coeff k * C.cpow (C.ofR x) k) n - cexp (C.ofR x))) (hN n hn)
    change R.abs ((finSumC (fun k => expSeries.coeff k * C.cpow (C.ofR x) k) n).re - (cexp (C.ofR x)).re) < ε at h1
    rwa [hre] at h1
  have hge : ∀ n, 1 + x ≤ finSumR (fun k => R.inv (R.ofNat (fact k)) * R.rpow x k) (n + 2) := by
    intro n
    have hterm_nn : ∀ k, 0 ≤ R.inv (R.ofNat (fact k)) * R.rpow x k := fun k =>
      R.mul_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k)))) (R.rpow_nonneg hx k)
    induction n with
    | zero =>
      rw [finSumR_succ, finSumR_succ, finSumR_zero, R.zero_add, R.rpow_zero, R.rpow_succ, R.rpow_zero, R.one_mul]
      have hinv1 : R.inv (R.ofNat 1) = 1 := by
        have h := R.mul_inv_cancel (show (1 : R) ≠ 0 from fun h0 => R.lt_irrefl 0 (by have hz := R.zero_lt_one; rw [h0] at hz; exact hz))
        rwa [R.one_mul] at h
      change 1 + x ≤ R.inv (R.ofNat 1) * 1 + R.inv (R.ofNat 1) * x
      rw [hinv1, R.one_mul, R.one_mul]; exact R.le_refl _
    | succ n ihn =>
      exact R.le_trans ihn (finSumR_mono hterm_nn (n + 2))
  have htend2 : R.TendstoR (fun n => finSumR (fun k => R.inv (R.ofNat (fact k)) * R.rpow x k) (n + 2)) (rexp x) :=
    fun ε hε => by
      rcases htend ε hε with ⟨N, hN⟩
      exact ⟨N, fun n hn => hN (n + 2) (by omega)⟩
  exact R.tendstoR_le (R.tendstoR_const (1 + x)) htend2 hge

theorem rexp_pos (x : R) : 0 < rexp x := by
  rcases R.le_total 0 x with hx | hx
  · have h1 := rexp_ge_one_add hx
    have h0 : (0 : R) < 1 + x := R.lt_of_lt_of_le R.zero_lt_one (by
      have := R.add_le_add_left hx 1; rwa [R.add_zero] at this)
    exact R.lt_of_lt_of_le h0 h1
  · have hnx : 0 ≤ -x := by have := R.neg_le_neg hx; rwa [R.neg_zero] at this
    have hpos : 0 < rexp (-x) := R.lt_of_lt_of_le (R.lt_of_lt_of_le R.zero_lt_one (by
      have := R.add_le_add_left hnx 1; rwa [R.add_zero] at this)) (rexp_ge_one_add hnx)
    have hprod : rexp x * rexp (-x) = 1 := by rw [← rexp_add, R.add_neg_cancel, rexp_zero]
    rw [R.lt_iff_not_le]; intro hle
    have hneg : 0 ≤ -rexp x := by have := R.neg_le_neg hle; rwa [R.neg_zero] at this
    have hmul := R.mul_nonneg hneg (R.le_of_lt hpos)
    rw [R.neg_mul, hprod] at hmul
    have := R.add_le_add_left hmul 1
    rw [R.add_zero, R.add_neg_cancel] at this
    exact R.lt_iff_not_le.mp R.zero_lt_one this

theorem rexp_le_rexp {x y : R} (h : x ≤ y) : rexp x ≤ rexp y := by
  have hd : 0 ≤ y - x := by
    have := R.add_le_add_right h (-x); rwa [R.add_neg_cancel] at this
  have h1 : 1 ≤ rexp (y - x) := R.le_trans (by
    have := R.add_le_add_left hd 1; rwa [R.add_zero] at this) (rexp_ge_one_add hd)
  have hmul := R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt (rexp_pos x))
  rw [R.mul_one, ← rexp_add] at hmul
  have heq : x + (y - x) = y := by
    simp only [R.sub_eq_add_neg]; rw [R.add_comm y (-x), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  rwa [heq] at hmul

theorem cabs_cexp (z : C) : C.cabs (cexp z) = rexp z.re := by
  have hz : z = C.ofR z.re + C.ofR z.im * C.I := by
    apply C.ext
    · change z.re = z.re + (z.im * 0 - 0 * 1)
      simp only [R.sub_eq_add_neg]; rw [R.mul_zero, R.zero_mul, R.neg_zero, R.add_zero, R.add_zero]
    · change z.im = 0 + (z.im * 1 + 0 * 0)
      rw [R.mul_one, R.zero_mul, R.add_zero, R.zero_add]
  conv => lhs; rw [hz]
  rw [cexp_add, C.cabs_mul, cexp_ofR, C.cabs_ofR, R.abs_of_nonneg (R.le_of_lt (rexp_pos z.re))]
  have him1 : C.cabs (cexp (C.ofR z.im * C.I)) = 1 := by
    let u := cexp (C.ofR z.im * C.I)
    have hconj_arg : C.conj (C.ofR z.im * C.I) = -(C.ofR z.im * C.I) := by
      apply C.ext
      · change z.im * 0 - 0 * 1 = -(z.im * 0 - 0 * 1)
        simp only [R.sub_eq_add_neg]; rw [R.mul_zero, R.zero_mul, R.neg_zero, R.add_zero, R.neg_zero]
      · rfl
    have hprod : u * C.conj u = 1 := by
      unfold u; rw [cexp_conj, hconj_arg, ← cexp_add, C.add_neg_cancel, cexp_zero]
    have hnsq : C.normSq u = 1 := by
      have hre := congrArg C.re hprod
      change u.re * u.re - u.im * (-u.im) = 1 at hre
      simp only [R.sub_eq_add_neg] at hre
      rw [R.mul_neg, R.neg_neg] at hre
      exact hre
    unfold C.cabs; rw [hnsq]
    have h1 := R.sqrt_sq (R.le_of_lt R.zero_lt_one)
    rwa [R.mul_one] at h1
  rw [him1, R.mul_one]

/-! ### The Dominating Function `phi(z) = e^z + e^{-z} + e^{iz} + e^{-iz}` and `psi = phi'` -/

noncomputable def phi (z : C) : C :=
  cexp z + cexp (-z) + cexp (C.I * z) + cexp (-C.I * z)

noncomputable def phiDeriv (k : Nat) (z : C) : C :=
  cexp z + C.cpow (-1) k * cexp (-z) + C.cpow C.I k * cexp (C.I * z) + C.cpow (-C.I) k * cexp (-C.I * z)

noncomputable def psiDeriv (k : Nat) (z : C) : C := phiDeriv (k + 1) z

theorem hasIterCDeriv_phi : HasIterCDeriv phi phiDeriv := by
  refine ⟨funext fun z => ?_, fun k z => ?_⟩
  · unfold phiDeriv phi
    rw [C.cpow_zero, C.cpow_zero, C.cpow_zero, C.one_mul, C.one_mul, C.one_mul]
  · unfold phiDeriv
    have h1 : HasCDerivAt cexp (cexp z) z := cexp_deriv z
    have h2 : HasCDerivAt (fun w => cexp (-w)) (-1 * cexp (-z)) z := by
      have h := HasCDerivAt.comp_linear (f := cexp) 0 (-1) z (by
        have heq : (0 : C) + (-1) * z = -z := by rw [C.zero_add, C.neg_mul, C.one_mul]
        rw [heq]; exact cexp_deriv (-z))
      have hfun : (fun s => cexp (0 + (-1) * s)) = (fun w => cexp (-w)) := funext fun s => by
        rw [C.zero_add, C.neg_mul, C.one_mul]
      rw [hfun, C.mul_comm (cexp (-z)) (-1)] at h; exact h
    have h3 : HasCDerivAt (fun w => cexp (C.I * w)) (C.I * cexp (C.I * z)) z := by
      have h := HasCDerivAt.comp_linear (f := cexp) 0 C.I z (by
        rw [C.zero_add]; exact cexp_deriv (C.I * z))
      have hfun : (fun s => cexp (0 + C.I * s)) = (fun w => cexp (C.I * w)) := funext fun s => by rw [C.zero_add]
      rw [hfun, C.mul_comm (cexp (C.I * z)) C.I] at h; exact h
    have h4 : HasCDerivAt (fun w => cexp (-C.I * w)) (-C.I * cexp (-C.I * z)) z := by
      have h := HasCDerivAt.comp_linear (f := cexp) 0 (-C.I) z (by
        rw [C.zero_add]; exact cexp_deriv (-C.I * z))
      have hfun : (fun s => cexp (0 + (-C.I) * s)) = (fun w => cexp (-C.I * w)) := funext fun s => by rw [C.zero_add]
      rw [hfun, C.mul_comm (cexp (-C.I * z)) (-C.I)] at h; exact h
    have hd2 := HasCDerivAt.const_mul (C.cpow (-1) k) h2
    have hd3 := HasCDerivAt.const_mul (C.cpow C.I k) h3
    have hd4 := HasCDerivAt.const_mul (C.cpow (-C.I) k) h4
    have hsum := HasCDerivAt.add (HasCDerivAt.add (HasCDerivAt.add h1 hd2) hd3) hd4
    have heq : cexp z + C.cpow (-1) k * (-1 * cexp (-z)) + C.cpow C.I k * (C.I * cexp (C.I * z)) +
               C.cpow (-C.I) k * (-C.I * cexp (-C.I * z)) =
               cexp z + C.cpow (-1) (k + 1) * cexp (-z) + C.cpow C.I (k + 1) * cexp (C.I * z) +
               C.cpow (-C.I) (k + 1) * cexp (-C.I * z) := by
      rw [← C.mul_assoc, ← C.mul_assoc, ← C.mul_assoc]; rfl
    rwa [heq] at hsum

theorem cpow_I_four : C.cpow C.I 4 = 1 := by
  have h2 : C.I * C.I = -1 := by
    apply C.ext
    · change 0 * 0 - 1 * 1 = -1; simp only [R.sub_eq_add_neg]; rw [R.zero_mul, R.one_mul, R.zero_add]
    · change 0 * 1 + 1 * 0 = -0; rw [R.zero_mul, R.mul_zero, R.add_zero, R.neg_zero]
  change (((1 * C.I) * C.I) * C.I) * C.I = 1
  rw [C.one_mul, h2, C.neg_mul, C.one_mul, C.neg_mul, h2, C.neg_neg]

theorem cpow_neg_one_four : C.cpow (-1 : C) 4 = 1 := by
  have h2 : (-1 : C) * (-1) = 1 := by rw [C.neg_mul, C.mul_neg, C.neg_neg, C.one_mul]
  change (((1 * -1) * -1) * -1) * -1 = 1
  rw [C.one_mul, h2, C.one_mul, h2]

theorem cpow_neg_I_four : C.cpow (-C.I) 4 = 1 := by
  have h2 : (-C.I) * (-C.I) = -1 := by
    rw [C.neg_mul, C.mul_neg, C.neg_neg]
    apply C.ext
    · change 0 * 0 - 1 * 1 = -1; simp only [R.sub_eq_add_neg]; rw [R.zero_mul, R.one_mul, R.zero_add]
    · change 0 * 1 + 1 * 0 = -0; rw [R.zero_mul, R.mul_zero, R.add_zero, R.neg_zero]
  change (((1 * -C.I) * -C.I) * -C.I) * -C.I = 1
  rw [C.one_mul, h2, C.neg_mul, C.one_mul, C.neg_mul, h2, C.neg_neg]

theorem cpow_add (u : C) (m n : Nat) : C.cpow u (m + n) = C.cpow u m * C.cpow u n := by
  induction n with
  | zero => rw [Nat.add_zero, C.cpow_zero, C.mul_one]
  | succ n ihn => rw [Nat.add_succ, C.cpow_succ, C.cpow_succ, ihn, C.mul_assoc]

theorem psiDeriv_add_four (k : Nat) (z : C) : psiDeriv (k + 4) z = psiDeriv k z := by
  unfold psiDeriv phiDeriv
  have h1 : k + 4 + 1 = (k + 1) + 4 := by omega
  rw [h1, cpow_add (-1) (k + 1) 4, cpow_add C.I (k + 1) 4, cpow_add (-C.I) (k + 1) 4,
      cpow_neg_one_four, cpow_I_four, cpow_neg_I_four, C.mul_one, C.mul_one, C.mul_one]

theorem psiDeriv_mod4 (k : Nat) (z : C) : psiDeriv k z = psiDeriv (k % 4) z := by
  have hdiv : k = k % 4 + 4 * (k / 4) := by omega
  conv => lhs; rw [hdiv]
  induction (k / 4) with
  | zero => simp
  | succ q ihq =>
    have hstep : k % 4 + 4 * (q + 1) = (k % 4 + 4 * q) + 4 := by omega
    rw [hstep, psiDeriv_add_four, ihq]

noncomputable def max4 (a0 a1 a2 a3 : R) : R :=
  R.max (R.max a0 a1) (R.max a2 a3)

noncomputable def Mpsi (z : C) : R :=
  max4 (C.cabs (psiDeriv 0 z) / R.ofNat (fact 0))
       (C.cabs (psiDeriv 1 z) / R.ofNat (fact 1))
       (C.cabs (psiDeriv 2 z) / R.ofNat (fact 2))
       (C.cabs (psiDeriv 3 z) / R.ofNat (fact 3))

theorem le_Mpsi_0 (z : C) : C.cabs (psiDeriv 0 z) / R.ofNat (fact 0) ≤ Mpsi z :=
  R.le_trans (R.le_max_left _ _) (R.le_max_left _ _)
theorem le_Mpsi_1 (z : C) : C.cabs (psiDeriv 1 z) / R.ofNat (fact 1) ≤ Mpsi z :=
  R.le_trans (R.le_max_right _ _) (R.le_max_left _ _)
theorem le_Mpsi_2 (z : C) : C.cabs (psiDeriv 2 z) / R.ofNat (fact 2) ≤ Mpsi z :=
  R.le_trans (R.le_max_left _ _) (R.le_max_right _ _)
theorem le_Mpsi_3 (z : C) : C.cabs (psiDeriv 3 z) / R.ofNat (fact 3) ≤ Mpsi z :=
  R.le_trans (R.le_max_right _ _) (R.le_max_right _ _)

theorem Mpsi_nonneg (z : C) : 0 ≤ Mpsi z :=
  R.le_trans (R.mul_nonneg (C.cabs_nonneg _) (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos 0))))) (le_Mpsi_0 z)

-- Key algebraic lower bound: (2/5) * rexp (max |z.re| |z.im|) ≤ Mpsi z
theorem psi_lower_bound (z : C) :
    R.ofNat 2 / R.ofNat 5 * rexp (R.max (R.abs z.re) (R.abs z.im)) ≤ Mpsi z := by
  let p0 := psiDeriv 0 z
  let p1 := psiDeriv 1 z
  let p2 := psiDeriv 2 z
  let p3 := psiDeriv 3 z
  let e1 := cexp z
  let e2 := cexp (-z)
  let e3 := cexp (C.I * z)
  let e4 := cexp (-C.I * z)
  have hI2 : C.I * C.I = -1 := by
    apply C.ext
    · change 0 * 0 - 1 * 1 = -1; simp only [R.sub_eq_add_neg]; rw [R.zero_mul, R.one_mul, R.zero_add]
    · change 0 * 1 + 1 * 0 = -0; rw [R.zero_mul, R.mul_zero, R.add_zero, R.neg_zero]
  have hp0 : p0 = e1 + (-e2) + C.I * e3 + (-C.I * e4) := by
    unfold p0 psiDeriv phiDeriv e1 e2 e3 e4
    change _ + (1 * -1) * cexp (-z) + (1 * C.I) * cexp (C.I * z) + (1 * -C.I) * cexp (-C.I * z) = _
    rw [C.one_mul, C.one_mul, C.one_mul, C.neg_mul, C.one_mul]
  have hn1_2 : C.cpow (-1 : C) 2 = 1 := by
    change (1 * -1) * -1 = 1; rw [C.one_mul, C.neg_mul, C.mul_neg, C.neg_neg, C.one_mul]
  have hI_2 : C.cpow C.I 2 = -1 := by
    change (1 * C.I) * C.I = -1; rw [C.one_mul, hI2]
  have hnI_2 : C.cpow (-C.I) 2 = -1 := by
    change (1 * -C.I) * -C.I = -1; rw [C.one_mul, C.neg_mul, C.mul_neg, C.neg_neg, hI2]
  have hn1_3 : C.cpow (-1 : C) 3 = -1 := by rw [C.cpow_succ, hn1_2, C.one_mul]
  have hI_3 : C.cpow C.I 3 = -C.I := by rw [C.cpow_succ, hI_2, C.neg_mul, C.one_mul]
  have hnI_3 : C.cpow (-C.I) 3 = C.I := by rw [C.cpow_succ, hnI_2, C.neg_mul, C.one_mul, C.neg_neg]
  have hp1 : p1 = e1 + e2 + (-e3) + (-e4) := by
    unfold p1 psiDeriv phiDeriv e1 e2 e3 e4
    rw [hn1_2, hI_2, hnI_2, C.one_mul, C.neg_mul 1 (cexp (C.I * z)), C.one_mul, C.neg_mul 1 (cexp (-C.I * z)), C.one_mul]
  have hp2 : p2 = e1 + (-e2) + (-C.I * e3) + C.I * e4 := by
    unfold p2 psiDeriv phiDeriv e1 e2 e3 e4
    rw [hn1_3, hI_3, hnI_3, C.neg_mul, C.one_mul]
  have hp3 : p3 = e1 + e2 + e3 + e4 := by
    unfold p3 psiDeriv phiDeriv e1 e2 e3 e4
    rw [cpow_neg_one_four, cpow_I_four, cpow_neg_I_four, C.one_mul, C.one_mul, C.one_mul]
  -- Bound |p0| + |p1| + |p2| + |p3| ≤ 10 * Mpsi z
  have hsum_p : C.cabs p0 + C.cabs p1 + C.cabs p2 + C.cabs p3 ≤ R.ofNat 10 * Mpsi z := by
    have h0 : C.cabs p0 ≤ R.ofNat 1 * Mpsi z := by
      have h := le_Mpsi_0 z; change C.cabs p0 / R.ofNat 1 ≤ Mpsi z at h
      have h1 : R.ofNat 1 = 1 := rfl
      have hne : (1 : R) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hz := R.zero_lt_one; rw [h0] at hz; exact hz)
      have := (R.div_le_iff R.zero_lt_one).mp (h1 ▸ h)
      rwa [R.mul_comm] at this
    have h1 : C.cabs p1 ≤ R.ofNat 1 * Mpsi z := by
      have h := le_Mpsi_1 z; change C.cabs p1 / R.ofNat 1 ≤ Mpsi z at h
      have h1' : R.ofNat 1 = 1 := rfl
      have := (R.div_le_iff R.zero_lt_one).mp (h1' ▸ h)
      rwa [R.mul_comm] at this
    have h2 : C.cabs p2 ≤ R.ofNat 2 * Mpsi z := by
      have h := le_Mpsi_2 z; change C.cabs p2 / R.ofNat 2 ≤ Mpsi z at h
      have := (R.div_le_iff (R.ofNat_pos (show 0 < 2 by decide))).mp h
      rwa [R.mul_comm] at this
    have h3 : C.cabs p3 ≤ R.ofNat 6 * Mpsi z := by
      have h := le_Mpsi_3 z; change C.cabs p3 / R.ofNat 6 ≤ Mpsi z at h
      have := (R.div_le_iff (R.ofNat_pos (show 0 < 6 by decide))).mp h
      rwa [R.mul_comm] at this
    have htot := R.add_le_add (R.add_le_add (R.add_le_add h0 h1) h2) h3
    have h10 : R.ofNat 1 * Mpsi z + R.ofNat 1 * Mpsi z + R.ofNat 2 * Mpsi z + R.ofNat 6 * Mpsi z =
               R.ofNat 10 * Mpsi z := by
      rw [← R.right_distrib, ← R.right_distrib, ← R.right_distrib,
          ← R.ofNat_add, ← R.ofNat_add, ← R.ofNat_add]
    rwa [h10] at htot
  -- Each of 4*e1, 4*e2, 4*e3, 4*e4 has cabs ≤ |p0| + |p1| + |p2| + |p3|
  have hbound_e : ∀ w : C, (w = e1 ∨ w = e2 ∨ w = e3 ∨ w = e4) →
      R.ofNat 4 * C.cabs w ≤ C.cabs p0 + C.cabs p1 + C.cabs p2 + C.cabs p3 := by
    have h4mul : ∀ u : C, C.ofNat 4 * u = u + u + u + u := fun u => by
      have h4 : C.ofNat 4 = 1 + 1 + 1 + 1 := by
        change C.ofR (R.ofNat (1 + 1 + 1 + 1)) = C.ofR 1 + C.ofR 1 + C.ofR 1 + C.ofR 1
        rw [R.ofNat_add, R.ofNat_add, R.ofNat_add, C.ofR_add, C.ofR_add, C.ofR_add]; rfl
      rw [h4, C.right_distrib, C.right_distrib, C.right_distrib, C.one_mul]
    have h4cabs : ∀ u : C, R.ofNat 4 * C.cabs u = C.cabs (C.ofNat 4 * u) := fun u => by
      rw [C.cabs_mul]; unfold C.ofNat; rw [C.cabs_ofR, R.abs_of_nonneg (R.ofNat_nonneg 4)]
    have hI_cabs : C.cabs C.I = 1 := by
      unfold C.cabs C.normSq C.I; dsimp only
      rw [R.zero_mul, R.zero_add, R.sqrt_sq (R.le_of_lt R.zero_lt_one)]
    have htri4 : ∀ a b c d : C, C.cabs (a + b + c + d) ≤ C.cabs a + C.cabs b + C.cabs c + C.cabs d :=
      fun a b c d => R.le_trans (C.cabs_add_le _ _) (R.add_le_add_right
        (R.le_trans (C.cabs_add_le _ _) (R.add_le_add_right (C.cabs_add_le _ _) _)) _)
    -- Helper: (a + b + c + d) + (a' + b' + c' + d') = (a+a') + (b+b') + (c+c') + (d+d')
    have add4 : ∀ a1 b1 c1 d1 a2 b2 c2 d2 : C,
        (a1 + b1 + c1 + d1) + (a2 + b2 + c2 + d2) = (a1 + a2) + (b1 + b2) + (c1 + c2) + (d1 + d2) := by
      intro a1 b1 c1 d1 a2 b2 c2 d2
      have swap4 : ∀ x1 x2 y1 y2 : C, (x1 + x2) + (y1 + y2) = (x1 + y1) + (x2 + y2) := fun x1 x2 y1 y2 => by
        calc (x1 + x2) + (y1 + y2) = x1 + (x2 + (y1 + y2)) := C.add_assoc _ _ _
          _ = x1 + ((y1 + x2) + y2) := by rw [← C.add_assoc x2 y1 y2, C.add_comm x2 y1]
          _ = (x1 + y1) + (x2 + y2) := by rw [C.add_assoc y1 x2 y2, ← C.add_assoc x1 y1]
      rw [swap4 (a1 + b1 + c1) d1 (a2 + b2 + c2) d2,
          swap4 (a1 + b1) c1 (a2 + b2) c2,
          swap4 a1 b1 a2 b2]
    have add4_four : ∀ a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 a4 b4 c4 d4 : C,
        (a1 + b1 + c1 + d1) + (a2 + b2 + c2 + d2) + (a3 + b3 + c3 + d3) + (a4 + b4 + c4 + d4) =
        (a1 + a2 + a3 + a4) + (b1 + b2 + b3 + b4) + (c1 + c2 + c3 + c4) + (d1 + d2 + d3 + d4) := by
      intro a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 a4 b4 c4 d4
      rw [add4 a1 b1 c1 d1 a2 b2 c2 d2,
          add4 (a1 + a2) (b1 + b2) (c1 + c2) (d1 + d2) a3 b3 c3 d3,
          add4 (a1 + a2 + a3) (b1 + b2 + b3) (c1 + c2 + c3) (d1 + d2 + d3) a4 b4 c4 d4]
    intro w hw
    rcases hw with rfl | rfl | rfl | rfl
    · -- 4 * e1 = p0 + p1 + p2 + p3
      have hid : C.ofNat 4 * e1 = p0 + p1 + p2 + p3 := by
        rw [hp0, hp1, hp2, hp3, h4mul, add4_four]; symm
        have s2 : (-e2 + e2) + -e2 + e2 = 0 := by rw [C.neg_add_cancel, C.zero_add, C.neg_add_cancel]
        have s3 : (C.I * e3 + -e3) + -C.I * e3 + e3 = 0 := by
          rw [C.neg_mul, C.add_comm (C.I * e3) (-e3), C.add_assoc (-e3) (C.I * e3), C.add_neg_cancel, C.add_zero, C.neg_add_cancel]
        have s4 : (-C.I * e4 + -e4) + C.I * e4 + e4 = 0 := by
          rw [C.neg_mul, C.add_comm (-(C.I * e4)) (-e4), C.add_assoc (-e4) (-(C.I * e4)), C.neg_add_cancel, C.add_zero, C.neg_add_cancel]
        rw [s2, s3, s4, C.add_zero, C.add_zero, C.add_zero]
      rw [h4cabs, hid]; exact htri4 p0 p1 p2 p3
    · -- 4 * e2 = (-p0) + p1 + (-p2) + p3
      have hid : C.ofNat 4 * e2 = (-p0) + p1 + (-p2) + p3 := by
        rw [hp0, hp1, hp2, hp3, h4mul]
        have hnp0 : -(e1 + -e2 + C.I * e3 + -C.I * e4) = -e1 + e2 + -(C.I * e3) + C.I * e4 := by
          rw [C.neg_add, C.neg_add, C.neg_add, C.neg_neg, C.neg_mul, C.neg_neg]
        have hnp2 : -(e1 + -e2 + -C.I * e3 + C.I * e4) = -e1 + e2 + C.I * e3 + -(C.I * e4) := by
          rw [C.neg_add, C.neg_add, C.neg_add, C.neg_neg, C.neg_mul, C.neg_neg]
        rw [hnp0, hnp2, add4_four]; symm
        have s1 : (-e1 + e1) + -e1 + e1 = 0 := by rw [C.neg_add_cancel, C.zero_add, C.neg_add_cancel]
        have s3 : (-(C.I * e3) + -e3) + C.I * e3 + e3 = 0 := by
          rw [C.add_comm (-(C.I * e3)) (-e3), C.add_assoc (-e3) (-(C.I * e3)), C.neg_add_cancel, C.add_zero, C.neg_add_cancel]
        have s4 : (C.I * e4 + -e4) + -(C.I * e4) + e4 = 0 := by
          rw [C.add_comm (C.I * e4) (-e4), C.add_assoc (-e4) (C.I * e4), C.add_neg_cancel, C.add_zero, C.neg_add_cancel]
        rw [s1, s3, s4, C.zero_add, C.add_zero, C.add_zero]
      rw [h4cabs, hid]
      have h := htri4 (-p0) p1 (-p2) p3
      rwa [C.cabs_neg, C.cabs_neg] at h
    · -- 4 * e3 = (-I * p0) + (-p1) + (I * p2) + p3
      have hid : C.ofNat 4 * e3 = (-C.I * p0) + (-p1) + (C.I * p2) + p3 := by
        rw [hp0, hp1, hp2, hp3, h4mul]
        have hnII : (-C.I) * C.I = 1 := by rw [C.neg_mul, hI2, C.neg_neg]
        have hnInI : (-C.I) * (-C.I) = -1 := by rw [C.neg_mul, C.mul_neg, C.neg_neg, hI2]
        have hInI : C.I * (-C.I) = 1 := by rw [C.mul_neg, hI2, C.neg_neg]
        have ha : -C.I * (e1 + -e2 + C.I * e3 + -C.I * e4) = (-C.I * e1) + (C.I * e2) + e3 + (-e4) := by
          rw [C.left_distrib, C.left_distrib, C.left_distrib,
              C.mul_neg (-C.I) e2, C.neg_mul C.I e2, C.neg_neg,
              ← C.mul_assoc (-C.I) C.I e3, hnII, C.one_mul,
              ← C.mul_assoc (-C.I) (-C.I) e4, hnInI, C.neg_mul 1 e4, C.one_mul]
        have hb : -(e1 + e2 + -e3 + -e4) = -e1 + -e2 + e3 + e4 := by
          rw [C.neg_add, C.neg_add, C.neg_add, C.neg_neg, C.neg_neg]
        have hc : C.I * (e1 + -e2 + -C.I * e3 + C.I * e4) = (C.I * e1) + (-C.I * e2) + e3 + (-e4) := by
          rw [C.left_distrib, C.left_distrib, C.left_distrib,
              C.mul_neg C.I e2, ← C.neg_mul C.I e2,
              ← C.mul_assoc C.I (-C.I) e3, hInI, C.one_mul,
              ← C.mul_assoc C.I C.I e4, hI2, C.neg_mul 1 e4, C.one_mul]
        rw [ha, hb, hc, add4_four]; symm
        have s1 : (-C.I * e1 + -e1) + C.I * e1 + e1 = 0 := by
          rw [C.neg_mul, C.add_comm (-(C.I * e1)) (-e1), C.add_assoc (-e1) (-(C.I * e1)), C.neg_add_cancel, C.add_zero, C.neg_add_cancel]
        have s2 : (C.I * e2 + -e2) + -C.I * e2 + e2 = 0 := by
          rw [C.neg_mul, C.add_comm (C.I * e2) (-e2), C.add_assoc (-e2) (C.I * e2), C.add_neg_cancel, C.add_zero, C.neg_add_cancel]
        have s4 : (-e4 + e4) + -e4 + e4 = 0 := by rw [C.neg_add_cancel, C.zero_add, C.neg_add_cancel]
        rw [s1, s2, s4, C.zero_add, C.zero_add, C.add_zero]
      rw [h4cabs, hid]
      have h := htri4 (-C.I * p0) (-p1) (C.I * p2) p3
      rwa [C.cabs_mul, C.cabs_neg, hI_cabs, R.one_mul, C.cabs_neg, C.cabs_mul, hI_cabs, R.one_mul] at h
    · -- 4 * e4 = (I * p0) + (-p1) + (-I * p2) + p3
      have hid : C.ofNat 4 * e4 = (C.I * p0) + (-p1) + (-C.I * p2) + p3 := by
        rw [hp0, hp1, hp2, hp3, h4mul]
        have hnII : (-C.I) * C.I = 1 := by rw [C.neg_mul, hI2, C.neg_neg]
        have hnInI : (-C.I) * (-C.I) = -1 := by rw [C.neg_mul, C.mul_neg, C.neg_neg, hI2]
        have hInI : C.I * (-C.I) = 1 := by rw [C.mul_neg, hI2, C.neg_neg]
        have ha : C.I * (e1 + -e2 + C.I * e3 + -C.I * e4) = (C.I * e1) + (-C.I * e2) + (-e3) + e4 := by
          rw [C.left_distrib, C.left_distrib, C.left_distrib,
              C.mul_neg C.I e2, ← C.neg_mul C.I e2,
              ← C.mul_assoc C.I C.I e3, hI2, C.neg_mul 1 e3, C.one_mul,
              ← C.mul_assoc C.I (-C.I) e4, hInI, C.one_mul]
        have hb : -(e1 + e2 + -e3 + -e4) = -e1 + -e2 + e3 + e4 := by
          rw [C.neg_add, C.neg_add, C.neg_add, C.neg_neg, C.neg_neg]
        have hc : -C.I * (e1 + -e2 + -C.I * e3 + C.I * e4) = (-C.I * e1) + (C.I * e2) + (-e3) + e4 := by
          rw [C.left_distrib, C.left_distrib, C.left_distrib,
              C.mul_neg (-C.I) e2, C.neg_mul C.I e2, C.neg_neg,
              ← C.mul_assoc (-C.I) (-C.I) e3, hnInI, C.neg_mul 1 e3, C.one_mul,
              ← C.mul_assoc (-C.I) C.I e4, hnII, C.one_mul]
        rw [ha, hb, hc, add4_four]; symm
        have s1 : (C.I * e1 + -e1) + -C.I * e1 + e1 = 0 := by
          rw [C.neg_mul, C.add_comm (C.I * e1) (-e1), C.add_assoc (-e1) (C.I * e1), C.add_neg_cancel, C.add_zero, C.neg_add_cancel]
        have s2 : (-C.I * e2 + -e2) + C.I * e2 + e2 = 0 := by
          rw [C.neg_mul, C.add_comm (-(C.I * e2)) (-e2), C.add_assoc (-e2) (-(C.I * e2)), C.neg_add_cancel, C.add_zero, C.neg_add_cancel]
        have s3 : (-e3 + e3) + -e3 + e3 = 0 := by rw [C.neg_add_cancel, C.zero_add, C.neg_add_cancel]
        rw [s1, s2, s3, C.zero_add, C.zero_add, C.zero_add]
      rw [h4cabs, hid]
      have h := htri4 (C.I * p0) (-p1) (-C.I * p2) p3
      rwa [C.cabs_mul, hI_cabs, R.one_mul, C.cabs_neg, C.cabs_mul, C.cabs_neg, hI_cabs, R.one_mul] at h
  -- Now relate rexp (max |z.re| |z.im|) to one of |e1|, |e2|, |e3|, |e4|
  have hmax_exp : rexp (R.max (R.abs z.re) (R.abs z.im)) ≤
      R.max (R.max (C.cabs e1) (C.cabs e2)) (R.max (C.cabs e3) (C.cabs e4)) := by
    have he1 : C.cabs e1 = rexp z.re := cabs_cexp z
    have he2 : C.cabs e2 = rexp (-z.re) := cabs_cexp (-z)
    have he3 : C.cabs e3 = rexp (-z.im) := by
      unfold e3; rw [cabs_cexp]
      change rexp (0 * z.re - 1 * z.im) = rexp (-z.im)
      simp only [R.sub_eq_add_neg]; rw [R.zero_mul, R.one_mul, R.zero_add]
    have he4 : C.cabs e4 = rexp z.im := by
      unfold e4; rw [cabs_cexp]
      change rexp ((-0) * z.re - (-1) * z.im) = rexp z.im
      simp only [R.sub_eq_add_neg]; rw [R.neg_zero, R.zero_mul, R.neg_mul, R.one_mul, R.neg_neg, R.zero_add]
    rw [he1, he2, he3, he4]
    have hre : rexp (R.abs z.re) ≤ R.max (rexp z.re) (rexp (-z.re)) := by
      by_cases h : 0 ≤ z.re
      · rw [R.abs_of_nonneg h]; exact R.le_max_left _ _
      · rw [R.abs_of_neg (R.lt_iff_not_le.mpr h)]; exact R.le_max_right _ _
    have him : rexp (R.abs z.im) ≤ R.max (rexp (-z.im)) (rexp z.im) := by
      by_cases h : 0 ≤ z.im
      · rw [R.abs_of_nonneg h]; exact R.le_max_right _ _
      · rw [R.abs_of_neg (R.lt_iff_not_le.mpr h)]; exact R.le_max_left _ _
    unfold R.max; split
    · exact R.le_trans him (R.le_max_right _ _)
    · exact R.le_trans hre (R.le_max_left _ _)
  have h4le : R.ofNat 4 * rexp (R.max (R.abs z.re) (R.abs z.im)) ≤ R.ofNat 10 * Mpsi z := by
    have h4m : R.ofNat 4 * R.max (R.max (C.cabs e1) (C.cabs e2)) (R.max (C.cabs e3) (C.cabs e4)) ≤
        R.ofNat 10 * Mpsi z := by
      have hb1 := R.le_trans (hbound_e e1 (Or.inl rfl)) hsum_p
      have hb2 := R.le_trans (hbound_e e2 (Or.inr (Or.inl rfl))) hsum_p
      have hb3 := R.le_trans (hbound_e e3 (Or.inr (Or.inr (Or.inl rfl)))) hsum_p
      have hb4 := R.le_trans (hbound_e e4 (Or.inr (Or.inr (Or.inr rfl)))) hsum_p
      have hmax_mul : ∀ a b : R, R.ofNat 4 * a ≤ R.ofNat 10 * Mpsi z → R.ofNat 4 * b ≤ R.ofNat 10 * Mpsi z →
          R.ofNat 4 * R.max a b ≤ R.ofNat 10 * Mpsi z := fun a b ha hb => by
        unfold R.max; split
        · exact hb
        · exact ha
      exact hmax_mul _ _ (hmax_mul _ _ hb1 hb2) (hmax_mul _ _ hb3 hb4)
    exact R.le_trans (R.mul_le_mul_of_nonneg_left hmax_exp (R.ofNat_nonneg 4)) h4m
  -- Divide by 10: (4/10) = (2/5)
  have h10pos : (0 : R) < R.ofNat 10 := R.ofNat_pos (show 0 < 10 by decide)
  have h5pos : (0 : R) < R.ofNat 5 := R.ofNat_pos (show 0 < 5 by decide)
  have h10ne : R.ofNat 10 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at h10pos; exact h10pos)
  have h5ne : R.ofNat 5 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at h5pos; exact h5pos)
  have hfrac : R.ofNat 2 / R.ofNat 5 * R.ofNat 10 = R.ofNat 4 := by
    have h10 : R.ofNat 10 = R.ofNat 5 * R.ofNat 2 := by rw [← R.ofNat_mul]
    rw [h10, ← R.mul_assoc, R.div_mul_cancel h5ne, ← R.ofNat_mul]
  have hmul := R.mul_le_mul_of_nonneg_right h4le (R.le_of_lt (R.inv_pos h10pos))
  rw [R.mul_comm (R.ofNat 10) (Mpsi z), R.mul_assoc (Mpsi z) (R.ofNat 10), R.mul_inv_cancel h10ne, R.mul_one] at hmul
  have hlhs : R.ofNat 2 / R.ofNat 5 * rexp (R.max (R.abs z.re) (R.abs z.im)) =
              R.ofNat 4 * rexp (R.max (R.abs z.re) (R.abs z.im)) * R.inv (R.ofNat 10) := by
    rw [← hfrac, R.mul_assoc (R.ofNat 2 / R.ofNat 5) (R.ofNat 10),
        R.mul_comm (R.ofNat 10) (rexp (R.max (R.abs z.re) (R.abs z.im))),
        ← R.mul_assoc (R.ofNat 2 / R.ofNat 5) (rexp (R.max (R.abs z.re) (R.abs z.im))) (R.ofNat 10),
        R.mul_assoc (R.ofNat 2 / R.ofNat 5 * rexp (R.max (R.abs z.re) (R.abs z.im))) (R.ofNat 10) (R.inv (R.ofNat 10)),
        R.mul_inv_cancel h10ne, R.mul_one]
  rwa [← hlhs] at hmul

-- Tail decay for m ≥ 4: |psi^{(m)}(z)| / m! ≤ (1/4) * Mpsi z
theorem psi_tail_bound (z : C) (m : Nat) (hm : 4 ≤ m) :
    C.cabs (psiDeriv m z) / R.ofNat (fact m) ≤ R.inv (R.ofNat 4) * Mpsi z := by
  rw [psiDeriv_mod4 m z]
  let r := m % 4
  have hr : r < 4 := Nat.mod_lt m (by decide)
  have hle_M : C.cabs (psiDeriv r z) / R.ofNat (fact r) ≤ Mpsi z := by
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · rw [h0]; exact le_Mpsi_0 z
    · rw [h1]; exact le_Mpsi_1 z
    · rw [h2]; exact le_Mpsi_2 z
    · rw [h3]; exact le_Mpsi_3 z
  -- fact r * 4 ≤ fact m since r ≤ 3 and m ≥ 4 ⇒ fact r ≤ 6 and fact m ≥ 24
  have hfact_le : 4 * fact r ≤ fact m := by
    have hr6 : fact r ≤ 6 := by
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · rw [h0]; decide
      · rw [h1]; decide
      · rw [h2]; decide
      · rw [h3]; decide
    have hm24 : 24 ≤ fact m := by
      have hmono : ∀ a b, a ≤ b → fact a ≤ fact b := fun a b hab => by
        induction b with
        | zero => have h0 : a = 0 := Nat.eq_zero_of_le_zero hab; subst h0; exact Nat.le_refl _
        | succ k ihk =>
          by_cases hak : a ≤ k
          · exact Nat.le_trans (ihk hak) (by rw [fact_succ]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
          · have heq : a = k + 1 := by omega
            subst heq; exact Nat.le_refl _
      exact hmono 4 m hm
    omega
  have hinv_le : R.inv (R.ofNat (fact m)) ≤ R.inv (R.ofNat 4) * R.inv (R.ofNat (fact r)) := by
    have hpos4r : (0 : R) < R.ofNat (4 * fact r) := R.ofNat_pos (Nat.mul_pos (by decide) (fact_pos r))
    have h1 := R.inv_le_inv hpos4r (R.ofNat_le_ofNat hfact_le)
    have hprod_inv : R.inv (R.ofNat (4 * fact r)) = R.inv (R.ofNat 4) * R.inv (R.ofNat (fact r)) := by
      rw [R.ofNat_mul]
      have hne4 : R.ofNat 4 ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (show 0 < 4 by decide); rw [h0] at hp; exact hp)
      have hner : R.ofNat (fact r) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (fact_pos r); rw [h0] at hp; exact hp)
      have hne4r : R.ofNat 4 * R.ofNat (fact r) ≠ 0 := fun h0 => R.lt_irrefl 0 (by
        have hp := R.mul_pos (R.ofNat_pos (show 0 < 4 by decide)) (R.ofNat_pos (fact_pos r)); rw [h0] at hp; exact hp)
      have hmul1 : (R.ofNat 4 * R.ofNat (fact r)) * (R.inv (R.ofNat 4) * R.inv (R.ofNat (fact r))) = 1 := by
        calc (R.ofNat 4 * R.ofNat (fact r)) * (R.inv (R.ofNat 4) * R.inv (R.ofNat (fact r)))
            = (R.ofNat 4 * R.inv (R.ofNat 4)) * (R.ofNat (fact r) * R.inv (R.ofNat (fact r))) := by
              rw [R.mul_assoc, ← R.mul_assoc (R.ofNat (fact r)), R.mul_comm (R.ofNat (fact r)) (R.inv (R.ofNat 4)),
                  R.mul_assoc (R.inv (R.ofNat 4)), ← R.mul_assoc]
          _ = 1 := by rw [R.mul_inv_cancel hne4, R.mul_inv_cancel hner, R.mul_one]
      calc R.inv (R.ofNat 4 * R.ofNat (fact r))
          = R.inv (R.ofNat 4 * R.ofNat (fact r)) * 1 := (R.mul_one _).symm
        _ = R.inv (R.ofNat 4 * R.ofNat (fact r)) *
            ((R.ofNat 4 * R.ofNat (fact r)) * (R.inv (R.ofNat 4) * R.inv (R.ofNat (fact r)))) := by rw [hmul1]
        _ = R.inv (R.ofNat 4) * R.inv (R.ofNat (fact r)) := R.inv_mul_cancel_left hne4r _
    rwa [hprod_inv] at h1
  rw [R.div_eq_mul_inv]
  have hstep1 := R.mul_le_mul_of_nonneg_left hinv_le (C.cabs_nonneg (psiDeriv r z))
  have hre : C.cabs (psiDeriv r z) * (R.inv (R.ofNat 4) * R.inv (R.ofNat (fact r))) =
             R.inv (R.ofNat 4) * (C.cabs (psiDeriv r z) / R.ofNat (fact r)) := by
    rw [R.div_eq_mul_inv, ← R.mul_assoc, R.mul_comm (C.cabs (psiDeriv r z)) (R.inv (R.ofNat 4)), R.mul_assoc]
  rw [hre] at hstep1
  exact R.le_trans hstep1 (R.mul_le_mul_of_nonneg_left hle_M (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 4 by decide)))))

/-! ## Section 7: The Infinite Product `h(z) = (1/25) * prod_{k=1}^infty (1 - z / 16^k)^k` -/

-- Polynomial represented as Nat → R (zero beyond degree)
def polyOne : Nat → R
  | 0 => 1
  | _ + 1 => 0

def polyMulLin (a : Nat → R) (c : R) : Nat → R
  | 0 => a 0
  | n + 1 => a (n + 1) + c * a n

def polyMulPow (a : Nat → R) (c : R) : Nat → Nat → R
  | 0 => a
  | k + 1 => polyMulLin (polyMulPow a c k) c

theorem polyMulLin_comm (a : Nat → R) (c1 c2 : R) :
    polyMulLin (polyMulLin a c1) c2 = polyMulLin (polyMulLin a c2) c1 := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero =>
      change (a 1 + c1 * a 0) + c2 * a 0 = (a 1 + c2 * a 0) + c1 * a 0
      rw [R.add_assoc, R.add_comm (c1 * a 0) (c2 * a 0), ← R.add_assoc]
    | succ n =>
      change (a (n + 2) + c1 * a (n + 1)) + c2 * (a (n + 1) + c1 * a n) =
             (a (n + 2) + c2 * a (n + 1)) + c1 * (a (n + 1) + c2 * a n)
      rw [R.left_distrib, R.left_distrib, ← R.mul_assoc c2 c1, ← R.mul_assoc c1 c2, R.mul_comm c2 c1]
      calc (a (n + 2) + c1 * a (n + 1)) + (c2 * a (n + 1) + c1 * c2 * a n)
          = a (n + 2) + ((c1 * a (n + 1) + c2 * a (n + 1)) + c1 * c2 * a n) := by
            rw [R.add_assoc (a (n + 2)), ← R.add_assoc (c1 * a (n + 1))]
        _ = a (n + 2) + ((c2 * a (n + 1) + c1 * a (n + 1)) + c1 * c2 * a n) := by
            rw [R.add_comm (c1 * a (n + 1)) (c2 * a (n + 1))]
        _ = (a (n + 2) + c2 * a (n + 1)) + (c1 * a (n + 1) + c1 * c2 * a n) := by
            rw [R.add_assoc (c2 * a (n + 1)), ← R.add_assoc (a (n + 2))]

theorem polyMulPow_mulLin_comm (a : Nat → R) (c1 c2 : R) (k : Nat) :
    polyMulLin (polyMulPow a c1 k) c2 = polyMulPow (polyMulLin a c2) c1 k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold polyMulPow; rw [polyMulLin_comm, ih]

theorem polyMulPow_comm (a : Nat → R) (c1 c2 : R) (k1 k2 : Nat) :
    polyMulPow (polyMulPow a c1 k1) c2 k2 = polyMulPow (polyMulPow a c2 k2) c1 k1 := by
  induction k2 with
  | zero => rfl
  | succ k2 ih =>
    change polyMulLin (polyMulPow (polyMulPow a c1 k1) c2 k2) c2 = polyMulPow (polyMulLin (polyMulPow a c2 k2) c2) c1 k1
    rw [ih, polyMulPow_mulLin_comm]

theorem polyMulLin_zero_beyond {a : Nat → R} {D : Nat} (hD : ∀ n, D < n → a n = 0) (c : R) :
    ∀ n, D + 1 < n → polyMulLin a c n = 0 := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    change a (n + 1) + c * a n = 0
    rw [hD (n + 1) (by omega), hD n (by omega), R.mul_zero, R.add_zero]

theorem polyMulPow_zero_beyond {a : Nat → R} {D : Nat} (hD : ∀ n, D < n → a n = 0) (c : R) (k : Nat) :
    ∀ n, D + k < n → polyMulPow a c k n = 0 := by
  induction k with
  | zero => exact hD
  | succ k ih =>
    intro n hn
    exact polyMulLin_zero_beyond ih c n (by omega)

theorem polyMulLin_evalC (a : Nat → R) (c : R) (z : C) (D : Nat) (hD : ∀ n, D < n → a n = 0) :
    finSumC (fun n => C.ofR (polyMulLin a c n) * C.cpow z n) (D + 2) =
    (1 + C.ofR c * z) * finSumC (fun n => C.ofR (a n) * C.cpow z n) (D + 1) := by
  have h1 : finSumC (fun n => C.ofR (polyMulLin a c n) * C.cpow z n) (D + 2) =
      C.ofR (a 0) * C.cpow z 0 +
      finSumC (fun n => (C.ofR (a (n + 1)) + C.ofR c * C.ofR (a n)) * C.cpow z (n + 1)) (D + 1) := by
    have hshift : ∀ f : Nat → C, ∀ m, finSumC f (m + 1) = f 0 + finSumC (fun k => f (k + 1)) m := fun f m => by
      induction m with
      | zero => rw [finSumC_succ, finSumC_zero, finSumC_zero, C.zero_add, C.add_zero]
      | succ m ihm => rw [finSumC_succ, ihm, finSumC_succ, C.add_assoc]
    rw [hshift _ (D + 1)]
    congr 1
    suffices ∀ m, finSumC (fun k => C.ofR (polyMulLin a c (k + 1)) * C.cpow z (k + 1)) m =
        finSumC (fun n => (C.ofR (a (n + 1)) + C.ofR c * C.ofR (a n)) * C.cpow z (n + 1)) m from this (D + 1)
    intro m; induction m with
    | zero => rfl
    | succ m ihm =>
      rw [finSumC_succ, finSumC_succ, ihm]; congr 1
      unfold polyMulLin; rw [C.ofR_add, C.ofR_mul]
  rw [h1]
  have hsplit : finSumC (fun n => (C.ofR (a (n + 1)) + C.ofR c * C.ofR (a n)) * C.cpow z (n + 1)) (D + 1) =
      finSumC (fun n => C.ofR (a (n + 1)) * C.cpow z (n + 1)) (D + 1) +
      finSumC (fun n => (C.ofR c * z) * (C.ofR (a n) * C.cpow z n)) (D + 1) := by
    rw [← finSumC_add]
    suffices ∀ m, finSumC (fun n => (C.ofR (a (n + 1)) + C.ofR c * C.ofR (a n)) * C.cpow z (n + 1)) m =
        finSumC (fun n => C.ofR (a (n + 1)) * C.cpow z (n + 1) + (C.ofR c * z) * (C.ofR (a n) * C.cpow z n)) m from this (D + 1)
    intro m; induction m with
    | zero => rfl
    | succ m ihm =>
      rw [finSumC_succ, finSumC_succ, ihm]; congr 1
      rw [C.right_distrib]; congr 1
      rw [C.cpow_succ]
      calc (C.ofR c * C.ofR (a m)) * (C.cpow z m * z)
          = C.ofR c * (C.ofR (a m) * (C.cpow z m * z)) := C.mul_assoc _ _ _
        _ = C.ofR c * (z * (C.ofR (a m) * C.cpow z m)) := by
            rw [← C.mul_assoc (C.ofR (a m)), C.mul_comm (C.ofR (a m) * C.cpow z m) z]
        _ = (C.ofR c * z) * (C.ofR (a m) * C.cpow z m) := (C.mul_assoc _ _ _).symm
  rw [hsplit, finSumC_mul_left, ← C.add_assoc, C.right_distrib, C.one_mul]
  congr 1
  have hshift2 : C.ofR (a 0) * C.cpow z 0 + finSumC (fun n => C.ofR (a (n + 1)) * C.cpow z (n + 1)) (D + 1) =
      finSumC (fun n => C.ofR (a n) * C.cpow z n) (D + 2) := by
    suffices ∀ m, C.ofR (a 0) * C.cpow z 0 + finSumC (fun n => C.ofR (a (n + 1)) * C.cpow z (n + 1)) m =
        finSumC (fun n => C.ofR (a n) * C.cpow z n) (m + 1) from this (D + 1)
    intro m; induction m with
    | zero => rw [finSumC_zero, finSumC_succ, finSumC_zero, C.add_zero, C.zero_add]
    | succ m ihm => rw [finSumC_succ, ← C.add_assoc, ihm]; rfl
  rw [hshift2, finSumC_succ, hD (D + 1) (Nat.lt_succ_self D)]
  have h0 : C.ofR 0 = 0 := rfl
  rw [h0, C.zero_mul, C.add_zero]

theorem polyMulPow_evalC (a : Nat → R) (c : R) (z : C) (D k : Nat) (hD : ∀ n, D < n → a n = 0) :
    finSumC (fun n => C.ofR (polyMulPow a c k n) * C.cpow z n) (D + k + 1) =
    C.cpow (1 + C.ofR c * z) k * finSumC (fun n => C.ofR (a n) * C.cpow z n) (D + 1) := by
  induction k with
  | zero => rw [Nat.add_zero, C.cpow_zero, C.one_mul]; rfl
  | succ k ih =>
    have hstep : D + (k + 1) + 1 = (D + k) + 2 := by omega
    rw [hstep]
    unfold polyMulPow
    rw [polyMulLin_evalC (polyMulPow a c k) c z (D + k) (polyMulPow_zero_beyond hD c k), ih,
        ← C.mul_assoc, C.cpow_succ, C.mul_comm (1 + C.ofR c * z)]

-- Nonnegativity, monotonicity, and domination for polyMulLin / polyMulPow
theorem polyMulLin_nonneg {b : Nat → R} (hb : ∀ n, 0 ≤ b n) {c : R} (hc : 0 ≤ c) :
    ∀ n, 0 ≤ polyMulLin b c n := by
  intro n; cases n with
  | zero => exact hb 0
  | succ n =>
    unfold polyMulLin
    exact R.add_le_add (hb (n + 1)) (R.mul_nonneg hc (hb n)) |> fun h => by rwa [R.add_zero] at h

theorem polyMulLin_mono {b : Nat → R} (hb : ∀ n, 0 ≤ b n) {c : R} (hc : 0 ≤ c) :
    ∀ n, b n ≤ polyMulLin b c n := by
  intro n; cases n with
  | zero => exact R.le_refl _
  | succ n =>
    unfold polyMulLin
    have := R.add_le_add_left (R.mul_nonneg hc (hb n)) (b (n + 1))
    rwa [R.add_zero] at this

theorem polyMulLin_dom {a b : Nat → R} (hab : ∀ n, R.abs (a n) ≤ b n) {c1 c2 : R} (hc : R.abs c1 ≤ c2) :
    ∀ n, R.abs (polyMulLin a c1 n) ≤ polyMulLin b c2 n := by
  intro n; cases n with
  | zero => exact hab 0
  | succ n =>
    unfold polyMulLin
    have h1 := R.abs_add_le (a (n + 1)) (c1 * a n)
    rw [R.abs_mul] at h1
    have h2 : R.abs c1 * R.abs (a n) ≤ c2 * b n :=
      R.le_trans (R.mul_le_mul_of_nonneg_left (hab n) (R.abs_nonneg c1))
        (R.mul_le_mul_of_nonneg_right hc (R.le_trans (R.abs_nonneg (a n)) (hab n)))
    exact R.le_trans h1 (R.add_le_add (hab (n + 1)) h2)

theorem polyMulLin_diff_dom {a b : Nat → R} (hab : ∀ n, R.abs (a n) ≤ b n) {c1 c2 : R} (hc : R.abs c1 ≤ c2) :
    ∀ n, R.abs (polyMulLin a c1 n - a n) ≤ polyMulLin b c2 n - b n := by
  intro n; cases n with
  | zero => unfold polyMulLin; rw [R.sub_self, R.abs_zero, R.sub_self]; exact R.le_refl 0
  | succ n =>
    unfold polyMulLin
    have h1 : (a (n + 1) + c1 * a n) - a (n + 1) = c1 * a n := by
      simp only [R.sub_eq_add_neg]; rw [R.add_comm (a (n + 1)), R.add_assoc, R.add_neg_cancel, R.add_zero]
    have h2 : (b (n + 1) + c2 * b n) - b (n + 1) = c2 * b n := by
      simp only [R.sub_eq_add_neg]; rw [R.add_comm (b (n + 1)), R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [h1, h2, R.abs_mul]
    exact R.le_trans (R.mul_le_mul_of_nonneg_left (hab n) (R.abs_nonneg c1))
      (R.mul_le_mul_of_nonneg_right hc (R.le_trans (R.abs_nonneg (a n)) (hab n)))

theorem polyMulPow_nonneg {b : Nat → R} (hb : ∀ n, 0 ≤ b n) {c : R} (hc : 0 ≤ c) (k : Nat) :
    ∀ n, 0 ≤ polyMulPow b c k n := by
  induction k with
  | zero => exact hb
  | succ k ih => exact polyMulLin_nonneg ih hc

theorem polyMulPow_mono {b : Nat → R} (hb : ∀ n, 0 ≤ b n) {c : R} (hc : 0 ≤ c) (k : Nat) :
    ∀ n, b n ≤ polyMulPow b c k n := by
  induction k with
  | zero => intro n; exact R.le_refl _
  | succ k ih => intro n; exact R.le_trans (ih n) (polyMulLin_mono (polyMulPow_nonneg hb hc k) hc n)

theorem polyMulPow_dom {a b : Nat → R} (hab : ∀ n, R.abs (a n) ≤ b n) {c1 c2 : R} (hc : R.abs c1 ≤ c2) (k : Nat) :
    ∀ n, R.abs (polyMulPow a c1 k n) ≤ polyMulPow b c2 k n := by
  induction k with
  | zero => exact hab
  | succ k ih => exact polyMulLin_dom ih hc

theorem polyMulPow_diff_dom {a b : Nat → R} (hab : ∀ n, R.abs (a n) ≤ b n) {c1 c2 : R} (hc : R.abs c1 ≤ c2) (k : Nat) :
    ∀ n, R.abs (polyMulPow a c1 k n - a n) ≤ polyMulPow b c2 k n - b n := by
  induction k with
  | zero => intro n; unfold polyMulPow; rw [R.sub_self, R.abs_zero, R.sub_self]; exact R.le_refl 0
  | succ k ih =>
    intro n
    have htri := R.abs_sub_le (polyMulLin (polyMulPow a c1 k) c1 n) (polyMulPow a c1 k n) (a n)
    have hstep := polyMulLin_diff_dom (polyMulPow_dom hab hc k) hc n
    have hsum := R.add_le_add hstep (ih n)
    have htele : (polyMulLin (polyMulPow b c2 k) c2 n - polyMulPow b c2 k n) + (polyMulPow b c2 k n - b n) =
                 polyMulLin (polyMulPow b c2 k) c2 n - b n := by
      simp only [R.sub_eq_add_neg]
      rw [R.add_assoc, ← R.add_assoc (-polyMulPow b c2 k n), R.neg_add_cancel, R.zero_add]
    rw [htele] at hsum
    exact R.le_trans htri hsum

-- Now define the exact partial product polynomials aN and bN for prod_{k=1}^N (1 - z/16^k)^k
noncomputable def inv16pow (k : Nat) : R := R.inv (R.ofNat (16 ^ k))

theorem inv16pow_pos (k : Nat) : 0 < inv16pow k :=
  R.inv_pos (R.ofNat_pos (Nat.pow_pos (show 0 < 16 by decide)))

noncomputable def aN : Nat → Nat → R
  | 0 => polyOne
  | N + 1 => polyMulPow (aN N) (-inv16pow (N + 1)) (N + 1)

noncomputable def bN : Nat → Nat → R
  | 0 => polyOne
  | N + 1 => polyMulPow (bN N) (inv16pow (N + 1)) (N + 1)

noncomputable def aN_skip (d : Nat) : Nat → Nat → R
  | 0 => polyOne
  | N + 1 => if N + 1 = d then aN_skip d N else polyMulPow (aN_skip d N) (-inv16pow (N + 1)) (N + 1)

def degN : Nat → Nat
  | 0 => 0
  | N + 1 => degN N + (N + 1)

theorem polyOne_nonneg (n : Nat) : 0 ≤ polyOne n := by
  cases n with
  | zero => exact R.le_of_lt R.zero_lt_one
  | succ _ => exact R.le_refl 0

theorem polyOne_zero_beyond (n : Nat) (hn : 0 < n) : polyOne n = 0 := by
  cases n with
  | zero => omega
  | succ _ => rfl

theorem bN_nonneg (N n : Nat) : 0 ≤ bN N n := by
  induction N generalizing n with
  | zero => exact polyOne_nonneg n
  | succ N ih => exact polyMulPow_nonneg ih (R.le_of_lt (inv16pow_pos (N + 1))) (N + 1) n

theorem bN_mono (N n : Nat) : bN N n ≤ bN (N + 1) n :=
  polyMulPow_mono (bN_nonneg N) (R.le_of_lt (inv16pow_pos (N + 1))) (N + 1) n

theorem aN_dom (N n : Nat) : R.abs (aN N n) ≤ bN N n := by
  induction N generalizing n with
  | zero =>
    cases n with
    | zero => unfold aN bN polyOne; rw [R.abs_of_nonneg (R.le_of_lt R.zero_lt_one)]; exact R.le_refl 1
    | succ _ => unfold aN bN polyOne; rw [R.abs_zero]; exact R.le_refl 0
  | succ N ih =>
    have hc : R.abs (-inv16pow (N + 1)) ≤ inv16pow (N + 1) := by
      rw [R.abs_neg, R.abs_of_nonneg (R.le_of_lt (inv16pow_pos (N + 1)))]; exact R.le_refl _
    exact polyMulPow_dom ih hc (N + 1) n

theorem aN_diff_dom (N M n : Nat) (h : N ≤ M) :
    R.abs (aN M n - aN N n) ≤ bN M n - bN N n := by
  induction M with
  | zero =>
    have h0 : N = 0 := Nat.eq_zero_of_le_zero h
    subst h0; rw [R.sub_self, R.abs_zero, R.sub_self]; exact R.le_refl 0
  | succ M ih =>
    by_cases hNM : N ≤ M
    · have htri := R.abs_sub_le (aN (M + 1) n) (aN M n) (aN N n)
      have hc : R.abs (-inv16pow (M + 1)) ≤ inv16pow (M + 1) := by
        rw [R.abs_neg, R.abs_of_nonneg (R.le_of_lt (inv16pow_pos (M + 1)))]; exact R.le_refl _
      have hstep : R.abs (aN (M + 1) n - aN M n) ≤ bN (M + 1) n - bN M n :=
        polyMulPow_diff_dom (aN_dom M) hc (M + 1) n
      have hsum := R.add_le_add hstep (ih hNM)
      have htele : (bN (M + 1) n - bN M n) + (bN M n - bN N n) = bN (M + 1) n - bN N n := by
        simp only [R.sub_eq_add_neg]; rw [R.add_assoc, ← R.add_assoc (-bN M n), R.neg_add_cancel, R.zero_add]
      rw [htele] at hsum
      exact R.le_trans htri hsum
    · have heq : N = M + 1 := by omega
      subst heq; rw [R.sub_self, R.abs_zero, R.sub_self]; exact R.le_refl 0

theorem aN_skip_dom (d N n : Nat) : R.abs (aN_skip d N n) ≤ bN N n := by
  induction N generalizing n with
  | zero => exact aN_dom 0 n
  | succ N ih =>
    unfold aN_skip
    split
    · exact R.le_trans (ih n) (bN_mono N n)
    · have hc : R.abs (-inv16pow (N + 1)) ≤ inv16pow (N + 1) := by
        rw [R.abs_neg, R.abs_of_nonneg (R.le_of_lt (inv16pow_pos (N + 1)))]; exact R.le_refl _
      exact polyMulPow_dom ih hc (N + 1) n

theorem aN_skip_diff_dom (d N M n : Nat) (h : N ≤ M) :
    R.abs (aN_skip d M n - aN_skip d N n) ≤ bN M n - bN N n := by
  induction M with
  | zero =>
    have h0 : N = 0 := Nat.eq_zero_of_le_zero h
    subst h0; rw [R.sub_self, R.abs_zero, R.sub_self]; exact R.le_refl 0
  | succ M ih =>
    by_cases hNM : N ≤ M
    · have htri := R.abs_sub_le (aN_skip d (M + 1) n) (aN_skip d M n) (aN_skip d N n)
      have hstep : R.abs (aN_skip d (M + 1) n - aN_skip d M n) ≤ bN (M + 1) n - bN M n := by
        by_cases hMd : M + 1 = d
        · have heq' : aN_skip d (M + 1) = aN_skip d M := by
            change (if M + 1 = d then aN_skip d M else _) = aN_skip d M
            exact ite_eq_left_iff.mpr fun hne => absurd hMd hne
          rw [heq', R.sub_self, R.abs_zero]
          have := R.add_le_add_right (bN_mono M n) (-bN M n); rwa [R.add_neg_cancel] at this
        · have heq' : aN_skip d (M + 1) = polyMulPow (aN_skip d M) (-inv16pow (M + 1)) (M + 1) := by
            change (if M + 1 = d then aN_skip d M else _) = _
            exact ite_eq_right_iff.mpr fun h1 => absurd h1 hMd
          rw [heq']
          have hc : R.abs (-inv16pow (M + 1)) ≤ inv16pow (M + 1) := by
            rw [R.abs_neg, R.abs_of_nonneg (R.le_of_lt (inv16pow_pos (M + 1)))]; exact R.le_refl _
          exact polyMulPow_diff_dom (aN_skip_dom d M) hc (M + 1) n
      have hsum := R.add_le_add hstep (ih hNM)
      have htele : (bN (M + 1) n - bN M n) + (bN M n - bN N n) = bN (M + 1) n - bN N n := by
        simp only [R.sub_eq_add_neg]; rw [R.add_assoc, ← R.add_assoc (-bN M n), R.neg_add_cancel, R.zero_add]
      rw [htele] at hsum
      exact R.le_trans htri hsum
    · have heq : N = M + 1 := by omega
      subst heq; rw [R.sub_self, R.abs_zero, R.sub_self]; exact R.le_refl 0

theorem aN_eq_mul_skip (d N : Nat) (h : d ≤ N) :
    aN N = polyMulPow (aN_skip d N) (-inv16pow d) d := by
  induction N with
  | zero =>
    have h0 : d = 0 := Nat.eq_zero_of_le_zero h
    subst h0; rfl
  | succ N ih =>
    by_cases heq : N + 1 = d
    · subst heq
      change polyMulPow (aN N) (-inv16pow (N + 1)) (N + 1) =
             polyMulPow (if N + 1 = N + 1 then aN_skip (N + 1) N else polyMulPow (aN_skip (N + 1) N) (-inv16pow (N + 1)) (N + 1)) (-inv16pow (N + 1)) (N + 1)
      rw [ite_eq_left_iff.mpr fun hne => absurd rfl hne]
      -- aN_skip (N + 1) N = aN N since N + 1 > N!
      have hsame : ∀ M, M < N + 1 → aN_skip (N + 1) M = aN M := fun M hM => by
        induction M with
        | zero => rfl
        | succ M ihM =>
          change (if M + 1 = N + 1 then aN_skip (N + 1) M else polyMulPow (aN_skip (N + 1) M) (-inv16pow (M + 1)) (M + 1)) =
                 polyMulPow (aN M) (-inv16pow (M + 1)) (M + 1)
          rw [ite_eq_right_iff.mpr fun h1 => by omega, ihM (by omega)]
      rw [hsame N (Nat.lt_succ_self N)]
    · have hdN : d ≤ N := by omega
      change polyMulPow (aN N) (-inv16pow (N + 1)) (N + 1) =
             polyMulPow (if N + 1 = d then aN_skip d N else polyMulPow (aN_skip d N) (-inv16pow (N + 1)) (N + 1)) (-inv16pow d) d
      rw [ite_eq_right_iff.mpr (fun h1 => absurd h1 heq), ih hdN, polyMulPow_comm]

theorem bN_zero_beyond (N n : Nat) (hn : degN N < n) : bN N n = 0 := by
  induction N generalizing n with
  | zero => exact polyOne_zero_beyond n hn
  | succ N ih => exact polyMulPow_zero_beyond ih (inv16pow (N + 1)) (N + 1) n hn

theorem aN_zero_beyond (N n : Nat) (hn : degN N < n) : aN N n = 0 :=
  R.abs_eq_zero.mp (R.le_antisymm (by rw [← bN_zero_beyond N n hn]; exact aN_dom N n) (R.abs_nonneg _))

theorem aN_skip_zero_beyond (d N n : Nat) (hn : degN N < n) : aN_skip d N n = 0 :=
  R.abs_eq_zero.mp (R.le_antisymm (by rw [← bN_zero_beyond N n hn]; exact aN_skip_dom d N n) (R.abs_nonneg _))

-- Growth bound: sum_{n=0}^{M-1} bN N n * r^n ≤ rexp (r / 7) for all r ≥ 0
theorem sum_k_div_16pow_le (N : Nat) :
    finSumR (fun k => R.ofNat (k + 1) * inv16pow (k + 1)) N ≤ R.inv (R.ofNat 7) := by
  -- (k + 1) / 16^{k+1} ≤ 2^{k+1} / 16^{k+1} = 1 / 8^{k+1}, and sum_{k=0}^{N-1} 1/8^{k+1} ≤ 1/7
  have hterm : ∀ k, R.ofNat (k + 1) * inv16pow (k + 1) ≤ R.rpow (R.inv (R.ofNat 8)) (k + 1) := by
    intro k
    have hpow_le : k + 1 ≤ 2 ^ (k + 1) := Nat.le_trans (nat_le_two_pow k) (by rw [Nat.pow_succ]; omega)
    have h16 : 16 ^ (k + 1) = 2 ^ (k + 1) * 8 ^ (k + 1) := by
      have hmul : (2 * 8) ^ (k + 1) = 2 ^ (k + 1) * 8 ^ (k + 1) := Nat.mul_pow 2 8 (k + 1)
      exact hmul
    have hinv8 : R.rpow (R.inv (R.ofNat 8)) (k + 1) = R.inv (R.ofNat (8 ^ (k + 1))) := by
      have hne : R.ofNat (8 ^ (k + 1)) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (Nat.pow_pos (a := 8) (n := k + 1) (show 0 < 8 by decide)); rw [h0] at hp; exact hp)
      have hprod : R.ofNat (8 ^ (k + 1)) * R.rpow (R.inv (R.ofNat 8)) (k + 1) = 1 := by
        rw [← R.rpow_ofNat, ← R.rpow_mul, R.ofNat_inv_mul 8 (show 0 < 8 by decide)]
        have hone : ∀ L, R.rpow 1 L = 1 := fun L => by
          induction L with
          | zero => rfl
          | succ m ihm => rw [R.rpow_succ, ihm, R.mul_one]
        exact hone (k + 1)
      calc R.rpow (R.inv (R.ofNat 8)) (k + 1)
          = R.inv (R.ofNat (8 ^ (k + 1))) * (R.ofNat (8 ^ (k + 1)) * R.rpow (R.inv (R.ofNat 8)) (k + 1)) :=
            (R.inv_mul_cancel_left hne _).symm
        _ = R.inv (R.ofNat (8 ^ (k + 1))) := by rw [hprod, R.mul_one]
    rw [hinv8]
    have h1 : R.ofNat (k + 1) * R.inv (R.ofNat (16 ^ (k + 1))) ≤ R.ofNat (2 ^ (k + 1)) * R.inv (R.ofNat (16 ^ (k + 1))) :=
      R.mul_le_mul_of_nonneg_right (R.ofNat_le_ofNat hpow_le) (R.le_of_lt (inv16pow_pos (k + 1)))
    have hcancel : R.ofNat (2 ^ (k + 1)) * R.inv (R.ofNat (16 ^ (k + 1))) = R.inv (R.ofNat (8 ^ (k + 1))) := by
      rw [h16, R.ofNat_mul]
      have hne2 : R.ofNat (2 ^ (k + 1)) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (Nat.pow_pos (a := 2) (n := k + 1) (show 0 < 2 by decide)); rw [h0] at hp; exact hp)
      have hne8 : R.ofNat (8 ^ (k + 1)) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (Nat.pow_pos (a := 8) (n := k + 1) (show 0 < 8 by decide)); rw [h0] at hp; exact hp)
      have hne16 : R.ofNat (2 ^ (k + 1)) * R.ofNat (8 ^ (k + 1)) ≠ 0 := fun h0 => R.lt_irrefl 0 (by
        have hp := R.mul_pos (R.ofNat_pos (Nat.pow_pos (a := 2) (n := k + 1) (show 0 < 2 by decide))) (R.ofNat_pos (Nat.pow_pos (a := 8) (n := k + 1) (show 0 < 8 by decide))); rw [h0] at hp; exact hp)
      have hm : (R.ofNat (2 ^ (k + 1)) * R.ofNat (8 ^ (k + 1))) * (R.ofNat (2 ^ (k + 1)) * R.inv (R.ofNat (2 ^ (k + 1)) * R.ofNat (8 ^ (k + 1)))) =
                (R.ofNat (2 ^ (k + 1)) * R.ofNat (8 ^ (k + 1))) * R.inv (R.ofNat (8 ^ (k + 1))) := by
        rw [R.mul_comm (R.ofNat (2 ^ (k + 1))) (R.inv _), ← R.mul_assoc, R.mul_inv_cancel hne16, R.one_mul,
            R.mul_assoc, R.mul_inv_cancel hne8, R.mul_one]
      calc R.ofNat (2 ^ (k + 1)) * R.inv (R.ofNat (2 ^ (k + 1)) * R.ofNat (8 ^ (k + 1)))
          = R.inv (R.ofNat (2 ^ (k + 1)) * R.ofNat (8 ^ (k + 1))) *
            ((R.ofNat (2 ^ (k + 1)) * R.ofNat (8 ^ (k + 1))) * (R.ofNat (2 ^ (k + 1)) * R.inv (R.ofNat (2 ^ (k + 1)) * R.ofNat (8 ^ (k + 1))))) :=
            (R.inv_mul_cancel_left hne16 _).symm
        _ = R.inv (R.ofNat (2 ^ (k + 1)) * R.ofNat (8 ^ (k + 1))) *
            ((R.ofNat (2 ^ (k + 1)) * R.ofNat (8 ^ (k + 1))) * R.inv (R.ofNat (8 ^ (k + 1)))) := by rw [hm]
        _ = R.inv (R.ofNat (8 ^ (k + 1))) := R.inv_mul_cancel_left hne16 _
    rwa [hcancel] at h1
  apply R.le_trans (finSumR_le_finSumR hterm N)
  -- Exact telescoping: 7 * sum_{k=0}^{N-1} (1/8)^{k+1} + (1/8)^N = 1
  have htele : R.ofNat 7 * finSumR (fun k => R.rpow (R.inv (R.ofNat 8)) (k + 1)) N + R.rpow (R.inv (R.ofNat 8)) N = 1 := by
    induction N with
    | zero => rw [finSumR_zero, R.mul_zero, R.zero_add, R.rpow_zero]
    | succ N ihN =>
      rw [finSumR_succ, R.left_distrib, R.add_assoc]
      have hstep : R.ofNat 7 * R.rpow (R.inv (R.ofNat 8)) (N + 1) + R.rpow (R.inv (R.ofNat 8)) (N + 1) =
                   R.rpow (R.inv (R.ofNat 8)) N := by
        have h1 : R.ofNat 7 * R.rpow (R.inv (R.ofNat 8)) (N + 1) + R.rpow (R.inv (R.ofNat 8)) (N + 1) =
                  R.ofNat 8 * R.rpow (R.inv (R.ofNat 8)) (N + 1) := by
          have h8 : R.ofNat 8 = R.ofNat 7 + 1 := by change R.ofNat (7 + 1) = R.ofNat 7 + R.ofNat 1; rw [R.ofNat_add]
          rw [h8, R.right_distrib, R.one_mul]
        rw [h1, R.rpow_succ, R.mul_comm (R.rpow (R.inv (R.ofNat 8)) N), ← R.mul_assoc,
            R.ofNat_inv_mul 8 (show 0 < 8 by decide), R.one_mul]
      rw [hstep]; exact ihN
  have hnn : 0 ≤ R.rpow (R.inv (R.ofNat 8)) N :=
    R.rpow_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 8 by decide)))) N
  have hle1 : R.ofNat 7 * finSumR (fun k => R.rpow (R.inv (R.ofNat 8)) (k + 1)) N ≤ 1 := by
    have := R.add_le_add_left hnn (R.ofNat 7 * finSumR (fun k => R.rpow (R.inv (R.ofNat 8)) (k + 1)) N)
    rwa [R.add_zero, htele] at this
  have h7pos : (0 : R) < R.ofNat 7 := R.ofNat_pos (show 0 < 7 by decide)
  have h7ne : R.ofNat 7 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at h7pos; exact h7pos)
  have hmul := R.mul_le_mul_of_nonneg_left hle1 (R.le_of_lt (R.inv_pos h7pos))
  rwa [R.inv_mul_cancel_left h7ne, R.mul_one] at hmul

theorem bN_eval_le_rexp (N : Nat) (r : R) (hr : 0 ≤ r) :
    finSumR (fun n => bN N n * R.rpow r n) (degN N + 1) ≤ rexp (r / R.ofNat 7) := by
  have heval_step : ∀ K : Nat,
      finSumR (fun n => bN K n * R.rpow r n) (degN K + 1) ≤
      rexp (r * finSumR (fun k => R.ofNat (k + 1) * inv16pow (k + 1)) K) := by
    intro K
    induction K with
    | zero =>
      unfold degN bN polyOne
      rw [finSumR_succ, finSumR_zero, R.zero_add, R.rpow_zero, R.mul_one, finSumR_zero, R.mul_zero, rexp_zero]
      exact R.le_refl 1
    | succ K ihK =>
      -- Use polyMulPow_evalC at z = C.ofR r and take .re!
      have hC := polyMulPow_evalC (bN K) (inv16pow (K + 1)) (C.ofR r) (degN K) (K + 1) (bN_zero_beyond K)
      have hre_cpow : ∀ x : R, ∀ n : Nat, C.cpow (C.ofR x) n = C.ofR (R.rpow x n) := fun x n => by
        induction n with
        | zero => rfl
        | succ n ihn => rw [C.cpow_succ, R.rpow_succ, ihn, C.ofR_mul]
      have hre_sum : ∀ f : Nat → R, ∀ m, finSumC (fun n => C.ofR (f n) * C.cpow (C.ofR r) n) m =
          C.ofR (finSumR (fun n => f n * R.rpow r n) m) := fun f m => by
        induction m with
        | zero => rfl
        | succ m ihm => rw [finSumC_succ, finSumR_succ, ihm, hre_cpow, ← C.ofR_mul, ← C.ofR_add]
      rw [hre_sum, hre_sum] at hC
      have h1c : (1 : C) + C.ofR (inv16pow (K + 1)) * C.ofR r = C.ofR (1 + inv16pow (K + 1) * r) := by
        change C.ofR 1 + C.ofR (inv16pow (K + 1)) * C.ofR r = C.ofR (1 + inv16pow (K + 1) * r)
        rw [← C.ofR_mul, ← C.ofR_add]
      rw [h1c, hre_cpow, ← C.ofR_mul] at hC
      have hR := congrArg C.re hC
      change finSumR (fun n => bN (K + 1) n * R.rpow r n) (degN (K + 1) + 1) =
             R.rpow (1 + inv16pow (K + 1) * r) (K + 1) * finSumR (fun n => bN K n * R.rpow r n) (degN K + 1) at hR
      rw [hR]
      -- (1 + r / 16^{K+1})^{K+1} ≤ rexp((K+1) * r / 16^{K+1})
      have hpow_exp : R.rpow (1 + inv16pow (K + 1) * r) (K + 1) ≤ rexp (r * (R.ofNat (K + 1) * inv16pow (K + 1))) := by
        have hu : 0 ≤ inv16pow (K + 1) * r := R.mul_nonneg (R.le_of_lt (inv16pow_pos (K + 1))) hr
        have h1u : 1 + inv16pow (K + 1) * r ≤ rexp (inv16pow (K + 1) * r) := rexp_ge_one_add hu
        have h1u_nn : 0 ≤ 1 + inv16pow (K + 1) * r := R.add_le_add (R.le_of_lt R.zero_lt_one) hu |> fun h => by rwa [R.add_zero] at h
        have hstep1 := R.rpow_le_rpow h1u_nn h1u (K + 1)
        have hrexp_pow : ∀ x : R, ∀ m : Nat, R.rpow (rexp x) m = rexp (R.ofNat m * x) := fun x m => by
          induction m with
          | zero => rw [R.rpow_zero, R.ofNat_zero, R.zero_mul, rexp_zero]
          | succ m ihm =>
            rw [R.rpow_succ, ihm, ← rexp_add, R.ofNat_add, R.ofNat_one, R.right_distrib, R.one_mul]
        rw [hrexp_pow] at hstep1
        have hcomm : R.ofNat (K + 1) * (inv16pow (K + 1) * r) = r * (R.ofNat (K + 1) * inv16pow (K + 1)) := by
          rw [R.mul_comm r, R.mul_assoc]
        rwa [hcomm] at hstep1
      have hmul := R.le_trans
        (R.mul_le_mul_of_nonneg_left ihK (R.rpow_nonneg (R.add_le_add (R.le_of_lt R.zero_lt_one) (R.mul_nonneg (R.le_of_lt (inv16pow_pos (K + 1))) hr) |> fun h => by rwa [R.add_zero] at h) (K + 1)))
        (R.mul_le_mul_of_nonneg_right hpow_exp (R.le_of_lt (rexp_pos _)))
      rw [← rexp_add, ← R.left_distrib, R.add_comm (R.ofNat (K + 1) * inv16pow (K + 1))] at hmul
      exact hmul
  exact R.le_trans (heval_step N) (rexp_le_rexp (by
    rw [R.div_eq_mul_inv]; exact R.mul_le_mul_of_nonneg_left (sum_k_div_16pow_le N) hr))

theorem bN_finSum_le_rexp (N M : Nat) (r : R) (hr : 0 ≤ r) :
    finSumR (fun n => bN N n * R.rpow r n) M ≤ rexp (r / R.ofNat 7) := by
  have hterm_nn : ∀ n, 0 ≤ bN N n * R.rpow r n := fun n => R.mul_nonneg (bN_nonneg N n) (R.rpow_nonneg hr n)
  by_cases hM : M ≤ degN N + 1
  · have hmono : ∀ a b, a ≤ b → finSumR (fun n => bN N n * R.rpow r n) a ≤
                               finSumR (fun n => bN N n * R.rpow r n) b := fun a b hab => by
      induction b with
      | zero => have h0 : a = 0 := Nat.eq_zero_of_le_zero hab; subst h0; exact R.le_refl _
      | succ k ihk =>
        by_cases hak : a ≤ k
        · exact R.le_trans (ihk hak) (finSumR_mono hterm_nn k)
        · have heq : a = k + 1 := by omega
          subst heq; exact R.le_refl _
    exact R.le_trans (hmono M (degN N + 1) hM) (bN_eval_le_rexp N r hr)
  · have hge : degN N + 1 ≤ M := by omega
    have heq : ∀ K, degN N + 1 ≤ K →
        finSumR (fun n => bN N n * R.rpow r n) K = finSumR (fun n => bN N n * R.rpow r n) (degN N + 1) := fun K hK => by
      induction K with
      | zero => omega
      | succ k ihk =>
        by_cases hk : degN N + 1 ≤ k
        · rw [finSumR_succ, bN_zero_beyond N k (by omega), R.zero_mul, R.add_zero, ihk hk]
        · have heq' : k + 1 = degN N + 1 := by omega
          rw [heq']
    rw [heq M hge]; exact bN_eval_le_rexp N r hr

-- Limits b_n = lim_N bN N n, a_n = lim_N aN N n, and a_skip d n = lim_N aN_skip d N n
theorem bN_cauchy (n : Nat) : R.IsCauchyR (fun N => bN N n) := by
  apply R.monotone_bounded_cauchy (fun N => bN N n) (rexp (1 / R.ofNat 7)) (fun N => bN_mono N n)
  intro N
  have h1 := bN_finSum_le_rexp N (n + 1) 1 (R.le_of_lt R.zero_lt_one)
  have hpow1 : R.rpow 1 n = 1 := by
    clear h1
    induction n with
    | zero => rfl
    | succ k ihk => rw [R.rpow_succ, ihk, R.mul_one]
  have hterm : bN N n ≤ finSumR (fun k => bN N k * R.rpow 1 k) (n + 1) := by
    rw [finSumR_succ, hpow1, R.mul_one]
    have hnn := finSumR_nonneg (fun k => R.mul_nonneg (bN_nonneg N k) (R.rpow_nonneg (R.le_of_lt R.zero_lt_one) k)) n
    have := R.add_le_add_right hnn (bN N n); rwa [R.zero_add] at this
  exact R.le_trans hterm h1

theorem aN_cauchy (n : Nat) : R.IsCauchyR (fun N => aN N n) := by
  intro ε hε
  rcases bN_cauchy n ε hε with ⟨K, hK⟩
  refine ⟨K, fun m k hm hk => ?_⟩
  rcases Nat.le_total k m with hkm | hmk
  · exact R.lt_of_le_of_lt (R.le_trans (aN_diff_dom k m n hkm) (R.le_abs_self _)) (hK m k hm hk)
  · rw [R.abs_sub_comm]
    exact R.lt_of_le_of_lt (R.le_trans (aN_diff_dom m k n hmk) (R.le_abs_self _)) (hK k m hk hm)

theorem aN_skip_cauchy (d n : Nat) : R.IsCauchyR (fun N => aN_skip d N n) := by
  intro ε hε
  rcases bN_cauchy n ε hε with ⟨K, hK⟩
  refine ⟨K, fun m k hm hk => ?_⟩
  rcases Nat.le_total k m with hkm | hmk
  · exact R.lt_of_le_of_lt (R.le_trans (aN_skip_diff_dom d k m n hkm) (R.le_abs_self _)) (hK m k hm hk)
  · rw [R.abs_sub_comm]
    exact R.lt_of_le_of_lt (R.le_trans (aN_skip_diff_dom d m k n hmk) (R.le_abs_self _)) (hK k m hk hm)

noncomputable def bLim (n : Nat) : R := R.rlim (fun N => bN N n) (bN_cauchy n)
noncomputable def aLim (n : Nat) : R := R.rlim (fun N => aN N n) (aN_cauchy n)
noncomputable def aSkipLim (d n : Nat) : R := R.rlim (fun N => aN_skip d N n) (aN_skip_cauchy d n)

theorem bLim_nonneg (n : Nat) : 0 ≤ bLim n :=
  R.tendstoR_le (R.tendstoR_const 0) (R.tendsto_rlim _ (bN_cauchy n)) (fun N => bN_nonneg N n)

theorem bN_le_bLim (N n : Nat) : bN N n ≤ bLim n := by
  have hmono_ge : ∀ M, N ≤ M → bN N n ≤ bN M n := fun M hM => by
    induction M with
    | zero => have h0 : N = 0 := Nat.eq_zero_of_le_zero hM; subst h0; exact R.le_refl _
    | succ k ihk =>
      by_cases hNk : N ≤ k
      · exact R.le_trans (ihk hNk) (bN_mono k n)
      · have heq : N = k + 1 := by omega
        subst heq; exact R.le_refl _
  have htend : R.TendstoR (fun k => bN (N + k) n) (bLim n) := fun ε hε => by
    rcases R.tendsto_rlim _ (bN_cauchy n) ε hε with ⟨K, hK⟩
    exact ⟨K, fun k hk => hK (N + k) (by omega)⟩
  exact R.tendstoR_le (R.tendstoR_const (bN N n)) htend (fun k => hmono_ge (N + k) (by omega))

theorem abs_aLim_le_bLim (n : Nat) : R.abs (aLim n) ≤ bLim n := by
  have htend_abs : R.TendstoR (fun N => R.abs (aN N n)) (R.abs (aLim n)) := by
    intro ε hε
    rcases R.tendsto_rlim _ (aN_cauchy n) ε hε with ⟨K, hK⟩
    refine ⟨K, fun N hN => ?_⟩
    have h1 : R.abs (aN N n) - R.abs (aLim n) ≤ R.abs (aN N n - aLim n) := by
      have htri := R.abs_add_le (aN N n - aLim n) (aLim n)
      have heq : (aN N n - aLim n) + aLim n = aN N n := by
        simp only [R.sub_eq_add_neg]; rw [R.add_assoc, R.neg_add_cancel, R.add_zero]
      rw [heq] at htri
      have := R.add_le_add_right htri (-R.abs (aLim n))
      rwa [R.add_assoc, R.add_neg_cancel, R.add_zero] at this
    have h2 : R.abs (aLim n) - R.abs (aN N n) ≤ R.abs (aN N n - aLim n) := by
      have htri := R.abs_add_le (aLim n - aN N n) (aN N n)
      have heq : (aLim n - aN N n) + aN N n = aLim n := by
        simp only [R.sub_eq_add_neg]; rw [R.add_assoc, R.neg_add_cancel, R.add_zero]
      rw [heq, R.abs_sub_comm] at htri
      have := R.add_le_add_right htri (-R.abs (aN N n))
      rwa [R.add_assoc, R.add_neg_cancel, R.add_zero] at this
    have habs : R.abs (R.abs (aN N n) - R.abs (aLim n)) ≤ R.abs (aN N n - aLim n) := by
      apply R.abs_le.mpr; refine ⟨?_, h1⟩
      have := R.neg_le_neg h2
      have heq : -(R.abs (aLim n) - R.abs (aN N n)) = R.abs (aN N n) - R.abs (aLim n) := by
        simp only [R.sub_eq_add_neg]; rw [R.neg_add, R.neg_neg, R.add_comm]
      rwa [heq] at this
    exact R.lt_of_le_of_lt habs (hK N hN)
  exact R.tendstoR_le htend_abs (R.tendsto_rlim _ (bN_cauchy n)) (fun N => aN_dom N n)

theorem abs_aSkipLim_le_bLim (d n : Nat) : R.abs (aSkipLim d n) ≤ bLim n := by
  have htend_abs : R.TendstoR (fun N => R.abs (aN_skip d N n)) (R.abs (aSkipLim d n)) := by
    intro ε hε
    rcases R.tendsto_rlim _ (aN_skip_cauchy d n) ε hε with ⟨K, hK⟩
    refine ⟨K, fun N hN => ?_⟩
    have h1 : R.abs (aN_skip d N n) - R.abs (aSkipLim d n) ≤ R.abs (aN_skip d N n - aSkipLim d n) := by
      have htri := R.abs_add_le (aN_skip d N n - aSkipLim d n) (aSkipLim d n)
      have heq : (aN_skip d N n - aSkipLim d n) + aSkipLim d n = aN_skip d N n := by
        simp only [R.sub_eq_add_neg]; rw [R.add_assoc, R.neg_add_cancel, R.add_zero]
      rw [heq] at htri
      have := R.add_le_add_right htri (-R.abs (aSkipLim d n))
      rwa [R.add_assoc, R.add_neg_cancel, R.add_zero] at this
    have h2 : R.abs (aSkipLim d n) - R.abs (aN_skip d N n) ≤ R.abs (aN_skip d N n - aSkipLim d n) := by
      have htri := R.abs_add_le (aSkipLim d n - aN_skip d N n) (aN_skip d N n)
      have heq : (aSkipLim d n - aN_skip d N n) + aN_skip d N n = aSkipLim d n := by
        simp only [R.sub_eq_add_neg]; rw [R.add_assoc, R.neg_add_cancel, R.add_zero]
      rw [heq, R.abs_sub_comm] at htri
      have := R.add_le_add_right htri (-R.abs (aN_skip d N n))
      rwa [R.add_assoc, R.add_neg_cancel, R.add_zero] at this
    have habs : R.abs (R.abs (aN_skip d N n) - R.abs (aSkipLim d n)) ≤ R.abs (aN_skip d N n - aSkipLim d n) := by
      apply R.abs_le.mpr; refine ⟨?_, h1⟩
      have := R.neg_le_neg h2
      have heq : -(R.abs (aSkipLim d n) - R.abs (aN_skip d N n)) = R.abs (aN_skip d N n) - R.abs (aSkipLim d n) := by
        simp only [R.sub_eq_add_neg]; rw [R.neg_add, R.neg_neg, R.add_comm]
      rwa [heq] at this
    exact R.lt_of_le_of_lt habs (hK N hN)
  exact R.tendstoR_le htend_abs (R.tendsto_rlim _ (bN_cauchy n)) (fun N => aN_skip_dom d N n)

theorem bLim_finSum_le_rexp (M : Nat) (r : R) (hr : 0 ≤ r) :
    finSumR (fun n => bLim n * R.rpow r n) M ≤ rexp (r / R.ofNat 7) := by
  have htend : R.TendstoR (fun N => finSumR (fun n => bN N n * R.rpow r n) M)
                          (finSumR (fun n => bLim n * R.rpow r n) M) := by
    induction M with
    | zero => exact R.tendstoR_const 0
    | succ M ihM =>
      have hterm : R.TendstoR (fun N => bN N M * R.rpow r M) (bLim M * R.rpow r M) :=
        R.tendstoR_mul (R.tendsto_rlim _ (bN_cauchy M)) (R.tendstoR_const _)
      exact R.tendstoR_add ihM hterm
  exact R.tendstoR_le htend (R.tendstoR_const _) (fun N => bN_finSum_le_rexp N M r hr)

noncomputable def PSeries : EntireSeries where
  coeff n := C.ofR (aLim n)
  dom n := bLim n
  dom_nonneg := bLim_nonneg
  coeff_le n := by rw [C.cabs_ofR]; exact abs_aLim_le_bLim n
  bound r := rexp (r / R.ofNat 7)
  bound_spec r hr M := bLim_finSum_le_rexp M r hr

noncomputable def RSkipSeries (d : Nat) : EntireSeries where
  coeff n := C.ofR (aSkipLim d n)
  dom n := bLim n
  dom_nonneg := bLim_nonneg
  coeff_le n := by rw [C.cabs_ofR]; exact abs_aSkipLim_le_bLim d n
  bound r := rexp (r / R.ofNat 7)
  bound_spec r hr M := bLim_finSum_le_rexp M r hr

noncomputable def hFunc (z : C) : C := C.ofR (R.inv (R.ofNat 25)) * PSeries.eval z
noncomputable def hDeriv (k : Nat) (z : C) : C := C.ofR (R.inv (R.ofNat 25)) * (PSeries.iterDeriv k).eval z

theorem hasIterCDeriv_h : HasIterCDeriv hFunc hDeriv :=
  HasIterCDeriv.const_mul (C.ofR (R.inv (R.ofNat 25))) PSeries.hasIterCDeriv_eval

-- Key derivative bound for h: |h^{(m+1)}(z)| / m! ≤ (1/25) * rexp (max |z.re| |z.im|)
theorem rexp_half_le_two : rexp (R.inv 2) ≤ 2 := by
  have htend : R.TendstoR (fun N => finSumR (fun n => R.inv (R.ofNat (fact n)) * R.rpow (R.inv 2) n) N) (rexp (R.inv 2)) := by
    intro ε hε
    rcases expSeries.tendsto_eval (C.ofR (R.inv 2)) ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hre : (finSumC (fun k => expSeries.coeff k * C.cpow (C.ofR (R.inv 2)) k) n).re =
               finSumR (fun k => R.inv (R.ofNat (fact k)) * R.rpow (R.inv 2) k) n := by
      have hcp : ∀ k, C.cpow (C.ofR (R.inv 2)) k = C.ofR (R.rpow (R.inv 2) k) := fun k => by
        induction k with
        | zero => rfl
        | succ k ihk => rw [C.cpow_succ, R.rpow_succ, ihk, C.ofR_mul]
      clear hn hN
      induction n with
      | zero => rfl
      | succ k ihk =>
        rw [finSumC_succ, finSumR_succ]
        change (finSumC (fun k => expSeries.coeff k * C.cpow (C.ofR (R.inv 2)) k) k).re +
               (expSeries.coeff k * C.cpow (C.ofR (R.inv 2)) k).re = _
        rw [ihk, hcp k]; change _ + (C.ofR (R.inv (R.ofNat (fact k))) * C.ofR (R.rpow (R.inv 2) k)).re = _
        rw [← C.ofR_mul]; rfl
    have h1 := R.lt_of_le_of_lt (C.abs_re_le_cabs (finSumC (fun k => expSeries.coeff k * C.cpow (C.ofR (R.inv 2)) k) n - cexp (C.ofR (R.inv 2)))) (hN n hn)
    change R.abs ((finSumC (fun k => expSeries.coeff k * C.cpow (C.ofR (R.inv 2)) k) n).re - rexp (R.inv 2)) < ε at h1
    rwa [hre] at h1
  apply R.tendstoR_le htend (R.tendstoR_const 2)
  intro N
  have hterm : ∀ k, R.inv (R.ofNat (fact k)) * R.rpow (R.inv 2) k ≤ R.rpow (R.inv 2) k := fun k => by
    have hinv1 : R.inv (R.ofNat (fact k)) ≤ 1 := by
      have h1 := R.inv_le_inv R.zero_lt_one (R.ofNat_le_ofNat (fact_pos k))
      have hi1 : R.inv 1 = 1 := by
        have h := R.mul_inv_cancel (show (1 : R) ≠ 0 from fun h0 => R.lt_irrefl 0 (by have hz := R.zero_lt_one; rw [h0] at hz; exact hz))
        rwa [R.one_mul] at h
      rwa [hi1] at h1
    have := R.mul_le_mul_of_nonneg_right hinv1 (R.rpow_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 2 by decide)))) k)
    rwa [R.one_mul] at this
  apply R.le_trans (finSumR_le_finSumR hterm N)
  have hexact : finSumR (fun j => R.rpow (R.inv 2) j) N + 2 * R.rpow (R.inv 2) N = 2 := by
    induction N with
    | zero => rw [finSumR_zero, R.zero_add, R.rpow_zero, R.mul_one]
    | succ n ihn =>
      rw [finSumR_succ, R.add_assoc, R.rpow_succ]
      have h2ne : (2 : R) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp : (0 : R) < 2 := R.ofNat_pos (show 0 < 2 by decide); rw [h0] at hp; exact hp)
      have hstep : R.rpow (R.inv 2) n + 2 * (R.rpow (R.inv 2) n * R.inv 2) = 2 * R.rpow (R.inv 2) n := by
        rw [R.mul_comm (R.rpow (R.inv 2) n) (R.inv 2), ← R.mul_assoc 2, R.mul_inv_cancel h2ne, R.one_mul]
        have h11 : (2 : R) = 1 + 1 := by change R.ofNat (1 + 1) = 1 + 1; rw [R.ofNat_add]; rfl
        rw [h11, R.right_distrib, R.one_mul]
      rw [hstep]; exact ihn
  have hnn : 0 ≤ 2 * R.rpow (R.inv 2) N :=
    R.mul_nonneg (R.ofNat_nonneg 2) (R.rpow_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 2 by decide)))) N)
  have := R.add_le_add_left hnn (finSumR (fun j => R.rpow (R.inv 2) j) N)
  rwa [R.add_zero, hexact] at this

theorem iterDeriv_dom_eq (s : EntireSeries) (k n : Nat) :
    (s.iterDeriv k).dom n * R.ofNat (fact n) = R.ofNat (fact (n + k)) * s.dom (n + k) := by
  induction k generalizing n with
  | zero => rw [Nat.add_zero, R.mul_comm]; rfl
  | succ k ih =>
    change R.ofNat (n + 1) * (s.iterDeriv k).dom (n + 1) * R.ofNat (fact n) = _
    have hre : R.ofNat (n + 1) * (s.iterDeriv k).dom (n + 1) * R.ofNat (fact n) =
               (s.iterDeriv k).dom (n + 1) * R.ofNat (fact (n + 1)) := by
      rw [fact_succ, R.ofNat_mul, R.mul_comm (R.ofNat (n + 1)) ((s.iterDeriv k).dom (n + 1)), R.mul_assoc]
    rw [hre, ih (n + 1)]
    have hidx : n + 1 + k = n + (k + 1) := by omega
    rw [hidx]

theorem h_deriv_bound (z : C) (m : Nat) :
    C.cabs (hDeriv (m + 1) z) / R.ofNat (fact m) ≤
      R.inv (R.ofNat 25) * rexp (R.max (R.abs z.re) (R.abs z.im)) := by
  -- Step 1: bound |(PSeries.iterDeriv (m+1)).eval z| / m! ≤ (m+1)/2^{m+1} * rexp((|z|+2)/7)
  have hP_bd : C.cabs ((PSeries.iterDeriv (m + 1)).eval z) / R.ofNat (fact m) ≤
      R.ofNat (m + 1) * R.inv (R.ofNat (2 ^ (m + 1))) * rexp ((C.cabs z + 2) / R.ofNat 7) := by
    let r := C.cabs z
    have hr0 : 0 ≤ r := C.cabs_nonneg z
    have hsum_le : ∀ N, finSumR (fun n => (PSeries.iterDeriv (m + 1)).dom n * R.rpow r n) N / R.ofNat (fact m) ≤
        R.ofNat (m + 1) * R.inv (R.ofNat (2 ^ (m + 1))) * rexp ((r + 2) / R.ofNat 7) := by
      intro N
      have hfm_pos : (0 : R) < R.ofNat (fact m) := R.ofNat_pos (fact_pos m)
      have hfm_ne : R.ofNat (fact m) ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hfm_pos; exact hfm_pos)
      have h2m_pos : (0 : R) < R.ofNat (2 ^ (m + 1)) := R.ofNat_pos (Nat.pow_pos (a := 2) (n := m + 1) (show 0 < 2 by decide))
      have h2m_ne : R.ofNat (2 ^ (m + 1)) ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at h2m_pos; exact h2m_pos)
      -- Multiply by 2^{m+1} * m! = 2^{m+1} * (m+1)! / (m+1):
      -- Each term: dom_{m+1}(n) / m! * r^n * 2^{m+1} = (m+1) * binom(n+m+1, m+1) * bLim(n+m+1) * r^n * 2^{m+1}
      -- ≤ (m+1) * bLim(n+m+1) * (r + 2)^{n+m+1}!
      have hterm_le : ∀ n, (PSeries.iterDeriv (m + 1)).dom n * R.rpow r n * R.ofNat (2 ^ (m + 1)) ≤
          R.ofNat (fact m) * (R.ofNat (m + 1) * (bLim (n + (m + 1)) * R.rpow (r + 2) (n + (m + 1)))) := by
        intro n
        have hfn_pos : (0 : R) < R.ofNat (fact n) := R.ofNat_pos (fact_pos n)
        have hfn_ne : R.ofNat (fact n) ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hfn_pos; exact hfn_pos)
        -- Use binom(n + m + 1, m + 1) * r^n * 2^{m+1} ≤ (r + 2)^{n + m + 1}
        have hbinom_le : R.ofNat (binom (n + (m + 1)) (m + 1)) * R.rpow r n * R.ofNat (2 ^ (m + 1)) ≤
            R.rpow (r + 2) (n + (m + 1)) := by
          have hC := cpow_add_binom (C.ofR 2) (C.ofR r) (n + (m + 1))
          have hre_cpow : ∀ x : R, ∀ k : Nat, C.cpow (C.ofR x) k = C.ofR (R.rpow x k) := fun x k => by
            induction k with
            | zero => rfl
            | succ k ihk => rw [C.cpow_succ, R.rpow_succ, ihk, C.ofR_mul]
          have hre_sum : ∀ f : Nat → R, ∀ L, finSumC (fun k => C.ofR (f k)) L = C.ofR (finSumR f L) := fun f L => by
            induction L with
            | zero => rfl
            | succ L ihL => rw [finSumC_succ, finSumR_succ, ihL, C.ofR_add]
          rw [← C.ofR_add, hre_cpow] at hC
          have hfun : (fun k => C.ofNat (binom (n + (m + 1)) k) * C.cpow (C.ofR 2) k * C.cpow (C.ofR r) (n + (m + 1) - k)) =
                      (fun k => C.ofR (R.ofNat (binom (n + (m + 1)) k) * R.rpow 2 k * R.rpow r (n + (m + 1) - k))) := funext fun k => by
            rw [hre_cpow, hre_cpow]; unfold C.ofNat; rw [← C.ofR_mul, ← C.ofR_mul]
          rw [hfun, hre_sum] at hC
          have hR := congrArg C.re hC
          change R.rpow (2 + r) (n + (m + 1)) =
                 finSumR (fun k => R.ofNat (binom (n + (m + 1)) k) * R.rpow 2 k * R.rpow r (n + (m + 1) - k)) (n + (m + 1) + 1) at hR
          rw [R.add_comm 2 r] at hR; rw [hR]
          -- Pick the k = m + 1 term out of the nonnegative sum!
          have hterm_nn : ∀ k, 0 ≤ R.ofNat (binom (n + (m + 1)) k) * R.rpow 2 k * R.rpow r (n + (m + 1) - k) := fun k =>
            R.mul_nonneg (R.mul_nonneg (R.ofNat_nonneg _) (R.rpow_nonneg (R.ofNat_nonneg 2) k)) (R.rpow_nonneg hr0 _)
          have hpick : ∀ f : Nat → R, (∀ k, 0 ≤ f k) → ∀ j L, j < L → f j ≤ finSumR f L := fun f hf j L hj => by
            induction L with
            | zero => omega
            | succ L ihL =>
              rw [finSumR_succ]
              by_cases hjeq : j = L
              · subst hjeq
                have := R.add_le_add_right (finSumR_nonneg hf j) (f j); rwa [R.zero_add] at this
              · exact R.le_trans (ihL (by omega)) (by have := R.add_le_add_left (hf L) (finSumR f L); rwa [R.add_zero] at this)
          have hp := hpick _ hterm_nn (m + 1) (n + (m + 1) + 1) (by omega)
          have hsub : n + (m + 1) - (m + 1) = n := by omega
          rw [hsub, R.mul_assoc (R.ofNat (binom (n + (m + 1)) (m + 1))), R.mul_comm (R.rpow 2 (m + 1)),
              ← R.mul_assoc (R.ofNat (binom (n + (m + 1)) (m + 1)))] at hp
          have h2eq : R.rpow 2 (m + 1) = R.ofNat (2 ^ (m + 1)) := R.rpow_ofNat 2 (m + 1)
          rwa [h2eq] at hp
        -- Multiply hbinom_le by fact(m+1) * fact n * bLim(n+m+1), then cancel fact n > 0!
        have hbf := binom_fact (n + (m + 1)) (m + 1) (by omega)
        have hsub : n + (m + 1) - (m + 1) = n := by omega
        rw [hsub] at hbf
        have hdom_eq := iterDeriv_dom_eq PSeries (m + 1) n
        change (PSeries.iterDeriv (m + 1)).dom n * R.ofNat (fact n) =
               R.ofNat (fact (n + (m + 1))) * bLim (n + (m + 1)) at hdom_eq
        have hmul := R.mul_le_mul_of_nonneg_left hbinom_le
          (R.mul_nonneg (R.mul_nonneg (R.ofNat_nonneg (fact (m + 1))) (R.ofNat_nonneg (fact n))) (bLim_nonneg (n + (m + 1))))
        have hlhs : R.ofNat (fact (m + 1)) * R.ofNat (fact n) * bLim (n + (m + 1)) *
            (R.ofNat (binom (n + (m + 1)) (m + 1)) * R.rpow r n * R.ofNat (2 ^ (m + 1))) =
            R.ofNat (fact n) * ((PSeries.iterDeriv (m + 1)).dom n * R.rpow r n * R.ofNat (2 ^ (m + 1))) := by
          have hbfR : R.ofNat (binom (n + (m + 1)) (m + 1)) * R.ofNat (fact (m + 1)) * R.ofNat (fact n) =
                      R.ofNat (fact (n + (m + 1))) := by
            rw [← R.ofNat_mul, ← R.ofNat_mul, hbf]
          have h1 : R.ofNat (fact (m + 1)) * R.ofNat (fact n) * bLim (n + (m + 1)) * R.ofNat (binom (n + (m + 1)) (m + 1)) =
                    R.ofNat (fact (n + (m + 1))) * bLim (n + (m + 1)) := by
            rw [← hbfR]
            let a := R.ofNat (fact (m + 1)); let b := R.ofNat (fact n); let c := bLim (n + (m + 1)); let d := R.ofNat (binom (n + (m + 1)) (m + 1))
            calc a * b * c * d = (a * b * d) * c := by rw [R.mul_assoc (a * b), R.mul_comm c d, ← R.mul_assoc (a * b)]
              _ = d * a * b * c := by rw [R.mul_comm (a * b) d, ← R.mul_assoc d a b]
          calc R.ofNat (fact (m + 1)) * R.ofNat (fact n) * bLim (n + (m + 1)) *
               (R.ofNat (binom (n + (m + 1)) (m + 1)) * R.rpow r n * R.ofNat (2 ^ (m + 1)))
              = (R.ofNat (fact (m + 1)) * R.ofNat (fact n) * bLim (n + (m + 1)) * R.ofNat (binom (n + (m + 1)) (m + 1))) *
                R.rpow r n * R.ofNat (2 ^ (m + 1)) := by rw [← R.mul_assoc, ← R.mul_assoc]
            _ = (R.ofNat (fact (n + (m + 1))) * bLim (n + (m + 1))) * R.rpow r n * R.ofNat (2 ^ (m + 1)) := by rw [h1]
            _ = ((PSeries.iterDeriv (m + 1)).dom n * R.ofNat (fact n)) * R.rpow r n * R.ofNat (2 ^ (m + 1)) := by rw [← hdom_eq]
            _ = R.ofNat (fact n) * ((PSeries.iterDeriv (m + 1)).dom n * R.rpow r n * R.ofNat (2 ^ (m + 1))) := by
                rw [R.mul_comm ((PSeries.iterDeriv (m + 1)).dom n) (R.ofNat (fact n)), R.mul_assoc (R.ofNat (fact n)), R.mul_assoc (R.ofNat (fact n))]
        have hrhs : R.ofNat (fact (m + 1)) * R.ofNat (fact n) * bLim (n + (m + 1)) * R.rpow (r + 2) (n + (m + 1)) =
            R.ofNat (fact n) * (R.ofNat (fact m) * (R.ofNat (m + 1) * (bLim (n + (m + 1)) * R.rpow (r + 2) (n + (m + 1))))) := by
          rw [fact_succ m, R.ofNat_mul]
          let a := R.ofNat (m + 1); let b := R.ofNat (fact m); let c := R.ofNat (fact n)
          let d := bLim (n + (m + 1)); let e := R.rpow (r + 2) (n + (m + 1))
          calc a * b * c * d * e = c * (b * a) * (d * e) := by rw [R.mul_comm (a * b) c, R.mul_comm a b, R.mul_assoc]
            _ = c * (b * (a * (d * e))) := by rw [R.mul_assoc c, R.mul_assoc b]
        rw [hlhs, hrhs] at hmul
        have hcancel := R.mul_le_mul_of_nonneg_left hmul (R.le_of_lt (R.inv_pos hfn_pos))
        rwa [R.inv_mul_cancel_left hfn_ne, R.inv_mul_cancel_left hfn_ne] at hcancel
      -- Sum hterm_le over n = 0 .. N - 1!
      have hsum_step : finSumR (fun n => (PSeries.iterDeriv (m + 1)).dom n * R.rpow r n) N * R.ofNat (2 ^ (m + 1)) ≤
          R.ofNat (fact m) * R.ofNat (m + 1) * rexp ((r + 2) / R.ofNat 7) := by
        have h1 : finSumR (fun n => (PSeries.iterDeriv (m + 1)).dom n * R.rpow r n) N * R.ofNat (2 ^ (m + 1)) =
                  finSumR (fun n => (PSeries.iterDeriv (m + 1)).dom n * R.rpow r n * R.ofNat (2 ^ (m + 1))) N := by
          rw [R.mul_comm, ← finSumR_mul_left]
          suffices ∀ L, finSumR (fun n => R.ofNat (2 ^ (m + 1)) * ((PSeries.iterDeriv (m + 1)).dom n * R.rpow r n)) L =
              finSumR (fun n => (PSeries.iterDeriv (m + 1)).dom n * R.rpow r n * R.ofNat (2 ^ (m + 1))) L from this N
          intro L; induction L with
          | zero => rfl
          | succ L ihL => rw [finSumR_succ, finSumR_succ, ihL, R.mul_comm]
        rw [h1]
        have h2 := finSumR_le_finSumR hterm_le N
        rw [finSumR_mul_left, finSumR_mul_left] at h2
        have hshift_le : finSumR (fun n => bLim (n + (m + 1)) * R.rpow (r + 2) (n + (m + 1))) N ≤
                         finSumR (fun k => bLim k * R.rpow (r + 2) k) (N + (m + 1)) := by
          have hsplit : ∀ L, finSumR (fun k => bLim k * R.rpow (r + 2) k) (L + (m + 1)) =
              finSumR (fun k => bLim k * R.rpow (r + 2) k) (m + 1) +
              finSumR (fun n => bLim (n + (m + 1)) * R.rpow (r + 2) (n + (m + 1))) L := fun L => by
            induction L with
            | zero => rw [Nat.zero_add, finSumR_zero, R.add_zero]
            | succ L ihL =>
              have hidx : L + 1 + (m + 1) = (L + (m + 1)) + 1 := by omega
              rw [hidx, finSumR_succ (fun k => bLim k * R.rpow (r + 2) k) (L + (m + 1)), ihL, R.add_assoc, ← finSumR_succ]
          rw [hsplit N]
          have hnn := finSumR_nonneg (fun k => R.mul_nonneg (bLim_nonneg k) (R.rpow_nonneg (R.add_le_add hr0 (R.ofNat_nonneg 2) |> fun h => by rwa [R.add_zero] at h) k)) (m + 1)
          have := R.add_le_add_right hnn (finSumR (fun n => bLim (n + (m + 1)) * R.rpow (r + 2) (n + (m + 1))) N)
          rwa [R.zero_add] at this
        have h3 := R.le_trans hshift_le (bLim_finSum_le_rexp (N + (m + 1)) (r + 2)
          (R.add_le_add hr0 (R.ofNat_nonneg 2) |> fun h => by rwa [R.add_zero] at h))
        rw [R.mul_assoc (R.ofNat (fact m)) (R.ofNat (m + 1))]
        exact R.le_trans h2 (R.mul_le_mul_of_nonneg_left (R.mul_le_mul_of_nonneg_left h3 (R.ofNat_nonneg (m + 1))) (R.ofNat_nonneg (fact m)))
      -- Divide hsum_step by fact m * 2^{m+1}
      have hdiv1 := R.mul_le_mul_of_nonneg_right hsum_step (R.le_of_lt (R.inv_pos h2m_pos))
      rw [R.mul_assoc _ (R.ofNat (2 ^ (m + 1))), R.mul_inv_cancel h2m_ne, R.mul_one] at hdiv1
      have hdiv2 := R.mul_le_mul_of_nonneg_right hdiv1 (R.le_of_lt (R.inv_pos hfm_pos))
      have hrhs_eq : R.ofNat (fact m) * R.ofNat (m + 1) * rexp ((r + 2) / R.ofNat 7) *
          R.inv (R.ofNat (2 ^ (m + 1))) * R.inv (R.ofNat (fact m)) =
          R.ofNat (m + 1) * R.inv (R.ofNat (2 ^ (m + 1))) * rexp ((r + 2) / R.ofNat 7) := by
        let a := R.ofNat (fact m); let b := R.ofNat (m + 1); let e := rexp ((r + 2) / R.ofNat 7)
        let d := R.inv (R.ofNat (2 ^ (m + 1)))
        calc a * b * e * d * R.inv a
            = (a * R.inv a) * (b * d * e) := by
              rw [R.mul_assoc a b e, R.mul_assoc a (b * e) d, R.mul_assoc a (b * e * d) (R.inv a),
                  R.mul_comm (b * e * d) (R.inv a), ← R.mul_assoc a (R.inv a) (b * e * d),
                  R.mul_assoc b e d, R.mul_comm e d, ← R.mul_assoc b d e]
          _ = b * d * e := by rw [R.mul_inv_cancel hfm_ne, R.one_mul]
      rw [hrhs_eq] at hdiv2
      exact hdiv2
    -- Take N → ∞ on |(PSeries.iterDeriv (m+1)).eval z| / m!
    have hfm_pos : (0 : R) < R.ofNat (fact m) := R.ofNat_pos (fact_pos m)
    apply (R.div_le_iff hfm_pos).mpr
    apply R.tendstoR_le (C.tendstoC_cabs ((PSeries.iterDeriv (m + 1)).tendsto_eval z)) (R.tendstoR_const _)
    intro N
    have h1 := cabs_finSumC_le (fun n => (PSeries.iterDeriv (m + 1)).coeff n * C.cpow z n) N
    have h2 : finSumR (fun n => C.cabs ((PSeries.iterDeriv (m + 1)).coeff n * C.cpow z n)) N ≤
              finSumR (fun n => (PSeries.iterDeriv (m + 1)).dom n * R.rpow r n) N := by
      apply finSumR_le_finSumR; intro n
      rw [C.cabs_mul, C.cabs_cpow]
      exact R.mul_le_mul_of_nonneg_right ((PSeries.iterDeriv (m + 1)).coeff_le n) (R.rpow_nonneg hr0 n)
    have h3 := (R.div_le_iff hfm_pos).mp (hsum_le N)
    exact R.le_trans h1 (R.le_trans h2 h3)
  -- Step 2: (m + 1) / 2^{m+1} * rexp((|z| + 2)/7) ≤ rexp(max |z.re| |z.im|)
  have hm_half : R.ofNat (m + 1) * R.inv (R.ofNat (2 ^ (m + 1))) ≤ R.inv 2 := by
    have hpow : 2 * (m + 1) ≤ 2 ^ (m + 1) := by
      have h1 := nat_le_two_pow m
      rw [Nat.pow_succ]; omega
    have h2pos : (0 : R) < 2 := R.ofNat_pos (show 0 < 2 by decide)
    have h2m_pos : (0 : R) < R.ofNat (2 ^ (m + 1)) := R.ofNat_pos (Nat.pow_pos (a := 2) (n := m + 1) (show 0 < 2 by decide))
    have h2m_ne : R.ofNat (2 ^ (m + 1)) ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at h2m_pos; exact h2m_pos)
    have h2ne : (2 : R) ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at h2pos; exact h2pos)
    have hleR : R.ofNat 2 * R.ofNat (m + 1) ≤ R.ofNat (2 ^ (m + 1)) := by
      rw [← R.ofNat_mul]; exact R.ofNat_le_ofNat hpow
    have h1 := R.mul_le_mul_of_nonneg_right hleR (R.le_of_lt (R.inv_pos h2m_pos))
    rw [R.mul_inv_cancel h2m_ne] at h1
    have h2 := R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt (R.inv_pos h2pos))
    rw [R.mul_one, ← R.mul_assoc (R.inv 2), ← R.mul_assoc (R.inv 2)] at h2
    have hinv2 : R.inv 2 * R.ofNat 2 = 1 := by rw [R.mul_comm]; exact R.mul_inv_cancel h2ne
    rwa [hinv2, R.one_mul] at h2
  have hexp_split : rexp ((C.cabs z + 2) / R.ofNat 7) = rexp (C.cabs z / R.ofNat 7) * rexp (R.ofNat 2 / R.ofNat 7) := by
    rw [← rexp_add, R.div_eq_mul_inv, R.div_eq_mul_inv, R.div_eq_mul_inv, R.right_distrib]; rfl
  have hexp27 : rexp (R.ofNat 2 / R.ofNat 7) ≤ 2 := by
    have h27 : R.ofNat 2 / R.ofNat 7 ≤ R.inv 2 := by
      have h7pos : (0 : R) < R.ofNat 7 := R.ofNat_pos (show 0 < 7 by decide)
      have h2pos : (0 : R) < 2 := R.ofNat_pos (show 0 < 2 by decide)
      apply (R.div_le_iff h7pos).mpr
      have hmul := R.mul_le_mul_of_nonneg_right (R.ofNat_le_ofNat (show 4 ≤ 7 by decide)) (R.le_of_lt (R.inv_pos h2pos))
      have h4 : R.ofNat 4 * R.inv 2 = R.ofNat 2 := by
        have h22 : R.ofNat 4 = R.ofNat 2 * R.ofNat 2 := by rw [← R.ofNat_mul]
        have h2ne : (2 : R) ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at h2pos; exact h2pos)
        rw [h22, R.mul_assoc]; change R.ofNat 2 * (2 * R.inv 2) = R.ofNat 2; rw [R.mul_inv_cancel h2ne, R.mul_one]
      rw [h4, R.mul_comm (R.ofNat 7)] at hmul; exact hmul
    exact R.le_trans (rexp_le_rexp h27) rexp_half_le_two
  have hexp_z : rexp (C.cabs z / R.ofNat 7) ≤ rexp (R.max (R.abs z.re) (R.abs z.im)) := by
    apply rexp_le_rexp
    have h7pos : (0 : R) < R.ofNat 7 := R.ofNat_pos (show 0 < 7 by decide)
    apply (R.div_le_iff h7pos).mpr
    have h1 := C.cabs_le_abs_re_add_abs_im z
    have h2 : R.abs z.re + R.abs z.im ≤ R.max (R.abs z.re) (R.abs z.im) + R.max (R.abs z.re) (R.abs z.im) :=
      R.add_le_add (R.le_max_left _ _) (R.le_max_right _ _)
    have h3 : R.max (R.abs z.re) (R.abs z.im) + R.max (R.abs z.re) (R.abs z.im) =
              R.max (R.abs z.re) (R.abs z.im) * R.ofNat 2 := by
      have h11 : R.ofNat 2 = 1 + 1 := by change R.ofNat (1 + 1) = 1 + 1; rw [R.ofNat_add]; rfl
      rw [h11, R.left_distrib, R.mul_one]
    have h4 : R.max (R.abs z.re) (R.abs z.im) * R.ofNat 2 ≤ R.max (R.abs z.re) (R.abs z.im) * R.ofNat 7 :=
      R.mul_le_mul_of_nonneg_left (R.ofNat_le_ofNat (show 2 ≤ 7 by decide))
        (R.le_trans (R.abs_nonneg z.re) (R.le_max_left _ _))
    exact R.le_trans h1 (R.le_trans h2 (h3 ▸ h4))
  have hcomb : R.ofNat (m + 1) * R.inv (R.ofNat (2 ^ (m + 1))) * rexp ((C.cabs z + 2) / R.ofNat 7) ≤
               rexp (R.max (R.abs z.re) (R.abs z.im)) := by
    rw [hexp_split]
    have h1 : R.ofNat (m + 1) * R.inv (R.ofNat (2 ^ (m + 1))) * (rexp (C.cabs z / R.ofNat 7) * rexp (R.ofNat 2 / R.ofNat 7)) ≤
              R.inv 2 * (rexp (R.max (R.abs z.re) (R.abs z.im)) * 2) := by
      have ha := R.mul_le_mul_of_nonneg_right hm_half (R.le_of_lt (R.mul_pos (rexp_pos (C.cabs z / R.ofNat 7)) (rexp_pos (R.ofNat 2 / R.ofNat 7))))
      have hb := R.mul_le_mul_of_nonneg_left
        (R.le_trans (R.mul_le_mul_of_nonneg_right hexp_z (R.le_of_lt (rexp_pos _)))
          (R.mul_le_mul_of_nonneg_left hexp27 (R.le_of_lt (rexp_pos _))))
        (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 2 by decide))))
      exact R.le_trans ha hb
    have h2ne : (2 : R) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp : (0 : R) < 2 := R.ofNat_pos (show 0 < 2 by decide); rw [h0] at hp; exact hp)
    have hcancel : R.inv 2 * (rexp (R.max (R.abs z.re) (R.abs z.im)) * 2) = rexp (R.max (R.abs z.re) (R.abs z.im)) := by
      rw [R.mul_comm (rexp _) 2, R.inv_mul_cancel_left h2ne]
    rwa [hcancel] at h1
  -- Step 3: multiply by 1/25!
  unfold hDeriv
  rw [C.cabs_mul, C.cabs_ofR, R.abs_of_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 25 by decide)))),
      R.div_eq_mul_inv, R.mul_assoc, ← R.div_eq_mul_inv]
  exact R.mul_le_mul_of_nonneg_left (R.le_trans hP_bd hcomb) (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 25 by decide))))

-- Factorization: PSeries.eval z = (1 - z/16^d)^d * (RSkipSeries d).eval z
theorem PSeries_factor (d : Nat) (z : C) :
    PSeries.eval z = C.cpow (1 + C.ofR (-inv16pow d) * z) d * (RSkipSeries d).eval z := by
  -- Use coefficient identity aLim = polyMulPow (aSkipLim d) (-inv16pow d) d!
  have hcoef : aLim = polyMulPow (aSkipLim d) (-inv16pow d) d := by
    funext n
    have hlin_tend : ∀ (u : Nat → Nat → R) (uLim : Nat → R) (c : R),
        (∀ k, R.TendstoR (fun N => u N k) (uLim k)) →
        ∀ k, R.TendstoR (fun N => polyMulLin (u N) c k) (polyMulLin uLim c k) := fun u uLim c hu k => by
      cases k with
      | zero => exact hu 0
      | succ k => exact R.tendstoR_add (hu (k + 1)) (R.tendstoR_mul (R.tendstoR_const c) (hu k))
    have hpow_tend : ∀ (u : Nat → Nat → R) (uLim : Nat → R) (c : R) (j : Nat),
        (∀ k, R.TendstoR (fun N => u N k) (uLim k)) →
        ∀ k, R.TendstoR (fun N => polyMulPow (u N) c j k) (polyMulPow uLim c j k) := fun u uLim c j hu => by
      induction j with
      | zero => exact hu
      | succ j ih => exact hlin_tend _ _ c ih
    have ht1 : R.TendstoR (fun N => aN (N + d) n) (aLim n) := fun ε hε => by
      rcases R.tendsto_rlim _ (aN_cauchy n) ε hε with ⟨K, hK⟩
      exact ⟨K, fun N hN => hK (N + d) (by omega)⟩
    have ht2 : R.TendstoR (fun N => polyMulPow (aN_skip d (N + d)) (-inv16pow d) d n)
                          (polyMulPow (aSkipLim d) (-inv16pow d) d n) :=
      hpow_tend (fun N => aN_skip d (N + d)) (aSkipLim d) (-inv16pow d) d (fun k ε hε => by
        rcases R.tendsto_rlim _ (aN_skip_cauchy d k) ε hε with ⟨K, hK⟩
        exact ⟨K, fun N hN => hK (N + d) (by omega)⟩) n
    have hfun : (fun N => aN (N + d) n) = (fun N => polyMulPow (aN_skip d (N + d)) (-inv16pow d) d n) :=
      funext fun N => congrFun (aN_eq_mul_skip d (N + d) (by omega)) n
    rw [hfun] at ht1
    exact R.tendstoR_unique ht1 ht2
  -- Show for any EntireSeries s with coeff n = C.ofR (a n), multiplying coefficients by (1 + c z) multiplies eval by (1 + c z)!
  have hmulLin_eval : ∀ (a : Nat → R) (c : R) (L1 L2 : C),
      C.TendstoC (fun M => finSumC (fun n => C.ofR (a n) * C.cpow z n) M) L1 →
      C.TendstoC (fun M => finSumC (fun n => C.ofR (polyMulLin a c n) * C.cpow z n) M) L2 →
      C.TendstoC (fun M => C.ofR (a M) * C.cpow z M) 0 →
      L2 = (1 + C.ofR c * z) * L1 := by
    intro a c L1 L2 hL1 hL2 hterm0
    -- For every M ≥ 1: sum_{n=0}^M (polyMulLin a c n) z^n = (1 + c z) * sum_{n=0}^{M-1} a_n z^n + a_M z^M
    have hid : ∀ M, finSumC (fun n => C.ofR (polyMulLin a c n) * C.cpow z n) (M + 1) =
        (1 + C.ofR c * z) * finSumC (fun n => C.ofR (a n) * C.cpow z n) M + C.ofR (a M) * C.cpow z M := by
      intro M
      induction M with
      | zero =>
        rw [finSumC_succ, finSumC_zero, finSumC_zero, C.zero_add, C.mul_zero, C.zero_add]; rfl
      | succ M ihM =>
        rw [finSumC_succ (fun n => C.ofR (polyMulLin a c n) * C.cpow z n) (M + 1), ihM,
            finSumC_succ (fun n => C.ofR (a n) * C.cpow z n) M, C.left_distrib]
        unfold polyMulLin
        rw [C.ofR_add, C.ofR_mul, C.right_distrib (C.ofR (a (M + 1))), C.cpow_succ]
        have hre : (C.ofR c * C.ofR (a M)) * (C.cpow z M * z) = (C.ofR c * z) * (C.ofR (a M) * C.cpow z M) := by
          calc (C.ofR c * C.ofR (a M)) * (C.cpow z M * z)
              = C.ofR c * (C.ofR (a M) * (C.cpow z M * z)) := C.mul_assoc _ _ _
            _ = C.ofR c * (z * (C.ofR (a M) * C.cpow z M)) := by
                rw [← C.mul_assoc (C.ofR (a M)), C.mul_comm (C.ofR (a M) * C.cpow z M) z]
            _ = (C.ofR c * z) * (C.ofR (a M) * C.cpow z M) := (C.mul_assoc _ _ _).symm
        rw [hre]
        let A := (1 + C.ofR c * z) * finSumC (fun n => C.ofR (a n) * C.cpow z n) M
        let B := C.ofR (a M) * C.cpow z M
        let D := C.ofR (a (M + 1)) * (C.cpow z M * z)
        let E := (C.ofR c * z) * B
        calc A + B + (D + E) = A + (B + (E + D)) := by rw [C.add_comm D E, C.add_assoc A B (E + D)]
          _ = (A + (B + E)) + D := by rw [← C.add_assoc B E D, ← C.add_assoc A (B + E) D]
          _ = (A + (1 + C.ofR c * z) * B) + D := by rw [C.right_distrib 1 (C.ofR c * z) B, C.one_mul]
    -- Take M → ∞ on hid M!
    have hL2' : C.TendstoC (fun M => finSumC (fun n => C.ofR (polyMulLin a c n) * C.cpow z n) (M + 1)) L2 :=
      fun ε hε => by rcases hL2 ε hε with ⟨K, hK⟩; exact ⟨K, fun M hM => hK (M + 1) (by omega)⟩
    have hRHS : C.TendstoC (fun M => (1 + C.ofR c * z) * finSumC (fun n => C.ofR (a n) * C.cpow z n) M +
                                     C.ofR (a M) * C.cpow z M) ((1 + C.ofR c * z) * L1) := by
      intro ε hε
      have hB : 0 < C.cabs (1 + C.ofR c * z) + 1 := R.lt_of_le_of_lt (C.cabs_nonneg _) (by
        have := R.add_lt_add_left R.zero_lt_one (C.cabs (1 + C.ofR c * z)); rwa [R.add_zero] at this)
      rcases hL1 (ε / 2 / (C.cabs (1 + C.ofR c * z) + 1)) (R.div_pos (R.half_pos hε) hB) with ⟨N1, hN1⟩
      rcases hterm0 (ε / 2) (R.half_pos hε) with ⟨N2, hN2⟩
      refine ⟨Nat.max N1 N2, fun M hM => ?_⟩
      have hdiff : ((1 + C.ofR c * z) * finSumC (fun n => C.ofR (a n) * C.cpow z n) M + C.ofR (a M) * C.cpow z M) -
                   (1 + C.ofR c * z) * L1 =
                   (1 + C.ofR c * z) * (finSumC (fun n => C.ofR (a n) * C.cpow z n) M - L1) +
                   (C.ofR (a M) * C.cpow z M - 0) := by
        have hs0 : C.ofR (a M) * C.cpow z M - 0 = C.ofR (a M) * C.cpow z M := by
          rw [C.sub_eq_add_neg]; change _ + C.mk (-0) (-0) = _; rw [R.neg_zero]; exact C.add_zero _
        have hfac : (1 + C.ofR c * z) * (finSumC (fun n => C.ofR (a n) * C.cpow z n) M - L1) =
                    (1 + C.ofR c * z) * finSumC (fun n => C.ofR (a n) * C.cpow z n) M - (1 + C.ofR c * z) * L1 := by
          rw [C.sub_eq_add_neg, C.left_distrib, C.mul_neg]; rfl
        rw [hs0, hfac]; simp only [C.sub_eq_add_neg]
        rw [C.add_comm ((1 + C.ofR c * z) * finSumC (fun n => C.ofR (a n) * C.cpow z n) M) (C.ofR (a M) * C.cpow z M),
            C.add_assoc (C.ofR (a M) * C.cpow z M), C.add_comm (C.ofR (a M) * C.cpow z M)]
      rw [hdiff]
      have ht1 : C.cabs ((1 + C.ofR c * z) * (finSumC (fun n => C.ofR (a n) * C.cpow z n) M - L1)) < ε / 2 := by
        rw [C.cabs_mul]
        have h1 := R.mul_le_mul_of_nonneg_right (show C.cabs (1 + C.ofR c * z) ≤ C.cabs (1 + C.ofR c * z) + 1 by
          have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (C.cabs (1 + C.ofR c * z)); rwa [R.add_zero] at this) (C.cabs_nonneg (finSumC (fun n => C.ofR (a n) * C.cpow z n) M - L1))
        have h2 := R.mul_lt_mul_of_pos_left (hN1 M (Nat.le_trans (Nat.le_max_left _ _) hM)) hB
        have hne : C.cabs (1 + C.ofR c * z) + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hB; exact hB)
        rw [R.mul_comm (C.cabs (1 + C.ofR c * z) + 1) (ε / 2 / (C.cabs (1 + C.ofR c * z) + 1)), R.div_mul_cancel hne] at h2
        exact R.lt_of_le_of_lt h1 h2
      have ht2 := hN2 M (Nat.le_trans (Nat.le_max_right _ _) hM)
      have hsum := R.add_lt_add ht1 ht2; rw [R.half_add_half] at hsum
      exact R.lt_of_le_of_lt (C.cabs_add_le _ _) hsum
    have hfun : (fun M => finSumC (fun n => C.ofR (polyMulLin a c n) * C.cpow z n) (M + 1)) =
                (fun M => (1 + C.ofR c * z) * finSumC (fun n => C.ofR (a n) * C.cpow z n) M + C.ofR (a M) * C.cpow z M) :=
      funext hid
    rw [hfun] at hL2'
    exact C.tendstoC_unique hL2' hRHS
  -- Iterate hmulLin_eval d times using induction on j ≤ d!
  -- Each intermediate polyMulPow (aSkipLim d) (-inv16pow d) j is dominated by polyMulPow bLim (inv16pow d) j,
  -- whose power series converges globally!
  have hstep_conv : ∀ j : Nat, ∃ L : C,
      C.TendstoC (fun M => finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) M) L ∧
      L = C.cpow (1 + C.ofR (-inv16pow d) * z) j * (RSkipSeries d).eval z := by
    intro j
    induction j with
    | zero =>
      refine ⟨(RSkipSeries d).eval z, (RSkipSeries d).tendsto_eval z, by rw [C.cpow_zero, C.one_mul]⟩
    | succ j ih =>
      rcases ih with ⟨Lj, hLj, hLj_eq⟩
      -- The term a_j(M) z^M → 0 because finSumC (a_j(n) z^n) converges!
      have hterm0 : C.TendstoC (fun M => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M) 0 := by
        intro ε hε
        rcases hLj (ε / 2) (R.half_pos hε) with ⟨K, hK⟩
        refine ⟨K, fun M hM => ?_⟩
        have hdiff : C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M - 0 =
            (finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) (M + 1) - Lj) -
            (finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) M - Lj) := by
          rw [finSumC_succ]
          have hs0 : C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M - 0 =
                     C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M := by
            rw [C.sub_eq_add_neg]; change _ + C.mk (-0) (-0) = _; rw [R.neg_zero]; exact C.add_zero _
          rw [hs0]; simp only [C.sub_eq_add_neg]; rw [C.neg_add, C.neg_neg]
          let S := finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) M
          let T := C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M
          calc T = (S + -S) + (T + (-Lj + Lj)) := by rw [C.add_neg_cancel, C.neg_add_cancel, C.add_zero, C.zero_add]
            _ = (S + T + -Lj) + (-S + Lj) := by
                have swap4 : ∀ x1 x2 y1 y2 : C, (x1 + x2) + (y1 + y2) = (x1 + y1) + (x2 + y2) := fun x1 x2 y1 y2 => by
                  calc (x1 + x2) + (y1 + y2) = x1 + (x2 + (y1 + y2)) := C.add_assoc _ _ _
                    _ = x1 + ((y1 + x2) + y2) := by rw [← C.add_assoc x2 y1 y2, C.add_comm x2 y1]
                    _ = (x1 + y1) + (x2 + y2) := by rw [C.add_assoc y1 x2 y2, ← C.add_assoc x1 y1]
                rw [← C.add_assoc T (-Lj) Lj, swap4 S (-S) (T + -Lj) Lj, C.add_assoc S T (-Lj)]
        rw [hdiff]
        have htri := C.cabs_add_le
          (finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) (M + 1) - Lj)
          (-(finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) M - Lj))
        rw [C.cabs_neg] at htri
        have hsum := R.add_lt_add (hK (M + 1) (by omega)) (hK M hM)
        rw [R.half_add_half] at hsum
        exact R.lt_of_le_of_lt htri hsum
      -- Now show finSumC of polyMulPow ... (j + 1) converges to (1 + c z) * Lj!
      refine ⟨(1 + C.ofR (-inv16pow d) * z) * Lj, ?_, ?_⟩
      · intro ε hε
        have hB : 0 < C.cabs (1 + C.ofR (-inv16pow d) * z) + 1 := R.lt_of_le_of_lt (C.cabs_nonneg _) (by
          have := R.add_lt_add_left R.zero_lt_one (C.cabs (1 + C.ofR (-inv16pow d) * z)); rwa [R.add_zero] at this)
        rcases hLj (ε / 2 / (C.cabs (1 + C.ofR (-inv16pow d) * z) + 1)) (R.div_pos (R.half_pos hε) hB) with ⟨N1, hN1⟩
        rcases hterm0 (ε / 2) (R.half_pos hε) with ⟨N2, hN2⟩
        refine ⟨Nat.max N1 N2 + 1, fun M hM => ?_⟩
        cases M with
        | zero => omega
        | succ M =>
          -- Same identity hid as above
          have hid : finSumC (fun n => C.ofR (polyMulLin (polyMulPow (aSkipLim d) (-inv16pow d) j) (-inv16pow d) n) * C.cpow z n) (M + 1) =
              (1 + C.ofR (-inv16pow d) * z) * finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) M +
              C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M := by
            clear hM hN1 hN2 hterm0 hLj
            induction M with
            | zero => rw [finSumC_succ, finSumC_zero, finSumC_zero, C.zero_add, C.mul_zero, C.zero_add]; rfl
            | succ M ihM =>
              rw [finSumC_succ (fun n => C.ofR (polyMulLin (polyMulPow (aSkipLim d) (-inv16pow d) j) (-inv16pow d) n) * C.cpow z n) (M + 1), ihM,
                  finSumC_succ (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) M, C.left_distrib]
              unfold polyMulLin
              rw [C.ofR_add, C.ofR_mul, C.right_distrib (C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j (M + 1))), C.cpow_succ]
              have hre : (C.ofR (-inv16pow d) * C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M)) * (C.cpow z M * z) =
                         (C.ofR (-inv16pow d) * z) * (C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M) := by
                calc (C.ofR (-inv16pow d) * C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M)) * (C.cpow z M * z)
                    = C.ofR (-inv16pow d) * (C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * (C.cpow z M * z)) := C.mul_assoc _ _ _
                  _ = C.ofR (-inv16pow d) * (z * (C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M)) := by
                      rw [← C.mul_assoc (C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M)), C.mul_comm _ z]
                  _ = (C.ofR (-inv16pow d) * z) * (C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M) := (C.mul_assoc _ _ _).symm
              rw [hre]
              let A := (1 + C.ofR (-inv16pow d) * z) * finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) M
              let B := C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M
              let D := C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j (M + 1)) * (C.cpow z M * z)
              let E := (C.ofR (-inv16pow d) * z) * B
              calc A + B + (D + E) = A + (B + (E + D)) := by rw [C.add_comm D E, C.add_assoc A B (E + D)]
                _ = (A + (B + E)) + D := by rw [← C.add_assoc B E D, ← C.add_assoc A (B + E) D]
                _ = (A + (1 + C.ofR (-inv16pow d) * z) * B) + D := by rw [C.right_distrib 1 (C.ofR (-inv16pow d) * z) B, C.one_mul]
          change C.cabs (finSumC (fun n => C.ofR (polyMulLin (polyMulPow (aSkipLim d) (-inv16pow d) j) (-inv16pow d) n) * C.cpow z n) (M + 1) -
                         (1 + C.ofR (-inv16pow d) * z) * Lj) < ε
          rw [hid]
          have hdiff : ((1 + C.ofR (-inv16pow d) * z) * finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) M +
                        C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M) - (1 + C.ofR (-inv16pow d) * z) * Lj =
                       (1 + C.ofR (-inv16pow d) * z) * (finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) M - Lj) +
                       (C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M - 0) := by
            have hs0 : C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M - 0 =
                       C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M := by
              rw [C.sub_eq_add_neg]; change _ + C.mk (-0) (-0) = _; rw [R.neg_zero]; exact C.add_zero _
            have hfac : (1 + C.ofR (-inv16pow d) * z) * (finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) M - Lj) =
                        (1 + C.ofR (-inv16pow d) * z) * finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) M -
                        (1 + C.ofR (-inv16pow d) * z) * Lj := by
              rw [C.sub_eq_add_neg, C.left_distrib, C.mul_neg]; rfl
            rw [hs0, hfac]; simp only [C.sub_eq_add_neg]
            rw [C.add_comm ((1 + C.ofR (-inv16pow d) * z) * _), C.add_assoc (C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M),
                C.add_comm (C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j M) * C.cpow z M)]
          rw [hdiff]
          have ht1 : C.cabs ((1 + C.ofR (-inv16pow d) * z) * (finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) M - Lj)) < ε / 2 := by
            rw [C.cabs_mul]
            have h1 := R.mul_le_mul_of_nonneg_right (show C.cabs (1 + C.ofR (-inv16pow d) * z) ≤ C.cabs (1 + C.ofR (-inv16pow d) * z) + 1 by
              have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (C.cabs (1 + C.ofR (-inv16pow d) * z)); rwa [R.add_zero] at this) (C.cabs_nonneg (finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) j n) * C.cpow z n) M - Lj))
            have h2 := R.mul_lt_mul_of_pos_left (hN1 M (Nat.le_trans (Nat.le_max_left N1 N2) (Nat.le_of_succ_le_succ hM))) hB
            have hne : C.cabs (1 + C.ofR (-inv16pow d) * z) + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hB; exact hB)
            rw [R.mul_comm (C.cabs (1 + C.ofR (-inv16pow d) * z) + 1) (ε / 2 / (C.cabs (1 + C.ofR (-inv16pow d) * z) + 1)), R.div_mul_cancel hne] at h2
            exact R.lt_of_le_of_lt h1 h2
          have ht2 := hN2 M (Nat.le_trans (Nat.le_max_right N1 N2) (Nat.le_of_succ_le_succ hM))
          have hsum := R.add_lt_add ht1 ht2; rw [R.half_add_half] at hsum
          exact R.lt_of_le_of_lt (C.cabs_add_le _ _) hsum
      · rw [hLj_eq, ← C.mul_assoc, C.cpow_succ, C.mul_comm (1 + C.ofR (-inv16pow d) * z)]
  rcases hstep_conv d with ⟨Ld, hLd, hLd_eq⟩
  have hP := PSeries.tendsto_eval z
  have hfun : (fun M => finSumC (fun n => PSeries.coeff n * C.cpow z n) M) =
              (fun M => finSumC (fun n => C.ofR (polyMulPow (aSkipLim d) (-inv16pow d) d n) * C.cpow z n) M) := funext fun M => by
    change finSumC (fun n => C.ofR (aLim n) * C.cpow z n) M = _
    rw [hcoef]
  rw [hfun] at hP
  rw [C.tendstoC_unique hP hLd, hLd_eq]

-- Non-vanishing of RSkipSeries d at z = 16^d (for d ≥ 1)!
theorem RSkipSeries_nonzero_at_16pow (d : Nat) (hd : 1 ≤ d) :
    (RSkipSeries d).eval (C.ofNat (16 ^ d)) ≠ 0 := by
  let z0 : C := C.ofNat (16 ^ d)
  let r0 : R := R.ofNat (16 ^ d)
  have hr0 : 0 ≤ r0 := R.ofNat_nonneg (16 ^ d)
  -- For every N ≥ d, let R_N = finSumC (aN_skip d N n * z0^n) (degN N + 1).
  -- Step 1: R_N → (RSkipSeries d).eval z0 as N → ∞!
  have hRN_tend : C.TendstoC (fun N => finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) (degN N + 1))
                             ((RSkipSeries d).eval z0) := by
    intro ε hε
    -- Tail of dominating series sum_{n ≥ M} bLim n * r0^n < ε / 2
    have hbcau : R.IsCauchyR (fun M => finSumR (fun n => bLim n * R.rpow r0 n) M) :=
      R.monotone_bounded_cauchy _ (rexp (r0 / R.ofNat 7))
        (finSumR_mono (fun n => R.mul_nonneg (bLim_nonneg n) (R.rpow_nonneg hr0 n)))
        (fun M => bLim_finSum_le_rexp M r0 hr0)
    rcases hbcau (ε / 2 / 2) (R.half_pos (R.half_pos hε)) with ⟨M1, hM1⟩
    rcases (RSkipSeries d).tendsto_eval z0 (ε / 2 / 2) (R.half_pos (R.half_pos hε)) with ⟨M2, hM2⟩
    let M := Nat.max M1 M2
    -- For each n < M, aN_skip d N n → aSkipLim d n, so the finite sum of M terms converges!
    have hfin_tend : C.TendstoC (fun N => finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) M)
                                (finSumC (fun n => C.ofR (aSkipLim d n) * C.cpow z0 n) M) := by
      clear hM1 hM2
      suffices ∀ L, C.TendstoC (fun N => finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) L)
                               (finSumC (fun n => C.ofR (aSkipLim d n) * C.cpow z0 n) L) from this M
      intro L
      induction L with
      | zero => exact fun η hη => ⟨0, fun _ _ => by dsimp only; rw [finSumC_zero, finSumC_zero, C.sub_self, C.cabs_zero]; exact hη⟩
      | succ K ihK =>
        intro η hη
        rcases ihK (η / 2) (R.half_pos hη) with ⟨N1, hN1⟩
        have hB : 0 < C.cabs (C.cpow z0 K) + 1 := R.lt_of_le_of_lt (C.cabs_nonneg _) (by
          have := R.add_lt_add_left R.zero_lt_one (C.cabs (C.cpow z0 K)); rwa [R.add_zero] at this)
        rcases R.tendsto_rlim _ (aN_skip_cauchy d K) (η / 2 / (C.cabs (C.cpow z0 K) + 1)) (R.div_pos (R.half_pos hη) hB) with ⟨N2, hN2⟩
        refine ⟨Nat.max N1 N2, fun N hN => ?_⟩
        dsimp only; rw [finSumC_succ, finSumC_succ]
        have hsplit : (finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) K + C.ofR (aN_skip d N K) * C.cpow z0 K) -
                      (finSumC (fun n => C.ofR (aSkipLim d n) * C.cpow z0 n) K + C.ofR (aSkipLim d K) * C.cpow z0 K) =
                      (finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) K -
                       finSumC (fun n => C.ofR (aSkipLim d n) * C.cpow z0 n) K) +
                      C.ofR (aN_skip d N K - aSkipLim d K) * C.cpow z0 K := by
          have hsub : C.ofR (aN_skip d N K - aSkipLim d K) * C.cpow z0 K =
                      C.ofR (aN_skip d N K) * C.cpow z0 K - C.ofR (aSkipLim d K) * C.cpow z0 K := by
            rw [R.sub_eq_add_neg, C.ofR_add, C.ofR_neg, C.right_distrib, C.neg_mul]; rfl
          rw [hsub]; simp only [C.sub_eq_add_neg]; rw [C.neg_add]
          let a1 := finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) K
          let b1 := C.ofR (aN_skip d N K) * C.cpow z0 K
          let a2 := finSumC (fun n => C.ofR (aSkipLim d n) * C.cpow z0 n) K
          let b2 := C.ofR (aSkipLim d K) * C.cpow z0 K
          calc (a1 + b1) + (-a2 + -b2) = a1 + (b1 + (-a2 + -b2)) := C.add_assoc _ _ _
            _ = a1 + ((-a2 + b1) + -b2) := by rw [← C.add_assoc b1 (-a2) (-b2), C.add_comm b1 (-a2)]
            _ = (a1 + -a2) + (b1 + -b2) := by rw [C.add_assoc (-a2) b1 (-b2), ← C.add_assoc a1 (-a2)]
        rw [hsplit]
        have ht1 := hN1 N (Nat.le_trans (Nat.le_max_left _ _) hN)
        have ht2 : C.cabs (C.ofR (aN_skip d N K - aSkipLim d K) * C.cpow z0 K) < η / 2 := by
          rw [C.cabs_mul, C.cabs_ofR]
          have h1 := R.mul_le_mul_of_nonneg_left (show C.cabs (C.cpow z0 K) ≤ C.cabs (C.cpow z0 K) + 1 by
            have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (C.cabs (C.cpow z0 K)); rwa [R.add_zero] at this) (R.abs_nonneg (aN_skip d N K - aSkipLim d K))
          have h2 := R.mul_lt_mul_of_pos_right (hN2 N (Nat.le_trans (Nat.le_max_right _ _) hN)) hB
          have hne : C.cabs (C.cpow z0 K) + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at hB; exact hB)
          rw [R.div_mul_cancel hne] at h2
          exact R.lt_of_le_of_lt h1 h2
        have hsum := R.add_lt_add ht1 ht2; rw [R.half_add_half] at hsum
        exact R.lt_of_le_of_lt (C.cabs_add_le _ _) hsum
    rcases hfin_tend (ε / 2) (R.half_pos hε) with ⟨N3, hN3⟩
    refine ⟨Nat.max N3 M, fun N hN => ?_⟩
    have hdeg : M ≤ degN N + 1 := by
      have hge : ∀ k, k ≤ degN k := fun k => by
        induction k with
        | zero => exact Nat.le_refl 0
        | succ k ihk => unfold degN; omega
      have hNM : M ≤ N := Nat.le_trans (Nat.le_max_right _ _) hN
      have := hge N; omega
    have htri1 := C.cabs_sub_le
      (finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) (degN N + 1))
      (finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) M)
      ((RSkipSeries d).eval z0)
    have htri2 := C.cabs_sub_le
      (finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) M)
      (finSumC (fun n => C.ofR (aSkipLim d n) * C.cpow z0 n) M)
      ((RSkipSeries d).eval z0)
    have htail : C.cabs (finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) (degN N + 1) -
                         finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) M) < ε / 2 / 2 := by
      have h1 := finSumC_diff_le (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) (degN N + 1) M hdeg
      have hdom : ∀ k, C.cabs (C.ofR (aN_skip d N k) * C.cpow z0 k) ≤ bLim k * R.rpow r0 k := fun k => by
        rw [C.cabs_mul, C.cabs_ofR, C.cabs_cpow]
        have hz0 : C.cabs z0 = r0 := by unfold z0 C.ofNat; rw [C.cabs_ofR, R.abs_of_nonneg hr0]
        rw [hz0]
        exact R.mul_le_mul_of_nonneg_right (R.le_trans (aN_skip_dom d N k) (bN_le_bLim N k)) (R.rpow_nonneg hr0 k)
      have h2 := finSumR_diff_le hdom (degN N + 1) M hdeg
      have h3 : finSumR (fun k => bLim k * R.rpow r0 k) (degN N + 1) - finSumR (fun k => bLim k * R.rpow r0 k) M ≤
                R.abs (finSumR (fun k => bLim k * R.rpow r0 k) (degN N + 1) - finSumR (fun k => bLim k * R.rpow r0 k) M) := R.le_abs_self _
      have hM1le : M1 ≤ M := Nat.le_max_left _ _
      exact R.lt_of_le_of_lt (R.le_trans h1 (R.le_trans h2 h3)) (hM1 (degN N + 1) M (Nat.le_trans hM1le hdeg) hM1le)
    have hmid := hN3 N (Nat.le_trans (Nat.le_max_left _ _) hN)
    have hend : C.cabs (finSumC (fun n => C.ofR (aSkipLim d n) * C.cpow z0 n) M - (RSkipSeries d).eval z0) < ε / 2 / 2 :=
      hM2 M (Nat.le_max_right _ _)
    have hsum1 := R.add_lt_add htail hend; rw [R.half_add_half] at hsum1
    have hsum2 := R.add_lt_add hmid hsum1; rw [R.half_add_half] at hsum2
    have htot := R.le_trans htri1 (R.add_le_add_left htri2 _)
    have hre : C.cabs (finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) (degN N + 1) -
                       finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) M) +
               (C.cabs (finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) M -
                        finSumC (fun n => C.ofR (aSkipLim d n) * C.cpow z0 n) M) +
                C.cabs (finSumC (fun n => C.ofR (aSkipLim d n) * C.cpow z0 n) M - (RSkipSeries d).eval z0)) =
               C.cabs (finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) M -
                       finSumC (fun n => C.ofR (aSkipLim d n) * C.cpow z0 n) M) +
               (C.cabs (finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) (degN N + 1) -
                        finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) M) +
                C.cabs (finSumC (fun n => C.ofR (aSkipLim d n) * C.cpow z0 n) M - (RSkipSeries d).eval z0)) := by
      rw [← R.add_assoc, R.add_comm (C.cabs (finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) (degN N + 1) - _)), R.add_assoc]
    rw [hre] at htot
    exact R.lt_of_le_of_lt htot hsum2
  -- Step 2: Uniform positive lower bound on |R_N| for ALL N!
  -- Specifically: |R_N| ≥ rexp (-(2 * (R.ofNat d + 1))) > 0 for all N!
  have h1mu : ∀ u : R, 0 ≤ u → u ≤ R.inv 2 → rexp (-(2 * u)) ≤ 1 - u := by
    intro u hu0 hu2
    have h2u : 0 ≤ 2 * u := R.mul_nonneg (R.ofNat_nonneg 2) hu0
    have hge := rexp_ge_one_add h2u
    -- (1 - u) * rexp(2u) ≥ (1 - u) * (1 + 2u) = 1 + u * (1 - 2u) ≥ 1
    have h1mu_nn : 0 ≤ 1 - u := by
      have hle1 : u ≤ 1 := R.le_trans hu2 (by
        have h2pos : (0 : R) < 2 := R.ofNat_pos (show 0 < 2 by decide)
        have h1 := R.inv_le_inv R.zero_lt_one (R.ofNat_le_ofNat (show 1 ≤ 2 by decide))
        have hi1 : R.inv 1 = 1 := by
          have h := R.mul_inv_cancel (show (1 : R) ≠ 0 from fun h0 => R.lt_irrefl 0 (by have hz := R.zero_lt_one; rw [h0] at hz; exact hz))
          rwa [R.one_mul] at h
        rwa [hi1] at h1)
      have := R.add_le_add_right hle1 (-u); rwa [R.add_neg_cancel] at this
    have h1m2u : 0 ≤ 1 - 2 * u := by
      have h2pos : (0 : R) < 2 := R.ofNat_pos (show 0 < 2 by decide)
      have h2ne : (2 : R) ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at h2pos; exact h2pos)
      have hmul : 2 * u ≤ 2 * R.inv 2 := R.mul_le_mul_of_nonneg_left hu2 (R.ofNat_nonneg 2)
      rw [R.mul_inv_cancel h2ne] at hmul
      have := R.add_le_add_right hmul (-(2 * u)); rwa [R.add_neg_cancel] at this
    have hprod1 : 1 ≤ (1 - u) * (1 + 2 * u) := by
      have hid : (1 - u) * (1 + 2 * u) = 1 + u * (1 - 2 * u) := by
        simp only [R.sub_eq_add_neg]
        rw [R.right_distrib, R.left_distrib 1, R.left_distrib (-u), R.left_distrib u,
            R.one_mul, R.one_mul, R.mul_one, R.neg_mul, R.mul_neg, R.mul_one]
        have h2u_eq : 2 * u = u + u := by
          have h11 : (2 : R) = 1 + 1 := by change R.ofNat (1 + 1) = 1 + 1; rw [R.ofNat_add]; rfl
          rw [h11, R.right_distrib, R.one_mul]
        calc (1 + 2 * u) + (-u + -(u * (2 * u)))
            = (1 + (u + u)) + (-u + -(u * (2 * u))) := by rw [h2u_eq]
          _ = (1 + u) + ((u + -u) + -(u * (2 * u))) := by rw [← R.add_assoc 1 u u, R.add_assoc (1 + u) u, ← R.add_assoc u (-u)]
          _ = 1 + (u + -(u * (2 * u))) := by rw [R.add_neg_cancel, R.zero_add, R.add_assoc 1 u]
      rw [hid]
      have := R.add_le_add_left (R.mul_nonneg hu0 h1m2u) 1; rwa [R.add_zero] at this
    have hprod2 : 1 ≤ (1 - u) * rexp (2 * u) :=
      R.le_trans hprod1 (R.mul_le_mul_of_nonneg_left hge h1mu_nn)
    have hmul := R.mul_le_mul_of_nonneg_right hprod2 (R.le_of_lt (rexp_pos (-(2 * u))))
    rw [R.one_mul, R.mul_assoc, ← rexp_add, R.add_neg_cancel, rexp_zero, R.mul_one] at hmul
    exact hmul
  have hlb_step : ∀ N : Nat,
      rexp (-(2 * finSumR (fun k => if k + 1 ≤ d then 0 else R.ofNat (k + 1) * (r0 * inv16pow (k + 1))) N)) ≤
      C.cabs (finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) (degN N + 1)) := by
    intro N
    induction N with
    | zero =>
      change rexp (-(2 * finSumR _ 0)) ≤ C.cabs (finSumC (fun n => C.ofR (polyOne n) * C.cpow z0 n) 1)
      rw [finSumR_zero, R.mul_zero, R.neg_zero, rexp_zero, finSumC_succ, finSumC_zero, C.zero_add,
          C.cpow_zero, C.mul_one]
      change 1 ≤ C.cabs 1; rw [C.cabs_one]
      exact R.le_refl 1
    | succ N ihN =>
      by_cases hNd : N + 1 = d
      · have hskip_eq : aN_skip d (N + 1) = aN_skip d N := by
          change (if N + 1 = d then aN_skip d N else _) = aN_skip d N
          exact ite_eq_left_iff.mpr fun hne => absurd hNd hne
        rw [hskip_eq]
        have hzero : ∀ K, degN N + 1 ≤ K →
            finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) K =
            finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) (degN N + 1) := fun K hK => by
          induction K with
          | zero => omega
          | succ k ihk =>
            by_cases hk : degN N + 1 ≤ k
            · rw [finSumC_succ, aN_skip_zero_beyond d N k (by omega)]
              have h0 : C.ofR 0 = 0 := rfl
              rw [h0, C.zero_mul, C.add_zero, ihk hk]
            · have heq : k + 1 = degN N + 1 := by omega
              rw [heq]
        have hdeg_le : degN N + 1 ≤ degN (N + 1) + 1 := by change degN N + 1 ≤ degN N + (N + 1) + 1; omega
        rw [hzero (degN (N + 1) + 1) hdeg_le]
        rw [finSumR_succ, ite_eq_left_iff.mpr fun hne => absurd (Nat.le_of_eq hNd) hne, R.add_zero]
        exact ihN
      · have hskip_eq : aN_skip d (N + 1) = polyMulPow (aN_skip d N) (-inv16pow (N + 1)) (N + 1) := by
          change (if N + 1 = d then aN_skip d N else _) = _
          exact ite_eq_right_iff.mpr fun h1 => absurd h1 hNd
        rw [hskip_eq]
        have hfact := polyMulPow_evalC (aN_skip d N) (-inv16pow (N + 1)) z0 (degN N) (N + 1) (aN_skip_zero_beyond d N)
        change finSumC (fun n => C.ofR (polyMulPow (aN_skip d N) (-inv16pow (N + 1)) (N + 1) n) * C.cpow z0 n) (degN (N + 1) + 1) = _ at hfact
        rw [hfact, C.cabs_mul, C.cabs_cpow]
        -- Compute C.cabs (1 + C.ofR (-inv16pow (N + 1)) * z0)
        have hval : 1 + C.ofR (-inv16pow (N + 1)) * z0 = C.ofR (1 - r0 * inv16pow (N + 1)) := by
          change C.ofR 1 + C.ofR (-inv16pow (N + 1)) * C.ofR r0 = C.ofR (1 - r0 * inv16pow (N + 1))
          rw [← C.ofR_mul, ← C.ofR_add]; congr 1
          simp only [R.sub_eq_add_neg]; rw [R.neg_mul, R.mul_comm r0]
        rw [hval, C.cabs_ofR]
        by_cases hlt : N + 1 < d
        · -- Case N + 1 < d: r0 * inv16pow (N + 1) = 16^{d - (N+1)} ≥ 16 ≥ 2, so |1 - 16^{d-(N+1)}| ≥ 1!
          have hge2 : (2 : R) ≤ r0 * inv16pow (N + 1) := by
            have hpow_eq : 16 ^ d = 16 ^ (d - (N + 1)) * 16 ^ (N + 1) := by
              rw [← Nat.pow_add]; congr 1; omega
            have h16_ge : 2 ≤ 16 ^ (d - (N + 1)) := by
              have hpos : 1 ≤ d - (N + 1) := by omega
              have h16_1 : 16 ^ 1 ≤ 16 ^ (d - (N + 1)) := Nat.pow_le_pow_right (show 0 < 16 by decide) hpos
              omega
            have hcancel : r0 * inv16pow (N + 1) = R.ofNat (16 ^ (d - (N + 1))) := by
              unfold r0 inv16pow
              rw [hpow_eq, R.ofNat_mul, R.mul_assoc]
              have hne : R.ofNat (16 ^ (N + 1)) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (Nat.pow_pos (a := 16) (n := N + 1) (show 0 < 16 by decide)); rw [h0] at hp; exact hp)
              rw [R.mul_inv_cancel hne, R.mul_one]
            rw [hcancel]; exact R.ofNat_le_ofNat h16_ge
          have habs_ge1 : 1 ≤ R.abs (1 - r0 * inv16pow (N + 1)) := by
            have h1 : 1 ≤ r0 * inv16pow (N + 1) - 1 := by
              have h2 : (2 : R) = 1 + 1 := by change R.ofNat (1 + 1) = 1 + 1; rw [R.ofNat_add]; rfl
              rw [h2] at hge2
              have := R.add_le_add_right hge2 (-1); rwa [R.add_assoc, R.add_neg_cancel, R.add_zero] at this
            rw [R.abs_sub_comm, R.abs_of_nonneg (R.le_trans (R.le_of_lt R.zero_lt_one) h1)]
            exact h1
          have hpow_ge1 : 1 ≤ R.rpow (R.abs (1 - r0 * inv16pow (N + 1))) (N + 1) := by
            have h1p : R.rpow 1 (N + 1) = 1 := by
              clear hval hfact hge2 habs_ge1 ihN
              induction (N + 1) with
              | zero => rfl
              | succ k ihk => rw [R.rpow_succ, ihk, R.mul_one]
            conv => lhs; rw [← h1p]
            exact R.rpow_le_rpow (R.le_of_lt R.zero_lt_one) habs_ge1 (N + 1)
          rw [finSumR_succ, ite_eq_left_iff.mpr fun hne => absurd (Nat.le_of_lt hlt) hne, R.add_zero]
          have hmul := R.mul_le_mul_of_nonneg_right hpow_ge1 (C.cabs_nonneg (finSumC (fun n => C.ofR (aN_skip d N n) * C.cpow z0 n) (degN N + 1)))
          rw [R.one_mul] at hmul
          exact R.le_trans ihN hmul
        · -- Case N + 1 > d: u = r0 / 16^{N+1} = 1 / 16^{N+1-d} ≤ 1/16 ≤ 1/2!
          have hgt : d < N + 1 := by omega
          let u := r0 * inv16pow (N + 1)
          have hu_eq : u = inv16pow (N + 1 - d) := by
            unfold u r0 inv16pow
            have hpow_eq : 16 ^ (N + 1) = 16 ^ d * 16 ^ (N + 1 - d) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [hpow_eq, R.ofNat_mul]
            have hne1 : R.ofNat (16 ^ d) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (Nat.pow_pos (a := 16) (n := d) (show 0 < 16 by decide)); rw [h0] at hp; exact hp)
            have hne2 : R.ofNat (16 ^ (N + 1 - d)) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (Nat.pow_pos (a := 16) (n := N + 1 - d) (show 0 < 16 by decide)); rw [h0] at hp; exact hp)
            have hne12 : R.ofNat (16 ^ d) * R.ofNat (16 ^ (N + 1 - d)) ≠ 0 := fun h0 => R.lt_irrefl 0 (by
              have hp := R.mul_pos (R.ofNat_pos (Nat.pow_pos (a := 16) (n := d) (show 0 < 16 by decide))) (R.ofNat_pos (Nat.pow_pos (a := 16) (n := N + 1 - d) (show 0 < 16 by decide))); rw [h0] at hp; exact hp)
            have hm : (R.ofNat (16 ^ d) * R.ofNat (16 ^ (N + 1 - d))) * (R.ofNat (16 ^ d) * R.inv (R.ofNat (16 ^ d) * R.ofNat (16 ^ (N + 1 - d)))) =
                      (R.ofNat (16 ^ d) * R.ofNat (16 ^ (N + 1 - d))) * R.inv (R.ofNat (16 ^ (N + 1 - d))) := by
              rw [R.mul_comm (R.ofNat (16 ^ d)) (R.inv _), ← R.mul_assoc, R.mul_inv_cancel hne12, R.one_mul,
                  R.mul_assoc, R.mul_inv_cancel hne2, R.mul_one]
            calc R.ofNat (16 ^ d) * R.inv (R.ofNat (16 ^ d) * R.ofNat (16 ^ (N + 1 - d)))
                = R.inv (R.ofNat (16 ^ d) * R.ofNat (16 ^ (N + 1 - d))) *
                  ((R.ofNat (16 ^ d) * R.ofNat (16 ^ (N + 1 - d))) * (R.ofNat (16 ^ d) * R.inv (R.ofNat (16 ^ d) * R.ofNat (16 ^ (N + 1 - d))))) :=
                  (R.inv_mul_cancel_left hne12 _).symm
              _ = R.inv (R.ofNat (16 ^ d) * R.ofNat (16 ^ (N + 1 - d))) *
                  ((R.ofNat (16 ^ d) * R.ofNat (16 ^ (N + 1 - d))) * R.inv (R.ofNat (16 ^ (N + 1 - d)))) := by rw [hm]
              _ = R.inv (R.ofNat (16 ^ (N + 1 - d))) := R.inv_mul_cancel_left hne12 _
          have hu0 : 0 ≤ u := R.mul_nonneg hr0 (R.le_of_lt (inv16pow_pos (N + 1)))
          have hu2 : u ≤ R.inv 2 := by
            rw [hu_eq]; unfold inv16pow
            have h2le : 2 ≤ 16 ^ (N + 1 - d) := by
              have h16_1 : 16 ^ 1 ≤ 16 ^ (N + 1 - d) := Nat.pow_le_pow_right (show 0 < 16 by decide) (by omega)
              omega
            exact R.inv_le_inv (R.ofNat_pos (show 0 < 2 by decide)) (R.ofNat_le_ofNat h2le)
          have h1u : rexp (-(2 * u)) ≤ R.abs (1 - u) :=
            R.le_trans (h1mu u hu0 hu2) (R.le_abs_self (1 - u))
          have hpow_le : rexp (-(2 * (R.ofNat (N + 1) * u))) ≤ R.rpow (R.abs (1 - u)) (N + 1) := by
            have h1 := R.rpow_le_rpow (R.le_of_lt (rexp_pos _)) h1u (N + 1)
            have hrexp_pow : ∀ x : R, ∀ m : Nat, R.rpow (rexp x) m = rexp (R.ofNat m * x) := fun x m => by
              induction m with
              | zero => rw [R.rpow_zero, R.ofNat_zero, R.zero_mul, rexp_zero]
              | succ m ihm => rw [R.rpow_succ, ihm, ← rexp_add, R.ofNat_add, R.ofNat_one, R.right_distrib, R.one_mul]
            rw [hrexp_pow] at h1
            have harg : R.ofNat (N + 1) * (-(2 * u)) = -(2 * (R.ofNat (N + 1) * u)) := by
              rw [R.mul_neg, ← R.mul_assoc, R.mul_comm (R.ofNat (N + 1)) 2, R.mul_assoc]
            rwa [harg] at h1
          rw [finSumR_succ, ite_eq_right_iff.mpr fun hle => by omega]
          have hcomb := R.le_trans
            (R.mul_le_mul_of_nonneg_left ihN (R.le_of_lt (rexp_pos _)))
            (R.mul_le_mul_of_nonneg_right hpow_le (C.cabs_nonneg _))
          rw [← rexp_add] at hcomb
          have harg2 : -(2 * (R.ofNat (N + 1) * u)) +
              -(2 * finSumR (fun k => if k + 1 ≤ d then 0 else R.ofNat (k + 1) * (r0 * inv16pow (k + 1))) N) =
              -(2 * (finSumR (fun k => if k + 1 ≤ d then 0 else R.ofNat (k + 1) * (r0 * inv16pow (k + 1))) N +
                     R.ofNat (N + 1) * (r0 * inv16pow (N + 1)))) := by
            rw [← R.neg_add, ← R.left_distrib, R.add_comm]
          rwa [harg2] at hcomb
  -- Step 3: Uniform upper bound on the exponent sum: for ALL N,
  -- sum_{k+1 > d} (k+1) * 16^d / 16^{k+1} = sum_{j=1}^{N-d} (d + j) / 16^j ≤ d + 1!
  have hexp_ub : ∀ N : Nat,
      finSumR (fun k => if k + 1 ≤ d then 0 else R.ofNat (k + 1) * (r0 * inv16pow (k + 1))) N ≤
      R.ofNat (d + 1) := by
    intro N
    have hterm : ∀ k, (if k + 1 ≤ d then (0 : R) else R.ofNat (k + 1) * (r0 * inv16pow (k + 1))) ≤
                      R.ofNat (d + 1) * R.rpow (R.inv 2) (k + 1 - d) := by
      intro k
      split
      · exact R.mul_nonneg (R.ofNat_nonneg (d + 1)) (R.rpow_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 2 by decide)))) _)
      · next hgt =>
        let j := k + 1 - d
        have hj : 1 ≤ j := by omega
        -- (k + 1) = d + j ≤ (d + 1) * 2^j, and r0 * inv16pow(k+1) = 1 / 16^j ≤ 1 / (2^j * 2^j)
        have hu_eq : r0 * inv16pow (k + 1) = inv16pow j := by
          unfold r0 inv16pow
          have hpow_eq : 16 ^ (k + 1) = 16 ^ d * 16 ^ j := by rw [← Nat.pow_add]; congr 1; omega
          rw [hpow_eq, R.ofNat_mul]
          have hne2 : R.ofNat (16 ^ j) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (Nat.pow_pos (a := 16) (n := j) (show 0 < 16 by decide)); rw [h0] at hp; exact hp)
          have hne12 : R.ofNat (16 ^ d) * R.ofNat (16 ^ j) ≠ 0 := fun h0 => R.lt_irrefl 0 (by
            have hp := R.mul_pos (R.ofNat_pos (Nat.pow_pos (a := 16) (n := d) (show 0 < 16 by decide))) (R.ofNat_pos (Nat.pow_pos (a := 16) (n := j) (show 0 < 16 by decide))); rw [h0] at hp; exact hp)
          have hm : (R.ofNat (16 ^ d) * R.ofNat (16 ^ j)) * (R.ofNat (16 ^ d) * R.inv (R.ofNat (16 ^ d) * R.ofNat (16 ^ j))) =
                    (R.ofNat (16 ^ d) * R.ofNat (16 ^ j)) * R.inv (R.ofNat (16 ^ j)) := by
            rw [R.mul_comm (R.ofNat (16 ^ d)) (R.inv _), ← R.mul_assoc, R.mul_inv_cancel hne12, R.one_mul,
                R.mul_assoc, R.mul_inv_cancel hne2, R.mul_one]
          calc R.ofNat (16 ^ d) * R.inv (R.ofNat (16 ^ d) * R.ofNat (16 ^ j))
              = R.inv (R.ofNat (16 ^ d) * R.ofNat (16 ^ j)) *
                ((R.ofNat (16 ^ d) * R.ofNat (16 ^ j)) * (R.ofNat (16 ^ d) * R.inv (R.ofNat (16 ^ d) * R.ofNat (16 ^ j)))) :=
                (R.inv_mul_cancel_left hne12 _).symm
            _ = R.inv (R.ofNat (16 ^ d) * R.ofNat (16 ^ j)) *
                ((R.ofNat (16 ^ d) * R.ofNat (16 ^ j)) * R.inv (R.ofNat (16 ^ j))) := by rw [hm]
            _ = R.inv (R.ofNat (16 ^ j)) := R.inv_mul_cancel_left hne12 _
        rw [hu_eq]
        -- Need: (d + j) / 16^j ≤ (d + 1) / 2^j  ⇔  (d + j) * 2^j ≤ (d + 1) * 16^j
        -- Since j ≤ 2^j and 2^j * 2^j ≤ 16^j: (d + j) ≤ (d + 1) * 2^j and 2^j * 2^j = 4^j ≤ 16^j!
        have hnat : (k + 1) * 2 ^ j ≤ (d + 1) * 16 ^ j := by
          have hj2 : j ≤ 2 ^ j := Nat.le_of_succ_le (nat_le_two_pow j)
          have hk_le : k + 1 ≤ (d + 1) * 2 ^ j := by
            have h1 : k + 1 = d + j := by omega
            have h2 : 1 ≤ 2 ^ j := Nat.pow_pos (show 0 < 2 by decide)
            have h3 : d ≤ d * 2 ^ j := Nat.le_mul_of_pos_right d h2
            rw [h1, Nat.add_mul, Nat.one_mul]; omega
          have h4_16 : 2 ^ j * 2 ^ j ≤ 16 ^ j := by
            rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (show 2 * 2 ≤ 16 by decide) j
          calc (k + 1) * 2 ^ j ≤ (d + 1) * 2 ^ j * 2 ^ j := Nat.mul_le_mul_right _ hk_le
            _ = (d + 1) * (2 ^ j * 2 ^ j) := Nat.mul_assoc _ _ _
            _ ≤ (d + 1) * 16 ^ j := Nat.mul_le_mul_left _ h4_16
        have hinv2j : R.rpow (R.inv 2) j = R.inv (R.ofNat (2 ^ j)) := by
          have hne : R.ofNat (2 ^ j) ≠ 0 := fun h0 => R.lt_irrefl 0 (by have hp := R.ofNat_pos (Nat.pow_pos (a := 2) (n := j) (show 0 < 2 by decide)); rw [h0] at hp; exact hp)
          have hprod : R.ofNat (2 ^ j) * R.rpow (R.inv 2) j = 1 := by
            rw [← R.rpow_ofNat, ← R.rpow_mul]
            have h2inv : R.ofNat 2 * R.inv 2 = 1 := R.ofNat_inv_mul 2 (show 0 < 2 by decide)
            rw [h2inv]
            have hone : ∀ L, R.rpow 1 L = 1 := fun L => by
              induction L with
              | zero => rfl
              | succ m ihm => rw [R.rpow_succ, ihm, R.mul_one]
            exact hone j
          calc R.rpow (R.inv 2) j = R.inv (R.ofNat (2 ^ j)) * (R.ofNat (2 ^ j) * R.rpow (R.inv 2) j) := (R.inv_mul_cancel_left hne _).symm
            _ = R.inv (R.ofNat (2 ^ j)) := by rw [hprod, R.mul_one]
        rw [hinv2j]; unfold inv16pow
        have hleR : R.ofNat (k + 1) * R.ofNat (2 ^ j) ≤ R.ofNat (d + 1) * R.ofNat (16 ^ j) := by
          rw [← R.ofNat_mul, ← R.ofNat_mul]; exact R.ofNat_le_ofNat hnat
        have h16pos : (0 : R) < R.ofNat (16 ^ j) := R.ofNat_pos (Nat.pow_pos (show 0 < 16 by decide))
        have h2jpos : (0 : R) < R.ofNat (2 ^ j) := R.ofNat_pos (Nat.pow_pos (show 0 < 2 by decide))
        have h16ne : R.ofNat (16 ^ j) ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at h16pos; exact h16pos)
        have h2jne : R.ofNat (2 ^ j) ≠ 0 := fun h0 => R.lt_irrefl 0 (by rw [h0] at h2jpos; exact h2jpos)
        have h1 := R.mul_le_mul_of_nonneg_right hleR (R.le_of_lt (R.inv_pos h16pos))
        rw [R.mul_assoc (R.ofNat (d + 1)), R.mul_inv_cancel h16ne, R.mul_one] at h1
        have h2 := R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos h2jpos))
        have hl : R.ofNat (k + 1) * R.ofNat (2 ^ j) * R.inv (R.ofNat (16 ^ j)) * R.inv (R.ofNat (2 ^ j)) =
                  R.ofNat (k + 1) * R.inv (R.ofNat (16 ^ j)) := by
          let a := R.ofNat (k + 1); let b := R.ofNat (2 ^ j); let c := R.inv (R.ofNat (16 ^ j))
          calc a * b * c * R.inv b = a * (b * R.inv b * c) := by
                rw [R.mul_assoc a b c, R.mul_assoc a (b * c) (R.inv b), R.mul_assoc b c (R.inv b),
                    R.mul_comm c (R.inv b), ← R.mul_assoc b (R.inv b) c]
            _ = a * c := by rw [R.mul_inv_cancel h2jne, R.one_mul]
        rwa [hl] at h2
    -- Wait: for k + 1 ≤ d, the term is 0! So the sum is only over k ≥ d, where j = k + 1 - d ≥ 1!
    -- And sum_{j=1}^{M} (1/2)^j ≤ 1!
    have hsum_le : finSumR (fun k => if k + 1 ≤ d then (0 : R) else R.ofNat (k + 1) * (r0 * inv16pow (k + 1))) N ≤
                   R.ofNat (d + 1) * finSumR (fun k => if k + 1 ≤ d then 0 else R.rpow (R.inv 2) (k + 1 - d)) N := by
      rw [← finSumR_mul_left]
      apply finSumR_le_finSumR; intro k
      split
      · rw [R.mul_zero]; exact R.le_refl 0
      · next hgt =>
        have ht := hterm k
        rw [ite_eq_right_iff.mpr (fun hle => absurd hle hgt)] at ht
        exact ht
    apply R.le_trans hsum_le
    have hgeom1 : finSumR (fun k => if k + 1 ≤ d then (0 : R) else R.rpow (R.inv 2) (k + 1 - d)) N ≤ 1 := by
      -- For N ≤ d it's 0 ≤ 1; for N = d + L it's sum_{j=0}^{L-1} (1/2)^{j+1} = 1 - (1/2)^L ≤ 1!
      by_cases hNd : N ≤ d
      · have h0 : ∀ M, M ≤ d → finSumR (fun k => if k + 1 ≤ d then (0 : R) else R.rpow (R.inv 2) (k + 1 - d)) M = 0 := fun M hM => by
          induction M with
          | zero => rfl
          | succ M ihM =>
            rw [finSumR_succ, ihM (by omega), ite_eq_left_iff.mpr fun hne => by omega, R.add_zero]
        rw [h0 N hNd]; exact R.le_of_lt R.zero_lt_one
      · let L := N - d
        have hNL : N = d + L := by omega
        rw [hNL]
        have hshift : ∀ K, finSumR (fun k => if k + 1 ≤ d then (0 : R) else R.rpow (R.inv 2) (k + 1 - d)) (d + K) =
                           finSumR (fun j => R.rpow (R.inv 2) (j + 1)) K := fun K => by
          induction K with
          | zero =>
            rw [Nat.add_zero, finSumR_zero]
            have h0 : ∀ M, M ≤ d → finSumR (fun k => if k + 1 ≤ d then (0 : R) else R.rpow (R.inv 2) (k + 1 - d)) M = 0 := fun M hM => by
              induction M with
              | zero => rfl
              | succ M ihM => rw [finSumR_succ, ihM (by omega), ite_eq_left_iff.mpr fun hne => by omega, R.add_zero]
            exact h0 d (Nat.le_refl d)
          | succ K ihK =>
            rw [Nat.add_succ, finSumR_succ, ihK, finSumR_succ, ite_eq_right_iff.mpr fun hle => by omega]
            congr 2; omega
        rw [hshift L]
        have htele : finSumR (fun j => R.rpow (R.inv 2) (j + 1)) L + R.rpow (R.inv 2) L = 1 := by
          induction L with
          | zero => rw [finSumR_zero, R.zero_add, R.rpow_zero]
          | succ K ihK =>
            rw [finSumR_succ, R.add_assoc]
            have hstep : R.rpow (R.inv 2) (K + 1) + R.rpow (R.inv 2) (K + 1) = R.rpow (R.inv 2) K := by
              rw [R.rpow_succ, ← R.left_distrib]
              have h2 : R.inv 2 + R.inv 2 = 1 := by
                have := R.half_add_half 1
                rw [R.div_eq_mul_inv, R.one_mul] at this; exact this
              rw [h2, R.mul_one]
            rw [hstep]; exact ihK
        have hnn : 0 ≤ R.rpow (R.inv 2) L := R.rpow_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 2 by decide)))) L
        have := R.add_le_add_left hnn (finSumR (fun j => R.rpow (R.inv 2) (j + 1)) L)
        rwa [R.add_zero, htele] at this
    have := R.mul_le_mul_of_nonneg_left hgeom1 (R.ofNat_nonneg (d + 1))
    rwa [R.mul_one] at this
  -- Step 4: Take N → ∞ to get 0 < rexp (-(2 * (d + 1))) ≤ |(RSkipSeries d).eval z0|!
  have hlb_lim : rexp (-(2 * R.ofNat (d + 1))) ≤ C.cabs ((RSkipSeries d).eval z0) := by
    apply R.tendstoR_le (R.tendstoR_const _) (C.tendstoC_cabs hRN_tend)
    intro N
    have h1 : -(2 * R.ofNat (d + 1)) ≤ -(2 * finSumR (fun k => if k + 1 ≤ d then 0 else R.ofNat (k + 1) * (r0 * inv16pow (k + 1))) N) :=
      R.neg_le_neg (R.mul_le_mul_of_nonneg_left (hexp_ub N) (R.ofNat_nonneg 2))
    exact R.le_trans (rexp_le_rexp h1) (hlb_step N)
  intro hzero
  rw [hzero, C.cabs_zero] at hlb_lim
  exact R.lt_irrefl 0 (R.lt_of_lt_of_le (rexp_pos _) hlb_lim)

-- Zero multiplicity theorem for hFunc at z = 16^d (d ≥ 1)!
theorem hFunc_zero_mult (d : Nat) (hd : 1 ≤ d) :
    (∀ k, k < d → hDeriv k (C.ofNat (16 ^ d)) = 0) ∧
    hDeriv d (C.ofNat (16 ^ d)) ≠ 0 := by
  let a : C := C.ofNat (16 ^ d)
  let c0 : C := C.ofR (R.inv (R.ofNat 25)) * C.cpow (C.ofR (-inv16pow d)) d
  have hfac : ∀ z : C, hFunc z = C.cpow (z - a) d * (c0 * (RSkipSeries d).eval z) := by
    intro z
    unfold hFunc
    rw [PSeries_factor d z]
    have hlin : 1 + C.ofR (-inv16pow d) * z = C.ofR (-inv16pow d) * (z - a) := by
      have hprod : C.ofR (-inv16pow d) * a = -1 := by
        unfold a C.ofNat inv16pow
        rw [← C.ofR_mul, R.neg_mul, R.mul_comm (R.inv _), R.ofNat_inv_mul (16 ^ d) (Nat.pow_pos (show 0 < 16 by decide))]
        rw [C.ofR_neg]; rfl
      calc 1 + C.ofR (-inv16pow d) * z
          = C.ofR (-inv16pow d) * z + (-(-1)) := by rw [C.neg_neg, C.add_comm]
        _ = C.ofR (-inv16pow d) * z + -(C.ofR (-inv16pow d) * a) := by rw [hprod]
        _ = C.ofR (-inv16pow d) * (z - a) := by rw [C.sub_eq_add_neg, C.left_distrib, C.mul_neg]
    have hcpow_mul : ∀ u v : C, ∀ n : Nat, C.cpow (u * v) n = C.cpow u n * C.cpow v n := fun u v n => by
      induction n with
      | zero => rw [C.cpow_zero, C.cpow_zero, C.cpow_zero, C.mul_one]
      | succ n ihn =>
        rw [C.cpow_succ, C.cpow_succ, C.cpow_succ, ihn]
        calc C.cpow u n * C.cpow v n * (u * v)
            = C.cpow u n * (C.cpow v n * u) * v := by rw [C.mul_assoc, ← C.mul_assoc (C.cpow v n), ← C.mul_assoc]
          _ = C.cpow u n * (u * C.cpow v n) * v := by rw [C.mul_comm (C.cpow v n) u]
          _ = C.cpow u n * u * (C.cpow v n * v) := by rw [← C.mul_assoc (C.cpow u n), C.mul_assoc]
    rw [hlin, hcpow_mul]
    unfold c0
    let s := C.ofR (R.inv (R.ofNat 25))
    let p := C.cpow (C.ofR (-inv16pow d)) d
    let q := C.cpow (z - a) d
    let r := (RSkipSeries d).eval z
    calc s * (p * q * r) = (s * p) * (q * r) := by rw [C.mul_assoc p q r, ← C.mul_assoc s p (q * r)]
      _ = q * (s * p * r) := by rw [← C.mul_assoc (s * p) q r, C.mul_comm (s * p) q, C.mul_assoc q (s * p) r]
  have hg_iter := HasIterCDeriv.const_mul c0 (RSkipSeries d).hasIterCDeriv_eval
  rcases mul_cpow_sub_iter a d hg_iter with ⟨Dh, hDh, hzero, hval⟩
  have hfun : (fun z => C.cpow (z - a) d * (c0 * (RSkipSeries d).eval z)) = hFunc := funext (fun z => (hfac z).symm)
  rw [hfun] at hDh
  have heq := HasIterCDeriv.unique hasIterCDeriv_h hDh
  refine ⟨fun k hk => by rw [heq k a]; exact hzero k hk, ?_⟩
  rw [heq d a, hval]
  intro h0
  have hc0_pos : 0 < C.cabs c0 := by
    unfold c0
    rw [C.cabs_mul, C.cabs_cpow, C.cabs_ofR, C.cabs_ofR,
        R.abs_of_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 25 by decide)))),
        R.abs_neg, R.abs_of_nonneg (R.le_of_lt (inv16pow_pos d))]
    exact R.mul_pos (R.inv_pos (R.ofNat_pos (show 0 < 25 by decide))) (R.rpow_pos (inv16pow_pos d) d)
  have hfact_pos : 0 < C.cabs (C.ofNat (fact d)) := by
    unfold C.ofNat; rw [C.cabs_ofR, R.abs_of_nonneg (R.ofNat_nonneg (fact d))]
    exact R.ofNat_pos (fact_pos d)
  have hR_pos : 0 < C.cabs ((RSkipSeries d).eval a) := by
    rcases R.lt_trichotomy 0 (C.cabs ((RSkipSeries d).eval a)) with hp | hz | hn
    · exact hp
    · exact absurd (C.cabs_eq_zero.mp hz.symm) (RSkipSeries_nonzero_at_16pow d hd)
    · exact absurd hn (R.le_iff_not_lt.mp (C.cabs_nonneg _))
  have hprod_pos : 0 < C.cabs (C.ofNat (fact d) * (c0 * (RSkipSeries d).eval a)) := by
    rw [C.cabs_mul, C.cabs_mul]
    exact R.mul_pos hfact_pos (R.mul_pos hc0_pos hR_pos)
  rw [h0, C.cabs_zero] at hprod_pos
  exact R.lt_irrefl 0 hprod_pos


/-! ## Section 8: Complete Disproof of Problem 16 (Conjecture 4) -/

/-! ### 8.1: Continuity from Differentiability and Entire Series Identity Theorem -/

theorem tendstoC_const_mul (c : C) {u : Nat → C} {L : C} (hu : C.TendstoC u L) :
    C.TendstoC (fun n => c * u n) (c * L) := by
  intro ε hε
  have hMpos : 0 < C.cabs c + 1 := R.lt_of_le_of_lt (C.cabs_nonneg c) (by
    have := R.add_lt_add_left R.zero_lt_one (C.cabs c); rwa [R.add_zero] at this)
  rcases hu (ε / (C.cabs c + 1)) (R.div_pos hε hMpos) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hsub : c * u n - c * L = c * (u n - L) := by
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.left_distrib, C.mul_neg]
  rw [hsub, C.cabs_mul]
  have h1 : C.cabs c ≤ C.cabs c + 1 := by
    have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (C.cabs c); rwa [R.add_zero] at this
  have h2 := R.mul_le_mul_of_nonneg_right h1 (C.cabs_nonneg (u n - L))
  have h3 := R.mul_lt_mul_of_pos_left (hN n hn) hMpos
  have hMne : C.cabs c + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hMpos)
  have hcancel : (C.cabs c + 1) * (ε / (C.cabs c + 1)) = ε := by
    rw [R.div_eq_mul_inv, R.mul_comm ε, ← R.mul_assoc, R.mul_inv_cancel hMne, R.one_mul]
  rw [hcancel] at h3
  exact R.lt_of_le_of_lt h2 h3

theorem tendstoC_add {u v : Nat → C} {L1 L2 : C} (hu : C.TendstoC u L1) (hv : C.TendstoC v L2) :
    C.TendstoC (fun n => u n + v n) (L1 + L2) := by
  intro ε hε
  rcases hu (ε / 2) (R.half_pos hε) with ⟨N1, hN1⟩
  rcases hv (ε / 2) (R.half_pos hε) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hsub : (u n + v n) - (L1 + L2) = (u n - L1) + (v n - L2) := by
    simp only [C.sub_eq_add_neg, C.neg_add]
    calc (u n + v n) + (-L1 + -L2) = u n + (v n + (-L1 + -L2)) := C.add_assoc _ _ _
      _ = u n + ((-L1 + v n) + -L2) := by rw [← C.add_assoc (v n) (-L1) (-L2), C.add_comm (v n) (-L1)]
      _ = (u n + -L1) + (v n + -L2) := by rw [C.add_assoc (-L1) (v n) (-L2), ← C.add_assoc (u n) (-L1)]
  rw [hsub]
  have hsum := R.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                            (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [R.half_add_half] at hsum
  exact R.lt_of_le_of_lt (C.cabs_add_le _ _) hsum

theorem HasCDerivAt.continuous {f : C → C} {f' z0 : C} (hf : HasCDerivAt f f' z0) :
    ∀ ε : R, 0 < ε → ∃ ρ : R, 0 < ρ ∧ ∀ w : C, C.cabs (w - z0) < ρ → C.cabs (f w - f z0) < ε := by
  intro ε hε
  rcases hf 1 R.zero_lt_one with ⟨δ, hδ, hdiff⟩
  let M : R := C.cabs f' + 1
  have hMpos : 0 < M := R.lt_of_le_of_lt (C.cabs_nonneg f') (by
    have := R.add_lt_add_left R.zero_lt_one (C.cabs f'); rwa [R.add_zero] at this)
  have hexρ : ∃ ρ : R, 0 < ρ ∧ ρ ≤ δ ∧ ρ ≤ ε / M := by
    rcases R.le_total δ (ε / M) with h | h
    · exact ⟨δ, hδ, R.le_refl δ, h⟩
    · exact ⟨ε / M, R.div_pos hε hMpos, h, R.le_refl _⟩
  rcases hexρ with ⟨ρ, hρpos, hρ_le_δ, hρ_le_div⟩
  refine ⟨ρ, hρpos, fun w hw => ?_⟩
  have hbd := hdiff w (R.lt_of_lt_of_le hw hρ_le_δ)
  rw [R.one_mul] at hbd
  have htri : C.cabs (f w - f z0) ≤ C.cabs (f w - f z0 - f' * (w - z0)) + C.cabs (f' * (w - z0)) := by
    have hid : f w - f z0 = (f w - f z0 - f' * (w - z0)) + f' * (w - z0) := by
      simp only [C.sub_eq_add_neg]; rw [C.add_assoc, C.neg_add_cancel, C.add_zero]
    conv => lhs; rw [hid]
    exact C.cabs_add_le _ _
  rw [C.cabs_mul] at htri
  have hle1 : C.cabs (f w - f z0) ≤ M * C.cabs (w - z0) := by
    have h1 := R.add_le_add_right hbd (C.cabs f' * C.cabs (w - z0))
    have h2 : C.cabs (w - z0) + C.cabs f' * C.cabs (w - z0) = M * C.cabs (w - z0) := by
      unfold M; rw [R.right_distrib, R.one_mul, R.add_comm]
    rw [h2] at h1
    exact R.le_trans htri h1
  have hle2 : M * C.cabs (w - z0) < M * (ε / M) :=
    R.mul_lt_mul_of_pos_left (R.lt_of_lt_of_le hw hρ_le_div) hMpos
  have hMne : M ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hMpos)
  have hcancel : M * (ε / M) = ε := by
    rw [R.div_eq_mul_inv, R.mul_comm ε, ← R.mul_assoc, R.mul_inv_cancel hMne, R.one_mul]
  rw [hcancel] at hle2
  exact R.lt_of_le_of_lt hle1 hle2

-- Algebra of EntireSeries: const_mul, add, comp_mul
noncomputable def EntireSeries.const_mul (c : C) (s : EntireSeries) : EntireSeries where
  coeff n := c * s.coeff n
  dom n := C.cabs c * s.dom n
  dom_nonneg n := R.mul_nonneg (C.cabs_nonneg c) (s.dom_nonneg n)
  coeff_le n := by rw [C.cabs_mul]; exact R.mul_le_mul_of_nonneg_left (s.coeff_le n) (C.cabs_nonneg c)
  bound r := C.cabs c * s.bound r
  bound_spec r hr N := by
    have hsum : finSumR (fun n => C.cabs c * s.dom n * R.rpow r n) N =
                C.cabs c * finSumR (fun n => s.dom n * R.rpow r n) N := by
      induction N with
      | zero => rw [finSumR_zero, finSumR_zero, R.mul_zero]
      | succ k ihk => rw [finSumR_succ, finSumR_succ, ihk, R.left_distrib, R.mul_assoc]
    rw [hsum]
    exact R.mul_le_mul_of_nonneg_left (s.bound_spec r hr N) (C.cabs_nonneg c)

theorem EntireSeries.eval_const_mul (c : C) (s : EntireSeries) (z : C) :
    (s.const_mul c).eval z = c * s.eval z := by
  apply C.tendstoC_unique ((s.const_mul c).tendsto_eval z)
  have h := tendstoC_const_mul c (s.tendsto_eval z)
  have heq : (fun N => c * finSumC (fun n => s.coeff n * C.cpow z n) N) =
             (fun N => finSumC (fun n => (s.const_mul c).coeff n * C.cpow z n) N) := funext fun N => by
    induction N with
    | zero => rw [finSumC_zero, finSumC_zero, C.mul_zero]
    | succ k ihk =>
      rw [finSumC_succ, finSumC_succ, C.left_distrib, ihk]
      change _ + c * (s.coeff k * C.cpow z k) = _ + (c * s.coeff k) * C.cpow z k
      rw [C.mul_assoc]
  rwa [heq] at h

def EntireSeries.add (s1 s2 : EntireSeries) : EntireSeries where
  coeff n := s1.coeff n + s2.coeff n
  dom n := s1.dom n + s2.dom n
  dom_nonneg n := by
    have := R.add_le_add (s1.dom_nonneg n) (s2.dom_nonneg n); rwa [R.add_zero] at this
  coeff_le n := R.le_trans (C.cabs_add_le _ _) (R.add_le_add (s1.coeff_le n) (s2.coeff_le n))
  bound r := s1.bound r + s2.bound r
  bound_spec r hr N := by
    have hsum : finSumR (fun n => (s1.dom n + s2.dom n) * R.rpow r n) N =
                finSumR (fun n => s1.dom n * R.rpow r n) N + finSumR (fun n => s2.dom n * R.rpow r n) N := by
      induction N with
      | zero => rw [finSumR_zero, finSumR_zero, finSumR_zero, R.add_zero]
      | succ k ihk =>
        rw [finSumR_succ, finSumR_succ, finSumR_succ, ihk, R.right_distrib]
        let A := finSumR (fun n => s1.dom n * R.rpow r n) k
        let B := finSumR (fun n => s2.dom n * R.rpow r n) k
        let C1 := s1.dom k * R.rpow r k
        let D1 := s2.dom k * R.rpow r k
        calc A + B + (C1 + D1) = A + (B + (C1 + D1)) := R.add_assoc _ _ _
          _ = A + ((C1 + B) + D1) := by rw [← R.add_assoc B C1 D1, R.add_comm B C1]
          _ = (A + C1) + (B + D1) := by rw [R.add_assoc C1 B D1, ← R.add_assoc A C1]
    rw [hsum]
    exact R.add_le_add (s1.bound_spec r hr N) (s2.bound_spec r hr N)

theorem EntireSeries.eval_add (s1 s2 : EntireSeries) (z : C) :
    (s1.add s2).eval z = s1.eval z + s2.eval z := by
  apply C.tendstoC_unique ((s1.add s2).tendsto_eval z)
  have h := tendstoC_add (s1.tendsto_eval z) (s2.tendsto_eval z)
  have heq : (fun N => finSumC (fun n => s1.coeff n * C.cpow z n) N + finSumC (fun n => s2.coeff n * C.cpow z n) N) =
             (fun N => finSumC (fun n => (s1.add s2).coeff n * C.cpow z n) N) := funext fun N => by
    induction N with
    | zero => rw [finSumC_zero, finSumC_zero, finSumC_zero, C.add_zero]
    | succ k ihk =>
      rw [finSumC_succ, finSumC_succ, finSumC_succ, ← ihk]
      change _ + s1.coeff k * C.cpow z k + (_ + s2.coeff k * C.cpow z k) =
             _ + (s1.coeff k + s2.coeff k) * C.cpow z k
      rw [C.right_distrib]
      let A := finSumC (fun n => s1.coeff n * C.cpow z n) k
      let B := finSumC (fun n => s2.coeff n * C.cpow z n) k
      let C1 := s1.coeff k * C.cpow z k
      let D1 := s2.coeff k * C.cpow z k
      calc A + C1 + (B + D1) = A + (C1 + (B + D1)) := C.add_assoc _ _ _
        _ = A + ((B + C1) + D1) := by rw [← C.add_assoc C1 B D1, C.add_comm C1 B]
        _ = (A + B) + (C1 + D1) := by rw [C.add_assoc B C1 D1, ← C.add_assoc A B]
  rwa [heq] at h

noncomputable def EntireSeries.comp_mul (a : C) (s : EntireSeries) : EntireSeries where
  coeff n := s.coeff n * C.cpow a n
  dom n := s.dom n * R.rpow (C.cabs a) n
  dom_nonneg n := R.mul_nonneg (s.dom_nonneg n) (R.rpow_nonneg (C.cabs_nonneg a) n)
  coeff_le n := by
    rw [C.cabs_mul, C.cabs_cpow]
    exact R.mul_le_mul_of_nonneg_right (s.coeff_le n) (R.rpow_nonneg (C.cabs_nonneg a) n)
  bound r := s.bound (C.cabs a * r)
  bound_spec r hr N := by
    have hpow : ∀ n, R.rpow (C.cabs a) n * R.rpow r n = R.rpow (C.cabs a * r) n := fun n => by
      induction n with
      | zero => rw [R.rpow_zero, R.rpow_zero, R.rpow_zero, R.mul_one]
      | succ k ihk =>
        rw [R.rpow_succ, R.rpow_succ, R.rpow_succ, ← ihk]
        calc R.rpow (C.cabs a) k * C.cabs a * (R.rpow r k * r)
            = R.rpow (C.cabs a) k * (C.cabs a * R.rpow r k) * r := by rw [R.mul_assoc, ← R.mul_assoc (C.cabs a), ← R.mul_assoc]
          _ = R.rpow (C.cabs a) k * (R.rpow r k * C.cabs a) * r := by rw [R.mul_comm (C.cabs a) (R.rpow r k)]
          _ = R.rpow (C.cabs a) k * R.rpow r k * (C.cabs a * r) := by rw [← R.mul_assoc (R.rpow (C.cabs a) k), R.mul_assoc]
    have heq : finSumR (fun n => s.dom n * R.rpow (C.cabs a) n * R.rpow r n) N =
               finSumR (fun n => s.dom n * R.rpow (C.cabs a * r) n) N := by
      congr 1; funext n; rw [R.mul_assoc, hpow n]
    rw [heq]
    exact s.bound_spec (C.cabs a * r) (R.mul_nonneg (C.cabs_nonneg a) hr) N

theorem EntireSeries.eval_comp_mul (a : C) (s : EntireSeries) (z : C) :
    (s.comp_mul a).eval z = s.eval (a * z) := by
  apply C.tendstoC_unique ((s.comp_mul a).tendsto_eval z)
  have h := s.tendsto_eval (a * z)
  have hcpow : ∀ n, C.cpow a n * C.cpow z n = C.cpow (a * z) n := fun n => by
    induction n with
    | zero => rw [C.cpow_zero, C.cpow_zero, C.cpow_zero, C.mul_one]
    | succ k ihk =>
      rw [C.cpow_succ, C.cpow_succ, C.cpow_succ, ← ihk]
      calc C.cpow a k * a * (C.cpow z k * z)
          = C.cpow a k * (a * C.cpow z k) * z := by rw [C.mul_assoc, ← C.mul_assoc a, ← C.mul_assoc]
        _ = C.cpow a k * (C.cpow z k * a) * z := by rw [C.mul_comm a (C.cpow z k)]
        _ = C.cpow a k * C.cpow z k * (a * z) := by rw [← C.mul_assoc (C.cpow a k), C.mul_assoc]
  have heq : (fun N => finSumC (fun n => s.coeff n * C.cpow (a * z) n) N) =
             (fun N => finSumC (fun n => (s.comp_mul a).coeff n * C.cpow z n) N) := funext fun N => by
    congr 1; funext n; change s.coeff n * C.cpow (a * z) n = (s.coeff n * C.cpow a n) * C.cpow z n
    rw [C.mul_assoc, hcpow n]
  rwa [heq] at h

-- Relation between (s.iterDeriv k).coeff j and binom (k + j) k * s.coeff (k + j)
theorem iterDeriv_coeff_eq (s : EntireSeries) (k j : Nat) :
    (s.iterDeriv k).coeff j = C.ofNat (fact k) * C.ofNat (binom (k + j) k) * s.coeff (k + j) := by
  have hfact : C.ofNat (fact j) * (s.iterDeriv k).coeff j = C.ofNat (fact (j + k)) * s.coeff (j + k) := by
    induction k generalizing j with
    | zero => rw [Nat.add_zero]; rfl
    | succ k ihk =>
      change C.ofNat (fact j) * (C.ofNat (j + 1) * (s.iterDeriv k).coeff (j + 1)) = _
      have h1 : C.ofNat (fact j) * C.ofNat (j + 1) = C.ofNat (fact (j + 1)) := by
        unfold C.ofNat; rw [← C.ofR_mul, ← R.ofNat_mul, Nat.mul_comm, ← fact_succ]
      rw [← C.mul_assoc, h1, ihk (j + 1)]
      have hidx : j + 1 + k = j + (k + 1) := by omega
      rw [hidx]
  have hbf : C.ofNat (fact j) * (C.ofNat (fact k) * C.ofNat (binom (k + j) k)) = C.ofNat (fact (j + k)) := by
    unfold C.ofNat; rw [← C.ofR_mul, ← C.ofR_mul, ← R.ofNat_mul, ← R.ofNat_mul]
    have hnat : fact j * (fact k * binom (k + j) k) = fact (j + k) := by
      have h := binom_fact (k + j) k (by omega)
      have hsub : k + j - k = j := by omega
      rw [hsub] at h
      calc fact j * (fact k * binom (k + j) k) = binom (k + j) k * fact k * fact j := by
            simp only [Nat.mul_comm, Nat.mul_left_comm]
        _ = fact (k + j) := h
        _ = fact (j + k) := by rw [Nat.add_comm]
    rw [hnat]
  have heq : C.ofNat (fact j) * (s.iterDeriv k).coeff j =
             C.ofNat (fact j) * (C.ofNat (fact k) * C.ofNat (binom (k + j) k) * s.coeff (k + j)) := by
    rw [hfact, ← C.mul_assoc, hbf, Nat.add_comm k j]
  have hfj_inv : C.ofR (R.inv (R.ofNat (fact j))) * C.ofNat (fact j) = 1 := by
    unfold C.ofNat; rw [← C.ofR_mul, R.mul_comm, R.ofNat_inv_mul (fact j) (fact_pos j)]; rfl
  have hmul := congrArg (C.ofR (R.inv (R.ofNat (fact j))) * ·) heq
  rw [← C.mul_assoc, ← C.mul_assoc, hfj_inv, C.one_mul, C.one_mul] at hmul
  exact hmul

-- Double-sum binomial rearrangement of partial sums of a power series
theorem finSumC_binom_rearrange (a : Nat → C) (w0 h : C) (N : Nat) :
    finSumC (fun n => a n * C.cpow (w0 + h) n) N =
    finSumC (fun k => finSumC (fun j => C.ofNat (binom (k + j) k) * a (k + j) * C.cpow w0 j) (N - k) * C.cpow h k) N := by
  induction N with
  | zero => rfl
  | succ N ihN =>
    rw [finSumC_succ, ihN, C.add_comm w0 h, cpow_add_binom h w0 N]
    have hmul_a : ∀ m, a N * finSumC (fun k => C.ofNat (binom N k) * C.cpow h k * C.cpow w0 (N - k)) m =
        finSumC (fun k => C.ofNat (binom N k) * a N * C.cpow w0 (N - k) * C.cpow h k) m := fun m => by
      induction m with
      | zero => rw [finSumC_zero, finSumC_zero, C.mul_zero]
      | succ m ihm =>
        rw [finSumC_succ, finSumC_succ, C.left_distrib, ihm]
        congr 1
        calc a N * (C.ofNat (binom N m) * C.cpow h m * C.cpow w0 (N - m))
            = (a N * C.ofNat (binom N m)) * (C.cpow h m * C.cpow w0 (N - m)) := by
              rw [C.mul_assoc (C.ofNat (binom N m)), ← C.mul_assoc]
          _ = C.ofNat (binom N m) * a N * (C.cpow w0 (N - m) * C.cpow h m) := by
              rw [C.mul_comm (a N), C.mul_comm (C.cpow h m)]
          _ = C.ofNat (binom N m) * a N * C.cpow w0 (N - m) * C.cpow h m := (C.mul_assoc _ _ _).symm
    rw [hmul_a (N + 1), finSumC_succ (fun k => C.ofNat (binom N k) * a N * C.cpow w0 (N - k) * C.cpow h k) N]
    rw [finSumC_succ (fun k => finSumC (fun j => C.ofNat (binom (k + j) k) * a (k + j) * C.cpow w0 j) (N + 1 - k) * C.cpow h k) N]
    rw [← C.add_assoc]
    congr 1
    · have hadd : ∀ m, (∀ k, k < m → k < N) →
          finSumC (fun k => finSumC (fun j => C.ofNat (binom (k + j) k) * a (k + j) * C.cpow w0 j) (N - k) * C.cpow h k) m +
          finSumC (fun k => C.ofNat (binom N k) * a N * C.cpow w0 (N - k) * C.cpow h k) m =
          finSumC (fun k => finSumC (fun j => C.ofNat (binom (k + j) k) * a (k + j) * C.cpow w0 j) (N + 1 - k) * C.cpow h k) m := by
        intro m hm
        induction m with
        | zero => rw [finSumC_zero, finSumC_zero, finSumC_zero, C.add_zero]
        | succ m ihm =>
          rw [finSumC_succ, finSumC_succ, finSumC_succ]
          have hmN : m < N := hm m (by omega)
          have hsub : N + 1 - m = (N - m) + 1 := by omega
          have hstep : finSumC (fun j => C.ofNat (binom (m + j) m) * a (m + j) * C.cpow w0 j) (N - m) * C.cpow h m +
              C.ofNat (binom N m) * a N * C.cpow w0 (N - m) * C.cpow h m =
              finSumC (fun j => C.ofNat (binom (m + j) m) * a (m + j) * C.cpow w0 j) (N + 1 - m) * C.cpow h m := by
            rw [hsub, finSumC_succ, C.right_distrib]
            have haddm : m + (N - m) = N := by omega
            rw [haddm]
          let A := finSumC (fun k => finSumC (fun j => C.ofNat (binom (k + j) k) * a (k + j) * C.cpow w0 j) (N - k) * C.cpow h k) m
          let B := finSumC (fun k => C.ofNat (binom N k) * a N * C.cpow w0 (N - k) * C.cpow h k) m
          let C1 := finSumC (fun j => C.ofNat (binom (m + j) m) * a (m + j) * C.cpow w0 j) (N - m) * C.cpow h m
          let D1 := C.ofNat (binom N m) * a N * C.cpow w0 (N - m) * C.cpow h m
          calc A + C1 + (B + D1) = A + (C1 + (B + D1)) := C.add_assoc _ _ _
            _ = A + ((B + C1) + D1) := by rw [← C.add_assoc C1 B D1, C.add_comm C1 B]
            _ = (A + B) + (C1 + D1) := by rw [C.add_assoc B C1 D1, ← C.add_assoc A B]
            _ = _ := by rw [ihm (fun k hk => hm k (by omega)), hstep]
      exact hadd N (fun _ hk => hk)
    · have hsub1 : N + 1 - N = 1 := by omega
      have hsub0 : N - N = 0 := Nat.sub_self N
      rw [hsub1, hsub0, finSumC_succ, finSumC_zero, C.zero_add, Nat.add_zero]

-- Real version for upper bounding double sums over N <= k + j < M
theorem finSumR_binom_tail_le (d : Nat → R) (hd : ∀ n, 0 ≤ d n) (r0 r1 : R) (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1)
    (N M : Nat) (hNM : N ≤ M) :
    finSumR (fun k => (finSumR (fun j => R.ofNat (binom (k + j) k) * d (k + j) * R.rpow r0 j) (M - k) -
                       finSumR (fun j => R.ofNat (binom (k + j) k) * d (k + j) * R.rpow r0 j) (N - k)) * R.rpow r1 k) N ≤
    finSumR (fun m => d m * R.rpow (r0 + r1) m) M - finSumR (fun m => d m * R.rpow (r0 + r1) m) N := by
  have hrearr : ∀ K : Nat,
      finSumR (fun m => d m * R.rpow (r0 + r1) m) K =
      finSumR (fun k => finSumR (fun j => R.ofNat (binom (k + j) k) * d (k + j) * R.rpow r0 j) (K - k) * R.rpow r1 k) K := fun K => by
    have hc := congrArg C.re (finSumC_binom_rearrange (fun n => C.ofR (d n)) (C.ofR r0) (C.ofR r1) K)
    have hcp : ∀ x : R, ∀ m : Nat, C.cpow (C.ofR x) m = C.ofR (R.rpow x m) := fun x m => by
      induction m with
      | zero => rfl
      | succ m ihm => rw [C.cpow_succ, R.rpow_succ, ihm, C.ofR_mul]
    have hreL : ∀ m, (finSumC (fun n => C.ofR (d n) * C.cpow (C.ofR r0 + C.ofR r1) n) m).re =
        finSumR (fun n => d n * R.rpow (r0 + r1) n) m := fun m => by
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [finSumC_succ, finSumR_succ]
        change (finSumC _ m).re + (C.ofR (d m) * C.cpow (C.ofR r0 + C.ofR r1) m).re = _
        rw [ihm, ← C.ofR_add, hcp (r0 + r1) m, ← C.ofR_mul]; rfl
    have hreInner : ∀ k m, (finSumC (fun j => C.ofNat (binom (k + j) k) * C.ofR (d (k + j)) * C.cpow (C.ofR r0) j) m).re =
        finSumR (fun j => R.ofNat (binom (k + j) k) * d (k + j) * R.rpow r0 j) m := fun k m => by
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [finSumC_succ, finSumR_succ]
        change (finSumC _ m).re + (C.ofNat (binom (k + m) k) * C.ofR (d (k + m)) * C.cpow (C.ofR r0) m).re = _
        rw [ihm, hcp r0 m]; unfold C.ofNat; rw [← C.ofR_mul, ← C.ofR_mul]; rfl
    have himInner : ∀ k m, (finSumC (fun j => C.ofNat (binom (k + j) k) * C.ofR (d (k + j)) * C.cpow (C.ofR r0) j) m).im = 0 := fun k m => by
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [finSumC_succ]
        change (finSumC _ m).im + (C.ofNat (binom (k + m) k) * C.ofR (d (k + m)) * C.cpow (C.ofR r0) m).im = 0
        rw [ihm, hcp r0 m]; unfold C.ofNat; rw [← C.ofR_mul, ← C.ofR_mul]; change 0 + 0 = 0; rw [R.add_zero]
    have hreR : ∀ m, (finSumC (fun k => finSumC (fun j => C.ofNat (binom (k + j) k) * C.ofR (d (k + j)) * C.cpow (C.ofR r0) j) (K - k) * C.cpow (C.ofR r1) k) m).re =
        finSumR (fun k => finSumR (fun j => R.ofNat (binom (k + j) k) * d (k + j) * R.rpow r0 j) (K - k) * R.rpow r1 k) m := fun m => by
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [finSumC_succ, finSumR_succ]
        change (finSumC _ m).re + (finSumC _ (K - m) * C.cpow (C.ofR r1) m).re = _
        rw [ihm, hcp r1 m]
        change _ + ((finSumC _ (K - m)).re * R.rpow r1 m - (finSumC _ (K - m)).im * 0) = _
        rw [hreInner m (K - m), himInner m (K - m), R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    rw [hreL K, hreR K] at hc; exact hc
  rw [hrearr M, hrearr N]
  have hmono : ∀ (f : Nat → R), (∀ k, 0 ≤ f k) → finSumR f N ≤ finSumR f M := fun f hf => by
    have hdiff : ∃ p, M = N + p := ⟨M - N, by omega⟩
    rcases hdiff with ⟨p, hMp⟩
    rw [hMp]
    clear hNM hMp
    induction p with
    | zero => rw [Nat.add_zero]; exact R.le_refl _
    | succ p ihp =>
      rw [Nat.add_succ, finSumR_succ]
      exact R.le_trans ihp (by have := R.add_le_add_left (hf (N + p)) (finSumR f (N + p)); rwa [R.add_zero] at this)
  have hnn_term : ∀ k, 0 ≤ finSumR (fun j => R.ofNat (binom (k + j) k) * d (k + j) * R.rpow r0 j) (M - k) * R.rpow r1 k := fun k => by
    apply R.mul_nonneg _ (R.rpow_nonneg hr1 k)
    have hnn_j : ∀ m, 0 ≤ finSumR (fun j => R.ofNat (binom (k + j) k) * d (k + j) * R.rpow r0 j) m := fun m => by
      induction m with
      | zero => exact R.le_refl 0
      | succ m ihm =>
        rw [finSumR_succ]
        have ht : 0 ≤ R.ofNat (binom (k + m) k) * d (k + m) * R.rpow r0 m :=
          R.mul_nonneg (R.mul_nonneg (R.ofNat_nonneg _) (hd _)) (R.rpow_nonneg hr0 m)
        have := R.add_le_add ihm ht; rwa [R.add_zero] at this
    exact hnn_j (M - k)
  have hsub_eq : finSumR (fun k => (finSumR (fun j => R.ofNat (binom (k + j) k) * d (k + j) * R.rpow r0 j) (M - k) -
                     finSumR (fun j => R.ofNat (binom (k + j) k) * d (k + j) * R.rpow r0 j) (N - k)) * R.rpow r1 k) N =
      finSumR (fun k => finSumR (fun j => R.ofNat (binom (k + j) k) * d (k + j) * R.rpow r0 j) (M - k) * R.rpow r1 k) N -
      finSumR (fun k => finSumR (fun j => R.ofNat (binom (k + j) k) * d (k + j) * R.rpow r0 j) (N - k) * R.rpow r1 k) N := by
    have hgen : ∀ m, ∀ f g : Nat → R, finSumR (fun k => (f k - g k) * R.rpow r1 k) m =
        finSumR (fun k => f k * R.rpow r1 k) m - finSumR (fun k => g k * R.rpow r1 k) m := fun m f g => by
      induction m with
      | zero => rw [finSumR_zero, finSumR_zero, finSumR_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
      | succ m ihm =>
        rw [finSumR_succ, finSumR_succ, finSumR_succ, ihm]
        simp only [R.sub_eq_add_neg, R.right_distrib, R.neg_mul, R.neg_add]
        let A := finSumR (fun k => f k * R.rpow r1 k) m
        let B := -finSumR (fun k => g k * R.rpow r1 k) m
        let C1 := f m * R.rpow r1 m
        let D1 := -(g m * R.rpow r1 m)
        calc A + B + (C1 + D1) = A + (B + (C1 + D1)) := R.add_assoc _ _ _
          _ = A + ((C1 + B) + D1) := by rw [← R.add_assoc B C1 D1, R.add_comm B C1]
          _ = (A + C1) + (B + D1) := by rw [R.add_assoc C1 B D1, ← R.add_assoc A C1]
    exact hgen N _ _
  rw [hsub_eq]
  exact R.add_le_add_right (hmono _ hnn_term) _

-- Identity theorem for EntireSeries: if all derivatives vanish at w0, then s.eval w = 0 everywhere!
theorem EntireSeries.eq_zero_of_all_deriv_zero (s : EntireSeries) (w0 : C)
    (hzero : ∀ k : Nat, (s.iterDeriv k).eval w0 = 0) :
    ∀ w : C, s.eval w = 0 := by
  intro w
  let h : C := w - w0
  have hw : w = w0 + h := by
    unfold h; rw [C.sub_eq_add_neg, C.add_comm w (-w0), ← C.add_assoc, C.add_neg_cancel, C.zero_add]
  rw [hw]
  suffices hle0 : C.cabs (s.eval (w0 + h)) ≤ 0 by
    exact C.cabs_eq_zero.mp (R.le_antisymm hle0 (C.cabs_nonneg _))
  rw [R.le_iff_not_lt]; intro hpos
  let ε : R := C.cabs (s.eval (w0 + h)) / R.ofNat 3
  have hε : 0 < ε := R.div_pos hpos (R.ofNat_pos (show 0 < 3 by decide))
  let rsum := C.cabs w0 + C.cabs h
  have hrsum : 0 ≤ rsum := by
    have := R.add_le_add (C.cabs_nonneg w0) (C.cabs_nonneg h); rwa [R.add_zero] at this
  have hmono_r : ∀ N, finSumR (fun m => s.dom m * R.rpow rsum m) N ≤
                      finSumR (fun m => s.dom m * R.rpow rsum m) (N + 1) := fun N => by
    rw [finSumR_succ]
    have ht : 0 ≤ s.dom N * R.rpow rsum N := R.mul_nonneg (s.dom_nonneg N) (R.rpow_nonneg hrsum N)
    have := R.add_le_add_left ht (finSumR (fun m => s.dom m * R.rpow rsum m) N); rwa [R.add_zero] at this
  have hcauchy_r : R.IsCauchyR (fun N => finSumR (fun m => s.dom m * R.rpow rsum m) N) :=
    R.monotone_bounded_cauchy _ (s.bound rsum) hmono_r (s.bound_spec rsum hrsum)
  rcases hcauchy_r ε hε with ⟨N1, hN1⟩
  rcases s.tendsto_eval (w0 + h) ε hε with ⟨N2, hN2⟩
  let N := Nat.max N1 N2
  have hN_ge1 : N1 ≤ N := Nat.le_max_left _ _
  have hN_ge2 : N2 ≤ N := Nat.le_max_right _ _
  have hSN_le : C.cabs (finSumC (fun n => s.coeff n * C.cpow (w0 + h) n) N) ≤ ε + ε := by
    rw [finSumC_binom_rearrange s.coeff w0 h N]
    have hconv_k : ∀ k : Nat, C.TendstoC (fun M => finSumC (fun j => C.ofNat (binom (k + j) k) * s.coeff (k + j) * C.cpow w0 j) M) 0 := by
      intro k
      have hfk_inv : C.ofR (R.inv (R.ofNat (fact k))) * C.ofNat (fact k) = 1 := by
        unfold C.ofNat; rw [← C.ofR_mul, R.mul_comm, R.ofNat_inv_mul (fact k) (fact_pos k)]; rfl
      have ht := tendstoC_const_mul (C.ofR (R.inv (R.ofNat (fact k)))) ((s.iterDeriv k).tendsto_eval w0)
      rw [hzero k, C.mul_zero] at ht
      have heq : (fun M => C.ofR (R.inv (R.ofNat (fact k))) * finSumC (fun j => (s.iterDeriv k).coeff j * C.cpow w0 j) M) =
                 (fun M => finSumC (fun j => C.ofNat (binom (k + j) k) * s.coeff (k + j) * C.cpow w0 j) M) := funext fun M => by
        induction M with
        | zero => rw [finSumC_zero, finSumC_zero, C.mul_zero]
        | succ m ihm =>
          rw [finSumC_succ, finSumC_succ, C.left_distrib, ihm]
          congr 1
          rw [iterDeriv_coeff_eq s k m]
          calc C.ofR (R.inv (R.ofNat (fact k))) * (C.ofNat (fact k) * C.ofNat (binom (k + m) k) * s.coeff (k + m) * C.cpow w0 m)
              = (C.ofR (R.inv (R.ofNat (fact k))) * C.ofNat (fact k)) * (C.ofNat (binom (k + m) k) * s.coeff (k + m) * C.cpow w0 m) := by
                simp only [C.mul_assoc]
            _ = C.ofNat (binom (k + m) k) * s.coeff (k + m) * C.cpow w0 m := by rw [hfk_inv, C.one_mul]
      rwa [heq] at ht
    have hexM : ∀ m, ∃ M : Nat, N ≤ M ∧ ∀ M' : Nat, M ≤ M' → ∀ k, k < m →
        C.cabs (finSumC (fun j => C.ofNat (binom (k + j) k) * s.coeff (k + j) * C.cpow w0 j) (M' - k)) * R.rpow (C.cabs h) k ≤
        ε / R.ofNat (N + 1) := by
      intro m
      induction m with
      | zero => exact ⟨N, Nat.le_refl N, fun _ _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
      | succ m ihm =>
        rcases ihm with ⟨M1, hM1N, hM1⟩
        have hden_pos : (0 : R) < R.ofNat (N + 1) * (R.rpow (C.cabs h) m + 1) :=
          R.mul_pos (R.ofNat_pos (Nat.succ_pos N)) (R.lt_of_le_of_lt (R.rpow_nonneg (C.cabs_nonneg h) m) (by
            have := R.add_lt_add_left R.zero_lt_one (R.rpow (C.cabs h) m); rwa [R.add_zero] at this))
        rcases hconv_k m (ε / (R.ofNat (N + 1) * (R.rpow (C.cabs h) m + 1))) (R.div_pos hε hden_pos) with ⟨M2, hM2⟩
        let M := Nat.max M1 (M2 + m)
        refine ⟨M, Nat.le_trans hM1N (Nat.le_max_left _ _), fun M' hM' k hk => ?_⟩
        by_cases hkm : k < m
        · exact hM1 M' (Nat.le_trans (Nat.le_max_left _ _) hM') k hkm
        · have hkeq : k = m := by omega
          subst hkeq
          have hsub : M2 ≤ M' - k := by
            have h1 : M2 + k ≤ M := Nat.le_max_right _ _
            omega
          have hbd := hM2 (M' - k) hsub
          have hsub0 : finSumC (fun j => C.ofNat (binom (k + j) k) * s.coeff (k + j) * C.cpow w0 j) (M' - k) - 0 =
                       finSumC (fun j => C.ofNat (binom (k + j) k) * s.coeff (k + j) * C.cpow w0 j) (M' - k) := by
            rw [C.sub_eq_add_neg]; change _ + C.mk (-0) (-0) = _; rw [R.neg_zero]; exact C.add_zero _
          rw [hsub0] at hbd
          have hle1 := R.mul_le_mul_of_nonneg_right (R.le_of_lt hbd) (R.rpow_nonneg (C.cabs_nonneg h) k)
          have hr_le : R.rpow (C.cabs h) k ≤ R.rpow (C.cabs h) k + 1 := by
            have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (R.rpow (C.cabs h) k); rwa [R.add_zero] at this
          have hle2 := R.mul_le_mul_of_nonneg_left hr_le (R.le_of_lt (R.div_pos hε hden_pos))
          have hcancel : ε / (R.ofNat (N + 1) * (R.rpow (C.cabs h) k + 1)) * (R.rpow (C.cabs h) k + 1) =
                         ε / R.ofNat (N + 1) := by
            have hN1_ne : R.ofNat (N + 1) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ R.ofNat_pos (Nat.succ_pos N))
            have hhr_pos : 0 < R.rpow (C.cabs h) k + 1 := R.lt_of_le_of_lt (R.rpow_nonneg (C.cabs_nonneg h) k) (by
              have := R.add_lt_add_left R.zero_lt_one (R.rpow (C.cabs h) k); rwa [R.add_zero] at this)
            have hhr_ne : R.rpow (C.cabs h) k + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hhr_pos)
            have hprod_ne : R.ofNat (N + 1) * (R.rpow (C.cabs h) k + 1) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hden_pos)
            have hinv_mul : R.inv (R.ofNat (N + 1) * (R.rpow (C.cabs h) k + 1)) * (R.rpow (C.cabs h) k + 1) =
                            R.inv (R.ofNat (N + 1)) := by
              have hcheck : (R.ofNat (N + 1) * (R.rpow (C.cabs h) k + 1)) *
                            (R.inv (R.ofNat (N + 1)) * R.inv (R.rpow (C.cabs h) k + 1)) = 1 := by
                calc (R.ofNat (N + 1) * (R.rpow (C.cabs h) k + 1)) * (R.inv (R.ofNat (N + 1)) * R.inv (R.rpow (C.cabs h) k + 1))
                    = (R.ofNat (N + 1) * R.inv (R.ofNat (N + 1))) * ((R.rpow (C.cabs h) k + 1) * R.inv (R.rpow (C.cabs h) k + 1)) := by
                      rw [R.mul_assoc, ← R.mul_assoc (R.rpow (C.cabs h) k + 1), R.mul_comm (R.rpow (C.cabs h) k + 1) (R.inv (R.ofNat (N + 1))),
                          R.mul_assoc (R.inv (R.ofNat (N + 1))), ← R.mul_assoc]
                  _ = 1 := by rw [R.mul_inv_cancel hN1_ne, R.mul_inv_cancel hhr_ne, R.mul_one]
              have hinv_eq : R.inv (R.ofNat (N + 1) * (R.rpow (C.cabs h) k + 1)) =
                             R.inv (R.ofNat (N + 1)) * R.inv (R.rpow (C.cabs h) k + 1) := by
                calc R.inv (R.ofNat (N + 1) * (R.rpow (C.cabs h) k + 1))
                    = R.inv (R.ofNat (N + 1) * (R.rpow (C.cabs h) k + 1)) * 1 := (R.mul_one _).symm
                  _ = R.inv (R.ofNat (N + 1) * (R.rpow (C.cabs h) k + 1)) *
                      ((R.ofNat (N + 1) * (R.rpow (C.cabs h) k + 1)) * (R.inv (R.ofNat (N + 1)) * R.inv (R.rpow (C.cabs h) k + 1))) := by rw [hcheck]
                  _ = R.inv (R.ofNat (N + 1)) * R.inv (R.rpow (C.cabs h) k + 1) := R.inv_mul_cancel_left hprod_ne _
              rw [hinv_eq, R.mul_assoc, R.mul_comm (R.inv (R.rpow (C.cabs h) k + 1)), R.mul_inv_cancel hhr_ne, R.mul_one]
            rw [R.div_eq_mul_inv, R.div_eq_mul_inv, R.mul_assoc, hinv_mul]
          exact R.le_trans hle1 (by rwa [hcancel] at hle2)
    rcases hexM N with ⟨M, hNM, hM⟩
    have htri_sum : ∀ m, C.cabs (finSumC (fun k => finSumC (fun j => C.ofNat (binom (k + j) k) * s.coeff (k + j) * C.cpow w0 j) (N - k) * C.cpow h k) m) ≤
        finSumR (fun k => C.cabs (finSumC (fun j => C.ofNat (binom (k + j) k) * s.coeff (k + j) * C.cpow w0 j) (N - k)) * R.rpow (C.cabs h) k) m := fun m => by
      induction m with
      | zero => rw [finSumC_zero, finSumR_zero, C.cabs_zero]; exact R.le_refl 0
      | succ m ihm =>
        rw [finSumC_succ, finSumR_succ]
        refine R.le_trans (C.cabs_add_le _ _) (R.add_le_add ihm ?_)
        rw [C.cabs_mul, C.cabs_cpow]; exact R.le_refl _
    refine R.le_trans (htri_sum N) ?_
    have hterm_split : ∀ k, k < N →
        C.cabs (finSumC (fun j => C.ofNat (binom (k + j) k) * s.coeff (k + j) * C.cpow w0 j) (N - k)) * R.rpow (C.cabs h) k ≤
        ε / R.ofNat (N + 1) +
        (finSumR (fun j => R.ofNat (binom (k + j) k) * s.dom (k + j) * R.rpow (C.cabs w0) j) (M - k) -
         finSumR (fun j => R.ofNat (binom (k + j) k) * s.dom (k + j) * R.rpow (C.cabs w0) j) (N - k)) * R.rpow (C.cabs h) k := by
      intro k hk
      let S_N := finSumC (fun j => C.ofNat (binom (k + j) k) * s.coeff (k + j) * C.cpow w0 j) (N - k)
      let S_M := finSumC (fun j => C.ofNat (binom (k + j) k) * s.coeff (k + j) * C.cpow w0 j) (M - k)
      have htri : C.cabs S_N ≤ C.cabs S_M + C.cabs (S_M - S_N) := by
        have hid : S_N = S_M + -(S_M - S_N) := by
          simp only [C.sub_eq_add_neg]; rw [C.neg_add, C.neg_neg, ← C.add_assoc, C.add_neg_cancel, C.zero_add]
        conv => lhs; rw [hid]
        have h1 := C.cabs_add_le S_M (-(S_M - S_N))
        rwa [C.cabs_neg] at h1
      have hdiff_le : C.cabs (S_M - S_N) ≤
          finSumR (fun j => R.ofNat (binom (k + j) k) * s.dom (k + j) * R.rpow (C.cabs w0) j) (M - k) -
          finSumR (fun j => R.ofNat (binom (k + j) k) * s.dom (k + j) * R.rpow (C.cabs w0) j) (N - k) := by
        obtain ⟨p, hp⟩ : ∃ p, M - k = (N - k) + p := ⟨(M - k) - (N - k), by omega⟩
        unfold S_M S_N; rw [hp]
        clear hp
        induction p with
        | zero =>
          rw [Nat.add_zero, C.sub_eq_add_neg, C.add_neg_cancel, C.cabs_zero, R.sub_eq_add_neg, R.add_neg_cancel]
          exact R.le_refl 0
        | succ p ihp =>
          rw [Nat.add_succ, finSumC_succ, finSumR_succ]
          let A := finSumC (fun j => C.ofNat (binom (k + j) k) * s.coeff (k + j) * C.cpow w0 j) (N - k + p)
          let B := finSumC (fun j => C.ofNat (binom (k + j) k) * s.coeff (k + j) * C.cpow w0 j) (N - k)
          let T := C.ofNat (binom (k + (N - k + p)) k) * s.coeff (k + (N - k + p)) * C.cpow w0 (N - k + p)
          have hsub_eq : (A + T) - B = (A - B) + T := by
            simp only [C.sub_eq_add_neg]; rw [C.add_assoc A T (-B), C.add_comm T (-B), ← C.add_assoc A (-B) T]
          have hR_eq : (finSumR (fun j => R.ofNat (binom (k + j) k) * s.dom (k + j) * R.rpow (C.cabs w0) j) (N - k + p) +
                        R.ofNat (binom (k + (N - k + p)) k) * s.dom (k + (N - k + p)) * R.rpow (C.cabs w0) (N - k + p)) -
                       finSumR (fun j => R.ofNat (binom (k + j) k) * s.dom (k + j) * R.rpow (C.cabs w0) j) (N - k) =
                       (finSumR (fun j => R.ofNat (binom (k + j) k) * s.dom (k + j) * R.rpow (C.cabs w0) j) (N - k + p) -
                        finSumR (fun j => R.ofNat (binom (k + j) k) * s.dom (k + j) * R.rpow (C.cabs w0) j) (N - k)) +
                       R.ofNat (binom (k + (N - k + p)) k) * s.dom (k + (N - k + p)) * R.rpow (C.cabs w0) (N - k + p) := by
            simp only [R.sub_eq_add_neg]; rw [R.add_assoc, R.add_comm _ (-finSumR _ _), ← R.add_assoc]
          change C.cabs ((A + T) - B) ≤ _
          rw [hsub_eq, hR_eq]
          refine R.le_trans (C.cabs_add_le (A - B) T) (R.add_le_add ihp ?_)
          unfold T
          rw [C.cabs_mul, C.cabs_mul, C.cabs_cpow]
          unfold C.ofNat; rw [C.cabs_ofR, R.abs_of_nonneg (R.ofNat_nonneg _)]
          exact R.mul_le_mul_of_nonneg_right
            (R.mul_le_mul_of_nonneg_left (s.coeff_le _) (R.ofNat_nonneg _))
            (R.rpow_nonneg (C.cabs_nonneg w0) _)
      have hmul_tri := R.mul_le_mul_of_nonneg_right htri (R.rpow_nonneg (C.cabs_nonneg h) k)
      rw [R.right_distrib] at hmul_tri
      exact R.le_trans hmul_tri (R.add_le_add (hM M (Nat.le_refl M) k hk)
        (R.mul_le_mul_of_nonneg_right hdiff_le (R.rpow_nonneg (C.cabs_nonneg h) k)))
    have hsum_le : ∀ m, (∀ k, k < m → k < N) →
        finSumR (fun k => C.cabs (finSumC (fun j => C.ofNat (binom (k + j) k) * s.coeff (k + j) * C.cpow w0 j) (N - k)) * R.rpow (C.cabs h) k) m ≤
        finSumR (fun _ => ε / R.ofNat (N + 1)) m +
        finSumR (fun k => (finSumR (fun j => R.ofNat (binom (k + j) k) * s.dom (k + j) * R.rpow (C.cabs w0) j) (M - k) -
                           finSumR (fun j => R.ofNat (binom (k + j) k) * s.dom (k + j) * R.rpow (C.cabs w0) j) (N - k)) * R.rpow (C.cabs h) k) m := by
      intro m hm
      induction m with
      | zero => rw [finSumR_zero, finSumR_zero, finSumR_zero, R.add_zero]; exact R.le_refl 0
      | succ m ihm =>
        rw [finSumR_succ, finSumR_succ, finSumR_succ]
        have hstep := R.add_le_add (ihm (fun k hk => hm k (by omega))) (hterm_split m (hm m (by omega)))
        let A := finSumR (fun _ => ε / R.ofNat (N + 1)) m
        let B := finSumR (fun k => (finSumR (fun j => R.ofNat (binom (k + j) k) * s.dom (k + j) * R.rpow (C.cabs w0) j) (M - k) -
                 finSumR (fun j => R.ofNat (binom (k + j) k) * s.dom (k + j) * R.rpow (C.cabs w0) j) (N - k)) * R.rpow (C.cabs h) k) m
        let C1 := ε / R.ofNat (N + 1)
        let D1 := (finSumR (fun j => R.ofNat (binom (m + j) m) * s.dom (m + j) * R.rpow (C.cabs w0) j) (M - m) -
                   finSumR (fun j => R.ofNat (binom (m + j) m) * s.dom (m + j) * R.rpow (C.cabs w0) j) (N - m)) * R.rpow (C.cabs h) m
        have hre : (A + B) + (C1 + D1) = (A + C1) + (B + D1) := by
          calc (A + B) + (C1 + D1) = A + (B + (C1 + D1)) := R.add_assoc _ _ _
            _ = A + ((C1 + B) + D1) := by rw [← R.add_assoc B C1 D1, R.add_comm B C1]
            _ = (A + C1) + (B + D1) := by rw [R.add_assoc C1 B D1, ← R.add_assoc A C1]
        exact R.le_trans hstep (by rw [hre]; exact R.le_refl _)
    refine R.le_trans (hsum_le N (fun _ hk => hk)) (R.add_le_add ?_ ?_)
    · have hconst_sum : ∀ m, finSumR (fun _ => ε / R.ofNat (N + 1)) m = R.ofNat m * (ε / R.ofNat (N + 1)) := fun m => by
        induction m with
        | zero => rw [finSumR_zero]; change (0 : R) = 0 * _; rw [R.zero_mul]
        | succ m ihm =>
          rw [finSumR_succ, ihm, R.ofNat_add m 1, R.right_distrib]
          change _ + _ = _ + 1 * _; rw [R.one_mul]
      rw [hconst_sum N]
      have hle_N : R.ofNat N ≤ R.ofNat (N + 1) := R.ofNat_le_ofNat (Nat.le_succ N)
      have h1 := R.mul_le_mul_of_nonneg_right hle_N (R.le_of_lt (R.div_pos hε (R.ofNat_pos (Nat.succ_pos N))))
      have hN1_ne : R.ofNat (N + 1) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ R.ofNat_pos (Nat.succ_pos N))
      have hcancel : R.ofNat (N + 1) * (ε / R.ofNat (N + 1)) = ε := by
        rw [R.div_eq_mul_inv, R.mul_comm ε, ← R.mul_assoc, R.mul_inv_cancel hN1_ne, R.one_mul]
      rwa [hcancel] at h1
    · refine R.le_trans (finSumR_binom_tail_le s.dom s.dom_nonneg (C.cabs w0) (C.cabs h) (C.cabs_nonneg w0) (C.cabs_nonneg h) N M hNM) ?_
      have hca := hN1 M N (Nat.le_trans hN_ge1 hNM) hN_ge1
      exact R.le_of_lt (R.lt_of_le_of_lt (R.le_abs_self _) hca)
  have hdiffN := hN2 N hN_ge2
  have htri_final : C.cabs (s.eval (w0 + h)) ≤
      C.cabs (finSumC (fun n => s.coeff n * C.cpow (w0 + h) n) N) +
      C.cabs (finSumC (fun n => s.coeff n * C.cpow (w0 + h) n) N - s.eval (w0 + h)) := by
    let SN := finSumC (fun n => s.coeff n * C.cpow (w0 + h) n) N
    have hid : s.eval (w0 + h) = SN + -(SN - s.eval (w0 + h)) := by
      simp only [C.sub_eq_add_neg]; rw [C.neg_add, C.neg_neg, ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    conv => lhs; rw [hid]
    have h1 := C.cabs_add_le SN (-(SN - s.eval (w0 + h)))
    rwa [C.cabs_neg] at h1
  have hsum_lt : C.cabs (finSumC (fun n => s.coeff n * C.cpow (w0 + h) n) N) +
                 C.cabs (finSumC (fun n => s.coeff n * C.cpow (w0 + h) n) N - s.eval (w0 + h)) < (ε + ε) + ε :=
    R.lt_of_le_of_lt (R.add_le_add_right hSN_le _) (R.add_lt_add_left hdiffN (ε + ε))
  have hlt3 : C.cabs (s.eval (w0 + h)) < (ε + ε) + ε :=
    R.lt_of_le_of_lt htri_final hsum_lt
  have h3eq : (ε + ε) + ε = C.cabs (s.eval (w0 + h)) := by
    unfold ε
    have h3ne : R.ofNat 3 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ R.ofNat_pos (show 0 < 3 by decide))
    have h111 : (1 : R) + 1 + 1 = R.ofNat 3 := by
      change R.ofNat 1 + R.ofNat 1 + R.ofNat 1 = R.ofNat 3
      rw [← R.ofNat_add, ← R.ofNat_add]
    calc (C.cabs (s.eval (w0 + h)) / R.ofNat 3 + C.cabs (s.eval (w0 + h)) / R.ofNat 3) + C.cabs (s.eval (w0 + h)) / R.ofNat 3
        = ((1 : R) + 1 + 1) * (C.cabs (s.eval (w0 + h)) / R.ofNat 3) := by
          rw [R.right_distrib, R.right_distrib, R.one_mul]
      _ = R.ofNat 3 * (C.cabs (s.eval (w0 + h)) / R.ofNat 3) := by rw [h111]
      _ = C.cabs (s.eval (w0 + h)) := by
          rw [R.div_eq_mul_inv, R.mul_comm (C.cabs _), ← R.mul_assoc, R.mul_inv_cancel h3ne, R.one_mul]
  rw [h3eq] at hlt3
  exact R.lt_irrefl _ hlt3

-- Express psi(z) = e^z - e^{-z} + i e^{iz} - i e^{-iz} and gc c z = c * psi z + hFunc z as EntireSeries!
noncomputable def psi (z : C) : C := psiDeriv 0 z

theorem hasIterCDeriv_psi : HasIterCDeriv psi psiDeriv :=
  ⟨rfl, fun k z => hasIterCDeriv_phi.2 (k + 1) z⟩

noncomputable def psiSeries : EntireSeries :=
  ((expSeries.add ((expSeries.comp_mul (-1)).const_mul (-1))).add
    ((expSeries.comp_mul C.I).const_mul C.I)).add
    ((expSeries.comp_mul (-C.I)).const_mul (-C.I))

theorem psiSeries_eval (z : C) : psiSeries.eval z = psi z := by
  unfold psiSeries psi psiDeriv phiDeriv
  rw [EntireSeries.eval_add, EntireSeries.eval_add, EntireSeries.eval_add,
      EntireSeries.eval_const_mul, EntireSeries.eval_const_mul, EntireSeries.eval_const_mul,
      EntireSeries.eval_comp_mul, EntireSeries.eval_comp_mul, EntireSeries.eval_comp_mul]
  have h1 : C.cpow (-1 : C) 1 = -1 := by rw [C.cpow_succ, C.cpow_zero, C.one_mul]
  have h2 : C.cpow C.I 1 = C.I := by rw [C.cpow_succ, C.cpow_zero, C.one_mul]
  have h3 : C.cpow (-C.I) 1 = -C.I := by rw [C.cpow_succ, C.cpow_zero, C.one_mul]
  have hneg : (-1 : C) * z = -z := by rw [C.neg_mul, C.one_mul]
  rw [h1, h2, h3, hneg]
  rfl

noncomputable def gc (c : C) (z : C) : C := c * psi z + hFunc z
noncomputable def gcDeriv (c : C) (k : Nat) (z : C) : C := c * psiDeriv k z + hDeriv k z

theorem hasIterCDeriv_gc (c : C) : HasIterCDeriv (gc c) (gcDeriv c) :=
  HasIterCDeriv.add (HasIterCDeriv.const_mul c hasIterCDeriv_psi) hasIterCDeriv_h

noncomputable def gcSeries (c : C) : EntireSeries :=
  (psiSeries.const_mul c).add (PSeries.const_mul (C.ofR (R.inv (R.ofNat 25))))

theorem gcSeries_eval (c : C) (z : C) : (gcSeries c).eval z = gc c z := by
  unfold gcSeries gc hFunc
  rw [EntireSeries.eval_add, EntireSeries.eval_const_mul, EntireSeries.eval_const_mul, psiSeries_eval]

theorem gcSeries_iterDeriv_eval (c : C) (k : Nat) (z : C) :
    ((gcSeries c).iterDeriv k).eval z = gcDeriv c k z := by
  have h1 := (gcSeries c).hasIterCDeriv_eval
  have hfun : (gcSeries c).eval = gc c := funext (gcSeries_eval c)
  rw [hfun] at h1
  exact HasIterCDeriv.unique h1 (hasIterCDeriv_gc c) k z

theorem gc_eq_zero_of_all_deriv_zero (c : C) (w0 : C)
    (hzero : ∀ k : Nat, gcDeriv c k w0 = 0) : ∀ w : C, gc c w = 0 := by
  intro w
  rw [← gcSeries_eval c w]
  exact (gcSeries c).eq_zero_of_all_deriv_zero w0 (fun k => by rw [gcSeries_iterDeriv_eval c k w0]; exact hzero k) w

/-! ### 8.2: Uniform Bound on `hDeriv m z / m!` for All `m : Nat` -/

theorem rpow_one_eq (k : Nat) : R.rpow 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ihk => rw [R.rpow_succ, ihk, R.mul_one]

theorem R.abs_of_nonpos {x : R} (hx : x ≤ 0) : R.abs x = -x := by
  have hnn : 0 ≤ -x := by
    have := R.neg_le_neg hx; rwa [R.neg_zero] at this
  rw [← R.abs_neg, R.abs_of_nonneg hnn]

theorem R.ofNat_lt_ofNat {a b : Nat} (h : a < b) : R.ofNat a < R.ofNat b := by
  have hdiff : b = a + (b - a) := by omega
  have hpos : 0 < R.ofNat (b - a) := R.ofNat_pos (by omega)
  rw [hdiff, R.ofNat_add]
  have := R.add_lt_add_left hpos (R.ofNat a)
  rwa [R.add_zero] at this

theorem R.add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [R.add_comm a c, R.add_comm b c]; exact R.add_lt_add_left h c

theorem R.mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]

theorem C.add_left_comm (a b c : C) : a + (b + c) = b + (a + c) := by
  rw [← C.add_assoc, C.add_comm a b, C.add_assoc]

theorem HasCDerivAt.mul {f g : C → C} {f' g' z : C}
    (hf : HasCDerivAt f f' z) (hg : HasCDerivAt g g' z) :
    HasCDerivAt (fun w => f w * g w) (f' * g z + f z * g') z := by
  intro ε hε
  have hM1_pos : 0 < C.cabs (g z) + 1 := R.lt_of_le_of_lt (C.cabs_nonneg _) (by
    have := R.add_lt_add_left R.zero_lt_one (C.cabs (g z)); rwa [R.add_zero] at this)
  have hM2_pos : 0 < C.cabs (f z) + 1 := R.lt_of_le_of_lt (C.cabs_nonneg _) (by
    have := R.add_lt_add_left R.zero_lt_one (C.cabs (f z)); rwa [R.add_zero] at this)
  have hM3_pos : 0 < C.cabs g' + 1 := R.lt_of_le_of_lt (C.cabs_nonneg _) (by
    have := R.add_lt_add_left R.zero_lt_one (C.cabs g'); rwa [R.add_zero] at this)
  have h3pos : (0 : R) < R.ofNat 3 := R.ofNat_pos (show 0 < 3 by decide)
  let ε3 := ε / R.ofNat 3
  have hε3 : 0 < ε3 := R.div_pos hε h3pos
  rcases hf (ε3 / (C.cabs (g z) + 1)) (R.div_pos hε3 hM1_pos) with ⟨δ1, hδ1, hd1⟩
  rcases hg (ε3 / (C.cabs (f z) + 1)) (R.div_pos hε3 hM2_pos) with ⟨δ2, hδ2, hd2⟩
  rcases hf.continuous (ε3 / (C.cabs g' + 1)) (R.div_pos hε3 hM3_pos) with ⟨δ3, hδ3, hc3⟩
  rcases hg 1 R.zero_lt_one with ⟨δ4, hδ4, hd4⟩
  -- Wait: also need |(f w - f z) * (g w - g z)| ≤ ε3 * |w - z|, using |g w - g z| ≤ (|g'| + 1) * |w - z|!
  have hmin2 : ∀ a b : R, 0 < a → 0 < b → ∃ m : R, 0 < m ∧ m ≤ a ∧ m ≤ b := fun a b ha hb => by
    rcases R.le_total a b with h | h
    · exact ⟨a, ha, R.le_refl a, h⟩
    · exact ⟨b, hb, h, R.le_refl b⟩
  rcases hmin2 δ1 δ2 hδ1 hδ2 with ⟨m12, hm12, h12a, h12b⟩
  rcases hmin2 δ3 δ4 hδ3 hδ4 with ⟨m34, hm34, h34a, h34b⟩
  rcases hmin2 m12 m34 hm12 hm34 with ⟨δ, hδ, hda, hdb⟩
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have hw1 : C.cabs (w - z) < δ1 := R.lt_of_lt_of_le hw (R.le_trans hda h12a)
  have hw2 : C.cabs (w - z) < δ2 := R.lt_of_lt_of_le hw (R.le_trans hda h12b)
  have hw3 : C.cabs (w - z) < δ3 := R.lt_of_lt_of_le hw (R.le_trans hdb h34a)
  have hw4 : C.cabs (w - z) < δ4 := R.lt_of_lt_of_le hw (R.le_trans hdb h34b)
  -- Algebraic identity:
  -- f w * g w - f z * g z - (f' * g z + f z * g') * (w - z)
  --   = (f w - f z - f' * (w - z)) * g z + f z * (g w - g z - g' * (w - z)) + (f w - f z) * (g w - g z)
  have hid : f w * g w - f z * g z - (f' * g z + f z * g') * (w - z) =
      (f w - f z - f' * (w - z)) * g z + f z * (g w - g z - g' * (w - z)) + (f w - f z) * (g w - g z) := by
    have hD : (f' * g z) * (w - z) = (f' * (w - z)) * g z := by
      rw [C.mul_assoc f', C.mul_comm (g z) (w - z), ← C.mul_assoc f']
    have hF1 : (f z * g') * (w - z) = f z * (g' * (w - z)) := C.mul_assoc _ _ _
    rw [C.right_distrib (f' * g z) (f z * g') (w - z), hD, hF1]
    simp only [C.sub_eq_add_neg]
    rw [C.right_distrib (f w + -f z) (-(f' * (w + -z))) (g z), C.right_distrib (f w) (-f z) (g z), C.neg_mul, C.neg_mul]
    rw [C.left_distrib (f z) (g w + -g z) (-(g' * (w + -z))), C.left_distrib (f z) (g w) (-g z), C.mul_neg, C.mul_neg]
    rw [C.left_distrib (f w + -f z) (g w) (-g z), C.right_distrib (f w) (-f z) (g w), C.right_distrib (f w) (-f z) (-g z),
        C.neg_mul, C.mul_neg, C.neg_mul, C.mul_neg, C.neg_neg]
    rw [C.neg_add]
    let A := f w * g z; let B := f z * g z; let D := f' * (w + -z) * g z
    let E := f z * g w; let F1 := f z * (g' * (w + -z)); let G := f w * g w
    change G + -B + (-D + -F1) = (A + -B + -D) + (E + -B + -F1) + ((G + -E) + (-A + B))
    have hR1 : (A + -B + -D) + ((G + -E) + (-A + B)) = G + -E + -D := by
      calc (A + -B + -D) + ((G + -E) + (-A + B))
          = (A + -A) + (-B + B) + (G + -E + -D) := by
            simp only [C.add_assoc, C.add_comm, C.add_left_comm]
        _ = G + -E + -D := by rw [C.add_neg_cancel, C.neg_add_cancel, C.add_zero, C.zero_add]
    calc G + -B + (-D + -F1)
        = (E + -E) + (G + -B + (-D + -F1)) := by rw [C.add_neg_cancel, C.zero_add]
      _ = (G + -E + -D) + (E + -B + -F1) := by simp only [C.add_assoc, C.add_comm, C.add_left_comm]
      _ = ((A + -B + -D) + ((G + -E) + (-A + B))) + (E + -B + -F1) := by rw [hR1]
      _ = (A + -B + -D) + (E + -B + -F1) + ((G + -E) + (-A + B)) := by
          rw [C.add_assoc, C.add_comm ((G + -E) + (-A + B)), ← C.add_assoc]
  rw [hid]
  have h1 : C.cabs ((f w - f z - f' * (w - z)) * g z) ≤ ε3 * C.cabs (w - z) := by
    rw [C.cabs_mul]
    have ha := R.mul_le_mul_of_nonneg_right (hd1 w hw1) (C.cabs_nonneg (g z))
    have hb : C.cabs (g z) ≤ C.cabs (g z) + 1 := by
      have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (C.cabs (g z)); rwa [R.add_zero] at this
    have hc := R.mul_le_mul_of_nonneg_left hb (R.mul_nonneg (R.le_of_lt (R.div_pos hε3 hM1_pos)) (C.cabs_nonneg (w - z)))
    have hM1_ne : C.cabs (g z) + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hM1_pos)
    have hcancel : ε3 / (C.cabs (g z) + 1) * C.cabs (w - z) * (C.cabs (g z) + 1) = ε3 * C.cabs (w - z) := by
      rw [R.div_eq_mul_inv, R.mul_assoc ε3, R.mul_comm (R.inv _), ← R.mul_assoc ε3,
          R.mul_assoc (ε3 * C.cabs (w - z)), R.mul_comm (R.inv _), R.mul_inv_cancel hM1_ne, R.mul_one]
    exact R.le_trans ha (by rwa [hcancel] at hc)
  have h2 : C.cabs (f z * (g w - g z - g' * (w - z))) ≤ ε3 * C.cabs (w - z) := by
    rw [C.cabs_mul]
    have ha := R.mul_le_mul_of_nonneg_left (hd2 w hw2) (C.cabs_nonneg (f z))
    have hb : C.cabs (f z) ≤ C.cabs (f z) + 1 := by
      have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (C.cabs (f z)); rwa [R.add_zero] at this
    have hc := R.mul_le_mul_of_nonneg_right hb (R.mul_nonneg (R.le_of_lt (R.div_pos hε3 hM2_pos)) (C.cabs_nonneg (w - z)))
    have hM2_ne : C.cabs (f z) + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hM2_pos)
    have hcancel : (C.cabs (f z) + 1) * (ε3 / (C.cabs (f z) + 1) * C.cabs (w - z)) = ε3 * C.cabs (w - z) := by
      rw [R.div_eq_mul_inv, ← R.mul_assoc (C.cabs (f z) + 1), ← R.mul_assoc (C.cabs (f z) + 1),
          R.mul_comm (C.cabs (f z) + 1) ε3, R.mul_assoc ε3, R.mul_inv_cancel hM2_ne, R.mul_one]
    exact R.le_trans ha (by rwa [hcancel] at hc)
  have h3 : C.cabs ((f w - f z) * (g w - g z)) ≤ ε3 * C.cabs (w - z) := by
    rw [C.cabs_mul]
    have hgw : C.cabs (g w - g z) ≤ (C.cabs g' + 1) * C.cabs (w - z) := by
      have htri : C.cabs (g w - g z) ≤ C.cabs (g w - g z - g' * (w - z)) + C.cabs (g' * (w - z)) := by
        have h' : g w - g z = (g w - g z - g' * (w - z)) + g' * (w - z) := by
          simp only [C.sub_eq_add_neg]; rw [C.add_assoc, C.neg_add_cancel, C.add_zero]
        conv => lhs; rw [h']
        exact C.cabs_add_le _ _
      have hb4 := hd4 w hw4; rw [R.one_mul] at hb4
      rw [C.cabs_mul] at htri
      have hsum := R.add_le_add_right hb4 (C.cabs g' * C.cabs (w - z))
      have hfac : C.cabs (w - z) + C.cabs g' * C.cabs (w - z) = (C.cabs g' + 1) * C.cabs (w - z) := by
        rw [R.right_distrib, R.one_mul, R.add_comm]
      rw [hfac] at hsum
      exact R.le_trans htri hsum
    have hfw := R.le_of_lt (hc3 w hw3)
    have hmul := R.le_trans (R.mul_le_mul_of_nonneg_right hfw (C.cabs_nonneg (g w - g z)))
      (R.mul_le_mul_of_nonneg_left hgw (R.le_of_lt (R.div_pos hε3 hM3_pos)))
    have hM3_ne : C.cabs g' + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hM3_pos)
    have hcancel : ε3 / (C.cabs g' + 1) * ((C.cabs g' + 1) * C.cabs (w - z)) = ε3 * C.cabs (w - z) := by
      rw [R.div_eq_mul_inv, R.mul_assoc ε3, ← R.mul_assoc (R.inv _), R.mul_comm (R.inv _),
          R.mul_inv_cancel hM3_ne, R.one_mul]
    rwa [hcancel] at hmul
  have htri := R.le_trans (C.cabs_add_le _ _)
    (R.add_le_add (R.le_trans (C.cabs_add_le _ _) (R.add_le_add h1 h2)) h3)
  have h3eq : ε3 * C.cabs (w - z) + ε3 * C.cabs (w - z) + ε3 * C.cabs (w - z) = ε * C.cabs (w - z) := by
    have h3ne : R.ofNat 3 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ h3pos)
    have h111 : (1 : R) + 1 + 1 = R.ofNat 3 := by
      change R.ofNat 1 + R.ofNat 1 + R.ofNat 1 = R.ofNat 3; rw [← R.ofNat_add, ← R.ofNat_add]
    rw [← R.right_distrib, ← R.right_distrib]
    have hε3_sum : ε3 + ε3 + ε3 = ε := by
      unfold ε3
      calc ε / R.ofNat 3 + ε / R.ofNat 3 + ε / R.ofNat 3
          = ((1 : R) + 1 + 1) * (ε / R.ofNat 3) := by rw [R.right_distrib, R.right_distrib, R.one_mul]
        _ = R.ofNat 3 * (ε / R.ofNat 3) := by rw [h111]
        _ = ε := by rw [R.div_eq_mul_inv, R.mul_comm ε, ← R.mul_assoc, R.mul_inv_cancel h3ne, R.one_mul]
    rw [hε3_sum]
  rwa [h3eq] at htri

theorem finSumR_mul_right (f : Nat → R) (c : R) (N : Nat) :
    finSumR (fun k => f k * c) N = finSumR f N * c := by
  induction N with
  | zero => rw [finSumR_zero, finSumR_zero, R.zero_mul]
  | succ k ihk => rw [finSumR_succ, finSumR_succ, ihk, R.right_distrib]

theorem rpow_two_eq (k : Nat) : R.rpow 2 k = R.ofNat (2 ^ k) := by
  induction k with
  | zero => rfl
  | succ k ihk => rw [R.rpow_succ, Nat.pow_succ, R.ofNat_mul, ihk]; rfl

theorem h_deriv_bound_all (z : C) (m : Nat) :
    C.cabs (hDeriv m z) / R.ofNat (fact m) ≤
      R.inv (R.ofNat 25) * R.inv (R.ofNat (2 ^ m)) * rexp ((C.cabs z + 2) / R.ofNat 7) := by
  let r := C.cabs z
  have hr0 : 0 ≤ r := C.cabs_nonneg z
  have hfm_pos : (0 : R) < R.ofNat (fact m) := R.ofNat_pos (fact_pos m)
  have hfm_ne : R.ofNat (fact m) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hfm_pos)
  have h2m_pos : (0 : R) < R.ofNat (2 ^ m) := R.ofNat_pos (Nat.pow_pos (a := 2) (n := m) (show 0 < 2 by decide))
  have h2m_ne : R.ofNat (2 ^ m) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ h2m_pos)
  have hP_bd : C.cabs ((PSeries.iterDeriv m).eval z) / R.ofNat (fact m) ≤
      R.inv (R.ofNat (2 ^ m)) * rexp ((r + 2) / R.ofNat 7) := by
    have hsum_le : ∀ N, finSumR (fun n => (PSeries.iterDeriv m).dom n * R.rpow r n) N / R.ofNat (fact m) ≤
        R.inv (R.ofNat (2 ^ m)) * rexp ((r + 2) / R.ofNat 7) := by
      intro N
      have hterm_le : ∀ n, (PSeries.iterDeriv m).dom n * R.rpow r n * R.ofNat (2 ^ m) ≤
          R.ofNat (fact m) * (bLim (n + m) * R.rpow (r + 2) (n + m)) := by
        intro n
        have hfn_pos : (0 : R) < R.ofNat (fact n) := R.ofNat_pos (fact_pos n)
        have hfn_ne : R.ofNat (fact n) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hfn_pos)
        have hbinom_le : R.ofNat (binom (n + m) m) * R.rpow r n * R.ofNat (2 ^ m) ≤ R.rpow (r + 2) (n + m) := by
          have hr2 : R.rpow (r + 2) (n + m) =
              finSumR (fun k => R.ofNat (binom (n + m) k) * R.rpow 2 k * R.rpow r (n + m - k)) (n + m + 1) := by
            have hc := congrArg C.re (cpow_add_binom (C.ofR 2) (C.ofR r) (n + m))
            have hcp : ∀ x : R, ∀ k : Nat, C.cpow (C.ofR x) k = C.ofR (R.rpow x k) := fun x k => by
              induction k with
              | zero => rfl
              | succ k ihk => rw [C.cpow_succ, R.rpow_succ, ihk, C.ofR_mul]
            rw [← C.ofR_add, R.add_comm 2 r, hcp (r + 2) (n + m)] at hc
            change R.rpow (r + 2) (n + m) = _ at hc
            rw [hc]
            have hre : ∀ K, (finSumC (fun k => C.ofNat (binom (n + m) k) * C.cpow (C.ofR 2) k * C.cpow (C.ofR r) (n + m - k)) K).re =
                finSumR (fun k => R.ofNat (binom (n + m) k) * R.rpow 2 k * R.rpow r (n + m - k)) K := fun K => by
              induction K with
              | zero => rfl
              | succ K ihK =>
                rw [finSumC_succ, finSumR_succ]
                change (finSumC _ K).re + (C.ofNat (binom (n + m) K) * C.cpow (C.ofR 2) K * C.cpow (C.ofR r) (n + m - K)).re = _
                rw [ihK, hcp 2 K, hcp r (n + m - K)]; unfold C.ofNat; rw [← C.ofR_mul, ← C.ofR_mul]; rfl
            exact hre (n + m + 1)
          rw [hr2]
          have hpick : ∀ K, ∀ f : Nat → R, (∀ k, 0 ≤ f k) → ∀ j, j < K → f j ≤ finSumR f K := fun K f hf j hj => by
            induction K with
            | zero => omega
            | succ K ihK =>
              rw [finSumR_succ]
              by_cases hjK : j < K
              · exact R.le_trans (ihK hjK) (by have := R.add_le_add_left (hf K) (finSumR f K); rwa [R.add_zero] at this)
              · have hjeq : j = K := by omega
                subst hjeq
                have hnn : 0 ≤ finSumR f j := finSumR_nonneg hf j
                have := R.add_le_add_right hnn (f j); rwa [R.zero_add] at this
          have hterm_eq : R.ofNat (binom (n + m) m) * R.rpow r n * R.ofNat (2 ^ m) =
              R.ofNat (binom (n + m) m) * R.rpow 2 m * R.rpow r (n + m - m) := by
            rw [Nat.add_sub_cancel, rpow_two_eq m, R.mul_assoc, R.mul_comm (R.rpow r n), ← R.mul_assoc]
          rw [hterm_eq]
          exact hpick (n + m + 1) _ (fun k => R.mul_nonneg (R.mul_nonneg (R.ofNat_nonneg _) (R.rpow_nonneg (R.ofNat_nonneg 2) k)) (R.rpow_nonneg hr0 _)) m (by omega)
        have hdom_eq : (PSeries.iterDeriv m).dom n = R.ofNat (fact m) * R.ofNat (binom (n + m) m) * bLim (n + m) := by
          have h1 := iterDeriv_dom_eq PSeries m n
          have hbf : R.ofNat (fact m) * R.ofNat (binom (n + m) m) * R.ofNat (fact n) = R.ofNat (fact (n + m)) := by
            rw [← R.ofNat_mul, ← R.ofNat_mul]
            have h := binom_fact (n + m) m (by omega)
            rw [Nat.add_sub_cancel] at h
            have hnat : fact m * binom (n + m) m * fact n = fact (n + m) := by
              calc fact m * binom (n + m) m * fact n = binom (n + m) m * fact m * fact n := by rw [Nat.mul_comm (fact m)]
                _ = fact (n + m) := h
            rw [hnat]
          have h2 : (PSeries.iterDeriv m).dom n * R.ofNat (fact n) =
                    (R.ofNat (fact m) * R.ofNat (binom (n + m) m) * bLim (n + m)) * R.ofNat (fact n) := by
            change (PSeries.iterDeriv m).dom n * R.ofNat (fact n) = _
            rw [h1]
            change R.ofNat (fact (n + m)) * bLim (n + m) = _
            calc R.ofNat (fact (n + m)) * bLim (n + m)
                = (R.ofNat (fact m) * R.ofNat (binom (n + m) m) * R.ofNat (fact n)) * bLim (n + m) := by rw [hbf]
              _ = (R.ofNat (fact m) * R.ofNat (binom (n + m) m) * bLim (n + m)) * R.ofNat (fact n) := by
                  rw [R.mul_assoc (R.ofNat (fact m) * _), R.mul_comm (R.ofNat (fact n)), ← R.mul_assoc]
          have hmul := congrArg (· * R.inv (R.ofNat (fact n))) h2
          rw [R.mul_assoc, R.mul_assoc, R.mul_inv_cancel hfn_ne, R.mul_one, R.mul_one] at hmul
          exact hmul
        rw [hdom_eq]
        have hre : R.ofNat (fact m) * R.ofNat (binom (n + m) m) * bLim (n + m) * R.rpow r n * R.ofNat (2 ^ m) =
                   R.ofNat (fact m) * (bLim (n + m) * (R.ofNat (binom (n + m) m) * R.rpow r n * R.ofNat (2 ^ m))) := by
          calc R.ofNat (fact m) * R.ofNat (binom (n + m) m) * bLim (n + m) * R.rpow r n * R.ofNat (2 ^ m)
              = R.ofNat (fact m) * (R.ofNat (binom (n + m) m) * bLim (n + m) * R.rpow r n * R.ofNat (2 ^ m)) := by
                simp only [R.mul_assoc]
            _ = R.ofNat (fact m) * (bLim (n + m) * (R.ofNat (binom (n + m) m) * R.rpow r n * R.ofNat (2 ^ m))) := by
                congr 1
                calc R.ofNat (binom (n + m) m) * bLim (n + m) * R.rpow r n * R.ofNat (2 ^ m)
                    = bLim (n + m) * R.ofNat (binom (n + m) m) * R.rpow r n * R.ofNat (2 ^ m) := by rw [R.mul_comm (R.ofNat (binom (n + m) m))]
                  _ = bLim (n + m) * (R.ofNat (binom (n + m) m) * R.rpow r n * R.ofNat (2 ^ m)) := by simp only [R.mul_assoc]
        rw [hre]
        exact R.mul_le_mul_of_nonneg_left (R.mul_le_mul_of_nonneg_left hbinom_le (bLim_nonneg (n + m))) (R.ofNat_nonneg (fact m))
      have hsum1 := finSumR_le_finSumR hterm_le N
      have hL : finSumR (fun n => (PSeries.iterDeriv m).dom n * R.rpow r n * R.ofNat (2 ^ m)) N =
                finSumR (fun n => (PSeries.iterDeriv m).dom n * R.rpow r n) N * R.ofNat (2 ^ m) :=
        finSumR_mul_right (fun n => (PSeries.iterDeriv m).dom n * R.rpow r n) (R.ofNat (2 ^ m)) N
      have hR : finSumR (fun n => R.ofNat (fact m) * (bLim (n + m) * R.rpow (r + 2) (n + m))) N =
                R.ofNat (fact m) * finSumR (fun n => bLim (n + m) * R.rpow (r + 2) (n + m)) N :=
        finSumR_mul_left (R.ofNat (fact m)) (fun n => bLim (n + m) * R.rpow (r + 2) (n + m)) N
      rw [hL, hR] at hsum1
      have hshift_le : finSumR (fun n => bLim (n + m) * R.rpow (r + 2) (n + m)) N ≤
                       finSumR (fun k => bLim k * R.rpow (r + 2) k) (N + m) := by
        have hnn : ∀ k, 0 ≤ bLim k * R.rpow (r + 2) k := fun k =>
          R.mul_nonneg (bLim_nonneg k) (R.rpow_nonneg (by
            have := R.add_le_add hr0 (R.ofNat_nonneg 2); rwa [R.add_zero] at this) k)
        have hsplit : ∀ K, finSumR (fun k => bLim k * R.rpow (r + 2) k) (K + m) =
            finSumR (fun k => bLim k * R.rpow (r + 2) k) m + finSumR (fun n => bLim (n + m) * R.rpow (r + 2) (n + m)) K := fun K => by
          induction K with
          | zero => rw [Nat.zero_add, finSumR_zero, R.add_zero]
          | succ K ihK =>
            have hidx : K + 1 + m = (K + m) + 1 := by omega
            rw [hidx, finSumR_succ, ihK, finSumR_succ, R.add_assoc]
        rw [hsplit N]
        have hnn_m : 0 ≤ finSumR (fun k => bLim k * R.rpow (r + 2) k) m := finSumR_nonneg hnn m
        have := R.add_le_add_right hnn_m (finSumR (fun n => bLim (n + m) * R.rpow (r + 2) (n + m)) N)
        rwa [R.zero_add] at this
      have hbLim_bd : finSumR (fun k => bLim k * R.rpow (r + 2) k) (N + m) ≤ rexp ((r + 2) / R.ofNat 7) :=
        PSeries.bound_spec (r + 2) (by have := R.add_le_add hr0 (R.ofNat_nonneg 2); rwa [R.add_zero] at this) (N + m)
      have hcomb := R.le_trans hsum1 (R.mul_le_mul_of_nonneg_left (R.le_trans hshift_le hbLim_bd) (R.ofNat_nonneg (fact m)))
      have hmul_inv := R.mul_le_mul_of_nonneg_right
        (R.mul_le_mul_of_nonneg_left hcomb (R.le_of_lt (R.inv_pos hfm_pos)))
        (R.le_of_lt (R.inv_pos h2m_pos))
      have hLHS : R.inv (R.ofNat (fact m)) * (finSumR (fun n => (PSeries.iterDeriv m).dom n * R.rpow r n) N * R.ofNat (2 ^ m)) * R.inv (R.ofNat (2 ^ m)) =
                  finSumR (fun n => (PSeries.iterDeriv m).dom n * R.rpow r n) N / R.ofNat (fact m) := by
        rw [R.mul_assoc (R.inv (R.ofNat (fact m))), R.mul_assoc _ (R.ofNat (2 ^ m)),
            R.mul_inv_cancel h2m_ne, R.mul_one, R.mul_comm, ← R.div_eq_mul_inv]
      have hRHS : R.inv (R.ofNat (fact m)) * (R.ofNat (fact m) * rexp ((r + 2) / R.ofNat 7)) * R.inv (R.ofNat (2 ^ m)) =
                  R.inv (R.ofNat (2 ^ m)) * rexp ((r + 2) / R.ofNat 7) := by
        rw [R.inv_mul_cancel_left hfm_ne, R.mul_comm]
      rwa [hLHS, hRHS] at hmul_inv
    have hbd_eval : C.cabs ((PSeries.iterDeriv m).eval z) / R.ofNat (fact m) ≤
        R.inv (R.ofNat (2 ^ m)) * rexp ((r + 2) / R.ofNat 7) := by
      have htend : R.TendstoR (fun N => C.cabs (finSumC (fun n => (PSeries.iterDeriv m).coeff n * C.cpow z n) N) / R.ofNat (fact m))
                              (C.cabs ((PSeries.iterDeriv m).eval z) / R.ofNat (fact m)) := by
        have h1 := R.tendstoR_mul (C.tendstoC_cabs ((PSeries.iterDeriv m).tendsto_eval z)) (R.tendstoR_const (R.inv (R.ofNat (fact m))))
        exact h1
      apply R.tendstoR_le htend (R.tendstoR_const _)
      intro N
      have htri : C.cabs (finSumC (fun n => (PSeries.iterDeriv m).coeff n * C.cpow z n) N) ≤
                  finSumR (fun n => (PSeries.iterDeriv m).dom n * R.rpow r n) N := by
        induction N with
        | zero => rw [finSumC_zero, finSumR_zero, C.cabs_zero]; exact R.le_refl 0
        | succ k ihk =>
          rw [finSumC_succ, finSumR_succ]
          refine R.le_trans (C.cabs_add_le _ _) (R.add_le_add ihk ?_)
          rw [C.cabs_mul, C.cabs_cpow]
          exact R.mul_le_mul_of_nonneg_right ((PSeries.iterDeriv m).coeff_le k) (R.rpow_nonneg hr0 k)
      exact R.le_trans (R.mul_le_mul_of_nonneg_right htri (R.le_of_lt (R.inv_pos hfm_pos))) (hsum_le N)
    exact hbd_eval
  unfold hDeriv
  rw [C.cabs_mul, C.cabs_ofR, R.abs_of_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 25 by decide)))),
      R.div_eq_mul_inv, R.mul_assoc]
  have h1 := R.mul_le_mul_of_nonneg_left hP_bd (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 25 by decide))))
  rw [R.div_eq_mul_inv] at h1
  rwa [R.mul_assoc]

-- Helper: C.cabs z ≤ 2 * max(|z.re|, |z.im|)
theorem cabs_le_two_max (z : C) : C.cabs z ≤ 2 * R.max (R.abs z.re) (R.abs z.im) := by
  let M := R.max (R.abs z.re) (R.abs z.im)
  have hM0 : 0 ≤ M := R.le_trans (R.abs_nonneg z.re) (R.le_max_left _ _)
  have hre : R.abs z.re ≤ M := R.le_max_left _ _
  have him : R.abs z.im ≤ M := R.le_max_right _ _
  have hsq : C.normSq z ≤ (2 * M) * (2 * M) := by
    unfold C.normSq
    have h1 : z.re * z.re ≤ M * M := by
      have habs : z.re * z.re = R.abs z.re * R.abs z.re := by
        rcases R.le_total 0 z.re with h | h
        · rw [R.abs_of_nonneg h]
        · rw [R.abs_of_nonpos h, R.neg_mul, R.mul_neg, R.neg_neg]
      rw [habs]
      exact R.le_trans (R.mul_le_mul_of_nonneg_right hre (R.abs_nonneg z.re))
                       (R.mul_le_mul_of_nonneg_left hre hM0)
    have h2 : z.im * z.im ≤ M * M := by
      have habs : z.im * z.im = R.abs z.im * R.abs z.im := by
        rcases R.le_total 0 z.im with h | h
        · rw [R.abs_of_nonneg h]
        · rw [R.abs_of_nonpos h, R.neg_mul, R.mul_neg, R.neg_neg]
      rw [habs]
      exact R.le_trans (R.mul_le_mul_of_nonneg_right him (R.abs_nonneg z.im))
                       (R.mul_le_mul_of_nonneg_left him hM0)
    have h2M : M * M + M * M ≤ (2 * M) * (2 * M) := by
      have h11 : (2 : R) = 1 + 1 := by change R.ofNat (1 + 1) = 1 + 1; rw [R.ofNat_add]; rfl
      have h2m : 2 * M = M + M := by rw [h11, R.right_distrib, R.one_mul]
      have h4 : (2 * M) * (2 * M) = (M * M + M * M) + (M * M + M * M) := by
        rw [h2m, R.left_distrib, R.right_distrib]
      rw [h4]
      have hnn : 0 ≤ M * M + M * M := by
        have := R.add_le_add (R.mul_nonneg hM0 hM0) (R.mul_nonneg hM0 hM0); rwa [R.add_zero] at this
      have := R.add_le_add_left hnn (M * M + M * M); rwa [R.add_zero] at this
    exact R.le_trans (R.add_le_add h1 h2) h2M
  unfold C.cabs
  have hsqrt := R.sqrt_le_sqrt (C.normSq_nonneg z) hsq
  have hsq2 : R.sqrt ((2 * M) * (2 * M)) = 2 * M :=
    R.sqrt_sq (R.mul_nonneg (R.ofNat_nonneg 2) hM0)
  rw [hsq2] at hsqrt
  exact hsqrt

theorem h_deriv_bound_max (z : C) (m : Nat) :
    C.cabs (hDeriv m z) / R.ofNat (fact m) ≤
      R.inv (R.ofNat 25) * rexp ((2 * R.max (R.abs z.re) (R.abs z.im) + 2) / R.ofNat 7) := by
  have h1 := h_deriv_bound_all z m
  have h2m_ge1 : (1 : R) ≤ R.ofNat (2 ^ m) := R.ofNat_le_ofNat (Nat.pow_pos (a := 2) (n := m) (show 0 < 2 by decide))
  have hinv_le1 : R.inv (R.ofNat (2 ^ m)) ≤ 1 := by
    have hi := R.inv_le_inv R.zero_lt_one h2m_ge1
    have hi1 : R.inv 1 = 1 := by
      have h := R.mul_inv_cancel (show (1 : R) ≠ 0 from fun h0 => R.lt_irrefl 0 (h0 ▸ R.zero_lt_one))
      rwa [R.one_mul] at h
    rwa [hi1] at hi
  have hexp_le : rexp ((C.cabs z + 2) / R.ofNat 7) ≤ rexp ((2 * R.max (R.abs z.re) (R.abs z.im) + 2) / R.ofNat 7) :=
    rexp_le_rexp (R.mul_le_mul_of_nonneg_right (R.add_le_add_right (cabs_le_two_max z) 2)
      (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 7 by decide)))))
  have hstep1 : R.inv (R.ofNat (2 ^ m)) * rexp ((C.cabs z + 2) / R.ofNat 7) ≤
                rexp ((2 * R.max (R.abs z.re) (R.abs z.im) + 2) / R.ofNat 7) := by
    have ha := R.mul_le_mul_of_nonneg_right hinv_le1 (R.le_of_lt (rexp_pos ((C.cabs z + 2) / R.ofNat 7)))
    rw [R.one_mul] at ha
    exact R.le_trans ha hexp_le
  rw [R.mul_assoc] at h1
  exact R.le_trans h1 (R.mul_le_mul_of_nonneg_left hstep1 (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 25 by decide)))))

/-! ### 8.3: Exterior Domination for `gc c` (`c ≠ 0`) -/

theorem gc_exterior_h_le (c : C) (hc : c ≠ 0) (w : C)
    (hR : R.max 2 (2 / C.cabs c) ≤ R.max (R.abs w.re) (R.abs w.im)) (m : Nat) :
    C.cabs (hDeriv m w) / R.ofNat (fact m) ≤ R.inv (R.ofNat 10) * (C.cabs c * Mpsi w) := by
  let M := R.max (R.abs w.re) (R.abs w.im)
  have hcpos : 0 < C.cabs c := by
    rcases R.lt_trichotomy 0 (C.cabs c) with hp | hz | hn
    · exact hp
    · exact absurd (C.cabs_eq_zero.mp hz.symm) hc
    · exact absurd hn (R.le_iff_not_lt.mp (C.cabs_nonneg c))
  have hcne : C.cabs c ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hcpos)
  have hM2 : (2 : R) ≤ M := R.le_trans (R.le_max_left _ _) hR
  have hMc : 2 / C.cabs c ≤ M := R.le_trans (R.le_max_right _ _) hR
  -- Show (2 * M + 2) / 7 + 1 / |c| ≤ M, i.e., 1 / |c| ≤ (5 * M - 2) / 7
  have hgap : R.inv (C.cabs c) ≤ M - (2 * M + 2) / R.ofNat 7 := by
    have h7pos : (0 : R) < R.ofNat 7 := R.ofNat_pos (show 0 < 7 by decide)
    have h7ne : R.ofNat 7 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ h7pos)
    have h2pos : (0 : R) < 2 := R.ofNat_pos (show 0 < 2 by decide)
    have h2ne : (2 : R) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ h2pos)
    -- Step 1: 1 / |c| ≤ M / 2
    have h1 : R.inv (C.cabs c) ≤ M / 2 := by
      have hm := R.mul_le_mul_of_nonneg_right hMc (R.le_of_lt (R.inv_pos h2pos))
      have hL : (2 / C.cabs c) * R.inv 2 = R.inv (C.cabs c) := by
        rw [R.div_eq_mul_inv, R.mul_assoc, R.mul_comm (R.inv (C.cabs c)), ← R.mul_assoc, R.mul_inv_cancel h2ne, R.one_mul]
      rwa [hL] at hm
    -- Step 2: M / 2 ≤ M - (2 * M + 2) / 7, i.e., (2 * M + 2) / 7 ≤ M / 2, i.e., 4 * M + 4 ≤ 7 * M, i.e., 4 ≤ 3 * M
    have h2 : M / 2 ≤ M - (2 * M + 2) / R.ofNat 7 := by
      have h4_le_3M : R.ofNat 4 ≤ R.ofNat 3 * M := by
        have h32 : R.ofNat 3 * (2 : R) ≤ R.ofNat 3 * M := R.mul_le_mul_of_nonneg_left hM2 (R.ofNat_nonneg 3)
        have h46 : R.ofNat 4 ≤ R.ofNat 3 * (2 : R) := by
          change R.ofNat 4 ≤ R.ofNat 3 * R.ofNat 2; rw [← R.ofNat_mul]; exact R.ofNat_le_ofNat (by decide)
        exact R.le_trans h46 h32
      have h4M : R.ofNat 4 * M + R.ofNat 4 ≤ R.ofNat 7 * M := by
        have h7eq : R.ofNat 7 * M = R.ofNat 4 * M + R.ofNat 3 * M := by
          rw [← R.right_distrib, ← R.ofNat_add]
        rw [h7eq]; exact R.add_le_add_left h4_le_3M (R.ofNat 4 * M)
      have hmul14 : 2 * (2 * M + 2) ≤ R.ofNat 7 * M := by
        have heq : 2 * (2 * M + 2) = R.ofNat 4 * M + R.ofNat 4 := by
          rw [R.left_distrib, ← R.mul_assoc]
          have h22 : (2 : R) * 2 = R.ofNat 4 := by change R.ofNat 2 * R.ofNat 2 = R.ofNat 4; rw [← R.ofNat_mul]
          rw [h22]
        rwa [heq]
      -- Divide by 14 = 2 * 7
      have h14 := R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_right hmul14 (R.le_of_lt (R.inv_pos h2pos))) (R.le_of_lt (R.inv_pos h7pos))
      have hL : 2 * (2 * M + 2) * R.inv 2 * R.inv (R.ofNat 7) = (2 * M + 2) / R.ofNat 7 := by
        rw [R.mul_comm 2 (2 * M + 2), R.mul_assoc (2 * M + 2), R.mul_inv_cancel h2ne, R.mul_one, ← R.div_eq_mul_inv]
      have hR' : R.ofNat 7 * M * R.inv 2 * R.inv (R.ofNat 7) = M / 2 := by
        rw [R.mul_comm (R.ofNat 7) M, R.mul_assoc M (R.ofNat 7), R.mul_comm (R.ofNat 7) (R.inv 2),
            ← R.mul_assoc M, R.mul_assoc (M * R.inv 2), R.mul_inv_cancel h7ne, R.mul_one, ← R.div_eq_mul_inv]
      rw [hL, hR'] at h14
      -- From (2*M+2)/7 ≤ M/2, get M/2 ≤ M - (2*M+2)/7
      have hneg := R.add_le_add_left (R.neg_le_neg h14) M
      have hhalf : M + -(M / 2) = M / 2 := by
        calc M + -(M / 2) = (M / 2 + M / 2) + -(M / 2) := by rw [R.half_add_half]
          _ = M / 2 + (M / 2 + -(M / 2)) := R.add_assoc _ _ _
          _ = M / 2 := by rw [R.add_neg_cancel, R.add_zero]
      rwa [hhalf] at hneg
    exact R.le_trans h1 h2
  -- Hence rexp(M - (2*M+2)/7) ≥ 1 + (M - (2*M+2)/7) ≥ 1 / |c|
  have hdiff_nn : 0 ≤ M - (2 * M + 2) / R.ofNat 7 :=
    R.le_trans (R.le_of_lt (R.inv_pos hcpos)) hgap
  have hexp_ge : R.inv (C.cabs c) ≤ rexp (M - (2 * M + 2) / R.ofNat 7) := by
    have h1 := rexp_ge_one_add hdiff_nn
    have h2 : M - (2 * M + 2) / R.ofNat 7 ≤ 1 + (M - (2 * M + 2) / R.ofNat 7) := by
      have := R.add_le_add_right (R.le_of_lt R.zero_lt_one) (M - (2 * M + 2) / R.ofNat 7)
      rwa [R.zero_add] at this
    exact R.le_trans hgap (R.le_trans h2 h1)
  -- Multiply by |c| * rexp((2*M+2)/7)
  have hexp_dom : rexp ((2 * M + 2) / R.ofNat 7) ≤ C.cabs c * rexp M := by
    have hm := R.mul_le_mul_of_nonneg_left hexp_ge (R.mul_nonneg (C.cabs_nonneg c) (R.le_of_lt (rexp_pos ((2 * M + 2) / R.ofNat 7))))
    have hL : C.cabs c * rexp ((2 * M + 2) / R.ofNat 7) * R.inv (C.cabs c) = rexp ((2 * M + 2) / R.ofNat 7) := by
      rw [R.mul_comm (C.cabs c), R.mul_assoc, R.mul_inv_cancel hcne, R.mul_one]
    have hR' : C.cabs c * rexp ((2 * M + 2) / R.ofNat 7) * rexp (M - (2 * M + 2) / R.ofNat 7) = C.cabs c * rexp M := by
      rw [R.mul_assoc, ← rexp_add]
      have hadd : (2 * M + 2) / R.ofNat 7 + (M - (2 * M + 2) / R.ofNat 7) = M := by
        simp only [R.sub_eq_add_neg]; rw [R.add_comm M, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rw [hadd]
    rwa [hL, hR'] at hm
  -- Combine with h_deriv_bound_max and psi_lower_bound
  have h1 := h_deriv_bound_max w m
  have h2 := R.mul_le_mul_of_nonneg_left hexp_dom (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 25 by decide))))
  have h3 := R.mul_le_mul_of_nonneg_left (psi_lower_bound w) (R.mul_nonneg (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 10 by decide)))) (C.cabs_nonneg c))
  have hconst : R.inv (R.ofNat 25) * (C.cabs c * rexp M) =
                R.inv (R.ofNat 10) * C.cabs c * (R.ofNat 2 / R.ofNat 5 * rexp M) := by
    have h25 : R.inv (R.ofNat 25) = R.inv (R.ofNat 10) * (R.ofNat 2 / R.ofNat 5) := by
      have h50ne : R.ofNat 50 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ R.ofNat_pos (show 0 < 50 by decide))
      have h25ne : R.ofNat 25 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ R.ofNat_pos (show 0 < 25 by decide))
      have h10ne : R.ofNat 10 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ R.ofNat_pos (show 0 < 10 by decide))
      have h5ne : R.ofNat 5 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ R.ofNat_pos (show 0 < 5 by decide))
      have hmul50 : R.inv (R.ofNat 25) * R.ofNat 50 = (R.inv (R.ofNat 10) * (R.ofNat 2 / R.ofNat 5)) * R.ofNat 50 := by
        have hL50 : R.inv (R.ofNat 25) * R.ofNat 50 = R.ofNat 2 := by
          have h50 : R.ofNat 50 = R.ofNat 25 * R.ofNat 2 := by rw [← R.ofNat_mul]
          rw [h50, R.inv_mul_cancel_left h25ne]
        have hR50 : R.inv (R.ofNat 10) * (R.ofNat 2 / R.ofNat 5) * R.ofNat 50 = R.ofNat 2 := by
          have h50 : R.ofNat 50 = R.ofNat 10 * R.ofNat 5 := by rw [← R.ofNat_mul]
          rw [h50, R.div_eq_mul_inv]
          calc R.inv (R.ofNat 10) * (R.ofNat 2 * R.inv (R.ofNat 5)) * (R.ofNat 10 * R.ofNat 5)
              = (R.inv (R.ofNat 10) * R.ofNat 10) * (R.ofNat 2 * (R.inv (R.ofNat 5) * R.ofNat 5)) := by
                simp only [R.mul_assoc, R.mul_comm, R.mul_left_comm]
            _ = R.ofNat 2 := by
                rw [R.mul_comm (R.inv (R.ofNat 10)), R.mul_inv_cancel h10ne,
                    R.mul_comm (R.inv (R.ofNat 5)), R.mul_inv_cancel h5ne, R.mul_one, R.one_mul]
        rw [hL50, hR50]
      have hinv := congrArg (· * R.inv (R.ofNat 50)) hmul50
      rwa [R.mul_assoc, R.mul_assoc, R.mul_inv_cancel h50ne, R.mul_one, R.mul_one] at hinv
    rw [h25]
    simp only [R.mul_assoc, R.mul_left_comm]
  rw [R.mul_assoc] at h3
  have h3' : R.inv (R.ofNat 25) * (C.cabs c * rexp M) ≤ R.inv (R.ofNat 10) * (C.cabs c * Mpsi w) := by
    rw [hconst, R.mul_assoc] at *; exact h3
  exact R.le_trans h1 (R.le_trans h2 h3')

theorem exists_k0_Mpsi (w : C) :
    ∃ k0 : Nat, k0 ≤ 3 ∧ Mpsi w = C.cabs (psiDeriv k0 w) / R.ofNat (fact k0) := by
  unfold Mpsi max4
  have hmax_or : ∀ x y : R, R.max x y = x ∨ R.max x y = y := fun x y => by
    unfold R.max; split; exact Or.inr rfl; exact Or.inl rfl
  rcases hmax_or (R.max (C.cabs (psiDeriv 0 w) / R.ofNat (fact 0)) (C.cabs (psiDeriv 1 w) / R.ofNat (fact 1)))
                 (R.max (C.cabs (psiDeriv 2 w) / R.ofNat (fact 2)) (C.cabs (psiDeriv 3 w) / R.ofNat (fact 3))) with hL | hR
  · rw [hL]
    rcases hmax_or _ _ with h0 | h1
    · exact ⟨0, by decide, h0⟩
    · exact ⟨1, by decide, h1⟩
  · rw [hR]
    rcases hmax_or _ _ with h2 | h3
    · exact ⟨2, by decide, h2⟩
    · exact ⟨3, by decide, h3⟩

theorem gc_exterior_bound (c : C) (hc : c ≠ 0) (w : C)
    (hR : R.max 2 (2 / C.cabs c) ≤ R.max (R.abs w.re) (R.abs w.im)) (m : Nat) :
    ∃ k : Nat, k ≤ 3 ∧ C.cabs (gcDeriv c m w) / R.ofNat (fact m) ≤ C.cabs (gcDeriv c k w) / R.ofNat (fact k) := by
  by_cases hm3 : m ≤ 3
  · exact ⟨m, hm3, R.le_refl _⟩
  · have hm4 : 4 ≤ m := by omega
    rcases exists_k0_Mpsi w with ⟨k0, hk0, hMpsi_eq⟩
    refine ⟨k0, hk0, ?_⟩
    -- Upper bound LHS: |c * psi^(m) + h^(m)| / m! ≤ (1/4 + 1/10) * |c| * Mpsi w
    have hlhs : C.cabs (gcDeriv c m w) / R.ofNat (fact m) ≤
        (R.inv (R.ofNat 4) + R.inv (R.ofNat 10)) * (C.cabs c * Mpsi w) := by
      unfold gcDeriv
      have htri := R.mul_le_mul_of_nonneg_right (C.cabs_add_le (c * psiDeriv m w) (hDeriv m w))
        (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos m))))
      rw [R.right_distrib, C.cabs_mul, R.mul_assoc] at htri
      have hpsi_bd : C.cabs c * (C.cabs (psiDeriv m w) * R.inv (R.ofNat (fact m))) ≤
                     R.inv (R.ofNat 4) * (C.cabs c * Mpsi w) := by
        have h := R.mul_le_mul_of_nonneg_left (psi_tail_bound w m hm4) (C.cabs_nonneg c)
        rw [R.div_eq_mul_inv] at h
        rwa [R.mul_comm (C.cabs c) (R.inv (R.ofNat 4) * Mpsi w), R.mul_assoc, R.mul_comm (Mpsi w)] at h
      have hh_bd := gc_exterior_h_le c hc w hR m
      rw [R.div_eq_mul_inv] at hh_bd
      have hsum := R.add_le_add hpsi_bd hh_bd
      rw [← R.right_distrib] at hsum
      exact R.le_trans htri hsum
    -- Lower bound RHS: (1 - 1/10) * |c| * Mpsi w ≤ |c * psi^(k0) + h^(k0)| / k0!
    have hrhs : (1 - R.inv (R.ofNat 10)) * (C.cabs c * Mpsi w) ≤ C.cabs (gcDeriv c k0 w) / R.ofNat (fact k0) := by
      unfold gcDeriv
      have htri : C.cabs (c * psiDeriv k0 w) ≤ C.cabs (c * psiDeriv k0 w + hDeriv k0 w) + C.cabs (hDeriv k0 w) := by
        have hid : c * psiDeriv k0 w = (c * psiDeriv k0 w + hDeriv k0 w) + -hDeriv k0 w := by
          rw [C.add_assoc, C.add_neg_cancel, C.add_zero]
        conv => lhs; rw [hid]
        have h1 := C.cabs_add_le (c * psiDeriv k0 w + hDeriv k0 w) (-hDeriv k0 w)
        rwa [C.cabs_neg] at h1
      have hdiv := R.mul_le_mul_of_nonneg_right htri (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k0))))
      rw [R.right_distrib, C.cabs_mul, R.mul_assoc] at hdiv
      have heq_M : C.cabs c * (C.cabs (psiDeriv k0 w) * R.inv (R.ofNat (fact k0))) = C.cabs c * Mpsi w := by
        rw [hMpsi_eq, R.div_eq_mul_inv]
      rw [heq_M] at hdiv
      have hh_bd := gc_exterior_h_le c hc w hR k0
      rw [R.div_eq_mul_inv] at hh_bd
      have hsub := R.add_le_add_right (R.le_trans hdiv (R.add_le_add_left hh_bd _)) (-(R.inv (R.ofNat 10) * (C.cabs c * Mpsi w)))
      rw [R.add_assoc, R.add_neg_cancel, R.add_zero] at hsub
      have hfac : C.cabs c * Mpsi w + -(R.inv (R.ofNat 10) * (C.cabs c * Mpsi w)) =
                  (1 - R.inv (R.ofNat 10)) * (C.cabs c * Mpsi w) := by
        rw [R.sub_eq_add_neg, R.right_distrib, R.one_mul, R.neg_mul]
      rw [hfac] at hsub
      exact hsub
    -- 1/4 + 1/10 ≤ 1 - 1/10
    have hcoeff : R.inv (R.ofNat 4) + R.inv (R.ofNat 10) ≤ 1 - R.inv (R.ofNat 10) := by
      have h20pos : (0 : R) < R.ofNat 20 := R.ofNat_pos (show 0 < 20 by decide)
      have h20ne : R.ofNat 20 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ h20pos)
      have h4ne : R.ofNat 4 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ R.ofNat_pos (show 0 < 4 by decide))
      have h10ne : R.ofNat 10 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ R.ofNat_pos (show 0 < 10 by decide))
      have hmul20 : (R.inv (R.ofNat 4) + R.inv (R.ofNat 10)) * R.ofNat 20 ≤ (1 - R.inv (R.ofNat 10)) * R.ofNat 20 := by
        have h4 : R.inv (R.ofNat 4) * R.ofNat 20 = R.ofNat 5 := by
          have h20 : R.ofNat 20 = R.ofNat 4 * R.ofNat 5 := by rw [← R.ofNat_mul]
          rw [h20, R.inv_mul_cancel_left h4ne]
        have h10 : R.inv (R.ofNat 10) * R.ofNat 20 = R.ofNat 2 := by
          have h20 : R.ofNat 20 = R.ofNat 10 * R.ofNat 2 := by rw [← R.ofNat_mul]
          rw [h20, R.inv_mul_cancel_left h10ne]
        have hl : (R.inv (R.ofNat 4) + R.inv (R.ofNat 10)) * R.ofNat 20 = R.ofNat 7 := by
          rw [R.right_distrib, h4, h10, ← R.ofNat_add]
        have hr : (1 - R.inv (R.ofNat 10)) * R.ofNat 20 = R.ofNat 18 := by
          rw [R.sub_eq_add_neg, R.right_distrib, R.one_mul, R.neg_mul, h10]
          have h20 : R.ofNat 20 = R.ofNat 18 + R.ofNat 2 := by rw [← R.ofNat_add]
          rw [h20, R.add_assoc, R.add_neg_cancel, R.add_zero]
        rw [hl, hr]; exact R.ofNat_le_ofNat (by decide)
      have h1 := R.mul_le_mul_of_nonneg_right hmul20 (R.le_of_lt (R.inv_pos h20pos))
      rwa [R.mul_assoc _ (R.ofNat 20), R.mul_assoc _ (R.ofNat 20), R.mul_inv_cancel h20ne, R.mul_one, R.mul_one] at h1
    exact R.le_trans hlhs (R.le_trans (R.mul_le_mul_of_nonneg_right hcoeff (R.mul_nonneg (C.cabs_nonneg c) (Mpsi_nonneg w))) hrhs)

theorem gc_not_identically_zero (c : C) (hc : c ≠ 0) : ¬ (∀ w : C, gc c w = 0) := by
  intro hall
  let R0 := R.max 2 (2 / C.cabs c)
  let w0 := C.ofR R0
  have hR0_pos : 0 < R0 := R.lt_of_lt_of_le (R.ofNat_pos (show 0 < 2 by decide)) (R.le_max_left _ _)
  have hR : R0 ≤ R.max (R.abs w0.re) (R.abs w0.im) := by
    refine R.le_trans ?_ (R.le_max_left _ _)
    change R0 ≤ R.abs R0
    rw [R.abs_of_nonneg (R.le_of_lt hR0_pos)]; exact R.le_refl R0
  rcases exists_k0_Mpsi w0 with ⟨k0, hk0, hMpsi_eq⟩
  -- Since gc c = 0 everywhere, gcDeriv c k0 w0 = 0
  have hzero_deriv : gcDeriv c k0 w0 = 0 := by
    have hconst0 : HasIterCDeriv (fun _ : C => (0 : C)) (fun _ _ => (0 : C)) :=
      ⟨rfl, fun _ z => by
        intro ε hε; refine ⟨1, R.zero_lt_one, fun w _ => ?_⟩
        rw [C.zero_mul, C.sub_eq_add_neg, C.sub_eq_add_neg]
        change C.cabs ((0 + C.mk (-0) (-0)) + C.mk (-0) (-0)) ≤ _
        rw [R.neg_zero]; change C.cabs (0 + 0 + 0) ≤ _
        rw [C.add_zero, C.add_zero, C.cabs_zero]
        exact R.mul_nonneg (R.le_of_lt hε) (C.cabs_nonneg _)⟩
    have hfun : gc c = (fun _ : C => (0 : C)) := funext hall
    have hg := hasIterCDeriv_gc c
    rw [hfun] at hg
    exact HasIterCDeriv.unique hg hconst0 k0 w0
  -- Yet (1 - 1/10) * |c| * Mpsi w0 ≤ |gcDeriv c k0 w0| / k0! = 0
  have hcpos : 0 < C.cabs c := by
    rcases R.lt_trichotomy 0 (C.cabs c) with hp | hz | hn
    · exact hp
    · exact absurd (C.cabs_eq_zero.mp hz.symm) hc
    · exact absurd hn (R.le_iff_not_lt.mp (C.cabs_nonneg c))
  have hMpsi_pos : 0 < Mpsi w0 :=
    R.lt_of_lt_of_le (R.mul_pos (R.div_pos (R.ofNat_pos (show 0 < 2 by decide)) (R.ofNat_pos (show 0 < 5 by decide))) (rexp_pos _))
      (psi_lower_bound w0)
  have h910_pos : 0 < 1 - R.inv (R.ofNat 10) := by
    have h10pos : (0 : R) < R.ofNat 10 := R.ofNat_pos (show 0 < 10 by decide)
    have h10ne : R.ofNat 10 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ h10pos)
    have h1lt : R.inv (R.ofNat 10) < 1 := by
      have hm := R.mul_lt_mul_of_pos_right (R.ofNat_lt_ofNat (show 1 < 10 by decide)) (R.inv_pos h10pos)
      have h1 : R.ofNat 1 = 1 := rfl
      rw [h1, R.one_mul, R.mul_inv_cancel h10ne] at hm; exact hm
    have := R.add_lt_add_right h1lt (-R.inv (R.ofNat 10))
    rw [R.add_neg_cancel] at this; exact this
  have hpos : 0 < (1 - R.inv (R.ofNat 10)) * (C.cabs c * Mpsi w0) :=
    R.mul_pos h910_pos (R.mul_pos hcpos hMpsi_pos)
  -- Lower bound as in gc_exterior_bound
  have htri : C.cabs (c * psiDeriv k0 w0) ≤ C.cabs (gcDeriv c k0 w0) + C.cabs (hDeriv k0 w0) := by
    unfold gcDeriv
    have hid : c * psiDeriv k0 w0 = (c * psiDeriv k0 w0 + hDeriv k0 w0) + -hDeriv k0 w0 := by
      rw [C.add_assoc, C.add_neg_cancel, C.add_zero]
    conv => lhs; rw [hid]
    have h1 := C.cabs_add_le (c * psiDeriv k0 w0 + hDeriv k0 w0) (-hDeriv k0 w0)
    rwa [C.cabs_neg] at h1
  rw [hzero_deriv, C.cabs_zero, R.zero_add] at htri
  have hdiv := R.mul_le_mul_of_nonneg_right htri (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k0))))
  rw [C.cabs_mul, R.mul_assoc] at hdiv
  have heq_M : C.cabs c * (C.cabs (psiDeriv k0 w0) * R.inv (R.ofNat (fact k0))) = C.cabs c * Mpsi w0 := by
    rw [hMpsi_eq, R.div_eq_mul_inv]
  rw [heq_M] at hdiv
  have hh_bd := gc_exterior_h_le c hc w0 hR k0
  rw [R.div_eq_mul_inv] at hh_bd
  have hle := R.le_trans hdiv hh_bd
  have hsub := R.add_le_add_right hle (-(R.inv (R.ofNat 10) * (C.cabs c * Mpsi w0)))
  rw [R.add_neg_cancel] at hsub
  have hfac : C.cabs c * Mpsi w0 + -(R.inv (R.ofNat 10) * (C.cabs c * Mpsi w0)) =
              (1 - R.inv (R.ofNat 10)) * (C.cabs c * Mpsi w0) := by
    rw [R.sub_eq_add_neg, R.right_distrib, R.one_mul, R.neg_mul]
  rw [hfac] at hsub
  exact R.lt_irrefl 0 (R.lt_of_lt_of_le hpos hsub)

/-! ### 8.4: Compact Square Lower Bound via 2D Nested Bisection -/

def InBox (x1 x2 y1 y2 : R) (w : C) : Prop :=
  x1 ≤ w.re ∧ w.re ≤ x2 ∧ y1 ≤ w.im ∧ w.im ≤ y2

def BadBox (c : C) (x1 x2 y1 y2 : R) : Prop :=
  ∀ K : Nat, ∀ δ : R, 0 < δ →
    ∃ w : C, InBox x1 x2 y1 y2 w ∧ ∀ k, k ≤ K → C.cabs (gcDeriv c k w) / R.ofNat (fact k) < δ

theorem badBox_subdivide (c : C) (x1 x2 y1 y2 : R) (hbad : BadBox c x1 x2 y1 y2) :
    let xm := (x1 + x2) / 2
    let ym := (y1 + y2) / 2
    BadBox c x1 xm y1 ym ∨ BadBox c x1 xm ym y2 ∨ BadBox c xm x2 y1 ym ∨ BadBox c xm x2 ym y2 := by
  intro xm ym
  apply Classical.byContradiction
  intro hnot
  have hnot1 : ¬ BadBox c x1 xm y1 ym := fun h => hnot (Or.inl h)
  have hnot2 : ¬ BadBox c x1 xm ym y2 := fun h => hnot (Or.inr (Or.inl h))
  have hnot3 : ¬ BadBox c xm x2 y1 ym := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
  have hnot4 : ¬ BadBox c xm x2 ym y2 := fun h => hnot (Or.inr (Or.inr (Or.inr h)))
  have hex_good : ∀ a1 a2 b1 b2 : R, ¬ BadBox c a1 a2 b1 b2 →
      ∃ K : Nat, ∃ δ : R, 0 < δ ∧ ∀ w : C, InBox a1 a2 b1 b2 w →
        ∃ k, k ≤ K ∧ δ ≤ C.cabs (gcDeriv c k w) / R.ofNat (fact k) := fun a1 a2 b1 b2 hn => by
    apply Classical.byContradiction
    intro hall; apply hn
    intro K δ hδ
    apply Classical.byContradiction
    intro hnow; apply hall
    refine ⟨K, δ, hδ, fun w hw => ?_⟩
    apply Classical.byContradiction
    intro hnok; apply hnow
    refine ⟨w, hw, fun k hk => ?_⟩
    rw [R.lt_iff_not_le]; intro hge; exact hnok ⟨k, hk, hge⟩
  rcases hex_good x1 xm y1 ym hnot1 with ⟨K1, δ1, hδ1, h1⟩
  rcases hex_good x1 xm ym y2 hnot2 with ⟨K2, δ2, hδ2, h2⟩
  rcases hex_good xm x2 y1 ym hnot3 with ⟨K3, δ3, hδ3, h3⟩
  rcases hex_good xm x2 ym y2 hnot4 with ⟨K4, δ4, hδ4, h4⟩
  let K := Nat.max (Nat.max K1 K2) (Nat.max K3 K4)
  have hexδ : ∃ δ : R, 0 < δ ∧ δ ≤ δ1 ∧ δ ≤ δ2 ∧ δ ≤ δ3 ∧ δ ≤ δ4 := by
    have hmin2 : ∀ a b : R, 0 < a → 0 < b → ∃ m : R, 0 < m ∧ m ≤ a ∧ m ≤ b := fun a b ha hb => by
      rcases R.le_total a b with h | h
      · exact ⟨a, ha, R.le_refl a, h⟩
      · exact ⟨b, hb, h, R.le_refl b⟩
    rcases hmin2 δ1 δ2 hδ1 hδ2 with ⟨m12, hm12, h12a, h12b⟩
    rcases hmin2 δ3 δ4 hδ3 hδ4 with ⟨m34, hm34, h34a, h34b⟩
    rcases hmin2 m12 m34 hm12 hm34 with ⟨m, hm, hma, hmb⟩
    exact ⟨m, hm, R.le_trans hma h12a, R.le_trans hma h12b, R.le_trans hmb h34a, R.le_trans hmb h34b⟩
  rcases hexδ with ⟨δ, hδ, hd1, hd2, hd3, hd4⟩
  rcases hbad K δ hδ with ⟨w, ⟨hx1, hx2, hy1, hy2⟩, hw⟩
  rcases R.le_total w.re xm with hxl | hxr
  · rcases R.le_total w.im ym with hyl | hyr
    · rcases h1 w ⟨hx1, hxl, hy1, hyl⟩ with ⟨k, hk, hge⟩
      have hlt := hw k (Nat.le_trans hk (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
      exact R.lt_irrefl δ (R.lt_of_le_of_lt (R.le_trans hd1 hge) hlt)
    · rcases h2 w ⟨hx1, hxl, hyr, hy2⟩ with ⟨k, hk, hge⟩
      have hlt := hw k (Nat.le_trans hk (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
      exact R.lt_irrefl δ (R.lt_of_le_of_lt (R.le_trans hd2 hge) hlt)
  · rcases R.le_total w.im ym with hyl | hyr
    · rcases h3 w ⟨hxr, hx2, hy1, hyl⟩ with ⟨k, hk, hge⟩
      have hlt := hw k (Nat.le_trans hk (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      exact R.lt_irrefl δ (R.lt_of_le_of_lt (R.le_trans hd3 hge) hlt)
    · rcases h4 w ⟨hxr, hx2, hyr, hy2⟩ with ⟨k, hk, hge⟩
      have hlt := hw k (Nat.le_trans hk (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      exact R.lt_irrefl δ (R.lt_of_le_of_lt (R.le_trans hd4 hge) hlt)

theorem gc_compact_lower_bound (c : C) (hc : c ≠ 0) (R0 : R) (hR0 : 0 < R0) :
    ∃ K : Nat, ∃ δ : R, 0 < δ ∧
      ∀ w : C, R.abs w.re ≤ R0 → R.abs w.im ≤ R0 →
        ∃ k : Nat, k ≤ K ∧ δ ≤ C.cabs (gcDeriv c k w) / R.ofNat (fact k) := by
  apply Classical.byContradiction
  intro hnot
  have hbad0 : BadBox c (-R0) R0 (-R0) R0 := by
    intro K δ hδ
    apply Classical.byContradiction
    intro hnow; apply hnot
    refine ⟨K, δ, hδ, fun w hwx hwy => ?_⟩
    apply Classical.byContradiction
    intro hnok; apply hnow
    have hin : InBox (-R0) R0 (-R0) R0 w := by
      have hbounds : ∀ x : R, R.abs x ≤ R0 → -R0 ≤ x ∧ x ≤ R0 := fun x hx => by
        refine ⟨?_, R.le_trans (R.le_abs_self x) hx⟩
        have h1 : -x ≤ R0 := R.le_trans (by
          have := R.le_abs_self (-x); rwa [R.abs_neg] at this) hx
        have h2 := R.neg_le_neg h1; rwa [R.neg_neg] at h2
      exact ⟨(hbounds w.re hwx).1, (hbounds w.re hwx).2, (hbounds w.im hwy).1, (hbounds w.im hwy).2⟩
    refine ⟨w, hin, fun k hk => ?_⟩
    rw [R.lt_iff_not_le]; intro hge; exact hnok ⟨k, hk, hge⟩
  -- Build nested sequence of bad boxes
  let Box := R × R × R × R
  let GoodStep (b : Box) (n : Nat) : Prop :=
    BadBox c b.1 b.2.1 b.2.2.1 b.2.2.2 ∧
    b.1 ≤ b.2.1 ∧ b.2.2.1 ≤ b.2.2.2 ∧
    b.2.1 - b.1 = 2 * R0 / R.ofNat (2 ^ n) ∧
    b.2.2.2 - b.2.2.1 = 2 * R0 / R.ofNat (2 ^ n) ∧
    b.2.1 ≤ R0 ∧ b.2.2.2 ≤ R0
  have hstep : ∀ n : Nat, ∀ b : Box, GoodStep b n →
      ∃ b' : Box, GoodStep b' (n + 1) ∧ b.1 ≤ b'.1 ∧ b'.2.1 ≤ b.2.1 ∧ b.2.2.1 ≤ b'.2.2.1 ∧ b'.2.2.2 ≤ b.2.2.2 := by
    intro n ⟨x1, x2, y1, y2⟩ ⟨hbad, hxle, hyle, hdx, hdy, hx2R, hy2R⟩
    let xm := (x1 + x2) / 2
    let ym := (y1 + y2) / 2
    have hmid_le : ∀ a b : R, a ≤ b → a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := fun a b hab => by
      have h2pos : (0 : R) < 2 := R.ofNat_pos (show 0 < 2 by decide)
      have h2ne : (2 : R) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ h2pos)
      have ha2 : a = (a + a) / 2 := by
        rw [R.div_eq_mul_inv]; have := R.half_add_half a
        rw [R.div_eq_mul_inv, ← R.right_distrib] at this; exact this.symm
      have hb2 : b = (b + b) / 2 := by
        rw [R.div_eq_mul_inv]; have := R.half_add_half b
        rw [R.div_eq_mul_inv, ← R.right_distrib] at this; exact this.symm
      refine ⟨?_, ?_⟩
      · conv => lhs; rw [ha2]
        exact R.mul_le_mul_of_nonneg_right (R.add_le_add_left hab a) (R.le_of_lt (R.inv_pos h2pos))
      · conv => rhs; rw [hb2]
        exact R.mul_le_mul_of_nonneg_right (R.add_le_add_right hab b) (R.le_of_lt (R.inv_pos h2pos))
    have hhalf_diff : ∀ a b : R, (a + b) / 2 - a = (b - a) / 2 ∧ b - (a + b) / 2 = (b - a) / 2 := fun a b => by
      have h1 : (a + b) / 2 - a = (b - a) / 2 := by
        calc (a + b) / 2 - a = (a / 2 + b / 2) + -(a / 2 + a / 2) := by
              rw [R.sub_eq_add_neg, R.div_eq_mul_inv, R.right_distrib, ← R.div_eq_mul_inv, ← R.div_eq_mul_inv, R.half_add_half]
          _ = b / 2 + -(a / 2) := by
              rw [R.neg_add, R.add_comm (a / 2) (b / 2), R.add_assoc (b / 2), ← R.add_assoc (a / 2), R.add_neg_cancel, R.zero_add]
          _ = (b - a) / 2 := by
              rw [R.sub_eq_add_neg, R.div_eq_mul_inv, R.div_eq_mul_inv, R.div_eq_mul_inv, R.right_distrib, R.neg_mul]
      have h2 : b - (a + b) / 2 = (b - a) / 2 := by
        calc b - (a + b) / 2 = (b / 2 + b / 2) + -(a / 2 + b / 2) := by
              rw [R.sub_eq_add_neg, R.div_eq_mul_inv, R.right_distrib, ← R.div_eq_mul_inv, ← R.div_eq_mul_inv, R.half_add_half]
          _ = b / 2 + -(a / 2) := by
              rw [R.neg_add, R.add_assoc (b / 2), ← R.add_assoc (b / 2) (-(a / 2)),
                  R.add_comm (b / 2) (-(a / 2)), R.add_assoc (-(a / 2)), R.add_neg_cancel, R.add_zero, R.add_comm]
          _ = (b - a) / 2 := by
              rw [R.sub_eq_add_neg, R.div_eq_mul_inv, R.div_eq_mul_inv, R.div_eq_mul_inv, R.right_distrib, R.neg_mul]
      exact ⟨h1, h2⟩
    have hdiv2 : 2 * R0 / R.ofNat (2 ^ n) / 2 = 2 * R0 / R.ofNat (2 ^ (n + 1)) := by
      have h2pos : (0 : R) < 2 := R.ofNat_pos (show 0 < 2 by decide)
      have h2ne : (2 : R) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ h2pos)
      have h2npos : (0 : R) < R.ofNat (2 ^ n) := R.ofNat_pos (Nat.pow_pos (a := 2) (n := n) (show 0 < 2 by decide))
      have h2nne : R.ofNat (2 ^ n) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ h2npos)
      have h2n1ne : R.ofNat (2 ^ (n + 1)) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ R.ofNat_pos (Nat.pow_pos (a := 2) (n := n + 1) (show 0 < 2 by decide)))
      have hinv : R.inv (R.ofNat (2 ^ n)) * R.inv 2 = R.inv (R.ofNat (2 ^ (n + 1))) := by
        have hp : R.ofNat (2 ^ (n + 1)) = R.ofNat (2 ^ n) * 2 := by rw [Nat.pow_succ, R.ofNat_mul]; rfl
        have hcheck : R.ofNat (2 ^ (n + 1)) * (R.inv (R.ofNat (2 ^ n)) * R.inv 2) = 1 := by
          rw [hp]
          calc R.ofNat (2 ^ n) * 2 * (R.inv (R.ofNat (2 ^ n)) * R.inv 2)
              = (R.ofNat (2 ^ n) * R.inv (R.ofNat (2 ^ n))) * (2 * R.inv 2) := by
                simp only [R.mul_assoc, R.mul_comm, R.mul_left_comm]
            _ = 1 := by rw [R.mul_inv_cancel h2nne, R.mul_inv_cancel h2ne, R.mul_one]
        calc R.inv (R.ofNat (2 ^ n)) * R.inv 2
            = R.inv (R.ofNat (2 ^ (n + 1))) * (R.ofNat (2 ^ (n + 1)) * (R.inv (R.ofNat (2 ^ n)) * R.inv 2)) :=
              (R.inv_mul_cancel_left h2n1ne _).symm
          _ = R.inv (R.ofNat (2 ^ (n + 1))) := by rw [hcheck, R.mul_one]
      rw [R.div_eq_mul_inv, R.div_eq_mul_inv, R.div_eq_mul_inv, R.mul_assoc, hinv]
    have hxmid := hmid_le x1 x2 hxle
    have hymid := hmid_le y1 y2 hyle
    have hxd := hhalf_diff x1 x2
    have hyd := hhalf_diff y1 y2
    rcases badBox_subdivide c x1 x2 y1 y2 hbad with hq | hq | hq | hq
    · exact ⟨(x1, xm, y1, ym), ⟨hq, hxmid.1, hymid.1, by rw [hxd.1, hdx, hdiv2], by rw [hyd.1, hdy, hdiv2], R.le_trans hxmid.2 hx2R, R.le_trans hymid.2 hy2R⟩,
             R.le_refl x1, hxmid.2, R.le_refl y1, hymid.2⟩
    · exact ⟨(x1, xm, ym, y2), ⟨hq, hxmid.1, hymid.2, by rw [hxd.1, hdx, hdiv2], by rw [hyd.2, hdy, hdiv2], R.le_trans hxmid.2 hx2R, hy2R⟩,
             R.le_refl x1, hxmid.2, hymid.1, R.le_refl y2⟩
    · exact ⟨(xm, x2, y1, ym), ⟨hq, hxmid.2, hymid.1, by rw [hxd.2, hdx, hdiv2], by rw [hyd.1, hdy, hdiv2], hx2R, R.le_trans hymid.2 hy2R⟩,
             hxmid.1, R.le_refl x2, R.le_refl y1, hymid.2⟩
    · exact ⟨(xm, x2, ym, y2), ⟨hq, hxmid.2, hymid.2, by rw [hxd.2, hdx, hdiv2], by rw [hyd.2, hdy, hdiv2], hx2R, hy2R⟩,
             hxmid.1, R.le_refl x2, hymid.1, R.le_refl y2⟩
  have hgood0 : GoodStep (-R0, R0, -R0, R0) 0 := by
    have hneg : -R0 ≤ R0 := R.le_trans (R.le_of_lt (by
      have := R.add_lt_add_right hR0 (-R0); rwa [R.zero_add, R.add_neg_cancel] at this)) (R.le_of_lt hR0)
    have hdiff : R0 - -R0 = 2 * R0 / R.ofNat (2 ^ 0) := by
      have h11 : (2 : R) = 1 + 1 := by change R.ofNat (1 + 1) = 1 + 1; rw [R.ofNat_add]; rfl
      have hi1 : R.inv (R.ofNat (2 ^ 0)) = 1 := by
        change R.inv 1 = 1
        have h := R.mul_inv_cancel (show (1 : R) ≠ 0 from fun h0 => R.lt_irrefl 0 (h0 ▸ R.zero_lt_one))
        rwa [R.one_mul] at h
      rw [R.sub_eq_add_neg, R.neg_neg, R.div_eq_mul_inv, hi1, R.mul_one, h11, R.right_distrib, R.one_mul]
    exact ⟨hbad0, hneg, hneg, hdiff, hdiff, R.le_refl R0, R.le_refl R0⟩
  let seq : (n : Nat) → { b : Box // GoodStep b n } := fun n =>
    Nat.rec ⟨(-R0, R0, -R0, R0), hgood0⟩
      (fun k ih =>
        let h := hstep k ih.1 ih.2
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩) n
  have hseq_mono_x : ∀ n, (seq n).1.1 ≤ (seq (n + 1)).1.1 := fun n =>
    (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.1
  have hseq_anti_x : ∀ n, (seq (n + 1)).1.2.1 ≤ (seq n).1.2.1 := fun n =>
    (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.2.1
  have hseq_mono_y : ∀ n, (seq n).1.2.2.1 ≤ (seq (n + 1)).1.2.2.1 := fun n =>
    (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.2.2.1
  have hseq_anti_y : ∀ n, (seq (n + 1)).1.2.2.2 ≤ (seq n).1.2.2.2 := fun n =>
    (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.2.2.2
  -- Limits x* and y* of left/bottom endpoints
  have hx_cauchy : R.IsCauchyR (fun n => (seq n).1.1) :=
    R.monotone_bounded_cauchy _ R0 hseq_mono_x (fun n => R.le_trans (seq n).2.2.1 (seq n).2.2.2.2.2.2.1)
  have hy_cauchy : R.IsCauchyR (fun n => (seq n).1.2.2.1) :=
    R.monotone_bounded_cauchy _ R0 hseq_mono_y (fun n => R.le_trans (seq n).2.2.2.1 (seq n).2.2.2.2.2.2.2)
  let xstar := R.rlim (fun n => (seq n).1.1) hx_cauchy
  let ystar := R.rlim (fun n => (seq n).1.2.2.1) hy_cauchy
  let wstar : C := C.mk xstar ystar
  have hx_tend : R.TendstoR (fun n => (seq n).1.1) xstar := R.tendsto_rlim _ hx_cauchy
  have hy_tend : R.TendstoR (fun n => (seq n).1.2.2.1) ystar := R.tendsto_rlim _ hy_cauchy
  -- For every n, wstar lies in box (seq n).1
  have hwstar_in : ∀ n, InBox (seq n).1.1 (seq n).1.2.1 (seq n).1.2.2.1 (seq n).1.2.2.2 wstar := by
    intro n
    have hle_shift : ∀ (u : Nat → R) (L : R), (∀ m, u m ≤ u (m + 1)) → R.TendstoR u L → ∀ m, u m ≤ L := by
      intro u L hmo ht m
      apply R.tendstoR_le (R.tendstoR_const (u m)) (fun ε hε => by
        rcases ht ε hε with ⟨N, hN⟩; exact ⟨N, fun k hk => hN (m + k) (by omega)⟩)
      intro k
      induction k with
      | zero => rw [Nat.add_zero]; exact R.le_refl _
      | succ k ihk => rw [Nat.add_succ]; exact R.le_trans ihk (hmo (m + k))
    have hge_shift : ∀ (u v : Nat → R) (L : R), (∀ m, v (m + 1) ≤ v m) → (∀ m, u m ≤ v m) → R.TendstoR u L → ∀ m, L ≤ v m := by
      intro u v L han huv ht m
      apply R.tendstoR_le (fun ε hε => by
        rcases ht ε hε with ⟨N, hN⟩; exact ⟨N, fun k hk => hN (m + k) (by omega)⟩) (R.tendstoR_const (v m))
      intro k
      refine R.le_trans (huv (m + k)) ?_
      induction k with
      | zero => rw [Nat.add_zero]; exact R.le_refl _
      | succ k ihk => rw [Nat.add_succ]; exact R.le_trans (han (m + k)) ihk
    exact ⟨hle_shift _ xstar hseq_mono_x hx_tend n,
           hge_shift _ (fun m => (seq m).1.2.1) xstar hseq_anti_x (fun m => (seq m).2.2.1) hx_tend n,
           hle_shift _ ystar hseq_mono_y hy_tend n,
           hge_shift _ (fun m => (seq m).1.2.2.2) ystar hseq_anti_y (fun m => (seq m).2.2.2.1) hy_tend n⟩
  -- Show gcDeriv c k wstar = 0 for every k : Nat!
  have hall_zero : ∀ k : Nat, gcDeriv c k wstar = 0 := by
    intro k
    suffices hle0 : C.cabs (gcDeriv c k wstar) / R.ofNat (fact k) ≤ 0 by
      have h0 : C.cabs (gcDeriv c k wstar) / R.ofNat (fact k) = 0 :=
        R.le_antisymm hle0 (R.mul_nonneg (C.cabs_nonneg _) (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k)))))
      have hmul := congrArg (· * R.ofNat (fact k)) h0
      have hfk_ne : R.ofNat (fact k) ≠ 0 := fun h0' => R.lt_irrefl 0 (h0' ▸ R.ofNat_pos (fact_pos k))
      rw [R.div_eq_mul_inv, R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel hfk_ne, R.mul_one, R.zero_mul] at hmul
      exact C.cabs_eq_zero.mp hmul
    rw [R.le_iff_not_lt]; intro hpos
    let ε := (C.cabs (gcDeriv c k wstar) / R.ofNat (fact k)) / 2
    have hε : 0 < ε := R.half_pos hpos
    have hcont := HasCDerivAt.continuous ((hasIterCDeriv_gc c).2 k wstar) (ε * R.ofNat (fact k))
      (R.mul_pos hε (R.ofNat_pos (fact_pos k)))
    rcases hcont with ⟨ρ, hρ, hclose⟩
    -- Choose n so that 4 * R0 / 2^n < ρ
    rcases R.archimedean (R.ofNat 4 * R0 / ρ) with ⟨n, hn⟩
    have hdiam : R.ofNat 4 * R0 / R.ofNat (2 ^ n) < ρ := by
      have h2n_ge : R.ofNat n < R.ofNat (2 ^ n) := R.ofNat_lt_ofNat (by
        have := nat_le_two_pow n; omega)
      have hlt : R.ofNat 4 * R0 / ρ < R.ofNat (2 ^ n) := R.lt_trans hn h2n_ge
      have h2npos : (0 : R) < R.ofNat (2 ^ n) := R.ofNat_pos (Nat.pow_pos (a := 2) (n := n) (show 0 < 2 by decide))
      have h2nne : R.ofNat (2 ^ n) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ h2npos)
      have hρne : ρ ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hρ)
      have hm := R.mul_lt_mul_of_pos_right (R.mul_lt_mul_of_pos_right hlt hρ) (R.inv_pos h2npos)
      have hL : R.ofNat 4 * R0 / ρ * ρ * R.inv (R.ofNat (2 ^ n)) = R.ofNat 4 * R0 / R.ofNat (2 ^ n) := by
        rw [R.div_eq_mul_inv, R.mul_assoc (R.ofNat 4 * R0), R.mul_comm (R.inv ρ), R.mul_inv_cancel hρne, R.mul_one, ← R.div_eq_mul_inv]
      have hR' : R.ofNat (2 ^ n) * ρ * R.inv (R.ofNat (2 ^ n)) = ρ := by
        rw [R.mul_comm (R.ofNat (2 ^ n)) ρ, R.mul_assoc, R.mul_inv_cancel h2nne, R.mul_one]
      rwa [hL, hR'] at hm
    -- Since (seq n).1 is a BadBox, pick w in (seq n).1 with |gcDeriv c k w| / k! < ε
    rcases (seq n).2.1 k ε hε with ⟨w, hw_in, hw_small⟩
    have hw_lt := hw_small k (Nat.le_refl k)
    -- Show |w - wstar| ≤ 4 * R0 / 2^n < ρ
    have hw_close : C.cabs (w - wstar) < ρ := by
      have hre_diff : R.abs (w.re - wstar.re) ≤ 2 * R0 / R.ofNat (2 ^ n) := by
        have hx_in := hwstar_in n
        rw [← (seq n).2.2.2.2.1]
        have h1 : w.re - wstar.re ≤ (seq n).1.2.1 - (seq n).1.1 :=
          R.add_le_add hw_in.2.1 (R.neg_le_neg hx_in.1)
        have h2 : -(w.re - wstar.re) ≤ (seq n).1.2.1 - (seq n).1.1 := by
          have hneg : -(w.re - wstar.re) = wstar.re - w.re := by
            simp only [R.sub_eq_add_neg]; rw [R.neg_add, R.neg_neg, R.add_comm]
          rw [hneg]; exact R.add_le_add hx_in.2.1 (R.neg_le_neg hw_in.1)
        rcases R.le_total 0 (w.re - wstar.re) with h | h
        · rwa [R.abs_of_nonneg h]
        · rwa [R.abs_of_nonpos h]
      have him_diff : R.abs (w.im - wstar.im) ≤ 2 * R0 / R.ofNat (2 ^ n) := by
        have hx_in := hwstar_in n
        rw [← (seq n).2.2.2.2.2.1]
        have h1 : w.im - wstar.im ≤ (seq n).1.2.2.2 - (seq n).1.2.2.1 :=
          R.add_le_add hw_in.2.2.2 (R.neg_le_neg hx_in.2.2.1)
        have h2 : -(w.im - wstar.im) ≤ (seq n).1.2.2.2 - (seq n).1.2.2.1 := by
          have hneg : -(w.im - wstar.im) = wstar.im - w.im := by
            simp only [R.sub_eq_add_neg]; rw [R.neg_add, R.neg_neg, R.add_comm]
          rw [hneg]; exact R.add_le_add hx_in.2.2.2 (R.neg_le_neg hw_in.2.2.1)
        rcases R.le_total 0 (w.im - wstar.im) with h | h
        · rwa [R.abs_of_nonneg h]
        · rwa [R.abs_of_nonpos h]
      have hmax_le : R.max (R.abs (w - wstar).re) (R.abs (w - wstar).im) ≤ 2 * R0 / R.ofNat (2 ^ n) := by
        unfold R.max; split
        · exact him_diff
        · exact hre_diff
      have h2le : R.ofNat 2 * (2 * R0 / R.ofNat (2 ^ n)) = R.ofNat 4 * R0 / R.ofNat (2 ^ n) := by
        rw [R.div_eq_mul_inv, R.div_eq_mul_inv, ← R.mul_assoc, ← R.mul_assoc]
        have h22 : R.ofNat 2 * (2 : R) = R.ofNat 4 := by change R.ofNat 2 * R.ofNat 2 = R.ofNat 4; rw [← R.ofNat_mul]
        rw [h22]
      exact R.lt_of_le_of_lt (R.le_trans (cabs_le_two_max (w - wstar)) (by
        have hm2 := R.mul_le_mul_of_nonneg_left hmax_le (R.ofNat_nonneg 2)
        rw [h2le] at hm2; exact hm2)) hdiam
    have hdiff_lt := hclose w hw_close
    have hfk_pos : (0 : R) < R.ofNat (fact k) := R.ofNat_pos (fact_pos k)
    have hfk_ne : R.ofNat (fact k) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hfk_pos)
    have hdiff_div : C.cabs (gcDeriv c k w - gcDeriv c k wstar) / R.ofNat (fact k) < ε := by
      have hm := R.mul_lt_mul_of_pos_right hdiff_lt (R.inv_pos hfk_pos)
      rw [R.div_eq_mul_inv]
      rwa [R.mul_assoc, R.mul_inv_cancel hfk_ne, R.mul_one] at hm
    have htri : C.cabs (gcDeriv c k wstar) / R.ofNat (fact k) ≤
        C.cabs (gcDeriv c k w) / R.ofNat (fact k) + C.cabs (gcDeriv c k w - gcDeriv c k wstar) / R.ofNat (fact k) := by
      have hid : gcDeriv c k wstar = gcDeriv c k w + -(gcDeriv c k w - gcDeriv c k wstar) := by
        simp only [C.sub_eq_add_neg]; rw [C.neg_add, C.neg_neg, ← C.add_assoc, C.add_neg_cancel, C.zero_add]
      have h1 : C.cabs (gcDeriv c k wstar) ≤ C.cabs (gcDeriv c k w) + C.cabs (gcDeriv c k w - gcDeriv c k wstar) := by
        conv => lhs; rw [hid]
        have h := C.cabs_add_le (gcDeriv c k w) (-(gcDeriv c k w - gcDeriv c k wstar))
        rwa [C.cabs_neg] at h
      have h2 := R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos hfk_pos))
      rw [R.right_distrib] at h2
      exact h2
    have hsum := R.add_lt_add hw_lt hdiff_div
    unfold ε at hsum; rw [R.half_add_half] at hsum
    exact R.lt_irrefl _ (R.lt_of_le_of_lt htri hsum)
  -- Contradiction: gc c is identically zero!
  exact gc_not_identically_zero c hc (gc_eq_zero_of_all_deriv_zero c wstar hall_zero)

/-! ### 8.5: Bounded 1-Index of `gc c` for Every `c ≠ 0` -/

theorem psiDeriv_cabs_le (m : Nat) (w : C) :
    C.cabs (psiDeriv m w) ≤ R.ofNat 4 * rexp (R.max (R.abs w.re) (R.abs w.im)) := by
  let M := R.max (R.abs w.re) (R.abs w.im)
  unfold psiDeriv phiDeriv
  have h1 : C.cabs (cexp w) ≤ rexp M := by
    rw [cabs_cexp]; exact rexp_le_rexp (R.le_trans (R.le_abs_self w.re) (R.le_max_left _ _))
  have h2 : C.cabs (C.cpow (-1) (m + 1) * cexp (-w)) ≤ rexp M := by
    rw [C.cabs_mul, C.cabs_cpow, C.cabs_neg, C.cabs_one, rpow_one_eq, R.one_mul, cabs_cexp]
    exact rexp_le_rexp (R.le_trans (by have := R.le_abs_self (-w.re); rwa [R.abs_neg] at this) (R.le_max_left _ _))
  have h3 : C.cabs (C.cpow C.I (m + 1) * cexp (C.I * w)) ≤ rexp M := by
    have hI : C.cabs C.I = 1 := by
      unfold C.cabs C.normSq C.I
      change R.sqrt (0 * 0 + 1 * 1) = 1
      rw [R.zero_mul, R.zero_add]; exact R.sqrt_sq (R.le_of_lt R.zero_lt_one)
    rw [C.cabs_mul, C.cabs_cpow, hI, rpow_one_eq, R.one_mul, cabs_cexp]
    have hre : (C.I * w).re = -w.im := by
      change 0 * w.re - 1 * w.im = -w.im; rw [R.zero_mul, R.one_mul, R.sub_eq_add_neg, R.zero_add]
    rw [hre]
    exact rexp_le_rexp (R.le_trans (by have := R.le_abs_self (-w.im); rwa [R.abs_neg] at this) (R.le_max_right _ _))
  have h4 : C.cabs (C.cpow (-C.I) (m + 1) * cexp (-C.I * w)) ≤ rexp M := by
    have hnI : C.cabs (-C.I) = 1 := by
      rw [C.cabs_neg]; unfold C.cabs C.normSq C.I
      change R.sqrt (0 * 0 + 1 * 1) = 1
      rw [R.zero_mul, R.zero_add]; exact R.sqrt_sq (R.le_of_lt R.zero_lt_one)
    rw [C.cabs_mul, C.cabs_cpow, hnI, rpow_one_eq, R.one_mul, cabs_cexp]
    have hre : (-C.I * w).re = w.im := by
      change (-0) * w.re - (-1) * w.im = w.im
      rw [R.neg_zero, R.zero_mul, R.sub_eq_add_neg, R.zero_add, R.neg_mul, R.one_mul, R.neg_neg]
    rw [hre]
    exact rexp_le_rexp (R.le_trans (R.le_abs_self w.im) (R.le_max_right _ _))
  have hsum := R.le_trans (C.cabs_add_le _ _)
    (R.add_le_add (R.le_trans (C.cabs_add_le _ _)
      (R.add_le_add (R.le_trans (C.cabs_add_le _ _) (R.add_le_add h1 h2)) h3)) h4)
  have h4eq : rexp M + rexp M + rexp M + rexp M = R.ofNat 4 * rexp M := by
    have h41 : R.ofNat 4 = (1 : R) + 1 + 1 + 1 := by
      change R.ofNat 4 = R.ofNat 1 + R.ofNat 1 + R.ofNat 1 + R.ofNat 1
      rw [← R.ofNat_add, ← R.ofNat_add, ← R.ofNat_add]
    rw [h41, R.right_distrib, R.right_distrib, R.right_distrib, R.one_mul]
  rwa [h4eq] at hsum

theorem gc_bounded_index (c : C) (hc : c ≠ 0) :
    ∃ m0 : Nat, ∀ (w : C) (m : Nat),
      ∃ k : Nat, k ≤ m0 ∧
        C.cabs (gcDeriv c m w) / R.ofNat (fact m) ≤ C.cabs (gcDeriv c k w) / R.ofNat (fact k) := by
  let R0 := R.max 2 (2 / C.cabs c)
  have hR0_pos : 0 < R0 := R.lt_of_lt_of_le (R.ofNat_pos (show 0 < 2 by decide)) (R.le_max_left _ _)
  rcases gc_compact_lower_bound c hc R0 hR0_pos with ⟨K, δ, hδ, hcomp⟩
  let B : R := C.cabs c * (R.ofNat 4 * rexp R0) + R.inv (R.ofNat 25) * rexp ((2 * R0 + 2) / R.ofNat 7)
  rcases R.archimedean (B / δ) with ⟨M1, hM1⟩
  let m0 := Nat.max 3 (Nat.max K (M1 + 1))
  refine ⟨m0, fun w m => ?_⟩
  rcases R.le_total R0 (R.max (R.abs w.re) (R.abs w.im)) with hext | hint
  · rcases gc_exterior_bound c hc w hext m with ⟨k, hk3, hle⟩
    exact ⟨k, Nat.le_trans hk3 (Nat.le_max_left _ _), hle⟩
  · by_cases hm : m ≤ m0
    · exact ⟨m, hm, R.le_refl _⟩
    · have hwx : R.abs w.re ≤ R0 := R.le_trans (R.le_max_left _ _) hint
      have hwy : R.abs w.im ≤ R0 := R.le_trans (R.le_max_right _ _) hint
      rcases hcomp w hwx hwy with ⟨k, hkK, hge⟩
      refine ⟨k, Nat.le_trans hkK (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)), ?_⟩
      -- Show |gcDeriv c m w| / m! ≤ B / m ≤ δ ≤ |gcDeriv c k w| / k!
      have hm_gt : M1 + 1 ≤ m := by
        have h1 : M1 + 1 ≤ m0 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        omega
      have hm_pos : (0 : R) < R.ofNat m := R.ofNat_pos (by omega)
      have hm_le_fact : m ≤ fact m := by
        cases m with
        | zero => omega
        | succ m' => rw [fact_succ]; have := fact_pos m'; exact Nat.le_mul_of_pos_right (m' + 1) this
      have hm_le_2pow : m ≤ 2 ^ m := by have := nat_le_two_pow m; omega
      have hinv_fact : R.inv (R.ofNat (fact m)) ≤ R.inv (R.ofNat m) :=
        R.inv_le_inv hm_pos (R.ofNat_le_ofNat hm_le_fact)
      have hinv_2pow : R.inv (R.ofNat (2 ^ m)) ≤ R.inv (R.ofNat m) :=
        R.inv_le_inv hm_pos (R.ofNat_le_ofNat hm_le_2pow)
      have hgc_ub : C.cabs (gcDeriv c m w) / R.ofNat (fact m) ≤ B * R.inv (R.ofNat m) := by
        unfold gcDeriv
        have htri := R.mul_le_mul_of_nonneg_right (C.cabs_add_le (c * psiDeriv m w) (hDeriv m w))
          (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos m))))
        rw [R.right_distrib, C.cabs_mul] at htri
        have h1 : C.cabs c * C.cabs (psiDeriv m w) * R.inv (R.ofNat (fact m)) ≤
                  C.cabs c * (R.ofNat 4 * rexp R0) * R.inv (R.ofNat m) := by
          have ha := R.mul_le_mul_of_nonneg_left (R.le_trans (psiDeriv_cabs_le m w)
            (R.mul_le_mul_of_nonneg_left (rexp_le_rexp hint) (R.ofNat_nonneg 4))) (C.cabs_nonneg c)
          exact R.le_trans
            (R.mul_le_mul_of_nonneg_right ha (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos m)))))
            (R.mul_le_mul_of_nonneg_left hinv_fact (R.mul_nonneg (C.cabs_nonneg c) (R.mul_nonneg (R.ofNat_nonneg 4) (R.le_of_lt (rexp_pos R0)))))
        have h2 : C.cabs (hDeriv m w) * R.inv (R.ofNat (fact m)) ≤
                  R.inv (R.ofNat 25) * rexp ((2 * R0 + 2) / R.ofNat 7) * R.inv (R.ofNat m) := by
          have ha := h_deriv_bound_all w m
          rw [R.div_eq_mul_inv] at ha
          have hexp : rexp ((C.cabs w + 2) / R.ofNat 7) ≤ rexp ((2 * R0 + 2) / R.ofNat 7) :=
            rexp_le_rexp (R.mul_le_mul_of_nonneg_right
              (R.add_le_add_right (R.le_trans (cabs_le_two_max w) (R.mul_le_mul_of_nonneg_left hint (R.ofNat_nonneg 2))) 2)
              (R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 7 by decide)))))
          have h25nn : 0 ≤ R.inv (R.ofNat 25) := R.le_of_lt (R.inv_pos (R.ofNat_pos (show 0 < 25 by decide)))
          have hb : R.inv (R.ofNat 25) * R.inv (R.ofNat (2 ^ m)) * rexp ((C.cabs w + 2) / R.ofNat 7) ≤
                    R.inv (R.ofNat 25) * rexp ((2 * R0 + 2) / R.ofNat 7) * R.inv (R.ofNat m) := by
            have hstep1 := R.mul_le_mul_of_nonneg_left hexp (R.mul_nonneg h25nn (R.le_of_lt (R.inv_pos (R.ofNat_pos (Nat.pow_pos (a := 2) (n := m) (show 0 < 2 by decide))))))
            have hstep2 := R.mul_le_mul_of_nonneg_left hinv_2pow (R.mul_nonneg h25nn (R.le_of_lt (rexp_pos ((2 * R0 + 2) / R.ofNat 7))))
            have hcomm : R.inv (R.ofNat 25) * R.inv (R.ofNat (2 ^ m)) * rexp ((2 * R0 + 2) / R.ofNat 7) =
                         R.inv (R.ofNat 25) * rexp ((2 * R0 + 2) / R.ofNat 7) * R.inv (R.ofNat (2 ^ m)) := by
              rw [R.mul_assoc, R.mul_comm (R.inv (R.ofNat (2 ^ m))), ← R.mul_assoc]
            exact R.le_trans hstep1 (by rw [hcomm]; exact hstep2)
          exact R.le_trans ha hb
        have hsum := R.add_le_add h1 h2
        rw [← R.right_distrib (C.cabs c * (R.ofNat 4 * rexp R0))] at hsum
        rw [R.div_eq_mul_inv]
        exact R.le_trans htri hsum
      have hB_le : B * R.inv (R.ofNat m) ≤ δ := by
        have hlt : B / δ < R.ofNat m := R.lt_of_lt_of_le hM1 (R.ofNat_le_ofNat (by omega))
        have hδne : δ ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hδ)
        have hmne : R.ofNat m ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hm_pos)
        have h1 := R.mul_lt_mul_of_pos_right (R.mul_lt_mul_of_pos_right hlt hδ) (R.inv_pos hm_pos)
        have hL : B / δ * δ * R.inv (R.ofNat m) = B * R.inv (R.ofNat m) := by
          rw [R.div_eq_mul_inv, R.mul_assoc B, R.mul_comm (R.inv δ), R.mul_inv_cancel hδne, R.mul_one]
        have hR' : R.ofNat m * δ * R.inv (R.ofNat m) = δ := by
          rw [R.mul_comm (R.ofNat m) δ, R.mul_assoc, R.mul_inv_cancel hmne, R.mul_one]
        rw [hL, hR'] at h1; exact R.le_of_lt h1
      exact R.le_trans hgc_ub (R.le_trans hB_le hge)

/-! ### 8.6: Formal Statement and Complete Disproof of Problem 16 (Conjecture 4) -/

abbrev Cn (n : Nat) : Type := Fin n → C

def stdBasis (n : Nat) (j : Fin n) : Cn n :=
  fun i => if i = j then 1 else 0

def updateCoord {n : Nat} (z : Cn n) (j : Fin n) (w : C) : Cn n :=
  fun i => if i = j then w else z i

def sliceN {n : Nat} (F : Cn n → C) (z b : Cn n) (t : C) : C :=
  F (fun i => z i + b i * t)

def HasDirDerivN {n : Nat} (F : Cn n → C) (z b : Cn n) (m : Nat) (v : C) : Prop :=
  ∃ D : Nat → C → C, HasIterCDeriv (sliceN F z b) D ∧ D m 0 = v

theorem HasDirDerivN.unique {n : Nat} {F : Cn n → C} {z b : Cn n} {m : Nat} {v1 v2 : C}
    (h1 : HasDirDerivN F z b m v1) (h2 : HasDirDerivN F z b m v2) : v1 = v2 := by
  rcases h1 with ⟨D1, hD1, hv1⟩
  rcases h2 with ⟨D2, hD2, hv2⟩
  rw [← hv1, ← hv2]
  exact HasIterCDeriv.unique hD1 hD2 m 0

/-- An entire function on C^n has all directional derivatives along every complex line. -/
def IsEntireCn {n : Nat} (F : Cn n → C) : Prop :=
  ∀ (z b : Cn n), ∃ D : Nat → C → C, HasIterCDeriv (sliceN F z b) D

/-- Positive continuous weight function l : C → R_+ as in Conjecture 4. -/
def IsContinuousPos (l : C → R) : Prop :=
  (∀ w : C, 0 < l w) ∧
  (∀ w0 : C, ∀ ε : R, 0 < ε → ∃ ρ : R, 0 < ρ ∧ ∀ w : C, C.cabs (w - w0) < ρ → R.abs (l w - l w0) < ε)

/-- Bounded L-index in direction b in C^n (Bandura & Skaskiv 2015, inequality (1), p. 103). -/
def HasBoundedLIndexInDirN {n : Nat} (F : Cn n → C) (L : Cn n → R) (b : Cn n) : Prop :=
  ∃ m0 : Nat, ∀ (z : Cn n) (m : Nat) (vm : C),
    HasDirDerivN F z b m vm →
    ∃ k : Nat, k ≤ m0 ∧ ∃ vk : C,
      HasDirDerivN F z b k vk ∧
      C.cabs vm / (R.ofNat (fact m) * R.rpow (L z) m) ≤
      C.cabs vk / (R.ofNat (fact k) * R.rpow (L z) k)

/-- Bounded l-index of a one-variable entire function f : C → C. -/
def HasBoundedLIndex1D (f : C → C) (l : C → R) : Prop :=
  ∃ m0 : Nat, ∀ (w : C) (m : Nat) (vm : C),
    (∃ D : Nat → C → C, HasIterCDeriv f D ∧ D m w = vm) →
    ∃ k : Nat, k ≤ m0 ∧ ∃ vk : C,
      (∃ D : Nat → C → C, HasIterCDeriv f D ∧ D k w = vk) ∧
      C.cabs vm / (R.ofNat (fact m) * R.rpow (l w) m) ≤
      C.cabs vk / (R.ofNat (fact k) * R.rpow (l w) k)

def lconst (_ : C) : R := 1

theorem lconst_continuousPos : IsContinuousPos lconst := by
  refine ⟨fun _ => R.zero_lt_one, fun _ ε hε => ⟨1, R.zero_lt_one, fun _ _ => ?_⟩⟩
  unfold lconst
  rw [R.sub_eq_add_neg, R.add_neg_cancel, R.abs_zero]; exact hε

-- Linear composition of an iterated-differentiable function
theorem HasIterCDeriv.comp_linear_iter {f : C → C} {Df : Nat → C → C} (a b : C)
    (hf : HasIterCDeriv f Df) :
    HasIterCDeriv (fun t => f (a + b * t)) (fun k t => C.cpow b k * Df k (a + b * t)) := by
  refine ⟨funext fun t => by dsimp only; rw [C.cpow_zero, C.one_mul, hf.1], fun k t => ?_⟩
  have h1 := HasCDerivAt.comp_linear a b t (hf.2 k (a + b * t))
  have h2 := HasCDerivAt.const_mul (C.cpow b k) h1
  have heq : C.cpow b k * (Df (k + 1) (a + b * t) * b) = C.cpow b (k + 1) * Df (k + 1) (a + b * t) := by
    rw [C.cpow_succ, C.mul_comm (Df (k + 1) (a + b * t)) b, ← C.mul_assoc]
  rwa [heq] at h2

-- Product rule for HasIterCDeriv (Leibniz formula)
theorem HasIterCDeriv.mul {f g : C → C} {Df Dg : Nat → C → C}
    (hf : HasIterCDeriv f Df) (hg : HasIterCDeriv g Dg) :
    HasIterCDeriv (fun t => f t * g t)
      (fun k t => finSumC (fun j => C.ofNat (binom k j) * Df j t * Dg (k - j) t) (k + 1)) := by
  refine ⟨funext fun t => ?_, fun k t => ?_⟩
  · dsimp only
    rw [finSumC_succ, finSumC_zero, C.zero_add, binom_zero, Nat.sub_zero, hf.1, hg.1]
    have h1 : C.ofNat 1 = 1 := rfl
    rw [h1, C.one_mul]
  · -- Differentiate finite sum term-by-term using HasCDerivAt.mul
    have hsum_deriv : ∀ m, ∀ (u v : Nat → C → C), (∀ j, HasCDerivAt (u j) (v j t) t) →
        HasCDerivAt (fun s => finSumC (fun j => u j s) m) (finSumC (fun j => v j t) m) t := fun m u v huv => by
      induction m with
      | zero =>
        have h0 : (fun s => finSumC (fun j => u j s) 0) = (fun _ => 0) := funext fun _ => rfl
        rw [h0, finSumC_zero]; exact HasCDerivAt.const 0 t
      | succ m ihm =>
        have hs : (fun s => finSumC (fun j => u j s) (m + 1)) = (fun s => finSumC (fun j => u j s) m + u m s) :=
          funext fun s => finSumC_succ _ m
        rw [hs, finSumC_succ]
        exact HasCDerivAt.add ihm (huv m)
    have hterm_d : ∀ j, HasCDerivAt (fun s => C.ofNat (binom k j) * Df j s * Dg (k - j) s)
        (C.ofNat (binom k j) * Df (j + 1) t * Dg (k - j) t + C.ofNat (binom k j) * Df j t * Dg (k - j + 1) t) t := fun j => by
      have hd1 := HasCDerivAt.const_mul (C.ofNat (binom k j)) (hf.2 j t)
      have hprod := HasCDerivAt.mul hd1 (hg.2 (k - j) t)
      exact hprod
    have hD := hsum_deriv (k + 1)
      (fun j s => C.ofNat (binom k j) * Df j s * Dg (k - j) s)
      (fun j _ => C.ofNat (binom k j) * Df (j + 1) t * Dg (k - j) t + C.ofNat (binom k j) * Df j t * Dg (k - j + 1) t)
      hterm_d
    -- Identify the derivative sum with the (k+1)-th Leibniz sum
    have hident : finSumC (fun j => C.ofNat (binom k j) * Df (j + 1) t * Dg (k - j) t +
                                    C.ofNat (binom k j) * Df j t * Dg (k - j + 1) t) (k + 1) =
                  finSumC (fun j => C.ofNat (binom (k + 1) j) * Df j t * Dg (k + 1 - j) t) (k + 2) := by
      have hsplit_add : ∀ m, ∀ a b : Nat → C, finSumC (fun j => a j + b j) m = finSumC a m + finSumC b m := fun m a b => by
        induction m with
        | zero => rw [finSumC_zero, finSumC_zero, finSumC_zero, C.add_zero]
        | succ m ihm =>
          rw [finSumC_succ, finSumC_succ, finSumC_succ, ihm]
          let A := finSumC a m; let B := finSumC b m
          calc A + B + (a m + b m) = A + (B + (a m + b m)) := C.add_assoc _ _ _
            _ = A + ((a m + B) + b m) := by rw [← C.add_assoc B (a m) (b m), C.add_comm B (a m)]
            _ = (A + a m) + (B + b m) := by rw [C.add_assoc (a m) B (b m), ← C.add_assoc A (a m)]
      have hshift : ∀ m, ∀ u : Nat → C, finSumC u (m + 1) = u 0 + finSumC (fun j => u (j + 1)) m := fun m u => by
        induction m with
        | zero => rw [finSumC_succ, finSumC_zero, finSumC_zero, C.zero_add, C.add_zero]
        | succ m ihm => rw [finSumC_succ, ihm, finSumC_succ, C.add_assoc]
      rw [hsplit_add, finSumC_succ (fun j => C.ofNat (binom k j) * Df (j + 1) t * Dg (k - j) t) k,
          hshift k (fun j => C.ofNat (binom k j) * Df j t * Dg (k - j + 1) t)]
      rw [finSumC_succ (fun j => C.ofNat (binom (k + 1) j) * Df j t * Dg (k + 1 - j) t) (k + 1),
          hshift k (fun j => C.ofNat (binom (k + 1) j) * Df j t * Dg (k + 1 - j) t)]
      simp only [Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ, binom_zero, binom_self]
      have hmid : finSumC (fun j => C.ofNat (binom k j) * Df (j + 1) t * Dg (k - j) t) k +
                  finSumC (fun j => C.ofNat (binom k (j + 1)) * Df (j + 1) t * Dg (k - (j + 1) + 1) t) k =
                  finSumC (fun j => C.ofNat (binom (k + 1) (j + 1)) * Df (j + 1) t * Dg (k - j) t) k := by
        rw [← hsplit_add]
        have hcongr : ∀ m, (∀ j, j < m → j < k) →
            finSumC (fun j => C.ofNat (binom k j) * Df (j + 1) t * Dg (k - j) t +
                              C.ofNat (binom k (j + 1)) * Df (j + 1) t * Dg (k - (j + 1) + 1) t) m =
            finSumC (fun j => C.ofNat (binom (k + 1) (j + 1)) * Df (j + 1) t * Dg (k - j) t) m := fun m hm => by
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [finSumC_succ, finSumC_succ, ihm (fun j hj => hm j (by omega))]
            congr 1
            have hmk : m < k := hm m (by omega)
            have hsub : k - (m + 1) + 1 = k - m := by omega
            rw [hsub, binom_succ_succ]
            have hnat : C.ofNat (binom k m + binom k (m + 1)) = C.ofNat (binom k m) + C.ofNat (binom k (m + 1)) := by
              unfold C.ofNat; rw [R.ofNat_add, C.ofR_add]
            rw [hnat, C.right_distrib, C.right_distrib]
        exact hcongr k (fun _ hj => hj)
      let S1 := finSumC (fun j => C.ofNat (binom k j) * Df (j + 1) t * Dg (k - j) t) k
      let Tk := C.ofNat 1 * Df (k + 1) t * Dg 0 t
      let T0 := C.ofNat 1 * Df 0 t * Dg (k + 1) t
      let S2 := finSumC (fun j => C.ofNat (binom k (j + 1)) * Df (j + 1) t * Dg (k - (j + 1) + 1) t) k
      calc (S1 + Tk) + (T0 + S2) = T0 + ((S1 + S2) + Tk) := by
            calc (S1 + Tk) + (T0 + S2) = S1 + (Tk + (T0 + S2)) := C.add_assoc _ _ _
              _ = S1 + ((T0 + S2) + Tk) := by rw [C.add_comm Tk (T0 + S2)]
              _ = (S1 + (T0 + S2)) + Tk := (C.add_assoc _ _ _).symm
              _ = (T0 + (S1 + S2)) + Tk := by rw [← C.add_assoc S1 T0 S2, C.add_comm S1 T0, C.add_assoc T0 S1 S2]
              _ = T0 + ((S1 + S2) + Tk) := C.add_assoc _ _ _
        _ = (T0 + (S1 + S2)) + Tk := (C.add_assoc _ _ _).symm
        _ = (T0 + finSumC (fun j => C.ofNat (binom (k + 1) (j + 1)) * Df (j + 1) t * Dg (k - j) t) k) + Tk := by rw [hmid]
    rwa [hident] at hD

theorem hasIterCDeriv_cexp : HasIterCDeriv cexp (fun _ => cexp) :=
  ⟨rfl, fun _ z => cexp_deriv z⟩

/-- The explicit counterexample to Problem 16 (Conjecture 4) in C^n (n ≥ 2):
    F(z_1, ..., z_n) = exp(z_1) * psi(z_n) + h(z_n). -/
noncomputable def F16 (n : Nat) (hn : 2 ≤ n) (z : Cn n) : C :=
  cexp (z ⟨0, by omega⟩) * psi (z ⟨n - 1, by omega⟩) + hFunc (z ⟨n - 1, by omega⟩)

theorem F16_isEntire (n : Nat) (hn : 2 ≤ n) : IsEntireCn (F16 n hn) := by
  intro z b
  let i0 : Fin n := ⟨0, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have h1 := HasIterCDeriv.comp_linear_iter (z i0) (b i0) hasIterCDeriv_cexp
  have h2 := HasIterCDeriv.comp_linear_iter (z ilast) (b ilast) hasIterCDeriv_psi
  have h3 := HasIterCDeriv.comp_linear_iter (z ilast) (b ilast) hasIterCDeriv_h
  have hprod := HasIterCDeriv.mul h1 h2
  have hsum := HasIterCDeriv.add hprod h3
  have hfun : (fun t => cexp (z i0 + b i0 * t) * psi (z ilast + b ilast * t) + hFunc (z ilast + b ilast * t)) =
              sliceN (F16 n hn) z b := funext fun t => by unfold sliceN F16; rfl
  rw [hfun] at hsum
  exact ⟨_, hsum⟩

-- Exact directional derivative of F16 along e_j for j < n - 1
theorem F16_dirDeriv_ej (n : Nat) (hn : 2 ≤ n) (j : Fin n) (hj : j.val < n - 1) (z : Cn n) (m : Nat) :
    HasDirDerivN (F16 n hn) z (stdBasis n j) m
      (if m = 0 then F16 n hn z else if j.val = 0 then cexp (z ⟨0, by omega⟩) * psi (z ⟨n - 1, by omega⟩) else 0) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hne_last : ilast ≠ j := fun h => by
    have hv := congrArg Fin.val h; change n - 1 = j.val at hv; omega
  have hlast_val : ∀ t : C, z ilast + stdBasis n j ilast * t = z ilast := fun t => by
    unfold stdBasis
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne_last), C.zero_mul, C.add_zero]
  by_cases hj0 : j.val = 0
  · have hjeq : i0 = j := Fin.ext (by change 0 = j.val; omega)
    have h0_val : ∀ t : C, z i0 + stdBasis n j i0 * t = z i0 + t := fun t => by
      unfold stdBasis; rw [ite_eq_left_iff.mpr (fun h => absurd hjeq h), C.one_mul]
    have hslice : sliceN (F16 n hn) z (stdBasis n j) =
                  fun t => cexp (z i0 + 1 * t) * psi (z ilast) + hFunc (z ilast) := funext fun t => by
      unfold sliceN F16
      dsimp only
      change cexp (z i0 + stdBasis n j i0 * t) * psi (z ilast + stdBasis n j ilast * t) +
             hFunc (z ilast + stdBasis n j ilast * t) = _
      rw [h0_val t, hlast_val t, C.one_mul]
    have h1 := HasIterCDeriv.comp_linear_iter (z i0) 1 hasIterCDeriv_cexp
    have h2 : HasIterCDeriv (fun t => cexp (z i0 + 1 * t) * psi (z ilast))
                            (fun k t => psi (z ilast) * (C.cpow 1 k * cexp (z i0 + 1 * t))) := by
      have hc := HasIterCDeriv.const_mul (psi (z ilast)) h1
      have hfun : (fun t => psi (z ilast) * cexp (z i0 + 1 * t)) = (fun t => cexp (z i0 + 1 * t) * psi (z ilast)) :=
        funext fun t => C.mul_comm _ _
      rwa [hfun] at hc
    have h3 : HasIterCDeriv (fun _ : C => hFunc (z ilast)) (fun k _ => if k = 0 then hFunc (z ilast) else 0) :=
      ⟨rfl, fun k t => by
        cases k with
        | zero => exact HasCDerivAt.const (hFunc (z ilast)) t
        | succ k => exact HasCDerivAt.const 0 t⟩
    have hsum := HasIterCDeriv.add h2 h3
    rw [← hslice] at hsum
    refine ⟨_, hsum, ?_⟩
    have hpow1 : ∀ k, C.cpow 1 k = 1 := fun k => by
      induction k with
      | zero => rfl
      | succ k ihk => rw [C.cpow_succ, ihk, C.mul_one]
    simp only [hpow1 m, C.one_mul, C.mul_zero, C.add_zero]
    cases m with
    | zero =>
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ite_eq_left_iff.mpr (fun h => absurd rfl h), C.mul_comm]
      rfl
    | succ m =>
      rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero m)),
          ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero m)),
          ite_eq_left_iff.mpr (fun h => absurd hj0 h), C.add_zero, C.mul_comm]
  · have hne0 : i0 ≠ j := fun h => hj0 (congrArg Fin.val h).symm
    have hslice : sliceN (F16 n hn) z (stdBasis n j) = fun _ => F16 n hn z := funext fun t => by
      unfold sliceN F16
      dsimp only
      change cexp (z i0 + stdBasis n j i0 * t) * psi (z ilast + stdBasis n j ilast * t) +
             hFunc (z ilast + stdBasis n j ilast * t) = _
      have h0 : z i0 + stdBasis n j i0 * t = z i0 := by
        unfold stdBasis; rw [ite_eq_right_iff.mpr (fun h => absurd h hne0), C.zero_mul, C.add_zero]
      rw [h0, hlast_val t]
    have hc : HasIterCDeriv (fun _ : C => F16 n hn z) (fun k _ => if k = 0 then F16 n hn z else 0) :=
      ⟨rfl, fun k t => by
        cases k with
        | zero => exact HasCDerivAt.const (F16 n hn z) t
        | succ k => exact HasCDerivAt.const 0 t⟩
    rw [← hslice] at hc
    refine ⟨_, hc, ?_⟩
    cases m with
    | zero =>
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    | succ m =>
      rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero m)),
          ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero m)),
          ite_eq_right_iff.mpr (fun h => absurd h hj0)]

/-- F16 has bounded l_j-index (index <= 1) in EVERY direction e_j for j in {1, ..., n - 1}. -/
theorem F16_bounded_ej (n : Nat) (hn : 2 ≤ n) (j : Fin n) (hj : j.val < n - 1) :
    HasBoundedLIndexInDirN (F16 n hn) (fun z => lconst (z j)) (stdBasis n j) := by
  refine ⟨1, fun z m vm hvm => ?_⟩
  have hvm_eq := HasDirDerivN.unique hvm (F16_dirDeriv_ej n hn j hj z m)
  rw [hvm_eq]; unfold lconst; rw [rpow_one_eq, R.mul_one]
  by_cases hm1 : m ≤ 1
  · refine ⟨m, hm1, _, F16_dirDeriv_ej n hn j hj z m, ?_⟩
    rw [rpow_one_eq, R.mul_one]; exact R.le_refl _
  · refine ⟨1, Nat.le_refl 1, _, F16_dirDeriv_ej n hn j hj z 1, ?_⟩
    rw [rpow_one_eq, R.mul_one]
    have hm_ne0 : m ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hm_ne0),
        ite_eq_right_iff.mpr (fun h => absurd h (show (1 : Nat) ≠ 0 by decide))]
    have hinv_le : R.inv (R.ofNat (fact m)) ≤ R.inv (R.ofNat (fact 1)) :=
      R.inv_le_inv (R.ofNat_pos (fact_pos 1)) (R.ofNat_le_ofNat (fact_pos m))
    exact R.mul_le_mul_of_nonneg_left hinv_le (C.cabs_nonneg _)

/-- For EVERY fixed (z_1, ..., z_{n-1}) in C^{n-1}, z_n |-> F16(z_1, ..., z_n) has bounded l_n-index! -/
theorem F16_slice_bounded_en (n : Nat) (hn : 2 ≤ n) (z : Cn n) :
    HasBoundedLIndex1D (fun w => F16 n hn (updateCoord z ⟨n - 1, by omega⟩ w)) lconst := by
  let i0 : Fin n := ⟨0, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hne : i0 ≠ ilast := fun h => by
    have hv := congrArg Fin.val h; change 0 = n - 1 at hv; omega
  have hfun : (fun w => F16 n hn (updateCoord z ilast w)) = gc (cexp (z i0)) := funext fun w => by
    unfold F16 updateCoord gc
    change cexp (if i0 = ilast then w else z i0) * psi (if ilast = ilast then w else z ilast) +
           hFunc (if ilast = ilast then w else z ilast) = _
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  rw [hfun]
  have hcne : cexp (z i0) ≠ 0 := fun h0 => by
    have hc := congrArg C.cabs h0
    rw [cabs_cexp, C.cabs_zero] at hc
    exact R.lt_irrefl 0 (hc ▸ rexp_pos (z i0).re)
  rcases gc_bounded_index (cexp (z i0)) hcne with ⟨m0, hm0⟩
  refine ⟨m0, fun w m vm ⟨D, hD, hvm⟩ => ?_⟩
  have hvm_eq : vm = gcDeriv (cexp (z i0)) m w := by
    rw [← hvm]; exact HasIterCDeriv.unique hD (hasIterCDeriv_gc (cexp (z i0))) m w
  rcases hm0 w m with ⟨k, hk, hle⟩
  refine ⟨k, hk, gcDeriv (cexp (z i0)) k w, ⟨gcDeriv (cexp (z i0)), hasIterCDeriv_gc (cexp (z i0)), rfl⟩, ?_⟩
  unfold lconst; rw [rpow_one_eq, rpow_one_eq, R.mul_one, R.mul_one, hvm_eq]
  exact hle

-- Exact directional derivative of F16 along e_n
theorem F16_dirDeriv_en (n : Nat) (hn : 2 ≤ n) (z : Cn n) (m : Nat) :
    HasDirDerivN (F16 n hn) z (stdBasis n ⟨n - 1, by omega⟩) m
      (gcDeriv (cexp (z ⟨0, by omega⟩)) m (z ⟨n - 1, by omega⟩)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hne : i0 ≠ ilast := fun h => by
    have hv := congrArg Fin.val h; change 0 = n - 1 at hv; omega
  have hslice : sliceN (F16 n hn) z (stdBasis n ilast) = fun t => gc (cexp (z i0)) (z ilast + 1 * t) := funext fun t => by
    unfold sliceN F16 stdBasis gc
    dsimp only
    change cexp (z i0 + (if i0 = ilast then 1 else 0) * t) * psi (z ilast + (if ilast = ilast then 1 else 0) * t) +
           hFunc (z ilast + (if ilast = ilast then 1 else 0) * t) = _
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ite_eq_left_iff.mpr (fun h => absurd rfl h), C.zero_mul, C.add_zero]
  have h1 := HasIterCDeriv.comp_linear_iter (z ilast) 1 (hasIterCDeriv_gc (cexp (z i0)))
  rw [← hslice] at h1
  refine ⟨_, h1, ?_⟩
  have hpow1 : ∀ k, C.cpow 1 k = 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ihk => rw [C.cpow_succ, ihk, C.mul_one]
  rw [hpow1 m, C.one_mul, C.mul_zero, C.add_zero]

/-- F16 has UNBOUNDED l_n-index in direction e_n! -/
theorem F16_unbounded_en (n : Nat) (hn : 2 ≤ n) :
    ¬ HasBoundedLIndexInDirN (F16 n hn) (fun z => lconst (z ⟨n - 1, by omega⟩)) (stdBasis n ⟨n - 1, by omega⟩) := by
  intro ⟨m0, hm0⟩
  let d := m0 + 1
  have hd : 1 ≤ d := by omega
  let a : C := C.ofNat (16 ^ d)
  rcases hFunc_zero_mult d hd with ⟨hzero, hnonzero⟩
  have hpos_num : 0 < C.cabs (hDeriv d a) := by
    rcases R.lt_trichotomy 0 (C.cabs (hDeriv d a)) with hp | hz | hn'
    · exact hp
    · exact absurd (C.cabs_eq_zero.mp hz.symm) hnonzero
    · exact absurd hn' (R.le_iff_not_lt.mp (C.cabs_nonneg _))
  let γ : R := C.cabs (hDeriv d a) / R.ofNat (fact d)
  have hγ : 0 < γ := R.div_pos hpos_num (R.ofNat_pos (fact_pos d))
  let M_a : R := R.max (R.abs a.re) (R.abs a.im)
  rcases R.archimedean (R.ofNat 8 * rexp M_a / γ) with ⟨N, hN⟩
  let N1 := N + 1
  let i0 : Fin n := ⟨0, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hne : i0 ≠ ilast := fun h => by
    have hv := congrArg Fin.val h; change 0 = n - 1 at hv; omega
  let z0 : Cn n := fun i => if i = i0 then C.ofR (-R.ofNat N1) else if i = ilast then a else 0
  have hz0_0 : z0 i0 = C.ofR (-R.ofNat N1) := by unfold z0; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  have hz0_last : z0 ilast = a := by
    unfold z0
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne.symm), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  -- Apply hm0 at z0 with m = d
  rcases hm0 z0 d (gcDeriv (cexp (z0 i0)) d (z0 ilast)) (F16_dirDeriv_en n hn z0 d) with ⟨k, hk, vk, hvk, hineq⟩
  have hvk_eq := HasDirDerivN.unique hvk (F16_dirDeriv_en n hn z0 k)
  rw [hvk_eq, hz0_0, hz0_last] at hineq
  unfold lconst at hineq; rw [rpow_one_eq, rpow_one_eq, R.mul_one, R.mul_one] at hineq
  -- Compute |c| = |cexp (-N1)| = rexp (-N1) < γ / (8 * rexp M_a)
  let c : C := cexp (C.ofR (-R.ofNat N1))
  have hc_lt : R.ofNat 8 * (C.cabs c * rexp M_a) < γ := by
    have hc_eq : C.cabs c = rexp (-R.ofNat N1) := cabs_cexp (C.ofR (-R.ofNat N1))
    have hrexp_inv : rexp (-R.ofNat N1) * rexp (R.ofNat N1) = 1 := by
      rw [← rexp_add, R.add_comm, R.add_neg_cancel, rexp_zero]
    have hN1_le : R.ofNat N1 ≤ rexp (R.ofNat N1) := by
      have h1 := rexp_ge_one_add (R.ofNat_nonneg N1)
      exact R.le_trans (by have := R.add_le_add_right (R.le_of_lt R.zero_lt_one) (R.ofNat N1); rwa [R.zero_add] at this) h1
    have hN1_pos : (0 : R) < R.ofNat N1 := R.ofNat_pos (Nat.succ_pos N)
    have hN1_ne : R.ofNat N1 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hN1_pos)
    have hcexp_le : C.cabs c ≤ R.inv (R.ofNat N1) := by
      rw [hc_eq]
      have h1 := R.mul_le_mul_of_nonneg_left hN1_le (R.le_of_lt (rexp_pos (-R.ofNat N1)))
      rw [hrexp_inv] at h1
      have h2 := R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos hN1_pos))
      rwa [R.mul_assoc, R.mul_inv_cancel hN1_ne, R.mul_one, R.one_mul] at h2
    have hlt_N1 : R.ofNat 8 * rexp M_a / γ < R.ofNat N1 :=
      R.lt_of_lt_of_le hN (R.ofNat_le_ofNat (Nat.le_succ N))
    have hγne : γ ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hγ)
    have hstep := R.mul_lt_mul_of_pos_right (R.mul_lt_mul_of_pos_right hlt_N1 hγ) (R.inv_pos hN1_pos)
    have hL : R.ofNat 8 * rexp M_a / γ * γ * R.inv (R.ofNat N1) = R.ofNat 8 * (R.inv (R.ofNat N1) * rexp M_a) := by
      rw [R.div_eq_mul_inv, R.mul_assoc (R.ofNat 8 * rexp M_a), R.mul_comm (R.inv γ), R.mul_inv_cancel hγne, R.mul_one,
          R.mul_assoc, R.mul_comm (rexp M_a)]
    have hR' : R.ofNat N1 * γ * R.inv (R.ofNat N1) = γ := by
      rw [R.mul_comm (R.ofNat N1) γ, R.mul_assoc, R.mul_inv_cancel hN1_ne, R.mul_one]
    rw [hL, hR'] at hstep
    exact R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left (R.mul_le_mul_of_nonneg_right hcexp_le (R.le_of_lt (rexp_pos M_a))) (R.ofNat_nonneg 8)) hstep
  -- Upper bound RHS (at k ≤ m0 < d, where hDeriv k a = 0):
  have hrhs_ub : C.cabs (gcDeriv c k a) / R.ofNat (fact k) ≤ R.ofNat 4 * (C.cabs c * rexp M_a) := by
    unfold gcDeriv
    rw [hzero k (by omega), C.add_zero, C.cabs_mul]
    have hinv1 : R.inv (R.ofNat (fact k)) ≤ 1 := by
      have hi := R.inv_le_inv R.zero_lt_one (R.ofNat_le_ofNat (fact_pos k))
      have hi1 : R.inv 1 = 1 := by
        have h := R.mul_inv_cancel (show (1 : R) ≠ 0 from fun h0 => R.lt_irrefl 0 (h0 ▸ R.zero_lt_one))
        rwa [R.one_mul] at h
      rwa [hi1] at hi
    have h1 : C.cabs c * C.cabs (psiDeriv k a) / R.ofNat (fact k) ≤ C.cabs c * C.cabs (psiDeriv k a) := by
      rw [R.div_eq_mul_inv]
      have ha := R.mul_le_mul_of_nonneg_left hinv1 (R.mul_nonneg (C.cabs_nonneg c) (C.cabs_nonneg (psiDeriv k a)))
      rwa [R.mul_one] at ha
    have h2 : C.cabs c * C.cabs (psiDeriv k a) ≤ R.ofNat 4 * (C.cabs c * rexp M_a) := by
      have h := R.mul_le_mul_of_nonneg_left (psiDeriv_cabs_le k a) (C.cabs_nonneg c)
      rwa [R.mul_comm (C.cabs c) (R.ofNat 4 * rexp M_a), R.mul_assoc, R.mul_comm (rexp M_a)] at h
    exact R.le_trans h1 h2
  -- Lower bound LHS (at d): γ - 4 * |c| * rexp M_a ≤ |gcDeriv c d a| / d!
  have hlhs_lb : γ - R.ofNat 4 * (C.cabs c * rexp M_a) ≤ C.cabs (gcDeriv c d a) / R.ofNat (fact d) := by
    unfold gcDeriv
    have htri : C.cabs (hDeriv d a) ≤ C.cabs (c * psiDeriv d a + hDeriv d a) + C.cabs (c * psiDeriv d a) := by
      have hid : hDeriv d a = (c * psiDeriv d a + hDeriv d a) + -(c * psiDeriv d a) := by
        rw [C.add_comm (c * psiDeriv d a), C.add_assoc, C.add_neg_cancel, C.add_zero]
      conv => lhs; rw [hid]
      have h1 := C.cabs_add_le (c * psiDeriv d a + hDeriv d a) (-(c * psiDeriv d a))
      rwa [C.cabs_neg] at h1
    have hdiv := R.mul_le_mul_of_nonneg_right htri (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos d))))
    rw [R.right_distrib, C.cabs_mul] at hdiv
    have hpsi_ub : C.cabs c * C.cabs (psiDeriv d a) * R.inv (R.ofNat (fact d)) ≤ R.ofNat 4 * (C.cabs c * rexp M_a) := by
      have hinv1 : R.inv (R.ofNat (fact d)) ≤ 1 := by
        have hi := R.inv_le_inv R.zero_lt_one (R.ofNat_le_ofNat (fact_pos d))
        have hi1 : R.inv 1 = 1 := by
          have h := R.mul_inv_cancel (show (1 : R) ≠ 0 from fun h0 => R.lt_irrefl 0 (h0 ▸ R.zero_lt_one))
          rwa [R.one_mul] at h
        rwa [hi1] at hi
      have h1 := R.mul_le_mul_of_nonneg_left hinv1 (R.mul_nonneg (C.cabs_nonneg c) (C.cabs_nonneg (psiDeriv d a)))
      rw [R.mul_one] at h1
      have h2 := R.mul_le_mul_of_nonneg_left (psiDeriv_cabs_le d a) (C.cabs_nonneg c)
      rw [R.mul_comm (C.cabs c) (R.ofNat 4 * rexp M_a), R.mul_assoc, R.mul_comm (rexp M_a)] at h2
      exact R.le_trans h1 h2
    have hsub := R.add_le_add_right (R.le_trans hdiv (R.add_le_add_left hpsi_ub _)) (-(R.ofNat 4 * (C.cabs c * rexp M_a)))
    rw [R.add_assoc, R.add_neg_cancel, R.add_zero] at hsub
    exact hsub
  -- Combine: γ - 4*|c|*e^{M_a} ≤ 4*|c|*e^{M_a} ⟹ γ ≤ 8*|c|*e^{M_a}, contradicting hc_lt!
  have hcomb : γ - R.ofNat 4 * (C.cabs c * rexp M_a) ≤ R.ofNat 4 * (C.cabs c * rexp M_a) :=
    R.le_trans hlhs_lb (R.le_trans hineq hrhs_ub)
  have hadd := R.add_le_add_right hcomb (R.ofNat 4 * (C.cabs c * rexp M_a))
  rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, ← R.right_distrib, ← R.ofNat_add] at hadd
  exact R.lt_irrefl γ (R.lt_of_le_of_lt hadd hc_lt)

/-- Main Theorem: Complete Disproof of Problem 16 (Conjecture 4) of Bandura & Skaskiv (2015)
    for EVERY dimension n ≥ 2. -/
theorem problem16_conjecture4_disproved (n : Nat) (hn : 2 ≤ n) :
    ¬ (∀ (l : C → R) (F : Cn n → C),
        IsContinuousPos l →
        IsEntireCn F →
        (∀ j : Fin n, j.val < n - 1 → HasBoundedLIndexInDirN F (fun z => l (z j)) (stdBasis n j)) →
        (∀ z : Cn n, HasBoundedLIndex1D (fun w => F (updateCoord z ⟨n - 1, by omega⟩ w)) l) →
        HasBoundedLIndexInDirN F (fun z => l (z ⟨n - 1, by omega⟩)) (stdBasis n ⟨n - 1, by omega⟩)) := by
  intro hconj
  exact F16_unbounded_en n hn
    (hconj lconst (F16 n hn) lconst_continuousPos (F16_isEntire n hn)
      (F16_bounded_ej n hn) (F16_slice_bounded_en n hn))

end BanduraSkaskiv2015P16

#print axioms BanduraSkaskiv2015P16.problem16_conjecture4_disproved
#print axioms BanduraSkaskiv2015P16.F16_isEntire
#print axioms BanduraSkaskiv2015P16.F16_bounded_ej
#print axioms BanduraSkaskiv2015P16.F16_slice_bounded_en
#print axioms BanduraSkaskiv2015P16.F16_unbounded_en

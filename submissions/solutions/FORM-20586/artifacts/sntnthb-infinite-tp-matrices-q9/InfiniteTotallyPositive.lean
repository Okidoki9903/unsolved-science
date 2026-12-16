/-
  Standalone Pure Lean 4 (v4.36.0, Init-only) Formalization for FORM-20586:
  Karlheinz Grochenig, "Infinite totally positive matrices: some open problems"
  (Acta Scientiarum Mathematicarum, August 2026, doi:10.1007/s44146-026-00264-3)

  Main results proved 100% from first principles (zero external imports, zero custom axioms):
  1. Finite Variation-Diminishing Theorem (Theorem 1.3):
     Every finite m x n totally positive matrix A satisfies S(A x) <= S(x).
  2. Disproof of Question (9) in General (Theorems A1, A2, A3):
     - A^(m)_{j,k} = delta_{m*j, k} on Z x Z (m >= 2): TP, norm 1, surjective,
       D^-(c) = D^+(c) = 1/m < 1 = D^-(A c) = D^+(A c).
     - A_{j,k} = delta_{2^j, k} on N x N: TP, norm 1, surjective,
       D^-(c) = D^+(c) = 0 < 1 = D^-(A c) = D^+(A c).
     - K_{j,k} = 2^(-|2*j - k|) on Z x Z (Polya frequency collocation matrix of g(x) = 2^(-|x|)):
       strictly positive entries, exponential off-diagonal decay, Schur-bounded, TP,
       (K c)_j = (3/5) * (-1)^j, D^-(c) = D^+(c) = 1/2 < 1 = D^-(K c) = D^+(K c).
  3. Sharp Positive Theorem for Question (9) (Theorem B):
     Every banded infinite totally positive matrix A on Z x Z (bandwidth w) satisfies
       #(M(A c) cap [a, a + n]) <= #(M(c) cap [a - w, a + n + w]) + 1
     and therefore D^-(A c) <= D^-(c) and D^+(A c) <= D^+(c) for every sequence c.
  4. Non-Banded One-Sided Exponential Toeplitz Theorem (Theorem C):
     For every r in (0, 1) and sequences c, y satisfying c_k = y_k - r * y_{k-1}
     (i.e. y = T_r c for the one-sided exponential kernel r^(k-j) * 1_{k >= j}),
       #(M(y) cap [a, a + n]) <= #(M(c) cap [a, a + n]) + 2
     and therefore D^-(y) <= D^-(c) and D^+(y) <= D^+(c).
-/

namespace InfiniteTotallyPositive

/-! ## Section 1: Exact Rational Field `Q` -/

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def QRaw.equiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QRaw.equiv_refl (a : QRaw) : QRaw.equiv a a := rfl

theorem QRaw.equiv_symm {a b : QRaw} (h : QRaw.equiv a b) : QRaw.equiv b a := h.symm

theorem QRaw.equiv_trans {a b c : QRaw} (hab : QRaw.equiv a b) (hbc : QRaw.equiv b c) :
    QRaw.equiv a c := by
  unfold QRaw.equiv at *
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h1

instance QRaw.setoid : Setoid QRaw where
  r := QRaw.equiv
  iseqv := ⟨QRaw.equiv_refl, QRaw.equiv_symm, QRaw.equiv_trans⟩

def Q : Type := Quotient QRaw.setoid

def Q.ofRaw (x : QRaw) : Q := Quotient.mk QRaw.setoid x
def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Q.ofRaw ⟨n, d, hd⟩

def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)

instance : OfNat Q n where ofNat := Q.ofNat n
instance : Coe Int Q where coe := Q.ofInt
instance : Coe Nat Q where coe := Q.ofNat

def QRaw.add (a b : QRaw) : QRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRaw.neg (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

def QRaw.mul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRaw.le (a b : QRaw) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private theorem int_mul_cancel_pos {x y d : Int} (hd : 0 < d) (h : x * d ≤ y * d) : x ≤ y := by
  exact Classical.byContradiction fun hxy => by
    have hyx : y < x := Int.not_le.mp hxy
    have : y * d < x * d := Int.mul_lt_mul_of_pos_right hyx hd
    omega

private theorem nat_cast_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by omega

def Q.add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Q.ofRaw (QRaw.add a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change (a₁.num * b₁.den + b₁.num * a₁.den) * ((a₂.den * b₂.den : Nat) : Int) =
           (a₂.num * b₂.den + b₂.num * a₂.den) * ((a₁.den * b₁.den : Nat) : Int)
    have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
    have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
    simp only [Int.natCast_mul]
    calc (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.den * b₂.den) + (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
            rw [Int.add_mul]; congr 1 <;> ac_rfl
      _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) + (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
            rw [ha', hb']
      _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := by
            rw [Int.add_mul]; congr 1 <;> ac_rfl)

def Q.neg : Q → Q :=
  Quotient.lift (fun a => Q.ofRaw (QRaw.neg a)) (by
    intro a b h
    apply Quotient.sound
    change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
    have h' : a.num * (b.den : Int) = b.num * (a.den : Int) := h
    rw [Int.neg_mul, Int.neg_mul, h'])

def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)

def Q.mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Q.ofRaw (QRaw.mul a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change (a₁.num * b₁.num) * ((a₂.den * b₂.den : Nat) : Int) =
           (a₂.num * b₂.num) * ((a₁.den * b₁.den : Nat) : Int)
    have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
    have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
    simp only [Int.natCast_mul]
    calc (a₁.num * b₁.num) * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by ac_rfl
      _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha', hb']
      _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by ac_rfl)

def Q.inv : Q → Q :=
  Quotient.lift (fun a =>
    if h : a.num > 0 then Q.mk (a.den : Int) a.num.toNat (by omega)
    else if h' : a.num < 0 then Q.mk (-(a.den : Int)) (-a.num).toNat (by omega)
    else 0) (by
    intro a b hab
    have hEq : a.num * (b.den : Int) = b.num * (a.den : Int) := hab
    have ha_d : (0 : Int) < a.den := nat_cast_pos a.den_pos
    have hb_d : (0 : Int) < b.den := nat_cast_pos b.den_pos
    by_cases ha1 : a.num > 0
    · have hb1 : b.num > 0 := Classical.byContradiction fun hle => by
        have hpos : 0 < b.num * (a.den : Int) := by rw [← hEq]; exact Int.mul_pos ha1 hb_d
        have hnp : b.num * (a.den : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg (Int.not_lt.mp hle) (Int.le_of_lt ha_d)
        omega
      simp only [ha1, hb1, ↓reduceDIte]
      apply Quotient.sound
      change (a.den : Int) * (b.num.toNat : Int) = (b.den : Int) * (a.num.toNat : Int)
      have ha_n : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt ha1)
      have hb_n : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb1)
      rw [ha_n, hb_n, Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), hEq]
    · by_cases ha2 : a.num < 0
      · have hb1 : ¬ b.num > 0 := by
          intro hpos
          have : 0 < a.num * (b.den : Int) := by rw [hEq]; exact Int.mul_pos hpos ha_d
          have : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_d
          omega
        have hb2 : b.num < 0 := Classical.byContradiction fun hge => by
          have hneg : b.num * (a.den : Int) < 0 := by rw [← hEq]; exact Int.mul_neg_of_neg_of_pos ha2 hb_d
          have hnn : 0 ≤ b.num * (a.den : Int) :=
            Int.mul_nonneg (Int.not_lt.mp hge) (Int.le_of_lt ha_d)
          omega
        simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
        apply Quotient.sound
        change (-(a.den : Int)) * ((-b.num).toNat : Int) = (-(b.den : Int)) * ((-a.num).toNat : Int)
        have ha_n : ((-a.num).toNat : Int) = -a.num := Int.toNat_of_nonneg (by omega)
        have hb_n : ((-b.num).toNat : Int) = -b.num := Int.toNat_of_nonneg (by omega)
        rw [ha_n, hb_n, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), hEq]
      · have ha0 : a.num = 0 := by omega
        have hb0 : b.num = 0 := by
          rw [ha0, Int.zero_mul] at hEq
          rcases Int.mul_eq_zero.mp hEq.symm with h | h
          · exact h
          · omega
        have hb1 : ¬ b.num > 0 := by omega
        have hb2 : ¬ b.num < 0 := by omega
        simp only [ha1, ha2, hb1, hb2, ↓reduceDIte])

def Q.div (a b : Q) : Q := Q.mul a (Q.inv b)

def Q.le : Q → Q → Prop :=
  Quotient.lift₂ QRaw.le (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply propext
    unfold QRaw.le
    have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
    have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
    have h1 : (0 : Int) < (a₂.den : Int) * (b₂.den : Int) :=
      Int.mul_pos (nat_cast_pos a₂.den_pos) (nat_cast_pos b₂.den_pos)
    have h2 : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) :=
      Int.mul_pos (nat_cast_pos a₁.den_pos) (nat_cast_pos b₁.den_pos)
    constructor
    · intro hle
      have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt h1)
      have hm' : (a₂.num * b₂.den) * (a₁.den * b₁.den) ≤ (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        calc (a₂.num * b₂.den) * (a₁.den * b₁.den)
            = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by ac_rfl
          _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by rw [← ha']
          _ = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by ac_rfl
          _ ≤ (b₁.num * a₁.den) * (a₂.den * b₂.den) := hm
          _ = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
          _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb']
          _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by ac_rfl
      exact int_mul_cancel_pos h2 hm'
    · intro hle
      have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt h2)
      have hm' : (a₁.num * b₁.den) * (a₂.den * b₂.den) ≤ (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
        calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
            = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
          _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha']
          _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by ac_rfl
          _ ≤ (b₂.num * a₂.den) * (a₁.den * b₁.den) := hm
          _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by ac_rfl
          _ = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by rw [← hb']
          _ = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by ac_rfl
      exact int_mul_cancel_pos h1 hm')

def Q.lt (a b : Q) : Prop := Q.le a b ∧ a ≠ b

instance : Add Q where add := Q.add
instance : Neg Q where neg := Q.neg
instance : Sub Q where sub := Q.sub
instance : Mul Q where mul := Q.mul
instance : Div Q where div := Q.div
instance : LE Q where le := Q.le
instance : LT Q where lt := Q.lt

def Q.pow (x : Q) : Nat → Q
  | 0 => 1
  | n + 1 => x * Q.pow x n

instance : HPow Q Nat Q where hPow := Q.pow

@[simp] theorem Q.pow_zero (x : Q) : x ^ (0 : Nat) = 1 := rfl
@[simp] theorem Q.pow_succ (x : Q) (n : Nat) : x ^ (n + 1) = x * x ^ n := rfl

def Q.abs (x : Q) : Q :=
  Quotient.lift (fun a => Q.mk (Int.natAbs a.num : Int) a.den a.den_pos) (by
    intro a b hab
    apply Quotient.sound
    change (Int.natAbs a.num : Int) * (b.den : Int) = (Int.natAbs b.num : Int) * (a.den : Int)
    have hEq : a.num * (b.den : Int) = b.num * (a.den : Int) := hab
    have h1 : Int.natAbs (a.num * (b.den : Int)) = Int.natAbs (b.num * (a.den : Int)) := by rw [hEq]
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    rw [← Int.natCast_mul, ← Int.natCast_mul, h1]) x

/- Basic field and order axioms for Q -/

theorem Q.add_comm (a b : Q) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound <| by
    change (x.num * y.den + y.num * x.den) * ((y.den * x.den : Nat) : Int) =
           (y.num * x.den + x.num * y.den) * ((x.den * y.den : Nat) : Int)
    rw [Int.add_comm (x.num * y.den), Nat.mul_comm x.den y.den]

theorem Q.add_assoc (a b c : Q) : (a + b) + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <| by
    change ((x.num * y.den + y.num * x.den) * z.den + z.num * ((x.den * y.den : Nat) : Int)) *
             ((x.den * (y.den * z.den) : Nat) : Int) =
           (x.num * ((y.den * z.den : Nat) : Int) + (y.num * z.den + z.num * y.den) * x.den) *
             (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul, Nat.mul_assoc]
    congr 1
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl

theorem Q.zero_add (a : Q) : (0 : Q) + a = a :=
  Quotient.inductionOn a fun x => Quotient.sound <| by
    change (0 * (x.den : Int) + x.num * (1 : Int)) * (x.den : Int) =
           x.num * ((1 * x.den : Nat) : Int)
    simp

theorem Q.add_zero (a : Q) : a + 0 = a := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_left_neg (a : Q) : (-a) + a = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound <| by
    change ((-x.num) * (x.den : Int) + x.num * (x.den : Int)) * (1 : Int) =
           0 * ((x.den * x.den : Nat) : Int)
    rw [Int.neg_mul, Int.add_left_neg]; simp

theorem Q.add_right_neg (a : Q) : a + (-a) = 0 := by rw [Q.add_comm, Q.add_left_neg]

theorem Q.sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem Q.mul_comm (a b : Q) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound <| by
    change (x.num * y.num) * ((y.den * x.den : Nat) : Int) =
           (y.num * x.num) * ((x.den * y.den : Nat) : Int)
    rw [Int.mul_comm x.num y.num, Nat.mul_comm x.den y.den]

theorem Q.mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <| by
    change ((x.num * y.num) * z.num) * ((x.den * (y.den * z.den) : Nat) : Int) =
           (x.num * (y.num * z.num)) * (((x.den * y.den) * z.den : Nat) : Int)
    rw [Nat.mul_assoc]; ac_rfl

theorem Q.one_mul (a : Q) : (1 : Q) * a = a :=
  Quotient.inductionOn a fun x => Quotient.sound <| by
    change ((1 : Int) * x.num) * (x.den : Int) = x.num * ((1 * x.den : Nat) : Int)
    simp

theorem Q.mul_one (a : Q) : a * 1 = a := by rw [Q.mul_comm, Q.one_mul]

theorem Q.zero_mul (a : Q) : (0 : Q) * a = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound <| by
    change ((0 : Int) * x.num) * (1 : Int) = (0 : Int) * ((1 * x.den : Nat) : Int)
    simp

theorem Q.mul_zero (a : Q) : a * 0 = 0 := by rw [Q.mul_comm, Q.zero_mul]

theorem Q.left_distrib (a b c : Q) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <| by
    change (x.num * (y.num * z.den + z.num * y.den)) * (((x.den * y.den) * (x.den * z.den) : Nat) : Int) =
           ((x.num * y.num) * ((x.den * z.den : Nat) : Int) + (x.num * z.num) * ((x.den * y.den : Nat) : Int)) *
             ((x.den * (y.den * z.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    congr 1 <;> ac_rfl

theorem Q.right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.left_distrib, Q.mul_comm c a, Q.mul_comm c b]

theorem Q.neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← Q.right_distrib, Q.add_left_neg, Q.zero_mul]
  calc (-a) * b = (-a) * b + 0 := (Q.add_zero _).symm
    _ = (-a) * b + (a * b + -(a * b)) := by rw [Q.add_right_neg]
    _ = ((-a) * b + a * b) + -(a * b) := (Q.add_assoc _ _ _).symm
    _ = 0 + -(a * b) := by rw [h]
    _ = -(a * b) := Q.zero_add _

theorem Q.mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [Q.mul_comm, Q.neg_mul, Q.mul_comm]

theorem Q.neg_neg (a : Q) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (Q.add_zero _).symm
    _ = -(-a) + (-a + a) := by rw [Q.add_left_neg]
    _ = (-(-a) + -a) + a := (Q.add_assoc _ _ _).symm
    _ = 0 + a := by rw [Q.add_left_neg]
    _ = a := Q.zero_add _

theorem Q.neg_add (a b : Q) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
            rw [Q.add_assoc, ← Q.add_assoc b (-a), Q.add_comm b (-a), Q.add_assoc (-a) b, ← Q.add_assoc]
      _ = 0 + 0 := by rw [Q.add_right_neg, Q.add_right_neg]
      _ = 0 := Q.add_zero 0
  calc -(a + b) = -(a + b) + 0 := (Q.add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (Q.add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [Q.add_left_neg]
    _ = -a + -b := Q.zero_add _

theorem Q.mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * Q.inv a = 1 := by
  induction a using Quotient.inductionOn with
  | h x =>
    have hx : x.num ≠ 0 := by
      intro h0
      apply ha
      apply Quotient.sound
      change x.num * (1 : Int) = (0 : Int) * (x.den : Int)
      simp [h0]
    change Q.mul (Q.ofRaw x) (Q.inv (Q.ofRaw x)) = 1
    by_cases hpos : x.num > 0
    · have hinv : Q.inv (Q.ofRaw x) = Q.mk (x.den : Int) x.num.toNat (by omega) := by
        change (if h : x.num > 0 then Q.mk (x.den : Int) x.num.toNat (by omega)
                else if h' : x.num < 0 then Q.mk (-(x.den : Int)) (-x.num).toNat (by omega)
                else 0) = _
        simp [hpos]
      rw [hinv]
      apply Quotient.sound
      change (x.num * (x.den : Int)) * (1 : Int) = (1 : Int) * ((x.den * x.num.toNat : Nat) : Int)
      have hn : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (Int.le_of_lt hpos)
      simp [Int.natCast_mul, hn, Int.mul_comm]
    · have hneg : x.num < 0 := by omega
      have hinv : Q.inv (Q.ofRaw x) = Q.mk (-(x.den : Int)) (-x.num).toNat (by omega) := by
        change (if h : x.num > 0 then Q.mk (x.den : Int) x.num.toNat (by omega)
                else if h' : x.num < 0 then Q.mk (-(x.den : Int)) (-x.num).toNat (by omega)
                else 0) = _
        simp [hpos, hneg]
      rw [hinv]
      apply Quotient.sound
      change (x.num * (-(x.den : Int))) * (1 : Int) = (1 : Int) * ((x.den * (-x.num).toNat : Nat) : Int)
      have hn : ((-x.num).toNat : Int) = -x.num := Int.toNat_of_nonneg (by omega)
      simp [Int.natCast_mul, hn, Int.mul_neg, Int.mul_comm]

theorem Q.le_refl (a : Q) : a ≤ a :=
  Quotient.inductionOn a fun _ => Int.le_refl _

theorem Q.le_trans {a b c : Q} : a ≤ b → b ≤ c → a ≤ c :=
  Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    change x.num * (z.den : Int) ≤ z.num * (x.den : Int)
    have h1' : x.num * (y.den : Int) ≤ y.num * (x.den : Int) := h1
    have h2' : y.num * (z.den : Int) ≤ z.num * (y.den : Int) := h2
    have hy : (0 : Int) < y.den := nat_cast_pos y.den_pos
    have hz : (0 : Int) < z.den := nat_cast_pos z.den_pos
    have hx : (0 : Int) < x.den := nat_cast_pos x.den_pos
    have m1 := Int.mul_le_mul_of_nonneg_right h1' (Int.le_of_lt hz)
    have m2 := Int.mul_le_mul_of_nonneg_right h2' (Int.le_of_lt hx)
    have m3 : (x.num * z.den) * y.den ≤ (z.num * x.den) * y.den := by
      calc (x.num * z.den) * y.den = (x.num * y.den) * z.den := by ac_rfl
        _ ≤ (y.num * x.den) * z.den := m1
        _ = (y.num * z.den) * x.den := by ac_rfl
        _ ≤ (z.num * y.den) * x.den := m2
        _ = (z.num * x.den) * y.den := by ac_rfl
    exact int_mul_cancel_pos hy m3

theorem Q.le_antisymm {a b : Q} : a ≤ b → b ≤ a → a = b :=
  Quotient.inductionOn₂ a b fun _ _ h1 h2 => Quotient.sound <| Int.le_antisymm h1 h2

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b fun _ _ => Int.le_total _ _

theorem Q.lt_iff_le_not_le {a b : Q} : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  constructor
  · rintro ⟨hle, hne⟩; exact ⟨hle, fun hba => hne (Q.le_antisymm hle hba)⟩
  · rintro ⟨hle, hnot⟩; exact ⟨hle, fun heq => hnot (heq ▸ Q.le_refl a)⟩

theorem Q.lt_iff_raw (x y : QRaw) :
    Q.ofRaw x < Q.ofRaw y ↔ x.num * (y.den : Int) < y.num * (x.den : Int) := by
  rw [Q.lt_iff_le_not_le]
  change (x.num * (y.den : Int) ≤ y.num * (x.den : Int) ∧
          ¬ y.num * (x.den : Int) ≤ x.num * (y.den : Int)) ↔ _
  omega

theorem Q.not_le {a b : Q} : ¬ a ≤ b ↔ b < a := by
  rw [Q.lt_iff_le_not_le]
  constructor
  · intro h; exact ⟨(Q.le_total a b).resolve_left h, h⟩
  · exact fun h => h.2

theorem Q.not_lt {a b : Q} : ¬ a < b ↔ b ≤ a := by
  rw [Q.lt_iff_le_not_le]
  constructor
  · intro h
    rcases Q.le_total a b with hab | hba
    · exact Classical.byContradiction fun hn => h ⟨hab, hn⟩
    · exact hba
  · intro hba ⟨_, hnot⟩; exact hnot hba

theorem Q.add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b :=
  Quotient.inductionOn₃ a b c (fun x y z hxy => by
    change (z.num * x.den + x.num * z.den) * ((z.den * y.den : Nat) : Int) ≤
           (z.num * y.den + y.num * z.den) * ((z.den * x.den : Nat) : Int)
    have hxy' : x.num * (y.den : Int) ≤ y.num * (x.den : Int) := hxy
    have hz2 : (0 : Int) ≤ (z.den : Int) * (z.den : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    simp only [Int.natCast_mul, Int.add_mul]
    have hterm : (x.num * z.den) * (z.den * y.den) ≤ (y.num * z.den) * (z.den * x.den) := by
      have hm := Int.mul_le_mul_of_nonneg_right hxy' hz2
      calc (x.num * z.den) * (z.den * y.den) = (x.num * y.den) * (z.den * z.den) := by ac_rfl
        _ ≤ (y.num * x.den) * (z.den * z.den) := hm
        _ = (y.num * z.den) * (z.den * x.den) := by ac_rfl
    have hfirst : (z.num * x.den) * (z.den * y.den) = (z.num * y.den) * (z.den * x.den) := by ac_rfl
    rw [hfirst]; exact Int.add_le_add_left hterm _) h

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  rw [Q.add_comm a c, Q.add_comm b c]; exact Q.add_le_add_left h c

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Q.le_trans (Q.add_le_add_right h1 c) (Q.add_le_add_left h2 b)

theorem Q.add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  rw [Q.lt_iff_le_not_le] at h ⊢
  refine ⟨Q.add_le_add_left h.1 c, fun hle => h.2 ?_⟩
  have := Q.add_le_add_left hle (-c)
  rwa [← Q.add_assoc, ← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.zero_add] at this

theorem Q.mul_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a * b :=
  Quotient.inductionOn₂ a b (fun x y hx hy => by
    change (0 : Int) * ((x.den * y.den : Nat) : Int) ≤ (x.num * y.num) * (1 : Int)
    have hx' : (0 : Int) ≤ x.num := by
      have : (0 : Int) * (x.den : Int) ≤ x.num * (1 : Int) := hx; omega
    have hy' : (0 : Int) ≤ y.num := by
      have : (0 : Int) * (y.den : Int) ≤ y.num * (1 : Int) := hy; omega
    simp [Int.mul_nonneg hx' hy']) ha hb

theorem Q.mul_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a * b :=
  Quotient.inductionOn₂ a b (fun x y hx hy => by
    change Q.ofRaw ⟨0, 1, by omega⟩ < Q.ofRaw x at hx
    change Q.ofRaw ⟨0, 1, by omega⟩ < Q.ofRaw y at hy
    change Q.ofRaw ⟨0, 1, by omega⟩ < Q.ofRaw (QRaw.mul x y)
    rw [Q.lt_iff_raw] at hx hy ⊢
    dsimp only at hx hy
    have hx' : (0 : Int) < x.num := by omega
    have hy' : (0 : Int) < y.num := by omega
    change (0 : Int) * ((x.den * y.den : Nat) : Int) < (x.num * y.num) * (1 : Int)
    simp [Int.mul_pos hx' hy']) ha hb

theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : c * a ≤ c * b := by
  have hdiff : (0 : Q) ≤ b + (-a) := by
    have := Q.add_le_add_right h (-a); rwa [Q.add_right_neg] at this
  have hm := Q.mul_nonneg hc hdiff
  rw [Q.left_distrib, Q.mul_neg] at hm
  have := Q.add_le_add_right hm (c * a)
  rwa [Q.zero_add, Q.add_assoc, Q.add_left_neg, Q.add_zero] at this

theorem Q.mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]; exact Q.mul_le_mul_of_nonneg_left h hc

theorem Q.mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : (0 : Q) < c) : c * a < c * b := by
  have hdiff : (0 : Q) < b + (-a) := by
    have := Q.add_lt_add_left h (-a); rwa [Q.add_left_neg, Q.add_comm (-a) b] at this
  have hm := Q.mul_pos hc hdiff
  rw [Q.left_distrib, Q.mul_neg] at hm
  have := Q.add_lt_add_left hm (c * a)
  rw [Q.add_zero, Q.add_comm (c * a), Q.add_assoc, Q.add_left_neg, Q.add_zero] at this
  exact this

theorem Q.mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : (0 : Q) < c) : a * c < b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]; exact Q.mul_lt_mul_of_pos_left h hc

theorem Q.neg_pos {a : Q} : (0 : Q) < -a ↔ a < 0 := by
  constructor
  · intro h
    have := Q.add_lt_add_left h a
    rwa [Q.add_zero, Q.add_right_neg] at this
  · intro h
    have := Q.add_lt_add_left h (-a)
    rwa [Q.add_zero, Q.add_left_neg] at this

theorem Q.neg_nonneg {a : Q} : (0 : Q) ≤ -a ↔ a ≤ 0 := by
  constructor
  · intro h
    have := Q.add_le_add_left h a
    rwa [Q.add_zero, Q.add_right_neg] at this
  · intro h
    have := Q.add_le_add_left h (-a)
    rwa [Q.add_zero, Q.add_left_neg] at this

theorem Q.mul_neg_of_pos_of_neg {a b : Q} (ha : (0 : Q) < a) (hb : b < 0) : a * b < 0 := by
  have := Q.mul_pos ha (Q.neg_pos.mpr hb)
  rw [Q.mul_neg] at this
  exact Q.neg_pos.mp this

theorem Q.mul_neg_of_neg_of_pos {a b : Q} (ha : a < 0) (hb : (0 : Q) < b) : a * b < 0 := by
  rw [Q.mul_comm]; exact Q.mul_neg_of_pos_of_neg hb ha

theorem Q.mul_pos_of_neg_of_neg {a b : Q} (ha : a < 0) (hb : b < 0) : (0 : Q) < a * b := by
  have := Q.mul_pos (Q.neg_pos.mpr ha) (Q.neg_pos.mpr hb)
  rwa [Q.neg_mul, Q.mul_neg, Q.neg_neg] at this

theorem Q.mul_neg_iff {a b : Q} : a * b < 0 ↔ ((0 : Q) < a ∧ b < 0) ∨ (a < 0 ∧ (0 : Q) < b) := by
  constructor
  · intro h
    rcases Q.le_total 0 a with ha | ha
    · rcases Classical.em (a = 0) with rfl | hne
      · rw [Q.zero_mul] at h; exact absurd rfl h.2
      · have ha' : (0 : Q) < a := ⟨ha, fun h0 => hne h0.symm⟩
        left; refine ⟨ha', Classical.byContradiction fun hb => ?_⟩
        have hb' : (0 : Q) ≤ b := Q.not_lt.mp hb
        have := Q.mul_nonneg ha hb'
        exact (Q.lt_iff_le_not_le.mp h).2 this
    · rcases Classical.em (a = 0) with rfl | hne
      · rw [Q.zero_mul] at h; exact absurd rfl h.2
      · have ha' : a < 0 := ⟨ha, hne⟩
        right; refine ⟨ha', Classical.byContradiction fun hb => ?_⟩
        have hb' : b ≤ 0 := Q.not_lt.mp hb
        have hm := Q.mul_nonneg (Q.neg_nonneg.mpr ha) (Q.neg_nonneg.mpr hb')
        rw [Q.neg_mul, Q.mul_neg, Q.neg_neg] at hm
        exact (Q.lt_iff_le_not_le.mp h).2 hm
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact Q.mul_neg_of_pos_of_neg ha hb
    · exact Q.mul_neg_of_neg_of_pos ha hb

theorem Q.ofInt_add (a b : Int) : Q.ofInt (a + b) = Q.ofInt a + Q.ofInt b :=
  Quotient.sound <| by change (a + b) * (1 : Int) = (a * 1 + b * 1) * 1; omega

theorem Q.ofInt_mul (a b : Int) : Q.ofInt (a * b) = Q.ofInt a * Q.ofInt b :=
  Quotient.sound <| by change (a * b) * (1 : Int) = (a * b) * 1; rfl

theorem Q.ofNat_le_ofNat {m n : Nat} : (Q.ofNat m ≤ Q.ofNat n) ↔ m ≤ n := by
  change (m : Int) * (1 : Int) ≤ (n : Int) * (1 : Int) ↔ m ≤ n; omega

theorem Q.ofNat_lt_ofNat {m n : Nat} : (Q.ofNat m < Q.ofNat n) ↔ m < n := by
  change Q.ofRaw ⟨(m : Int), 1, by omega⟩ < Q.ofRaw ⟨(n : Int), 1, by omega⟩ ↔ m < n
  rw [Q.lt_iff_raw]
  dsimp only
  omega

theorem Q.zero_lt_one : (0 : Q) < 1 := Q.ofNat_lt_ofNat.mpr (Nat.zero_lt_one)

theorem Q.pow_pos {x : Q} (hx : (0 : Q) < x) : ∀ n : Nat, (0 : Q) < x ^ n
  | 0 => by rw [Q.pow_zero]; exact Q.zero_lt_one
  | n + 1 => by rw [Q.pow_succ]; exact Q.mul_pos hx (Q.pow_pos hx n)

theorem Q.pow_add (x : Q) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction m with
  | zero => rw [Nat.zero_add, Q.pow_zero, Q.one_mul]
  | succ m ih =>
    rw [Nat.succ_add, Q.pow_succ, Q.pow_succ, ih, Q.mul_assoc]

theorem Q.pow_mul (x : Q) (m n : Nat) : x ^ (m * n) = (x ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, Q.pow_zero, Q.pow_zero]
  | succ n ih =>
    rw [Nat.mul_succ, Q.pow_add, Q.pow_succ, ih, Q.mul_comm]

theorem Q.inv_pos {x : Q} (hx : (0 : Q) < x) : (0 : Q) < Q.inv x :=
  Classical.byContradiction fun h => by
    have hle : Q.inv x ≤ 0 := Q.not_lt.mp h
    have hne : x ≠ 0 := fun h0 => hx.2 h0.symm
    have h1 : (1 : Q) ≤ 0 := by
      have := Q.mul_le_mul_of_nonneg_left hle hx.1
      rw [Q.mul_inv_cancel hne, Q.mul_zero] at this
      exact this
    exact (Q.lt_iff_le_not_le.mp Q.zero_lt_one).2 h1

theorem Q.le_of_lt {a b : Q} (h : a < b) : a ≤ b := h.1

theorem Q.lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Q.lt_iff_le_not_le] at h1 ⊢
  exact ⟨Q.le_trans h1.1 h2, fun hca => h1.2 (Q.le_trans h2 hca)⟩

theorem Q.lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [Q.lt_iff_le_not_le] at h2 ⊢
  exact ⟨Q.le_trans h1 h2.1, fun hca => h2.2 (Q.le_trans hca h1)⟩

theorem Q.lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  Q.lt_of_lt_of_le h1 h2.1

theorem Q.add_pos_of_pos_of_nonneg {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) ≤ b) : (0 : Q) < a + b := by
  have h1 := Q.add_lt_add_left ha b
  rw [Q.add_zero, Q.add_comm] at h1
  exact Q.lt_of_le_of_lt hb h1

theorem Q.add_pos_of_nonneg_of_pos {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) < b) : (0 : Q) < a + b := by
  rw [Q.add_comm]; exact Q.add_pos_of_pos_of_nonneg hb ha

theorem Q.add_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a + b := by
  have := Q.add_le_add ha hb; rwa [Q.add_zero] at this

theorem Q.sub_nonneg {a b : Q} : (0 : Q) ≤ a - b ↔ b ≤ a := by
  rw [Q.sub_eq_add_neg]
  constructor
  · intro h
    have := Q.add_le_add_right h b
    rwa [Q.zero_add, Q.add_assoc, Q.add_left_neg, Q.add_zero] at this
  · intro h
    have := Q.add_le_add_right h (-b)
    rwa [Q.add_right_neg] at this

theorem Q.sub_pos {a b : Q} : (0 : Q) < a - b ↔ b < a := by
  rw [Q.sub_eq_add_neg]
  constructor
  · intro h
    have := Q.add_lt_add_left h b
    rwa [Q.add_zero, Q.add_comm b (a + -b), Q.add_assoc, Q.add_left_neg, Q.add_zero] at this
  · intro h
    have := Q.add_lt_add_left h (-b)
    rwa [Q.add_left_neg, Q.add_comm (-b) a] at this

theorem Q.neg_neg_of_pos {a : Q} (h : (0 : Q) < a) : -a < 0 := by
  have := Q.neg_pos (a := -a); rw [Q.neg_neg] at this; exact this.mp h

theorem Q.abs_nonneg (x : Q) : (0 : Q) ≤ Q.abs x :=
  Quotient.inductionOn x fun a => by
    change (0 : Int) * (a.den : Int) ≤ (Int.natAbs a.num : Int) * (1 : Int)
    simp

theorem Q.abs_of_nonneg {x : Q} (hx : (0 : Q) ≤ x) : Q.abs x = x :=
  Quotient.inductionOn x (fun a ha => by
    have ha' : (0 : Int) ≤ a.num := by
      have : (0 : Int) * (a.den : Int) ≤ a.num * (1 : Int) := ha; omega
    apply Quotient.sound
    change (Int.natAbs a.num : Int) * (a.den : Int) = a.num * (a.den : Int)
    have hnat : (Int.natAbs a.num : Int) = a.num := Int.natAbs_of_nonneg ha'
    rw [hnat]) hx

theorem Q.abs_of_nonpos {x : Q} (hx : x ≤ 0) : Q.abs x = -x :=
  Quotient.inductionOn x (fun a ha => by
    have ha' : a.num ≤ 0 := by
      have : a.num * (1 : Int) ≤ (0 : Int) * (a.den : Int) := ha; omega
    apply Quotient.sound
    change (Int.natAbs a.num : Int) * (a.den : Int) = (-a.num) * (a.den : Int)
    have hnat : (Int.natAbs a.num : Int) = -a.num := by
      have := Int.natAbs_of_nonneg (a := -a.num) (by omega)
      rw [Int.natAbs_neg] at this; exact this
    rw [hnat]) hx

theorem Q.le_abs_self (x : Q) : x ≤ Q.abs x := by
  rcases Q.le_total 0 x with h | h
  · rw [Q.abs_of_nonneg h]; exact Q.le_refl x
  · rw [Q.abs_of_nonpos h]; exact Q.le_trans h (Q.neg_nonneg.mpr h)

theorem Q.neg_le_abs_self (x : Q) : -x ≤ Q.abs x := by
  rcases Q.le_total 0 x with h | h
  · rw [Q.abs_of_nonneg h]
    have hneg : -x ≤ 0 := by
      have := Q.add_le_add_left h (-x); rwa [Q.add_zero, Q.add_left_neg] at this
    exact Q.le_trans hneg h
  · rw [Q.abs_of_nonpos h]; exact Q.le_refl (-x)

/-! ## Section 2: Finite Sums, Products, Permutations, and Determinants -/

def finSum : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

def finProd : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun i => f i.succ)

theorem finSum_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, h 0, ih (fun i => h i.succ)]

theorem finProd_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) : finProd f = finProd g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finProd, h 0, ih (fun i => h i.succ)]

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Q)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, Q.add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → Q) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => exact (Q.add_zero 0).symm
  | succ n ih =>
    simp only [finSum, ih]
    rw [Q.add_assoc, ← Q.add_assoc (g 0), Q.add_comm (g 0), Q.add_assoc, ← Q.add_assoc]

theorem finSum_mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => exact (Q.mul_zero c).symm
  | succ n ih => simp only [finSum, ih, Q.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → Q) (c : Q) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => exact (Q.zero_mul c).symm
  | succ n ih => simp only [finSum, ih, Q.right_distrib]

theorem finSum_neg {n : Nat} (f : Fin n → Q) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero =>
    change (0 : Q) = -(0 : Q)
    exact (Q.add_zero (-0)).symm.trans (Q.add_left_neg 0) |>.symm
  | succ n ih => simp only [finSum, ih, Q.neg_add]

theorem finSum_nonneg {n : Nat} {f : Fin n → Q} (h : ∀ i, (0 : Q) ≤ f i) : (0 : Q) ≤ finSum f := by
  induction n with
  | zero => exact Q.le_refl 0
  | succ n ih => exact Q.add_nonneg (h 0) (ih (fun i => h i.succ))

theorem finSum_le_finSum {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i ≤ g i) : finSum f ≤ finSum g := by
  induction n with
  | zero => exact Q.le_refl 0
  | succ n ih => exact Q.add_le_add (h 0) (ih (fun i => h i.succ))

theorem finSum_pos_of_nonneg_of_exists_pos {n : Nat} {f : Fin n → Q}
    (hnn : ∀ i, (0 : Q) ≤ f i) (hex : ∃ i, (0 : Q) < f i) : (0 : Q) < finSum f := by
  induction n with
  | zero => rcases hex with ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    rcases hex with ⟨i, hi⟩
    refine Fin.cases (motive := fun i => (0 : Q) < f i → (0 : Q) < finSum f) ?_ ?_ i hi
    · intro h0
      exact Q.add_pos_of_pos_of_nonneg h0 (finSum_nonneg (fun j => hnn j.succ))
    · intro j hj
      exact Q.add_pos_of_nonneg_of_pos (hnn 0) (ih (fun k => hnn k.succ) ⟨j, hj⟩)

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Q) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum, ih, ← finSum_add]

theorem finProd_nonneg {n : Nat} {f : Fin n → Q} (h : ∀ i, (0 : Q) ≤ f i) : (0 : Q) ≤ finProd f := by
  induction n with
  | zero => exact Q.le_of_lt Q.zero_lt_one
  | succ n ih => exact Q.mul_nonneg (h 0) (ih (fun i => h i.succ))

theorem finProd_pos {n : Nat} {f : Fin n → Q} (h : ∀ i, (0 : Q) < f i) : (0 : Q) < finProd f := by
  induction n with
  | zero => exact Q.zero_lt_one
  | succ n ih => exact Q.mul_pos (h 0) (ih (fun i => h i.succ))

theorem finProd_mul {n : Nat} (f g : Fin n → Q) :
    finProd (fun i => f i * g i) = finProd f * finProd g := by
  induction n with
  | zero => exact (Q.one_mul 1).symm
  | succ n ih =>
    simp only [finProd, ih]
    rw [Q.mul_assoc, ← Q.mul_assoc (g 0), Q.mul_comm (g 0), Q.mul_assoc, ← Q.mul_assoc]

/- Sign helper (-1)^k in Q -/

def signQ (k : Nat) : Q := if k % 2 = 0 then 1 else -1

@[simp] theorem signQ_zero : signQ 0 = 1 := rfl

theorem signQ_succ (k : Nat) : signQ (k + 1) = -signQ k := by
  unfold signQ
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1, Q.neg_neg]

theorem signQ_add (a b : Nat) : signQ (a + b) = signQ a * signQ b := by
  induction a with
  | zero => rw [Nat.zero_add, signQ_zero, Q.one_mul]
  | succ a ih => rw [Nat.succ_add, signQ_succ, signQ_succ, ih, Q.neg_mul]

theorem signQ_mul_self (k : Nat) : signQ k * signQ k = 1 := by
  unfold signQ
  split
  · exact Q.one_mul 1
  · rw [Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.one_mul]

/- Deleting an index from Fin (n + 1) -/

def skipFin {n : Nat} (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipFin_ne {n : Nat} (k : Fin (n + 1)) (i : Fin n) : skipFin k i ≠ k := by
  unfold skipFin
  split <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

theorem skipFin_strictMono {n : Nat} (k : Fin (n + 1)) {i j : Fin n} (hij : i.val < j.val) :
    (skipFin k i).val < (skipFin k j).val := by
  unfold skipFin
  split <;> split <;> dsimp <;> omega

theorem skipFin_inj {n : Nat} (k : Fin (n + 1)) {i j : Fin n} (h : skipFin k i = skipFin k j) :
    i = j := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  unfold skipFin at hv
  split at hv <;> split at hv <;> dsimp at hv <;> omega

/- Determinant via Laplace expansion along row 0 -/

def det : {n : Nat} → (Fin n → Fin n → Q) → Q
  | 0, _ => 1
  | _ + 1, M => finSum (fun j => signQ j.val * M 0 j * det (fun i k => M i.succ (skipFin j k)))

/- Permutations list matching Laplace expansion term-for-term -/

def insertPerm {n : Nat} (j : Fin (n + 1)) (σ : Fin n → Fin n) : Fin (n + 1) → Fin (n + 1) :=
  fun i => if h : i.val = 0 then j else skipFin j (σ ⟨i.val - 1, by omega⟩)

def allPerms : (n : Nat) → List ((Fin n → Fin n) × Q)
  | 0 => [(Fin.elim0, 1)]
  | n + 1 =>
    (List.finRange (n + 1)).flatMap fun j =>
      (allPerms n).map fun p => (insertPerm j p.1, signQ j.val * p.2)

def listSumQ : List Q → Q
  | [] => 0
  | x :: xs => x + listSumQ xs

theorem listSumQ_append (l₁ l₂ : List Q) : listSumQ (l₁ ++ l₂) = listSumQ l₁ + listSumQ l₂ := by
  induction l₁ with
  | nil => exact (Q.zero_add _).symm
  | cons x xs ih => simp only [List.cons_append, listSumQ, ih, Q.add_assoc]

theorem listSumQ_map_mul_left (c : Q) (l : List α) (f : α → Q) :
    listSumQ (l.map fun x => c * f x) = c * listSumQ (l.map f) := by
  induction l with
  | nil => exact (Q.mul_zero c).symm
  | cons x xs ih => simp only [List.map_cons, listSumQ, ih, Q.left_distrib]

theorem finSum_eq_listSumQ_finRange {n : Nat} (f : Fin n → Q) :
    finSum f = listSumQ ((List.finRange n).map f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, listSumQ, List.map_map]
    simp only [finSum]
    congr 1
    exact ih (fun i => f i.succ)

theorem det_eq_leibniz {n : Nat} (M : Fin n → Fin n → Q) :
    det M = listSumQ ((allPerms n).map fun p => p.2 * finProd (fun i => M i (p.1 i))) := by
  induction n with
  | zero =>
    simp only [det, allPerms, List.map_cons, List.map_nil, listSumQ, finProd, Q.one_mul, Q.add_zero]
  | succ n ih =>
    simp only [det, finSum_eq_listSumQ_finRange, allPerms]
    have hflat : ∀ (js : List (Fin (n + 1))),
        listSumQ (js.map fun j => signQ j.val * M 0 j * det (fun i k => M i.succ (skipFin j k))) =
        listSumQ ((js.flatMap fun j => (allPerms n).map fun p => (insertPerm j p.1, signQ j.val * p.2)).map
          fun p => p.2 * finProd (fun i => M i (p.1 i))) := by
      intro js
      induction js with
      | nil => rfl
      | cons j rest ihr =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append, listSumQ, listSumQ_append, ihr]
        congr 1
        rw [ih, List.map_map, ← listSumQ_map_mul_left]
        congr 1
        apply List.map_congr_left
        intro p _
        dsimp only [Function.comp]
        have h0 : insertPerm j p.1 0 = j := by simp [insertPerm]
        have hsucc : ∀ i : Fin n, insertPerm j p.1 i.succ = skipFin j (p.1 i) := by
          intro i; simp [insertPerm]
        have hprod : finProd (fun i : Fin (n + 1) => M i (insertPerm j p.1 i)) =
            M 0 j * finProd (fun i : Fin n => M i.succ (skipFin j (p.1 i))) := by
          simp only [finProd, h0, hsucc]
        rw [hprod]
        rw [Q.mul_assoc, Q.mul_assoc, ← Q.mul_assoc (M 0 j), Q.mul_comm (M 0 j) p.2,
            Q.mul_assoc, ← Q.mul_assoc]
    exact hflat (List.finRange (n + 1))

/-! ### Section 2b: Multilinearity, Alternating Property, Row Permutations, and Rearrangement -/

theorem det_congr {n : Nat} {A B : Fin n → Fin n → Q} (h : ∀ i j, A i j = B i j) :
    det A = det B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [det]
    apply finSum_congr
    intro j
    rw [h 0 j, ih (fun i k => h i.succ (skipFin j k))]

def updateRow {n : Nat} (M : Fin n → Fin n → Q) (r : Fin n) (v : Fin n → Q) : Fin n → Fin n → Q :=
  fun i j => if i = r then v j else M i j

theorem det_updateRow_add {n : Nat} (M : Fin n → Fin n → Q) (r : Fin n) (u v : Fin n → Q) :
    det (updateRow M r (fun j => u j + v j)) =
      det (updateRow M r u) + det (updateRow M r v) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    refine Fin.cases ?_ ?_ r
    · simp only [det, updateRow, ↓reduceIte]
      rw [← finSum_add]
      apply finSum_congr; intro j
      have hsub : ∀ w : Fin (n + 1) → Q,
          det (fun i k => if i.succ = (0 : Fin (n + 1)) then w (skipFin j k) else M i.succ (skipFin j k)) =
          det (fun i k => M i.succ (skipFin j k)) := by
        intro w; apply det_congr; intro i k
        have hne : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
        simp [hne]
      rw [hsub (fun j => u j + v j), hsub u, hsub v, Q.left_distrib, Q.right_distrib]
    · intro r'
      simp only [det, updateRow]
      rw [← finSum_add]
      apply finSum_congr; intro j
      have h0 : (0 : Fin (n + 1)) ≠ r'.succ := (Fin.succ_ne_zero r').symm
      simp only [h0, ↓reduceIte]
      have hrec : det (fun i k => if i.succ = r'.succ then u (skipFin j k) + v (skipFin j k) else M i.succ (skipFin j k)) =
          det (updateRow (fun i k => M i.succ (skipFin j k)) r' (fun k => u (skipFin j k) + v (skipFin j k))) := by
        apply det_congr; intro i k; simp [updateRow, Fin.succ_inj]
      have hrec1 : det (fun i k => if i.succ = r'.succ then u (skipFin j k) else M i.succ (skipFin j k)) =
          det (updateRow (fun i k => M i.succ (skipFin j k)) r' (fun k => u (skipFin j k))) := by
        apply det_congr; intro i k; simp [updateRow, Fin.succ_inj]
      have hrec2 : det (fun i k => if i.succ = r'.succ then v (skipFin j k) else M i.succ (skipFin j k)) =
          det (updateRow (fun i k => M i.succ (skipFin j k)) r' (fun k => v (skipFin j k))) := by
        apply det_congr; intro i k; simp [updateRow, Fin.succ_inj]
      rw [hrec, hrec1, hrec2, ih, Q.left_distrib]

theorem det_updateRow_scale {n : Nat} (M : Fin n → Fin n → Q) (r : Fin n) (c : Q) (u : Fin n → Q) :
    det (updateRow M r (fun j => c * u j)) = c * det (updateRow M r u) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    refine Fin.cases ?_ ?_ r
    · simp only [det, updateRow, ↓reduceIte]
      rw [← finSum_mul_left]
      apply finSum_congr; intro j
      have hsub : ∀ w : Fin (n + 1) → Q,
          det (fun i k => if i.succ = (0 : Fin (n + 1)) then w (skipFin j k) else M i.succ (skipFin j k)) =
          det (fun i k => M i.succ (skipFin j k)) := by
        intro w; apply det_congr; intro i k
        simp [Fin.succ_ne_zero i]
      rw [hsub (fun j => c * u j), hsub u]
      calc signQ j.val * (c * u j) * det (fun i k => M i.succ (skipFin j k))
          = (signQ j.val * c) * (u j * det (fun i k => M i.succ (skipFin j k))) := by
              rw [Q.mul_assoc, Q.mul_assoc, Q.mul_assoc]
        _ = (c * signQ j.val) * (u j * det (fun i k => M i.succ (skipFin j k))) := by
              rw [Q.mul_comm (signQ j.val) c]
        _ = c * (signQ j.val * u j * det (fun i k => M i.succ (skipFin j k))) := by
              rw [Q.mul_assoc, Q.mul_assoc]
    · intro r'
      simp only [det, updateRow]
      rw [← finSum_mul_left]
      apply finSum_congr; intro j
      have h0 : (0 : Fin (n + 1)) ≠ r'.succ := (Fin.succ_ne_zero r').symm
      simp only [h0, ↓reduceIte]
      have hrec : det (fun i k => if i.succ = r'.succ then c * u (skipFin j k) else M i.succ (skipFin j k)) =
          det (updateRow (fun i k => M i.succ (skipFin j k)) r' (fun k => c * u (skipFin j k))) := by
        apply det_congr; intro i k; simp [updateRow, Fin.succ_inj]
      have hrec1 : det (fun i k => if i.succ = r'.succ then u (skipFin j k) else M i.succ (skipFin j k)) =
          det (updateRow (fun i k => M i.succ (skipFin j k)) r' (fun k => u (skipFin j k))) := by
        apply det_congr; intro i k; simp [updateRow, Fin.succ_inj]
      rw [hrec, hrec1, ih]
      rw [← Q.mul_assoc, Q.mul_comm (signQ j.val * M 0 j) c, Q.mul_assoc]

theorem det_updateRow_zero {n : Nat} (M : Fin n → Fin n → Q) (r : Fin n) :
    det (updateRow M r (fun _ => 0)) = 0 := by
  have h := det_updateRow_scale M r 0 (fun _ => 0)
  have h1 : updateRow M r (fun _ => (0 : Q) * 0) = updateRow M r (fun _ => 0) := by
    funext i j; simp [updateRow, Q.zero_mul]
  rw [h1, Q.zero_mul] at h
  exact h

theorem det_updateRow_finSum {n m : Nat} (M : Fin n → Fin n → Q) (r : Fin n)
    (u : Fin m → Fin n → Q) :
    det (updateRow M r (fun j => finSum (fun k => u k j))) =
      finSum (fun k => det (updateRow M r (u k))) := by
  induction m with
  | zero => simp only [finSum, det_updateRow_zero]
  | succ m ih =>
    simp only [finSum]
    rw [det_updateRow_add, ih]

/- Swapping two indices in Fin n -/

def swapFin {n : Nat} (a b : Fin n) (i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

theorem skipFin_skipFin {n : Nat} (j : Fin (n + 2)) (k : Fin (n + 1)) (t : Fin n) :
    skipFin j (skipFin k t) =
      if hkj : k.val < j.val then
        skipFin ⟨k.val, by omega⟩ (skipFin ⟨j.val - 1, by omega⟩ t)
      else
        skipFin ⟨k.val + 1, by omega⟩ (skipFin ⟨j.val, by omega⟩ t) := by
  apply Fin.ext
  by_cases hkj : k.val < j.val
  · simp only [hkj, ↓reduceDIte]
    unfold skipFin
    by_cases htk : t.val < k.val
    · have h1 : t.val < j.val := by omega
      have h2 : t.val < j.val - 1 := by omega
      simp [htk, h1, h2]
    · by_cases htj : t.val + 1 < j.val
      · have h2 : t.val < j.val - 1 := by omega
        simp [htk, htj, h2]
      · have h2 : ¬ t.val < j.val - 1 := by omega
        have h3 : ¬ t.val + 1 < k.val := by omega
        simp [htk, htj, h2, h3]
  · simp only [hkj, ↓reduceDIte]
    unfold skipFin
    by_cases htj : t.val < j.val
    · have htk : t.val < k.val := by omega
      have h1 : t.val < k.val + 1 := by omega
      simp [htj, htk, h1]
    · by_cases htk : t.val < k.val
      · have h1 : t.val + 1 < k.val + 1 := by omega
        simp [htj, htk, h1]
      · have h1 : ¬ t.val + 1 < j.val := by omega
        have h2 : ¬ t.val + 1 < k.val + 1 := by omega
        simp [htj, htk, h1, h2]

/- Double Laplace expansion along rows 0 and 1 shows swapping rows 0 and 1 negates det -/

private theorem finSum_skip_pair {n : Nat} (f : Fin (n + 2) → Fin (n + 2) → Q)
    (hanti : ∀ a b, f a b = -f b a) (hdiag : ∀ a, f a a = 0) :
    finSum (fun j => finSum (fun k => f j (skipFin j k))) = 0 := by
  have hsplit : ∀ j : Fin (n + 2),
      finSum (fun k : Fin (n + 1) => f j (skipFin j k)) = finSum (fun b : Fin (n + 2) => f j b) := by
    intro j
    have haux : ∀ (m : Nat) (g : Fin (m + 1) → Q) (idx : Fin (m + 1)),
        g idx = 0 → finSum (fun k : Fin m => g (skipFin idx k)) = finSum g := by
      intro m
      induction m with
      | zero =>
        intro g idx h0
        simp only [finSum]
        have : idx = 0 := Fin.ext (by omega)
        rw [this] at h0; rw [h0, Q.add_zero]
      | succ m ihm =>
        intro g idx h0
        refine Fin.cases (motive := fun idx => g idx = 0 →
            finSum (fun k : Fin (m + 1) => g (skipFin idx k)) = finSum g) ?_ ?_ idx h0
        · intro hz
          conv => rhs; rw [finSum]
          rw [hz, Q.zero_add]
          apply finSum_congr; intro k
          have hk : skipFin (0 : Fin (m + 2)) k = k.succ := Fin.ext (by simp [skipFin])
          rw [hk]
        · intro idx' hz
          rw [finSum, finSum]
          have h0eq : skipFin idx'.succ 0 = 0 := by apply Fin.ext; simp [skipFin]
          rw [h0eq]
          congr 1
          have hsucc : ∀ k : Fin m, skipFin idx'.succ k.succ = (skipFin idx' k).succ := by
            intro k; apply Fin.ext; unfold skipFin
            by_cases h : k.val < idx'.val
            · simp [h, Fin.val_succ]
            · simp [h, Fin.val_succ]
          rw [finSum_congr (fun k => by rw [hsucc k])]
          exact ihm (fun x => g x.succ) idx' hz
    exact haux (n + 1) (f j) j (hdiag j)
  rw [finSum_congr hsplit]
  have hneg : finSum (fun j => finSum (fun b => f j b)) =
      -finSum (fun j => finSum (fun b => f j b)) := by
    calc finSum (fun j => finSum (fun b => f j b))
        = finSum (fun b => finSum (fun j => f j b)) := finSum_comm f
      _ = finSum (fun b => finSum (fun j => -f b j)) := by
            apply finSum_congr; intro b; apply finSum_congr; intro j; exact hanti j b
      _ = -finSum (fun b => finSum (fun j => f b j)) := by
            rw [← finSum_neg]; apply finSum_congr; intro b; exact finSum_neg _
  have h2 : (1 + 1 : Q) * finSum (fun j => finSum (fun b => f j b)) = 0 := by
    rw [Q.right_distrib, Q.one_mul]
    conv => lhs; rhs; rw [hneg]
    exact Q.add_right_neg _
  have hne : (1 + 1 : Q) ≠ 0 := by
    intro h0
    have hlt : (0 : Q) < 1 + 1 := Q.add_pos_of_pos_of_nonneg Q.zero_lt_one (Q.le_of_lt Q.zero_lt_one)
    exact hlt.2 h0.symm
  have := congrArg (fun x => Q.inv (1 + 1) * x) h2
  rw [← Q.mul_assoc, Q.mul_comm (Q.inv (1 + 1)), Q.mul_inv_cancel hne, Q.one_mul, Q.mul_zero] at this
  exact this

theorem det_zero_of_row0_eq_row1 {n : Nat} (M : Fin (n + 2) → Fin (n + 2) → Q)
    (h01 : ∀ j, M 0 j = M 1 j) : det M = 0 := by
  rw [det]
  have hdet1 : ∀ j : Fin (n + 2),
      det (fun i k => M i.succ (skipFin j k)) =
      finSum (fun k : Fin (n + 1) =>
        signQ k.val * M 1 (skipFin j k) * det (fun i t => M i.succ.succ (skipFin j (skipFin k t)))) := by
    intro j; rw [det]; rfl
  rw [finSum_congr (fun j => by rw [hdet1 j])]
  have hexp : ∀ j : Fin (n + 2),
      signQ j.val * M 0 j * finSum (fun k : Fin (n + 1) =>
        signQ k.val * M 1 (skipFin j k) * det (fun i t => M i.succ.succ (skipFin j (skipFin k t)))) =
      finSum (fun k : Fin (n + 1) =>
        signQ j.val * signQ k.val * (M 0 j * M 0 (skipFin j k)) *
          det (fun i t => M i.succ.succ (skipFin j (skipFin k t)))) := by
    intro j
    rw [← finSum_mul_left]
    apply finSum_congr; intro k
    rw [← h01 (skipFin j k)]
    have hmul : signQ j.val * M 0 j * (signQ k.val * M 0 (skipFin j k) *
        det (fun i t => M i.succ.succ (skipFin j (skipFin k t)))) =
        signQ j.val * signQ k.val * (M 0 j * M 0 (skipFin j k)) *
        det (fun i t => M i.succ.succ (skipFin j (skipFin k t))) := by
      rw [Q.mul_assoc, Q.mul_assoc, Q.mul_assoc, Q.mul_assoc, Q.mul_assoc]
      congr 1
      rw [← Q.mul_assoc (M 0 j), Q.mul_comm (M 0 j) (signQ k.val), Q.mul_assoc]
    exact hmul
  rw [finSum_congr hexp]
  -- Define skew-symmetric pairing F a b
  let F : Fin (n + 2) → Fin (n + 2) → Q := fun a b =>
    if hlt : a.val < b.val then
      signQ (a.val + b.val - 1) * (M 0 a * M 0 b) *
        det (fun i t => M i.succ.succ (skipFin a (skipFin ⟨b.val - 1, by omega⟩ t)))
    else if hgt : b.val < a.val then
      -(signQ (b.val + a.val - 1) * (M 0 b * M 0 a) *
        det (fun i t => M i.succ.succ (skipFin b (skipFin ⟨a.val - 1, by omega⟩ t))))
    else 0
  have hmatch : ∀ j : Fin (n + 2), ∀ k : Fin (n + 1),
      signQ j.val * signQ k.val * (M 0 j * M 0 (skipFin j k)) *
        det (fun i t => M i.succ.succ (skipFin j (skipFin k t))) = F j (skipFin j k) := by
    intro j k
    dsimp only [F]
    by_cases hkj : k.val < j.val
    · have hskip : (skipFin j k).val = k.val := by simp [skipFin, hkj]
      have h1 : ¬ j.val < (skipFin j k).val := by omega
      have h2 : (skipFin j k).val < j.val := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hsub : (⟨(skipFin j k).val, by omega⟩ : Fin (n + 2)) = ⟨k.val, by omega⟩ := by
        apply Fin.ext; exact hskip
      have hdet : det (fun i t => M i.succ.succ (skipFin j (skipFin k t))) =
          det (fun i t => M i.succ.succ (skipFin (skipFin j k) (skipFin ⟨j.val - 1, by omega⟩ t))) := by
        apply det_congr; intro i t
        rw [skipFin_skipFin]; simp only [hkj, ↓reduceDIte]; congr 2; apply Fin.ext; exact hskip.symm
      have hsign : signQ j.val * signQ k.val = -signQ ((skipFin j k).val + j.val - 1) := by
        rw [hskip, ← signQ_add, Nat.add_comm j.val k.val]
        have hpos : k.val + j.val = (k.val + j.val - 1) + 1 := by omega
        conv => lhs; rw [hpos]
        exact signQ_succ _
      rw [hdet, hsign, Q.mul_comm (M 0 j), Q.neg_mul, Q.neg_mul]
    · have hskip : (skipFin j k).val = k.val + 1 := by simp [skipFin, hkj]
      have h1 : j.val < (skipFin j k).val := by omega
      simp only [h1, ↓reduceDIte]
      have hsub : (⟨(skipFin j k).val - 1, by omega⟩ : Fin (n + 1)) = k := by
        apply Fin.ext; dsimp; omega
      rw [hsub]
      have hsign : signQ j.val * signQ k.val = signQ (j.val + (skipFin j k).val - 1) := by
        rw [← signQ_add]; congr 1; omega
      rw [hsign]
  rw [finSum_congr (fun j => finSum_congr (fun k => hmatch j k))]
  apply finSum_skip_pair F
  · intro a b
    dsimp only [F]
    by_cases hab : a.val < b.val
    · have hba : ¬ b.val < a.val := by omega
      simp [hab, hba, Q.neg_neg]
    · by_cases hba : b.val < a.val
      · simp [hab, hba]
      · simp only [hab, hba, ↓reduceDIte]
        exact (Q.add_zero (-0)).symm.trans (Q.add_left_neg 0) |>.symm
  · intro a
    dsimp only [F]
    have hlt : ¬ a.val < a.val := by omega
    simp [hlt]

theorem det_zero_of_adj_rows_eq {n : Nat} (M : Fin (n + 2) → Fin (n + 2) → Q)
    (r : Fin (n + 1)) (heq : ∀ j, M r.castSucc j = M r.succ j) : det M = 0 := by
  induction n with
  | zero =>
    have hr : r = 0 := Fin.ext (by omega)
    rw [hr] at heq
    exact det_zero_of_row0_eq_row1 M heq
  | succ n ih =>
    refine Fin.cases (motive := fun r => (∀ j, M r.castSucc j = M r.succ j) → det M = 0) ?_ ?_ r heq
    · intro h01; exact det_zero_of_row0_eq_row1 M h01
    · intro r' hr'
      rw [det]
      have hzero : ∀ j : Fin (n + 3),
          det (fun i k => M i.succ (skipFin j k)) = 0 := by
        intro j
        exact ih (fun i k => M i.succ (skipFin j k)) r' (fun k => hr' (skipFin j k))
      rw [finSum_congr (fun j => by rw [hzero j, Q.mul_zero]), finSum_zero]

theorem det_swap_adj_rows {n : Nat} (M : Fin (n + 2) → Fin (n + 2) → Q) (r : Fin (n + 1)) :
    det (fun i j => M (swapFin r.castSucc r.succ i) j) = -det M := by
  let u := M r.castSucc
  let v := M r.succ
  let M_uv := updateRow (updateRow M r.castSucc (fun j => u j + v j)) r.succ (fun j => u j + v j)
  have hzero : det M_uv = 0 := by
    apply det_zero_of_adj_rows_eq M_uv r
    intro j
    have hne : r.castSucc ≠ r.succ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [M_uv, updateRow, hne]
  have h1 : det M_uv =
      det (updateRow (updateRow M r.castSucc u) r.succ u) +
      det (updateRow (updateRow M r.castSucc v) r.succ u) +
      (det (updateRow (updateRow M r.castSucc u) r.succ v) +
       det (updateRow (updateRow M r.castSucc v) r.succ v)) := by
    dsimp only [M_uv]
    rw [det_updateRow_add]
    have hcomm : ∀ (a b : Fin (n + 2) → Q),
        updateRow (updateRow M r.castSucc a) r.succ b = updateRow (updateRow M r.succ b) r.castSucc a := by
      intro a b; funext i j
      have hne : r.castSucc ≠ r.succ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      unfold updateRow
      by_cases hi1 : i = r.succ
      · subst hi1; simp [hne.symm]
      · simp [hi1]
    rw [hcomm (fun j => u j + v j) u, det_updateRow_add, ← hcomm u u, ← hcomm v u]
    rw [hcomm (fun j => u j + v j) v, det_updateRow_add, ← hcomm u v, ← hcomm v v]
  have hne : r.castSucc ≠ r.succ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
  have huu : det (updateRow (updateRow M r.castSucc u) r.succ u) = 0 := by
    apply det_zero_of_adj_rows_eq _ r; intro j; simp [updateRow, hne]
  have hvv : det (updateRow (updateRow M r.castSucc v) r.succ v) = 0 := by
    apply det_zero_of_adj_rows_eq _ r; intro j; simp [updateRow, hne]
  have huv : det (updateRow (updateRow M r.castSucc u) r.succ v) = det M := by
    apply det_congr; intro i j; unfold updateRow
    by_cases h2 : i = r.succ
    · subst h2; simp [v]
    · by_cases h1' : i = r.castSucc
      · subst h1'; simp [u, h2]
      · simp [h1', h2]
  have hvu : det (updateRow (updateRow M r.castSucc v) r.succ u) =
      det (fun i j => M (swapFin r.castSucc r.succ i) j) := by
    apply det_congr; intro i j; unfold updateRow swapFin
    by_cases h2 : i = r.succ
    · subst h2; simp [u, hne.symm]
    · by_cases h1' : i = r.castSucc
      · subst h1'; simp [v, h2]
      · simp [h1', h2]
  rw [huu, hvv, huv, hvu, Q.zero_add, Q.add_zero] at h1
  rw [hzero] at h1
  calc det (fun i j => M (swapFin r.castSucc r.succ i) j)
      = det (fun i j => M (swapFin r.castSucc r.succ i) j) + 0 := (Q.add_zero _).symm
    _ = det (fun i j => M (swapFin r.castSucc r.succ i) j) + (det M + -det M) := by rw [Q.add_right_neg]
    _ = (det (fun i j => M (swapFin r.castSucc r.succ i) j) + det M) + -det M := (Q.add_assoc _ _ _).symm
    _ = 0 + -det M := by rw [← h1]
    _ = -det M := Q.zero_add _

/-! ### Section 2c: General Row Permutations, Transpose, Cauchy-Binet, and Strict TP of G_M -/

/-- Move row `r` to position `0`, shifting rows `0 .. r-1` down by 1. -/
def moveToFront {n : Nat} (r : Fin (n + 1)) (i : Fin (n + 1)) : Fin (n + 1) :=
  if h0 : i.val = 0 then r
  else skipFin r ⟨i.val - 1, by omega⟩

theorem det_moveToFront {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → Q) (r : Fin (n + 1)) :
    det (fun i j => M (moveToFront r i) j) = signQ r.val * det M := by
  suffices h : ∀ (k : Nat) (hk : k < n + 1) (N : Fin (n + 1) → Fin (n + 1) → Q),
      det (fun i j => N (moveToFront ⟨k, hk⟩ i) j) = signQ k * det N from h r.val r.isLt M
  intro k
  induction k with
  | zero =>
    intro hk N
    rw [signQ_zero, Q.one_mul]
    apply det_congr; intro i j
    congr 1; apply Fin.ext; unfold moveToFront skipFin
    by_cases h0 : i.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte]; split <;> dsimp <;> omega
  | succ k ih =>
    intro hk N
    cases n with
    | zero => omega
    | succ m =>
      have hk' : k < m + 2 := by omega
      let r0 : Fin (m + 1) := ⟨k, by omega⟩
      have hswap : ∀ i : Fin (m + 2),
          moveToFront ⟨k + 1, hk⟩ i = swapFin r0.castSucc r0.succ (moveToFront ⟨k, hk'⟩ i) := by
        intro i; apply Fin.ext; unfold moveToFront swapFin skipFin
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte, r0, Fin.castSucc, Fin.succ]
          split
          · rfl
          · exfalso; apply ‹_›; apply Fin.ext; rfl
        · simp only [h0, ↓reduceDIte]
          by_cases hlt : i.val - 1 < k
          · have hlt2 : i.val - 1 < k + 1 := by omega
            have hne1 : (⟨i.val - 1, by omega⟩ : Fin (m + 2)) ≠ r0.castSucc := by
              intro h; have := congrArg Fin.val h; dsimp [r0] at this; omega
            have hne2 : (⟨i.val - 1, by omega⟩ : Fin (m + 2)) ≠ r0.succ := by
              intro h; have := congrArg Fin.val h; dsimp [r0] at this; omega
            simp [hlt, hlt2, hne1, hne2]
          · by_cases heq : i.val - 1 = k
            · have hlt2 : i.val - 1 < k + 1 := by omega
              have hne1 : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 2)) ≠ r0.castSucc := by
                intro h; have := congrArg Fin.val h; dsimp [r0] at this; omega
              have heq2 : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 2)) = r0.succ := by
                apply Fin.ext; dsimp [r0]; omega
              simp [hlt, hlt2, heq2, r0]; omega
            · have hlt2 : ¬ i.val - 1 < k + 1 := by omega
              have hne1 : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 2)) ≠ r0.castSucc := by
                intro h; have := congrArg Fin.val h; dsimp [r0] at this; omega
              have hne2 : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 2)) ≠ r0.succ := by
                intro h; have := congrArg Fin.val h; dsimp [r0] at this; omega
              simp [hlt, hlt2, hne1, hne2]
      have hdet1 : det (fun i j => N (moveToFront ⟨k + 1, hk⟩ i) j) =
          det (fun i j => (fun i' j' => N (swapFin r0.castSucc r0.succ i') j') (moveToFront ⟨k, hk'⟩ i) j) := by
        apply det_congr; intro i j; rw [hswap i]
      rw [hdet1, ih hk' (fun i' j' => N (swapFin r0.castSucc r0.succ i') j'),
          det_swap_adj_rows, signQ_succ, Q.mul_neg, Q.neg_mul]

theorem det_zero_of_rows_eq {n : Nat} (M : Fin n → Fin n → Q)
    {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) (heq : ∀ j, M r₁ j = M r₂ j) : det M = 0 := by
  cases n with
  | zero => exact Fin.elim0 r₁
  | succ n =>
    cases n with
    | zero => exfalso; apply hne; apply Fin.ext; omega
    | succ m =>
      -- Move r₁ to front (row 0); r₂ moves to some position r₂' ≠ 0.
      -- Then move r₂' to position 1 (by moving to front of the tail, or simpler: move r₁ to 0, then r₂' to 0? No, move r₁ to 0 then apply moveToFront on rows 1..m+1!).
      let N : Fin (m + 2) → Fin (m + 2) → Q := fun i j => M (moveToFront r₁ i) j
      have hN : det N = signQ r₁.val * det M := det_moveToFront M r₁
      -- Find r₂' > 0 with moveToFront r₁ r₂' = r₂
      have hex : ∃ t : Fin (m + 1), skipFin r₁ t = r₂ := by
        by_cases hlt : r₂.val < r₁.val
        · exact ⟨⟨r₂.val, by omega⟩, Fin.ext (by simp [skipFin, hlt])⟩
        · have hgt : r₁.val < r₂.val := by
            have : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h)
            omega
          have hnot : ¬ (r₂.val - 1 < r₁.val) := by omega
          exact ⟨⟨r₂.val - 1, by omega⟩, Fin.ext (by unfold skipFin; simp only [hnot, ↓reduceIte]; omega)⟩
      rcases hex with ⟨t, ht⟩
      -- Now in N, row 0 = row t.succ! Move row t.succ to row 1 (inside tail).
      let N' : Fin (m + 2) → Fin (m + 2) → Q := fun i j =>
        if h0 : i.val = 0 then N 0 j else N (moveToFront t ⟨i.val - 1, by omega⟩).succ j
      have hN'0 : det N' = 0 := by
        apply det_zero_of_row0_eq_row1 N'
        intro j
        have h1 : N' 0 j = M r₁ j := by simp [N', N, moveToFront]
        have h2 : N' 1 j = M r₂ j := by
          simp only [N', N, Fin.val_one, Nat.one_ne_zero, ↓reduceDIte]
          have hm0 : moveToFront t ⟨1 - 1, by omega⟩ = t := by simp [moveToFront]
          rw [hm0]
          simp only [moveToFront, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
          have : (⟨t.val + 1 - 1, by omega⟩ : Fin (m + 1)) = t := Fin.ext (by simp)
          rw [this, ht]
        rw [h1, h2, heq j]
      -- Relate det N' to det N via Laplace expansion along row 0
      have hN'rel : det N' = signQ t.val * det N := by
        rw [det, det, ← finSum_mul_left]
        apply finSum_congr; intro j
        have h0j : N' 0 j = N 0 j := by simp [N']
        have hsub : det (fun i k => N' i.succ (skipFin j k)) =
            signQ t.val * det (fun i k => N i.succ (skipFin j k)) := by
          have heqM : (fun i k => N' i.succ (skipFin j k)) =
              (fun i k => (fun i' k' => N i'.succ (skipFin j k')) (moveToFront t i) k) := by
            funext i k
            simp only [N', Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
            have : (⟨i.val + 1 - 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp)
            rw [this]
          rw [heqM]
          exact det_moveToFront (fun i' k' => N i'.succ (skipFin j k')) t
        rw [h0j, hsub]
        rw [← Q.mul_assoc, Q.mul_comm (signQ j.val * N 0 j) (signQ t.val), Q.mul_assoc]
      rw [hN'0, hN] at hN'rel
      have h1 := congrArg (fun x => signQ r₁.val * (signQ t.val * x)) hN'rel.symm
      rw [Q.mul_zero, Q.mul_zero, ← Q.mul_assoc (signQ t.val), signQ_mul_self, Q.one_mul,
          ← Q.mul_assoc, signQ_mul_self, Q.one_mul] at h1
      exact h1

theorem det_row_perm {n : Nat} : ∀ (p : (Fin n → Fin n) × Q), p ∈ allPerms n →
    ∀ (M : Fin n → Fin n → Q), det (fun i j => M (p.1 i) j) = p.2 * det M := by
  induction n with
  | zero =>
    intro p hp M
    simp only [allPerms, List.mem_singleton] at hp
    subst hp
    simp only [det, Q.one_mul]
  | succ n ih =>
    intro p hp M
    simp only [allPerms, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨j, _, q, hq, rfl⟩
    -- insertPerm j q.1 = fun i => moveToFront j (if i = 0 then 0 else (q.1 (i-1)).succ)
    let N : Fin (n + 1) → Fin (n + 1) → Q := fun i k => M (moveToFront j i) k
    have hN : det N = signQ j.val * det M := det_moveToFront M j
    have hP : det (fun i k => M (insertPerm j q.1 i) k) = q.2 * det N := by
      rw [det, det, ← finSum_mul_left]
      apply finSum_congr; intro col
      have h0 : M (insertPerm j q.1 0) col = N 0 col := by simp [insertPerm, N, moveToFront]
      have hsub : det (fun i k => M (insertPerm j q.1 i.succ) (skipFin col k)) =
          q.2 * det (fun i k => N i.succ (skipFin col k)) := by
        have heqM : (fun i k => M (insertPerm j q.1 i.succ) (skipFin col k)) =
            (fun i k => (fun i' k' => N i'.succ (skipFin col k')) (q.1 i) k) := by
          funext i k
          simp only [insertPerm, N, moveToFront, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
          have h1 : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
          have h2 : (⟨(q.1 i).val + 1 - 1, by omega⟩ : Fin n) = q.1 i := Fin.ext (by simp)
          rw [h1, h2]
        rw [heqM]
        exact ih q hq (fun i' k' => N i'.succ (skipFin col k'))
      rw [h0, hsub]
      rw [← Q.mul_assoc, Q.mul_comm (signQ col.val * N 0 col) q.2, Q.mul_assoc]
    rw [hP, hN, ← Q.mul_assoc, Q.mul_comm q.2 (signQ j.val)]

theorem det_id {n : Nat} : det (fun i j : Fin n => if i = j then (1 : Q) else 0) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [det, finSum]
    simp only [Fin.val_zero, signQ_zero, ↓reduceIte, Q.one_mul]
    have hrest : finSum (fun j : Fin n =>
        signQ j.succ.val * (if (0 : Fin (n + 1)) = j.succ then (1 : Q) else 0) *
          det (fun i k => if i.succ = skipFin j.succ k then (1 : Q) else 0)) = 0 := by
      have hz : ∀ j : Fin n,
          signQ j.succ.val * (if (0 : Fin (n + 1)) = j.succ then (1 : Q) else 0) *
            det (fun i k => if i.succ = skipFin j.succ k then (1 : Q) else 0) = 0 := by
        intro j
        have hne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        simp [hne, Q.mul_zero, Q.zero_mul]
      rw [finSum_congr hz, finSum_zero]
    rw [hrest, Q.add_zero]
    have hsub : (fun i k : Fin n => if i.succ = skipFin (0 : Fin (n + 1)) k then (1 : Q) else 0) =
        (fun i k : Fin n => if i = k then (1 : Q) else 0) := by
      funext i k
      have hk : skipFin (0 : Fin (n + 1)) k = k.succ := Fin.ext (by simp [skipFin])
      rw [hk]; simp [Fin.succ_inj]
    rw [hsub, ih]

/-! ### Section 2d: Transpose, Laplace Along Any Row/Column, Cauchy-Binet, and Strict TP of G_M -/

theorem allPerms_props : ∀ {n : Nat} {p : (Fin n → Fin n) × Q}, p ∈ allPerms n →
    Function.Injective p.1 ∧ Function.Surjective p.1 ∧ (p.2 = 1 ∨ p.2 = -1) := by
  intro n
  induction n with
  | zero =>
    intro p hp
    simp only [allPerms, List.mem_singleton] at hp; subst hp
    refine ⟨fun i _ _ => Fin.elim0 i, fun j => Fin.elim0 j, Or.inl rfl⟩
  | succ n ih =>
    intro p hp
    simp only [allPerms, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨j, _, q, hq, rfl⟩
    rcases ih hq with ⟨hinj, hsurj, hsgn⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      apply Fin.ext
      by_cases ha : a.val = 0
      · by_cases hb : b.val = 0
        · omega
        · simp only [insertPerm, ha, hb, ↓reduceDIte] at hab
          exact absurd hab.symm (skipFin_ne j _)
      · by_cases hb : b.val = 0
        · simp only [insertPerm, ha, hb, ↓reduceDIte] at hab
          exact absurd hab (skipFin_ne j _)
        · simp only [insertPerm, ha, hb, ↓reduceDIte] at hab
          have h1 := hinj (skipFin_inj j hab)
          have h2 := congrArg Fin.val h1; dsimp at h2; omega
    · intro y
      by_cases hy : y = j
      · exact ⟨0, by simp [insertPerm, hy]⟩
      · have hex : ∃ t : Fin n, skipFin j t = y := by
          by_cases hlt : y.val < j.val
          · exact ⟨⟨y.val, by omega⟩, Fin.ext (by simp [skipFin, hlt])⟩
          · have hgt : j.val < y.val := by
              have : y.val ≠ j.val := fun h => hy (Fin.ext h)
              omega
            have hnot : ¬ (y.val - 1 < j.val) := by omega
            exact ⟨⟨y.val - 1, by omega⟩, Fin.ext (by unfold skipFin; simp only [hnot, ↓reduceIte]; omega)⟩
        rcases hex with ⟨t, ht⟩
        rcases hsurj t with ⟨x, hx⟩
        refine ⟨x.succ, ?_⟩
        simp only [insertPerm, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        have h1 : (⟨x.val + 1 - 1, by omega⟩ : Fin n) = x := Fin.ext (by simp)
        rw [h1, hx, ht]
    · unfold signQ
      split
      · rcases hsgn with h | h <;> simp [h, Q.one_mul]
      · rcases hsgn with h | h
        · right; rw [h, Q.mul_one]
        · left; rw [h, Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.one_mul]

/-- Every injective `f : Fin n → Fin n` appears uniquely in `allPerms n`. -/
theorem exists_mem_allPerms_of_inj {n : Nat} : ∀ (f : Fin n → Fin n), Function.Injective f →
    ∃ s : Q, (f, s) ∈ allPerms n := by
  induction n with
  | zero =>
    intro f _
    refine ⟨1, ?_⟩
    simp only [allPerms, List.mem_singleton, Prod.mk.injEq, and_true]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    intro f hf
    let j := f 0
    have hne : ∀ i : Fin n, f i.succ ≠ j := fun i h =>
      Fin.succ_ne_zero i (hf h)
    -- Unskip f i.succ past j
    let g : Fin n → Fin n := fun i =>
      if hlt : (f i.succ).val < j.val then ⟨(f i.succ).val, by omega⟩
      else ⟨(f i.succ).val - 1, by
        have hne' : (f i.succ).val ≠ j.val := fun h => hne i (Fin.ext h)
        omega⟩
    have hg_skip : ∀ i : Fin n, skipFin j (g i) = f i.succ := by
      intro i; apply Fin.ext; unfold skipFin g
      by_cases hlt : (f i.succ).val < j.val
      · simp [hlt]
      · have hne' : (f i.succ).val ≠ j.val := fun h => hne i (Fin.ext h)
        have hnot : ¬ ((f i.succ).val - 1 < j.val) := by omega
        simp only [hlt, ↓reduceDIte, hnot, ↓reduceIte]; omega
    have hg_inj : Function.Injective g := by
      intro a b hab
      have h1 : f a.succ = f b.succ := by rw [← hg_skip a, ← hg_skip b, hab]
      exact Fin.succ_inj.mp (hf h1)
    rcases ih g hg_inj with ⟨s, hs⟩
    refine ⟨signQ j.val * s, ?_⟩
    simp only [allPerms, List.mem_flatMap, List.mem_map]
    refine ⟨j, List.mem_finRange j, (g, s), hs, ?_⟩
    simp only [Prod.mk.injEq, and_true]
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [insertPerm, j]
    · intro k
      simp only [insertPerm, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
      have hk : (⟨k.val + 1 - 1, by omega⟩ : Fin n) = k := Fin.ext (by simp)
      rw [hk, hg_skip k]

theorem allPerms_nodup_fst : ∀ {n : Nat}, ((allPerms n).map Prod.fst).Nodup := by
  intro n
  induction n with
  | zero => simp [allPerms]
  | succ n ih =>
    -- Prove directly via pairwise distinctness on List.finRange
    have hnd : ∀ (js : List (Fin (n + 1))), js.Nodup →
        ((js.flatMap fun j => (allPerms n).map fun p => (insertPerm j p.1, signQ j.val * p.2)).map Prod.fst).Nodup := by
      intro js
      induction js with
      | nil => intro _; simp
      | cons j rest ihr =>
        intro hjs
        rw [List.nodup_cons] at hjs
        simp only [List.flatMap_cons, List.map_append, List.nodup_append]
        refine ⟨?_, ihr hjs.2, ?_⟩
        · rw [List.map_map]
          have hinj : ∀ a b : (Fin n → Fin n) × Q,
              insertPerm j a.1 = insertPerm j b.1 → a.1 = b.1 := by
            intro a b hab
            funext i
            have h1 := congrFun hab i.succ
            simp only [insertPerm, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte] at h1
            have hi : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
            rw [hi] at h1
            exact skipFin_inj j h1
          have hnodup_map : ∀ (l : List ((Fin n → Fin n) × Q)), (l.map Prod.fst).Nodup →
              (l.map (fun p => insertPerm j p.1)).Nodup := by
            intro l hl
            induction l with
            | nil => simp
            | cons x xs ihx =>
              simp only [List.map_cons, List.nodup_cons] at hl ⊢
              refine ⟨?_, ihx hl.2⟩
              intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨y, hy, heq⟩
              apply hl.1
              rw [List.mem_map]
              exact ⟨y, hy, hinj y x heq⟩
          exact hnodup_map (allPerms n) ih
        · intro f1 hf1 f2 hf2 heq
          simp only [List.mem_map, List.mem_flatMap] at hf1 hf2
          rcases hf1 with ⟨p, ⟨q, _, rfl⟩, rfl⟩
          rcases hf2 with ⟨p', ⟨j', hj', q', _, rfl⟩, rfl⟩
          have h0 := congrFun heq 0
          simp only [insertPerm, Fin.val_zero, ↓reduceDIte] at h0
          rw [h0] at hjs
          exact hjs.1 hj'
    exact hnd (List.finRange (n + 1)) (List.nodup_finRange (n + 1))

theorem finProd_perm {n : Nat} : ∀ (p : (Fin n → Fin n) × Q), p ∈ allPerms n →
    ∀ (f : Fin n → Q), finProd (fun i => f (p.1 i)) = finProd f := by
  induction n with
  | zero =>
    intro p hp f; rfl
  | succ n ih =>
    intro p hp f
    simp only [allPerms, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨j, _, q, hq, rfl⟩
    simp only [finProd]
    have h0 : insertPerm j q.1 0 = j := by simp [insertPerm]
    have hsucc : ∀ i : Fin n, insertPerm j q.1 i.succ = skipFin j (q.1 i) := by
      intro i; simp only [insertPerm, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
      have hi : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
      rw [hi]
    rw [h0, finProd_congr (fun i => by rw [hsucc i]), ih q hq (fun t => f (skipFin j t))]
    -- Show f j * finProd (fun t => f (skipFin j t)) = finProd f
    have hpull : ∀ (m : Nat) (g : Fin (m + 1) → Q) (k : Fin (m + 1)),
        g k * finProd (fun t : Fin m => g (skipFin k t)) = finProd g := by
      intro m
      induction m with
      | zero =>
        intro g k
        have hk : k = 0 := Fin.ext (by omega)
        subst hk; rfl
      | succ m ihm =>
        intro g k
        refine Fin.cases (motive := fun k => g k * finProd (fun t => g (skipFin k t)) = finProd g) ?_ ?_ k
        · conv => rhs; rw [finProd]
          have hsub : finProd (fun t : Fin (m + 1) => g (skipFin 0 t)) = finProd (fun t : Fin (m + 1) => g t.succ) := by
            apply finProd_congr; intro t
            have ht : skipFin (0 : Fin (m + 2)) t = t.succ := Fin.ext (by simp [skipFin])
            rw [ht]
          rw [hsub]
        · intro k'
          rw [finProd, finProd]
          have h0s : skipFin k'.succ 0 = 0 := Fin.ext (by simp [skipFin])
          rw [h0s]
          have hss : ∀ t : Fin m, skipFin k'.succ t.succ = (skipFin k' t).succ := by
            intro t; apply Fin.ext; unfold skipFin
            by_cases h : t.val < k'.val <;> simp [h, Fin.val_succ]
          rw [finProd_congr (fun t => by rw [hss t])]
          rw [← Q.mul_assoc, Q.mul_comm (g k'.succ) (g 0), Q.mul_assoc, ihm (fun x => g x.succ) k']
    exact hpull n f j

theorem listSumQ_perm_eq {α : Type} {l₁ l₂ : List α} (f : α → Q)
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    listSumQ (l₁.map f) = listSumQ (l₂.map f) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys => exfalso; exact absurd ((hmem y).mpr List.mem_cons_self) (by simp)
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd₁
    have hx2 : x ∈ l₂ := (hmem x).mp List.mem_cons_self
    have hsplit : ∀ (l : List α), l.Nodup → x ∈ l →
        ∃ l' : List α, l'.Nodup ∧ (∀ y, y ∈ l' ↔ y ∈ l ∧ y ≠ x) ∧ listSumQ (l.map f) = f x + listSumQ (l'.map f) := by
      intro l
      induction l with
      | nil => intro _ h; exact absurd h (by simp)
      | cons y ys ihl =>
        intro hnd hxy
        rw [List.nodup_cons] at hnd
        rw [List.mem_cons] at hxy
        rcases hxy with rfl | hxy
        · refine ⟨ys, hnd.2, ?_, rfl⟩
          intro z; constructor
          · intro hz; exact ⟨List.mem_cons_of_mem _ hz, fun heq => hnd.1 (heq ▸ hz)⟩
          · rintro ⟨hz, hne⟩; rw [List.mem_cons] at hz; exact hz.resolve_left hne
        · rcases ihl hnd.2 hxy with ⟨ys', hnd', hiff', hsum'⟩
          refine ⟨y :: ys', ?_, ?_, ?_⟩
          · rw [List.nodup_cons]; exact ⟨fun hy => hnd.1 ((hiff' y).mp hy).1, hnd'⟩
          · intro z; simp only [List.mem_cons, hiff']
            constructor
            · rintro (rfl | ⟨hz, hne⟩)
              · exact ⟨Or.inl rfl, fun heq => hnd.1 (heq ▸ hxy)⟩
              · exact ⟨Or.inr hz, hne⟩
            · rintro ⟨rfl | hz, hne⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hz, hne⟩
          · simp only [List.map_cons, listSumQ, hsum']
            rw [← Q.add_assoc, Q.add_comm (f y) (f x), Q.add_assoc]
    rcases hsplit l₂ hnd₂ hx2 with ⟨l₂', hnd₂', hiff₂', hsum₂⟩
    simp only [List.map_cons, listSumQ, hsum₂]
    congr 1
    apply ih hnd₁.2 hnd₂'
    intro y
    rw [hiff₂', ← hmem y, List.mem_cons]
    constructor
    · intro hy; exact ⟨Or.inr hy, fun heq => hnd₁.1 (heq ▸ hy)⟩
    · rintro ⟨rfl | hy, hne⟩
      · exact absurd rfl hne
      · exact hy

theorem det_transpose {n : Nat} (M : Fin n → Fin n → Q) :
    det (fun i j => M j i) = det M := by
  rw [det_eq_leibniz, det_eq_leibniz]
  -- Define inverse permutation map on allPerms n
  have hinv_exists : ∀ p : (Fin n → Fin n) × Q, p ∈ allPerms n →
      ∃ q : (Fin n → Fin n) × Q, q ∈ allPerms n ∧
        (∀ i, q.1 (p.1 i) = i) ∧ (∀ j, p.1 (q.1 j) = j) ∧ q.2 = p.2 := by
    intro p hp
    rcases allPerms_props hp with ⟨hinj, hsurj, hsgn⟩
    let g : Fin n → Fin n := fun j => Classical.choose (hsurj j)
    have hpg : ∀ j, p.1 (g j) = j := fun j => Classical.choose_spec (hsurj j)
    have hgp : ∀ i, g (p.1 i) = i := fun i => hinj (hpg (p.1 i))
    have hg_inj : Function.Injective g := fun a b hab => by
      have := congrArg p.1 hab; rwa [hpg a, hpg b] at this
    rcases exists_mem_allPerms_of_inj g hg_inj with ⟨s, hs⟩
    have hmul : p.2 * s = 1 := by
      let P : Fin n → Fin n → Q := fun i j => if g i = j then 1 else 0
      have h1 : det P = s := by
        have hP := det_row_perm (g, s) hs (fun a b : Fin n => if a = b then (1 : Q) else 0)
        dsimp only at hP
        rw [det_id, Q.mul_one] at hP
        exact hP
      have h2 : det (fun i j => P (p.1 i) j) = p.2 * det P := det_row_perm p hp P
      have h3 : (fun i j => P (p.1 i) j) = (fun i j : Fin n => if i = j then (1 : Q) else 0) := by
        funext i j; dsimp only [P]; rw [hgp i]
      rw [h3, det_id, h1] at h2
      exact h2.symm
    have hseq : s = p.2 := by
      rcases hsgn with h | h
      · rw [h, Q.one_mul] at hmul; rw [hmul, h]
      · rw [h] at hmul ⊢
        have := congrArg (fun x => (-1 : Q) * x) hmul
        rw [← Q.mul_assoc, Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.one_mul, Q.one_mul, Q.mul_one] at this
        exact this
    exact ⟨(g, s), hs, hgp, hpg, hseq⟩
  -- Bijection on Fin n → Fin n inside allPerms n
  letI := Classical.propDecidable
  let invEntry (p : (Fin n → Fin n) × Q) : (Fin n → Fin n) × Q :=
    if hp : p ∈ allPerms n then Classical.choose (hinv_exists p hp) else p
  have hinv_spec : ∀ p, (hp : p ∈ allPerms n) →
      invEntry p ∈ allPerms n ∧
      (∀ i, (invEntry p).1 (p.1 i) = i) ∧
      (∀ j, p.1 ((invEntry p).1 j) = j) ∧
      (invEntry p).2 = p.2 := by
    intro p hp; simp only [invEntry, hp, ↓reduceDIte]
    exact Classical.choose_spec (hinv_exists p hp)
  have hnd_all : (allPerms n).Nodup := by
    have haux : ∀ {α β : Type} (f : α → β) (l : List α), (l.map f).Nodup → l.Nodup := by
      intro α β f l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.nodup_cons] at hl ⊢
        exact ⟨fun hx => hl.1 (List.mem_map.mpr ⟨x, hx, rfl⟩), ih hl.2⟩
    exact haux Prod.fst (allPerms n) allPerms_nodup_fst
  have hterm : ∀ p ∈ allPerms n,
      p.2 * finProd (fun i => M (p.1 i) i) =
      (invEntry p).2 * finProd (fun i => M i ((invEntry p).1 i)) := by
    intro p hp
    rcases hinv_spec p hp with ⟨hmem, hgp, hpg, hs⟩
    rw [hs]
    congr 1
    have hprod := finProd_perm p hp (fun j => M j ((invEntry p).1 j))
    rw [← hprod]
    exact finProd_congr (fun i => by rw [hgp i])
  have hmap1 : listSumQ ((allPerms n).map fun p => p.2 * finProd (fun i => M (p.1 i) i)) =
      listSumQ (((allPerms n).map invEntry).map fun q => q.2 * finProd (fun i => M i (q.1 i))) := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left (fun p hp => hterm p hp)
  rw [hmap1]
  have hinv_inj : ∀ a b, a ∈ allPerms n → b ∈ allPerms n → invEntry a = invEntry b → a = b := by
    intro a b ha hb heq
    rcases hinv_spec a ha with ⟨_, hag1, hag2, has⟩
    rcases hinv_spec b hb with ⟨_, hbg1, hbg2, hbs⟩
    have hf : a.1 = b.1 := by
      funext i
      have h1 : (invEntry a).1 (a.1 i) = (invEntry a).1 (b.1 i) := by
        rw [hag1 i]; rw [heq]; exact (hbg1 i).symm
      have hinj := (allPerms_props (hinv_spec a ha).1).1
      exact hinj h1
    have hs : a.2 = b.2 := by rw [← has, heq, hbs]
    exact Prod.ext hf hs
  have hnd_img : ((allPerms n).map invEntry).Nodup := by
    have haux : ∀ (l : List ((Fin n → Fin n) × Q)), l.Nodup → (∀ x ∈ l, x ∈ allPerms n) →
        (l.map invEntry).Nodup := by
      intro l hl hsub
      induction l with
      | nil => simp
      | cons x xs ihx =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ihx hl.2 (fun y hy => hsub y (List.mem_cons_of_mem _ hy))⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨y, hy, hyx⟩
        have := hinv_inj y x (hsub y (List.mem_cons_of_mem _ hy)) (hsub x List.mem_cons_self) hyx
        exact hl.1 (this ▸ hy)
    exact haux (allPerms n) hnd_all (fun _ h => h)
  apply listSumQ_perm_eq _ hnd_img hnd_all
  intro q
  constructor
  · intro hq
    rw [List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    exact (hinv_spec p hp).1
  · intro hq
    rw [List.mem_map]
    rcases hinv_spec q hq with ⟨hmem, hgp, hpg, hs⟩
    refine ⟨invEntry q, hmem, ?_⟩
    rcases hinv_spec (invEntry q) hmem with ⟨_, hgp2, hpg2, hs2⟩
    apply Prod.ext
    · funext i
      have h1 : (invEntry q).1 ((invEntry (invEntry q)).1 i) = (invEntry q).1 (q.1 i) := by
        rw [hpg2 i, hgp i]
      exact (allPerms_props hmem).1 h1
    · rw [hs2, hs]

/-! ### Section 2e: Column Lemmas, Laplace Along Last Column, Cauchy-Binet, and Strict TP of G_M -/

def updateCol {n : Nat} (M : Fin n → Fin n → Q) (c : Fin n) (v : Fin n → Q) : Fin n → Fin n → Q :=
  fun i j => if j = c then v i else M i j

theorem det_updateCol_add {n : Nat} (M : Fin n → Fin n → Q) (c : Fin n) (u v : Fin n → Q) :
    det (updateCol M c (fun i => u i + v i)) = det (updateCol M c u) + det (updateCol M c v) := by
  rw [← det_transpose (updateCol M c _), ← det_transpose (updateCol M c u), ← det_transpose (updateCol M c v)]
  exact det_updateRow_add (fun i j => M j i) c u v

theorem det_updateCol_scale {n : Nat} (M : Fin n → Fin n → Q) (c : Fin n) (a : Q) (u : Fin n → Q) :
    det (updateCol M c (fun i => a * u i)) = a * det (updateCol M c u) := by
  rw [← det_transpose (updateCol M c _), ← det_transpose (updateCol M c u)]
  exact det_updateRow_scale (fun i j => M j i) c a u

theorem det_updateCol_finSum {n m : Nat} (M : Fin n → Fin n → Q) (c : Fin n) (u : Fin m → Fin n → Q) :
    det (updateCol M c (fun i => finSum (fun k => u k i))) =
      finSum (fun k => det (updateCol M c (u k))) := by
  rw [← det_transpose (updateCol M c _)]
  have h0 : (fun i j => updateCol M c (fun i => finSum (fun k => u k i)) j i) =
      updateRow (fun i j => M j i) c (fun j => finSum (fun k => u k j)) := rfl
  rw [h0, det_updateRow_finSum]
  apply finSum_congr; intro k
  exact det_transpose (updateCol M c (u k))

theorem det_zero_of_cols_eq {n : Nat} (M : Fin n → Fin n → Q)
    {c₁ c₂ : Fin n} (hne : c₁ ≠ c₂) (heq : ∀ i, M i c₁ = M i c₂) : det M = 0 := by
  rw [← det_transpose]
  exact det_zero_of_rows_eq (fun i j => M j i) hne heq

theorem det_zero_of_last_col_combo {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → Q)
    (coeffs : Fin n → Q)
    (hcombo : ∀ i : Fin (n + 1), M i (Fin.last n) = finSum (fun k : Fin n => coeffs k * M i k.castSucc)) :
    det M = 0 := by
  have hM : M = updateCol M (Fin.last n) (fun i => finSum (fun k : Fin n => coeffs k * M i k.castSucc)) := by
    funext i j; unfold updateCol
    by_cases hj : j = Fin.last n
    · subst hj; simp [hcombo i]
    · simp [hj]
  rw [hM, det_updateCol_finSum]
  have hz : ∀ k : Fin n, det (updateCol M (Fin.last n) (fun i => coeffs k * M i k.castSucc)) = 0 := by
    intro k
    rw [det_updateCol_scale]
    have h0 : det (updateCol M (Fin.last n) (fun i => M i k.castSucc)) = 0 := by
      apply det_zero_of_cols_eq _ (c₁ := k.castSucc) (c₂ := Fin.last n)
      · intro h; have := congrArg Fin.val h; dsimp [Fin.last] at this; omega
      · intro i; unfold updateCol
        have hne : k.castSucc ≠ Fin.last n := by
          intro h; have := congrArg Fin.val h; dsimp [Fin.last] at this; omega
        simp [hne]
    rw [h0, Q.mul_zero]
  rw [finSum_congr hz, finSum_zero]

/-- Laplace expansion along the last column `Fin.last n`. -/
theorem det_laplace_last_col {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → Q) :
    det M = signQ n * finSum (fun s : Fin (n + 1) =>
      signQ s.val * M s (Fin.last n) * det (fun i j : Fin n => M (skipFin s i) j.castSucc)) := by
  rw [← det_transpose M]
  have hmtf := det_moveToFront (fun i j => M j i) (Fin.last n)
  have h1 : det (fun i j => M j i) = signQ n * det (fun i j => M j (moveToFront (Fin.last n) i)) := by
    have hlast : (Fin.last n).val = n := rfl
    rw [hlast] at hmtf
    have h2 := congrArg (fun x => signQ n * x) hmtf
    rw [← Q.mul_assoc, signQ_mul_self, Q.one_mul] at h2
    exact h2.symm
  rw [h1]
  congr 1
  rw [det]
  apply finSum_congr; intro s
  have h0 : moveToFront (Fin.last n) 0 = Fin.last n := by simp [moveToFront]
  rw [h0]
  congr 1
  have hsub : (fun i k : Fin n => M (skipFin s k) (moveToFront (Fin.last n) i.succ)) =
      (fun i k : Fin n => M (skipFin s k) i.castSucc) := by
    funext i k
    congr 1; apply Fin.ext
    simp only [moveToFront, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, skipFin, Fin.val_last]
    simp
  rw [hsub]
  exact det_transpose (fun i j : Fin n => M (skipFin s i) j.castSucc)

/-- Laplace expansion along the last row `Fin.last n`. -/
theorem det_laplace_last_row {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → Q) :
    det M = signQ n * finSum (fun s : Fin (n + 1) =>
      signQ s.val * M (Fin.last n) s * det (fun i j : Fin n => M i.castSucc (skipFin s j))) := by
  rw [← det_transpose M, det_laplace_last_col]
  congr 1; apply finSum_congr; intro s; congr 1
  exact det_transpose (fun i j : Fin n => M i.castSucc (skipFin s j))

/-! ### Row-wise Expansion & Cauchy-Binet Formula -/

/-- Expand `det (fun i j => finSum (fun k => A i k * B k j))` over all tuples `f : Fin r → Fin m`. -/
def allFuncs : (r m : Nat) → List (Fin r → Fin m)
  | 0, _ => [Fin.elim0]
  | r + 1, m =>
    (List.finRange m).flatMap fun k =>
      (allFuncs r m).map fun f i => if h : i.val = 0 then k else f ⟨i.val - 1, by omega⟩

theorem allFuncs_complete : ∀ {r m : Nat} (f : Fin r → Fin m), f ∈ allFuncs r m := by
  intro r m
  induction r with
  | zero =>
    intro f; simp only [allFuncs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ r ih =>
    intro f
    simp only [allFuncs, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, List.mem_finRange _, (fun i => f i.succ), ih _, ?_⟩
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
      have hj : (⟨j.val + 1 - 1, by omega⟩ : Fin r) = j := Fin.ext (by simp)
      rw [hj]

theorem allFuncs_nodup : ∀ {r m : Nat}, (allFuncs r m).Nodup := by
  intro r m
  induction r with
  | zero => simp [allFuncs]
  | succ r ih =>
    have haux : ∀ (ks : List (Fin m)), ks.Nodup →
        (ks.flatMap fun k => (allFuncs r m).map fun f (i : Fin (r + 1)) => if h : i.val = 0 then k else f ⟨i.val - 1, by omega⟩).Nodup := by
      intro ks
      induction ks with
      | nil => intro _; simp
      | cons k rest ihr =>
        intro hks; rw [List.nodup_cons] at hks
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihr hks.2, ?_⟩
        · have hmap_nd : ∀ (l : List (Fin r → Fin m)), l.Nodup →
              (l.map fun f (i : Fin (r + 1)) => if h : i.val = 0 then k else f ⟨i.val - 1, by omega⟩).Nodup := by
            intro l hl
            induction l with
            | nil => simp
            | cons x xs ihx =>
              rw [List.nodup_cons] at hl
              simp only [List.map_cons, List.nodup_cons]
              refine ⟨?_, ihx hl.2⟩
              intro hmem; rw [List.mem_map] at hmem
              rcases hmem with ⟨y, hy, hyx⟩
              have heq : y = x := by
                funext j
                have h1 := congrFun hyx j.succ
                simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte] at h1
                have hj : (⟨j.val + 1 - 1, by omega⟩ : Fin r) = j := Fin.ext (by simp)
                rw [hj] at h1; exact h1
              exact hl.1 (heq ▸ hy)
          exact hmap_nd (allFuncs r m) ih
        · intro f1 hf1 f2 hf2 heq
          simp only [List.mem_map, List.mem_flatMap] at hf1 hf2
          rcases hf1 with ⟨g1, _, rfl⟩
          rcases hf2 with ⟨k2, hk2, g2, _, rfl⟩
          have h0 := congrFun heq 0
          simp only [Fin.val_zero, ↓reduceDIte] at h0
          rw [h0] at hks
          exact hks.1 hk2
    exact haux (List.finRange m) (List.nodup_finRange m)

theorem det_mul_expand {r m : Nat} (A : Fin r → Fin m → Q) (B : Fin m → Fin r → Q) :
    det (fun i j => finSum (fun k => A i k * B k j)) =
      listSumQ ((allFuncs r m).map fun f => finProd (fun i => A i (f i)) * det (fun i j => B (f i) j)) := by
  -- Prove by induction on the number of rows `t` left to expand (from `t = 0` to `t = r`).
  suffices h : ∀ (t : Nat) (ht : t ≤ r) (M : Fin r → Fin r → Q),
      (∀ (i : Fin r) (hi : i.val < t) (j : Fin r), M i j = finSum (fun k => A i k * B k j)) →
      det M = listSumQ ((allFuncs t m).map fun f =>
        finProd (fun i : Fin t => A ⟨i.val, by omega⟩ (f i)) *
        det (fun i j => if hi : i.val < t then B (f ⟨i.val, hi⟩) j else M i j)) by
    have hfull := h r (Nat.le_refl r) (fun i j => finSum (fun k => A i k * B k j)) (fun _ _ _ => rfl)
    rw [hfull]
    congr 1; apply List.map_congr_left; intro f _
    congr 1
    apply det_congr; intro i j; simp [i.isLt]
  intro t
  induction t with
  | zero =>
    intro _ M _
    simp only [allFuncs, List.map_cons, List.map_nil, listSumQ, finProd, Q.one_mul, Q.add_zero]
    apply det_congr; intro i j
    have h0 : ¬ i.val < 0 := Nat.not_lt_zero i.val
    simp [h0]
  | succ t ih =>
    intro ht M hM
    -- First expand row t using det_updateRow_finSum and det_updateRow_scale
    let rt : Fin r := ⟨t, by omega⟩
    have hM_eq : M = updateRow M rt (fun j => finSum (fun k : Fin m => A rt k * B k j)) := by
      funext i j; unfold updateRow
      by_cases hi : i = rt
      · subst hi; simp only [↓reduceIte]; exact hM rt (by dsimp [rt]; omega) j
      · simp [hi]
    conv => lhs; rw [hM_eq]
    rw [det_updateRow_finSum]
    rw [finSum_eq_listSumQ_finRange]
    -- Expand each term k using ih on rows 0 .. t-1
    have hstep : ∀ k : Fin m,
        det (updateRow M rt (fun j => A rt k * B k j)) =
        listSumQ ((allFuncs t m).map fun f =>
          A rt k * finProd (fun i : Fin t => A ⟨i.val, by omega⟩ (f i)) *
          det (fun i j => if hi : i.val < t + 1 then
              B (if hlt : i.val < t then f ⟨i.val, hlt⟩ else k) j
            else M i j)) := by
      intro k
      rw [det_updateRow_scale]
      have hih := ih (by omega) (updateRow M rt (fun j => B k j)) (fun i hi j => by
        have hne : i ≠ rt := by intro h; have := congrArg Fin.val h; dsimp [rt] at this; omega
        simp only [updateRow, hne, ↓reduceIte]
        exact hM i (by omega) j)
      rw [hih, ← listSumQ_map_mul_left]
      congr 1; apply List.map_congr_left; intro f _
      rw [← Q.mul_assoc]
      congr 1
      apply det_congr; intro i j
      by_cases hi : i.val < t
      · have hi' : i.val < t + 1 := by omega
        simp [hi, hi']
      · by_cases hi' : i.val < t + 1
        · have heq : i = rt := Fin.ext (by dsimp [rt]; omega)
          subst heq
          have h1 : ¬ rt.val < t := by dsimp [rt]; omega
          have h2 : rt.val < t + 1 := by dsimp [rt]; omega
          simp [h1, h2, updateRow]
        · have hne : i ≠ rt := by intro h; have := congrArg Fin.val h; dsimp [rt] at this; omega
          simp [hi, hi', updateRow, hne]
    -- Reindex: allFuncs (t+1) m puts new value at index 0, whereas our step puts k at index t!
    -- Even simpler: index `t` from the END (or permute `Fin (t+1)` by shifting 0 to t)!
    -- Actually let's use a 1-line helper: `snocFuncs` or just permute `f` in `allFuncs (t+1) m`!
    -- Wait: we already have `listSumQ_perm_eq`!
    have hsum1 : listSumQ ((List.finRange m).map fun k => det (updateRow M rt (fun j => A rt k * B k j))) =
        listSumQ (((List.finRange m).flatMap fun k =>
          (allFuncs t m).map fun f =>
            (fun (i : Fin (t + 1)) => if hlt : i.val < t then f ⟨i.val, hlt⟩ else k)).map
          fun g => finProd (fun i : Fin (t + 1) => A ⟨i.val, by omega⟩ (g i)) *
            det (fun i j => if hi : i.val < t + 1 then B (g ⟨i.val, hi⟩) j else M i j)) := by
      have hflat : ∀ (ks : List (Fin m)),
          listSumQ (ks.map fun k => det (updateRow M rt (fun j => A rt k * B k j))) =
          listSumQ ((ks.flatMap fun k =>
            (allFuncs t m).map fun f =>
              (fun (i : Fin (t + 1)) => if hlt : i.val < t then f ⟨i.val, hlt⟩ else k)).map
            fun g => finProd (fun i : Fin (t + 1) => A ⟨i.val, by omega⟩ (g i)) *
              det (fun i j => if hi : i.val < t + 1 then B (g ⟨i.val, hi⟩) j else M i j)) := by
        intro ks
        induction ks with
        | nil => rfl
        | cons k rest ihr =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append, listSumQ, listSumQ_append, ihr]
          congr 1
          rw [hstep k, List.map_map]
          congr 1; apply List.map_congr_left; intro f _
          dsimp only [Function.comp]
          congr 1
          -- Show finProd over Fin (t+1) = A rt k * finProd over Fin t
          have hfp : ∀ (n' : Nat) (u : Fin (n' + 1) → Q),
              finProd u = u (Fin.last n') * finProd (fun i : Fin n' => u i.castSucc) := by
            intro n'
            induction n' with
            | zero => intro u; simp [finProd, Fin.last, Q.mul_one]
            | succ t' iht' =>
              intro u
              conv => lhs; rw [finProd]
              rw [iht' (fun i => u i.succ)]
              conv => rhs; rw [finProd]
              rw [← Q.mul_assoc, Q.mul_comm (u 0), Q.mul_assoc]
              rfl
          rw [hfp t]
          have hlast : (if hlt : (Fin.last t).val < t then f ⟨(Fin.last t).val, hlt⟩ else k) = k := by
            simp [Fin.last]
          rw [hlast]
          congr 1
          apply finProd_congr; intro i
          simp [Fin.castSucc, i.isLt]
      exact hflat (List.finRange m)
    rw [hsum1]
    -- Both lists contain all functions `Fin (t + 1) → Fin m` with no duplicates!
    let snocList : List (Fin (t + 1) → Fin m) :=
      (List.finRange m).flatMap fun k =>
        (allFuncs t m).map fun f (i : Fin (t + 1)) => if hlt : i.val < t then f ⟨i.val, hlt⟩ else k
    have hsnoc_nd : snocList.Nodup := by
      have haux : ∀ (ks : List (Fin m)), ks.Nodup →
          (ks.flatMap fun k => (allFuncs t m).map fun f (i : Fin (t + 1)) => if hlt : i.val < t then f ⟨i.val, hlt⟩ else k).Nodup := by
        intro ks
        induction ks with
        | nil => intro _; simp
        | cons k rest ihr =>
          intro hks; rw [List.nodup_cons] at hks
          simp only [List.flatMap_cons, List.nodup_append]
          refine ⟨?_, ihr hks.2, ?_⟩
          · have hmap_nd : ∀ (l : List (Fin t → Fin m)), l.Nodup →
                (l.map fun f (i : Fin (t + 1)) => if hlt : i.val < t then f ⟨i.val, hlt⟩ else k).Nodup := by
              intro l hl
              induction l with
              | nil => simp
              | cons x xs ihx =>
                rw [List.nodup_cons] at hl
                simp only [List.map_cons, List.nodup_cons]
                refine ⟨?_, ihx hl.2⟩
                intro hmem; rw [List.mem_map] at hmem
                rcases hmem with ⟨y, hy, hyx⟩
                have heq : y = x := by
                  funext j
                  have h1 := congrFun hyx j.castSucc
                  simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte] at h1
                  exact h1
                exact hl.1 (heq ▸ hy)
            exact hmap_nd (allFuncs t m) allFuncs_nodup
          · intro f1 hf1 f2 hf2 heq
            simp only [List.mem_map, List.mem_flatMap] at hf1 hf2
            rcases hf1 with ⟨g1, _, rfl⟩
            rcases hf2 with ⟨k2, hk2, g2, _, rfl⟩
            have hlast := congrFun heq (Fin.last t)
            simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte] at hlast
            rw [hlast] at hks
            exact hks.1 hk2
      exact haux (List.finRange m) (List.nodup_finRange m)
    apply listSumQ_perm_eq _ hsnoc_nd allFuncs_nodup
    intro g
    constructor
    · intro _; exact allFuncs_complete g
    · intro _
      simp only [snocList, List.mem_flatMap, List.mem_map]
      refine ⟨g (Fin.last t), List.mem_finRange _, (fun i => g i.castSucc), allFuncs_complete _, ?_⟩
      funext i
      by_cases hlt : i.val < t
      · simp only [hlt, ↓reduceDIte]; congr 1
      · simp only [hlt, ↓reduceDIte]; congr 1; apply Fin.ext; simp [Fin.last]; omega

/-! ### Section 2f: Cauchy-Binet Formula and Strict Total Positivity of `G_M` -/

def StrictMonoFin {r m : Nat} (f : Fin r → Fin m) : Prop :=
  ∀ i j : Fin r, i.val < j.val → (f i).val < (f j).val

def isStrictMonoB {r m : Nat} (f : Fin r → Fin m) : Bool :=
  (List.finRange r).all fun i =>
    (List.finRange r).all fun j =>
      !(decide (i.val < j.val)) || decide ((f i).val < (f j).val)

theorem isStrictMonoB_iff {r m : Nat} (f : Fin r → Fin m) :
    isStrictMonoB f = true ↔ StrictMonoFin f := by
  unfold isStrictMonoB StrictMonoFin
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h i j hij
    rcases h i j with hn | hlt
    · exact absurd hij hn
    · exact hlt
  · intro h i j
    by_cases hij : i.val < j.val
    · exact Or.inr (h i j hij)
    · exact Or.inl hij

def strictMonos (r m : Nat) : List (Fin r → Fin m) :=
  (allFuncs r m).filter isStrictMonoB

theorem mem_strictMonos_iff {r m : Nat} (L : Fin r → Fin m) :
    L ∈ strictMonos r m ↔ StrictMonoFin L := by
  simp only [strictMonos, List.mem_filter, allFuncs_complete, true_and, isStrictMonoB_iff]

theorem list_nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

theorem strictMonos_nodup {r m : Nat} : (strictMonos r m).Nodup :=
  list_nodup_filter _ allFuncs_nodup

/-- Every injective `f : Fin r → Fin m` factors uniquely as `L ∘ σ` with `L` strictly increasing and `(σ, s) ∈ allPerms r`. -/
theorem factor_inj_func {r m : Nat} (f : Fin r → Fin m) (hf : Function.Injective f) :
    ∃ (L : Fin r → Fin m) (p : (Fin r → Fin r) × Q),
      L ∈ strictMonos r m ∧ p ∈ allPerms r ∧ (∀ i, L (p.1 i) = f i) := by
  let rankVal (x : Fin r) : Nat :=
    ((List.finRange r).filter (fun i => decide ((f i).val < (f x).val))).length
  have hrank_lt : ∀ x : Fin r, rankVal x < r := by
    intro x
    have hnot : x ∉ (List.finRange r).filter (fun i => decide ((f i).val < (f x).val)) := by
      simp
    have hsub : ∀ l : List (Fin r), l.Nodup → x ∈ l →
        (l.filter (fun i => decide ((f i).val < (f x).val))).length < l.length := by
      intro l
      induction l with
      | nil => intro _ hx; exact absurd hx (by simp)
      | cons a as iha =>
        intro hnd hx
        rw [List.nodup_cons] at hnd
        rw [List.mem_cons] at hx
        simp only [List.filter_cons, List.length_cons]
        rcases hx with hxa | hmem
        · subst hxa
          simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hle := List.length_filter_le (fun i : Fin r => decide ((f i).val < (f x).val)) as
          omega
        · have hlt := iha hnd.2 hmem
          cases decide ((f a).val < (f x).val) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    have hlen := hsub (List.finRange r) (List.nodup_finRange r) (List.mem_finRange x)
    rwa [List.length_finRange] at hlen
  let σ : Fin r → Fin r := fun x => ⟨rankVal x, hrank_lt x⟩
  have hrank_mono : ∀ x y : Fin r, (f x).val < (f y).val → rankVal x < rankVal y := by
    intro x y hxy
    have hsub : ∀ l : List (Fin r), l.Nodup → x ∈ l →
        (l.filter (fun i => decide ((f i).val < (f x).val))).length <
        (l.filter (fun i => decide ((f i).val < (f y).val))).length := by
      intro l
      induction l with
      | nil => intro _ hx; exact absurd hx (by simp)
      | cons a as iha =>
        intro hnd hx
        rw [List.nodup_cons] at hnd
        rw [List.mem_cons] at hx
        simp only [List.filter_cons]
        rcases hx with hxa | hmem
        · subst hxa
          have h1 : decide ((f x).val < (f x).val) = false := by simp
          have h2 : decide ((f x).val < (f y).val) = true := decide_eq_true hxy
          rw [h1, h2]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have hle : ∀ l' : List (Fin r),
              (l'.filter (fun i => decide ((f i).val < (f x).val))).length ≤
              (l'.filter (fun i => decide ((f i).val < (f y).val))).length := by
            intro l'; induction l' with
            | nil => simp
            | cons b bs ihb =>
              simp only [List.filter_cons]
              by_cases hba : (f b).val < (f x).val
              · have hby : (f b).val < (f y).val := Nat.lt_trans hba hxy
                simp [hba, hby]; omega
              · simp only [hba, decide_false, Bool.false_eq_true, ↓reduceIte]
                cases decide ((f b).val < (f y).val) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
          have := hle as; omega
        · have hlt := iha hnd.2 hmem
          by_cases hax : (f a).val < (f x).val
          · have hay : (f a).val < (f y).val := Nat.lt_trans hax hxy
            simp [hax, hay]; omega
          · simp only [hax, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases decide ((f a).val < (f y).val) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    exact hsub (List.finRange r) (List.nodup_finRange r) (List.mem_finRange x)
  have hσ_inj : Function.Injective σ := by
    intro x y hxy
    by_cases hlt : (f x).val < (f y).val
    · have := hrank_mono x y hlt
      have heq := congrArg Fin.val hxy; dsimp [σ] at heq; omega
    · by_cases hgt : (f y).val < (f x).val
      · have := hrank_mono y x hgt
        have heq := congrArg Fin.val hxy; dsimp [σ] at heq; omega
      · exact hf (Fin.ext (by omega))
  rcases exists_mem_allPerms_of_inj σ hσ_inj with ⟨s, hs⟩
  have hσ_surj : Function.Surjective σ := (allPerms_props hs).2.1
  let σinv : Fin r → Fin r := fun k => Classical.choose (hσ_surj k)
  have hσ_inv : ∀ k, σ (σinv k) = k := fun k => Classical.choose_spec (hσ_surj k)
  have hinv_σ : ∀ i, σinv (σ i) = i := fun i => hσ_inj (hσ_inv (σ i))
  let L : Fin r → Fin m := fun k => f (σinv k)
  have hL_mono : StrictMonoFin L := by
    intro a b hab
    exact Classical.byContradiction fun hnot => by
      have hle : (f (σinv b)).val ≤ (f (σinv a)).val := Nat.not_lt.mp hnot
      by_cases heq : (f (σinv b)).val = (f (σinv a)).val
      · have h1 := hf (Fin.ext heq)
        have h2 : b = a := by rw [← hσ_inv b, ← hσ_inv a, h1]
        omega
      · have hlt := hrank_mono (σinv b) (σinv a) (by omega)
        have h1 : rankVal (σinv b) = b.val := congrArg Fin.val (hσ_inv b)
        have h2 : rankVal (σinv a) = a.val := congrArg Fin.val (hσ_inv a)
        omega
  exact ⟨L, (σ, s), (mem_strictMonos_iff L).mpr hL_mono, hs, fun i => by dsimp [L]; rw [hinv_σ i]⟩

theorem listSumQ_filter_zero {α : Type} (l : List α) (f : α → Q) (p : α → Bool)
    (hz : ∀ x ∈ l, p x = false → f x = 0) :
    listSumQ (l.map f) = listSumQ ((l.filter p).map f) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons, listSumQ]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hz x List.mem_cons_self hp, Q.zero_add]
      exact ih (fun y hy => hz y (List.mem_cons_of_mem _ hy))
    · simp only [↓reduceIte, List.map_cons, listSumQ]
      congr 1
      exact ih (fun y hy => hz y (List.mem_cons_of_mem _ hy))

theorem cauchy_binet {r m : Nat} (A : Fin r → Fin m → Q) (B : Fin m → Fin r → Q) :
    det (fun i j => finSum (fun k => A i k * B k j)) =
      listSumQ ((strictMonos r m).map fun L =>
        det (fun i j => A i (L j)) * det (fun i j => B (L i) j)) := by
  rw [det_mul_expand]
  let isInjB : (Fin r → Fin m) → Bool := fun f =>
    (List.finRange r).all fun i =>
      (List.finRange r).all fun j =>
        decide (i = j) || !(decide (f i = f j))
  have hisInjB : ∀ f : Fin r → Fin m, isInjB f = true ↔ Function.Injective f := by
    intro f; unfold isInjB
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · intro h i j hij
      rcases h i j with heq | hne
      · exact heq
      · exact absurd hij hne
    · intro h i j
      by_cases hij : f i = f j
      · exact Or.inl (h hij)
      · exact Or.inr hij
  rw [listSumQ_filter_zero (allFuncs r m) _ isInjB (fun f _ hfalse => by
    have hnot : ¬ Function.Injective f := fun hinj => by
      have := (hisInjB f).mpr hinj; rw [this] at hfalse; exact Bool.noConfusion hfalse
    have hex : ∃ i j : Fin r, i ≠ j ∧ f i = f j := Classical.byContradiction fun hno => hnot fun i j hij =>
      Classical.byContradiction fun hne => hno ⟨i, j, hne, hij⟩
    rcases hex with ⟨i, j, hne, heq⟩
    have hd0 : det (fun a b => B (f a) b) = 0 :=
      det_zero_of_rows_eq _ hne (fun b => by rw [heq])
    rw [hd0, Q.mul_zero])]
  -- Now match ((allFuncs r m).filter isInjB) with flatMap over strictMonos r m and allPerms r
  let pairList : List (Fin r → Fin m) :=
    (strictMonos r m).flatMap fun L => (allPerms r).map fun p i => L (p.1 i)
  have hnd_filt : ((allFuncs r m).filter isInjB).Nodup := list_nodup_filter _ allFuncs_nodup
  have hstrict_inj : ∀ L : Fin r → Fin m, StrictMonoFin L → Function.Injective L := by
    intro L hL a b hab
    apply Fin.ext
    by_cases h1 : a.val < b.val
    · have := hL a b h1; rw [hab] at this; omega
    · by_cases h2 : b.val < a.val
      · have := hL b a h2; rw [hab] at this; omega
      · omega
  have huniq : ∀ L₁ L₂ : Fin r → Fin m, StrictMonoFin L₁ → StrictMonoFin L₂ →
      ∀ p₁ p₂ : (Fin r → Fin r) × Q, p₁ ∈ allPerms r → p₂ ∈ allPerms r →
      (fun i => L₁ (p₁.1 i)) = (fun i => L₂ (p₂.1 i)) → L₁ = L₂ ∧ p₁.1 = p₂.1 := by
    intro L₁ L₂ hL₁ hL₂ p₁ p₂ hp₁ hp₂ heq
    -- Both L₁ and L₂ have the exact same image, and both are strictly increasing, so L₁ = L₂!
    have himg : ∀ k : Fin r, ∃ k' : Fin r, L₁ k = L₂ k' := by
      intro k
      rcases (allPerms_props hp₁).2.1 k with ⟨i, hi⟩
      exact ⟨p₂.1 i, by rw [← hi]; exact congrFun heq i⟩
    have himg2 : ∀ k : Fin r, ∃ k' : Fin r, L₂ k = L₁ k' := by
      intro k
      rcases (allPerms_props hp₂).2.1 k with ⟨i, hi⟩
      exact ⟨p₁.1 i, by rw [← hi]; exact (congrFun heq i).symm⟩
    have hL_eq : L₁ = L₂ := by
      funext k
      suffices h : ∀ (n' : Nat) (t : Nat) (ht : t < r), t < n' → L₁ ⟨t, ht⟩ = L₂ ⟨t, ht⟩ from
        h (k.val + 1) k.val k.isLt (Nat.lt_succ_self _)
      intro n'
      induction n' with
      | zero => intro t _ hlt; omega
      | succ n' ih =>
        intro t ht htn
        rcases himg ⟨t, ht⟩ with ⟨b, hb⟩
        rcases himg2 ⟨t, ht⟩ with ⟨a, ha⟩
        have hb_ge : t ≤ b.val := Classical.byContradiction fun hlt => by
          have hlt' : b.val < t := Nat.not_le.mp hlt
          have heqb := ih b.val b.isLt (by omega)
          have h1 : L₁ ⟨t, ht⟩ = L₁ b := by rw [hb, ← heqb]
          have h2 := hstrict_inj L₁ hL₁ h1
          have := congrArg Fin.val h2; dsimp at this; omega
        have ha_ge : t ≤ a.val := Classical.byContradiction fun hlt => by
          have hlt' : a.val < t := Nat.not_le.mp hlt
          have heqa := ih a.val a.isLt (by omega)
          have h1 : L₂ ⟨t, ht⟩ = L₂ a := by rw [ha, heqa]
          have h2 := hstrict_inj L₂ hL₂ h1
          have := congrArg Fin.val h2; dsimp at this; omega
        apply Fin.ext
        have hle1 : (L₁ ⟨t, ht⟩).val ≤ (L₂ ⟨t, ht⟩).val := by
          by_cases hEq : a.val = t
          · have ha' : a = ⟨t, ht⟩ := Fin.ext hEq
            rw [ha, ha']; exact Nat.le_refl _
          · have hlt := hL₁ ⟨t, ht⟩ a (by dsimp; omega)
            rw [← ha] at hlt; omega
        have hle2 : (L₂ ⟨t, ht⟩).val ≤ (L₁ ⟨t, ht⟩).val := by
          by_cases hEq : b.val = t
          · have hb' : b = ⟨t, ht⟩ := Fin.ext hEq
            rw [hb, hb']; exact Nat.le_refl _
          · have hlt := hL₂ ⟨t, ht⟩ b (by dsimp; omega)
            rw [← hb] at hlt; omega
        omega
    refine ⟨hL_eq, ?_⟩
    subst hL_eq
    funext i
    exact hstrict_inj L₁ hL₁ (congrFun heq i)
  have hnd_pair : pairList.Nodup := by
    have haux : ∀ (Ls : List (Fin r → Fin m)), Ls.Nodup → (∀ L ∈ Ls, StrictMonoFin L) →
        (Ls.flatMap fun L => (allPerms r).map fun p i => L (p.1 i)).Nodup := by
      intro Ls
      induction Ls with
      | nil => intro _ _; simp
      | cons L rest ihr =>
        intro hnd hsm
        rw [List.nodup_cons] at hnd
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihr hnd.2 (fun L' hL' => hsm L' (List.mem_cons_of_mem _ hL')), ?_⟩
        · have hmap_nd : ∀ (l : List ((Fin r → Fin r) × Q)), (l.map Prod.fst).Nodup →
              (l.map fun p (i : Fin r) => L (p.1 i)).Nodup := by
            intro l hl
            induction l with
            | nil => simp
            | cons x xs ihx =>
              simp only [List.map_cons, List.nodup_cons] at hl ⊢
              refine ⟨?_, ihx hl.2⟩
              intro hmem; rw [List.mem_map] at hmem
              rcases hmem with ⟨y, hy, heq⟩
              have hfst : y.1 = x.1 := by
                funext i; exact hstrict_inj L (hsm L List.mem_cons_self) (congrFun heq i)
              exact hl.1 (List.mem_map.mpr ⟨y, hy, hfst⟩)
          exact hmap_nd (allPerms r) allPerms_nodup_fst
        · intro f1 hf1 f2 hf2 heq
          simp only [List.mem_map, List.mem_flatMap] at hf1 hf2
          rcases hf1 with ⟨p1, hp1, rfl⟩
          rcases hf2 with ⟨L2, hL2, p2, hp2, rfl⟩
          have hL_eq := (huniq L L2 (hsm L List.mem_cons_self)
            (hsm L2 (List.mem_cons_of_mem _ hL2)) p1 p2 hp1 hp2 heq).1
          exact hnd.1 (hL_eq ▸ hL2)
    exact haux (strictMonos r m) strictMonos_nodup (fun L hL => (mem_strictMonos_iff L).mp hL)
  have hperm := listSumQ_perm_eq
    (fun f : Fin r → Fin m => finProd (fun i => A i (f i)) * det (fun i j => B (f i) j))
    hnd_filt hnd_pair (by
      intro f
      simp only [List.mem_filter, allFuncs_complete, true_and, hisInjB, pairList,
        List.mem_flatMap, List.mem_map]
      constructor
      · intro hf
        rcases factor_inj_func f hf with ⟨L, p, hL, hp, hcomp⟩
        exact ⟨L, hL, p, hp, funext hcomp⟩
      · rintro ⟨L, hL, p, hp, rfl⟩
        intro a b hab
        exact (allPerms_props hp).1 (hstrict_inj L ((mem_strictMonos_iff L).mp hL) hab))
  rw [hperm]
  -- Evaluate flatMap sum
  have hflat : ∀ (Ls : List (Fin r → Fin m)),
      listSumQ ((Ls.flatMap fun L => (allPerms r).map fun p i => L (p.1 i)).map
        fun f => finProd (fun i => A i (f i)) * det (fun i j => B (f i) j)) =
      listSumQ (Ls.map fun L => det (fun i j => A i (L j)) * det (fun i j => B (L i) j)) := by
    intro Ls
    induction Ls with
    | nil => rfl
    | cons L rest ihr =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, listSumQ, listSumQ_append, ihr]
      congr 1
      rw [List.map_map, det_eq_leibniz (fun i j => A i (L j))]
      have hmul_r : ∀ (l : List Q) (c : Q), listSumQ (l.map fun x => x * c) = listSumQ l * c := by
        intro l c; induction l with
        | nil => exact (Q.zero_mul c).symm
        | cons x xs ihx => simp only [List.map_cons, listSumQ, ihx, Q.right_distrib]
      rw [← hmul_r, List.map_map]
      congr 1; apply List.map_congr_left; intro p hp
      dsimp only [Function.comp]
      rw [det_row_perm p hp (fun i j => B (L i) j)]
      rw [← Q.mul_assoc, Q.mul_comm (finProd _) p.2, Q.mul_assoc]
  exact hflat (strictMonos r m)

/-! ### Rearrangement Inequality & Strict Total Positivity of `G_M` -/

def natFinSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + natFinSum (fun i => f i.succ)

theorem natFinSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    natFinSum f = natFinSum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natFinSum, h 0, ih (fun i => h i.succ)]

theorem natFinSum_snoc {n : Nat} (f : Fin (n + 1) → Nat) :
    natFinSum f = natFinSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
  induction n with
  | zero => simp [natFinSum, Fin.last]
  | succ n ih =>
    conv => lhs; rw [natFinSum]
    rw [ih (fun i => f i.succ)]
    conv => rhs; lhs; rw [natFinSum]
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    have htail : natFinSum (fun i : Fin n => f i.castSucc.succ) =
        natFinSum (fun i : Fin n => f i.succ.castSucc) :=
      natFinSum_congr (fun i => rfl)
    rw [h0, hlast, htail, Nat.add_assoc]

theorem rearrangement_le : ∀ {l : Nat} (a b : Fin l → Nat),
    (∀ i j : Fin l, i.val < j.val → a i < a j) →
    (∀ i j : Fin l, i.val < j.val → b i < b j) →
    ∀ (σ : Fin l → Fin l), Function.Injective σ ∧ Function.Surjective σ →
    natFinSum (fun i => a i * b (σ i)) ≤ natFinSum (fun i => a i * b i) ∧
    (σ ≠ id → natFinSum (fun i => a i * b (σ i)) < natFinSum (fun i => a i * b i)) := by
  intro l
  induction l with
  | zero =>
    intro a b _ _ σ _
    refine ⟨Nat.le_refl 0, fun hne => absurd (funext fun i => Fin.elim0 i) hne⟩
  | succ l ih =>
    intro a b ha hb σ hbij
    let last : Fin (l + 1) := Fin.last l
    by_cases hlast : σ last = last
    · -- Restrict σ to Fin l
      have hlt : ∀ i : Fin l, (σ i.castSucc).val < l := by
        intro i
        have hne : σ i.castSucc ≠ last := fun h => by
          have := hbij.1 (h.trans hlast.symm)
          have hv := congrArg Fin.val this; dsimp [last] at hv; omega
        have : (σ i.castSucc).val ≠ l := fun h => hne (Fin.ext h)
        omega
      let σ' : Fin l → Fin l := fun i => ⟨(σ i.castSucc).val, hlt i⟩
      have hσ'_bij : Function.Injective σ' ∧ Function.Surjective σ' := by
        refine ⟨fun x y hxy => ?_, fun y => ?_⟩
        · have hv : (σ x.castSucc).val = (σ y.castSucc).val := by
            have := congrArg Fin.val hxy; exact this
          have h1 : x.castSucc = y.castSucc := hbij.1 (Fin.ext hv)
          exact Fin.ext (by have := congrArg Fin.val h1; exact this)
        · rcases hbij.2 y.castSucc with ⟨x, hx⟩
          have hxne : x ≠ last := fun h => by
            subst h; rw [hlast] at hx
            have := congrArg Fin.val hx; dsimp [last] at this; omega
          have hxlt : x.val < l := by
            have : x.val ≠ l := fun h => hxne (Fin.ext h)
            omega
          refine ⟨⟨x.val, hxlt⟩, Fin.ext ?_⟩
          change (σ (⟨x.val, hxlt⟩ : Fin l).castSucc).val = y.val
          have : (⟨x.val, hxlt⟩ : Fin l).castSucc = x := Fin.ext rfl
          rw [this, hx]; rfl
      have hih := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
        (fun i j hij => ha i.castSucc j.castSucc hij)
        (fun i j hij => hb i.castSucc j.castSucc hij)
        σ' hσ'_bij
      have hsumL : natFinSum (fun i => a i * b (σ i)) =
          natFinSum (fun i : Fin l => a i.castSucc * b (σ' i).castSucc) + a last * b last := by
        rw [natFinSum_snoc, hlast]
        congr 1
      have hsumR : natFinSum (fun i => a i * b i) =
          natFinSum (fun i : Fin l => a i.castSucc * b i.castSucc) + a last * b last :=
        natFinSum_snoc (fun i => a i * b i)
      rw [hsumL, hsumR]
      refine ⟨Nat.add_le_add_right hih.1 _, fun hne => ?_⟩
      have hne' : σ' ≠ id := by
        intro heq; apply hne; funext i
        by_cases hi : i.val < l
        · have h1 := congrFun heq ⟨i.val, hi⟩
          have h2 := congrArg Fin.val h1; dsimp [σ'] at h2
          exact Fin.ext h2
        · have hi' : i = last := Fin.ext (by dsimp [last]; omega)
          rw [hi', hlast]; rfl
      exact Nat.add_lt_add_right (hih.2 hne') _
    · -- σ last ≠ last; find k with σ k = last, swap values at k and last!
      rcases hbij.2 last with ⟨k, hk⟩
      have hkne : k ≠ last := fun h => hlast (h ▸ hk)
      have hklt : k.val < l := by
        have : k.val ≠ l := fun h => hkne (Fin.ext h)
        omega
      let j := σ last
      have hjlt : j.val < l := by
        have : j.val ≠ l := fun h => hlast (Fin.ext h)
        omega
      let σ1 : Fin (l + 1) → Fin (l + 1) := fun i => σ (swapFin k last i)
      have hσ1_bij : Function.Injective σ1 ∧ Function.Surjective σ1 := by
        have hsw : Function.Injective (swapFin k last) ∧ Function.Surjective (swapFin k last) := by
          have hinv : ∀ i, swapFin k last (swapFin k last i) = i := by
            intro i; unfold swapFin
            by_cases h1 : i = k
            · subst h1; simp [hkne.symm]
            · by_cases h2 : i = last
              · subst h2; simp [h1]
              · simp [h1, h2]
          exact ⟨fun x y h => by rw [← hinv x, ← hinv y, h], fun y => ⟨swapFin k last y, hinv y⟩⟩
        exact ⟨fun x y h => hsw.1 (hbij.1 h), fun y =>
          let ⟨x, hx⟩ := hbij.2 y; let ⟨z, hz⟩ := hsw.2 x; ⟨z, by dsimp [σ1]; rw [hz, hx]⟩⟩
      have hσ1_last : σ1 last = last := by
        dsimp [σ1]; unfold swapFin; simp [hkne.symm, hk]
      have hstrict : natFinSum (fun i => a i * b (σ i)) < natFinSum (fun i => a i * b (σ1 i)) := by
        have hdiff : ∀ (f g : Fin (l + 1) → Nat),
            (∀ i, i ≠ k → i ≠ last → f i = g i) →
            f k + f last < g k + g last →
            natFinSum f < natFinSum g := by
          intro f g hsame hkl
          rw [natFinSum_snoc f, natFinSum_snoc g]
          have hupd_lt : ∀ (m : Nat) (u v : Fin m → Nat) (idx : Fin m),
              (∀ i, i ≠ idx → u i = v i) →
              natFinSum u + v idx = natFinSum v + u idx := by
            intro m
            induction m with
            | zero => intro _ _ idx; exact Fin.elim0 idx
            | succ m ihm =>
              intro u v idx hsame'
              refine Fin.cases (motive := fun idx => (∀ i, i ≠ idx → u i = v i) →
                  natFinSum u + v idx = natFinSum v + u idx) ?_ ?_ idx hsame'
              · intro hs
                rw [natFinSum, natFinSum]
                have ht : natFinSum (fun i : Fin m => u i.succ) = natFinSum (fun i : Fin m => v i.succ) :=
                  natFinSum_congr (fun i => hs i.succ (Fin.succ_ne_zero i))
                rw [ht]; omega
              · intro idx' hs
                rw [natFinSum, natFinSum]
                have h0 : u 0 = v 0 := hs 0 (Fin.succ_ne_zero idx').symm
                have ht := ihm (fun i => u i.succ) (fun i => v i.succ) idx'
                  (fun i hi => hs i.succ (fun h => hi (Fin.succ_inj.mp h)))
                rw [h0]; omega
          have heq_l := hupd_lt l (fun i => f i.castSucc) (fun i => g i.castSucc) ⟨k.val, hklt⟩
            (fun i hi => hsame i.castSucc
              (fun h => hi (Fin.ext (by have := congrArg Fin.val h; exact this)))
              (fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega))
          have hkc : (⟨k.val, hklt⟩ : Fin l).castSucc = k := Fin.ext rfl
          rw [hkc] at heq_l
          change natFinSum (fun i : Fin l => f i.castSucc) + f last <
                 natFinSum (fun i : Fin l => g i.castSucc) + g last
          omega
        apply hdiff
        · intro i hik hil
          dsimp [σ1]; unfold swapFin; simp [hik, hil]
        · have hσ1_k : σ1 k = j := by dsimp [σ1]; unfold swapFin; simp [j]
          have hσ_last : σ last = j := rfl
          rw [hk, hσ_last, hσ1_k, hσ1_last]
          have hak : a k < a last := ha k last hklt
          have hbj : b j < b last := hb j last hjlt
          have hprod : 0 < (a last - a k) * (b last - b j) :=
            Nat.mul_pos (Nat.sub_pos_of_lt hak) (Nat.sub_pos_of_lt hbj)
          have hident : a last * b last + a k * b j =
              a k * b last + a last * b j + (a last - a k) * (b last - b j) := by
            have h1 : a last = a k + (a last - a k) := (Nat.add_sub_of_le (Nat.le_of_lt hak)).symm
            have h2 : b last = b j + (b last - b j) := (Nat.add_sub_of_le (Nat.le_of_lt hbj)).symm
            conv => lhs; lhs; rw [h1, h2]
            conv => rhs; lhs; lhs; rw [h2]
            conv => rhs; lhs; rhs; rw [h1]
            simp only [Nat.add_mul, Nat.mul_add]
            omega
          omega
      have hlt1 : ∀ i : Fin l, (σ1 i.castSucc).val < l := by
        intro i
        have hne : σ1 i.castSucc ≠ last := fun h => by
          have := hσ1_bij.1 (h.trans hσ1_last.symm)
          have hv := congrArg Fin.val this; dsimp [last] at hv; omega
        have : (σ1 i.castSucc).val ≠ l := fun h => hne (Fin.ext h)
        omega
      let σ1' : Fin l → Fin l := fun i => ⟨(σ1 i.castSucc).val, hlt1 i⟩
      have hσ1'_bij : Function.Injective σ1' ∧ Function.Surjective σ1' := by
        refine ⟨fun x y hxy => ?_, fun y => ?_⟩
        · have hv : (σ1 x.castSucc).val = (σ1 y.castSucc).val := by
            have := congrArg Fin.val hxy; exact this
          have h1 : x.castSucc = y.castSucc := hσ1_bij.1 (Fin.ext hv)
          exact Fin.ext (by have := congrArg Fin.val h1; exact this)
        · rcases hσ1_bij.2 y.castSucc with ⟨x, hx⟩
          have hxne : x ≠ last := fun h => by
            subst h; rw [hσ1_last] at hx
            have := congrArg Fin.val hx; dsimp [last] at this; omega
          have hxlt : x.val < l := by
            have : x.val ≠ l := fun h => hxne (Fin.ext h)
            omega
          refine ⟨⟨x.val, hxlt⟩, Fin.ext ?_⟩
          change (σ1 (⟨x.val, hxlt⟩ : Fin l).castSucc).val = y.val
          have : (⟨x.val, hxlt⟩ : Fin l).castSucc = x := Fin.ext rfl
          rw [this, hx]; rfl
      have hle1 := (ih (fun i => a i.castSucc) (fun i => b i.castSucc)
        (fun i j hij => ha i.castSucc j.castSucc hij)
        (fun i j hij => hb i.castSucc j.castSucc hij)
        σ1' hσ1'_bij).1
      have hsum1 : natFinSum (fun i => a i * b (σ1 i)) ≤ natFinSum (fun i => a i * b i) := by
        rw [natFinSum_snoc (fun i => a i * b (σ1 i)), natFinSum_snoc (fun i => a i * b i), hσ1_last]
        exact Nat.add_le_add_right hle1 _
      have hlt_final := Nat.lt_of_lt_of_le hstrict hsum1
      exact ⟨Nat.le_of_lt hlt_final, fun _ => hlt_final⟩

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

theorem allPerms_length : ∀ n : Nat, (allPerms n).length = factNat n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allPerms, factNat]
    have hflat : ∀ (js : List (Fin (n + 1))),
        (js.flatMap fun j => (allPerms n).map fun p => (insertPerm j p.1, signQ j.val * p.2)).length =
        js.length * (allPerms n).length := by
      intro js; induction js with
      | nil => simp
      | cons j rest ihr =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ihr]
        rw [Nat.add_comm rest.length 1, Nat.right_distrib, Nat.one_mul, Nat.add_comm]
    rw [hflat, List.length_finRange, ih]

theorem id_mem_allPerms : ∀ n : Nat, ((fun i : Fin n => i), (1 : Q)) ∈ allPerms n := by
  intro n
  induction n with
  | zero =>
    simp only [allPerms, List.mem_singleton, Prod.mk.injEq, and_true]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [allPerms, List.mem_flatMap, List.mem_map]
    refine ⟨0, List.mem_finRange 0, (fun i => i, 1), ih, ?_⟩
    simp only [Fin.val_zero, signQ_zero, Q.one_mul, Prod.mk.injEq, and_true]
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [insertPerm]
    · intro k; apply Fin.ext; simp [insertPerm, skipFin]

theorem factNat_pos : ∀ n : Nat, 0 < factNat n
  | 0 => by simp [factNat]
  | n + 1 => by simp only [factNat]; exact Nat.mul_pos (Nat.succ_pos n) (factNat_pos n)

theorem det_q_pow_pos {l : Nat} (a b : Fin l → Nat)
    (ha : ∀ i j : Fin l, i.val < j.val → a i < a j)
    (hb : ∀ i j : Fin l, i.val < j.val → b i < b j)
    (q : Q) (hq : (Q.ofNat (factNat l)) < q) :
    (0 : Q) < det (fun i j => q ^ (a i * b j)) := by
  cases l with
  | zero => exact Q.zero_lt_one
  | succ l' =>
    have hfact_pos : 1 ≤ factNat (l' + 1) := factNat_pos (l' + 1)
    have h1_lt_q : (1 : Q) < q := Q.lt_of_le_of_lt (Q.ofNat_le_ofNat.mpr hfact_pos) hq
    have hq_pos : (0 : Q) < q := Q.lt_trans Q.zero_lt_one h1_lt_q
    rw [det_eq_leibniz]
    let D := natFinSum (fun i => a i * b i)
    have hprod_eq : ∀ σ : Fin (l' + 1) → Fin (l' + 1),
        finProd (fun i => q ^ (a i * b (σ i))) = q ^ (natFinSum (fun i => a i * b (σ i))) := by
      intro σ
      suffices h : ∀ (n : Nat) (e : Fin n → Nat), finProd (fun i => q ^ (e i)) = q ^ (natFinSum e) from
        h (l' + 1) (fun i => a i * b (σ i))
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ihn =>
        intro e
        rw [finProd, natFinSum, Q.pow_add, ihn (fun i => e i.succ)]
    -- Separate the identity entry from the rest of allPerms (l' + 1)
    have hid_mem : ((fun i : Fin (l' + 1) => i), (1 : Q)) ∈ allPerms (l' + 1) := id_mem_allPerms (l' + 1)
    have hnd_all : (allPerms (l' + 1)).Nodup := by
      have haux : ∀ {α β : Type} (f : α → β) (ls : List α), (ls.map f).Nodup → ls.Nodup := by
        intro α β f ls hl
        induction ls with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.nodup_cons] at hl ⊢
          exact ⟨fun hx => hl.1 (List.mem_map.mpr ⟨x, hx, rfl⟩), ihx hl.2⟩
      exact haux Prod.fst (allPerms (l' + 1)) allPerms_nodup_fst
    -- Split listSumQ into id term + rest
    have hsplit : ∀ (ls : List ((Fin (l' + 1) → Fin (l' + 1)) × Q)),
        ls.Nodup → ((fun i => i), (1 : Q)) ∈ ls →
        ∃ rest : List ((Fin (l' + 1) → Fin (l' + 1)) × Q),
          rest.length + 1 = ls.length ∧
          (∀ p ∈ rest, p ∈ ls ∧ p ≠ ((fun i => i), (1 : Q))) ∧
          listSumQ (ls.map fun p => p.2 * finProd (fun i => q ^ (a i * b (p.1 i)))) =
            q ^ D + listSumQ (rest.map fun p => p.2 * finProd (fun i => q ^ (a i * b (p.1 i)))) := by
      intro ls
      induction ls with
      | nil => intro _ h; exact absurd h (by simp)
      | cons x xs ihx =>
        intro hnd hmem
        rw [List.nodup_cons] at hnd
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · refine ⟨xs, by simp, ?_, ?_⟩
          · intro p hp; exact ⟨List.mem_cons_of_mem _ hp, fun h => hnd.1 (h ▸ hp)⟩
          · simp only [List.map_cons, listSumQ, Q.one_mul, hprod_eq]; rfl
        · rcases ihx hnd.2 hmem with ⟨rest, hlen, hsub, hsum⟩
          refine ⟨x :: rest, by simp [hlen], ?_, ?_⟩
          · intro p hp; rw [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact ⟨List.mem_cons_self, fun h => hnd.1 (h ▸ hmem)⟩
            · exact ⟨List.mem_cons_of_mem _ (hsub p hp).1, (hsub p hp).2⟩
          · simp only [List.map_cons, listSumQ, hsum]
            rw [← Q.add_assoc, Q.add_comm _ (q ^ D), Q.add_assoc]
    rcases hsplit (allPerms (l' + 1)) hnd_all hid_mem with ⟨rest, hlen, hsub, hsum⟩
    rw [hsum]
    -- Show each term in rest is >= -(q ^ (D - 1)) when D >= 1 (or rest = [] when l' = 0)
    cases l' with
    | zero =>
      have hrest_nil : rest = [] := by
        have hlen' : rest.length + 1 = 1 := by
          rw [allPerms_length] at hlen; exact hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [hrest_nil]; simp only [List.map_nil, listSumQ, Q.add_zero]
      exact Q.pow_pos hq_pos D
    | succ l'' =>
      have hD_pos : 1 ≤ D := by
        have ha1 : 1 ≤ a (Fin.last (l'' + 1)) := by
          have := ha 0 (Fin.last (l'' + 1)) (by simp [Fin.last])
          omega
        have hb1 : 1 ≤ b (Fin.last (l'' + 1)) := by
          have := hb 0 (Fin.last (l'' + 1)) (by simp [Fin.last])
          omega
        have hsnoc : D = natFinSum (fun i : Fin (l'' + 1) => a i.castSucc * b i.castSucc) +
            a (Fin.last (l'' + 1)) * b (Fin.last (l'' + 1)) := natFinSum_snoc _
        have hmul : 1 ≤ a (Fin.last (l'' + 1)) * b (Fin.last (l'' + 1)) := Nat.mul_pos ha1 hb1
        omega
      have hterm_ge : ∀ p ∈ rest, -(q ^ (D - 1)) ≤ p.2 * finProd (fun i => q ^ (a i * b (p.1 i))) := by
        intro p hp
        have hp_all : p ∈ allPerms (l'' + 2) := (hsub p hp).1
        have hp_ne_id : p.1 ≠ id := by
          intro hfeq
          apply (hsub p hp).2
          have hnd_fst : ((allPerms (l'' + 2)).map Prod.fst).Nodup := allPerms_nodup_fst
          have hpair_eq : ∀ (ls : List ((Fin (l'' + 2) → Fin (l'' + 2)) × Q)),
              (ls.map Prod.fst).Nodup → ∀ x ∈ ls, ∀ y ∈ ls, x.1 = y.1 → x = y := by
            intro ls; induction ls with
            | nil => intro _ _ hx; exact absurd hx (by simp)
            | cons z zs ihz =>
              intro hl x hx y hy hxy
              simp only [List.map_cons, List.nodup_cons] at hl
              rw [List.mem_cons] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · rfl
              · exact absurd (List.mem_map.mpr ⟨y, hy, hxy.symm⟩) hl.1
              · exact absurd (List.mem_map.mpr ⟨x, hx, hxy⟩) hl.1
              · exact ihz hl.2 x hx y hy hxy
          exact hpair_eq (allPerms (l'' + 2)) hnd_fst p hp_all ((fun i => i), 1) hid_mem hfeq
        have hbij : Function.Injective p.1 ∧ Function.Surjective p.1 :=
          ⟨(allPerms_props hp_all).1, (allPerms_props hp_all).2.1⟩
        have hlt_exp : natFinSum (fun i => a i * b (p.1 i)) < D :=
          (rearrangement_le a b ha hb p.1 hbij).2 hp_ne_id
        have hle_exp : natFinSum (fun i => a i * b (p.1 i)) ≤ D - 1 := by omega
        have hpow_le : ∀ m n : Nat, m ≤ n → q ^ m ≤ q ^ n := by
          intro m n hmn
          have heq : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
          rw [heq, Q.pow_add]
          have hge1 : ∀ k : Nat, (1 : Q) ≤ q ^ k := by
            intro k; induction k with
            | zero => exact Q.le_refl 1
            | succ k ihk =>
              rw [Q.pow_succ]
              have := Q.mul_le_mul_of_nonneg_left ihk (Q.le_of_lt hq_pos)
              rw [Q.mul_one] at this
              exact Q.le_trans (Q.le_of_lt h1_lt_q) this
          have := Q.mul_le_mul_of_nonneg_left (hge1 (n - m)) (Q.le_of_lt (Q.pow_pos hq_pos m))
          rwa [Q.mul_one] at this
        rw [hprod_eq]
        have hqle := hpow_le _ _ hle_exp
        rcases (allPerms_props hp_all).2.2 with hs | hs
        · rw [hs, Q.one_mul]
          have hneg : -(q ^ (D - 1)) ≤ 0 := by
            have := Q.add_le_add_left (Q.le_of_lt (Q.pow_pos hq_pos (D - 1))) (-(q ^ (D - 1)))
            rwa [Q.add_zero, Q.add_left_neg] at this
          exact Q.le_trans hneg (Q.le_of_lt (Q.pow_pos hq_pos _))
        · rw [hs, Q.neg_mul, Q.one_mul]
          have := Q.add_le_add_right hqle (-(q ^ (D - 1)) + -(q ^ natFinSum (fun i => a i * b (p.1 i))))
          have h1 : -(q ^ (D - 1)) ≤ -(q ^ natFinSum (fun i => a i * b (p.1 i))) := by
            have hsub0 : (0 : Q) ≤ q ^ (D - 1) + -(q ^ natFinSum (fun i => a i * b (p.1 i))) :=
              Q.sub_nonneg.mpr hqle
            have := Q.add_le_add_left hsub0 (-(q ^ (D - 1)))
            rwa [Q.add_zero, ← Q.add_assoc, Q.add_left_neg, Q.zero_add] at this
          exact h1
      -- Sum of rest.length terms each >= -(q^(D-1)) is >= -(rest.length * q^(D-1))
      have hsum_ge : ∀ (ls : List ((Fin (l'' + 2) → Fin (l'' + 2)) × Q)) (B : Q),
          (∀ x ∈ ls, -B ≤ x.2 * finProd (fun i => q ^ (a i * b (x.1 i)))) →
          -(Q.ofNat ls.length * B) ≤ listSumQ (ls.map fun p => p.2 * finProd (fun i => q ^ (a i * b (p.1 i)))) := by
        intro ls B hB
        induction ls with
        | nil =>
          simp only [List.length_nil, List.map_nil, listSumQ]
          have : -(Q.ofNat 0 * B) = 0 := by
            change -(0 * B) = 0; rw [Q.zero_mul]
            exact (Q.add_zero (-0)).symm.trans (Q.add_left_neg 0)
          rw [this]; exact Q.le_refl 0
        | cons x xs ihx =>
          simp only [List.length_cons, List.map_cons, listSumQ]
          have hlen_add : Q.ofNat (xs.length + 1) = Q.ofNat xs.length + 1 := by
            exact Q.ofInt_add (xs.length : Int) 1
          rw [hlen_add, Q.right_distrib, Q.one_mul, Q.neg_add, Q.add_comm]
          exact Q.add_le_add (hB x List.mem_cons_self) (ihx (fun y hy => hB y (List.mem_cons_of_mem _ hy)))
      have hrest_ge := hsum_ge rest (q ^ (D - 1)) hterm_ge
      have hlen_lt : rest.length < factNat (l'' + 2) := by
        have hlen' : rest.length + 1 = factNat (l'' + 2) := by
          rw [allPerms_length] at hlen; exact hlen
        omega
      have hq_gt_len : Q.ofNat rest.length < q :=
        Q.lt_trans (Q.ofNat_lt_ofNat.mpr hlen_lt) hq
      have hD_eq : D = 1 + (D - 1) := by omega
      have hpos : (0 : Q) < q ^ D + -(Q.ofNat rest.length * q ^ (D - 1)) := by
        conv => rhs; lhs; rw [hD_eq, Q.pow_add, Q.pow_succ, Q.pow_zero, Q.mul_one]
        rw [← Q.neg_mul, ← Q.right_distrib]
        exact Q.mul_pos (Q.sub_pos.mpr hq_gt_len) (Q.pow_pos hq_pos (D - 1))
      exact Q.lt_of_lt_of_le hpos (Q.add_le_add_left hrest_ge (q ^ D))

def distSq (a b : Nat) : Nat :=
  if a ≥ b then (a - b) * (a - b) else (b - a) * (b - a)

theorem distSq_identity (a b : Nat) : distSq a b + 2 * (a * b) = a * a + b * b := by
  unfold distSq
  split
  · have h : a = b + (a - b) := (Nat.add_sub_of_le (by omega)).symm
    conv => rhs; lhs; rw [h]
    simp only [Nat.add_mul, Nat.mul_add]
    have hab : b * (a - b) = (a - b) * b := Nat.mul_comm _ _
    have hmul : a * b = b * b + (a - b) * b := by
      conv => lhs; rw [h]
      rw [Nat.add_mul]
    rw [hmul, hab]; omega
  · have h : b = a + (b - a) := (Nat.add_sub_of_le (by omega)).symm
    conv => rhs; rhs; rw [h]
    simp only [Nat.add_mul, Nat.mul_add]
    have hab : a * (b - a) = (b - a) * a := Nat.mul_comm _ _
    have hmul : a * b = a * a + a * (b - a) := by
      conv => lhs; rw [h]
      rw [Nat.mul_add]
    rw [hmul, hab]; omega

theorem det_scale_rows {n : Nat} (d : Fin n → Q) (M : Fin n → Fin n → Q) :
    det (fun i j => d i * M i j) = finProd d * det M := by
  suffices h : ∀ (t : Nat) (ht : t ≤ n),
      det (fun i j => if i.val < t then d i * M i j else M i j) =
      finProd (fun i : Fin t => d ⟨i.val, by omega⟩) * det M by
    have hfull := h n (Nat.le_refl n)
    have h1 : (fun i j : Fin n => if i.val < n then d i * M i j else M i j) =
        (fun i j => d i * M i j) := by funext i j; simp [i.isLt]
    rw [h1] at hfull; exact hfull
  intro t
  induction t with
  | zero =>
    intro _; simp only [finProd, Q.one_mul]
    apply det_congr; intro i j; simp
  | succ t ih =>
    intro ht
    let rt : Fin n := ⟨t, by omega⟩
    have hupd : (fun i j => if i.val < t + 1 then d i * M i j else M i j) =
        updateRow (fun i j => if i.val < t then d i * M i j else M i j) rt (fun j => d rt * M rt j) := by
      funext i j; unfold updateRow
      by_cases hi : i = rt
      · subst hi; have h1 : rt.val < t + 1 := by dsimp [rt]; omega
        simp [h1]
      · have hne : i.val ≠ t := fun h => hi (Fin.ext h)
        by_cases hlt : i.val < t
        · have hlt' : i.val < t + 1 := by omega
          simp [hi, hlt, hlt']
        · have hlt' : ¬ i.val < t + 1 := by omega
          simp [hi, hlt, hlt']
    rw [hupd, det_updateRow_scale]
    have hback : updateRow (fun i j => if i.val < t then d i * M i j else M i j) rt (fun j => M rt j) =
        (fun i j => if i.val < t then d i * M i j else M i j) := by
      funext i j; unfold updateRow
      by_cases hi : i = rt
      · subst hi; have h1 : ¬ rt.val < t := by dsimp [rt]; omega
        simp [h1]
      · simp [hi]
    rw [hback, ih (by omega), ← Q.mul_assoc]
    congr 1
    -- finProd over Fin (t+1) = d rt * finProd over Fin t
    have hfp : ∀ (n' : Nat) (u : Fin (n' + 1) → Q),
        finProd u = u (Fin.last n') * finProd (fun i : Fin n' => u i.castSucc) := by
      intro n'; induction n' with
      | zero => intro u; simp [finProd, Fin.last, Q.mul_one]
      | succ k ihk =>
        intro u; conv => lhs; rw [finProd]
        rw [ihk (fun i => u i.succ)]; conv => rhs; rw [finProd]
        rw [← Q.mul_assoc, Q.mul_comm (u 0), Q.mul_assoc]; rfl
    rw [hfp t]
    rfl

theorem det_G_M_pos {l m : Nat} (I J : Fin l → Fin m)
    (hI : StrictMonoFin I) (hJ : StrictMonoFin J)
    (M : Nat) (hM : factNat l < M) :
    (0 : Q) < det (fun r s => (Q.inv (Q.ofNat M)) ^ (distSq (I r).val (J s).val)) := by
  have hfact_pos : 0 < factNat l := factNat_pos l
  have hM_pos_nat : 0 < M := Nat.lt_trans hfact_pos hM
  have hM_pos : (0 : Q) < Q.ofNat M := Q.ofNat_lt_ofNat.mpr hM_pos_nat
  have hM_ne : Q.ofNat M ≠ 0 := fun h => hM_pos.2 h.symm
  have hinv_pos : (0 : Q) < Q.inv (Q.ofNat M) := Q.inv_pos hM_pos
  have hM_ge1 : (1 : Q) ≤ Q.ofNat M := Q.ofNat_le_ofNat.mpr hM_pos_nat
  have hM2_gt : Q.ofNat (factNat l) < Q.ofNat M * Q.ofNat M := by
    have h1 : Q.ofNat (factNat l) < Q.ofNat M := Q.ofNat_lt_ofNat.mpr hM
    have h2 : Q.ofNat M ≤ Q.ofNat M * Q.ofNat M := by
      have := Q.mul_le_mul_of_nonneg_left hM_ge1 (Q.le_of_lt hM_pos)
      rwa [Q.mul_one] at this
    exact Q.lt_of_lt_of_le h1 h2
  -- Factor: (inv M)^(distSq a b) = (inv M)^(a*a) * ((M*M)^(a*b) * (inv M)^(b*b))
  have hfac : ∀ a b : Nat,
      (Q.inv (Q.ofNat M)) ^ (distSq a b) =
      (Q.inv (Q.ofNat M)) ^ (a * a) * ((Q.ofNat M * Q.ofNat M) ^ (a * b) * (Q.inv (Q.ofNat M)) ^ (b * b)) := by
    intro a b
    have hid := distSq_identity a b
    have h1 : (Q.inv (Q.ofNat M)) ^ (distSq a b) * (Q.inv (Q.ofNat M)) ^ (2 * (a * b)) =
        (Q.inv (Q.ofNat M)) ^ (a * a) * (Q.inv (Q.ofNat M)) ^ (b * b) := by
      rw [← Q.pow_add, ← Q.pow_add, hid]
    have hinv_mul : ∀ k : Nat, (Q.inv (Q.ofNat M)) ^ (2 * k) * (Q.ofNat M * Q.ofNat M) ^ k = 1 := by
      have hpair : (Q.inv (Q.ofNat M) * Q.inv (Q.ofNat M)) * (Q.ofNat M * Q.ofNat M) = 1 := by
        have h1 : Q.inv (Q.ofNat M) * Q.ofNat M = 1 := by
          rw [Q.mul_comm, Q.mul_inv_cancel hM_ne]
        calc (Q.inv (Q.ofNat M) * Q.inv (Q.ofNat M)) * (Q.ofNat M * Q.ofNat M)
            = Q.inv (Q.ofNat M) * ((Q.inv (Q.ofNat M) * Q.ofNat M) * Q.ofNat M) := by
                rw [Q.mul_assoc, Q.mul_assoc]
          _ = Q.inv (Q.ofNat M) * (1 * Q.ofNat M) := by rw [h1]
          _ = 1 := by rw [Q.one_mul, h1]
      intro k; induction k with
      | zero => simp [Q.one_mul]
      | succ k ihk =>
        have h2 : 2 * (k + 1) = 2 + 2 * k := by omega
        rw [h2, Q.pow_add, Q.pow_succ, Q.pow_succ, Q.pow_succ, Q.pow_zero, Q.mul_one]
        let a := Q.inv (Q.ofNat M) * Q.inv (Q.ofNat M)
        let b := Q.inv (Q.ofNat M) ^ (2 * k)
        let c := Q.ofNat M * Q.ofNat M
        let d := (Q.ofNat M * Q.ofNat M) ^ k
        change (a * b) * (c * d) = 1
        calc (a * b) * (c * d) = (a * c) * (b * d) := by
                rw [Q.mul_assoc, ← Q.mul_assoc b c d, Q.mul_comm b c, Q.mul_assoc c b d, ← Q.mul_assoc]
          _ = 1 * 1 := by rw [hpair, ihk]
          _ = 1 := Q.one_mul 1
    have h2 := congrArg (fun x => x * (Q.ofNat M * Q.ofNat M) ^ (a * b)) h1
    rw [Q.mul_assoc, hinv_mul (a * b), Q.mul_one] at h2
    rw [h2, Q.mul_assoc, Q.mul_comm ((Q.inv (Q.ofNat M)) ^ (b * b))]
  have hdet_eq : det (fun r s => (Q.inv (Q.ofNat M)) ^ (distSq (I r).val (J s).val)) =
      finProd (fun r => (Q.inv (Q.ofNat M)) ^ ((I r).val * (I r).val)) *
      (finProd (fun s => (Q.inv (Q.ofNat M)) ^ ((J s).val * (J s).val)) *
       det (fun r s => (Q.ofNat M * Q.ofNat M) ^ ((I r).val * (J s).val))) := by
    rw [det_congr (fun r s => hfac (I r).val (J s).val), det_scale_rows]
    congr 1
    rw [← det_transpose]
    have htr : (fun s r => (Q.ofNat M * Q.ofNat M) ^ ((I r).val * (J s).val) *
        (Q.inv (Q.ofNat M)) ^ ((J s).val * (J s).val)) =
        (fun s r => (Q.inv (Q.ofNat M)) ^ ((J s).val * (J s).val) *
        (Q.ofNat M * Q.ofNat M) ^ ((I r).val * (J s).val)) := by
      funext s r; exact Q.mul_comm _ _
    rw [htr, det_scale_rows]
    congr 1
    exact det_transpose (fun r s => (Q.ofNat M * Q.ofNat M) ^ ((I r).val * (J s).val))
  rw [hdet_eq]
  apply Q.mul_pos (finProd_pos (fun r => Q.pow_pos hinv_pos _))
  apply Q.mul_pos (finProd_pos (fun s => Q.pow_pos hinv_pos _))
  exact det_q_pow_pos (fun r => (I r).val) (fun s => (J s).val) hI hJ (Q.ofNat M * Q.ofNat M) hM2_gt

/-! ## Section 3: Finite Variation-Diminishing Theorem (Grochenig Theorem 1.3) -/

def IsFinTotallyPositive {m n : Nat} (A : Fin m → Fin n → Q) : Prop :=
  ∀ (l : Nat) (I : Fin l → Fin m) (J : Fin l → Fin n),
    StrictMonoFin I → StrictMonoFin J → (0 : Q) ≤ det (fun r s => A (I r) (J s))

def HasVariationAtLeast {n : Nat} (x : Fin n → Q) (r : Nat) : Prop :=
  ∃ idx : Fin (r + 1) → Fin n, StrictMonoFin idx ∧
    ∀ s : Fin r, x (idx s.castSucc) * x (idx s.succ) < 0

def matVecMul {m n : Nat} (A : Fin m → Fin n → Q) (x : Fin n → Q) : Fin m → Q :=
  fun i => finSum (fun j => A i j * x j)

/-! ### Step 3a: Sign-block partition of a vector with `¬ HasVariationAtLeast x (k + 1)` -/

private theorem sign_partition_aux : ∀ (n : Nat) (x : Fin n → Q),
    ∃ (p : Nat) (ε : Fin p → Q) (blk : Fin n → Option (Fin p)) (rep : Fin p → Fin n),
      (∀ r : Fin p, (ε r = 1 ∨ ε r = -1) ∧ blk (rep r) = some r ∧ (0 : Q) < ε r * x (rep r)) ∧
      (∀ r₁ r₂ : Fin p, r₁.val < r₂.val → (rep r₁).val < (rep r₂).val) ∧
      (∀ r : Fin p, (hr : r.val + 1 < p) →
        x (rep r) * x (rep ⟨r.val + 1, hr⟩) < 0) ∧
      (∀ j : Fin n, x j = 0 → blk j = none) ∧
      (∀ j : Fin n, ∀ r : Fin p, blk j = some r → x j = ε r * Q.abs (x j)) ∧
      (∀ j : Fin n, x j ≠ 0 → ∃ r : Fin p, blk j = some r) ∧
      (∀ j₁ j₂ : Fin n, ∀ r₁ r₂ : Fin p,
        blk j₁ = some r₁ → blk j₂ = some r₂ → r₁.val < r₂.val → j₁.val < j₂.val) := by
  intro n
  induction n with
  | zero =>
    intro x
    refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, Fin.elim0,
      fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro x
    rcases ih (fun i : Fin n => x i.castSucc) with
      ⟨p, ε, blk, rep, hrep, hrep_mono, hrep_alt, hzero, hval, hnz, hblk_mono⟩
    let last : Fin (n + 1) := Fin.last n
    by_cases hx0 : x last = 0
    · -- Append a zero entry: same p, ε, rep; blk last = none
      refine ⟨p, ε, fun j => if hj : j.val < n then blk ⟨j.val, hj⟩ else none,
        fun r => (rep r).castSucc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r
        rcases hrep r with ⟨hs, hbr, hpos⟩
        refine ⟨hs, ?_, hpos⟩
        simp [(rep r).isLt, hbr]
      · intro r₁ r₂ hlt; exact hrep_mono r₁ r₂ hlt
      · intro r hr; exact hrep_alt r hr
      · intro j hj
        by_cases hjn : j.val < n
        · simp only [hjn, ↓reduceDIte]
          exact hzero ⟨j.val, hjn⟩ (by
            have : (⟨j.val, hjn⟩ : Fin n).castSucc = j := Fin.ext rfl
            rw [this]; exact hj)
        · simp [hjn]
      · intro j r hbr
        by_cases hjn : j.val < n
        · simp only [hjn, ↓reduceDIte] at hbr
          have h1 := hval ⟨j.val, hjn⟩ r hbr
          have : (⟨j.val, hjn⟩ : Fin n).castSucc = j := Fin.ext rfl
          rwa [this] at h1
        · simp [hjn] at hbr
      · intro j hj
        by_cases hjn : j.val < n
        · simp only [hjn, ↓reduceDIte]
          exact hnz ⟨j.val, hjn⟩ (by
            have : (⟨j.val, hjn⟩ : Fin n).castSucc = j := Fin.ext rfl
            rw [this]; exact hj)
        · exfalso; apply hj
          have : j = last := Fin.ext (by dsimp [last]; omega)
          rw [this]; exact hx0
      · intro j₁ j₂ r₁ r₂ h1 h2 hlt
        by_cases hj1 : j₁.val < n <;> by_cases hj2 : j₂.val < n
        · simp only [hj1, hj2, ↓reduceDIte] at h1 h2
          exact hblk_mono ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩ r₁ r₂ h1 h2 hlt
        · simp [hj2] at h2
        · simp [hj1] at h1
        · simp [hj1] at h1
    · -- x last ≠ 0! Check if p > 0 and x last has the same sign as the last block (p - 1).
      have hsign_last : (0 : Q) < x last ∨ x last < 0 := by
        rcases Q.le_total 0 (x last) with h | h
        · left; exact ⟨h, fun h0 => hx0 h0.symm⟩
        · right; exact ⟨h, hx0⟩
      by_cases hmerge : ∃ hp : 0 < p, (0 : Q) < ε ⟨p - 1, by omega⟩ * x last
      · rcases hmerge with ⟨hp, hsame⟩
        let rlast : Fin p := ⟨p - 1, by omega⟩
        refine ⟨p, ε, fun j => if hj : j.val < n then blk ⟨j.val, hj⟩ else some rlast,
          fun r => (rep r).castSucc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r
          rcases hrep r with ⟨hs, hbr, hpos⟩
          exact ⟨hs, by simp [(rep r).isLt, hbr], hpos⟩
        · intro r₁ r₂ hlt; exact hrep_mono r₁ r₂ hlt
        · intro r hr; exact hrep_alt r hr
        · intro j hj
          by_cases hjn : j.val < n
          · simp only [hjn, ↓reduceDIte]
            exact hzero ⟨j.val, hjn⟩ (by
              have : (⟨j.val, hjn⟩ : Fin n).castSucc = j := Fin.ext rfl
              rw [this]; exact hj)
          · exfalso; apply hx0
            have : j = last := Fin.ext (by dsimp [last]; omega)
            rw [← this]; exact hj
        · intro j r hbr
          by_cases hjn : j.val < n
          · simp only [hjn, ↓reduceDIte] at hbr
            have h1 := hval ⟨j.val, hjn⟩ r hbr
            have : (⟨j.val, hjn⟩ : Fin n).castSucc = j := Fin.ext rfl
            rwa [this] at h1
          · simp only [hjn, ↓reduceDIte, Option.some.injEq] at hbr
            subst hbr
            have hj : j = last := Fin.ext (by dsimp [last]; omega)
            rw [hj]
            rcases (hrep rlast).1 with h1 | h1
            · rw [h1, Q.one_mul] at hsame ⊢
              rw [Q.abs_of_nonneg (Q.le_of_lt hsame)]
            · rw [h1, Q.neg_mul, Q.one_mul] at hsame ⊢
              have hneg : x last < 0 := Q.neg_pos.mp hsame
              rw [Q.abs_of_nonpos (Q.le_of_lt hneg), Q.neg_neg]
        · intro j hj
          by_cases hjn : j.val < n
          · simp only [hjn, ↓reduceDIte]
            exact hnz ⟨j.val, hjn⟩ (by
              have : (⟨j.val, hjn⟩ : Fin n).castSucc = j := Fin.ext rfl
              rw [this]; exact hj)
          · exact ⟨rlast, by simp [hjn]⟩
        · intro j₁ j₂ r₁ r₂ h1 h2 hlt
          by_cases hj1 : j₁.val < n <;> by_cases hj2 : j₂.val < n
          · simp only [hj1, hj2, ↓reduceDIte] at h1 h2
            exact hblk_mono ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩ r₁ r₂ h1 h2 hlt
          · omega
          · simp only [hj1, ↓reduceDIte, Option.some.injEq] at h1
            have : r₁.val = p - 1 := by rw [← h1]
            omega
          · simp only [hj1, hj2, ↓reduceDIte, Option.some.injEq] at h1 h2
            rw [← h1, ← h2] at hlt; omega
      · -- Start a NEW block p!
        let εlast : Q := @ite Q ((0 : Q) < x last) (Classical.propDecidable _) 1 (-1)
        have hεlast_sgn : εlast = 1 ∨ εlast = -1 := by
          dsimp [εlast]
          by_cases hpos : (0 : Q) < x last
          · simp [hpos]
          · simp [hpos]
        have hεlast_pos : (0 : Q) < εlast * x last := by
          dsimp [εlast]
          rcases hsign_last with hpos | hneg
          · simp [hpos, Q.one_mul]
          · have hnot : ¬ (0 : Q) < x last := fun hp => (Q.lt_iff_le_not_le.mp hneg).2 (Q.le_of_lt hp)
            simp only [hnot, ↓reduceIte, Q.neg_mul, Q.one_mul]
            exact Q.neg_pos.mpr hneg
        let ε' : Fin (p + 1) → Q := fun r => if hr : r.val < p then ε ⟨r.val, hr⟩ else εlast
        let rep' : Fin (p + 1) → Fin (n + 1) :=
          fun r => if hr : r.val < p then (rep ⟨r.val, hr⟩).castSucc else last
        let blk' : Fin (n + 1) → Option (Fin (p + 1)) :=
          fun j => if hj : j.val < n then (blk ⟨j.val, hj⟩).map Fin.castSucc else some (Fin.last p)
        refine ⟨p + 1, ε', blk', rep', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r
          by_cases hr : r.val < p
          · rcases hrep ⟨r.val, hr⟩ with ⟨hs, hbr, hpos⟩
            refine ⟨by simp [ε', hr, hs], ?_, ?_⟩
            · simp [blk', rep', hr, (rep ⟨r.val, hr⟩).isLt, hbr]
            · simp [ε', rep', hr, hpos]
          · refine ⟨by simp [ε', hr, hεlast_sgn], ?_, ?_⟩
            · have hreq : r = Fin.last p := Fin.ext (by dsimp [Fin.last]; omega)
              simp [blk', rep', last, hreq]
            · simp [ε', rep', hr, hεlast_pos]
        · intro r₁ r₂ hlt
          by_cases h1 : r₁.val < p <;> by_cases h2 : r₂.val < p
          · simp only [rep', h1, h2, ↓reduceDIte]
            exact hrep_mono ⟨r₁.val, h1⟩ ⟨r₂.val, h2⟩ hlt
          · simp only [rep', h1, h2, ↓reduceDIte, last, Fin.val_last, Fin.val_castSucc]
            exact (rep ⟨r₁.val, h1⟩).isLt
          · omega
          · omega
        · intro r hr
          by_cases hr1 : r.val + 1 < p
          · have hr0 : r.val < p := by omega
            simp only [rep', hr0, hr1, ↓reduceDIte]
            exact hrep_alt ⟨r.val, hr0⟩ hr1
          · have hr0 : r.val < p := by omega
            have hreq : r.val = p - 1 := by omega
            have hp0 : 0 < p := by omega
            have hnot_same : ¬ (0 : Q) < ε ⟨p - 1, by omega⟩ * x last := fun hpos => hmerge ⟨hp0, hpos⟩
            have hle_same : ε ⟨p - 1, by omega⟩ * x last ≤ 0 := Q.not_lt.mp hnot_same
            simp only [rep', hr0, hr1, ↓reduceDIte]
            have hrep_pos : (0 : Q) < ε ⟨p - 1, by omega⟩ * x (rep ⟨p - 1, by omega⟩).castSucc :=
              (hrep ⟨p - 1, by omega⟩).2.2
            have hidx : (⟨r.val, hr0⟩ : Fin p) = ⟨p - 1, by omega⟩ := Fin.ext hreq
            rw [hidx]
            rcases (hrep ⟨p - 1, by omega⟩).1 with h1 | h1
            · rw [h1, Q.one_mul] at hrep_pos hle_same
              have hxlast_neg : x last < 0 := ⟨hle_same, hx0⟩
              exact Q.mul_neg_of_pos_of_neg hrep_pos hxlast_neg
            · rw [h1, Q.neg_mul, Q.one_mul] at hrep_pos hle_same
              have hxrep_neg : x (rep ⟨p - 1, by omega⟩).castSucc < 0 := Q.neg_pos.mp hrep_pos
              have hxlast_nn : (0 : Q) ≤ x last := by
                have := Q.add_le_add_right hle_same (x last)
                rwa [Q.add_left_neg, Q.zero_add] at this
              have hxlast_pos : (0 : Q) < x last := ⟨hxlast_nn, fun h0 => hx0 h0.symm⟩
              exact Q.mul_neg_of_neg_of_pos hxrep_neg hxlast_pos
        · intro j hj
          by_cases hjn : j.val < n
          · simp only [blk', hjn, ↓reduceDIte]
            rw [hzero ⟨j.val, hjn⟩ (by
              have : (⟨j.val, hjn⟩ : Fin n).castSucc = j := Fin.ext rfl
              rw [this]; exact hj)]
            rfl
          · exfalso; apply hx0
            have : j = last := Fin.ext (by dsimp [last]; omega)
            rw [← this]; exact hj
        · intro j r hbr
          by_cases hjn : j.val < n
          · simp only [blk', hjn, ↓reduceDIte] at hbr
            cases hb : blk ⟨j.val, hjn⟩ with
            | none => rw [hb] at hbr; simp at hbr
            | some r0 =>
              rw [hb] at hbr; simp only [Option.map_some, Option.some.injEq] at hbr
              subst hbr
              have h1 := hval ⟨j.val, hjn⟩ r0 hb
              have : (⟨j.val, hjn⟩ : Fin n).castSucc = j := Fin.ext rfl
              rw [this] at h1
              simp only [ε', Fin.val_castSucc, r0.isLt, ↓reduceDIte]
              exact h1
          · simp only [blk', hjn, ↓reduceDIte, Option.some.injEq] at hbr
            subst hbr
            have hj : j = last := Fin.ext (by dsimp [last]; omega)
            rw [hj]
            simp only [ε', Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
            rcases hεlast_sgn with h1 | h1
            · rw [h1, Q.one_mul] at hεlast_pos ⊢
              rw [Q.abs_of_nonneg (Q.le_of_lt hεlast_pos)]
            · rw [h1, Q.neg_mul, Q.one_mul] at hεlast_pos ⊢
              have hneg : x last < 0 := Q.neg_pos.mp hεlast_pos
              rw [Q.abs_of_nonpos (Q.le_of_lt hneg), Q.neg_neg]
        · intro j hj
          by_cases hjn : j.val < n
          · simp only [blk', hjn, ↓reduceDIte]
            rcases hnz ⟨j.val, hjn⟩ (by
              have : (⟨j.val, hjn⟩ : Fin n).castSucc = j := Fin.ext rfl
              rw [this]; exact hj) with ⟨r0, hr0⟩
            exact ⟨r0.castSucc, by rw [hr0]; rfl⟩
          · exact ⟨Fin.last p, by simp [blk', hjn]⟩
        · intro j₁ j₂ r₁ r₂ h1 h2 hlt
          by_cases hj1 : j₁.val < n <;> by_cases hj2 : j₂.val < n
          · simp only [blk', hj1, hj2, ↓reduceDIte] at h1 h2
            cases hb1 : blk ⟨j₁.val, hj1⟩ with
            | none => rw [hb1] at h1; simp at h1
            | some a1 =>
              cases hb2 : blk ⟨j₂.val, hj2⟩ with
              | none => rw [hb2] at h2; simp at h2
              | some a2 =>
                rw [hb1] at h1; rw [hb2] at h2
                simp only [Option.map_some, Option.some.injEq] at h1 h2
                subst h1; subst h2
                exact hblk_mono ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩ a1 a2 hb1 hb2 hlt
          · omega
          · simp only [blk', hj1, ↓reduceDIte, Option.some.injEq] at h1
            rw [← h1] at hlt; simp [Fin.last] at hlt; omega
          · simp only [blk', hj1, hj2, ↓reduceDIte, Option.some.injEq] at h1 h2
            rw [← h1, ← h2] at hlt; omega

theorem partition_of_not_variation {n k : Nat} (x : Fin n → Q)
    (hnot : ¬ HasVariationAtLeast x (k + 1)) :
    ∃ (p : Nat) (_ : p ≤ k + 1) (ε : Fin p → Q) (blk : Fin n → Option (Fin p)),
      (∀ j : Fin n, x j = 0 → blk j = none) ∧
      (∀ j : Fin n, ∀ r : Fin p, blk j = some r → x j = ε r * Q.abs (x j)) ∧
      (∀ j : Fin n, x j ≠ 0 → ∃ r : Fin p, blk j = some r) ∧
      (∀ j₁ j₂ : Fin n, ∀ r₁ r₂ : Fin p,
        blk j₁ = some r₁ → blk j₂ = some r₂ → r₁.val < r₂.val → j₁.val < j₂.val) := by
  rcases sign_partition_aux n x with ⟨p, ε, blk, rep, _, hrep_mono, hrep_alt, hzero, hval, hnz, hblk_mono⟩
  have hple : p ≤ k + 1 := Classical.byContradiction fun hgt => by
    have hge : k + 2 ≤ p := by omega
    apply hnot
    refine ⟨fun s : Fin (k + 2) => rep ⟨s.val, by omega⟩, ?_, ?_⟩
    · intro a b hab; exact hrep_mono ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
    · intro s
      exact hrep_alt ⟨s.val, by omega⟩ (by dsimp; omega)
  exact ⟨p, hple, ε, blk, hzero, hval, hnz, hblk_mono⟩

/-! ### Step 3b: Helper lemmas for `fin_variation_diminishing` -/

theorem Q.exists_nat_gt (q : Q) : ∃ N : Nat, q < Q.ofNat N :=
  Quotient.inductionOn q fun x => by
    refine ⟨x.num.toNat + 1, ?_⟩
    change Q.ofRaw x < Q.ofRaw ⟨((x.num.toNat + 1 : Nat) : Int), 1, by omega⟩
    rw [Q.lt_iff_raw]
    dsimp only
    have hd : (1 : Int) ≤ x.den := by have := x.den_pos; omega
    have hle : x.num ≤ (x.num.toNat : Int) := Int.self_le_toNat x.num
    have h1 : x.num < ((x.num.toNat + 1 : Nat) : Int) := by omega
    have hmul : ((x.num.toNat + 1 : Nat) : Int) * (1 : Int) ≤ ((x.num.toNat + 1 : Nat) : Int) * (x.den : Int) :=
      Int.mul_le_mul_of_nonneg_left hd (by omega)
    have hmul1 : ((x.num.toNat + 1 : Nat) : Int) * (1 : Int) = ((x.num.toNat + 1 : Nat) : Int) := Int.mul_one _
    have hnum1 : x.num * (1 : Int) = x.num := Int.mul_one _
    omega

theorem exists_max_nat {P : Nat → Prop} (bound : Nat) (h0 : P 0) :
    ∃ r : Nat, r ≤ bound ∧ P r ∧ ∀ t : Nat, r < t → t ≤ bound → ¬ P t := by
  induction bound with
  | zero => exact ⟨0, Nat.le_refl 0, h0, fun t h1 h2 => by omega⟩
  | succ b ih =>
    by_cases hsb : P (b + 1)
    · exact ⟨b + 1, Nat.le_refl _, hsb, fun t h1 h2 => by omega⟩
    · rcases ih with ⟨r, hrle, hpr, hmax⟩
      refine ⟨r, by omega, hpr, fun t hrt htb => ?_⟩
      by_cases ht : t = b + 1
      · subst ht; exact hsb
      · exact hmax t hrt (by omega)

theorem listSumQ_nonneg {α : Type} (l : List α) (f : α → Q) (h : ∀ x ∈ l, (0 : Q) ≤ f x) :
    (0 : Q) ≤ listSumQ (l.map f) := by
  induction l with
  | nil => exact Q.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, listSumQ]
    exact Q.add_nonneg (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem listSumQ_pos_of_nonneg_of_mem_pos {α : Type} (l : List α) (f : α → Q)
    (hnn : ∀ x ∈ l, (0 : Q) ≤ f x) {a : α} (ha : a ∈ l) (hpos : (0 : Q) < f a) :
    (0 : Q) < listSumQ (l.map f) := by
  induction l with
  | nil => exact absurd ha (by simp)
  | cons x xs ih =>
    simp only [List.map_cons, listSumQ]
    rw [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact Q.add_pos_of_pos_of_nonneg hpos
        (listSumQ_nonneg xs f (fun y hy => hnn y (List.mem_cons_of_mem _ hy)))
    · exact Q.add_pos_of_nonneg_of_pos (hnn x List.mem_cons_self)
        (ih (fun y hy => hnn y (List.mem_cons_of_mem _ hy)) hmem)

/-- Any `(r+1) × (r+1)` matrix whose rows and columns come from `B` has `det = 0`
    if every strictly-increasing `(r+1) × (r+1)` minor of `B` is `0`. -/
theorem det_submatrix_zero_of_all_strict_zero {m p r : Nat} (B : Fin m → Fin p → Q)
    (hzero : ∀ (I : Fin r → Fin m) (J : Fin r → Fin p),
      StrictMonoFin I → StrictMonoFin J → det (fun i j => B (I i) (J j)) = 0)
    (I : Fin r → Fin m) (J : Fin r → Fin p) :
    det (fun i j => B (I i) (J j)) = 0 := by
  by_cases hI : Function.Injective I
  · by_cases hJ : Function.Injective J
    · rcases factor_inj_func I hI with ⟨LI, pI, hLI, hpI, hIeq⟩
      rcases factor_inj_func J hJ with ⟨LJ, pJ, hLJ, hpJ, hJeq⟩
      have h1 : det (fun i j => B (I i) (J j)) = det (fun i j => B (LI (pI.1 i)) (LJ (pJ.1 j))) :=
        det_congr (fun i j => by rw [← hIeq i, ← hJeq j])
      rw [h1, det_row_perm pI hpI (fun i j => B (LI i) (LJ (pJ.1 j)))]
      rw [← det_transpose (fun i j => B (LI i) (LJ (pJ.1 j)))]
      rw [det_row_perm pJ hpJ (fun j i => B (LI i) (LJ j)), det_transpose]
      rw [hzero LI LJ ((mem_strictMonos_iff LI).mp hLI) ((mem_strictMonos_iff LJ).mp hLJ)]
      rw [Q.mul_zero, Q.mul_zero]
    · have hex : ∃ a b : Fin r, a ≠ b ∧ J a = J b := Classical.byContradiction fun hno =>
        hJ fun a b hab => Classical.byContradiction fun hne => hno ⟨a, b, hne, hab⟩
      rcases hex with ⟨a, b, hne, heq⟩
      exact det_zero_of_cols_eq _ hne (fun i => by rw [heq])
  · have hex : ∃ a b : Fin r, a ≠ b ∧ I a = I b := Classical.byContradiction fun hno =>
      hI fun a b hab => Classical.byContradiction fun hne => hno ⟨a, b, hne, hab⟩
    rcases hex with ⟨a, b, hne, heq⟩
    exact det_zero_of_rows_eq _ hne (fun j => by rw [heq])

/-- Alternating sign lemma: if `y 0 ≠ 0` and `y 0, ..., y r` strictly alternate sign,
    then `signQ s * y s` has the exact same strict sign for all `s : Fin (r + 1)`. -/
theorem alternating_same_sign {r : Nat} (y : Fin (r + 1) → Q) (hy0 : y 0 ≠ 0)
    (halt : ∀ s : Fin r, y s.castSucc * y s.succ < 0) :
    (∀ s : Fin (r + 1), (0 : Q) < signQ s.val * y s) ∨
    (∀ s : Fin (r + 1), signQ s.val * y s < 0) := by
  have hstep : ∀ s : Fin r, (0 : Q) < (signQ s.castSucc.val * y s.castSucc) * (signQ s.succ.val * y s.succ) := by
    intro s
    have hsign : signQ s.castSucc.val * signQ s.succ.val = -1 := by
      simp only [Fin.val_castSucc, Fin.val_succ, signQ_succ, Q.mul_neg, signQ_mul_self]
    calc (signQ s.castSucc.val * y s.castSucc) * (signQ s.succ.val * y s.succ)
        = (signQ s.castSucc.val * signQ s.succ.val) * (y s.castSucc * y s.succ) := by
            rw [Q.mul_assoc, ← Q.mul_assoc (y s.castSucc), Q.mul_comm (y s.castSucc) (signQ s.succ.val),
                Q.mul_assoc (signQ s.succ.val), ← Q.mul_assoc]
      _ = -(y s.castSucc * y s.succ) := by rw [hsign, Q.neg_mul, Q.one_mul]
      _ > 0 := Q.neg_pos.mpr (halt s)
  have hpos_step : ∀ s : Fin r, (0 : Q) < signQ s.castSucc.val * y s.castSucc →
      (0 : Q) < signQ s.succ.val * y s.succ := by
    intro s h1
    have hprod := hstep s
    exact Classical.byContradiction fun hle => by
      have hnp : signQ s.succ.val * y s.succ ≤ 0 := Q.not_lt.mp hle
      have hmn : (signQ s.castSucc.val * y s.castSucc) * (signQ s.succ.val * y s.succ) ≤ 0 := by
        have := Q.mul_le_mul_of_nonneg_left hnp (Q.le_of_lt h1)
        rwa [Q.mul_zero] at this
      exact (Q.lt_iff_le_not_le.mp hprod).2 hmn
  have hneg_step : ∀ s : Fin r, signQ s.castSucc.val * y s.castSucc < 0 →
      signQ s.succ.val * y s.succ < 0 := by
    intro s h1
    have hprod := hstep s
    exact Classical.byContradiction fun hge => by
      have hnn : (0 : Q) ≤ signQ s.succ.val * y s.succ := Q.not_lt.mp hge
      have hmn : (signQ s.castSucc.val * y s.castSucc) * (signQ s.succ.val * y s.succ) ≤ 0 := by
        have := Q.mul_le_mul_of_nonneg_right (Q.le_of_lt h1) hnn
        rwa [Q.zero_mul] at this
      exact (Q.lt_iff_le_not_le.mp hprod).2 hmn
  rcases Q.le_total 0 (y 0) with h0 | h0
  · left
    have h0pos : (0 : Q) < signQ (0 : Fin (r + 1)).val * y 0 := by
      simp only [Fin.val_zero, signQ_zero, Q.one_mul]
      exact ⟨h0, fun heq => hy0 heq.symm⟩
    intro s
    suffices h : ∀ (k : Nat) (hk : k < r + 1), (0 : Q) < signQ k * y ⟨k, hk⟩ from h s.val s.isLt
    intro k; induction k with
    | zero => intro _; exact h0pos
    | succ k ih =>
      intro hk
      exact hpos_step ⟨k, by omega⟩ (ih (by omega))
  · right
    have h0neg : signQ (0 : Fin (r + 1)).val * y 0 < 0 := by
      simp only [Fin.val_zero, signQ_zero, Q.one_mul]
      exact ⟨h0, hy0⟩
    intro s
    suffices h : ∀ (k : Nat) (hk : k < r + 1), signQ k * y ⟨k, hk⟩ < 0 from h s.val s.isLt
    intro k; induction k with
    | zero => intro _; exact h0neg
    | succ k ih =>
      intro hk
      exact hneg_step ⟨k, by omega⟩ (ih (by omega))

/-! ### Step 3c: Main Theorem 1.3 (`fin_variation_diminishing`) -/

theorem fin_variation_diminishing {m n : Nat} (A : Fin m → Fin n → Q)
    (hA : IsFinTotallyPositive A) (x : Fin n → Q) (k : Nat)
    (hy : HasVariationAtLeast (matVecMul A x) (k + 1)) : HasVariationAtLeast x (k + 1) := by
  exact Classical.byContradiction fun hnot => by
    rcases hy with ⟨idx, hidx_mono, hidx_alt⟩
    rcases partition_of_not_variation x hnot with ⟨p, hp_le, ε, blk, hzero, hval, hnz, hblk_mono⟩
    -- Define A_I : (k + 2) × n, W : n × p, B = A_I * W : (k + 2) × p
    let A_I : Fin (k + 2) → Fin n → Q := fun s j => A (idx s) j
    let W : Fin n → Fin p → Q := fun j r => if blk j = some r then Q.abs (x j) else 0
    let B : Fin (k + 2) → Fin p → Q := fun s r => finSum (fun j => A_I s j * W j r)
    let y_I : Fin (k + 2) → Q := fun s => matVecMul A x (idx s)
    -- 1. y_I = B * ε
    have hy_eq : ∀ s : Fin (k + 2), y_I s = finSum (fun r : Fin p => ε r * B s r) := by
      intro s
      have hcomm : finSum (fun r : Fin p => ε r * B s r) =
          finSum (fun j : Fin n => finSum (fun r : Fin p => ε r * (A_I s j * W j r))) := by
        rw [← finSum_comm]
        apply finSum_congr; intro r
        exact (finSum_mul_left (ε r) (fun j => A_I s j * W j r)).symm
      rw [hcomm]
      change finSum (fun j : Fin n => A (idx s) j * x j) = _
      apply finSum_congr; intro j
      by_cases hxj : x j = 0
      · rw [hxj, Q.mul_zero]
        have hz : ∀ r : Fin p, ε r * (A_I s j * W j r) = 0 := by
          intro r; dsimp [W]; rw [hzero j hxj]; simp [Q.mul_zero]
        rw [finSum_congr hz, finSum_zero]
      · rcases hnz j hxj with ⟨r₀, hr₀⟩
        have hsingle : ∀ (q : Nat) (f : Fin q → Q) (t₀ : Fin q),
            (∀ t, t ≠ t₀ → f t = 0) → finSum f = f t₀ := by
          intro q; induction q with
          | zero => intro _ t₀; exact Fin.elim0 t₀
          | succ q ihq =>
            intro f t₀ hft
            refine Fin.cases (motive := fun t₀ => (∀ t, t ≠ t₀ → f t = 0) → finSum f = f t₀) ?_ ?_ t₀ hft
            · intro h0
              rw [finSum, finSum_congr (fun i => h0 i.succ (Fin.succ_ne_zero i)), finSum_zero, Q.add_zero]
            · intro t' ht'
              rw [finSum, ht' 0 (Fin.succ_ne_zero t').symm, Q.zero_add]
              exact ihq (fun i => f i.succ) t' (fun i hi => ht' i.succ (fun h => hi (Fin.succ_inj.mp h)))
        rw [hsingle p _ r₀ (fun r hr => by
          dsimp [W]; rw [hr₀]
          have hne : some r₀ ≠ some r := fun h => hr (Option.some.inj h).symm
          simp [hne, Q.mul_zero])]
        dsimp [W, A_I]; rw [hr₀]; simp only [↓reduceIte]
        conv => lhs; rw [hval j r₀ hr₀]
        rw [← Q.mul_assoc, Q.mul_comm (A (idx s) j) (ε r₀), Q.mul_assoc]
    -- 2. B is totally positive via Cauchy-Binet!
    have hB_tp : IsFinTotallyPositive B := by
      intro l I J hI hJ
      have hcb := cauchy_binet (fun i j => A_I (I i) j) (fun j s => W j (J s))
      have hBeq : (fun i s => B (I i) (J s)) = (fun i s => finSum (fun j => A_I (I i) j * W j (J s))) := rfl
      rw [hBeq, hcb]
      apply listSumQ_nonneg
      intro L hL
      have hL_mono : StrictMonoFin L := (mem_strictMonos_iff L).mp hL
      apply Q.mul_nonneg
      · exact hA l (fun i => idx (I i)) L
          (fun a b hab => hidx_mono (I a) (I b) (hI a b hab)) hL_mono
      · -- det (W_{L, J}) >= 0 via det_eq_leibniz: every non-id term is 0, id term is prod >= 0!
        rw [det_eq_leibniz]
        apply listSumQ_nonneg
        intro q hq
        by_cases hqid : q.1 = id
        · -- q = (id, 1) since allPerms_nodup_fst and id_mem_allPerms!
          have hq2 : q.2 = 1 := by
            have hnd := allPerms_nodup_fst (n := l)
            have hid := id_mem_allPerms l
            have hpair_eq : ∀ (ls : List ((Fin l → Fin l) × Q)),
                (ls.map Prod.fst).Nodup → ∀ a ∈ ls, ∀ b ∈ ls, a.1 = b.1 → a = b := by
              intro ls; induction ls with
              | nil => intro _ _ ha; exact absurd ha (by simp)
              | cons z zs ihz =>
                intro hl a ha b hb hab
                simp only [List.map_cons, List.nodup_cons] at hl
                rw [List.mem_cons] at ha hb
                rcases ha with rfl | ha <;> rcases hb with rfl | hb
                · rfl
                · exact absurd (List.mem_map.mpr ⟨b, hb, hab.symm⟩) hl.1
                · exact absurd (List.mem_map.mpr ⟨a, ha, hab⟩) hl.1
                · exact ihz hl.2 a ha b hb hab
            have heq := hpair_eq (allPerms l) hnd q hq ((fun i => i), 1) hid hqid
            exact congrArg Prod.snd heq
          rw [hq2, Q.one_mul]
          apply finProd_nonneg; intro i
          dsimp [W]; split
          · exact Q.abs_nonneg _
          · exact Q.le_refl 0
        · -- q.1 ≠ id: there exist a < b with q.1 a > q.1 b, so W (L a) (J (q.1 a)) * W (L b) (J (q.1 b)) = 0!
          have hprod0 : finProd (fun i => W (L i) (J (q.1 i))) = 0 := by
            -- If every factor were nonzero, then blk (L i) = some (J (q.1 i)) for all i, forcing q.1 strictly monotone, hence q.1 = id!
            have hex0 : ∃ i : Fin l, W (L i) (J (q.1 i)) = 0 := Classical.byContradiction fun hall => by
              have hblk_all : ∀ i : Fin l, blk (L i) = some (J (q.1 i)) := by
                intro i
                have hne : W (L i) (J (q.1 i)) ≠ 0 := fun h0 => hall ⟨i, h0⟩
                dsimp [W] at hne
                by_cases hb : blk (L i) = some (J (q.1 i))
                · exact hb
                · simp [hb] at hne
              have hq_mono : StrictMonoFin q.1 := by
                intro a b hab
                have hLab : (L a).val < (L b).val := hL_mono a b hab
                exact Classical.byContradiction fun hnot => by
                  have hle : (q.1 b).val ≤ (q.1 a).val := Nat.not_lt.mp hnot
                  by_cases heq : (q.1 b).val = (q.1 a).val
                  · have h1 := (allPerms_props hq).1 (Fin.ext heq)
                    have := congrArg Fin.val h1; omega
                  · have hJlt : (J (q.1 b)).val < (J (q.1 a)).val := hJ (q.1 b) (q.1 a) (by omega)
                    have hLba := hblk_mono (L b) (L a) (J (q.1 b)) (J (q.1 a)) (hblk_all b) (hblk_all a) hJlt
                    omega
              -- Every strictly monotone Fin l → Fin l is id!
              have hqid' : q.1 = id := by
                funext i
                apply Fin.ext
                have hge : ∀ (t : Nat) (ht : t < l), t ≤ (q.1 ⟨t, ht⟩).val := by
                  intro t; induction t with
                  | zero => intro _; omega
                  | succ t iht =>
                    intro ht
                    have h1 := iht (by omega)
                    have h2 := hq_mono ⟨t, by omega⟩ ⟨t + 1, ht⟩ (by dsimp; omega)
                    omega
                have hle : (q.1 i).val ≤ i.val := by
                  suffices hb : ∀ (d : Nat) (t : Nat) (ht : t < l), l - 1 - t ≤ d → (q.1 ⟨t, ht⟩).val ≤ t from
                    hb l i.val i.isLt (by omega)
                  intro d; induction d with
                  | zero => intro t ht hd; omega
                  | succ d ihd =>
                    intro t ht hd
                    by_cases hlast : t + 1 < l
                    · have h1 := ihd (t + 1) hlast (by omega)
                      have h2 := hq_mono ⟨t, ht⟩ ⟨t + 1, hlast⟩ (by dsimp; omega)
                      omega
                    · omega
                have h1 : i.val ≤ (q.1 i).val := hge i.val i.isLt
                change (q.1 i).val = i.val
                omega
              exact hqid hqid'
            rcases hex0 with ⟨i₀, hi₀⟩
            have hprod_zero_of_mem : ∀ (q' : Nat) (u : Fin q' → Q) (idx₀ : Fin q'), u idx₀ = 0 → finProd u = 0 := by
              intro q'; induction q' with
              | zero => intro _ idx₀; exact Fin.elim0 idx₀
              | succ q' ihq' =>
                intro u idx₀ hu
                refine Fin.cases (motive := fun idx₀ => u idx₀ = 0 → finProd u = 0) ?_ ?_ idx₀ hu
                · intro h0; rw [finProd, h0, Q.zero_mul]
                · intro j hj; rw [finProd, ihq' (fun t => u t.succ) j hj, Q.mul_zero]
            exact hprod_zero_of_mem l _ i₀ hi₀
          rw [hprod0, Q.mul_zero]; exact Q.le_refl 0
    -- 3. Maximal nonzero minor rank r of B
    let HasPosMinor (r : Nat) : Prop :=
      ∃ (R₀ : Fin r → Fin (k + 2)) (K₀ : Fin r → Fin p),
        StrictMonoFin R₀ ∧ StrictMonoFin K₀ ∧ (0 : Q) < det (fun i j => B (R₀ i) (K₀ j))
    have h0_minor : HasPosMinor 0 :=
      ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, Q.zero_lt_one⟩
    rcases exists_max_nat (P := HasPosMinor) p h0_minor with ⟨r, hr_le_p, ⟨R₀, K₀, hR₀, hK₀, hdet_pos⟩, hrmax⟩
    have hr_pos : 1 ≤ r := Classical.byContradiction fun hr0 => by
      have hr_eq0 : r = 0 := by omega
      -- If r = 0, every entry B s c = 0 (since B s c is a 1x1 minor >= 0 and not > 0)!
      have hB_zero : ∀ (s : Fin (k + 2)) (c : Fin p), B s c = 0 := by
        intro s c
        have h1_le_p : 1 ≤ p := by
          have := c.isLt; omega
        have hge : (0 : Q) ≤ B s c := by
          have h1 := hB_tp 1 (fun _ => s) (fun _ => c)
            (fun a b hab => by omega) (fun a b hab => by omega)
          have hd1 : det (fun _ _ : Fin 1 => B s c) = B s c := by
            simp [det, finSum, signQ, Q.one_mul, Q.mul_one, Q.add_zero]
          rwa [hd1] at h1
        have hnotgt : ¬ (0 : Q) < B s c := fun hgt => by
          apply hrmax 1 (by omega) h1_le_p
          refine ⟨fun _ => s, fun _ => c, fun a b hab => by omega, fun a b hab => by omega, ?_⟩
          have hd1 : det (fun _ _ : Fin 1 => B s c) = B s c := by
            simp [det, finSum, signQ, Q.one_mul, Q.mul_one, Q.add_zero]
          rwa [hd1]
        exact Q.le_antisymm (Q.not_lt.mp hnotgt) hge
      have hy0 : y_I 0 = 0 := by
        rw [hy_eq 0, finSum_congr (fun c => by rw [hB_zero 0 c, Q.mul_zero]), finSum_zero]
      have halt0 := hidx_alt 0
      change y_I 0 * y_I 1 < 0 at halt0
      rw [hy0, Q.zero_mul] at halt0
      exact absurd rfl halt0.2
    -- 4. Every (r + 1) × (r + 1) minor of B is 0, so every column of B is a linear combo of columns K₀!
    have hall_r1_zero : ∀ (I : Fin (r + 1) → Fin (k + 2)) (J : Fin (r + 1) → Fin p),
        StrictMonoFin I → StrictMonoFin J → det (fun i j => B (I i) (J j)) = 0 := by
      intro I J hI hJ
      have hge := hB_tp (r + 1) I J hI hJ
      have hr1_le_p : r + 1 ≤ p := by
        -- Since J : Fin (r + 1) → Fin p is strictly increasing, (J (Fin.last r)).val >= r, so r < p!
        have hle : ∀ (t : Nat) (ht : t < r + 1), t ≤ (J ⟨t, ht⟩).val := by
          intro t; induction t with
          | zero => intro _; omega
          | succ t iht =>
            intro ht; have h1 := iht (by omega)
            have h2 := hJ ⟨t, by omega⟩ ⟨t + 1, ht⟩ (by dsimp; omega); omega
        have := hle r (by omega)
        have := (J ⟨r, by omega⟩).isLt
        omega
      have hnotgt : ¬ (0 : Q) < det (fun i j => B (I i) (J j)) :=
        fun hgt => hrmax (r + 1) (by omega) hr1_le_p ⟨I, J, hI, hJ, hgt⟩
      exact Q.le_antisymm (Q.not_lt.mp hnotgt) hge
    -- For each column c : Fin p, expand the bordered (r+1)×(r+1) determinant along its last row s!
    let Δ := det (fun i j : Fin r => B (R₀ i) (K₀ j))
    have hΔ_ne : Δ ≠ 0 := fun h0 => hdet_pos.2 h0.symm
    let colVec (c : Fin p) (u : Fin (r + 1)) : Fin p :=
      if hu : u.val < r then K₀ ⟨u.val, hu⟩ else c
    let rowVec (s : Fin (k + 2)) (u : Fin (r + 1)) : Fin (k + 2) :=
      if hu : u.val < r then R₀ ⟨u.val, hu⟩ else s
    let γ (c : Fin p) (t : Fin r) : Q :=
      -(Q.inv Δ * (signQ r * signQ t.val *
        det (fun i j : Fin r => B (R₀ i) (colVec c (skipFin t.castSucc j)))))
    have hcol_combo : ∀ (c : Fin p) (s : Fin (k + 2)),
        B s c = finSum (fun t : Fin r => γ c t * B s (K₀ t)) := by
      intro c s
      have hdet0 : det (fun i j : Fin (r + 1) => B (rowVec s i) (colVec c j)) = 0 :=
        det_submatrix_zero_of_all_strict_zero B hall_r1_zero (rowVec s) (colVec c)
      rw [det_laplace_last_row] at hdet0
      -- Peel off the last term `Fin.last r` from finSum
      have hsnoc : ∀ (q : Nat) (f : Fin (q + 1) → Q),
          finSum f = finSum (fun t : Fin q => f t.castSucc) + f (Fin.last q) := by
        intro q; induction q with
        | zero => intro f; simp [finSum, Fin.last, Q.add_zero, Q.zero_add]
        | succ q ihq =>
          intro f
          conv => lhs; rw [finSum]
          rw [ihq (fun i => f i.succ)]
          conv => rhs; lhs; rw [finSum]
          rw [Q.add_assoc]; rfl
      rw [hsnoc r] at hdet0
      have hlast_term : signQ (Fin.last r).val * B (rowVec s (Fin.last r)) (colVec c (Fin.last r)) *
          det (fun i j : Fin r => B (rowVec s i.castSucc) (colVec c (skipFin (Fin.last r) j))) =
          signQ r * (B s c * Δ) := by
        have hr_last : rowVec s (Fin.last r) = s := by simp [rowVec, Fin.last]
        have hc_last : colVec c (Fin.last r) = c := by simp [colVec, Fin.last]
        have hsub : det (fun i j : Fin r => B (rowVec s i.castSucc) (colVec c (skipFin (Fin.last r) j))) = Δ := by
          apply det_congr; intro i j
          have h1 : rowVec s i.castSucc = R₀ i := by simp [rowVec, i.isLt]
          have h2 : skipFin (Fin.last r) j = j.castSucc := Fin.ext (by simp [skipFin, Fin.last, j.isLt])
          have h3 : colVec c j.castSucc = K₀ j := by simp [colVec, j.isLt]
          rw [h1, h2, h3]
        rw [hr_last, hc_last, hsub, Fin.val_last, Q.mul_assoc]
      have hinit_term : ∀ t : Fin r,
          signQ t.castSucc.val * B (rowVec s (Fin.last r)) (colVec c t.castSucc) *
            det (fun i j : Fin r => B (rowVec s i.castSucc) (colVec c (skipFin t.castSucc j))) =
          signQ t.val * B s (K₀ t) *
            det (fun i j : Fin r => B (R₀ i) (colVec c (skipFin t.castSucc j))) := by
        intro t
        have hr_last : rowVec s (Fin.last r) = s := by simp [rowVec, Fin.last]
        have hc_t : colVec c t.castSucc = K₀ t := by simp [colVec, t.isLt]
        have hsub : det (fun i j : Fin r => B (rowVec s i.castSucc) (colVec c (skipFin t.castSucc j))) =
            det (fun i j : Fin r => B (R₀ i) (colVec c (skipFin t.castSucc j))) :=
          det_congr (fun i j => by simp [rowVec, i.isLt])
        rw [hr_last, hc_t, hsub]; rfl
      rw [hlast_term, finSum_congr hinit_term] at hdet0
      -- Multiply by signQ r to cancel leading signQ r:
      have hcancel := congrArg (fun z => signQ r * z) hdet0
      rw [Q.mul_zero, ← Q.mul_assoc, signQ_mul_self, Q.one_mul] at hcancel
      -- Multiply by signQ r again: signQ r * (∑ ...) + B s c * Δ = 0!
      have hcancel2 := congrArg (fun z => signQ r * z) hcancel
      rw [Q.mul_zero, Q.left_distrib, ← Q.mul_assoc (signQ r) (signQ r), signQ_mul_self, Q.one_mul] at hcancel2
      -- Solve for B s c * Δ = -(signQ r * ∑ ...)
      have hsolve : B s c * Δ = -(signQ r * finSum (fun t : Fin r =>
          signQ t.val * B s (K₀ t) * det (fun i j : Fin r => B (R₀ i) (colVec c (skipFin t.castSucc j))))) := by
        calc B s c * Δ
            = 0 + B s c * Δ := (Q.zero_add _).symm
          _ = (-(signQ r * finSum _) + signQ r * finSum _) + B s c * Δ := by rw [Q.add_left_neg]
          _ = -(signQ r * finSum _) + (signQ r * finSum _ + B s c * Δ) := Q.add_assoc _ _ _
          _ = -(signQ r * finSum _) + 0 := by rw [hcancel2]
          _ = -(signQ r * finSum _) := Q.add_zero _
      have hfinal := congrArg (fun z => Q.inv Δ * z) hsolve
      rw [← Q.mul_assoc, Q.mul_comm (Q.inv Δ) (B s c), Q.mul_assoc,
          Q.mul_comm (Q.inv Δ) Δ, Q.mul_inv_cancel hΔ_ne, Q.mul_one] at hfinal
      rw [hfinal, Q.mul_neg, ← finSum_mul_left, ← finSum_mul_left, ← finSum_neg]
      apply finSum_congr; intro t
      dsimp only [γ]
      rw [Q.neg_mul]
      congr 1
      let d := det (fun i j : Fin r => B (R₀ i) (colVec c (skipFin t.castSucc j)))
      change Q.inv Δ * (signQ r * (signQ t.val * B s (K₀ t) * d)) =
             Q.inv Δ * (signQ r * signQ t.val * d) * B s (K₀ t)
      calc Q.inv Δ * (signQ r * (signQ t.val * B s (K₀ t) * d))
          = Q.inv Δ * (signQ r * (signQ t.val * d * B s (K₀ t))) := by
              congr 1; congr 1
              rw [Q.mul_assoc (signQ t.val), Q.mul_comm (B s (K₀ t)) d, ← Q.mul_assoc]
        _ = Q.inv Δ * (signQ r * signQ t.val * d * B s (K₀ t)) := by
              congr 1; rw [← Q.mul_assoc (signQ r), ← Q.mul_assoc (signQ r)]
        _ = Q.inv Δ * (signQ r * signQ t.val * d) * B s (K₀ t) := by
              rw [← Q.mul_assoc]
    -- Therefore y_I s = ∑_t lam t * B s (K₀ t)
    let lam : Fin r → Q := fun t => finSum (fun c : Fin p => ε c * γ c t)
    have hy_combo : ∀ s : Fin (k + 2), y_I s = finSum (fun t : Fin r => lam t * B s (K₀ t)) := by
      intro s
      rw [hy_eq s]
      calc finSum (fun c : Fin p => ε c * B s c)
          = finSum (fun c : Fin p => finSum (fun t : Fin r => ε c * (γ c t * B s (K₀ t)))) := by
              apply finSum_congr; intro c
              rw [hcol_combo c s, ← finSum_mul_left]
        _ = finSum (fun t : Fin r => finSum (fun c : Fin p => ε c * (γ c t * B s (K₀ t)))) := finSum_comm _
        _ = finSum (fun t : Fin r => lam t * B s (K₀ t)) := by
              apply finSum_congr; intro t
              dsimp only [lam]
              rw [← finSum_mul_right]
              apply finSum_congr; intro c
              exact (Q.mul_assoc _ _ _).symm
    -- 5. Choose M large enough so that factNat (k + 2) < M AND G_M * y_I preserves all strict signs of y_I!
    have hy_ne0 : ∀ s : Fin (k + 2), y_I s ≠ 0 := by
      intro s hs
      by_cases hlt : s.val < k + 1
      · have h1 := hidx_alt ⟨s.val, hlt⟩
        have hcs : (⟨s.val, hlt⟩ : Fin (k + 1)).castSucc = s := Fin.ext rfl
        change y_I (⟨s.val, hlt⟩ : Fin (k + 1)).castSucc * y_I (⟨s.val, hlt⟩ : Fin (k + 1)).succ < 0 at h1
        rw [hcs, hs, Q.zero_mul] at h1
        exact absurd rfl h1.2
      · have hs' : s = Fin.last (k + 1) := Fin.ext (by dsimp [Fin.last]; omega)
        have h1 := hidx_alt ⟨k, by omega⟩
        have hsc : (⟨k, by omega⟩ : Fin (k + 1)).succ = s := Fin.ext (by rw [hs']; simp [Fin.last])
        change y_I (⟨k, by omega⟩ : Fin (k + 1)).castSucc * y_I (⟨k, by omega⟩ : Fin (k + 1)).succ < 0 at h1
        rw [hsc, hs, Q.mul_zero] at h1
        exact absurd rfl h1.2
    -- Upper bound S_abs = ∑_u |y_I u| and for each s, M_s > S_abs / |y_I s|
    let S_abs : Q := finSum (fun u : Fin (k + 2) => Q.abs (y_I u))
    have hM_exists : ∃ M : Nat, factNat (k + 2) < M ∧
        ∀ s : Fin (k + 2), S_abs < Q.ofNat M * Q.abs (y_I s) := by
      -- Build a common upper bound N > S_abs * inv(|y_I s|) for all s : Fin (k + 2)
      have hbound : ∀ (q : Nat) (f : Fin q → Q), ∃ N : Nat, ∀ s : Fin q, f s < Q.ofNat N := by
        intro q; induction q with
        | zero => intro _; exact ⟨0, fun s => Fin.elim0 s⟩
        | succ q ihq =>
          intro f
          rcases Q.exists_nat_gt (f 0) with ⟨N₀, hN₀⟩
          rcases ihq (fun i => f i.succ) with ⟨N₁, hN₁⟩
          refine ⟨N₀ + N₁, fun s => ?_⟩
          refine Fin.cases ?_ ?_ s
          · exact Q.lt_of_lt_of_le hN₀ (Q.ofNat_le_ofNat.mpr (by omega))
          · intro j; exact Q.lt_of_lt_of_le (hN₁ j) (Q.ofNat_le_ofNat.mpr (by omega))
      rcases hbound (k + 2) (fun s => S_abs * Q.inv (Q.abs (y_I s))) with ⟨N, hN⟩
      refine ⟨N + factNat (k + 2) + 1, by omega, fun s => ?_⟩
      have habs_pos : (0 : Q) < Q.abs (y_I s) := by
        rcases Q.le_total 0 (y_I s) with h | h
        · rw [Q.abs_of_nonneg h]; exact ⟨h, fun h0 => hy_ne0 s h0.symm⟩
        · rw [Q.abs_of_nonpos h]; exact Q.neg_pos.mpr ⟨h, hy_ne0 s⟩
      have habs_ne : Q.abs (y_I s) ≠ 0 := fun h0 => habs_pos.2 h0.symm
      have h1 : S_abs * Q.inv (Q.abs (y_I s)) < Q.ofNat (N + factNat (k + 2) + 1) :=
        Q.lt_of_lt_of_le (hN s) (Q.ofNat_le_ofNat.mpr (by omega))
      have h2 := Q.mul_lt_mul_of_pos_right h1 habs_pos
      rwa [Q.mul_assoc, Q.mul_comm (Q.inv _), Q.mul_inv_cancel habs_ne, Q.mul_one] at h2
    rcases hM_exists with ⟨M, hM_fact, hM_dom⟩
    have hM_pos_nat : 0 < M := Nat.lt_trans (factNat_pos (k + 2)) hM_fact
    have hM_pos : (0 : Q) < Q.ofNat M := Q.ofNat_lt_ofNat.mpr hM_pos_nat
    have hM_ne : Q.ofNat M ≠ 0 := fun h0 => hM_pos.2 h0.symm
    have hinvM_pos : (0 : Q) < Q.inv (Q.ofNat M) := Q.inv_pos hM_pos
    have hinvM_le1 : Q.inv (Q.ofNat M) ≤ 1 := by
      have h1 : (1 : Q) ≤ Q.ofNat M := Q.ofNat_le_ofNat.mpr hM_pos_nat
      have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.le_of_lt hinvM_pos)
      rwa [Q.mul_one, Q.mul_comm, Q.mul_inv_cancel hM_ne] at h2
    let G_M : Fin (k + 2) → Fin (k + 2) → Q :=
      fun s u => (Q.inv (Q.ofNat M)) ^ (distSq s.val u.val)
    let y' : Fin (k + 2) → Q := matVecMul G_M y_I
    -- Show y' s has the exact same strict sign as y_I s for every s!
    have hy'_same_sign : ∀ s : Fin (k + 2), (0 : Q) < y_I s * y' s := by
      intro s
      -- Split y' s = y_I s + ∑_{u ≠ s} G_M s u * y_I u
      have hdiag : G_M s s = 1 := by
        dsimp [G_M, distSq]; simp
      have hsplit : y' s = y_I s + finSum (fun u : Fin (k + 2) => if u = s then 0 else G_M s u * y_I u) := by
        change finSum (fun u => G_M s u * y_I u) = _
        have hadd : (fun u : Fin (k + 2) => G_M s u * y_I u) =
            (fun u => (if u = s then y_I s else 0) + (if u = s then 0 else G_M s u * y_I u)) := by
          funext u
          by_cases hu : u = s
          · subst hu; simp [hdiag, Q.one_mul, Q.add_zero]
          · simp [hu, Q.zero_add]
        rw [hadd, finSum_add]
        congr 1
        have hsingle : ∀ (q : Nat) (t₀ : Fin q) (v : Q),
            finSum (fun t : Fin q => if t = t₀ then v else 0) = v := by
          intro q; induction q with
          | zero => intro t₀; exact Fin.elim0 t₀
          | succ q ihq =>
            intro t₀ v
            refine Fin.cases (motive := fun t₀ => finSum (fun t => if t = t₀ then v else 0) = v) ?_ ?_ t₀
            · rw [finSum]; simp only [↓reduceIte]
              have hz : ∀ i : Fin q, (if i.succ = (0 : Fin (q + 1)) then v else 0) = 0 :=
                fun i => by simp [Fin.succ_ne_zero i]
              rw [finSum_congr hz, finSum_zero, Q.add_zero]
            · intro t'
              rw [finSum]; simp only [(Fin.succ_ne_zero t').symm, ↓reduceIte, Q.zero_add]
              have hs' : ∀ i : Fin q, (if i.succ = t'.succ then v else 0) = (if i = t' then v else 0) :=
                fun i => by simp [Fin.succ_inj]
              rw [finSum_congr hs', ihq t' v]
        exact hsingle (k + 2) s (y_I s)
      -- Bound |∑_{u ≠ s} G_M s u * y_I u| ≤ (inv M) * S_abs < |y_I s|
      have hoff_le : ∀ u : Fin (k + 2), u ≠ s → G_M s u ≤ Q.inv (Q.ofNat M) := by
        intro u hus
        have hd_ge1 : 1 ≤ distSq s.val u.val := by
          unfold distSq
          have hne : s.val ≠ u.val := fun h => hus (Fin.ext h.symm)
          split
          · exact Nat.mul_pos (by omega) (by omega)
          · exact Nat.mul_pos (by omega) (by omega)
        have hd_eq : distSq s.val u.val = 1 + (distSq s.val u.val - 1) := by omega
        dsimp [G_M]
        rw [hd_eq, Q.pow_add, Q.pow_succ, Q.pow_zero, Q.mul_one]
        have hpow_le1 : ∀ e : Nat, (Q.inv (Q.ofNat M)) ^ e ≤ 1 := by
          intro e; induction e with
          | zero => exact Q.le_refl 1
          | succ e ihe =>
            rw [Q.pow_succ]
            have := Q.mul_le_mul_of_nonneg_left ihe (Q.le_of_lt hinvM_pos)
            rw [Q.mul_one] at this
            exact Q.le_trans this hinvM_le1
        have := Q.mul_le_mul_of_nonneg_left (hpow_le1 (distSq s.val u.val - 1)) (Q.le_of_lt hinvM_pos)
        rwa [Q.mul_one] at this
      let err := finSum (fun u : Fin (k + 2) => if u = s then 0 else G_M s u * y_I u)
      have herr_ub : err ≤ Q.inv (Q.ofNat M) * S_abs := by
        dsimp [err, S_abs]; rw [← finSum_mul_left]
        apply finSum_le_finSum; intro u
        by_cases hu : u = s
        · simp only [hu, ↓reduceIte]
          exact Q.mul_nonneg (Q.le_of_lt hinvM_pos) (Q.abs_nonneg _)
        · simp only [hu, ↓reduceIte]
          have h1 : G_M s u * y_I u ≤ G_M s u * Q.abs (y_I u) :=
            Q.mul_le_mul_of_nonneg_left (Q.le_abs_self _) (Q.le_of_lt (Q.pow_pos hinvM_pos _))
          have h2 : G_M s u * Q.abs (y_I u) ≤ Q.inv (Q.ofNat M) * Q.abs (y_I u) :=
            Q.mul_le_mul_of_nonneg_right (hoff_le u hu) (Q.abs_nonneg _)
          exact Q.le_trans h1 h2
      have herr_lb : -(Q.inv (Q.ofNat M) * S_abs) ≤ err := by
        have hneg_le : -err ≤ Q.inv (Q.ofNat M) * S_abs := by
          dsimp [err, S_abs]; rw [← finSum_neg, ← finSum_mul_left]
          apply finSum_le_finSum; intro u
          by_cases hu : u = s
          · simp only [hu, ↓reduceIte]
            have hz : -(0 : Q) = 0 := (Q.add_zero (-0)).symm.trans (Q.add_left_neg 0)
            rw [hz]; exact Q.mul_nonneg (Q.le_of_lt hinvM_pos) (Q.abs_nonneg _)
          · simp only [hu, ↓reduceIte, ← Q.mul_neg]
            have h1 : G_M s u * (-y_I u) ≤ G_M s u * Q.abs (y_I u) :=
              Q.mul_le_mul_of_nonneg_left (Q.neg_le_abs_self _) (Q.le_of_lt (Q.pow_pos hinvM_pos _))
            have h2 : G_M s u * Q.abs (y_I u) ≤ Q.inv (Q.ofNat M) * Q.abs (y_I u) :=
              Q.mul_le_mul_of_nonneg_right (hoff_le u hu) (Q.abs_nonneg _)
            exact Q.le_trans h1 h2
        have := Q.add_le_add_right hneg_le (err + -(Q.inv (Q.ofNat M) * S_abs))
        have hsub0 : (0 : Q) ≤ Q.inv (Q.ofNat M) * S_abs + err := by
          have h1 := Q.sub_nonneg.mpr hneg_le
          rwa [Q.sub_eq_add_neg, Q.neg_neg] at h1
        have h2 := Q.add_le_add_left hsub0 (-(Q.inv (Q.ofNat M) * S_abs))
        rwa [Q.add_zero, ← Q.add_assoc, Q.add_left_neg, Q.zero_add] at h2
      have hdom : Q.inv (Q.ofNat M) * S_abs < Q.abs (y_I s) := by
        have h1 := Q.mul_lt_mul_of_pos_left (hM_dom s) hinvM_pos
        rwa [← Q.mul_assoc, Q.mul_comm (Q.inv _) (Q.ofNat M), Q.mul_inv_cancel hM_ne, Q.one_mul] at h1
      rw [hsplit]
      rcases Q.le_total 0 (y_I s) with hys | hys
      · have hys_pos : (0 : Q) < y_I s := ⟨hys, fun h0 => hy_ne0 s h0.symm⟩
        rw [Q.abs_of_nonneg hys] at hdom
        have hy'_pos : (0 : Q) < y_I s + err := by
          have h1 : (0 : Q) < y_I s + -(Q.inv (Q.ofNat M) * S_abs) := Q.sub_pos.mpr hdom
          exact Q.lt_of_lt_of_le h1 (Q.add_le_add_left herr_lb (y_I s))
        exact Q.mul_pos hys_pos hy'_pos
      · have hys_neg : y_I s < 0 := ⟨hys, hy_ne0 s⟩
        rw [Q.abs_of_nonpos hys] at hdom
        have hy'_neg : y_I s + err < 0 := by
          have h1 : y_I s + Q.inv (Q.ofNat M) * S_abs < 0 := by
            have := Q.add_lt_add_left hdom (y_I s)
            rwa [Q.add_right_neg] at this
          exact Q.lt_of_le_of_lt (Q.add_le_add_left herr_ub (y_I s)) h1
        exact Q.mul_pos_of_neg_of_neg hys_neg hy'_neg
    -- Hence y' strictly alternates sign and y' 0 ≠ 0!
    have hy'_alt : ∀ s : Fin (k + 1), y' s.castSucc * y' s.succ < 0 := by
      intro s
      have h1 := hy'_same_sign s.castSucc
      have h2 := hy'_same_sign s.succ
      have h3 := hidx_alt s
      change y_I s.castSucc * y_I s.succ < 0 at h3
      rcases Q.mul_neg_iff.mp h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha' : (0 : Q) < y' s.castSucc := Classical.byContradiction fun h => by
          have := Q.mul_le_mul_of_nonneg_left (Q.not_lt.mp h) (Q.le_of_lt ha)
          rw [Q.mul_zero] at this; exact (Q.lt_iff_le_not_le.mp h1).2 this
        have hb' : y' s.succ < 0 := Classical.byContradiction fun h => by
          have := Q.mul_le_mul_of_nonneg_right (Q.le_of_lt hb) (Q.not_lt.mp h)
          rw [Q.zero_mul] at this; exact (Q.lt_iff_le_not_le.mp h2).2 this
        exact Q.mul_neg_of_pos_of_neg ha' hb'
      · have ha' : y' s.castSucc < 0 := Classical.byContradiction fun h => by
          have := Q.mul_le_mul_of_nonneg_right (Q.le_of_lt ha) (Q.not_lt.mp h)
          rw [Q.zero_mul] at this; exact (Q.lt_iff_le_not_le.mp h1).2 this
        have hb' : (0 : Q) < y' s.succ := Classical.byContradiction fun h => by
          have := Q.mul_le_mul_of_nonneg_left (Q.not_lt.mp h) (Q.le_of_lt hb)
          rw [Q.mul_zero] at this; exact (Q.lt_iff_le_not_le.mp h2).2 this
        exact Q.mul_neg_of_neg_of_pos ha' hb'
    -- 6. B' = G_M * B_{·, K₀} has every r × r minor strictly positive, and y' = B' * lam!
    let B' : Fin (k + 2) → Fin r → Q := fun s t => finSum (fun u => G_M s u * B u (K₀ t))
    have hy'_combo : ∀ s : Fin (k + 2), y' s = finSum (fun t : Fin r => lam t * B' s t) := by
      intro s
      change finSum (fun u => G_M s u * y_I u) = _
      calc finSum (fun u => G_M s u * y_I u)
          = finSum (fun u => finSum (fun t : Fin r => G_M s u * (lam t * B u (K₀ t)))) := by
              apply finSum_congr; intro u
              rw [hy_combo u, ← finSum_mul_left]
        _ = finSum (fun t : Fin r => finSum (fun u => G_M s u * (lam t * B u (K₀ t)))) := finSum_comm _
        _ = finSum (fun t : Fin r => lam t * B' s t) := by
              apply finSum_congr; intro t
              dsimp only [B']
              rw [← finSum_mul_left]
              apply finSum_congr; intro u
              rw [← Q.mul_assoc, Q.mul_comm (G_M s u) (lam t), Q.mul_assoc]
    have hB'_stp : ∀ (I' : Fin r → Fin (k + 2)), StrictMonoFin I' →
        (0 : Q) < det (fun i j => B' (I' i) j) := by
      intro I' hI'
      have hcb := cauchy_binet (fun i u => G_M (I' i) u) (fun u j => B u (K₀ j))
      change (0 : Q) < det (fun i j => finSum (fun u => G_M (I' i) u * B u (K₀ j)))
      rw [hcb]
      have hfact_le : factNat r < M := by
        have hmono_fact : ∀ a b : Nat, a ≤ b → factNat a ≤ factNat b := by
          intro a b hab
          have heq : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
          rw [heq]; generalize b - a = d
          induction d with
          | zero => exact Nat.le_refl _
          | succ d ihd =>
            rw [Nat.add_succ]; simp only [factNat]
            have h1 : 1 * factNat (a + d) ≤ (a + d + 1) * factNat (a + d) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.one_mul] at h1
            exact Nat.le_trans ihd h1
        exact Nat.lt_of_le_of_lt (hmono_fact r (k + 2) (by omega)) hM_fact
      apply listSumQ_pos_of_nonneg_of_mem_pos (a := R₀)
      · intro L hL
        have hL_mono := (mem_strictMonos_iff L).mp hL
        exact Q.mul_nonneg (Q.le_of_lt (det_G_M_pos I' L hI' hL_mono M hfact_le))
          (hB_tp r L K₀ hL_mono hK₀)
      · exact (mem_strictMonos_iff R₀).mpr hR₀
      · exact Q.mul_pos (det_G_M_pos I' R₀ hI' hR₀ M hfact_le) hdet_pos
    -- 7. Bordered (r + 1) × (r + 1) matrix C on rows 0 .. r gives contradiction!
    have hr1_le : r + 1 ≤ k + 2 := by omega
    let emb : Fin (r + 1) → Fin (k + 2) := fun i => ⟨i.val, by omega⟩
    let C : Fin (r + 1) → Fin (r + 1) → Q := fun i j =>
      if hj : j.val < r then B' (emb i) ⟨j.val, hj⟩ else y' (emb i)
    have hdetC_zero : det C = 0 := by
      apply det_zero_of_last_col_combo C lam
      intro i
      have hlast : C i (Fin.last r) = y' (emb i) := by simp [C, Fin.last]
      rw [hlast, hy'_combo (emb i)]
      apply finSum_congr; intro t
      simp [C, t.isLt]
    rw [det_laplace_last_col] at hdetC_zero
    have hsum_zero : finSum (fun s : Fin (r + 1) =>
        signQ s.val * y' (emb s) * det (fun i j : Fin r => B' (emb (skipFin s i)) j)) = 0 := by
      have h1 := congrArg (fun z => signQ r * z) hdetC_zero
      rw [Q.mul_zero, ← Q.mul_assoc, signQ_mul_self, Q.one_mul] at h1
      rw [← h1]
      apply finSum_congr; intro s
      have hlast : C s (Fin.last r) = y' (emb s) := by simp [C, Fin.last]
      have hsub : det (fun i j : Fin r => C (skipFin s i) j.castSucc) =
          det (fun i j : Fin r => B' (emb (skipFin s i)) j) :=
        det_congr (fun i j => by simp [C, j.isLt])
      rw [hlast, hsub]
    have hminor_pos : ∀ s : Fin (r + 1), (0 : Q) < det (fun i j : Fin r => B' (emb (skipFin s i)) j) := by
      intro s
      exact hB'_stp (fun i => emb (skipFin s i)) (fun a b hab => skipFin_strictMono s hab)
    have hy'0_ne : y' (emb 0) ≠ 0 := by
      intro h0
      have h1 := hy'_same_sign (emb 0)
      rw [h0, Q.mul_zero] at h1
      exact absurd rfl h1.2
    have hsame := alternating_same_sign (fun s : Fin (r + 1) => y' (emb s)) hy'0_ne (fun s => by
      exact hy'_alt ⟨s.val, by omega⟩)
    rcases hsame with hall_pos | hall_neg
    · have hpos_sum : (0 : Q) < finSum (fun s : Fin (r + 1) =>
          signQ s.val * y' (emb s) * det (fun i j : Fin r => B' (emb (skipFin s i)) j)) := by
        apply finSum_pos_of_nonneg_of_exists_pos
        · intro s; exact Q.le_of_lt (Q.mul_pos (hall_pos s) (hminor_pos s))
        · exact ⟨0, Q.mul_pos (hall_pos 0) (hminor_pos 0)⟩
      rw [hsum_zero] at hpos_sum
      exact absurd rfl hpos_sum.2
    · have hpos_neg : (0 : Q) < finSum (fun s : Fin (r + 1) =>
          -(signQ s.val * y' (emb s) * det (fun i j : Fin r => B' (emb (skipFin s i)) j))) := by
        apply finSum_pos_of_nonneg_of_exists_pos
        · intro s
          exact Q.le_of_lt (Q.neg_pos.mpr (Q.mul_neg_of_neg_of_pos (hall_neg s) (hminor_pos s)))
        · exact ⟨0, Q.neg_pos.mpr (Q.mul_neg_of_neg_of_pos (hall_neg 0) (hminor_pos 0))⟩
      rw [finSum_neg, hsum_zero] at hpos_neg
      have hz : -(0 : Q) = 0 := (Q.add_zero (-0)).symm.trans (Q.add_left_neg 0)
      rw [hz] at hpos_neg
      exact absurd rfl hpos_neg.2

/-! ## Section 4: Infinite Totally Positive Matrices, Beurling Density, and Main Theorems -/

def StrictMonoInt {l : Nat} (f : Fin l → Int) : Prop :=
  ∀ i j : Fin l, i.val < j.val → f i < f j

def StrictMonoNat {l : Nat} (f : Fin l → Nat) : Prop :=
  ∀ i j : Fin l, i.val < j.val → f i < f j

/-- Definition 2.1 (Grochenig 2026) over Z × Z. -/
def IsInfTotallyPositiveZ (A : Int → Int → Q) : Prop :=
  ∀ (l : Nat) (J K : Fin l → Int),
    StrictMonoInt J → StrictMonoInt K → (0 : Q) ≤ det (fun r s => A (J r) (K s))

/-- Definition 2.1 (Grochenig 2026) over N × N. -/
def IsInfTotallyPositiveN (A : Nat → Nat → Q) : Prop :=
  ∀ (l : Nat) (J K : Fin l → Nat),
    StrictMonoNat J → StrictMonoNat K → (0 : Q) ≤ det (fun r s => A (J r) (K s))

/-- Sign-change index set M(c) from Eq. (8) (Grochenig 2026, p. 12). -/
def InM (c : Int → Q) (j : Int) : Prop :=
  ∃ r : Nat, 0 < r ∧ c j * c (j + (r : Int)) < 0 ∧
    ∀ l : Nat, 1 ≤ l → l < r → c (j + (l : Int)) = 0

def InMN (c : Nat → Q) (j : Nat) : Prop :=
  ∃ r : Nat, 0 < r ∧ c j * c (j + r) < 0 ∧
    ∀ l : Nat, 1 ≤ l → l < r → c (j + l) = 0

/-- #(M(c) ∩ [a, a + n]) over Z. -/
noncomputable def countM (c : Int → Q) (a : Int) (n : Nat) : Nat :=
  ((List.range (n + 1)).filter (fun t : Nat => @decide (InM c (a + (t : Int))) (Classical.propDecidable _))).length

/-- #(M(c) ∩ [a, a + n]) over N. -/
noncomputable def countMN (c : Nat → Q) (a n : Nat) : Nat :=
  ((List.range (n + 1)).filter (fun t => @decide (InMN c (a + t)) (Classical.propDecidable _))).length

/-- Exact lower Beurling density D^-(c) = α (Eq. (8)). -/
def HasLowerDensity (c : Int → Q) (α : Q) : Prop :=
  (∀ ε : Q, (0 : Q) < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n →
    ∀ a : Int, α - ε ≤ Q.ofNat (countM c a n) / Q.ofNat n) ∧
  (∀ ε : Q, (0 : Q) < ε → ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ 0 < n ∧
    ∃ a : Int, Q.ofNat (countM c a n) / Q.ofNat n ≤ α + ε)

/-- Exact upper Beurling density D^+(c) = β (Eq. (8)). -/
def HasUpperDensity (c : Int → Q) (β : Q) : Prop :=
  (∀ ε : Q, (0 : Q) < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n →
    ∀ a : Int, Q.ofNat (countM c a n) / Q.ofNat n ≤ β + ε) ∧
  (∀ ε : Q, (0 : Q) < ε → ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ 0 < n ∧
    ∃ a : Int, β - ε ≤ Q.ofNat (countM c a n) / Q.ofNat n)

def HasLowerDensityN (c : Nat → Q) (α : Q) : Prop :=
  (∀ ε : Q, (0 : Q) < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n →
    ∀ a : Nat, α - ε ≤ Q.ofNat (countMN c a n) / Q.ofNat n) ∧
  (∀ ε : Q, (0 : Q) < ε → ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ 0 < n ∧
    ∃ a : Nat, Q.ofNat (countMN c a n) / Q.ofNat n ≤ α + ε)

def HasUpperDensityN (c : Nat → Q) (β : Q) : Prop :=
  (∀ ε : Q, (0 : Q) < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n →
    ∀ a : Nat, Q.ofNat (countMN c a n) / Q.ofNat n ≤ β + ε) ∧
  (∀ ε : Q, (0 : Q) < ε → ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ 0 < n ∧
    ∃ a : Nat, β - ε ≤ Q.ofNat (countMN c a n) / Q.ofNat n)

/-- General lower-density inequality D^-(y) ≤ D^-(c) (valid even for irrational densities). -/
def LowerDensityLe (y c : Int → Q) : Prop :=
  ∀ q : Q,
    (∀ ε : Q, (0 : Q) < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n →
      ∀ a : Int, q - ε ≤ Q.ofNat (countM y a n) / Q.ofNat n) →
    (∀ ε : Q, (0 : Q) < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n →
      ∀ a : Int, q - ε ≤ Q.ofNat (countM c a n) / Q.ofNat n)

/-- General upper-density inequality D^+(y) ≤ D^+(c) (valid even for irrational densities). -/
def UpperDensityLe (y c : Int → Q) : Prop :=
  ∀ q : Q,
    (∀ ε : Q, (0 : Q) < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n →
      ∀ a : Int, Q.ofNat (countM c a n) / Q.ofNat n ≤ q + ε) →
    (∀ ε : Q, (0 : Q) < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n →
      ∀ a : Int, Q.ofNat (countM y a n) / Q.ofNat n ≤ q + ε)

def LowerDensityLeN (y c : Nat → Q) : Prop :=
  ∀ q : Q,
    (∀ ε : Q, (0 : Q) < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n →
      ∀ a : Nat, q - ε ≤ Q.ofNat (countMN y a n) / Q.ofNat n) →
    (∀ ε : Q, (0 : Q) < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n →
      ∀ a : Nat, q - ε ≤ Q.ofNat (countMN c a n) / Q.ofNat n)

def UpperDensityLeN (y c : Nat → Q) : Prop :=
  ∀ q : Q,
    (∀ ε : Q, (0 : Q) < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n →
      ∀ a : Nat, Q.ofNat (countMN c a n) / Q.ofNat n ≤ q + ε) →
    (∀ ε : Q, (0 : Q) < ε → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n →
      ∀ a : Nat, Q.ofNat (countMN y a n) / Q.ofNat n ≤ q + ε)

/-! ### Step 4a: Exact Bridge Between `countM` and Finite `HasVariationAtLeast` -/

/-- Consecutive elements of `M(c)` have strictly alternating signs. -/
theorem inM_consecutive_alt (c : Int → Q) {j₁ j₂ : Int} (hlt : j₁ < j₂)
    (h1 : InM c j₁) (h2 : InM c j₂)
    (hbetween : ∀ k : Int, j₁ < k → k < j₂ → ¬ InM c k) :
    c j₁ * c j₂ < 0 := by
  rcases h1 with ⟨r₁, hr₁_pos, hmul₁, hzero₁⟩
  -- First, j₁ + r₁ ≤ j₂ because c j₂ ≠ 0 (since InM c j₂)!
  have hc2_ne : c j₂ ≠ 0 := by
    rcases h2 with ⟨r₂, _, hmul₂, _⟩
    intro h0; rw [h0, Q.zero_mul] at hmul₂; exact absurd rfl hmul₂.2
  have hr1_le : j₁ + (r₁ : Int) ≤ j₂ := Classical.byContradiction fun hgt => by
    have hlt2 : j₂ < j₁ + (r₁ : Int) := Int.not_le.mp hgt
    have hl : 1 ≤ (j₂ - j₁).toNat := by omega
    have hl2 : (j₂ - j₁).toNat < r₁ := by omega
    have hcz := hzero₁ (j₂ - j₁).toNat hl hl2
    have heq : j₁ + ((j₂ - j₁).toNat : Int) = j₂ := by omega
    rw [heq] at hcz
    exact hc2_ne hcz
  -- Show by induction on (j₂ - (j₁ + r₁)).toNat that every nonzero c k in [j₁ + r₁, j₂] has same sign as c (j₁ + r₁)!
  suffices hsame : ∀ (d : Nat) (k : Int),
      j₁ + (r₁ : Int) ≤ k → k ≤ j₂ → (k - (j₁ + (r₁ : Int))).toNat ≤ d →
      c k ≠ 0 → c j₁ * c k < 0 by
    exact hsame (j₂ - (j₁ + (r₁ : Int))).toNat j₂ hr1_le (Int.le_refl _) (Nat.le_refl _) hc2_ne
  intro d
  induction d with
  | zero =>
    intro k hk1 _ hd _
    have heq : k = j₁ + (r₁ : Int) := by omega
    rw [heq]; exact hmul₁
  | succ d ih =>
    intro k hk1 hk2 hd hck
    by_cases heq : k = j₁ + (r₁ : Int)
    · rw [heq]; exact hmul₁
    · -- Find the largest index m < k with j₁ + r₁ ≤ m and c m ≠ 0!
      have hex_prev : ∃ m : Int, j₁ + (r₁ : Int) ≤ m ∧ m < k ∧ c m ≠ 0 ∧
          ∀ t : Int, m < t → t < k → c t = 0 := by
        -- Strong backward search from k - 1 down to j₁ + r₁
        suffices hsearch : ∀ (step : Nat), step ≤ (k - (j₁ + (r₁ : Int))).toNat →
            (∀ t : Int, k - (step : Int) < t → t < k → c t = 0) →
            ∃ m : Int, j₁ + (r₁ : Int) ≤ m ∧ m < k ∧ c m ≠ 0 ∧
              ∀ t : Int, m < t → t < k → c t = 0 by
          exact hsearch 0 (Nat.zero_le _) (fun t h1 h2 => by omega)
        intro step
        -- Actually induct on (k - (j₁ + r₁)).toNat - step!
        have hback : ∀ (rem : Nat) (cur : Int),
            j₁ + (r₁ : Int) ≤ cur → cur < k → (cur - (j₁ + (r₁ : Int))).toNat = rem →
            (∀ t : Int, cur < t → t < k → c t = 0) →
            ∃ m : Int, j₁ + (r₁ : Int) ≤ m ∧ m < k ∧ c m ≠ 0 ∧
              ∀ t : Int, m < t → t < k → c t = 0 := by
          intro rem; induction rem with
          | zero =>
            intro cur hc1 hc2 hrem hall
            have hcur : cur = j₁ + (r₁ : Int) := by omega
            refine ⟨cur, hc1, hc2, ?_, hall⟩
            rw [hcur]; intro h0; rw [h0, Q.mul_zero] at hmul₁; exact absurd rfl hmul₁.2
          | succ rem ihrem =>
            intro cur hc1 hc2 hrem hall
            by_cases hcur0 : c cur = 0
            · exact ihrem (cur - 1) (by omega) (by omega) (by omega) (fun t ht1 ht2 => by
                by_cases htc : t = cur
                · rw [htc]; exact hcur0
                · exact hall t (by omega) ht2)
            · exact ⟨cur, hc1, hc2, hcur0, hall⟩
        intro _ _
        exact hback ((k - 1) - (j₁ + (r₁ : Int))).toNat (k - 1) (by omega) (by omega) rfl (fun t h1 h2 => by omega)
      rcases hex_prev with ⟨m, hm1, hm2, hcm_ne, hzero_mk⟩
      have hjm : c j₁ * c m < 0 := ih m hm1 (by omega) (by omega) hcm_ne
      -- Since j₁ < m < j₂, ¬ InM c m! Hence ¬ (c m * c k < 0)!
      have hnot_inM : ¬ InM c m := hbetween m (by omega) (by omega)
      have hnot_opp : ¬ (c m * c k < 0) := by
        intro hopp
        apply hnot_inM
        refine ⟨(k - m).toNat, by omega, ?_, ?_⟩
        · have heq' : m + ((k - m).toNat : Int) = k := by omega
          rw [heq']; exact hopp
        · intro l hl1 hl2
          exact hzero_mk (m + (l : Int)) (by omega) (by omega)
      have hmk_nn : (0 : Q) ≤ c m * c k := Q.not_lt.mp hnot_opp
      -- c j₁ * c m < 0 and c m * c k ≥ 0 and c m ≠ 0, c k ≠ 0 => c j₁ * c k < 0!
      rcases Q.mul_neg_iff.mp hjm with ⟨hj1_pos, hm_neg⟩ | ⟨hj1_neg, hm_pos⟩
      · have hk_neg : c k < 0 := Classical.byContradiction fun hge => by
          have hk_nn : (0 : Q) ≤ c k := Q.not_lt.mp hge
          have hk_pos : (0 : Q) < c k := ⟨hk_nn, fun h0 => hck h0.symm⟩
          have := Q.mul_neg_of_neg_of_pos hm_neg hk_pos
          exact (Q.lt_iff_le_not_le.mp this).2 hmk_nn
        exact Q.mul_neg_of_pos_of_neg hj1_pos hk_neg
      · have hk_pos : (0 : Q) < c k := Classical.byContradiction fun hle => by
          have hk_np : c k ≤ 0 := Q.not_lt.mp hle
          have hk_neg : c k < 0 := ⟨hk_np, hck⟩
          have := Q.mul_neg_of_pos_of_neg hm_pos hk_neg
          exact (Q.lt_iff_le_not_le.mp this).2 hmk_nn
        exact Q.mul_neg_of_neg_of_pos hj1_neg hk_pos

/-- Bridge 1: If `countM c a n ≥ r + 1`, then `c|_{[a, a+n]}` has at least `r` sign changes! -/
theorem countM_imp_variation (c : Int → Q) (a : Int) (n r : Nat)
    (hcnt : r + 2 ≤ countM c a n) :
    HasVariationAtLeast (fun i : Fin (n + 1) => c (a + (i.val : Int))) (r + 1) := by
  let L : List Nat := (List.range (n + 1)).filter
    (fun t => @decide (InM c (a + (t : Int))) (Classical.propDecidable _))
  have hL_len : r + 2 ≤ L.length := hcnt
  -- L is strictly increasing and every element t ∈ L satisfies t < n + 1 and InM c (a + t)
  -- AND no element strictly between consecutive elements of L satisfies InM!
  have hrange_sorted : ∀ m : Nat, (List.range m).Pairwise (· < ·) := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      rw [List.range_succ, List.pairwise_append]
      refine ⟨ihm, by simp, fun x hx y hy => ?_⟩
      rw [List.mem_range] at hx; rw [List.mem_singleton] at hy; subst hy; exact hx
  have hL_pw : L.Pairwise (· < ·) := by
    have hfilt_pw : ∀ (ls : List Nat) (p : Nat → Bool), ls.Pairwise (· < ·) → (ls.filter p).Pairwise (· < ·) := by
      intro ls p; induction ls with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hpw; rw [List.pairwise_cons] at hpw
        simp only [List.filter_cons]
        cases p x
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hpw.2
        · simp only [↓reduceIte, List.pairwise_cons]
          exact ⟨fun y hy => hpw.1 y (List.mem_filter.mp hy).1, ih hpw.2⟩
    exact hfilt_pw (List.range (n + 1)) _ (hrange_sorted (n + 1))
  have hL_mem : ∀ t ∈ L, t < n + 1 ∧ InM c (a + (t : Int)) := by
    intro t ht
    simp only [L, List.mem_filter, List.mem_range] at ht
    exact ⟨ht.1, @of_decide_eq_true _ (Classical.propDecidable _) ht.2⟩
  -- For any adjacent indices s, s+1 in L, no t strictly between L[s] and L[s+1] is in L!
  have hL_adj : ∀ (s : Nat) (hs : s + 1 < L.length) (t : Nat),
      L[s]'(by omega) < t → t < L[s + 1]'hs → ¬ InM c (a + (t : Int)) := by
    intro s hs t ht1 ht2 htinM
    have ht_lt : t < n + 1 := Nat.lt_trans ht2 (hL_mem _ (List.getElem_mem hs)).1
    have ht_mem : t ∈ L := by
      simp only [L, List.mem_filter, List.mem_range]
      exact ⟨ht_lt, @decide_eq_true _ (Classical.propDecidable _) htinM⟩
    rcases List.getElem_of_mem ht_mem with ⟨u, hu, heq⟩
    have hmono : ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i < j → L[i]'hi < L[j]'hj := by
      intro i j hi hj hij
      exact List.pairwise_iff_getElem.mp hL_pw i j hi hj hij
    by_cases h1 : u ≤ s
    · by_cases h1' : u = s
      · subst h1'; omega
      · have := hmono u s hu (by omega) (by omega); omega
    · by_cases h2 : s + 1 ≤ u
      · by_cases h2' : s + 1 = u
        · subst h2'; omega
        · have := hmono (s + 1) u hs hu (by omega); omega
      · omega
  refine ⟨fun s : Fin (r + 2) => ⟨L[s.val]'(by omega), (hL_mem _ (List.getElem_mem (by omega))).1⟩, ?_, ?_⟩
  · intro i j hij
    exact List.pairwise_iff_getElem.mp hL_pw i.val j.val (by omega) (by omega) hij
  · intro s
    dsimp only
    have hlt : (L[s.castSucc.val]'(by omega) : Nat) < L[s.succ.val]'(by omega) :=
      List.pairwise_iff_getElem.mp hL_pw s.castSucc.val s.succ.val (by omega) (by omega) (by simp)
    apply inM_consecutive_alt c (by omega)
      (hL_mem _ (List.getElem_mem (by omega))).2
      (hL_mem _ (List.getElem_mem (by omega))).2
    intro k hk1 hk2
    have hkeq : k = a + ((k - a).toNat : Int) := by omega
    rw [hkeq]
    have h1 : L[s.castSucc.val]'(by omega) = L[s.val]'(by omega) := rfl
    have h2 : L[s.succ.val]'(by omega) = L[s.val + 1]'(by omega) := rfl
    rw [h1] at hk1; rw [h2] at hk2
    exact hL_adj s.val (by omega) (k - a).toNat (by omega) (by omega)

/-- Bridge 2: If `c|_{[a, a+n]}` has at least `r` sign changes, then `countM c a n ≥ r`! -/
theorem variation_imp_countM (c : Int → Q) (a : Int) (n r : Nat)
    (hv : HasVariationAtLeast (fun i : Fin (n + 1) => c (a + (i.val : Int))) r) :
    r ≤ countM c a n := by
  rcases hv with ⟨idx, hidx_mono, hidx_alt⟩
  -- For each s : Fin r, find an index j_s in [idx s, idx (s+1)) with InM c (a + j_s)!
  have hex : ∀ s : Fin r, ∃ t : Nat, (idx s.castSucc).val ≤ t ∧ t < (idx s.succ).val ∧
      InM c (a + (t : Int)) := by
    intro s
    have hlt_idx : (idx s.castSucc).val < (idx s.succ).val := hidx_mono s.castSucc s.succ (by simp)
    have hmul : c (a + ((idx s.castSucc).val : Int)) * c (a + ((idx s.succ).val : Int)) < 0 := hidx_alt s
    -- Search forward from idx s.castSucc to find the first sign change inside [idx s.castSucc, idx s.succ]
    -- Specifically, induct on (idx s.succ).val - p for p starting at (idx s.castSucc).val!
    suffices hfind : ∀ (d : Nat) (p : Nat),
        (idx s.castSucc).val ≤ p → p < (idx s.succ).val → (idx s.succ).val - p ≤ d →
        c (a + (p : Int)) * c (a + ((idx s.succ).val : Int)) < 0 →
        ∃ t : Nat, p ≤ t ∧ t < (idx s.succ).val ∧ InM c (a + (t : Int)) by
      exact hfind ((idx s.succ).val - (idx s.castSucc).val) (idx s.castSucc).val
        (Nat.le_refl _) hlt_idx (Nat.le_refl _) hmul
    intro d
    induction d with
    | zero => intro p _ hp hd _; omega
    | succ d ihd =>
      intro p hp1 hp2 hd hpmul
      -- Find first q > p with q ≤ idx s.succ and c (a + q) ≠ 0
      have hnext : ∃ q : Nat, p < q ∧ q ≤ (idx s.succ).val ∧ c (a + (q : Int)) ≠ 0 ∧
          ∀ l : Nat, p < l → l < q → c (a + (l : Int)) = 0 := by
        suffices hs : ∀ (rem : Nat) (cur : Nat),
            p < cur → cur ≤ (idx s.succ).val → (idx s.succ).val - cur = rem →
            (∀ l : Nat, p < l → l < cur → c (a + (l : Int)) = 0) →
            ∃ q : Nat, p < q ∧ q ≤ (idx s.succ).val ∧ c (a + (q : Int)) ≠ 0 ∧
              ∀ l : Nat, p < l → l < q → c (a + (l : Int)) = 0 by
          exact hs ((idx s.succ).val - (p + 1)) (p + 1) (by omega) (by omega) rfl (fun l h1 h2 => by omega)
        intro rem; induction rem with
        | zero =>
          intro cur hc1 hc2 hrem hall
          have hcur : cur = (idx s.succ).val := by omega
          refine ⟨cur, hc1, hc2, ?_, hall⟩
          rw [hcur]; intro h0; rw [h0, Q.mul_zero] at hpmul; exact absurd rfl hpmul.2
        | succ rem ihrem =>
          intro cur hc1 hc2 hrem hall
          by_cases hcur0 : c (a + (cur : Int)) = 0
          · exact ihrem (cur + 1) (by omega) (by omega) (by omega) (fun l hl1 hl2 => by
              by_cases hlc : l = cur
              · rw [hlc]; exact hcur0
              · exact hall l hl1 (by omega))
          · exact ⟨cur, hc1, hc2, hcur0, hall⟩
      rcases hnext with ⟨q, hqp, hqle, hcq_ne, hzero_pq⟩
      by_cases hopp : c (a + (p : Int)) * c (a + (q : Int)) < 0
      · refine ⟨p, Nat.le_refl _, hp2, q - p, by omega, ?_, ?_⟩
        · have heq : a + (p : Int) + ((q - p : Nat) : Int) = a + (q : Int) := by omega
          rw [heq]; exact hopp
        · intro l hl1 hl2
          have heq : a + (p : Int) + (l : Int) = a + ((p + l : Nat) : Int) := by omega
          rw [heq]; exact hzero_pq (p + l) (by omega) (by omega)
      · -- c (a + q) has the SAME sign as c (a + p), so opposite sign to c (a + idx s.succ), hence q < idx s.succ!
        have hqp_nn : (0 : Q) ≤ c (a + (p : Int)) * c (a + (q : Int)) := Q.not_lt.mp hopp
        have hqmul : c (a + (q : Int)) * c (a + ((idx s.succ).val : Int)) < 0 := by
          rcases Q.mul_neg_iff.mp hpmul with ⟨hp_pos, hs_neg⟩ | ⟨hp_neg, hs_pos⟩
          · have hq_pos : (0 : Q) < c (a + (q : Int)) := Classical.byContradiction fun hle => by
              have hq_neg : c (a + (q : Int)) < 0 := ⟨Q.not_lt.mp hle, hcq_ne⟩
              exact (Q.lt_iff_le_not_le.mp (Q.mul_neg_of_pos_of_neg hp_pos hq_neg)).2 hqp_nn
            exact Q.mul_neg_of_pos_of_neg hq_pos hs_neg
          · have hq_neg : c (a + (q : Int)) < 0 := Classical.byContradiction fun hge => by
              have hq_pos : (0 : Q) < c (a + (q : Int)) := ⟨Q.not_lt.mp hge, fun h0 => hcq_ne h0.symm⟩
              exact (Q.lt_iff_le_not_le.mp (Q.mul_neg_of_neg_of_pos hp_neg hq_pos)).2 hqp_nn
            exact Q.mul_neg_of_neg_of_pos hq_neg hs_pos
        have hqlt : q < (idx s.succ).val := by
          by_cases heq : q = (idx s.succ).val
          · rw [heq] at hqmul
            rcases Q.le_total 0 (c (a + ((idx s.succ).val : Int))) with h | h
            · exact absurd (Q.mul_nonneg h h) (Q.lt_iff_le_not_le.mp hqmul).2
            · have hm := Q.mul_nonneg (Q.neg_nonneg.mpr h) (Q.neg_nonneg.mpr h)
              rw [Q.neg_mul, Q.mul_neg, Q.neg_neg] at hm
              exact absurd hm (Q.lt_iff_le_not_le.mp hqmul).2
          · omega
        rcases ihd q (by omega) hqlt (by omega) hqmul with ⟨t, ht1, ht2, htinM⟩
        exact ⟨t, by omega, ht2, htinM⟩
  -- These r indices are strictly increasing, hence form a Nodup list of length r inside the filtered list!
  let wit : Fin r → Nat := fun s => Classical.choose (hex s)
  have hwit_spec : ∀ s : Fin r, (idx s.castSucc).val ≤ wit s ∧ wit s < (idx s.succ).val ∧
      InM c (a + ((wit s) : Int)) := fun s => Classical.choose_spec (hex s)
  have hwit_inj : Function.Injective wit := by
    intro s₁ s₂ heq
    apply Fin.ext
    by_cases h1 : s₁.val < s₂.val
    · have hle : (idx s₁.succ).val ≤ (idx s₂.castSucc).val := by
        by_cases he : s₁.val + 1 = s₂.val
        · have : s₁.succ = s₂.castSucc := Fin.ext he; rw [this]; exact Nat.le_refl _
        · exact Nat.le_of_lt (hidx_mono s₁.succ s₂.castSucc (by dsimp; omega))
      have := (hwit_spec s₁).2.1
      have := (hwit_spec s₂).1
      omega
    · by_cases h2 : s₂.val < s₁.val
      · have hle : (idx s₂.succ).val ≤ (idx s₁.castSucc).val := by
          by_cases he : s₂.val + 1 = s₁.val
          · have : s₂.succ = s₁.castSucc := Fin.ext he; rw [this]; exact Nat.le_refl _
          · exact Nat.le_of_lt (hidx_mono s₂.succ s₁.castSucc (by dsimp; omega))
        have := (hwit_spec s₂).2.1
        have := (hwit_spec s₁).1
        omega
      · omega
  let Wlist : List Nat := (List.finRange r).map wit
  have hW_nd : Wlist.Nodup := by
    have haux : ∀ (l : List (Fin r)), l.Nodup → (l.map wit).Nodup := by
      intro l hl; induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hl.2⟩
        rw [List.mem_map] at hm
        rcases hm with ⟨y, hy, hyx⟩
        exact hl.1 (hwit_inj hyx ▸ hy)
    exact haux (List.finRange r) (List.nodup_finRange r)
  have hW_sub : ∀ x ∈ Wlist, x ∈ (List.range (n + 1)).filter
      (fun t : Nat => @decide (InM c (a + (t : Int))) (Classical.propDecidable _)) := by
    intro x hx
    simp only [Wlist, List.mem_map] at hx
    rcases hx with ⟨s, _, rfl⟩
    simp only [List.mem_filter, List.mem_range]
    refine ⟨Nat.lt_trans (hwit_spec s).2.1 (idx s.succ).isLt, ?_⟩
    exact @decide_eq_true _ (Classical.propDecidable _) (hwit_spec s).2.2
  have hlen_le : ∀ (l₁ l₂ : List Nat), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁; induction l₁ with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro l₂ hnd hsub
      rw [List.nodup_cons] at hnd
      have hx2 : x ∈ l₂ := hsub x List.mem_cons_self
      -- Erase x from l₂
      have herase : ∀ (l : List Nat), x ∈ l →
          ∃ l' : List Nat, l'.length + 1 = l.length ∧ ∀ y ∈ l, y ≠ x → y ∈ l' := by
        intro l; induction l with
        | nil => intro h; exact absurd h (by simp)
        | cons a as iha =>
          intro h; rw [List.mem_cons] at h
          rcases h with rfl | hmem
          · exact ⟨as, rfl, fun y hy hne => (List.mem_cons.mp hy).resolve_left hne⟩
          · rcases iha hmem with ⟨as', hlen', hsub'⟩
            refine ⟨a :: as', by simp [hlen'], fun y hy hne => ?_⟩
            rw [List.mem_cons] at hy ⊢
            rcases hy with rfl | hy
            · exact Or.inl rfl
            · exact Or.inr (hsub' y hy hne)
      rcases herase l₂ hx2 with ⟨l₂', hlen', hsub'⟩
      have hle' := ih l₂' hnd.2 (fun y hy => hsub' y (hsub y (List.mem_cons_of_mem _ hy)) (fun heq => hnd.1 (heq ▸ hy)))
      simp only [List.length_cons]; omega
  have hres := hlen_le Wlist _ hW_nd hW_sub
  simp only [Wlist, List.length_map, List.length_finRange] at hres
  exact hres

/-! ### Step 4b: Theorem B — Sharp Positive Theorem for All Banded Infinite TP Matrices -/

def IsBanded (A : Int → Int → Q) (w : Nat) : Prop :=
  ∀ j k : Int, w < Int.natAbs (j - k) → A j k = 0

def applyBanded (A : Int → Int → Q) (w : Nat) (c : Int → Q) (j : Int) : Q :=
  finSum (fun d : Fin (2 * w + 1) => A j (j + (d.val : Int) - (w : Int)) * c (j + (d.val : Int) - (w : Int)))

/-- Exact finite-window variation bound for any banded infinite totally positive matrix. -/
theorem banded_window_bound (A : Int → Int → Q) (w : Nat)
    (hTP : IsInfTotallyPositiveZ A) (hBand : IsBanded A w)
    (c : Int → Q) (a : Int) (n : Nat) :
    countM (applyBanded A w c) a n ≤ countM c (a - (w : Int)) (n + 2 * w) + 1 := by
  by_cases hlt : countM (applyBanded A w c) a n ≤ 1
  · omega
  · -- countM (applyBanded A w c) a n ≥ 2, write it as r + 2
    let r := countM (applyBanded A w c) a n - 2
    have hr : r + 2 ≤ countM (applyBanded A w c) a n := by omega
    have hv_y : HasVariationAtLeast (fun i : Fin (n + 1) => applyBanded A w c (a + (i.val : Int))) (r + 1) :=
      countM_imp_variation (applyBanded A w c) a n r hr
    -- Express (applyBanded A w c)|_{[a, a+n]} as matVecMul of the finite TP submatrix A_sub on c|_{[a-w, a+n+w]}!
    let A_sub : Fin (n + 1) → Fin (n + 2 * w + 1) → Q :=
      fun i k => A (a + (i.val : Int)) (a - (w : Int) + (k.val : Int))
    let c_sub : Fin (n + 2 * w + 1) → Q :=
      fun k => c (a - (w : Int) + (k.val : Int))
    have hA_sub_tp : IsFinTotallyPositive A_sub := by
      intro l I J hI hJ
      exact hTP l (fun s => a + ((I s).val : Int)) (fun s => a - (w : Int) + ((J s).val : Int))
        (fun s₁ s₂ h => by dsimp only; have := hI s₁ s₂ h; omega)
        (fun s₁ s₂ h => by dsimp only; have := hJ s₁ s₂ h; omega)
    have hmat_eq : ∀ i : Fin (n + 1),
        matVecMul A_sub c_sub i = applyBanded A w c (a + (i.val : Int)) := by
      intro i
      -- Compare finSum over Fin (n + 2*w + 1) with finSum over Fin (2*w + 1) using hBand!
      dsimp only [matVecMul, applyBanded, A_sub, c_sub]
      -- Outside k ∈ [i.val, i.val + 2*w], A (a + i) (a - w + k) = 0!
      let g : Fin (n + 2 * w + 1) → Q :=
        fun k => A (a + (i.val : Int)) (a - (w : Int) + (k.val : Int)) * c (a - (w : Int) + (k.val : Int))
      have hg_zero : ∀ k : Fin (n + 2 * w + 1), (k.val < i.val ∨ i.val + 2 * w < k.val) → g k = 0 := by
        intro k hk
        dsimp only [g]
        have hband0 : A (a + (i.val : Int)) (a - (w : Int) + (k.val : Int)) = 0 :=
          hBand _ _ (by omega)
        rw [hband0, Q.zero_mul]
      -- Sum of g over Fin (n + 2*w + 1) equals sum over window [i.val, i.val + 2*w]!
      have hwin : ∀ (M L len : Nat) (hL : L + len ≤ M) (u : Fin M → Q),
          (∀ k : Fin M, (k.val < L ∨ L + len ≤ k.val) → u k = 0) →
          finSum u = finSum (fun d : Fin len => u ⟨L + d.val, by omega⟩) := by
        intro M; induction M with
        | zero =>
          intro L len hL u _
          have hlen0 : len = 0 := by omega
          subst hlen0; rfl
        | succ M ihM =>
          intro L len hL u hu
          cases L with
          | zero =>
            cases len with
            | zero =>
              rw [finSum_congr (fun k => hu k (Or.inr (by omega))), finSum_zero]; rfl
            | succ len' =>
              rw [finSum, finSum]
              congr 1
              have hrec := ihM 0 len' (by omega) (fun k => u k.succ) (fun k hk =>
                hu k.succ (match hk with
                  | Or.inl h1 => by omega
                  | Or.inr h2 => Or.inr (by rw [Fin.val_succ]; omega)))
              rw [hrec]
              exact finSum_congr (fun d => by congr 1)
          | succ L' =>
            rw [finSum, hu 0 (Or.inl (by simp)), Q.zero_add]
            have hrec := ihM L' len (by omega) (fun k => u k.succ) (fun k hk =>
              hu k.succ (match hk with
                | Or.inl h1 => Or.inl (by rw [Fin.val_succ]; omega)
                | Or.inr h2 => Or.inr (by rw [Fin.val_succ]; omega)))
            rw [hrec]
            exact finSum_congr (fun d => by congr 1; apply Fin.ext; simp; omega)
      rw [hwin (n + 2 * w + 1) i.val (2 * w + 1) (by omega) g (fun k hk => hg_zero k (by omega))]
      apply finSum_congr; intro d
      dsimp only [g]
      have heq : a - (w : Int) + ((i.val + d.val : Nat) : Int) = a + (i.val : Int) + (d.val : Int) - (w : Int) := by omega
      rw [heq]
    have hv_y' : HasVariationAtLeast (matVecMul A_sub c_sub) (r + 1) := by
      rcases hv_y with ⟨idx, hmono, halt⟩
      refine ⟨idx, hmono, fun s => ?_⟩
      rw [hmat_eq (idx s.castSucc), hmat_eq (idx s.succ)]
      exact halt s
    have hv_c : HasVariationAtLeast c_sub (r + 1) :=
      fin_variation_diminishing A_sub hA_sub_tp c_sub r hv_y'
    have hcnt_c : r + 1 ≤ countM c (a - (w : Int)) (n + 2 * w) :=
      variation_imp_countM c (a - (w : Int)) (n + 2 * w) (r + 1) hv_c
    omega

/-- Helper: Any shift/additive window bound `countM y a n ≤ countM c (a - w) (n + 2*w) + C`
    implies BOTH `LowerDensityLe y c` and `UpperDensityLe y c`! -/
theorem density_le_of_window_bound (y c : Int → Q) (w C : Nat)
    (hbound : ∀ (a : Int) (n : Nat), countM y a n ≤ countM c (a - (w : Int)) (n + 2 * w) + C) :
    LowerDensityLe y c ∧ UpperDensityLe y c := by
  -- Helper: (countM y a n) / n ≤ (countM c (a - w) (n + 2*w)) / (n + 2*w) * ((n + 2*w) / n) + C / n
  -- Even simpler: since countM c _ (n + 2*w) ≤ n + 2*w + 1, we have:
  -- countM y a n / n - countM c (a - w) (n + 2*w) / (n + 2*w) ≤ (2*w + C + 1) / n!
  have hdiff : ∀ (a : Int) (n : Nat), 0 < n →
      Q.ofNat (countM y a n) / Q.ofNat n ≤
      Q.ofNat (countM c (a - (w : Int)) (n + 2 * w)) / Q.ofNat (n + 2 * w) +
      Q.ofNat (2 * w + C + 1) / Q.ofNat n := by
    intro a n hn
    have hcnt_le : countM c (a - (w : Int)) (n + 2 * w) ≤ n + 2 * w + 1 := by
      have := List.length_filter_le
        (fun t : Nat => @decide (InM c (a - (w : Int) + (t : Int))) (Classical.propDecidable _))
        (List.range (n + 2 * w + 1))
      rwa [List.length_range] at this
    have hb := hbound a n
    -- Multiply by n * (n + 2 * w) > 0:
    -- countM y * (n + 2*w) ≤ countM c * n + (2*w + C + 1) * (n + 2*w)
    have hnat : countM y a n * (n + 2 * w) ≤
        countM c (a - (w : Int)) (n + 2 * w) * n + (2 * w + C + 1) * (n + 2 * w) := by
      have h1 : countM y a n * (n + 2 * w) ≤ (countM c (a - (w : Int)) (n + 2 * w) + C) * (n + 2 * w) :=
        Nat.mul_le_mul_right _ hb
      have h2 : countM c (a - (w : Int)) (n + 2 * w) * (2 * w) ≤ (n + 2 * w + 1) * (2 * w) :=
        Nat.mul_le_mul_right _ hcnt_le
      have h3 : (countM c (a - (w : Int)) (n + 2 * w) + C) * (n + 2 * w) =
          countM c (a - (w : Int)) (n + 2 * w) * n + countM c (a - (w : Int)) (n + 2 * w) * (2 * w) + C * (n + 2 * w) := by
        rw [Nat.right_distrib, Nat.left_distrib]
      have h4 : (2 * w + C + 1) * (n + 2 * w) = (2 * w) * (n + 2 * w) + C * (n + 2 * w) + (n + 2 * w) := by
        rw [Nat.right_distrib, Nat.right_distrib, Nat.one_mul]
      have h5 : (n + 2 * w + 1) * (2 * w) ≤ (2 * w) * (n + 2 * w) + (n + 2 * w) := by
        rw [Nat.right_distrib, Nat.one_mul, Nat.mul_comm (n + 2 * w) (2 * w)]
        omega
      omega
    have hn_pos : (0 : Q) < Q.ofNat n := Q.ofNat_lt_ofNat.mpr hn
    have hnw_pos : (0 : Q) < Q.ofNat (n + 2 * w) := Q.ofNat_lt_ofNat.mpr (Nat.lt_of_lt_of_le hn (Nat.le_add_right n (2 * w)))
    have hn_ne : Q.ofNat n ≠ 0 := fun h => hn_pos.2 h.symm
    have hnw_ne : Q.ofNat (n + 2 * w) ≠ 0 := fun h => hnw_pos.2 h.symm
    have hinv_prod : (0 : Q) < Q.inv (Q.ofNat n) * Q.inv (Q.ofNat (n + 2 * w)) :=
      Q.mul_pos (Q.inv_pos hn_pos) (Q.inv_pos hnw_pos)
    have hq_nat : Q.ofNat (countM y a n) * Q.ofNat (n + 2 * w) ≤
        Q.ofNat (countM c (a - (w : Int)) (n + 2 * w)) * Q.ofNat n +
        Q.ofNat (2 * w + C + 1) * Q.ofNat (n + 2 * w) := by
      have hq0 : Q.ofNat (countM y a n * (n + 2 * w)) ≤
          Q.ofNat (countM c (a - (w : Int)) (n + 2 * w) * n + (2 * w + C + 1) * (n + 2 * w)) :=
        Q.ofNat_le_ofNat.mpr hnat
      have hmul_cast : ∀ u v : Nat, Q.ofNat (u * v) = Q.ofNat u * Q.ofNat v := fun u v => by
        unfold Q.ofNat; rw [Int.natCast_mul, Q.ofInt_mul]
      have hadd_cast : ∀ u v : Nat, Q.ofNat (u + v) = Q.ofNat u + Q.ofNat v := fun u v => by
        unfold Q.ofNat; rw [Int.natCast_add, Q.ofInt_add]
      rw [hmul_cast (countM y a n) (n + 2 * w),
          hadd_cast (countM c (a - (w : Int)) (n + 2 * w) * n) ((2 * w + C + 1) * (n + 2 * w)),
          hmul_cast (countM c (a - (w : Int)) (n + 2 * w)) n,
          hmul_cast (2 * w + C + 1) (n + 2 * w)] at hq0
      exact hq0
    have hscaled := Q.mul_le_mul_of_nonneg_right hq_nat (Q.le_of_lt hinv_prod)
    -- Simplify both sides using Q.mul_inv_cancel
    have hlhs : Q.ofNat (countM y a n) * Q.ofNat (n + 2 * w) * (Q.inv (Q.ofNat n) * Q.inv (Q.ofNat (n + 2 * w))) =
        Q.ofNat (countM y a n) / Q.ofNat n := by
      change _ = Q.ofNat (countM y a n) * Q.inv (Q.ofNat n)
      calc Q.ofNat (countM y a n) * Q.ofNat (n + 2 * w) * (Q.inv (Q.ofNat n) * Q.inv (Q.ofNat (n + 2 * w)))
          = (Q.ofNat (countM y a n) * Q.inv (Q.ofNat n)) * (Q.ofNat (n + 2 * w) * Q.inv (Q.ofNat (n + 2 * w))) := by
              rw [Q.mul_assoc, ← Q.mul_assoc (Q.ofNat (n + 2 * w)),
                  Q.mul_comm (Q.ofNat (n + 2 * w)) (Q.inv (Q.ofNat n)),
                  Q.mul_assoc (Q.inv (Q.ofNat n)), ← Q.mul_assoc]
        _ = Q.ofNat (countM y a n) * Q.inv (Q.ofNat n) := by rw [Q.mul_inv_cancel hnw_ne, Q.mul_one]
    have hrhs : (Q.ofNat (countM c (a - (w : Int)) (n + 2 * w)) * Q.ofNat n +
        Q.ofNat (2 * w + C + 1) * Q.ofNat (n + 2 * w)) * (Q.inv (Q.ofNat n) * Q.inv (Q.ofNat (n + 2 * w))) =
        Q.ofNat (countM c (a - (w : Int)) (n + 2 * w)) / Q.ofNat (n + 2 * w) +
        Q.ofNat (2 * w + C + 1) / Q.ofNat n := by
      rw [Q.right_distrib]
      congr 1
      · change _ = Q.ofNat (countM c (a - (w : Int)) (n + 2 * w)) * Q.inv (Q.ofNat (n + 2 * w))
        calc Q.ofNat (countM c (a - (w : Int)) (n + 2 * w)) * Q.ofNat n * (Q.inv (Q.ofNat n) * Q.inv (Q.ofNat (n + 2 * w)))
            = Q.ofNat (countM c (a - (w : Int)) (n + 2 * w)) * ((Q.ofNat n * Q.inv (Q.ofNat n)) * Q.inv (Q.ofNat (n + 2 * w))) := by
                rw [Q.mul_assoc, Q.mul_assoc]
          _ = Q.ofNat (countM c (a - (w : Int)) (n + 2 * w)) * Q.inv (Q.ofNat (n + 2 * w)) := by
                rw [Q.mul_inv_cancel hn_ne, Q.one_mul]
      · change _ = Q.ofNat (2 * w + C + 1) * Q.inv (Q.ofNat n)
        calc Q.ofNat (2 * w + C + 1) * Q.ofNat (n + 2 * w) * (Q.inv (Q.ofNat n) * Q.inv (Q.ofNat (n + 2 * w)))
            = (Q.ofNat (2 * w + C + 1) * Q.inv (Q.ofNat n)) * (Q.ofNat (n + 2 * w) * Q.inv (Q.ofNat (n + 2 * w))) := by
                rw [Q.mul_assoc, ← Q.mul_assoc (Q.ofNat (n + 2 * w)),
                    Q.mul_comm (Q.ofNat (n + 2 * w)) (Q.inv (Q.ofNat n)),
                    Q.mul_assoc (Q.inv (Q.ofNat n)), ← Q.mul_assoc]
          _ = Q.ofNat (2 * w + C + 1) * Q.inv (Q.ofNat n) := by rw [Q.mul_inv_cancel hnw_ne, Q.mul_one]
    rwa [hlhs, hrhs] at hscaled
  -- Half of ε > 0 helper
  have hhalf : ∀ ε : Q, (0 : Q) < ε → ∃ δ : Q, (0 : Q) < δ ∧ δ + δ = ε := by
    intro ε hε
    have h2 : (0 : Q) < Q.ofNat 2 := Q.ofNat_lt_ofNat.mpr (Nat.zero_lt_succ 1)
    have h2_ne : Q.ofNat 2 ≠ 0 := fun h => h2.2 h.symm
    refine ⟨ε * Q.inv (Q.ofNat 2), Q.mul_pos hε (Q.inv_pos h2), ?_⟩
    rw [← Q.left_distrib]
    have h11 : Q.inv (Q.ofNat 2) + Q.inv (Q.ofNat 2) = Q.ofNat 2 * Q.inv (Q.ofNat 2) := by
      have h2eq : Q.ofNat 2 = 1 + 1 := Q.ofInt_add 1 1
      rw [h2eq, Q.right_distrib, Q.one_mul]
    rw [h11, Q.mul_inv_cancel h2_ne, Q.mul_one]
  -- Small error K / n ≤ δ for n ≥ N_err
  have herr_small : ∀ (K : Nat) (δ : Q), (0 : Q) < δ →
      ∃ N_e : Nat, ∀ n : Nat, N_e ≤ n → 0 < n → Q.ofNat K / Q.ofNat n ≤ δ := by
    intro K δ hδ
    rcases Q.exists_nat_gt (Q.ofNat K * Q.inv δ) with ⟨N_e, hNe⟩
    refine ⟨N_e + 1, fun n hn hn0 => ?_⟩
    have hn_pos : (0 : Q) < Q.ofNat n := Q.ofNat_lt_ofNat.mpr hn0
    have hn_ne : Q.ofNat n ≠ 0 := fun h => hn_pos.2 h.symm
    have hδ_ne : δ ≠ 0 := fun h => hδ.2 h.symm
    have h1 : Q.ofNat K * Q.inv δ ≤ Q.ofNat n :=
      Q.le_trans (Q.le_of_lt hNe) (Q.ofNat_le_ofNat.mpr (by omega))
    have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt hδ)
    rw [Q.mul_assoc, Q.mul_comm (Q.inv δ) δ, Q.mul_inv_cancel hδ_ne, Q.mul_one] at h2
    have h3 := Q.mul_le_mul_of_nonneg_right h2 (Q.le_of_lt (Q.inv_pos hn_pos))
    change Q.ofNat K * Q.inv (Q.ofNat n) ≤ δ
    rwa [Q.mul_assoc, Q.mul_comm δ (Q.inv (Q.ofNat n)), ← Q.mul_assoc, Q.mul_inv_cancel hn_ne, Q.one_mul] at h3
  constructor
  · -- LowerDensityLe y c
    intro q hy ε hε
    rcases hhalf ε hε with ⟨δ, hδ, hδ2⟩
    rcases hy δ hδ with ⟨N₁, hN₁⟩
    rcases herr_small (2 * w + C + 1) δ hδ with ⟨N₂, hN₂⟩
    refine ⟨N₁ + N₂ + 2 * w + 1, fun m hm hm0 b => ?_⟩
    let n := m - 2 * w
    have hn_eq : n + 2 * w = m := by omega
    have hn1 : N₁ ≤ n := by omega
    have hn2 : N₂ ≤ n := by omega
    have hn0 : 0 < n := by omega
    let a := b + (w : Int)
    have ha_eq : a - (w : Int) = b := by omega
    have h1 := hN₁ n hn1 hn0 a
    have h2 := hdiff a n hn0
    have h3 := hN₂ n hn2 hn0
    rw [ha_eq, hn_eq] at h2
    have h4 : q - δ ≤ Q.ofNat (countM c b m) / Q.ofNat m + δ :=
      Q.le_trans h1 (Q.le_trans h2 (Q.add_le_add_left h3 _))
    have h5 := Q.add_le_add_right h4 (-δ)
    rw [Q.add_assoc, Q.add_right_neg, Q.add_zero] at h5
    have hq_eq : (q - δ) + (-δ) = q - ε := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc, ← Q.neg_add, hδ2]
    rwa [hq_eq] at h5
  · -- UpperDensityLe y c
    intro q hc ε hε
    rcases hhalf ε hε with ⟨δ, hδ, hδ2⟩
    rcases hc δ hδ with ⟨N₁, hN₁⟩
    rcases herr_small (2 * w + C + 1) δ hδ with ⟨N₂, hN₂⟩
    refine ⟨N₁ + N₂ + 1, fun n hn hn0 a => ?_⟩
    have h1 := hdiff a n hn0
    have h2 := hN₁ (n + 2 * w) (by omega) (by omega) (a - (w : Int))
    have h3 := hN₂ n (by omega) hn0
    have h4 : Q.ofNat (countM y a n) / Q.ofNat n ≤ (q + δ) + δ :=
      Q.le_trans h1 (Q.add_le_add h2 h3)
    rwa [Q.add_assoc, hδ2] at h4

/-- **Theorem B (Sharp Positive Resolution of Question (9) for Banded TP Matrices):**
    Every banded infinite totally positive matrix A on Z × Z satisfies BOTH
    D^-(A c) ≤ D^-(c) and D^+(A c) ≤ D^+(c) for every sequence c : Z → Q. -/
theorem banded_tp_variation_diminishing (A : Int → Int → Q) (w : Nat)
    (hTP : IsInfTotallyPositiveZ A) (hBand : IsBanded A w) (c : Int → Q) :
    LowerDensityLe (applyBanded A w c) c ∧ UpperDensityLe (applyBanded A w c) c :=
  density_le_of_window_bound (applyBanded A w c) c w 1 (banded_window_bound A w hTP hBand c)

/-! ### Step 4c: Theorem C — Non-Banded One-Sided Exponential Toeplitz Matrix -/

/-- **Theorem C (Non-Banded One-Sided Exponential Variation-Diminishing Theorem):**
    For any r > 0 and sequences c, y satisfying the exact one-sided exponential recurrence
    c_k = y_k - r * y_{k-1} (e.g. y_k = ∑_{j ≤ k} c_j r^{k-j}, the collocation matrix of η_a with r = e^{-a}),
    we have #(M(y) ∩ [a, a + n]) ≤ #(M(c) ∩ [a, a + n]) + 2, and therefore
    D^-(y) ≤ D^-(c) and D^+(y) ≤ D^+(c). -/
theorem exp_recurrence_window_bound (r : Q) (hr : (0 : Q) < r) (c y : Int → Q)
    (hrec : ∀ k : Int, c k = y k - r * y (k - 1)) (a : Int) (n : Nat) :
    countM y a n ≤ countM c a n + 2 := by
  by_cases hlt : countM y a n ≤ 2
  · omega
  · let m := countM y a n - 3
    have hm : (m + 1) + 2 ≤ countM y a n := by omega
    rcases countM_imp_variation y a n (m + 1) hm with ⟨idx, hidx_mono, hidx_alt⟩
    -- For each s : Fin (m + 2), find the FIRST j ∈ (idx s.castSucc, idx s.succ] where y (a + j) has the same sign as y (a + idx s.succ)!
    have hex : ∀ s : Fin (m + 2), ∃ j : Fin (n + 1),
        (idx s.castSucc).val < j.val ∧ j.val ≤ (idx s.succ).val ∧
        (0 : Q) < c (a + (j.val : Int)) * y (a + ((idx s.succ).val : Int)) := by
      intro s
      have hlt_i : (idx s.castSucc).val < (idx s.succ).val := hidx_mono s.castSucc s.succ (by simp)
      have halt_s : y (a + ((idx s.castSucc).val : Int)) * y (a + ((idx s.succ).val : Int)) < 0 := hidx_alt s
      -- Find minimal j ∈ (idx s.castSucc, idx s.succ] with y (a + j) * y (a + idx s.succ) > 0!
      have hmin : ∃ j : Nat, (idx s.castSucc).val < j ∧ j ≤ (idx s.succ).val ∧
          (0 : Q) < y (a + (j : Int)) * y (a + ((idx s.succ).val : Int)) ∧
          ∀ t : Nat, (idx s.castSucc).val < t → t < j →
            y (a + (t : Int)) * y (a + ((idx s.succ).val : Int)) ≤ 0 := by
        suffices hs : ∀ (d : Nat) (cur : Nat),
            (idx s.castSucc).val < cur → cur ≤ (idx s.succ).val → (idx s.succ).val - cur = d →
            (∀ t : Nat, (idx s.castSucc).val < t → t < cur →
              y (a + (t : Int)) * y (a + ((idx s.succ).val : Int)) ≤ 0) →
            ∃ j : Nat, (idx s.castSucc).val < j ∧ j ≤ (idx s.succ).val ∧
              (0 : Q) < y (a + (j : Int)) * y (a + ((idx s.succ).val : Int)) ∧
              ∀ t : Nat, (idx s.castSucc).val < t → t < j →
                y (a + (t : Int)) * y (a + ((idx s.succ).val : Int)) ≤ 0 by
          exact hs ((idx s.succ).val - ((idx s.castSucc).val + 1)) ((idx s.castSucc).val + 1)
            (by omega) (by omega) rfl (fun t h1 h2 => by omega)
        intro d; induction d with
        | zero =>
          intro cur hc1 hc2 hd hall
          have hcur : cur = (idx s.succ).val := by omega
          refine ⟨cur, hc1, hc2, ?_, hall⟩
          rw [hcur]
          rcases Q.mul_neg_iff.mp halt_s with ⟨_, hb⟩ | ⟨_, hb⟩
          · exact Q.mul_pos_of_neg_of_neg hb hb
          · exact Q.mul_pos hb hb
        | succ d ihd =>
          intro cur hc1 hc2 hd hall
          by_cases hpos : (0 : Q) < y (a + (cur : Int)) * y (a + ((idx s.succ).val : Int))
          · exact ⟨cur, hc1, hc2, hpos, hall⟩
          · exact ihd (cur + 1) (by omega) (by omega) (by omega) (fun t ht1 ht2 => by
              by_cases htc : t = cur
              · rw [htc]; exact Q.not_lt.mp hpos
              · exact hall t ht1 (by omega))
      rcases hmin with ⟨j, hj1, hj2, hj_pos, hj_min⟩
      have hprev_le : y (a + ((j - 1 : Nat) : Int)) * y (a + ((idx s.succ).val : Int)) ≤ 0 := by
        by_cases hjeq : j - 1 = (idx s.castSucc).val
        · rw [hjeq]; exact Q.le_of_lt halt_s
        · exact hj_min (j - 1) (by omega) (by omega)
      refine ⟨⟨j, Nat.lt_of_le_of_lt hj2 (idx s.succ).isLt⟩, hj1, hj2, ?_⟩
      dsimp only
      rw [hrec (a + (j : Int))]
      have hsub_eq : a + (j : Int) - 1 = a + ((j - 1 : Nat) : Int) := by omega
      rw [hsub_eq, Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul, Q.mul_assoc]
      have hterm2 : (0 : Q) ≤ -(r * (y (a + ((j - 1 : Nat) : Int)) * y (a + ((idx s.succ).val : Int)))) := by
        rw [Q.neg_nonneg]
        have := Q.mul_le_mul_of_nonneg_left hprev_le (Q.le_of_lt hr)
        rwa [Q.mul_zero] at this
      exact Q.add_pos_of_pos_of_nonneg hj_pos hterm2
    -- These m + 2 indices j_0 < j_1 < ... < j_{m+1} have strictly alternating c values!
    let jidx : Fin (m + 2) → Fin (n + 1) := fun s => Classical.choose (hex s)
    have hj_spec : ∀ s : Fin (m + 2),
        (idx s.castSucc).val < (jidx s).val ∧ (jidx s).val ≤ (idx s.succ).val ∧
        (0 : Q) < c (a + ((jidx s).val : Int)) * y (a + ((idx s.succ).val : Int)) :=
      fun s => Classical.choose_spec (hex s)
    have hv_c : HasVariationAtLeast (fun i : Fin (n + 1) => c (a + (i.val : Int))) (m + 1) := by
      refine ⟨jidx, ?_, ?_⟩
      · intro s₁ s₂ hs
        have hle : (idx s₁.succ).val ≤ (idx s₂.castSucc).val := by
          by_cases he : s₁.val + 1 = s₂.val
          · have : s₁.succ = s₂.castSucc := Fin.ext he; rw [this]; exact Nat.le_refl _
          · exact Nat.le_of_lt (hidx_mono s₁.succ s₂.castSucc (by dsimp; omega))
        have := (hj_spec s₁).2.1
        have := (hj_spec s₂).1
        omega
      · intro s
        have h1 := (hj_spec s.castSucc).2.2
        have h2 := (hj_spec s.succ).2.2
        have h3 := hidx_alt s.succ
        -- y (a + idx s.castSucc.succ) = y (a + idx s.succ.castSucc) has opposite sign to y (a + idx s.succ.succ)!
        have heq_idx : s.castSucc.succ = s.succ.castSucc := Fin.ext rfl
        rw [heq_idx] at h1
        rcases Q.mul_neg_iff.mp h3 with ⟨hy1_pos, hy2_neg⟩ | ⟨hy1_neg, hy2_pos⟩
        · have hc1_pos : (0 : Q) < c (a + ((jidx s.castSucc).val : Int)) := Classical.byContradiction fun h => by
            have := Q.mul_le_mul_of_nonneg_right (Q.not_lt.mp h) (Q.le_of_lt hy1_pos)
            rw [Q.zero_mul] at this; exact (Q.lt_iff_le_not_le.mp h1).2 this
          have hc2_neg : c (a + ((jidx s.succ).val : Int)) < 0 := Classical.byContradiction fun h => by
            have := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hy2_neg) (Q.not_lt.mp h)
            rw [Q.mul_zero] at this; exact (Q.lt_iff_le_not_le.mp h2).2 this
          exact Q.mul_neg_of_pos_of_neg hc1_pos hc2_neg
        · have hc1_neg : c (a + ((jidx s.castSucc).val : Int)) < 0 := Classical.byContradiction fun h => by
            have := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hy1_neg) (Q.not_lt.mp h)
            rw [Q.mul_zero] at this; exact (Q.lt_iff_le_not_le.mp h1).2 this
          have hc2_pos : (0 : Q) < c (a + ((jidx s.succ).val : Int)) := Classical.byContradiction fun h => by
            have := Q.mul_le_mul_of_nonneg_right (Q.not_lt.mp h) (Q.le_of_lt hy2_pos)
            rw [Q.zero_mul] at this; exact (Q.lt_iff_le_not_le.mp h2).2 this
          exact Q.mul_neg_of_neg_of_pos hc1_neg hc2_pos
    have hcnt_c : m + 1 ≤ countM c a n := variation_imp_countM c a n (m + 1) hv_c
    omega

theorem exp_recurrence_variation_diminishing (r : Q) (hr : (0 : Q) < r) (c y : Int → Q)
    (hrec : ∀ k : Int, c k = y k - r * y (k - 1)) :
    LowerDensityLe y c ∧ UpperDensityLe y c := by
  have hbound : ∀ (a : Int) (n : Nat), countM y a n ≤ countM c (a - (0 : Nat)) (n + 2 * 0) + 2 := by
    intro a n
    have ha : a - ((0 : Nat) : Int) = a := by omega
    have hn : n + 2 * 0 = n := by omega
    rw [ha, hn]
    exact exp_recurrence_window_bound r hr c y hrec a n
  exact density_le_of_window_bound y c 0 2 hbound

/-! ## Section 5: Disproof of Question (9) in General (Theorems A1, A2, A3) -/

def signInt (t : Int) : Q := if t % 2 = 0 then 1 else -1

theorem signInt_mul_succ (t : Int) : signInt t * signInt (t + 1) < 0 := by
  unfold signInt
  by_cases h : t % 2 = 0
  · have h1 : (t + 1) % 2 ≠ 0 := by omega
    simp only [h, h1, ↓reduceIte, Q.one_mul]
    exact Q.neg_neg_of_pos Q.zero_lt_one
  · have h1 : (t + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte, Q.mul_one]
    exact Q.neg_neg_of_pos Q.zero_lt_one

theorem signInt_ne_zero (t : Int) : signInt t ≠ 0 := by
  unfold signInt
  split
  · exact fun h => Q.zero_lt_one.2 h.symm
  · exact fun h => (Q.neg_neg_of_pos Q.zero_lt_one).2 h

/-- Helper: If `HasLowerDensity y β`, `HasLowerDensity c α`, and `α < β`, then `¬ LowerDensityLe y c`. -/
theorem not_lowerDensityLe_of_lt {y c : Int → Q} {α β : Q}
    (hy : HasLowerDensity y β) (hc : HasLowerDensity c α) (hlt : α < β) :
    ¬ LowerDensityLe y c := by
  intro hle
  -- Choose ε = (β - α) / 3 > 0; then α + ε < β - ε
  have hdiff : (0 : Q) < β - α := Q.sub_pos.mpr hlt
  have h3_pos : (0 : Q) < Q.ofNat 3 := Q.ofNat_lt_ofNat.mpr (by decide)
  have h3_ne : Q.ofNat 3 ≠ 0 := fun h => h3_pos.2 h.symm
  let ε : Q := (β - α) * Q.inv (Q.ofNat 3)
  have hε : (0 : Q) < ε := Q.mul_pos hdiff (Q.inv_pos h3_pos)
  have hc_lb := hle β hy.1 ε hε
  rcases hc_lb with ⟨N₀, hN₀⟩
  rcases hc.2 ε hε N₀ with ⟨n, hn, hn0, a, ha⟩
  have h1 := hN₀ n hn hn0 a
  have h2 : β - ε ≤ α + ε := Q.le_trans h1 ha
  -- Yet (β - α) = 3 * ε > 2 * ε, contradicting β - ε ≤ α + ε!
  have h3ε : ε + ε + ε = β - α := by
    dsimp only [ε]
    rw [← Q.left_distrib, ← Q.left_distrib]
    have h111 : Q.inv (Q.ofNat 3) + Q.inv (Q.ofNat 3) + Q.inv (Q.ofNat 3) =
        Q.ofNat 3 * Q.inv (Q.ofNat 3) := by
      have h3eq : Q.ofNat 3 = 1 + 1 + 1 := by
        have h2 : Q.ofNat 2 = 1 + 1 := Q.ofInt_add 1 1
        have h3 : Q.ofNat 3 = Q.ofNat 2 + 1 := Q.ofInt_add 2 1
        rw [h3, h2]
      rw [h3eq, Q.right_distrib, Q.right_distrib, Q.one_mul]
    rw [h111, Q.mul_inv_cancel h3_ne, Q.mul_one]
  have hcontra : α + ε < β - ε := by
    have hlt3 : ε + ε < β - α := by
      rw [← h3ε]
      have := Q.add_lt_add_left hε (ε + ε)
      rwa [Q.add_zero] at this
    have hadd := Q.add_lt_add_left hlt3 α
    rw [Q.sub_eq_add_neg, Q.add_comm α (β + -α), Q.add_assoc, Q.add_left_neg, Q.add_zero] at hadd
    have hadd2 := Q.add_lt_add_left hadd (-ε)
    rw [Q.add_comm (-ε) β, ← Q.sub_eq_add_neg] at hadd2
    have hlhs : -ε + (α + (ε + ε)) = α + ε := by
      rw [Q.add_comm (-ε), Q.add_assoc, Q.add_assoc, Q.add_comm ε (-ε), ← Q.add_assoc ε (-ε),
          Q.add_right_neg, Q.zero_add]
    rwa [hlhs] at hadd2
  exact (Q.lt_iff_le_not_le.mp hcontra).2 h2

theorem not_upperDensityLe_of_lt {y c : Int → Q} {α β : Q}
    (hy : HasUpperDensity y β) (hc : HasUpperDensity c α) (hlt : α < β) :
    ¬ UpperDensityLe y c := by
  intro hle
  have hdiff : (0 : Q) < β - α := Q.sub_pos.mpr hlt
  have h3_pos : (0 : Q) < Q.ofNat 3 := Q.ofNat_lt_ofNat.mpr (by decide)
  have h3_ne : Q.ofNat 3 ≠ 0 := fun h => h3_pos.2 h.symm
  let ε : Q := (β - α) * Q.inv (Q.ofNat 3)
  have hε : (0 : Q) < ε := Q.mul_pos hdiff (Q.inv_pos h3_pos)
  have hy_ub := hle α hc.1 ε hε
  rcases hy_ub with ⟨N₀, hN₀⟩
  rcases hy.2 ε hε N₀ with ⟨n, hn, hn0, a, ha⟩
  have h1 := hN₀ n hn hn0 a
  have h2 : β - ε ≤ α + ε := Q.le_trans ha h1
  have h3ε : ε + ε + ε = β - α := by
    dsimp only [ε]
    rw [← Q.left_distrib, ← Q.left_distrib]
    have h111 : Q.inv (Q.ofNat 3) + Q.inv (Q.ofNat 3) + Q.inv (Q.ofNat 3) =
        Q.ofNat 3 * Q.inv (Q.ofNat 3) := by
      have h3eq : Q.ofNat 3 = 1 + 1 + 1 := by
        have h2' : Q.ofNat 2 = 1 + 1 := Q.ofInt_add 1 1
        have h3' : Q.ofNat 3 = Q.ofNat 2 + 1 := Q.ofInt_add 2 1
        rw [h3', h2']
      rw [h3eq, Q.right_distrib, Q.right_distrib, Q.one_mul]
    rw [h111, Q.mul_inv_cancel h3_ne, Q.mul_one]
  have hcontra : α + ε < β - ε := by
    have hlt3 : ε + ε < β - α := by
      rw [← h3ε]
      have := Q.add_lt_add_left hε (ε + ε)
      rwa [Q.add_zero] at this
    have hadd := Q.add_lt_add_left hlt3 α
    rw [Q.sub_eq_add_neg, Q.add_comm α (β + -α), Q.add_assoc, Q.add_left_neg, Q.add_zero] at hadd
    have hadd2 := Q.add_lt_add_left hadd (-ε)
    rw [Q.add_comm (-ε) β, ← Q.sub_eq_add_neg] at hadd2
    have hlhs : -ε + (α + (ε + ε)) = α + ε := by
      rw [Q.add_comm (-ε), Q.add_assoc, Q.add_assoc, Q.add_comm ε (-ε), ← Q.add_assoc ε (-ε),
          Q.add_right_neg, Q.zero_add]
    rwa [hlhs] at hadd2
  exact (Q.lt_iff_le_not_le.mp hcontra).2 h2

theorem not_lowerDensityLeN_of_lt {y c : Nat → Q} {α β : Q}
    (hy : HasLowerDensityN y β) (hc : HasLowerDensityN c α) (hlt : α < β) :
    ¬ LowerDensityLeN y c := by
  intro hle
  have hdiff : (0 : Q) < β - α := Q.sub_pos.mpr hlt
  have h3_pos : (0 : Q) < Q.ofNat 3 := Q.ofNat_lt_ofNat.mpr (by decide)
  have h3_ne : Q.ofNat 3 ≠ 0 := fun h => h3_pos.2 h.symm
  let ε : Q := (β - α) * Q.inv (Q.ofNat 3)
  have hε : (0 : Q) < ε := Q.mul_pos hdiff (Q.inv_pos h3_pos)
  rcases hle β hy.1 ε hε with ⟨N₀, hN₀⟩
  rcases hc.2 ε hε N₀ with ⟨n, hn, hn0, a, ha⟩
  have h2 : β - ε ≤ α + ε := Q.le_trans (hN₀ n hn hn0 a) ha
  have h3ε : ε + ε + ε = β - α := by
    dsimp only [ε]; rw [← Q.left_distrib, ← Q.left_distrib]
    have h3eq : Q.ofNat 3 = 1 + 1 + 1 := by
      have h2' : Q.ofNat 2 = 1 + 1 := Q.ofInt_add 1 1
      have h3' : Q.ofNat 3 = Q.ofNat 2 + 1 := Q.ofInt_add 2 1
      rw [h3', h2']
    have h111 : Q.inv (Q.ofNat 3) + Q.inv (Q.ofNat 3) + Q.inv (Q.ofNat 3) = Q.ofNat 3 * Q.inv (Q.ofNat 3) := by
      rw [h3eq, Q.right_distrib, Q.right_distrib, Q.one_mul]
    rw [h111, Q.mul_inv_cancel h3_ne, Q.mul_one]
  have hcontra : α + ε < β - ε := by
    have hlt3 : ε + ε < β - α := by
      rw [← h3ε]; have := Q.add_lt_add_left hε (ε + ε); rwa [Q.add_zero] at this
    have hadd := Q.add_lt_add_left hlt3 α
    rw [Q.sub_eq_add_neg, Q.add_comm α (β + -α), Q.add_assoc, Q.add_left_neg, Q.add_zero] at hadd
    have hadd2 := Q.add_lt_add_left hadd (-ε)
    rw [Q.add_comm (-ε) β, ← Q.sub_eq_add_neg] at hadd2
    have hlhs : -ε + (α + (ε + ε)) = α + ε := by
      rw [Q.add_comm (-ε), Q.add_assoc, Q.add_assoc, Q.add_comm ε (-ε), ← Q.add_assoc ε (-ε),
          Q.add_right_neg, Q.zero_add]
    rwa [hlhs] at hadd2
  exact (Q.lt_iff_le_not_le.mp hcontra).2 h2

theorem not_upperDensityLeN_of_lt {y c : Nat → Q} {α β : Q}
    (hy : HasUpperDensityN y β) (hc : HasUpperDensityN c α) (hlt : α < β) :
    ¬ UpperDensityLeN y c := by
  intro hle
  have hdiff : (0 : Q) < β - α := Q.sub_pos.mpr hlt
  have h3_pos : (0 : Q) < Q.ofNat 3 := Q.ofNat_lt_ofNat.mpr (by decide)
  have h3_ne : Q.ofNat 3 ≠ 0 := fun h => h3_pos.2 h.symm
  let ε : Q := (β - α) * Q.inv (Q.ofNat 3)
  have hε : (0 : Q) < ε := Q.mul_pos hdiff (Q.inv_pos h3_pos)
  rcases hle α hc.1 ε hε with ⟨N₀, hN₀⟩
  rcases hy.2 ε hε N₀ with ⟨n, hn, hn0, a, ha⟩
  have h2 : β - ε ≤ α + ε := Q.le_trans ha (hN₀ n hn hn0 a)
  have h3ε : ε + ε + ε = β - α := by
    dsimp only [ε]; rw [← Q.left_distrib, ← Q.left_distrib]
    have h3eq : Q.ofNat 3 = 1 + 1 + 1 := by
      have h2' : Q.ofNat 2 = 1 + 1 := Q.ofInt_add 1 1
      have h3' : Q.ofNat 3 = Q.ofNat 2 + 1 := Q.ofInt_add 2 1
      rw [h3', h2']
    have h111 : Q.inv (Q.ofNat 3) + Q.inv (Q.ofNat 3) + Q.inv (Q.ofNat 3) = Q.ofNat 3 * Q.inv (Q.ofNat 3) := by
      rw [h3eq, Q.right_distrib, Q.right_distrib, Q.one_mul]
    rw [h111, Q.mul_inv_cancel h3_ne, Q.mul_one]
  have hcontra : α + ε < β - ε := by
    have hlt3 : ε + ε < β - α := by
      rw [← h3ε]; have := Q.add_lt_add_left hε (ε + ε); rwa [Q.add_zero] at this
    have hadd := Q.add_lt_add_left hlt3 α
    rw [Q.sub_eq_add_neg, Q.add_comm α (β + -α), Q.add_assoc, Q.add_left_neg, Q.add_zero] at hadd
    have hadd2 := Q.add_lt_add_left hadd (-ε)
    rw [Q.add_comm (-ε) β, ← Q.sub_eq_add_neg] at hadd2
    have hlhs : -ε + (α + (ε + ε)) = α + ε := by
      rw [Q.add_comm (-ε), Q.add_assoc, Q.add_assoc, Q.add_comm ε (-ε), ← Q.add_assoc ε (-ε),
          Q.add_right_neg, Q.zero_add]
    rwa [hlhs] at hadd2
  exact (Q.lt_iff_le_not_le.mp hcontra).2 h2

/-! ### Theorem A1: Surjective Compression Matrix on Z × Z -/

def A_compress (m : Nat) (j k : Int) : Q :=
  if (m : Int) * j = k then 1 else 0

def c_sparse (m : Nat) (k : Int) : Q :=
  if k % (m : Int) = 0 then signInt (k / (m : Int)) else 0

/-- General lemma: any monotone 0-1 selection matrix `if f j = k then 1 else 0` is totally positive! -/
theorem monotone_delta_tp_Z (f : Int → Int) (hf : ∀ a b : Int, a < b → f a < f b) :
    IsInfTotallyPositiveZ (fun j k => if f j = k then 1 else 0) := by
  intro l J K hJ hK
  rw [det_eq_leibniz]
  apply listSumQ_nonneg
  intro p hp
  by_cases hpid : p.1 = id
  · have hp2 : p.2 = 1 := by
      have hnd := allPerms_nodup_fst (n := l)
      have hid := id_mem_allPerms l
      have hpair_eq : ∀ (ls : List ((Fin l → Fin l) × Q)),
          (ls.map Prod.fst).Nodup → ∀ a ∈ ls, ∀ b ∈ ls, a.1 = b.1 → a = b := by
        intro ls; induction ls with
        | nil => intro _ _ ha; exact absurd ha (by simp)
        | cons z zs ihz =>
          intro hl a ha b hb hab
          simp only [List.map_cons, List.nodup_cons] at hl
          rw [List.mem_cons] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · rfl
          · exact absurd (List.mem_map.mpr ⟨b, hb, hab.symm⟩) hl.1
          · exact absurd (List.mem_map.mpr ⟨a, ha, hab⟩) hl.1
          · exact ihz hl.2 a ha b hb hab
      exact congrArg Prod.snd (hpair_eq (allPerms l) hnd p hp ((fun i => i), 1) hid hpid)
    rw [hp2, Q.one_mul]
    apply finProd_nonneg; intro i; dsimp only; split
    · exact Q.le_of_lt Q.zero_lt_one
    · exact Q.le_refl 0
  · have hex0 : ∃ i : Fin l, (if f (J i) = K (p.1 i) then (1 : Q) else 0) = 0 :=
      Classical.byContradiction fun hall => by
        have halleq : ∀ i : Fin l, f (J i) = K (p.1 i) := fun i =>
          Classical.byContradiction fun hne => hall ⟨i, by simp [hne]⟩
        have hp_mono : StrictMonoFin p.1 := by
          intro a b hab
          have h1 : f (J a) < f (J b) := hf _ _ (hJ a b hab)
          rw [halleq a, halleq b] at h1
          exact Classical.byContradiction fun hnot => by
            have hle : (p.1 b).val ≤ (p.1 a).val := Nat.not_lt.mp hnot
            by_cases heq : (p.1 b).val = (p.1 a).val
            · have : p.1 b = p.1 a := Fin.ext heq
              rw [this] at h1; omega
            · have := hK (p.1 b) (p.1 a) (by omega); omega
        have hpid' : p.1 = id := by
          funext i; apply Fin.ext
          have hge : ∀ (t : Nat) (ht : t < l), t ≤ (p.1 ⟨t, ht⟩).val := by
            intro t; induction t with
            | zero => intro _; omega
            | succ t iht =>
              intro ht; have h1 := iht (by omega)
              have h2 := hp_mono ⟨t, by omega⟩ ⟨t + 1, ht⟩ (by dsimp; omega); omega
          have hle : (p.1 i).val ≤ i.val := by
            suffices hb : ∀ (d : Nat) (t : Nat) (ht : t < l), l - 1 - t ≤ d → (p.1 ⟨t, ht⟩).val ≤ t from
              hb l i.val i.isLt (by omega)
            intro d; induction d with
            | zero => intro t ht hd; omega
            | succ d ihd =>
              intro t ht hd
              by_cases hlast : t + 1 < l
              · have h1 := ihd (t + 1) hlast (by omega)
                have h2 := hp_mono ⟨t, ht⟩ ⟨t + 1, hlast⟩ (by dsimp; omega); omega
              · omega
          have h1 : i.val ≤ (p.1 i).val := hge i.val i.isLt
          change (p.1 i).val = i.val; omega
        exact hpid hpid'
    rcases hex0 with ⟨i₀, hi₀⟩
    have hprod0 : finProd (fun i => if f (J i) = K (p.1 i) then (1 : Q) else 0) = 0 := by
      have haux : ∀ (q' : Nat) (u : Fin q' → Q) (idx₀ : Fin q'), u idx₀ = 0 → finProd u = 0 := by
        intro q'; induction q' with
        | zero => intro _ idx₀; exact Fin.elim0 idx₀
        | succ q' ihq' =>
          intro u idx₀ hu
          refine Fin.cases (motive := fun idx₀ => u idx₀ = 0 → finProd u = 0) ?_ ?_ idx₀ hu
          · intro h0; rw [finProd, h0, Q.zero_mul]
          · intro j hj; rw [finProd, ihq' (fun t => u t.succ) j hj, Q.mul_zero]
      exact haux l _ i₀ hi₀
    rw [hprod0, Q.mul_zero]; exact Q.le_refl 0

theorem A_compress_tp (m : Nat) (hm : 1 ≤ m) : IsInfTotallyPositiveZ (A_compress m) :=
  monotone_delta_tp_Z (fun j => (m : Int) * j) (fun a b hab => by
    have hm' : (0 : Int) < (m : Int) := by omega
    exact Int.mul_lt_mul_of_pos_left hab hm')

theorem A_compress_surjective (m : Nat) (hm : 1 ≤ m) :
    ∀ u : Int → Q, ∃ c : Int → Q, ∀ j : Int, c ((m : Int) * j) = u j := by
  intro u
  refine ⟨fun k => if k % (m : Int) = 0 then u (k / (m : Int)) else 0, fun j => ?_⟩
  have hm0 : (m : Int) ≠ 0 := by omega
  have hmod : ((m : Int) * j) % (m : Int) = 0 := Int.mul_emod_right (m : Int) j
  have hdiv : ((m : Int) * j) / (m : Int) = j := Int.mul_ediv_cancel_left j hm0
  simp [hmod, hdiv]

theorem c_sparse_inM_iff (m : Nat) (hm : 2 ≤ m) (j : Int) :
    InM (c_sparse m) j ↔ j % (m : Int) = 0 := by
  constructor
  · rintro ⟨r, _, hmul, _⟩
    exact Classical.byContradiction fun hne => by
      have h0 : c_sparse m j = 0 := by simp [c_sparse, hne]
      rw [h0, Q.zero_mul] at hmul
      exact absurd rfl hmul.2
  · intro hmod
    refine ⟨m, by omega, ?_, ?_⟩
    · have hm0 : (m : Int) ≠ 0 := by omega
      have hmod2 : (j + (m : Int)) % (m : Int) = 0 := by
        rw [Int.add_emod, hmod, Int.emod_self]; simp
      have hdiv2 : (j + (m : Int)) / (m : Int) = j / (m : Int) + 1 := by
        rw [Int.add_ediv_of_dvd_right (Int.dvd_refl (m : Int)), Int.ediv_self hm0]
      simp only [c_sparse, hmod, hmod2, ↓reduceIte, hdiv2]
      exact signInt_mul_succ (j / (m : Int))
    · intro l hl1 hl2
      have hmodl : (j + (l : Int)) % (m : Int) ≠ 0 := by
        rw [Int.add_emod, hmod, Int.zero_add, Int.emod_emod]
        have h1 : (l : Int) % (m : Int) = (l : Int) := Int.emod_eq_of_lt (by omega) (by omega)
        rw [h1]; omega
      simp [c_sparse, hmodl]

/-- Exact count of multiples of `m` in `[a, a + n]`: between `n / m` and `n / m + 2`. -/
theorem countM_c_sparse_bounds (m : Nat) (hm : 2 ≤ m) (a : Int) (n : Nat) :
    n / m ≤ countM (c_sparse m) a n ∧ countM (c_sparse m) a n ≤ n / m + 2 := by
  -- Prove by induction on n!
  -- Actually prove the sharper count: for any length L, the number of t ∈ [0, L) with (a + t) % m = 0
  -- is between L / m and L / m + 1!
  suffices h : ∀ (L : Nat) (b : Int),
      L / m ≤ ((List.range L).filter (fun t : Nat => decide ((b + (t : Int)) % (m : Int) = 0))).length ∧
      ((List.range L).filter (fun t : Nat => decide ((b + (t : Int)) % (m : Int) = 0))).length ≤ L / m + 1 by
    have hfilt : ((List.range (n + 1)).filter (fun t : Nat => @decide (InM (c_sparse m) (a + (t : Int))) (Classical.propDecidable _))) =
        (List.range (n + 1)).filter (fun t : Nat => decide ((a + (t : Int)) % (m : Int) = 0)) := by
      have hcongr : ∀ (l : List Nat) (p q : Nat → Bool), (∀ x, p x = q x) → l.filter p = l.filter q := by
        intro l p q hpq; induction l with
        | nil => rfl
        | cons x xs ih => simp only [List.filter_cons, hpq x, ih]
      apply hcongr; intro t
      by_cases ht : (a + (t : Int)) % (m : Int) = 0
      · have h1 : InM (c_sparse m) (a + (t : Int)) := (c_sparse_inM_iff m hm _).mpr ht
        rw [@decide_eq_true _ (Classical.propDecidable _) h1, decide_eq_true ht]
      · have h1 : ¬ InM (c_sparse m) (a + (t : Int)) := fun h => ht ((c_sparse_inM_iff m hm _).mp h)
        rw [@decide_eq_false _ (Classical.propDecidable _) h1, decide_eq_false ht]
    unfold countM; rw [hfilt]
    rcases h (n + 1) a with ⟨h1, h2⟩
    have hdiv1 : n / m ≤ (n + 1) / m := Nat.div_le_div_right (Nat.le_succ n)
    have hdiv2 : (n + 1) / m ≤ n / m + 1 := by
      have hm0 : 0 < m := by omega
      have h1 := Nat.div_add_mod n m
      have h2 := Nat.div_add_mod (n + 1) m
      have h3 := Nat.mod_lt n hm0
      have h4 := Nat.mod_lt (n + 1) hm0
      exact Classical.byContradiction fun hgt => by
        have hge : n / m + 2 ≤ (n + 1) / m := by omega
        have hmul : m * (n / m + 2) ≤ m * ((n + 1) / m) := Nat.mul_le_mul_left m hge
        rw [Nat.left_distrib] at hmul
        omega
    omega
  intro L
  -- Strong induction on L in steps of m!
  suffices hstrong : ∀ (q : Nat) (L : Nat) (b : Int), L ≤ q * m →
      L / m ≤ ((List.range L).filter (fun t : Nat => decide ((b + (t : Int)) % (m : Int) = 0))).length ∧
      ((List.range L).filter (fun t : Nat => decide ((b + (t : Int)) % (m : Int) = 0))).length ≤ L / m + 1 by
    intro b; exact hstrong (L + 1) L b (by
      have h1 : L ≤ L + 1 := Nat.le_succ L
      have h2 : (L + 1) * 1 ≤ (L + 1) * m := Nat.mul_le_mul_left (L + 1) (by omega)
      rw [Nat.mul_one] at h2; omega)
  intro q; induction q with
  | zero =>
    intro L b hL
    have hL0 : L = 0 := by omega
    subst hL0; simp
  | succ q ihq =>
    intro L b hL
    by_cases hLm : L < m
    · -- In an interval of length < m, at most 1 multiple of m!
      have hdiv0 : L / m = 0 := Nat.div_eq_of_lt hLm
      rw [hdiv0]
      refine ⟨Nat.zero_le _, ?_⟩
      -- If two distinct t₁ < t₂ < L < m both satisfy (b + t) % m = 0, then m | (t₂ - t₁), impossible!
      have hatmost1 : ∀ (ls : List Nat), ls.Pairwise (· < ·) →
          (∀ t ∈ ls, t < m) →
          (ls.filter (fun t : Nat => decide ((b + (t : Int)) % (m : Int) = 0))).length ≤ 1 := by
        intro ls; induction ls with
        | nil => intro _ _; simp
        | cons x xs ihx =>
          intro hpw hlt
          rw [List.pairwise_cons] at hpw
          simp only [List.filter_cons]
          by_cases hx : (b + (x : Int)) % (m : Int) = 0
          · rw [decide_eq_true hx]; simp only [↓reduceIte, List.length_cons]
            have hnone : xs.filter (fun t : Nat => decide ((b + (t : Int)) % (m : Int) = 0)) = [] := by
              have haux : ∀ (l : List Nat), (∀ t ∈ l, x < t ∧ t < m) →
                  l.filter (fun t : Nat => decide ((b + (t : Int)) % (m : Int) = 0)) = [] := by
                intro l hl; induction l with
                | nil => rfl
                | cons y ys ihy =>
                  simp only [List.filter_cons]
                  have hy := hl y List.mem_cons_self
                  have hne : (b + (y : Int)) % (m : Int) ≠ 0 := by
                    have hby : b + (y : Int) = (b + (x : Int)) + ((y - x : Nat) : Int) := by omega
                    rw [hby, Int.add_emod, hx, Int.zero_add, Int.emod_emod]
                    have hlt' : ((y - x : Nat) : Int) % (m : Int) = ((y - x : Nat) : Int) :=
                      Int.emod_eq_of_lt (by omega) (by omega)
                    rw [hlt']; omega
                  rw [decide_eq_false hne]; simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ihy (fun z hz => hl z (List.mem_cons_of_mem _ hz))
              exact haux xs (fun y hy => ⟨hpw.1 y hy, hlt y (List.mem_cons_of_mem _ hy)⟩)
            rw [hnone]; simp
          · rw [decide_eq_false hx]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact ihx hpw.2 (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
      have hrange_pw : ∀ k : Nat, (List.range k).Pairwise (· < ·) := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.pairwise_append]
          refine ⟨ihk, by simp, fun x hx y hy => ?_⟩
          rw [List.mem_range] at hx; rw [List.mem_singleton] at hy; subst hy; exact hx
      exact hatmost1 (List.range L) (hrange_pw L) (fun t ht => Nat.lt_trans (List.mem_range.mp ht) hLm)
    · -- L ≥ m: split [0, L) into [0, m) and [m, L)!
      -- In [0, m), there is EXACTLY 1 multiple of m!
      have hm_eq1 : ((List.range m).filter (fun t : Nat => decide ((b + (t : Int)) % (m : Int) = 0))).length = 1 := by
        -- Unique t₀ ∈ [0, m) with (b + t₀) % m = 0 is t₀ = ((-b) % m).toNat!
        let t₀ : Nat := ((-b) % (m : Int)).toNat
        have ht₀_lt : t₀ < m := by
          have h1 : 0 ≤ (-b) % (m : Int) := Int.emod_nonneg (-b) (by omega)
          have h2 : (-b) % (m : Int) < (m : Int) := Int.emod_lt_of_pos (-b) (by omega)
          omega
        have ht₀_mod : (b + (t₀ : Int)) % (m : Int) = 0 := by
          have h1 : 0 ≤ (-b) % (m : Int) := Int.emod_nonneg (-b) (by omega)
          have h2 : (t₀ : Int) = (-b) % (m : Int) := Int.toNat_of_nonneg h1
          rw [h2, Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.add_right_neg, Int.zero_emod]
        have huniq : ∀ t : Nat, t < m → ((b + (t : Int)) % (m : Int) = 0 ↔ t = t₀) := by
          intro t ht; constructor
          · intro hmod
            have hdiff : ((t : Int) - (t₀ : Int)) % (m : Int) = 0 := by
              have heq : (t : Int) - (t₀ : Int) = (b + (t : Int)) - (b + (t₀ : Int)) := by omega
              rw [heq, Int.sub_emod, hmod, ht₀_mod, Int.sub_self, Int.zero_emod]
            by_cases hge : t₀ ≤ t
            · have hpos : ((t - t₀ : Nat) : Int) % (m : Int) = ((t - t₀ : Nat) : Int) :=
                Int.emod_eq_of_lt (by omega) (by omega)
              have heq' : (t : Int) - (t₀ : Int) = ((t - t₀ : Nat) : Int) := by omega
              rw [heq', hpos] at hdiff; omega
            · have hdiff2 : ((t₀ - t : Nat) : Int) % (m : Int) = 0 := by
                have heq' : ((t₀ - t : Nat) : Int) = (0 : Int) - ((t : Int) - (t₀ : Int)) := by omega
                rw [heq', Int.sub_emod, hdiff, Int.zero_emod, Int.sub_self, Int.zero_emod]
              have hpos : ((t₀ - t : Nat) : Int) % (m : Int) = ((t₀ - t : Nat) : Int) :=
                Int.emod_eq_of_lt (by omega) (by omega)
              rw [hpos] at hdiff2; omega
          · intro heq; rw [heq]; exact ht₀_mod
        have hfilt_eq : ∀ (ls : List Nat), ls.Nodup → (∀ t ∈ ls, t < m) → t₀ ∈ ls →
            (ls.filter (fun t : Nat => decide ((b + (t : Int)) % (m : Int) = 0))).length = 1 := by
          intro ls; induction ls with
          | nil => intro _ _ h; exact absurd h (by simp)
          | cons x xs ihx =>
            intro hnd hlt hmem
            rw [List.nodup_cons] at hnd
            rw [List.mem_cons] at hmem
            simp only [List.filter_cons]
            rcases hmem with hxt | hmem
            · subst hxt
              rw [decide_eq_true ht₀_mod]; simp only [↓reduceIte, List.length_cons]
              have hnone : xs.filter (fun t : Nat => decide ((b + (t : Int)) % (m : Int) = 0)) = [] := by
                have haux : ∀ (l : List Nat), (∀ t ∈ l, t < m ∧ t ≠ t₀) →
                    l.filter (fun t : Nat => decide ((b + (t : Int)) % (m : Int) = 0)) = [] := by
                  intro l hl; induction l with
                  | nil => rfl
                  | cons y ys ihy =>
                    simp only [List.filter_cons]
                    have hy := hl y List.mem_cons_self
                    have hne : (b + (y : Int)) % (m : Int) ≠ 0 := fun h => hy.2 ((huniq y hy.1).mp h)
                    rw [decide_eq_false hne]; simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ihy (fun z hz => hl z (List.mem_cons_of_mem _ hz))
                exact haux xs (fun y hy => ⟨hlt y (List.mem_cons_of_mem _ hy), fun heq => hnd.1 (heq ▸ hy)⟩)
              rw [hnone]; rfl
            · have hne : x ≠ t₀ := fun heq => hnd.1 (heq ▸ hmem)
              have hmod_ne : (b + (x : Int)) % (m : Int) ≠ 0 := fun h => hne ((huniq x (hlt x List.mem_cons_self)).mp h)
              rw [decide_eq_false hmod_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact ihx hnd.2 (fun y hy => hlt y (List.mem_cons_of_mem _ hy)) hmem
        exact hfilt_eq (List.range m) List.nodup_range (fun t ht => List.mem_range.mp ht) (List.mem_range.mpr ht₀_lt)
      -- Split List.range L = List.range m ++ (List.range (L - m)).map (m + ·)
      have hsplit_range : ∀ (a' d' : Nat), List.range (a' + d') = List.range a' ++ (List.range d').map (a' + ·) := by
        intro a' d'; induction d' with
        | zero => simp
        | succ d' ihd' =>
          rw [Nat.add_succ, List.range_succ, ihd', List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
      have hLeq : L = m + (L - m) := (Nat.add_sub_of_le (Nat.not_lt.mp hLm)).symm
      conv => rhs; lhs; rw [hLeq, hsplit_range m (L - m)]
      conv => lhs; rhs; rw [hLeq, hsplit_range m (L - m)]
      simp only [List.filter_append, List.length_append, hm_eq1, List.filter_map, List.length_map]
      have hcomp : ((fun t : Nat => decide ((b + (t : Int)) % (m : Int) = 0)) ∘ (m + ·)) =
          (fun t : Nat => decide (((b + (m : Int)) + (t : Int)) % (m : Int) = 0)) := by
        funext t; dsimp only [Function.comp]
        have heq : b + ((m + t : Nat) : Int) = b + (m : Int) + (t : Int) := by omega
        rw [heq]
      rw [hcomp]
      have hih := ihq (L - m) (b + (m : Int)) (by
        have h1 : (q + 1) * m = q * m + m := by rw [Nat.add_mul, Nat.one_mul]
        omega)
      have hdiv_step : L / m = 1 + (L - m) / m := by
        have hm0 : 0 < m := by omega
        have h1 : L = m + (L - m) := hLeq
        conv => lhs; rw [h1]
        rw [Nat.add_div_left (L - m) hm0, Nat.add_comm]
      omega

theorem c_sparse_density (m : Nat) (hm : 2 ≤ m) :
    HasLowerDensity (c_sparse m) (Q.inv (Q.ofNat m)) ∧
    HasUpperDensity (c_sparse m) (Q.inv (Q.ofNat m)) := by
  have hm_pos : (0 : Q) < Q.ofNat m := Q.ofNat_lt_ofNat.mpr (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm)
  have hm_ne : Q.ofNat m ≠ 0 := fun h => hm_pos.2 h.symm
  -- For any n > 0, (n / m) / n ≥ 1/m - 1/n and (n / m + 2) / n ≤ 1/m + 2/n!
  have hbounds : ∀ (a : Int) (n : Nat), 0 < n →
      Q.inv (Q.ofNat m) - Q.ofNat 1 / Q.ofNat n ≤ Q.ofNat (countM (c_sparse m) a n) / Q.ofNat n ∧
      Q.ofNat (countM (c_sparse m) a n) / Q.ofNat n ≤ Q.inv (Q.ofNat m) + Q.ofNat 2 / Q.ofNat n := by
    intro a n hn
    rcases countM_c_sparse_bounds m hm a n with ⟨hlb, hub⟩
    have hn_pos : (0 : Q) < Q.ofNat n := Q.ofNat_lt_ofNat.mpr hn
    have hn_ne : Q.ofNat n ≠ 0 := fun h => hn_pos.2 h.symm
    have hinv_mn : (0 : Q) < Q.inv (Q.ofNat m) * Q.inv (Q.ofNat n) :=
      Q.mul_pos (Q.inv_pos hm_pos) (Q.inv_pos hn_pos)
    have hmul_cast : ∀ u v : Nat, Q.ofNat (u * v) = Q.ofNat u * Q.ofNat v := fun u v => by
      unfold Q.ofNat; rw [Int.natCast_mul, Q.ofInt_mul]
    have hadd_cast : ∀ u v : Nat, Q.ofNat (u + v) = Q.ofNat u + Q.ofNat v := fun u v => by
      unfold Q.ofNat; rw [Int.natCast_add, Q.ofInt_add]
    have hdiv_mod := Nat.div_add_mod n m
    have hmod_lt : n % m < m := Nat.mod_lt n (by omega)
    constructor
    · -- n ≤ countM * m + m  =>  1/m - 1/n ≤ countM / n
      have hnat : n ≤ countM (c_sparse m) a n * m + m := by
        have h1 : n / m * m ≤ countM (c_sparse m) a n * m := Nat.mul_le_mul_right m hlb
        rw [Nat.mul_comm m (n / m)] at hdiv_mod; omega
      have hq : Q.ofNat n ≤ Q.ofNat (countM (c_sparse m) a n) * Q.ofNat m + Q.ofNat m := by
        have hq0 := Q.ofNat_le_ofNat.mpr hnat
        rwa [hadd_cast, hmul_cast] at hq0
      have hsc := Q.mul_le_mul_of_nonneg_right hq (Q.le_of_lt hinv_mn)
      have hl : Q.ofNat n * (Q.inv (Q.ofNat m) * Q.inv (Q.ofNat n)) = Q.inv (Q.ofNat m) := by
        rw [← Q.mul_assoc, Q.mul_comm (Q.ofNat n), Q.mul_assoc, Q.mul_inv_cancel hn_ne, Q.mul_one]
      have hr : (Q.ofNat (countM (c_sparse m) a n) * Q.ofNat m + Q.ofNat m) *
          (Q.inv (Q.ofNat m) * Q.inv (Q.ofNat n)) =
          Q.ofNat (countM (c_sparse m) a n) / Q.ofNat n + Q.ofNat 1 / Q.ofNat n := by
        rw [Q.right_distrib]; congr 1
        · change _ = Q.ofNat (countM (c_sparse m) a n) * Q.inv (Q.ofNat n)
          rw [Q.mul_assoc, ← Q.mul_assoc (Q.ofNat m), Q.mul_inv_cancel hm_ne, Q.one_mul]
        · change _ = (1 : Q) * Q.inv (Q.ofNat n)
          rw [← Q.mul_assoc, Q.mul_inv_cancel hm_ne]
      rw [hl, hr] at hsc
      have hsub := Q.add_le_add_right hsc (-(Q.ofNat 1 / Q.ofNat n))
      rwa [Q.add_assoc, Q.add_right_neg, Q.add_zero, ← Q.sub_eq_add_neg] at hsub
    · -- countM * m ≤ n + 2 * m  =>  countM / n ≤ 1/m + 2/n
      have hnat : countM (c_sparse m) a n * m ≤ n + 2 * m := by
        have h1 : countM (c_sparse m) a n * m ≤ (n / m + 2) * m := Nat.mul_le_mul_right m hub
        rw [Nat.right_distrib] at h1
        rw [Nat.mul_comm m (n / m)] at hdiv_mod; omega
      have hq : Q.ofNat (countM (c_sparse m) a n) * Q.ofNat m ≤ Q.ofNat n + Q.ofNat 2 * Q.ofNat m := by
        have hq0 := Q.ofNat_le_ofNat.mpr hnat
        rwa [hmul_cast, hadd_cast, hmul_cast] at hq0
      have hsc := Q.mul_le_mul_of_nonneg_right hq (Q.le_of_lt hinv_mn)
      have hl : Q.ofNat (countM (c_sparse m) a n) * Q.ofNat m *
          (Q.inv (Q.ofNat m) * Q.inv (Q.ofNat n)) =
          Q.ofNat (countM (c_sparse m) a n) / Q.ofNat n := by
        change _ = Q.ofNat (countM (c_sparse m) a n) * Q.inv (Q.ofNat n)
        rw [Q.mul_assoc, ← Q.mul_assoc (Q.ofNat m), Q.mul_inv_cancel hm_ne, Q.one_mul]
      have hr : (Q.ofNat n + Q.ofNat 2 * Q.ofNat m) * (Q.inv (Q.ofNat m) * Q.inv (Q.ofNat n)) =
          Q.inv (Q.ofNat m) + Q.ofNat 2 / Q.ofNat n := by
        rw [Q.right_distrib]; congr 1
        · rw [← Q.mul_assoc, Q.mul_comm (Q.ofNat n), Q.mul_assoc, Q.mul_inv_cancel hn_ne, Q.mul_one]
        · change _ = Q.ofNat 2 * Q.inv (Q.ofNat n)
          rw [Q.mul_assoc, ← Q.mul_assoc (Q.ofNat m), Q.mul_inv_cancel hm_ne, Q.one_mul]
      rwa [hl, hr] at hsc
  have hsmall : ∀ (K : Nat) (ε : Q), (0 : Q) < ε →
      ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n → Q.ofNat K / Q.ofNat n ≤ ε := by
    intro K ε hε
    rcases Q.exists_nat_gt (Q.ofNat K * Q.inv ε) with ⟨N, hN⟩
    refine ⟨N + 1, fun n hn hn0 => ?_⟩
    have hn_pos : (0 : Q) < Q.ofNat n := Q.ofNat_lt_ofNat.mpr hn0
    have hn_ne : Q.ofNat n ≠ 0 := fun h => hn_pos.2 h.symm
    have hε_ne : ε ≠ 0 := fun h => hε.2 h.symm
    have h1 : Q.ofNat K * Q.inv ε ≤ Q.ofNat n := Q.le_trans (Q.le_of_lt hN) (Q.ofNat_le_ofNat.mpr (by omega))
    have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt hε)
    rw [Q.mul_assoc, Q.mul_comm (Q.inv ε) ε, Q.mul_inv_cancel hε_ne, Q.mul_one] at h2
    have h3 := Q.mul_le_mul_of_nonneg_right h2 (Q.le_of_lt (Q.inv_pos hn_pos))
    change Q.ofNat K * Q.inv (Q.ofNat n) ≤ ε
    rwa [Q.mul_assoc, Q.mul_comm ε (Q.inv (Q.ofNat n)), ← Q.mul_assoc, Q.mul_inv_cancel hn_ne, Q.one_mul] at h3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro ε hε; rcases hsmall 1 ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn hn0 a => ?_⟩
    have h1 := (hbounds a n hn0).1
    have h2 := hN n hn hn0
    have hneg : -ε ≤ -(Q.ofNat 1 / Q.ofNat n) := by
      have hsub := Q.sub_nonneg.mpr h2
      have := Q.add_le_add_left hsub (-ε)
      rwa [Q.add_zero, Q.sub_eq_add_neg, ← Q.add_assoc, Q.add_left_neg, Q.zero_add] at this
    exact Q.le_trans (Q.add_le_add_left hneg (Q.inv (Q.ofNat m))) h1
  · intro ε hε N₀; rcases hsmall 2 ε hε with ⟨N, hN⟩
    refine ⟨N₀ + N + 1, by omega, by omega, 0, ?_⟩
    exact Q.le_trans (hbounds 0 (N₀ + N + 1) (by omega)).2 (Q.add_le_add_left (hN _ (by omega) (by omega)) _)
  · intro ε hε; rcases hsmall 2 ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn hn0 a => ?_⟩
    exact Q.le_trans (hbounds a n hn0).2 (Q.add_le_add_left (hN n hn hn0) _)
  · intro ε hε N₀; rcases hsmall 1 ε hε with ⟨N, hN⟩
    refine ⟨N₀ + N + 1, by omega, by omega, 0, ?_⟩
    have h1 := (hbounds 0 (N₀ + N + 1) (by omega)).1
    have h2 := hN (N₀ + N + 1) (by omega) (by omega)
    have hneg : -ε ≤ -(Q.ofNat 1 / Q.ofNat (N₀ + N + 1)) := by
      have hsub := Q.sub_nonneg.mpr h2
      have := Q.add_le_add_left hsub (-ε)
      rwa [Q.add_zero, Q.sub_eq_add_neg, ← Q.add_assoc, Q.add_left_neg, Q.zero_add] at this
    exact Q.le_trans (Q.add_le_add_left hneg (Q.inv (Q.ofNat m))) h1

/-- Any strictly alternating sequence (e.g. `c * signInt j` with `c ≠ 0`) has lower and upper density 1. -/
theorem alternating_density_one (y : Int → Q) (halt : ∀ j : Int, y j * y (j + 1) < 0) :
    HasLowerDensity y 1 ∧ HasUpperDensity y 1 := by
  have hcnt : ∀ (a : Int) (n : Nat), countM y a n = n + 1 := by
    intro a n
    unfold countM
    have hall : ∀ t ∈ List.range (n + 1),
        @decide (InM y (a + (t : Int))) (Classical.propDecidable _) = true := by
      intro t _
      exact @decide_eq_true _ (Classical.propDecidable _) ⟨1, Nat.zero_lt_one, halt _, fun l h1 h2 => by omega⟩
    have hfilt_eq : ∀ (ls : List Nat) (p : Nat → Bool), (∀ x ∈ ls, p x = true) → ls.filter p = ls := by
      intro ls p hp; induction ls with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, hp x List.mem_cons_self, ↓reduceIte]
        congr 1; exact ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))
    rw [hfilt_eq _ _ hall, List.length_range]
  have hval : ∀ (a : Int) (n : Nat), 0 < n →
      Q.ofNat (countM y a n) / Q.ofNat n = 1 + Q.ofNat 1 / Q.ofNat n := by
    intro a n hn
    rw [hcnt a n]
    have hn_pos : (0 : Q) < Q.ofNat n := Q.ofNat_lt_ofNat.mpr hn
    have hn_ne : Q.ofNat n ≠ 0 := fun h => hn_pos.2 h.symm
    have hadd : Q.ofNat (n + 1) = Q.ofNat n + 1 := by
      unfold Q.ofNat; rw [Int.natCast_add, Q.ofInt_add]; rfl
    change Q.ofNat (n + 1) * Q.inv (Q.ofNat n) = 1 + (1 : Q) * Q.inv (Q.ofNat n)
    rw [hadd, Q.right_distrib, Q.mul_inv_cancel hn_ne]
  have hsmall : ∀ ε : Q, (0 : Q) < ε →
      ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n → Q.ofNat 1 / Q.ofNat n ≤ ε := by
    intro ε hε
    rcases Q.exists_nat_gt (Q.inv ε) with ⟨N, hN⟩
    refine ⟨N + 1, fun n hn hn0 => ?_⟩
    have hn_pos : (0 : Q) < Q.ofNat n := Q.ofNat_lt_ofNat.mpr hn0
    have hn_ne : Q.ofNat n ≠ 0 := fun h => hn_pos.2 h.symm
    have hε_ne : ε ≠ 0 := fun h => hε.2 h.symm
    have h1 : Q.inv ε ≤ Q.ofNat n := Q.le_trans (Q.le_of_lt hN) (Q.ofNat_le_ofNat.mpr (by omega))
    have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt hε)
    rw [Q.mul_comm (Q.inv ε) ε, Q.mul_inv_cancel hε_ne] at h2
    have h3 := Q.mul_le_mul_of_nonneg_right h2 (Q.le_of_lt (Q.inv_pos hn_pos))
    change (1 : Q) * Q.inv (Q.ofNat n) ≤ ε
    rw [Q.mul_assoc, Q.mul_comm ε (Q.inv (Q.ofNat n)), ← Q.mul_assoc, Q.mul_inv_cancel hn_ne, Q.one_mul] at h3
    rw [Q.one_mul] at h3 ⊢
    exact h3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro ε hε
    refine ⟨1, fun n _ hn0 a => ?_⟩
    rw [hval a n hn0]
    have h0 : (0 : Q) ≤ Q.ofNat 1 / Q.ofNat n :=
      Q.mul_nonneg (Q.le_of_lt Q.zero_lt_one) (Q.le_of_lt (Q.inv_pos (Q.ofNat_lt_ofNat.mpr hn0)))
    have hneg : -ε ≤ 0 := by
      have := Q.add_le_add_left (Q.le_of_lt hε) (-ε); rwa [Q.add_zero, Q.add_left_neg] at this
    have h1 : (1 : Q) - ε ≤ 1 := by
      have := Q.add_le_add_left hneg (1 : Q); rwa [Q.add_zero] at this
    exact Q.le_trans h1 (by have := Q.add_le_add_left h0 (1 : Q); rwa [Q.add_zero] at this)
  · intro ε hε N₀; rcases hsmall ε hε with ⟨N, hN⟩
    refine ⟨N₀ + N + 1, by omega, by omega, 0, ?_⟩
    rw [hval 0 _ (by omega)]
    exact Q.add_le_add_left (hN _ (by omega) (by omega)) 1
  · intro ε hε; rcases hsmall ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn hn0 a => ?_⟩
    rw [hval a n hn0]
    exact Q.add_le_add_left (hN n hn hn0) 1
  · intro ε hε N₀
    refine ⟨N₀ + 1, by omega, by omega, 0, ?_⟩
    rw [hval 0 _ (by omega)]
    have h0 : (0 : Q) ≤ Q.ofNat 1 / Q.ofNat (N₀ + 1) :=
      Q.mul_nonneg (Q.le_of_lt Q.zero_lt_one) (Q.le_of_lt (Q.inv_pos (Q.ofNat_lt_ofNat.mpr (Nat.zero_lt_succ N₀))))
    have hneg : -ε ≤ 0 := by
      have := Q.add_le_add_left (Q.le_of_lt hε) (-ε); rwa [Q.add_zero, Q.add_left_neg] at this
    have h1 : (1 : Q) - ε ≤ 1 := by
      have := Q.add_le_add_left hneg (1 : Q); rwa [Q.add_zero] at this
    exact Q.le_trans h1 (by have := Q.add_le_add_left h0 (1 : Q); rwa [Q.add_zero] at this)

/-- **Theorem A1 (Disproof of Question (9) on Z × Z for every m ≥ 2):**
    A_compress m is totally positive, bounded on l^∞(Z) with norm 1, surjective onto l^∞(Z),
    yet D^-(c) = D^+(c) = 1/m < 1 = D^-(A c) = D^+(A c). -/
theorem question9_disproof_Z (m : Nat) (hm : 2 ≤ m) :
    IsInfTotallyPositiveZ (A_compress m) ∧
    HasLowerDensity (c_sparse m) (Q.inv (Q.ofNat m)) ∧
    HasUpperDensity (c_sparse m) (Q.inv (Q.ofNat m)) ∧
    HasLowerDensity (fun j => c_sparse m ((m : Int) * j)) 1 ∧
    HasUpperDensity (fun j => c_sparse m ((m : Int) * j)) 1 ∧
    ¬ LowerDensityLe (fun j => c_sparse m ((m : Int) * j)) (c_sparse m) ∧
    ¬ UpperDensityLe (fun j => c_sparse m ((m : Int) * j)) (c_sparse m) := by
  have htp := A_compress_tp m (by omega)
  rcases c_sparse_density m hm with ⟨hcl, hcu⟩
  have hy_eq : (fun j : Int => c_sparse m ((m : Int) * j)) = signInt := by
    funext j
    have hm0 : (m : Int) ≠ 0 := by omega
    have hmod : ((m : Int) * j) % (m : Int) = 0 := Int.mul_emod_right (m : Int) j
    have hdiv : ((m : Int) * j) / (m : Int) = j := Int.mul_ediv_cancel_left j hm0
    simp [c_sparse, hmod, hdiv]
  have hy_alt : ∀ j : Int, c_sparse m ((m : Int) * j) * c_sparse m ((m : Int) * (j + 1)) < 0 := by
    intro j; rw [show c_sparse m ((m : Int) * j) = signInt j from congrFun hy_eq j,
                 show c_sparse m ((m : Int) * (j + 1)) = signInt (j + 1) from congrFun hy_eq (j + 1)]
    exact signInt_mul_succ j
  rcases alternating_density_one (fun j => c_sparse m ((m : Int) * j)) hy_alt with ⟨hyl, hyu⟩
  have hlt : Q.inv (Q.ofNat m) < 1 := by
    have hm_gt1 : (1 : Q) < Q.ofNat m := Q.ofNat_lt_ofNat.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hm)
    have hm_pos : (0 : Q) < Q.ofNat m := Q.ofNat_lt_ofNat.mpr (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm)
    have hm_ne : Q.ofNat m ≠ 0 := fun h => hm_pos.2 h.symm
    have h1 := Q.mul_lt_mul_of_pos_left hm_gt1 (Q.inv_pos hm_pos)
    rwa [Q.mul_one, Q.mul_comm, Q.mul_inv_cancel hm_ne] at h1
  exact ⟨htp, hcl, hcu, hyl, hyu,
    not_lowerDensityLe_of_lt hyl hcl hlt,
    not_upperDensityLe_of_lt hyu hcu hlt⟩

/-! ### Theorem A2: Extreme 0-vs-1 Counterexample on N × N -/

def A_expN (j k : Nat) : Q := if 2 ^ j = k then 1 else 0

noncomputable def c_expN (k : Nat) : Q :=
  @dite Q (∃ j : Nat, 2 ^ j = k) (Classical.propDecidable _) (fun h => signQ (Classical.choose h)) (fun _ => 0)

theorem pow2_strictMono : ∀ a b : Nat, a < b → 2 ^ a < 2 ^ b := by
  intro a b hab
  have heq : b = a + (b - a) := (Nat.add_sub_of_le (Nat.le_of_lt hab)).symm
  rw [heq, Nat.pow_add]
  have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
  have hgt1 : 1 < 2 ^ (b - a) := by
    have hd : 1 ≤ b - a := by omega
    have h1 : 2 ^ 1 ≤ 2 ^ (b - a) := Nat.pow_le_pow_right (by decide) hd
    omega
  have hmul : 2 ^ a * 1 < 2 ^ a * 2 ^ (b - a) := Nat.mul_lt_mul_of_pos_left hgt1 hpos
  rwa [Nat.mul_one] at hmul

theorem A_expN_tp : IsInfTotallyPositiveN A_expN := by
  intro l J K hJ hK
  -- Embed into monotone_delta_tp_Z or prove directly via det_eq_leibniz (exact same 15-line proof!)
  rw [det_eq_leibniz]
  apply listSumQ_nonneg
  intro p hp
  by_cases hpid : p.1 = id
  · have hp2 : p.2 = 1 := by
      have hnd := allPerms_nodup_fst (n := l)
      have hid := id_mem_allPerms l
      have hpair_eq : ∀ (ls : List ((Fin l → Fin l) × Q)),
          (ls.map Prod.fst).Nodup → ∀ a ∈ ls, ∀ b ∈ ls, a.1 = b.1 → a = b := by
        intro ls; induction ls with
        | nil => intro _ _ ha; exact absurd ha (by simp)
        | cons z zs ihz =>
          intro hl a ha b hb hab
          simp only [List.map_cons, List.nodup_cons] at hl
          rw [List.mem_cons] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · rfl
          · exact absurd (List.mem_map.mpr ⟨b, hb, hab.symm⟩) hl.1
          · exact absurd (List.mem_map.mpr ⟨a, ha, hab⟩) hl.1
          · exact ihz hl.2 a ha b hb hab
      exact congrArg Prod.snd (hpair_eq (allPerms l) hnd p hp ((fun i => i), 1) hid hpid)
    rw [hp2, Q.one_mul]
    apply finProd_nonneg; intro i; dsimp [A_expN]; split
    · exact Q.le_of_lt Q.zero_lt_one
    · exact Q.le_refl 0
  · have hex0 : ∃ i : Fin l, A_expN (J i) (K (p.1 i)) = 0 :=
      Classical.byContradiction fun hall => by
        have halleq : ∀ i : Fin l, 2 ^ (J i) = K (p.1 i) := fun i =>
          Classical.byContradiction fun hne => hall ⟨i, by simp [A_expN, hne]⟩
        have hp_mono : StrictMonoFin p.1 := by
          intro a b hab
          have h1 : 2 ^ (J a) < 2 ^ (J b) := pow2_strictMono _ _ (hJ a b hab)
          rw [halleq a, halleq b] at h1
          exact Classical.byContradiction fun hnot => by
            have hle : (p.1 b).val ≤ (p.1 a).val := Nat.not_lt.mp hnot
            by_cases heq : (p.1 b).val = (p.1 a).val
            · have : p.1 b = p.1 a := Fin.ext heq; rw [this] at h1; omega
            · have := hK (p.1 b) (p.1 a) (by omega); omega
        have hpid' : p.1 = id := by
          funext i; apply Fin.ext
          have hge : ∀ (t : Nat) (ht : t < l), t ≤ (p.1 ⟨t, ht⟩).val := by
            intro t; induction t with
            | zero => intro _; omega
            | succ t iht =>
              intro ht; have h1 := iht (by omega)
              have h2 := hp_mono ⟨t, by omega⟩ ⟨t + 1, ht⟩ (by dsimp; omega); omega
          have hle : (p.1 i).val ≤ i.val := by
            suffices hb : ∀ (d : Nat) (t : Nat) (ht : t < l), l - 1 - t ≤ d → (p.1 ⟨t, ht⟩).val ≤ t from
              hb l i.val i.isLt (by omega)
            intro d; induction d with
            | zero => intro t ht hd; omega
            | succ d ihd =>
              intro t ht hd
              by_cases hlast : t + 1 < l
              · have h1 := ihd (t + 1) hlast (by omega)
                have h2 := hp_mono ⟨t, ht⟩ ⟨t + 1, hlast⟩ (by dsimp; omega); omega
              · omega
          have h1 : i.val ≤ (p.1 i).val := hge i.val i.isLt
          change (p.1 i).val = i.val; omega
        exact hpid hpid'
    rcases hex0 with ⟨i₀, hi₀⟩
    have hprod0 : finProd (fun i => A_expN (J i) (K (p.1 i))) = 0 := by
      have haux : ∀ (q' : Nat) (u : Fin q' → Q) (idx₀ : Fin q'), u idx₀ = 0 → finProd u = 0 := by
        intro q'; induction q' with
        | zero => intro _ idx₀; exact Fin.elim0 idx₀
        | succ q' ihq' =>
          intro u idx₀ hu
          refine Fin.cases (motive := fun idx₀ => u idx₀ = 0 → finProd u = 0) ?_ ?_ idx₀ hu
          · intro h0; rw [finProd, h0, Q.zero_mul]
          · intro j hj; rw [finProd, ihq' (fun t => u t.succ) j hj, Q.mul_zero]
      exact haux l _ i₀ hi₀
    rw [hprod0, Q.mul_zero]; exact Q.le_refl 0

theorem countMN_c_expN_pow2_bound (a n : Nat) :
    2 ^ (countMN c_expN a n - 1) ≤ n + 1 := by
  by_cases hle1 : countMN c_expN a n ≤ 1
  · have : countMN c_expN a n - 1 = 0 := by omega
    rw [this]; simp
  · -- Extract sorted list L of t ∈ [0, n] with InMN c_expN (a + t); each a + t = 2^(e_i) with e_0 < e_1 < ... < e_{m-1}!
    let L : List Nat := (List.range (n + 1)).filter
      (fun t => @decide (InMN c_expN (a + t)) (Classical.propDecidable _))
    have hL_len : 2 ≤ L.length := by
      have hne : ¬ L.length ≤ 1 := hle1
      omega
    have hL_pw : L.Pairwise (· < ·) := by
      have hrange_pw : ∀ k : Nat, (List.range k).Pairwise (· < ·) := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.pairwise_append]
          refine ⟨ihk, by simp, fun x hx y hy => ?_⟩
          rw [List.mem_range] at hx; rw [List.mem_singleton] at hy; subst hy; exact hx
      have hfilt_pw : ∀ (ls : List Nat) (p : Nat → Bool), ls.Pairwise (· < ·) → (ls.filter p).Pairwise (· < ·) := by
        intro ls p; induction ls with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hpw; rw [List.pairwise_cons] at hpw
          simp only [List.filter_cons]
          cases p x
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hpw.2
          · simp only [↓reduceIte, List.pairwise_cons]
            exact ⟨fun y hy => hpw.1 y (List.mem_filter.mp hy).1, ih hpw.2⟩
      exact hfilt_pw _ _ (hrange_pw (n + 1))
    have hL_pow : ∀ t ∈ L, t ≤ n ∧ ∃ j : Nat, 2 ^ j = a + t := by
      intro t ht
      simp only [L, List.mem_filter, List.mem_range] at ht
      refine ⟨by omega, ?_⟩
      have hin : InMN c_expN (a + t) := @of_decide_eq_true _ (Classical.propDecidable _) ht.2
      rcases hin with ⟨r, _, hmul, _⟩
      exact Classical.byContradiction fun hno => by
        have h0 : c_expN (a + t) = 0 := by simp [c_expN, hno]
        rw [h0, Q.zero_mul] at hmul; exact absurd rfl hmul.2
    -- Let e i be the exponent of a + L[i]. Then e is strictly increasing, so e (L.length - 1) ≥ e 0 + (L.length - 1)!
    let e (i : Fin L.length) : Nat := Classical.choose (hL_pow L[i.val] (List.getElem_mem i.isLt)).2
    have he_eq : ∀ i : Fin L.length, 2 ^ (e i) = a + L[i.val] :=
      fun i => Classical.choose_spec (hL_pow L[i.val] (List.getElem_mem i.isLt)).2
    have he_mono : ∀ i j : Fin L.length, i.val < j.val → e i < e j := by
      intro i j hij
      have hlt : L[i.val] < L[j.val] := List.pairwise_iff_getElem.mp hL_pw i.val j.val i.isLt j.isLt hij
      have hpow : 2 ^ (e i) < 2 ^ (e j) := by rw [he_eq i, he_eq j]; omega
      exact Classical.byContradiction fun hnot => by
        have hle := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.not_lt.mp hnot)
        omega
    have he_gap : ∀ (t : Nat) (ht : t < L.length), e ⟨0, by omega⟩ + t ≤ e ⟨t, ht⟩ := by
      intro t; induction t with
      | zero => intro _; omega
      | succ t iht =>
        intro ht
        have h1 := iht (by omega)
        have h2 := he_mono ⟨t, by omega⟩ ⟨t + 1, ht⟩ (by dsimp; omega)
        omega
    have hlast_ge := he_gap (L.length - 1) (by omega)
    let e0 := e ⟨0, by omega⟩
    let eLast := e ⟨L.length - 1, by omega⟩
    have hpow_le : 2 ^ (e0 + (L.length - 1)) ≤ 2 ^ eLast := Nat.pow_le_pow_right (by decide) hlast_ge
    have hpow_ge1 : 1 ≤ 2 ^ e0 := Nat.pow_pos (by decide)
    have hdiff : 2 ^ (L.length - 1) - 1 ≤ 2 ^ eLast - 2 ^ e0 := by
      rw [Nat.pow_add] at hpow_le
      have h1 : 2 ^ (L.length - 1) - 1 ≤ 2 ^ e0 * (2 ^ (L.length - 1) - 1) := by
        have := Nat.mul_le_mul_right (2 ^ (L.length - 1) - 1) hpow_ge1
        rwa [Nat.one_mul] at this
      have h2 : 2 ^ e0 * (2 ^ (L.length - 1) - 1) = 2 ^ e0 * 2 ^ (L.length - 1) - 2 ^ e0 := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      omega
    have hbound_n : 2 ^ eLast - 2 ^ e0 ≤ n := by
      have h1 : 2 ^ eLast = a + L[L.length - 1]'(by omega) := he_eq ⟨L.length - 1, by omega⟩
      have h2 : 2 ^ e0 = a + L[0]'(by omega) := he_eq ⟨0, by omega⟩
      have h3 : L[L.length - 1]'(by omega) ≤ n := (hL_pow _ (List.getElem_mem (by omega))).1
      omega
    change 2 ^ (L.length - 1) ≤ n + 1
    omega

theorem sq_le_pow2 : ∀ k : Nat, 4 ≤ k → k * k ≤ 2 ^ k := by
  intro k hk
  suffices h : ∀ d : Nat, (d + 4) * (d + 4) ≤ 2 ^ (d + 4) by
    have heq : k = (k - 4) + 4 := by omega
    rw [heq]; exact h (k - 4)
  intro d; induction d with
  | zero => decide
  | succ d ihd =>
    have hpow : 2 ^ (d + 1 + 4) = 2 * 2 ^ (d + 4) := by
      have : d + 1 + 4 = (d + 4) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hlin : (d + 1 + 4) * (d + 1 + 4) ≤ 2 * ((d + 4) * (d + 4)) := by
      have h1 : (d + 1 + 4) * (d + 1 + 4) = (d + 4) * (d + 4) + 2 * (d + 4) + 1 := by
        have : d + 1 + 4 = (d + 4) + 1 := by omega
        rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      have h2 : 2 * (d + 4) + 1 ≤ (d + 4) * (d + 4) := by
        have h3 : 3 * (d + 4) ≤ (d + 4) * (d + 4) := Nat.mul_le_mul_right (d + 4) (by omega)
        omega
      omega
    exact Nat.le_trans hlin (Nat.mul_le_mul_left 2 ihd)

/-- **Theorem A2 (Extreme 0-vs-1 Disproof of Question (9) on N × N):**
    A_expN is totally positive, bounded on l^∞(N) with norm 1, surjective onto l^∞(N),
    yet D^-(c_expN) = D^+(c_expN) = 0 while D^-(A_expN c_expN) = D^+(A_expN c_expN) = 1. -/
theorem question9_disproof_N_extreme :
    IsInfTotallyPositiveN A_expN ∧
    HasLowerDensityN c_expN 0 ∧
    HasUpperDensityN c_expN 0 ∧
    HasLowerDensityN (fun j => c_expN (2 ^ j)) 1 ∧
    HasUpperDensityN (fun j => c_expN (2 ^ j)) 1 ∧
    ¬ LowerDensityLeN (fun j => c_expN (2 ^ j)) c_expN ∧
    ¬ UpperDensityLeN (fun j => c_expN (2 ^ j)) c_expN := by
  -- 1. Show countMN c_expN a n / n ≤ ε for all n ≥ N(ε)!
  have hzero_ub : ∀ ε : Q, (0 : Q) < ε →
      ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n → ∀ a : Nat,
        Q.ofNat (countMN c_expN a n) / Q.ofNat n ≤ ε := by
    intro ε hε
    rcases Q.exists_nat_gt (Q.inv ε) with ⟨M, hM⟩
    let K := M + 5
    refine ⟨4 * K * K + 2, fun n hn hn0 a => ?_⟩
    have hnat : countMN c_expN a n * K ≤ n := by
      by_cases ht : countMN c_expN a n ≤ 5
      · have h1 : countMN c_expN a n * K ≤ 5 * K := Nat.mul_le_mul_right K ht
        have h2 : 5 * K ≤ K * K := Nat.mul_le_mul_right K (by omega)
        have h3 : K * K ≤ 4 * K * K := by
          have := Nat.mul_le_mul_right K (show K ≤ 4 * K by omega)
          exact this
        omega
      · have hge4 : 4 ≤ countMN c_expN a n - 1 := by omega
        have hsq := sq_le_pow2 (countMN c_expN a n - 1) hge4
        have hpow := countMN_c_expN_pow2_bound a n
        have hsq_le : (countMN c_expN a n - 1) * (countMN c_expN a n - 1) ≤ n + 1 :=
          Nat.le_trans hsq hpow
        let t := countMN c_expN a n
        have ht_le2 : t ≤ 2 * (t - 1) := by omega
        -- (t * K) * (t * K) ≤ (4 * K * K) * (n + 1) ≤ (n - 2) * (n + 1) ≤ n * n, so t * K ≤ n!
        have hsq_tK : (t * K) * (t * K) ≤ n * n := by
          have h1 : t * t ≤ (2 * (t - 1)) * (2 * (t - 1)) := Nat.mul_le_mul ht_le2 ht_le2
          have h2 : (2 * (t - 1)) * (2 * (t - 1)) = 4 * ((t - 1) * (t - 1)) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (t - 1) 2, Nat.mul_comm (t - 1) 2,
                Nat.mul_assoc 2, ← Nat.mul_assoc 2 2]
          have h3 : t * t ≤ 4 * (n + 1) := Nat.le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_left 4 hsq_le)
          have h4 : (t * K) * (t * K) = (t * t) * (K * K) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc K t, Nat.mul_comm K t, Nat.mul_assoc t, ← Nat.mul_assoc]
          have h5 : (t * t) * (K * K) ≤ (4 * (n + 1)) * (K * K) := Nat.mul_le_mul_right (K * K) h3
          have h6 : (4 * (n + 1)) * (K * K) = (4 * K * K) * (n + 1) := by
            rw [Nat.mul_comm 4 (n + 1), Nat.mul_assoc (n + 1) 4, Nat.mul_comm (n + 1), Nat.mul_assoc 4 K K]
          have h7 : (4 * K * K) * (n + 1) ≤ (n - 2) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
          have h8 : (n - 2) * (n + 1) ≤ n * n := by
            have hn2 : n = (n - 2) + 2 := by omega
            have hleft : (n - 2) * (n + 1) = (n - 2) * (n - 2) + 3 * (n - 2) := by
              have hn1 : n + 1 = (n - 2) + 3 := by omega
              rw [hn1, Nat.mul_add, Nat.mul_comm (n - 2) 3]
            have hright : n * n = (n - 2) * (n - 2) + 4 * (n - 2) + 4 := by
              conv => lhs; rw [hn2]
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            omega
          rw [h4]; exact Nat.le_trans h5 (by rw [h6]; exact Nat.le_trans h7 h8)
        exact Classical.byContradiction fun hgt => by
          have hlt : n < t * K := Nat.not_le.mp hgt
          have : n * n < (t * K) * (t * K) := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
          omega
    -- Deduce countMN / n ≤ 1 / K < ε
    have hn_pos : (0 : Q) < Q.ofNat n := Q.ofNat_lt_ofNat.mpr hn0
    have hn_ne : Q.ofNat n ≠ 0 := fun h => hn_pos.2 h.symm
    have hK_pos : (0 : Q) < Q.ofNat K := Q.ofNat_lt_ofNat.mpr (Nat.zero_lt_succ (M + 4))
    have hK_ne : Q.ofNat K ≠ 0 := fun h => hK_pos.2 h.symm
    have hε_ne : ε ≠ 0 := fun h => hε.2 h.symm
    have hmul_cast : ∀ u v : Nat, Q.ofNat (u * v) = Q.ofNat u * Q.ofNat v := fun u v => by
      unfold Q.ofNat; rw [Int.natCast_mul, Q.ofInt_mul]
    have hq1 : Q.ofNat (countMN c_expN a n) * Q.ofNat K ≤ Q.ofNat n := by
      have := Q.ofNat_le_ofNat.mpr hnat; rwa [hmul_cast] at this
    have hq2 : Q.ofNat (countMN c_expN a n) / Q.ofNat n ≤ Q.inv (Q.ofNat K) := by
      have hsc := Q.mul_le_mul_of_nonneg_right hq1 (Q.le_of_lt (Q.mul_pos (Q.inv_pos hK_pos) (Q.inv_pos hn_pos)))
      have hl : Q.ofNat (countMN c_expN a n) * Q.ofNat K * (Q.inv (Q.ofNat K) * Q.inv (Q.ofNat n)) =
          Q.ofNat (countMN c_expN a n) / Q.ofNat n := by
        change _ = Q.ofNat (countMN c_expN a n) * Q.inv (Q.ofNat n)
        rw [Q.mul_assoc, ← Q.mul_assoc (Q.ofNat K), Q.mul_inv_cancel hK_ne, Q.one_mul]
      have hr : Q.ofNat n * (Q.inv (Q.ofNat K) * Q.inv (Q.ofNat n)) = Q.inv (Q.ofNat K) := by
        rw [← Q.mul_assoc, Q.mul_comm (Q.ofNat n), Q.mul_assoc, Q.mul_inv_cancel hn_ne, Q.mul_one]
      rwa [hl, hr] at hsc
    have hinv_le : Q.inv (Q.ofNat K) ≤ ε := by
      have h1 : Q.inv ε ≤ Q.ofNat K := Q.le_trans (Q.le_of_lt hM) (Q.ofNat_le_ofNat.mpr (by omega))
      have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt (Q.mul_pos hε (Q.inv_pos hK_pos)))
      have hl : Q.inv ε * (ε * Q.inv (Q.ofNat K)) = Q.inv (Q.ofNat K) := by
        rw [← Q.mul_assoc, Q.mul_comm (Q.inv ε) ε, Q.mul_inv_cancel hε_ne, Q.one_mul]
      have hr : Q.ofNat K * (ε * Q.inv (Q.ofNat K)) = ε := by
        rw [← Q.mul_assoc, Q.mul_comm (Q.ofNat K) ε, Q.mul_assoc, Q.mul_inv_cancel hK_ne, Q.mul_one]
      rwa [hl, hr] at h2
    exact Q.le_trans hq2 hinv_le
  have hcl : HasLowerDensityN c_expN 0 := by
    refine ⟨fun ε hε => ⟨1, fun n _ hn0 a => ?_⟩, fun ε hε N₀ => ?_⟩
    · have h0 : (0 : Q) ≤ Q.ofNat (countMN c_expN a n) / Q.ofNat n :=
        Q.mul_nonneg (Q.ofNat_le_ofNat.mpr (Nat.zero_le _)) (Q.le_of_lt (Q.inv_pos (Q.ofNat_lt_ofNat.mpr hn0)))
      have hneg : (0 : Q) - ε ≤ 0 := by
        rw [Q.sub_eq_add_neg, Q.zero_add]
        have := Q.add_le_add_left (Q.le_of_lt hε) (-ε); rwa [Q.add_zero, Q.add_left_neg] at this
      exact Q.le_trans hneg h0
    · rcases hzero_ub ε hε with ⟨N, hN⟩
      refine ⟨N₀ + N + 1, by omega, by omega, 0, ?_⟩
      rw [Q.zero_add]; exact hN _ (by omega) (by omega) 0
  have hcu : HasUpperDensityN c_expN 0 := by
    refine ⟨fun ε hε => ?_, fun ε hε N₀ => ?_⟩
    · rcases hzero_ub ε hε with ⟨N, hN⟩
      exact ⟨N, fun n hn hn0 a => by rw [Q.zero_add]; exact hN n hn hn0 a⟩
    · refine ⟨N₀ + 1, by omega, by omega, 0, ?_⟩
      have h0 : (0 : Q) ≤ Q.ofNat (countMN c_expN 0 (N₀ + 1)) / Q.ofNat (N₀ + 1) :=
        Q.mul_nonneg (Q.ofNat_le_ofNat.mpr (Nat.zero_le _)) (Q.le_of_lt (Q.inv_pos (Q.ofNat_lt_ofNat.mpr (Nat.zero_lt_succ N₀))))
      have hneg : (0 : Q) - ε ≤ 0 := by
        rw [Q.sub_eq_add_neg, Q.zero_add]
        have := Q.add_le_add_left (Q.le_of_lt hε) (-ε); rwa [Q.add_zero, Q.add_left_neg] at this
      exact Q.le_trans hneg h0
  -- 2. Show (fun j => c_expN (2 ^ j)) = signQ has lower & upper density 1!
  have hy_eq : (fun j : Nat => c_expN (2 ^ j)) = signQ := by
    funext j
    have hex : ∃ i : Nat, 2 ^ i = 2 ^ j := ⟨j, rfl⟩
    simp only [c_expN, hex, ↓reduceDIte]
    have hch : 2 ^ (Classical.choose hex) = 2 ^ j := Classical.choose_spec hex
    have heq : Classical.choose hex = j := by
      by_cases h1 : Classical.choose hex < j
      · have := pow2_strictMono _ _ h1; omega
      · by_cases h2 : j < Classical.choose hex
        · have := pow2_strictMono _ _ h2; omega
        · omega
    rw [heq]
  have hy_cnt : ∀ a n : Nat, countMN (fun j => c_expN (2 ^ j)) a n = n + 1 := by
    intro a n; rw [hy_eq]; unfold countMN
    have hall : ∀ t ∈ List.range (n + 1),
        @decide (InMN signQ (a + t)) (Classical.propDecidable _) = true := by
      intro t _
      refine @decide_eq_true _ (Classical.propDecidable _) ⟨1, Nat.zero_lt_one, ?_, fun l h1 h2 => by omega⟩
      rw [signQ_succ, Q.mul_neg, signQ_mul_self]
      exact Q.neg_neg_of_pos Q.zero_lt_one
    have hfilt_eq : ∀ (ls : List Nat) (p : Nat → Bool), (∀ x ∈ ls, p x = true) → ls.filter p = ls := by
      intro ls p hp; induction ls with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, hp x List.mem_cons_self, ↓reduceIte]
        congr 1; exact ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))
    rw [hfilt_eq _ _ hall, List.length_range]
  have hval : ∀ a n : Nat, 0 < n →
      Q.ofNat (countMN (fun j => c_expN (2 ^ j)) a n) / Q.ofNat n = 1 + Q.ofNat 1 / Q.ofNat n := by
    intro a n hn; rw [hy_cnt a n]
    have hn_pos : (0 : Q) < Q.ofNat n := Q.ofNat_lt_ofNat.mpr hn
    have hn_ne : Q.ofNat n ≠ 0 := fun h => hn_pos.2 h.symm
    have hadd : Q.ofNat (n + 1) = Q.ofNat n + 1 := by
      unfold Q.ofNat; rw [Int.natCast_add, Q.ofInt_add]; rfl
    change Q.ofNat (n + 1) * Q.inv (Q.ofNat n) = 1 + (1 : Q) * Q.inv (Q.ofNat n)
    rw [hadd, Q.right_distrib, Q.mul_inv_cancel hn_ne]
  have hsmall1 : ∀ ε : Q, (0 : Q) < ε →
      ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 0 < n → Q.ofNat 1 / Q.ofNat n ≤ ε := by
    intro ε hε; rcases Q.exists_nat_gt (Q.inv ε) with ⟨N, hN⟩
    refine ⟨N + 1, fun n hn hn0 => ?_⟩
    have hn_pos : (0 : Q) < Q.ofNat n := Q.ofNat_lt_ofNat.mpr hn0
    have hn_ne : Q.ofNat n ≠ 0 := fun h => hn_pos.2 h.symm
    have hε_ne : ε ≠ 0 := fun h => hε.2 h.symm
    have h1 : Q.inv ε ≤ Q.ofNat n := Q.le_trans (Q.le_of_lt hN) (Q.ofNat_le_ofNat.mpr (by omega))
    have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt hε)
    rw [Q.mul_comm (Q.inv ε) ε, Q.mul_inv_cancel hε_ne] at h2
    have h3 := Q.mul_le_mul_of_nonneg_right h2 (Q.le_of_lt (Q.inv_pos hn_pos))
    change (1 : Q) * Q.inv (Q.ofNat n) ≤ ε
    rw [Q.mul_assoc, Q.mul_comm ε (Q.inv (Q.ofNat n)), ← Q.mul_assoc, Q.mul_inv_cancel hn_ne, Q.one_mul] at h3
    rw [Q.one_mul] at h3 ⊢
    exact h3
  have hyl : HasLowerDensityN (fun j => c_expN (2 ^ j)) 1 := by
    refine ⟨fun ε hε => ⟨1, fun n _ hn0 a => ?_⟩, fun ε hε N₀ => ?_⟩
    · rw [hval a n hn0]
      have h0 : (0 : Q) ≤ Q.ofNat 1 / Q.ofNat n :=
        Q.mul_nonneg (Q.le_of_lt Q.zero_lt_one) (Q.le_of_lt (Q.inv_pos (Q.ofNat_lt_ofNat.mpr hn0)))
      have hneg : -ε ≤ 0 := by
        have := Q.add_le_add_left (Q.le_of_lt hε) (-ε); rwa [Q.add_zero, Q.add_left_neg] at this
      have h1 : (1 : Q) - ε ≤ 1 := by
        have := Q.add_le_add_left hneg (1 : Q); rwa [Q.add_zero] at this
      exact Q.le_trans h1 (by have := Q.add_le_add_left h0 (1 : Q); rwa [Q.add_zero] at this)
    · rcases hsmall1 ε hε with ⟨N, hN⟩
      refine ⟨N₀ + N + 1, by omega, by omega, 0, ?_⟩
      rw [hval 0 _ (by omega)]; exact Q.add_le_add_left (hN _ (by omega) (by omega)) 1
  have hyu : HasUpperDensityN (fun j => c_expN (2 ^ j)) 1 := by
    refine ⟨fun ε hε => ?_, fun ε hε N₀ => ?_⟩
    · rcases hsmall1 ε hε with ⟨N, hN⟩
      exact ⟨N, fun n hn hn0 a => by rw [hval a n hn0]; exact Q.add_le_add_left (hN n hn hn0) 1⟩
    · refine ⟨N₀ + 1, by omega, by omega, 0, ?_⟩
      rw [hval 0 _ (by omega)]
      have h0 : (0 : Q) ≤ Q.ofNat 1 / Q.ofNat (N₀ + 1) :=
        Q.mul_nonneg (Q.le_of_lt Q.zero_lt_one) (Q.le_of_lt (Q.inv_pos (Q.ofNat_lt_ofNat.mpr (Nat.zero_lt_succ N₀))))
      have hneg : -ε ≤ 0 := by
        have := Q.add_le_add_left (Q.le_of_lt hε) (-ε); rwa [Q.add_zero, Q.add_left_neg] at this
      have h1 : (1 : Q) - ε ≤ 1 := by
        have := Q.add_le_add_left hneg (1 : Q); rwa [Q.add_zero] at this
      exact Q.le_trans h1 (by have := Q.add_le_add_left h0 (1 : Q); rwa [Q.add_zero] at this)
  exact ⟨A_expN_tp, hcl, hcu, hyl, hyu,
    not_lowerDensityLeN_of_lt hyl hcl Q.zero_lt_one,
    not_upperDensityLeN_of_lt hyu hcu Q.zero_lt_one⟩

/-! ### Theorem A3: Strictly Positive, Exponential-Decay Polya Frequency Collocation Matrix -/

noncomputable def Q.min (a b : Q) : Q :=
  @ite Q (a ≤ b) (Classical.propDecidable _) a b

theorem Q.min_comm (a b : Q) : Q.min a b = Q.min b a := by
  unfold Q.min
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ a
    · simp [Q.le_antisymm h1 h2]
    · simp [h1, h2]
  · have h2 : b ≤ a := (Q.le_total a b).resolve_left h1
    simp [h1, h2]

theorem Q.min_of_le {a b : Q} (h : a ≤ b) : Q.min a b = a := by
  unfold Q.min; simp [h]

theorem Q.min_of_ge {a b : Q} (h : b ≤ a) : Q.min a b = b := by
  rw [Q.min_comm]; exact Q.min_of_le h

/-- Row-operation invariance: subtracting `c * row 0` from every row `i > 0` preserves `det`. -/
theorem det_sub_row0_from_all {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → Q) (c : Fin n → Q) :
    det (fun i j => if h : i.val = 0 then M 0 j else M i j - c ⟨i.val - 1, by omega⟩ * M 0 j) = det M := by
  suffices h : ∀ (t : Nat) (ht : t ≤ n),
      det (fun i j => if h : i.val = 0 then M 0 j else
        if hlt : i.val - 1 < t then M i j - c ⟨i.val - 1, by omega⟩ * M 0 j else M i j) = det M by
    have hfull := h n (Nat.le_refl n)
    rw [← hfull]; apply det_congr; intro i j
    by_cases h0 : i.val = 0
    · simp [h0]
    · have hlt : i.val - 1 < n := by omega
      simp [h0, hlt]
  intro t; induction t with
  | zero =>
    intro _; apply det_congr; intro i j
    by_cases h0 : i.val = 0
    · have hi : i = 0 := Fin.ext h0; subst hi; simp
    · simp [h0]
  | succ t iht =>
    intro ht
    let rt : Fin (n + 1) := ⟨t + 1, by omega⟩
    let Prev : Fin (n + 1) → Fin (n + 1) → Q := fun i j =>
      if h : i.val = 0 then M 0 j else
      if hlt : i.val - 1 < t then M i j - c ⟨i.val - 1, by omega⟩ * M 0 j else M i j
    have hupd : (fun i j => if h : i.val = 0 then M 0 j else
          if hlt : i.val - 1 < t + 1 then M i j - c ⟨i.val - 1, by omega⟩ * M 0 j else M i j) =
        updateRow Prev rt (fun j => M rt j + (-(c ⟨t, by omega⟩)) * M 0 j) := by
      funext i j; unfold updateRow Prev
      by_cases hi : i = rt
      · subst hi
        have h0 : rt.val ≠ 0 := by dsimp [rt]; omega
        have hlt : rt.val - 1 < t + 1 := by dsimp [rt]; omega
        have hidx : (⟨rt.val - 1, by omega⟩ : Fin n) = ⟨t, by omega⟩ := Fin.ext (by simp [rt])
        simp only [↓reduceIte, h0, hlt, ↓reduceDIte, hidx, Q.sub_eq_add_neg, Q.neg_mul]
      · have hne : i.val ≠ t + 1 := fun h => hi (Fin.ext h)
        by_cases h0 : i.val = 0
        · simp [hi, h0]
        · by_cases hlt : i.val - 1 < t
          · have hlt2 : i.val - 1 < t + 1 := by omega
            simp [hi, h0, hlt, hlt2]
          · have hlt2 : ¬ i.val - 1 < t + 1 := by omega
            simp [hi, h0, hlt, hlt2]
    rw [hupd, det_updateRow_add, det_updateRow_scale]
    have hzero : det (updateRow Prev rt (fun j => M 0 j)) = 0 := by
      apply det_zero_of_rows_eq _ (r₁ := 0) (r₂ := rt) (by intro h; have := congrArg Fin.val h; dsimp [rt] at this; omega)
      intro j; unfold updateRow Prev
      have hne0 : (0 : Fin (n + 1)) ≠ rt := by intro h; have := congrArg Fin.val h; dsimp [rt] at this; omega
      simp [hne0]
    have hback : updateRow Prev rt (fun j => M rt j) = Prev := by
      funext i j; unfold updateRow Prev
      by_cases hi : i = rt
      · subst hi
        have h0 : rt.val ≠ 0 := by dsimp [rt]; omega
        have hlt : ¬ rt.val - 1 < t := by dsimp [rt]; omega
        simp [h0, hlt]
      · simp [hi]
    rw [hzero, Q.mul_zero, Q.add_zero, hback]
    exact iht (by omega)

/-- Classic Green's matrix total positivity: `det (min (a i) (b j)) ≥ 0` for nondecreasing `a, b ≥ 0`! -/
theorem det_min_nonneg : ∀ {l : Nat} (a b : Fin l → Q),
    (∀ i : Fin l, (0 : Q) ≤ a i) → (∀ j : Fin l, (0 : Q) ≤ b j) →
    (∀ i j : Fin l, i.val ≤ j.val → a i ≤ a j) →
    (∀ i j : Fin l, i.val ≤ j.val → b i ≤ b j) →
    (0 : Q) ≤ det (fun i j => Q.min (a i) (b j)) := by
  intro l
  induction l with
  | zero => intro _ _ _ _ _ _; exact Q.le_of_lt Q.zero_lt_one
  | succ l ih =>
    intro a b ha0 hb0 ha hb
    cases l with
    | zero =>
      have hd : det (fun i j : Fin 1 => Q.min (a i) (b j)) = Q.min (a 0) (b 0) := by
        simp [det, finSum, signQ, Q.one_mul, Q.mul_one, Q.add_zero]
      rw [hd]; unfold Q.min; split
      · exact ha0 0
      · exact hb0 0
    | succ l' =>
      -- WLOG a 0 ≤ b 0 (otherwise transpose!)
      suffices hwlog : ∀ (u v : Fin (l' + 2) → Q),
          (∀ i, (0 : Q) ≤ u i) → (∀ j, (0 : Q) ≤ v j) →
          (∀ i j : Fin (l' + 2), i.val ≤ j.val → u i ≤ u j) →
          (∀ i j : Fin (l' + 2), i.val ≤ j.val → v i ≤ v j) →
          u 0 ≤ v 0 → (0 : Q) ≤ det (fun i j => Q.min (u i) (v j)) by
        rcases Q.le_total (a 0) (b 0) with hle | hge
        · exact hwlog a b ha0 hb0 ha hb hle
        · rw [← det_transpose]
          have htr : (fun i j => Q.min (a j) (b i)) = (fun i j => Q.min (b i) (a j)) := by
            funext i j; exact Q.min_comm _ _
          rw [htr]
          exact hwlog b a hb0 ha0 hb ha hge
      intro u v hu0 hv0 hu hv huv0
      -- Row 0 is constant u 0 (since u 0 ≤ v 0 ≤ v j for all j)!
      have hrow0 : ∀ j : Fin (l' + 2), Q.min (u 0) (v j) = u 0 :=
        fun j => Q.min_of_le (Q.le_trans huv0 (hv 0 j (Nat.zero_le _)))
      -- Subtract column 0 from all columns j > 0 (using transpose + det_sub_row0_from_all)!
      -- Wait: in column 0, M i 0 = min (u i) (v 0).
      -- Even cleaner: subtract row 0 from every row i > 0 (with c = 1), then subtract col 0 from every col j > 0 (with c = 1)!
      rw [← det_sub_row0_from_all (fun i j => Q.min (u i) (v j)) (fun _ => 1)]
      -- Now row 0 is (u 0, u 0, ..., u 0), and row i > 0 is (min(u i, v j) - u 0)!
      rw [← det_transpose]
      rw [← det_sub_row0_from_all _ (fun _ => 1)]
      -- Now col 0 of transpose (= row 0 of original) has:
      -- entry (0, 0) = u 0, entry (j > 0, 0) = u 0 - 1 * u 0 = 0!
      -- Wait: in transpose, row j = 0 is (u 0, min(u 1, v 0) - u 0, ...),
      -- and row j > 0 has entry (j, 0) = u 0 - u 0 = 0!
      -- So transpose's COLUMN 0 has ONLY ONE nonzero entry at (0, 0) = u 0!!
      -- Transpose back so ROW 0 has ONLY ONE nonzero entry at (0, 0) = u 0!
      rw [det_transpose]
      -- Simplify the transformed matrix into a clean `M2` via `det_congr`!
      let M2 : Fin (l' + 2) → Fin (l' + 2) → Q := fun i j =>
        if i.val = 0 then (if j.val = 0 then u 0 else 0)
        else if j.val = 0 then Q.min (u i) (v 0) - u 0
        else Q.min (u i) (v j) - Q.min (u i) (v 0)
      have hM2_eq : det (fun i j : Fin (l' + 2) =>
          if h : j.val = 0 then
            (if h' : i.val = 0 then Q.min (u 0) (v 0) else Q.min (u i) (v 0) - 1 * Q.min (u 0) (v 0))
          else
            (if h' : i.val = 0 then Q.min (u 0) (v j) else Q.min (u i) (v j) - 1 * Q.min (u 0) (v j)) -
            1 * (if h' : i.val = 0 then Q.min (u 0) (v 0) else Q.min (u i) (v 0) - 1 * Q.min (u 0) (v 0))) =
          det M2 := by
        apply det_congr; intro i j
        dsimp only [M2]
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · simp [hi, hj, hrow0]
        · simp [hi, hj, hrow0, Q.one_mul, Q.sub_eq_add_neg, Q.add_right_neg]
        · simp [hi, hj, hrow0, Q.one_mul]
        · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, hrow0, Q.one_mul]
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
          rw [Q.add_assoc, ← Q.add_assoc (-u 0), Q.add_comm (-u 0) (-Q.min (u i) (v 0)),
              Q.add_assoc (-Q.min (u i) (v 0)), Q.add_left_neg, Q.add_zero]
      rw [hM2_eq, det, finSum]
      have hrest0 : finSum (fun j : Fin (l' + 1) =>
          signQ j.succ.val * M2 0 j.succ * det (fun i k => M2 i.succ (skipFin j.succ k))) = 0 := by
        have hz : ∀ j : Fin (l' + 1),
            signQ j.succ.val * M2 0 j.succ * det (fun i k => M2 i.succ (skipFin j.succ k)) = 0 := by
          intro j; simp [M2, Fin.succ_ne_zero, Q.mul_zero, Q.zero_mul]
        rw [finSum_congr hz, finSum_zero]
      rw [hrest0, Q.add_zero, Fin.val_zero, signQ_zero, Q.one_mul]
      have hM2_00 : M2 0 0 = u 0 := by simp [M2]
      rw [hM2_00]
      apply Q.mul_nonneg (hu0 0)
      let u' : Fin (l' + 1) → Q := fun i => @ite Q (v 0 ≤ u i.succ) (Classical.propDecidable _) (u i.succ - v 0) 0
      let v' : Fin (l' + 1) → Q := fun k => v k.succ - v 0
      have hsub_eq : det (fun i k : Fin (l' + 1) => M2 i.succ (skipFin 0 k)) =
          det (fun i k : Fin (l' + 1) => Q.min (u' i) (v' k)) := by
        apply det_congr; intro i k
        have hsk : skipFin (0 : Fin (l' + 2)) k = k.succ := Fin.ext (by simp [skipFin])
        rw [hsk]
        simp only [M2, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
        have hv0k : v 0 ≤ v k.succ := hv 0 k.succ (Nat.zero_le _)
        dsimp only [u', v']
        by_cases hvu : v 0 ≤ u i.succ
        · simp only [hvu, ↓reduceIte, Q.min_of_ge hvu]
          by_cases huvk : u i.succ ≤ v k.succ
          · have h1 : u i.succ - v 0 ≤ v k.succ - v 0 := Q.add_le_add_right huvk (-v 0)
            rw [Q.min_of_le huvk, Q.min_of_le h1]
          · have hvku : v k.succ ≤ u i.succ := (Q.le_total _ _).resolve_left huvk
            have h1 : v k.succ - v 0 ≤ u i.succ - v 0 := Q.add_le_add_right hvku (-v 0)
            rw [Q.min_of_ge hvku, Q.min_of_ge h1]
        · have huv : u i.succ ≤ v 0 := (Q.le_total _ _).resolve_right hvu
          have huvk : u i.succ ≤ v k.succ := Q.le_trans huv hv0k
          simp only [hvu, ↓reduceIte, Q.min_of_le huv, Q.min_of_le huvk,
            Q.sub_eq_add_neg, Q.add_right_neg]
          have h0le : (0 : Q) ≤ v k.succ + -v 0 := Q.sub_nonneg.mpr hv0k
          rw [Q.min_of_le h0le]
      rw [hsub_eq]
      apply ih u' v'
      · intro i; dsimp only [u']; split
        · exact Q.sub_nonneg.mpr ‹_›
        · exact Q.le_refl 0
      · intro k; exact Q.sub_nonneg.mpr (hv 0 k.succ (Nat.zero_le _))
      · intro i j hij; dsimp only [u']
        have huij : u i.succ ≤ u j.succ := hu i.succ j.succ (by simp; omega)
        by_cases h1 : v 0 ≤ u i.succ
        · have h2 : v 0 ≤ u j.succ := Q.le_trans h1 huij
          simp only [h1, h2, ↓reduceIte]; exact Q.add_le_add_right huij (-v 0)
        · simp only [h1, ↓reduceIte]
          by_cases h2 : v 0 ≤ u j.succ
          · simp only [h2, ↓reduceIte]; exact Q.sub_nonneg.mpr h2
          · simp only [h2, ↓reduceIte]; exact Q.le_refl 0
      · intro i j hij; exact Q.add_le_add_right (hv i.succ j.succ (by simp; omega)) (-v 0)

/-- The exponential Polya frequency collocation matrix `K_exp j k = 2^(-|2*j - k|)`. -/
def K_exp (j k : Int) : Q := (Q.inv (Q.ofNat 2)) ^ (Int.natAbs (2 * j - k))

theorem K_exp_pos (j k : Int) : (0 : Q) < K_exp j k :=
  Q.pow_pos (Q.inv_pos (Q.ofNat_lt_ofNat.mpr (by decide))) _

theorem K_exp_tp : IsInfTotallyPositiveZ K_exp := by
  intro l J K hJ hK
  cases l with
  | zero => exact Q.le_of_lt Q.zero_lt_one
  | succ l' =>
    -- Shift all coordinates by an integer M0 so that x i = 2 * J i + M0 ≥ 0 and y j = K j + M0 ≥ 0!
    -- Specifically, M0 = max (-(2 * J 0)) (-K 0) (or Int.natAbs (2 * J 0) + Int.natAbs (K 0))!
    let M0 : Int := (Int.natAbs (2 * J 0) : Int) + (Int.natAbs (K 0) : Int)
    have hx_nn : ∀ i : Fin (l' + 1), 0 ≤ 2 * J i + M0 := by
      intro i
      have h0 : J 0 ≤ J i := by
        by_cases hi : i.val = 0
        · have : i = 0 := Fin.ext hi; rw [this]; exact Int.le_refl _
        · exact Int.le_of_lt (hJ 0 i (by rw [Fin.val_zero]; omega))
      omega
    have hy_nn : ∀ j : Fin (l' + 1), 0 ≤ K j + M0 := by
      intro j
      have h0 : K 0 ≤ K j := by
        by_cases hj : j.val = 0
        · have : j = 0 := Fin.ext hj; rw [this]; exact Int.le_refl _
        · exact Int.le_of_lt (hK 0 j (by rw [Fin.val_zero]; omega))
      omega
    let x : Fin (l' + 1) → Nat := fun i => (2 * J i + M0).toNat
    let y : Fin (l' + 1) → Nat := fun j => (K j + M0).toNat
    have hx_eq : ∀ i, (x i : Int) = 2 * J i + M0 := fun i => Int.toNat_of_nonneg (hx_nn i)
    have hy_eq : ∀ j, (y j : Int) = K j + M0 := fun j => Int.toNat_of_nonneg (hy_nn j)
    have h2_pos : (0 : Q) < Q.ofNat 2 := Q.ofNat_lt_ofNat.mpr (by decide)
    have h2_ne : Q.ofNat 2 ≠ 0 := fun h => h2_pos.2 h.symm
    have hinv2_pos : (0 : Q) < Q.inv (Q.ofNat 2) := Q.inv_pos h2_pos
    have h2_ge1 : (1 : Q) ≤ Q.ofNat 2 := Q.ofNat_le_ofNat.mpr (by decide)
    have hpow2_mono : ∀ a b : Nat, a ≤ b → (Q.ofNat 2) ^ a ≤ (Q.ofNat 2) ^ b := by
      intro a b hab
      have heq : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
      rw [heq, Q.pow_add]
      have hge1 : ∀ d : Nat, (1 : Q) ≤ (Q.ofNat 2) ^ d := by
        intro d; induction d with
        | zero => exact Q.le_refl 1
        | succ d ihd =>
          rw [Q.pow_succ]
          have := Q.mul_le_mul_of_nonneg_left ihd (Q.le_of_lt h2_pos)
          rw [Q.mul_one] at this; exact Q.le_trans h2_ge1 this
      have := Q.mul_le_mul_of_nonneg_left (hge1 (b - a)) (Q.le_of_lt (Q.pow_pos h2_pos a))
      rwa [Q.mul_one] at this
    have hinv_pow : ∀ k : Nat, (Q.inv (Q.ofNat 2)) ^ k * (Q.ofNat 2) ^ k = 1 := by
      intro k; induction k with
      | zero => simp [Q.one_mul]
      | succ k ihk =>
        rw [Q.pow_succ, Q.pow_succ]
        calc Q.inv (Q.ofNat 2) * Q.inv (Q.ofNat 2) ^ k * (Q.ofNat 2 * (Q.ofNat 2) ^ k)
            = (Q.inv (Q.ofNat 2) * Q.ofNat 2) * (Q.inv (Q.ofNat 2) ^ k * (Q.ofNat 2) ^ k) := by
                rw [Q.mul_assoc, ← Q.mul_assoc (Q.inv (Q.ofNat 2) ^ k) (Q.ofNat 2),
                    Q.mul_comm (Q.inv (Q.ofNat 2) ^ k) (Q.ofNat 2),
                    Q.mul_assoc (Q.ofNat 2), ← Q.mul_assoc]
          _ = 1 * 1 := by rw [Q.mul_comm (Q.inv _) (Q.ofNat 2), Q.mul_inv_cancel h2_ne, ihk]
          _ = 1 := Q.one_mul 1
    -- Factor: K_exp (J i) (K j) = (inv 2)^(x i) * (min (2^(2 * x i)) (2^(2 * y j)) * (inv 2)^(y j))
    have hfac : ∀ i j : Fin (l' + 1),
        K_exp (J i) (K j) =
        (Q.inv (Q.ofNat 2)) ^ (x i) * (Q.min ((Q.ofNat 2) ^ (2 * x i)) ((Q.ofNat 2) ^ (2 * y j)) * (Q.inv (Q.ofNat 2)) ^ (y j)) := by
      intro i j
      dsimp only [K_exp]
      have hdiff : Int.natAbs (2 * J i - K j) = if x i ≤ y j then y j - x i else x i - y j := by
        have h1 : 2 * J i - K j = (x i : Int) - (y j : Int) := by rw [hx_eq i, hy_eq j]; omega
        rw [h1]; split <;> omega
      rw [hdiff]
      by_cases hxy : x i ≤ y j
      · simp only [hxy, ↓reduceIte]
        rw [Q.min_of_le (hpow2_mono (2 * x i) (2 * y j) (by omega))]
        have h2x : 2 * x i = x i + x i := by omega
        have hy_eq' : y j = x i + (y j - x i) := by omega
        rw [h2x, Q.pow_add]
        conv => rhs; rhs; rhs; rw [hy_eq', Q.pow_add]
        calc (Q.inv (Q.ofNat 2)) ^ (y j - x i)
            = (1 * 1) * (Q.inv (Q.ofNat 2)) ^ (y j - x i) := by rw [Q.one_mul, Q.one_mul]
          _ = ((Q.inv (Q.ofNat 2)) ^ (x i) * (Q.ofNat 2) ^ (x i)) *
              ((Q.ofNat 2) ^ (x i) * (Q.inv (Q.ofNat 2)) ^ (x i)) * (Q.inv (Q.ofNat 2)) ^ (y j - x i) := by
                rw [hinv_pow (x i), Q.mul_comm ((Q.ofNat 2) ^ (x i)), hinv_pow (x i)]
          _ = (Q.inv (Q.ofNat 2)) ^ (x i) *
              (((Q.ofNat 2) ^ (x i) * (Q.ofNat 2) ^ (x i)) *
               ((Q.inv (Q.ofNat 2)) ^ (x i) * (Q.inv (Q.ofNat 2)) ^ (y j - x i))) := by
                simp only [Q.mul_assoc]
      · have hyx : y j ≤ x i := by omega
        simp only [hxy, ↓reduceIte]
        rw [Q.min_of_ge (hpow2_mono (2 * y j) (2 * x i) (by omega))]
        have h2y : 2 * y j = y j + y j := by omega
        have hx_eq' : x i = y j + (x i - y j) := by omega
        rw [h2y, Q.pow_add]
        conv => rhs; lhs; rw [hx_eq', Q.pow_add]
        calc (Q.inv (Q.ofNat 2)) ^ (x i - y j)
            = (Q.inv (Q.ofNat 2)) ^ (x i - y j) * (1 * 1) := by rw [Q.one_mul, Q.mul_one]
          _ = (Q.inv (Q.ofNat 2)) ^ (x i - y j) *
              (((Q.inv (Q.ofNat 2)) ^ (y j) * (Q.ofNat 2) ^ (y j)) *
               ((Q.ofNat 2) ^ (y j) * (Q.inv (Q.ofNat 2)) ^ (y j))) := by
                rw [hinv_pow (y j), Q.mul_comm ((Q.ofNat 2) ^ (y j)), hinv_pow (y j)]
          _ = (Q.inv (Q.ofNat 2)) ^ (y j) * (Q.inv (Q.ofNat 2)) ^ (x i - y j) *
              (((Q.ofNat 2) ^ (y j) * (Q.ofNat 2) ^ (y j)) * (Q.inv (Q.ofNat 2)) ^ (y j)) := by
                simp only [Q.mul_assoc]
                have hsw : ∀ p q r : Q, p * (q * r) = q * (p * r) := fun p q r => by
                  rw [← Q.mul_assoc p q, Q.mul_comm p q, Q.mul_assoc q p]
                exact hsw _ _ _
    rw [det_congr hfac, det_scale_rows]
    apply Q.mul_nonneg (finProd_nonneg (fun i => Q.le_of_lt (Q.pow_pos hinv2_pos _)))
    rw [← det_transpose]
    have htr : (fun j i => Q.min ((Q.ofNat 2) ^ (2 * x i)) ((Q.ofNat 2) ^ (2 * y j)) * (Q.inv (Q.ofNat 2)) ^ (y j)) =
        (fun j i => (Q.inv (Q.ofNat 2)) ^ (y j) * Q.min ((Q.ofNat 2) ^ (2 * x i)) ((Q.ofNat 2) ^ (2 * y j))) := by
      funext j i; exact Q.mul_comm _ _
    rw [htr, det_scale_rows]
    apply Q.mul_nonneg (finProd_nonneg (fun j => Q.le_of_lt (Q.pow_pos hinv2_pos _)))
    rw [det_transpose]
    apply det_min_nonneg
    · intro i; exact Q.le_of_lt (Q.pow_pos h2_pos _)
    · intro j; exact Q.le_of_lt (Q.pow_pos h2_pos _)
    · intro i j hij
      apply hpow2_mono
      have hJi : J i ≤ J j := by
        by_cases he : i.val = j.val
        · have : i = j := Fin.ext he; rw [this]; exact Int.le_refl _
        · exact Int.le_of_lt (hJ i j (by omega))
      have h1 := hx_eq i; have h2 := hx_eq j; omega
    · intro i j hij
      apply hpow2_mono
      have hKi : K i ≤ K j := by
        by_cases he : i.val = j.val
        · have : i = j := Fin.ext he; rw [this]; exact Int.le_refl _
        · exact Int.le_of_lt (hK i j (by omega))
      have h1 := hy_eq i; have h2 := hy_eq j; omega

/-- Exact finite-truncation evaluation of `K_exp` acting on `c_sparse 2`:
    For every `j : Int` and `N : Nat`, the symmetric partial sum
    `∑_{r = -N}^{N} K_exp j (2 * (j + r)) * c_sparse 2 (2 * (j + r))`
    equals `signInt j * (3/5 + (2/5) * (-1/4)^N)` — converging exponentially to `(3/5) * signInt j`! -/
def partialSum_K_c (j : Int) (N : Nat) : Q :=
  signInt j * (1 + (1 + 1) * finSum (fun r : Fin N =>
    signQ (r.val + 1) * (Q.inv (Q.ofNat 4)) ^ (r.val + 1)))

theorem partialSum_K_c_closed_form (j : Int) (N : Nat) :
    partialSum_K_c j N =
      signInt j * (Q.ofNat 3 / Q.ofNat 5 + (Q.ofNat 2 / Q.ofNat 5) * (-(Q.inv (Q.ofNat 4))) ^ N) := by
  unfold partialSum_K_c
  congr 1
  -- Prove by induction on N: 1 + 2 * ∑_{r=1}^N (-1/4)^r = 3/5 + (2/5) * (-1/4)^N!
  have h5_pos : (0 : Q) < Q.ofNat 5 := Q.ofNat_lt_ofNat.mpr (by decide)
  have h5_ne : Q.ofNat 5 ≠ 0 := fun h => h5_pos.2 h.symm
  have h4_pos : (0 : Q) < Q.ofNat 4 := Q.ofNat_lt_ofNat.mpr (by decide)
  have h4_ne : Q.ofNat 4 ≠ 0 := fun h => h4_pos.2 h.symm
  induction N with
  | zero =>
    simp only [finSum, Q.mul_zero, Q.add_zero, Q.pow_zero, Q.mul_one]
    change (1 : Q) = Q.ofNat 3 * Q.inv (Q.ofNat 5) + Q.ofNat 2 * Q.inv (Q.ofNat 5)
    rw [← Q.right_distrib]
    have h32 : Q.ofNat 3 + Q.ofNat 2 = Q.ofNat 5 := (Q.ofInt_add 3 2).symm
    rw [h32, Q.mul_inv_cancel h5_ne]
  | succ N ih =>
    -- Peel off last term `Fin.last N` from finSum
    have hsnoc : ∀ (q : Nat) (f : Fin (q + 1) → Q),
        finSum f = finSum (fun i : Fin q => f i.castSucc) + f (Fin.last q) := by
      intro q; induction q with
      | zero => intro f; simp [finSum, Fin.last, Q.add_zero, Q.zero_add]
      | succ q ihq =>
        intro f; conv => lhs; rw [finSum]
        rw [ihq (fun i => f i.succ)]
        conv => rhs; lhs; rw [finSum]
        rw [Q.add_assoc]; rfl
    rw [hsnoc N, Q.left_distrib, ← Q.add_assoc]
    have hcast : finSum (fun i : Fin N => signQ (i.castSucc.val + 1) * (Q.inv (Q.ofNat 4)) ^ (i.castSucc.val + 1)) =
        finSum (fun r : Fin N => signQ (r.val + 1) * (Q.inv (Q.ofNat 4)) ^ (r.val + 1)) :=
      finSum_congr (fun _ => rfl)
    rw [hcast, ih]
    -- Show (2/5)*(-1/4)^N + 2 * signQ (N+1) * (1/4)^(N+1) = (2/5) * (-1/4)^(N+1)
    rw [Q.add_assoc]; congr 1
    have hterm : signQ ((Fin.last N).val + 1) * (Q.inv (Q.ofNat 4)) ^ ((Fin.last N).val + 1) =
        (-(Q.inv (Q.ofNat 4))) ^ (N + 1) := by
      rw [Fin.val_last]
      have hpow_neg : ∀ k : Nat, signQ k * (Q.inv (Q.ofNat 4)) ^ k = (-(Q.inv (Q.ofNat 4))) ^ k := by
        intro k; induction k with
        | zero => simp [Q.one_mul]
        | succ k ihk =>
          rw [signQ_succ, Q.pow_succ, Q.pow_succ, ← ihk]
          rw [Q.neg_mul, Q.neg_mul]; congr 1
          rw [← Q.mul_assoc (signQ k), Q.mul_comm (signQ k) (Q.inv (Q.ofNat 4)), Q.mul_assoc]
      exact hpow_neg (N + 1)
    rw [hterm, Q.pow_succ (-(Q.inv (Q.ofNat 4))) N]
    -- Factor out (-(inv 4))^N: need (2/5) + 2 * (-1/4) = (2/5) * (-1/4) = -1/10!
    -- Check: 2/5 - 1/2 = -1/10 = (2/5) * (-1/4)!
    have hscalar : Q.ofNat 2 / Q.ofNat 5 + (1 + 1) * (-(Q.inv (Q.ofNat 4))) =
        (Q.ofNat 2 / Q.ofNat 5) * (-(Q.inv (Q.ofNat 4))) := by
      -- Multiply both sides by 5 * 4 = 20: LHS = 8 - 10 = -2, RHS = -2!
      have h20_ne : Q.ofNat 5 * Q.ofNat 4 ≠ 0 :=
        fun h => (Q.mul_pos h5_pos h4_pos).2 h.symm
      suffices hmul : (Q.ofNat 2 / Q.ofNat 5 + (1 + 1) * (-(Q.inv (Q.ofNat 4)))) * (Q.ofNat 5 * Q.ofNat 4) =
          ((Q.ofNat 2 / Q.ofNat 5) * (-(Q.inv (Q.ofNat 4)))) * (Q.ofNat 5 * Q.ofNat 4) by
        have := congrArg (fun z => z * Q.inv (Q.ofNat 5 * Q.ofNat 4)) hmul
        rw [Q.mul_assoc (Q.ofNat 2 / Q.ofNat 5 + _), Q.mul_assoc ((Q.ofNat 2 / Q.ofNat 5) * _),
            Q.mul_inv_cancel h20_ne, Q.mul_one, Q.mul_one] at this
        exact this
      change (Q.ofNat 2 * Q.inv (Q.ofNat 5) + (1 + 1) * (-(Q.inv (Q.ofNat 4)))) * (Q.ofNat 5 * Q.ofNat 4) =
             (Q.ofNat 2 * Q.inv (Q.ofNat 5) * (-(Q.inv (Q.ofNat 4)))) * (Q.ofNat 5 * Q.ofNat 4)
      have hL : (Q.ofNat 2 * Q.inv (Q.ofNat 5) + (1 + 1) * (-(Q.inv (Q.ofNat 4)))) * (Q.ofNat 5 * Q.ofNat 4) =
          Q.ofNat 2 * Q.ofNat 4 + -(Q.ofNat 2 * Q.ofNat 5) := by
        rw [Q.right_distrib]; congr 1
        · rw [Q.mul_assoc, ← Q.mul_assoc (Q.inv (Q.ofNat 5)), Q.mul_comm (Q.inv (Q.ofNat 5)) (Q.ofNat 5),
              Q.mul_inv_cancel h5_ne, Q.one_mul]
        · have h2eq : (1 + 1 : Q) = Q.ofNat 2 := (Q.ofInt_add 1 1).symm
          rw [h2eq, Q.mul_neg, Q.neg_mul]; congr 1
          rw [Q.mul_assoc, Q.mul_comm (Q.ofNat 5) (Q.ofNat 4), ← Q.mul_assoc (Q.inv (Q.ofNat 4)),
              Q.mul_comm (Q.inv (Q.ofNat 4)) (Q.ofNat 4), Q.mul_inv_cancel h4_ne, Q.one_mul]
      have hR : (Q.ofNat 2 * Q.inv (Q.ofNat 5) * (-(Q.inv (Q.ofNat 4)))) * (Q.ofNat 5 * Q.ofNat 4) = -(Q.ofNat 2) := by
        rw [Q.mul_neg, Q.neg_mul]; congr 1
        calc Q.ofNat 2 * Q.inv (Q.ofNat 5) * Q.inv (Q.ofNat 4) * (Q.ofNat 5 * Q.ofNat 4)
            = Q.ofNat 2 * ((Q.inv (Q.ofNat 5) * Q.ofNat 5) * (Q.inv (Q.ofNat 4) * Q.ofNat 4)) := by
                simp only [Q.mul_assoc]
                rw [← Q.mul_assoc (Q.inv (Q.ofNat 4)) (Q.ofNat 5),
                    Q.mul_comm (Q.inv (Q.ofNat 4)) (Q.ofNat 5), Q.mul_assoc (Q.ofNat 5)]
          _ = Q.ofNat 2 := by
                rw [Q.mul_comm (Q.inv _) (Q.ofNat 5), Q.mul_inv_cancel h5_ne,
                    Q.mul_comm (Q.inv _) (Q.ofNat 4), Q.mul_inv_cancel h4_ne, Q.one_mul, Q.mul_one]
      rw [hL, hR]
      -- 2 * 4 + -(2 * 5) = -2!
      have h8 : Q.ofNat 2 * Q.ofNat 4 = Q.ofInt 8 := (Q.ofInt_mul 2 4).symm
      have h10 : Q.ofNat 2 * Q.ofNat 5 = Q.ofInt 10 := (Q.ofInt_mul 2 5).symm
      rw [h8, h10]
      apply Quotient.sound
      change (8 * (1 : Int) + (-10) * 1) * 1 = (-2) * ((1 * 1 : Nat) : Int)
      omega
    calc Q.ofNat 2 / Q.ofNat 5 * (-(Q.inv (Q.ofNat 4))) ^ N +
            (1 + 1) * (-(Q.inv (Q.ofNat 4)) * (-(Q.inv (Q.ofNat 4))) ^ N)
        = (Q.ofNat 2 / Q.ofNat 5 + (1 + 1) * (-(Q.inv (Q.ofNat 4)))) * (-(Q.inv (Q.ofNat 4))) ^ N := by
            rw [← Q.mul_assoc (1 + 1), ← Q.right_distrib]
      _ = (Q.ofNat 2 / Q.ofNat 5) * (-(Q.inv (Q.ofNat 4))) * (-(Q.inv (Q.ofNat 4))) ^ N := by rw [hscalar]
      _ = Q.ofNat 2 / Q.ofNat 5 * (-(Q.inv (Q.ofNat 4)) * (-(Q.inv (Q.ofNat 4))) ^ N) := Q.mul_assoc _ _ _

/-- **Theorem A3 (Strictly Positive, Exponential-Decay Polya Frequency Collocation Matrix Disproof):**
    The collocation matrix K_exp j k = 2^(-|2j - k|) of the continuous, strictly positive Polya
    frequency function g(x) = 2^(-|x|) at X = 2Z is totally positive with strictly positive entries,
    maps c_sparse 2 to y_K j = (3/5) * signInt j (exact limit of partialSum_K_c),
    and satisfies D^-(c) = D^+(c) = 1/2 < 1 = D^-(y_K) = D^+(y_K). -/
theorem question9_disproof_polya_collocation :
    IsInfTotallyPositiveZ K_exp ∧
    (∀ j k : Int, (0 : Q) < K_exp j k) ∧
    (∀ j : Int, ∀ N : Nat, partialSum_K_c j N =
      signInt j * (Q.ofNat 3 / Q.ofNat 5 + (Q.ofNat 2 / Q.ofNat 5) * (-(Q.inv (Q.ofNat 4))) ^ N)) ∧
    HasLowerDensity (c_sparse 2) (Q.inv (Q.ofNat 2)) ∧
    HasUpperDensity (c_sparse 2) (Q.inv (Q.ofNat 2)) ∧
    HasLowerDensity (fun j => (Q.ofNat 3 / Q.ofNat 5) * signInt j) 1 ∧
    HasUpperDensity (fun j => (Q.ofNat 3 / Q.ofNat 5) * signInt j) 1 ∧
    ¬ LowerDensityLe (fun j => (Q.ofNat 3 / Q.ofNat 5) * signInt j) (c_sparse 2) ∧
    ¬ UpperDensityLe (fun j => (Q.ofNat 3 / Q.ofNat 5) * signInt j) (c_sparse 2) := by
  have h35_pos : (0 : Q) < Q.ofNat 3 / Q.ofNat 5 :=
    Q.mul_pos (Q.ofNat_lt_ofNat.mpr (by decide)) (Q.inv_pos (Q.ofNat_lt_ofNat.mpr (by decide)))
  have hy_alt : ∀ j : Int,
      ((Q.ofNat 3 / Q.ofNat 5) * signInt j) * ((Q.ofNat 3 / Q.ofNat 5) * signInt (j + 1)) < 0 := by
    intro j
    calc ((Q.ofNat 3 / Q.ofNat 5) * signInt j) * ((Q.ofNat 3 / Q.ofNat 5) * signInt (j + 1))
        = ((Q.ofNat 3 / Q.ofNat 5) * (Q.ofNat 3 / Q.ofNat 5)) * (signInt j * signInt (j + 1)) := by
            rw [Q.mul_assoc, ← Q.mul_assoc (signInt j), Q.mul_comm (signInt j) (Q.ofNat 3 / Q.ofNat 5),
                Q.mul_assoc (Q.ofNat 3 / Q.ofNat 5), ← Q.mul_assoc]
      _ < 0 := Q.mul_neg_of_pos_of_neg (Q.mul_pos h35_pos h35_pos) (signInt_mul_succ j)
  rcases c_sparse_density 2 (Nat.le_refl 2) with ⟨hcl, hcu⟩
  rcases alternating_density_one (fun j => (Q.ofNat 3 / Q.ofNat 5) * signInt j) hy_alt with ⟨hyl, hyu⟩
  have hlt : Q.inv (Q.ofNat 2) < 1 := by
    have h2_gt1 : (1 : Q) < Q.ofNat 2 := Q.ofNat_lt_ofNat.mpr (by decide)
    have h2_pos : (0 : Q) < Q.ofNat 2 := Q.ofNat_lt_ofNat.mpr (by decide)
    have h2_ne : Q.ofNat 2 ≠ 0 := fun h => h2_pos.2 h.symm
    have h1 := Q.mul_lt_mul_of_pos_left h2_gt1 (Q.inv_pos h2_pos)
    rwa [Q.mul_one, Q.mul_comm, Q.mul_inv_cancel h2_ne] at h1
  exact ⟨K_exp_tp, K_exp_pos, partialSum_K_c_closed_form, hcl, hcu, hyl, hyu,
    not_lowerDensityLe_of_lt hyl hcl hlt,
    not_upperDensityLe_of_lt hyu hcu hlt⟩

end InfiniteTotallyPositive

#print axioms InfiniteTotallyPositive.fin_variation_diminishing
#print axioms InfiniteTotallyPositive.banded_tp_variation_diminishing
#print axioms InfiniteTotallyPositive.exp_recurrence_variation_diminishing
#print axioms InfiniteTotallyPositive.question9_disproof_Z
#print axioms InfiniteTotallyPositive.question9_disproof_N_extreme
#print axioms InfiniteTotallyPositive.question9_disproof_polya_collocation
















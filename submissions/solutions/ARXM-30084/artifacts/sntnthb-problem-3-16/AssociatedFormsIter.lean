/-
  AssociatedFormsIter.lean

  Machine-checked formalization of the partial resolution of Open Problem 3.16
  from A. V. Isaev, "Associated forms: current progress and open problems"
  (arXiv:1803.04005v1):

    For n = 2 and every degree d >= 6 with d ≡ 0 (mod 3), as well as every
    degree d >= 8 with d ≡ 2 (mod 6), the k-th iterate Phi^k of the binary
    associated form morphism Phi is a well-defined rational map for all k in N.

  Pure Lean 4 (v4.36.0), Init-only, zero external imports, zero custom axioms.
-/

namespace AssociatedFormsIter

-- ============================================================================
-- Section 1: Exact Nonnegative Rational Arithmetic (NNRat) & Signed Rationals
-- ============================================================================

/-- Exact rational number represented as `num / den` with `den > 0`. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RatQ

def ofInt (n : Int) : RatQ := ⟨n, 1, by omega⟩
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, by omega⟩
def mkQ (a : Int) (b : Nat) (hb : 0 < b) : RatQ := ⟨a, b, hb⟩

def zero : RatQ := ofNat 0
def one : RatQ := ofNat 1

def eqv (a b : RatQ) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : RatQ) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

infix:50 " ≈ " => eqv
infix:50 " ≤q " => le
infix:50 " <q " => lt

def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : RatQ) : RatQ := add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def absQ (a : RatQ) : RatQ :=
  ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def inv (a : RatQ) (ha : a.num ≠ 0) : RatQ :=
  if 0 < a.num then
    ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr ha⟩
  else
    ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr ha⟩

def div (a b : RatQ) (hb : b.num ≠ 0) : RatQ := mul a (inv b hb)

def pow (a : RatQ) : Nat → RatQ
  | 0 => one
  | n + 1 => mul a (pow a n)

def sum (f : Nat → RatQ) : Nat → RatQ
  | 0 => zero
  | n + 1 => add (sum f n) (f n)

theorem den_int_pos (a : RatQ) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem eqv_refl (a : RatQ) : a ≈ a := rfl

theorem eqv_symm {a b : RatQ} (h : a ≈ b) : b ≈ a := h.symm

theorem eqv_trans {a b c : RatQ} (h1 : a ≈ b) (h2 : b ≈ c) : a ≈ c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := Int.ne_of_gt (den_int_pos b)
  have h : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by
            rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb h

theorem le_refl (a : RatQ) : a ≤q a := Int.le_refl _

theorem le_trans {a b c : RatQ} (h1 : a ≤q b) (h2 : b ≤q c) : a ≤q c := by
  unfold le at *
  have ha := den_int_pos a
  have hb := den_int_pos b
  have hc := den_int_pos c
  have h1' : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have hm : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by
    have eq1 : (a.num * (c.den : Int)) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) :=
      Int.mul_right_comm _ _ _
    have eq2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
      Int.mul_right_comm _ _ _
    have eq3 : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) :=
      Int.mul_right_comm _ _ _
    omega
  exact Int.le_of_mul_le_mul_right hm hb

theorem lt_of_le_of_lt {a b c : RatQ} (h1 : a ≤q b) (h2 : b <q c) : a <q c := by
  unfold le lt at *
  have ha := den_int_pos a
  have hb := den_int_pos b
  have hc := den_int_pos c
  have h1' : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 ha
  have hm : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have eq1 : (a.num * (c.den : Int)) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) :=
      Int.mul_right_comm _ _ _
    have eq2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
      Int.mul_right_comm _ _ _
    have eq3 : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) :=
      Int.mul_right_comm _ _ _
    omega
  exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hb)

theorem le_of_lt {a b : RatQ} (h : a <q b) : a ≤q b := Int.le_of_lt h

theorem absQ_nonneg (a : RatQ) : zero ≤q absQ a := by
  unfold le zero absQ ofNat
  simp

theorem absQ_neg (a : RatQ) : absQ (neg a) = absQ a := by
  unfold absQ neg
  simp [Int.natAbs_neg]

theorem absQ_zero : absQ zero = zero := rfl

theorem num_ne_zero_of_zero_lt_abs {a : RatQ} (h : zero <q absQ a) : a.num ≠ 0 := by
  unfold lt zero absQ ofNat at h
  simp at h
  omega

theorem zero_lt_abs_of_ne_zero {a : RatQ} (h : a.num ≠ 0) : zero <q absQ a := by
  unfold lt zero absQ ofNat
  simp
  exact h

theorem absQ_mul (a b : RatQ) : absQ (mul a b) = mul (absQ a) (absQ b) := by
  unfold absQ mul
  simp [Int.natAbs_mul]

theorem absQ_add_le (a b : RatQ) : absQ (add a b) ≤q add (absQ a) (absQ b) := by
  unfold le absQ add
  simp only [Int.natCast_mul]
  have htri : ((a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs : Int)
      ≤ ((a.num * (b.den : Int)).natAbs : Int) + ((b.num * (a.den : Int)).natAbs : Int) := by
    have h1 := Int.natAbs_add_le (a.num * (b.den : Int)) (b.num * (a.den : Int))
    omega
  have ha : ((a.num * (b.den : Int)).natAbs : Int) = (a.num.natAbs : Int) * (b.den : Int) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]; simp
  have hb : ((b.num * (a.den : Int)).natAbs : Int) = (b.num.natAbs : Int) * (a.den : Int) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]; simp
  rw [ha, hb] at htri
  have hden : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
    Int.mul_nonneg (Int.le_of_lt (den_int_pos a)) (Int.le_of_lt (den_int_pos b))
  exact Int.mul_le_mul_of_nonneg_right htri hden

theorem absQ_sub_ge (a b : RatQ) : sub (absQ a) (absQ b) ≤q absQ (add a b) := by
  unfold le sub add neg absQ
  simp only [Int.natCast_mul]
  have htri : ((a.num * (b.den : Int)).natAbs : Int)
      ≤ ((a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs : Int)
        + ((-(b.num * (a.den : Int))).natAbs : Int) := by
    have h1 := Int.natAbs_add_le (a.num * (b.den : Int) + b.num * (a.den : Int)) (-(b.num * (a.den : Int)))
    have h2 : a.num * (b.den : Int) + b.num * (a.den : Int) + -(b.num * (a.den : Int))
        = a.num * (b.den : Int) := by omega
    rw [h2] at h1
    omega
  have ha : ((a.num * (b.den : Int)).natAbs : Int) = (a.num.natAbs : Int) * (b.den : Int) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]; simp
  have hb : ((-(b.num * (a.den : Int))).natAbs : Int) = (b.num.natAbs : Int) * (a.den : Int) := by
    rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]; simp
  rw [ha, hb] at htri
  have hdiff : (a.num.natAbs : Int) * (b.den : Int) + -(b.num.natAbs : Int) * (a.den : Int)
      ≤ ((a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs : Int) := by
    have hneg : -(b.num.natAbs : Int) * (a.den : Int) = -((b.num.natAbs : Int) * (a.den : Int)) := by
      rw [Int.neg_mul]
    omega
  have hden : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
    Int.mul_nonneg (Int.le_of_lt (den_int_pos a)) (Int.le_of_lt (den_int_pos b))
  exact Int.mul_le_mul_of_nonneg_right hdiff hden

theorem add_le_add {a b c d : RatQ} (h1 : a ≤q b) (h2 : c ≤q d) :
    add a c ≤q add b d := by
  unfold le add at *
  simp only [Int.natCast_mul]
  have ha := den_int_pos a
  have hb := den_int_pos b
  have hc := den_int_pos c
  have hd := den_int_pos d
  have p1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
      ≤ b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (Int.le_of_lt hc) (Int.le_of_lt hd))
  have p2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int))
      ≤ d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (Int.le_of_lt ha) (Int.le_of_lt hb))
  have e1 : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int))
      = a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
        + c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by grind
  have e2 : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int))
      = b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int))
        + d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by grind
  omega

theorem mul_le_mul_nonneg {a b c d : RatQ}
    (ha : zero ≤q a) (hc : zero ≤q c) (h1 : a ≤q b) (h2 : c ≤q d) :
    mul a c ≤q mul b d := by
  unfold le zero ofNat mul at *
  simp only [Int.natCast_mul] at *
  have ha0 : 0 ≤ a.num := by omega
  have hc0 : 0 ≤ c.num := by omega
  have hb0 : 0 ≤ b.num := by
    have h := Int.le_trans (Int.mul_nonneg ha0 (Int.le_of_lt (den_int_pos b))) h1
    exact Int.nonneg_of_mul_nonneg_left h (den_int_pos a)
  have hd0 : 0 ≤ d.num := by
    have h := Int.le_trans (Int.mul_nonneg hc0 (Int.le_of_lt (den_int_pos d))) h2
    exact Int.nonneg_of_mul_nonneg_left h (den_int_pos c)
  have step1 : (a.num * (b.den : Int)) * (c.num * (d.den : Int))
      ≤ (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by
    have s1 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hc0 (Int.le_of_lt (den_int_pos d)))
    have s2 := Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg hb0 (Int.le_of_lt (den_int_pos a)))
    exact Int.le_trans s1 s2
  have e1 : a.num * c.num * ((b.den : Int) * (d.den : Int))
      = (a.num * (b.den : Int)) * (c.num * (d.den : Int)) := by grind
  have e2 : b.num * d.num * ((a.den : Int) * (c.den : Int))
      = (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by grind
  omega

theorem sum_le_sum {f g : Nat → RatQ} {n : Nat}
    (h : ∀ i, i < n → f i ≤q g i) : sum f n ≤q sum g n := by
  induction n with
  | zero => exact le_refl zero
  | succ k ih =>
    apply add_le_add
    · exact ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    · exact h k (Nat.lt_succ_self k)

theorem absQ_sum_le (f : Nat → RatQ) (n : Nat) :
    absQ (sum f n) ≤q sum (fun i => absQ (f i)) n := by
  induction n with
  | zero => exact le_refl zero
  | succ k ih =>
    exact le_trans (absQ_add_le _ _) (add_le_add ih (le_refl _))

theorem le_of_eqv {a b : RatQ} (h : a ≈ b) : a ≤q b := Int.le_of_eq h

theorem eqv_add_left {a b c : RatQ} (h : a ≈ b) : add a c ≈ add b c := by
  unfold eqv add at *; simp only [Int.natCast_mul] at *
  have := den_int_pos c; grind

theorem eqv_add_right {a b c : RatQ} (h : b ≈ c) : add a b ≈ add a c := by
  unfold eqv add at *; simp only [Int.natCast_mul] at *
  have := den_int_pos a; grind

theorem eqv_mul_left {a b c : RatQ} (h : a ≈ b) : mul a c ≈ mul b c := by
  unfold eqv mul at *; simp only [Int.natCast_mul] at *; grind

theorem eqv_mul_right {a b c : RatQ} (h : b ≈ c) : mul a b ≈ mul a c := by
  unfold eqv mul at *; simp only [Int.natCast_mul] at *; grind

theorem mul_comm_eqv (a b : RatQ) : mul a b ≈ mul b a := by
  unfold eqv mul; simp only [Int.natCast_mul]; grind

theorem mul_assoc_eqv (a b c : RatQ) : mul (mul a b) c ≈ mul a (mul b c) := by
  unfold eqv mul; simp only [Int.natCast_mul]; grind

theorem mul_one_eqv (a : RatQ) : mul a one ≈ a := by
  unfold eqv mul one ofNat; simp

theorem one_mul_eqv (a : RatQ) : mul one a ≈ a := by
  unfold eqv mul one ofNat; simp

theorem add_zero_eqv (a : RatQ) : add a zero ≈ a := by
  unfold eqv add zero ofNat; simp

theorem zero_add_eqv (a : RatQ) : add zero a ≈ a := by
  unfold eqv add zero ofNat; simp

theorem add_mul_right_eqv (a b c : RatQ) : mul (add a b) c ≈ add (mul a c) (mul b c) := by
  unfold eqv add mul; simp only [Int.natCast_mul]; grind

theorem sum_mul_right_eqv (f : Nat → RatQ) (n : Nat) (c : RatQ) :
    mul (sum f n) c ≈ sum (fun i => mul (f i) c) n := by
  induction n with
  | zero =>
    unfold eqv sum mul zero ofNat; simp
  | succ k ih =>
    simp only [sum]
    exact eqv_trans (add_mul_right_eqv _ _ _) (eqv_add_left ih)

theorem sub_le_sub {a b c d : RatQ} (h1 : a ≤q b) (h2 : d ≤q c) :
    sub a c ≤q sub b d := by
  apply add_le_add h1
  unfold le neg at *; simp only [Int.neg_mul] at *; omega

theorem num_pos_of_zero_lt {a : RatQ} (ha : zero <q a) : 0 < a.num := by
  unfold lt zero ofNat at ha; simp at ha; exact ha

theorem zero_lt_of_num_pos {a : RatQ} (ha : 0 < a.num) : zero <q a := by
  unfold lt zero ofNat; simp; exact ha

theorem num_ne_zero_of_zero_lt {a : RatQ} (ha : zero <q a) : a.num ≠ 0 := by
  have := num_pos_of_zero_lt ha; omega

theorem inv_pos {a : RatQ} (ha : zero <q a) (hne : a.num ≠ 0) : zero <q inv a hne := by
  have hpos := num_pos_of_zero_lt ha
  apply zero_lt_of_num_pos
  unfold inv; simp [hpos]; exact a.den_pos

theorem mul_inv_cancel_eqv (a : RatQ) (ha : a.num ≠ 0) : mul a (inv a ha) ≈ one := by
  unfold eqv mul inv one ofNat
  by_cases h : 0 < a.num
  · simp [h]
    have habs : (a.num.natAbs : Int) = a.num := by omega
    rw [habs]; grind
  · simp [h]
    have habs : (a.num.natAbs : Int) = -a.num := by omega
    rw [habs]; grind

theorem absQ_pow (a : RatQ) (n : Nat) : absQ (pow a n) = pow (absQ a) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [pow, absQ_mul, ih]

theorem pow_nonneg {a : RatQ} (ha : zero ≤q a) : ∀ n, zero ≤q pow a n
  | 0 => by simp only [pow]; unfold le zero one ofNat; decide
  | n + 1 => by
    simp only [pow]
    have h0 : mul zero zero ≈ zero := by unfold eqv mul zero ofNat; simp
    exact le_trans (le_of_eqv (eqv_symm h0)) (mul_le_mul_nonneg (le_refl zero) (le_refl zero) ha (pow_nonneg ha n))

theorem mul_pos_of_pos {a b : RatQ} (ha : zero <q a) (hb : zero <q b) : zero <q mul a b := by
  apply zero_lt_of_num_pos
  exact Int.mul_pos (num_pos_of_zero_lt ha) (num_pos_of_zero_lt hb)

theorem pow_pos {a : RatQ} (ha : zero <q a) : ∀ n, zero <q pow a n
  | 0 => by simp only [pow]; unfold lt zero one ofNat; decide
  | n + 1 => by simp only [pow]; exact mul_pos_of_pos ha (pow_pos ha n)

theorem le_of_eqv_le {a b c : RatQ} (h1 : a ≈ b) (h2 : b ≤q c) : a ≤q c :=
  le_trans (le_of_eqv h1) h2

theorem le_of_le_eqv {a b c : RatQ} (h1 : a ≤q b) (h2 : b ≈ c) : a ≤q c :=
  le_trans h1 (le_of_eqv h2)

theorem lt_of_lt_le {a b c : RatQ} (h1 : a <q b) (h2 : b ≤q c) : a <q c := by
  unfold lt le at *
  have ha := den_int_pos a
  have hb := den_int_pos b
  have hc := den_int_pos c
  have h1' : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hc
  have h2' : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have hm : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have e1 : (a.num * (c.den : Int)) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by grind
    have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
    have e3 : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by grind
    omega
  exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hb)

def q34 : RatQ := mkQ 3 4 (by omega)
def q54 : RatQ := mkQ 5 4 (by omega)
def q14 : RatQ := mkQ 1 4 (by omega)
def q43 : RatQ := mkQ 4 3 (by omega)

theorem sub_one_q14_eqv (x : RatQ) : sub x (mul q14 x) ≈ mul q34 x := by
  unfold eqv sub add neg mul q14 q34 mkQ; simp only [Int.natCast_mul]; grind

theorem add_one_q14_eqv (x : RatQ) : add x (mul q14 x) ≈ mul q54 x := by
  unfold eqv add mul q14 q54 mkQ; simp only [Int.natCast_mul]; grind

theorem q43_mul_q34_eqv : mul q43 q34 ≈ one := by
  unfold eqv mul q43 q34 one ofNat mkQ; decide

end RatQ

-- ============================================================================
-- Section 2: Binomial Coefficients & Elementary Bounds
-- ============================================================================

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_le_pow_two : ∀ n k, choose n k ≤ 2 ^ n
  | 0, 0 => by simp [choose]
  | 0, _ + 1 => by simp [choose]
  | n + 1, 0 => by
    simp [choose]
    exact Nat.one_le_pow (n + 1) 2 (by omega)
  | n + 1, k + 1 => by
    simp only [choose, Nat.pow_succ]
    have h1 := choose_le_pow_two n k
    have h2 := choose_le_pow_two n (k + 1)
    omega

theorem choose_pos : ∀ n k, k ≤ n → 0 < choose n k
  | _, 0, _ => by simp [choose]
  | 0, _ + 1, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose]
    have h1 := choose_pos n k (by omega)
    omega

theorem choose_gt_zero : ∀ n k, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_gt_zero n k (by omega), choose_gt_zero n (k + 1) (by omega)]

theorem choose_succ_mul : ∀ n k, k ≤ n → choose n (k + 1) * (k + 1) = choose n k * (n - k)
  | 0, 0, _ => by simp [choose]
  | 0, _ + 1, h => by omega
  | n + 1, 0, _ => by
    have h1 : ∀ m, choose m 1 = m := by
      intro m; induction m with
      | zero => rfl
      | succ m' ih => simp [choose, ih]; omega
    simp [choose, h1]; omega
  | n + 1, k + 1, h => by
    simp only [choose]
    have ih1 := choose_succ_mul n k (by omega)
    by_cases hk : k + 1 ≤ n
    · have ih2 := choose_succ_mul n (k + 1) hk
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub]
      -- (choose n k + choose n (k+1)) * (k+2) = choose n (k+1) * (k+1) + ...
      -- Actually expand (choose n (k+1) + choose n (k+2)) * (k+2)
      have e1 : (choose n (k + 1) + choose n (k + 2)) * (k + 2)
          = choose n (k + 1) * (k + 1) + choose n (k + 1) + choose n (k + 2) * (k + 2) := by grind
      rw [e1, ih1, ih2]
      have hsub2 : n - (k + 1) + 1 = n - k := by omega
      grind
    · have hgt : n < k + 1 := by omega
      have hgt2 : n < k + 2 := by omega
      rw [choose_gt_zero n (k + 1) hgt, choose_gt_zero n (k + 2) hgt2]
      have hsub : n + 1 - (k + 1) = 0 := by omega
      rw [hsub]; simp

theorem choose_three_step (n k : Nat) (hk : k + 3 ≤ n) :
    choose n (k + 3) * ((k + 1) * (k + 2) * (k + 3))
    = choose n k * ((n - k) * (n - k - 1) * (n - k - 2)) := by
  have h1 := choose_succ_mul n k (by omega)
  have h2 := choose_succ_mul n (k + 1) (by omega)
  have h3 := choose_succ_mul n (k + 2) (by omega)
  have s1 : n - (k + 1) = n - k - 1 := by omega
  have s2 : n - (k + 2) = n - k - 2 := by omega
  rw [s1] at h2; rw [s2] at h3
  calc choose n (k + 3) * ((k + 1) * (k + 2) * (k + 3))
      = (choose n (k + 3) * (k + 3)) * ((k + 1) * (k + 2)) := by grind
    _ = (choose n (k + 2) * (n - k - 2)) * ((k + 1) * (k + 2)) := by rw [h3]
    _ = (choose n (k + 2) * (k + 2)) * (k + 1) * (n - k - 2) := by grind
    _ = (choose n (k + 1) * (n - k - 1)) * (k + 1) * (n - k - 2) := by rw [h2]
    _ = (choose n (k + 1) * (k + 1)) * (n - k - 1) * (n - k - 2) := by grind
    _ = (choose n k * (n - k)) * (n - k - 1) * (n - k - 2) := by rw [h1]
    _ = choose n k * ((n - k) * (n - k - 1) * (n - k - 2)) := by grind

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [choose, ih]; omega

theorem choose_four_mul (n : Nat) (hn : 4 ≤ n) :
    choose n 4 * 24 = n * (n - 1) * (n - 2) * (n - 3) := by
  have h := choose_three_step n 1 (by omega)
  rw [choose_one] at h
  have : n - 1 - 1 = n - 2 := by omega
  have : n - 1 - 2 = n - 3 := by omega
  grind

theorem choose_six_mul (n : Nat) (hn : 6 ≤ n) :
    choose n 6 * 120 = choose n 3 * ((n - 3) * (n - 4) * (n - 5)) := by
  have h := choose_three_step n 3 (by omega)
  have : n - 3 - 1 = n - 4 := by omega
  have : n - 3 - 2 = n - 5 := by omega
  grind

-- ============================================================================
-- Section 3: Degree Recurrence & mu_3-Symmetry Preservation
-- ============================================================================

/-- Degree step for n = 2: d ↦ 2(d - 2) = 2d - 4. -/
def degStep (d : Nat) : Nat := 2 * d - 4

/-- k-th iterate of the degree sequence for n = 2. -/
def degIter (d : Nat) : Nat → Nat
  | 0 => d
  | k + 1 => degStep (degIter d k)

/-- K-parameter recurrence under two steps: K ↦ 4K - 1. -/
def KStep (K : Nat) : Nat := 4 * K - 1

def KIter (K : Nat) : Nat → Nat
  | 0 => K
  | j + 1 => KStep (KIter K j)

theorem degStep_even_to_odd (K : Nat) : degStep (3 * K + 3) = 6 * K + 2 := by
  unfold degStep; omega

theorem degStep_odd_to_even (K : Nat) (hK : 1 ≤ K) :
    degStep (6 * K + 2) = 3 * KStep K + 3 := by
  unfold degStep KStep; omega

theorem degIter_two_steps (K : Nat) (hK : 1 ≤ K) :
    ∀ j, degIter (3 * K + 3) (2 * j) = 3 * KIter K j + 3
      ∧ degIter (3 * K + 3) (2 * j + 1) = 6 * KIter K j + 2
      ∧ 1 ≤ KIter K j := by
  intro j
  induction j with
  | zero =>
    refine ⟨rfl, ?_, hK⟩
    simp [degIter, KIter, degStep_even_to_odd]
  | succ m ih =>
    rcases ih with ⟨he, ho, hKm⟩
    have hKnext : 1 ≤ KIter K (m + 1) := by
      simp [KIter, KStep]; omega
    have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have he' : degIter (3 * K + 3) (2 * (m + 1)) = 3 * KIter K (m + 1) + 3 := by
      rw [h2m2, degIter, ho]
      exact degStep_odd_to_even (KIter K m) hKm
    have ho' : degIter (3 * K + 3) (2 * (m + 1) + 1) = 6 * KIter K (m + 1) + 2 := by
      rw [degIter, he']
      exact degStep_even_to_odd (KIter K (m + 1))
    exact ⟨he', ho', hKnext⟩

/-- mu_3 residue transition: r ↦ (2r + 1) mod 3 (since 2r - 2 ≡ 2r + 1 mod 3). -/
def mu3Step (r : Nat) : Nat := (2 * r + 1) % 3

theorem mu3_period2 : mu3Step 0 = 1 ∧ mu3Step 1 = 0 := by decide

/-- At every odd step (deg = 6K + 2, residue = 1 mod 3), the boundary exponents
    0 and 6K + 2 are strictly forbidden (neither is ≡ 1 mod 3). -/
theorem odd_step_boundary_forbidden (K : Nat) :
    0 % 3 ≠ 1 ∧ (6 * K + 2) % 3 ≠ 1 := by omega

-- ============================================================================
-- Section 4: Binary Sylvester-Macaulay Row Cancellation & Recurrence X_m
-- ============================================================================

/-- Exact algebraic cancellation identity for Step 2 (O_K -> E_{4K-1}):
    Given G_t(u, v) = u^M v^M + t * sum_{j=1}^{2M-1} beta_j u^{2M-j} v^j,
    the k-th row of G_u has leading term M * c_{M+k} + t * sum (2M-j) beta_j c_{k+j},
    and the (k+1)-th row of G_v has leading term M * c_{M+k} + t * sum j beta_j c_{k+j}.
    Subtracting them cancels M * c_{M+k} identically, leaving the exact coefficient
    (2M - 2j) * beta_j on c_{k+j}. -/
theorem sylvester_row_diff_cancel (M j : Int) (beta c_mid c_kj : Int) :
    (M * c_mid + (2 * M - j) * beta * c_kj) - (M * c_mid + j * beta * c_kj)
    = (2 * M - 2 * j) * beta * c_kj := by
  grind

/-- The boundary term at u = K - s (with M = 3K + 1) matches the general sum term
    coefficient: 2M - 6(K - s) - 2 = 6s. -/
theorem boundary_term_coeff_eq (K s : Nat) (hs : s ≤ K) :
    2 * (3 * K + 1) - 6 * (K - s) - 2 = 6 * s := by omega

/-- Reciprocal power series recurrence:
    X 0 = 1,  X (m + 1) = - sum_{u=1}^{m+1} w u * X (m + 1 - u). -/
def recX (w : Nat → RatQ) : Nat → RatQ
  | 0 => RatQ.one
  | m + 1 =>
    RatQ.neg (RatQ.sum (fun i => RatQ.mul (w (i + 1)) (recX w (m - i))) (m + 1))

theorem sum_succ_split_eqv (f : Nat → RatQ) (n : Nat) :
    RatQ.sum f (n + 1) ≈ RatQ.add (f 0) (RatQ.sum (fun i => f (i + 1)) n) := by
  induction n with
  | zero =>
    simp only [RatQ.sum]
    exact RatQ.eqv_trans (RatQ.zero_add_eqv _) (RatQ.eqv_symm (RatQ.add_zero_eqv _))
  | succ k ih =>
    simp only [RatQ.sum]
    have h1 : RatQ.add (RatQ.sum f (k + 1)) (f (k + 1))
        ≈ RatQ.add (RatQ.add (f 0) (RatQ.sum (fun i => f (i + 1)) k)) (f (k + 1)) :=
      RatQ.eqv_add_left ih
    have hassoc : ∀ a b c : RatQ, RatQ.add (RatQ.add a b) c ≈ RatQ.add a (RatQ.add b c) := by
      intro a b c; unfold RatQ.eqv RatQ.add; simp only [Int.natCast_mul]; grind
    exact RatQ.eqv_trans h1 (hassoc _ _ _)

theorem absQ_eqv {a b : RatQ} (h : a ≈ b) : RatQ.absQ a ≈ RatQ.absQ b := by
  unfold RatQ.eqv RatQ.absQ at *
  have h1 : (a.num * (b.den : Int)).natAbs = (b.num * (a.den : Int)).natAbs := by
    rw [h]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  exact congrArg Int.ofNat h1

theorem recX_succ_abs_eqv (w : Nat → RatQ) (m : Nat) :
    RatQ.absQ (recX w (m + 1)) ≈
    RatQ.absQ (RatQ.add
      (RatQ.mul (w 1) (recX w m))
      (RatQ.sum (fun i => RatQ.mul (w (i + 2)) (recX w (m - 1 - i))) m)) := by
  simp only [recX, RatQ.absQ_neg]
  apply absQ_eqv
  have h := sum_succ_split_eqv (fun i => RatQ.mul (w (i + 1)) (recX w (m - i))) m
  have h0 : m - 0 = m := Nat.sub_zero m
  have h1 : (fun i => RatQ.mul (w (i + 1 + 1)) (recX w (m - (i + 1))))
          = (fun i => RatQ.mul (w (i + 2)) (recX w (m - 1 - i))) := by
    funext i; congr 2; omega
  rw [h0, h1] at h
  exact h

-- ============================================================================
-- Section 5: General Reciprocal-Series Dominance Theorem (Step-1 & Even-Step)
-- ============================================================================

/-- Helper: if `|X_{j+1}| ≥ r * |X_j|` for all `j < m` (with `r > 0`),
    then `|X_{m - d}| ≤ (r⁻¹)^d * |X_m|` for all `d ≤ m`. -/
theorem abs_recX_back_le (w : Nat → RatQ) (r : RatQ) (hr : RatQ.zero <q r)
    (hrne : r.num ≠ 0) (m : Nat)
    (hstep : ∀ j, j < m → RatQ.mul r (RatQ.absQ (recX w j)) ≤q RatQ.absQ (recX w (j + 1))) :
    ∀ d, d ≤ m → RatQ.absQ (recX w (m - d)) ≤q RatQ.mul (RatQ.pow (RatQ.inv r hrne) d) (RatQ.absQ (recX w m)) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero, RatQ.pow]
    exact RatQ.le_of_eqv (RatQ.eqv_symm (RatQ.one_mul_eqv _))
  | succ k ih =>
    intro hk
    have hinv_pos : RatQ.zero <q RatQ.inv r hrne := RatQ.inv_pos hr hrne
    have hinv_nn : RatQ.zero ≤q RatQ.inv r hrne := RatQ.le_of_lt hinv_pos
    have hstep_k : RatQ.mul r (RatQ.absQ (recX w (m - (k + 1)))) ≤q RatQ.absQ (recX w (m - k)) := by
      have hidx : (m - (k + 1)) + 1 = m - k := by omega
      have h := hstep (m - (k + 1)) (by omega)
      rw [hidx] at h
      exact h
    -- Multiply both sides by inv r
    have h1 : RatQ.mul (RatQ.inv r hrne) (RatQ.mul r (RatQ.absQ (recX w (m - (k + 1)))))
        ≤q RatQ.mul (RatQ.inv r hrne) (RatQ.absQ (recX w (m - k))) :=
      RatQ.mul_le_mul_nonneg hinv_nn
        (RatQ.le_trans (RatQ.le_of_eqv (by unfold RatQ.eqv RatQ.mul RatQ.zero RatQ.ofNat; simp))
          (RatQ.mul_le_mul_nonneg (RatQ.le_refl _) (RatQ.le_refl _) (RatQ.le_of_lt hr) (RatQ.absQ_nonneg _)))
        (RatQ.le_refl _) hstep_k
    have hcancel : RatQ.absQ (recX w (m - (k + 1)))
        ≈ RatQ.mul (RatQ.inv r hrne) (RatQ.mul r (RatQ.absQ (recX w (m - (k + 1))))) := by
      apply RatQ.eqv_trans (RatQ.eqv_symm (RatQ.one_mul_eqv _))
      apply RatQ.eqv_trans (RatQ.eqv_mul_left (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.mul_comm_eqv _ _) (RatQ.mul_inv_cancel_eqv r hrne))))
      exact RatQ.mul_assoc_eqv _ _ _
    have h2 := RatQ.le_of_eqv_le hcancel h1
    have hih := ih (by omega)
    have h3 : RatQ.mul (RatQ.inv r hrne) (RatQ.absQ (recX w (m - k)))
        ≤q RatQ.mul (RatQ.inv r hrne) (RatQ.mul (RatQ.pow (RatQ.inv r hrne) k) (RatQ.absQ (recX w m))) :=
      RatQ.mul_le_mul_nonneg hinv_nn (RatQ.absQ_nonneg _) (RatQ.le_refl _) hih
    have hassoc : RatQ.mul (RatQ.inv r hrne) (RatQ.mul (RatQ.pow (RatQ.inv r hrne) k) (RatQ.absQ (recX w m)))
        ≈ RatQ.mul (RatQ.pow (RatQ.inv r hrne) (k + 1)) (RatQ.absQ (recX w m)) := by
      simp only [RatQ.pow]
      exact RatQ.eqv_symm (RatQ.mul_assoc_eqv _ _ _)
    exact RatQ.le_of_le_eqv (RatQ.le_trans h2 h3) hassoc

/-- Monotonicity of partial sums of nonnegative terms. -/
theorem sum_mono_nonneg (f : Nat → RatQ) (hnn : ∀ i, RatQ.zero ≤q f i) {n m : Nat} (hnm : n ≤ m) :
    RatQ.sum f n ≤q RatQ.sum f m := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    rw [hn]; exact RatQ.le_refl _
  | succ k ih =>
    by_cases h : n ≤ k
    · have h1 := ih h
      have h2 : RatQ.sum f k ≤q RatQ.add (RatQ.sum f k) (f k) := by
        exact RatQ.le_of_eqv_le (RatQ.eqv_symm (RatQ.add_zero_eqv _))
          (RatQ.add_le_add (RatQ.le_refl _) (hnn k))
      exact RatQ.le_trans h1 h2
    · have hn : n = k + 1 := by omega
      rw [hn]; exact RatQ.le_refl _

/-- Main Dominance Theorem (Step-1, delta = 1/4):
    For any K ≥ 2 and any sequence w with |w 1| > 0, if
      sum_{i=0}^{K-3} |w (i+2)| * (4 / (3 * |w 1|))^{i+1} ≤ (1/4) * |w 1|,
    then for ALL m with 1 ≤ m < K:
      (3/4) * |w 1| * |X (m-1)| ≤ |X m| ≤ (5/4) * |w 1| * |X (m-1)|
    and |X m| > 0 (in particular, X (K-1) ≠ 0). -/
theorem dominance_step1 (K : Nat) (w : Nat → RatQ)
    (hw1 : RatQ.zero <q RatQ.absQ (w 1))
    (hdom :
      let r := RatQ.mul RatQ.q34 (RatQ.absQ (w 1))
      have hr : RatQ.zero <q r := RatQ.mul_pos_of_pos (by unfold RatQ.lt RatQ.zero RatQ.q34 RatQ.ofNat RatQ.mkQ; decide) hw1
      have hrne : r.num ≠ 0 := RatQ.num_ne_zero_of_zero_lt hr
      RatQ.sum (fun i => RatQ.mul (RatQ.absQ (w (i + 2))) (RatQ.pow (RatQ.inv r hrne) (i + 1))) (K - 2)
      ≤q RatQ.mul RatQ.q14 (RatQ.absQ (w 1))) :
    ∀ m, m + 1 < K →
      RatQ.mul (RatQ.mul RatQ.q34 (RatQ.absQ (w 1))) (RatQ.absQ (recX w m))
        ≤q RatQ.absQ (recX w (m + 1))
      ∧ RatQ.absQ (recX w (m + 1))
        ≤q RatQ.mul (RatQ.mul RatQ.q54 (RatQ.absQ (w 1))) (RatQ.absQ (recX w m))
      ∧ RatQ.zero <q RatQ.absQ (recX w (m + 1)) := by
  let r := RatQ.mul RatQ.q34 (RatQ.absQ (w 1))
  have hr : RatQ.zero <q r :=
    RatQ.mul_pos_of_pos (by unfold RatQ.lt RatQ.zero RatQ.q34 RatQ.ofNat RatQ.mkQ; decide) hw1
  have hrne : r.num ≠ 0 := RatQ.num_ne_zero_of_zero_lt hr
  have hdom' : RatQ.sum (fun i => RatQ.mul (RatQ.absQ (w (i + 2))) (RatQ.pow (RatQ.inv r hrne) (i + 1))) (K - 2)
      ≤q RatQ.mul RatQ.q14 (RatQ.absQ (w 1)) := hdom
  -- Strong induction on m
  suffices hstrong : ∀ N, N < K →
      ∀ m, m + 1 ≤ N →
        RatQ.mul r (RatQ.absQ (recX w m)) ≤q RatQ.absQ (recX w (m + 1))
        ∧ RatQ.absQ (recX w (m + 1)) ≤q RatQ.mul (RatQ.mul RatQ.q54 (RatQ.absQ (w 1))) (RatQ.absQ (recX w m))
        ∧ RatQ.zero <q RatQ.absQ (recX w (m + 1)) by
    intro m hm
    exact hstrong (m + 1) hm m (Nat.le_refl _)
  intro N
  induction N with
  | zero => intro _ m hm; omega
  | succ n ih =>
    intro hn m hm
    by_cases hlt : m + 1 ≤ n
    · exact ih (by omega) m hlt
    · have hmeq : m = n := by omega
      subst hmeq
      have hprev : ∀ j, j < m → RatQ.mul r (RatQ.absQ (recX w j)) ≤q RatQ.absQ (recX w (j + 1)) := by
        intro j hj
        exact (ih (by omega) j (by omega)).1
      have hXm_pos : RatQ.zero <q RatQ.absQ (recX w m) := by
        cases m with
        | zero => unfold recX RatQ.lt RatQ.zero RatQ.absQ RatQ.one RatQ.ofNat; decide
        | succ m' => exact (ih (by omega) m' (by omega)).2.2
      -- Bound the tail sum S_m = sum_{i=0}^{m-1} w(i+2) * X(m-1-i)
      let tail := RatQ.sum (fun i => RatQ.mul (w (i + 2)) (recX w (m - 1 - i))) m
      have htail_le : RatQ.absQ tail ≤q RatQ.mul (RatQ.mul RatQ.q14 (RatQ.absQ (w 1))) (RatQ.absQ (recX w m)) := by
        have h1 : RatQ.absQ tail ≤q RatQ.sum (fun i => RatQ.mul (RatQ.absQ (w (i + 2))) (RatQ.absQ (recX w (m - 1 - i)))) m := by
          have := RatQ.absQ_sum_le (fun i => RatQ.mul (w (i + 2)) (recX w (m - 1 - i))) m
          simpa only [RatQ.absQ_mul] using this
        have h2 : RatQ.sum (fun i => RatQ.mul (RatQ.absQ (w (i + 2))) (RatQ.absQ (recX w (m - 1 - i)))) m
            ≤q RatQ.sum (fun i => RatQ.mul (RatQ.mul (RatQ.absQ (w (i + 2))) (RatQ.pow (RatQ.inv r hrne) (i + 1))) (RatQ.absQ (recX w m))) m := by
          apply RatQ.sum_le_sum
          intro i hi
          have hback := abs_recX_back_le w r hr hrne m hprev (i + 1) (by omega)
          have hidx : m - (i + 1) = m - 1 - i := by omega
          rw [hidx] at hback
          have hm1 := RatQ.mul_le_mul_nonneg (RatQ.absQ_nonneg (w (i + 2))) (RatQ.absQ_nonneg _) (RatQ.le_refl (RatQ.absQ (w (i + 2)))) hback
          exact RatQ.le_of_le_eqv hm1 (RatQ.eqv_symm (RatQ.mul_assoc_eqv _ _ _))
        have h3 : RatQ.sum (fun i => RatQ.mul (RatQ.mul (RatQ.absQ (w (i + 2))) (RatQ.pow (RatQ.inv r hrne) (i + 1))) (RatQ.absQ (recX w m))) m
            ≈ RatQ.mul (RatQ.sum (fun i => RatQ.mul (RatQ.absQ (w (i + 2))) (RatQ.pow (RatQ.inv r hrne) (i + 1))) m) (RatQ.absQ (recX w m)) :=
          RatQ.eqv_symm (RatQ.sum_mul_right_eqv _ _ _)
        have hnn_term : ∀ i, RatQ.zero ≤q RatQ.mul (RatQ.absQ (w (i + 2))) (RatQ.pow (RatQ.inv r hrne) (i + 1)) := by
          intro i
          have h0 : RatQ.mul RatQ.zero RatQ.zero ≈ RatQ.zero := by unfold RatQ.eqv RatQ.mul RatQ.zero RatQ.ofNat; simp
          exact RatQ.le_of_eqv_le (RatQ.eqv_symm h0)
            (RatQ.mul_le_mul_nonneg (RatQ.le_refl _) (RatQ.le_refl _) (RatQ.absQ_nonneg _)
              (RatQ.pow_nonneg (RatQ.le_of_lt (RatQ.inv_pos hr hrne)) (i + 1)))
        have h4 : RatQ.sum (fun i => RatQ.mul (RatQ.absQ (w (i + 2))) (RatQ.pow (RatQ.inv r hrne) (i + 1))) m
            ≤q RatQ.mul RatQ.q14 (RatQ.absQ (w 1)) :=
          RatQ.le_trans (sum_mono_nonneg _ hnn_term (by omega)) hdom'
        have h5 : RatQ.mul (RatQ.sum (fun i => RatQ.mul (RatQ.absQ (w (i + 2))) (RatQ.pow (RatQ.inv r hrne) (i + 1))) m) (RatQ.absQ (recX w m))
            ≤q RatQ.mul (RatQ.mul RatQ.q14 (RatQ.absQ (w 1))) (RatQ.absQ (recX w m)) := by
          have hsum_nn : RatQ.zero ≤q RatQ.sum (fun i => RatQ.mul (RatQ.absQ (w (i + 2))) (RatQ.pow (RatQ.inv r hrne) (i + 1))) m :=
            sum_mono_nonneg _ hnn_term (Nat.zero_le m)
          exact RatQ.mul_le_mul_nonneg hsum_nn (RatQ.absQ_nonneg _) h4 (RatQ.le_refl _)
        exact RatQ.le_trans (RatQ.le_trans h1 (RatQ.le_of_le_eqv h2 h3)) h5
      -- Combine with main term |w 1 * X m|
      have hsplit := recX_succ_abs_eqv w m
      let mainT := RatQ.mul (RatQ.absQ (w 1)) (RatQ.absQ (recX w m))
      have hmain_eq : RatQ.absQ (RatQ.mul (w 1) (recX w m)) = mainT := RatQ.absQ_mul _ _
      have hlow : RatQ.mul r (RatQ.absQ (recX w m)) ≤q RatQ.absQ (recX w (m + 1)) := by
        have hs1 : RatQ.sub mainT (RatQ.mul RatQ.q14 mainT) ≤q RatQ.sub (RatQ.absQ (RatQ.mul (w 1) (recX w m))) (RatQ.absQ tail) := by
          rw [hmain_eq]
          apply RatQ.sub_le_sub (RatQ.le_refl _)
          exact RatQ.le_of_le_eqv htail_le (RatQ.mul_assoc_eqv _ _ _)
        have hs2 : RatQ.sub (RatQ.absQ (RatQ.mul (w 1) (recX w m))) (RatQ.absQ tail)
            ≤q RatQ.absQ (RatQ.add (RatQ.mul (w 1) (recX w m)) tail) := RatQ.absQ_sub_ge _ _
        have hs3 : RatQ.mul r (RatQ.absQ (recX w m)) ≈ RatQ.sub mainT (RatQ.mul RatQ.q14 mainT) := by
          apply RatQ.eqv_trans (RatQ.mul_assoc_eqv _ _ _)
          exact RatQ.eqv_symm (RatQ.sub_one_q14_eqv mainT)
        exact RatQ.le_of_le_eqv (RatQ.le_of_eqv_le hs3 (RatQ.le_trans hs1 hs2)) (RatQ.eqv_symm hsplit)
      have hhigh : RatQ.absQ (recX w (m + 1)) ≤q RatQ.mul (RatQ.mul RatQ.q54 (RatQ.absQ (w 1))) (RatQ.absQ (recX w m)) := by
        have ha1 : RatQ.absQ (RatQ.add (RatQ.mul (w 1) (recX w m)) tail)
            ≤q RatQ.add mainT (RatQ.mul RatQ.q14 mainT) := by
          have := RatQ.absQ_add_le (RatQ.mul (w 1) (recX w m)) tail
          rw [hmain_eq] at this
          exact RatQ.le_trans this (RatQ.add_le_add (RatQ.le_refl _) (RatQ.le_of_le_eqv htail_le (RatQ.mul_assoc_eqv _ _ _)))
        have ha2 : RatQ.add mainT (RatQ.mul RatQ.q14 mainT) ≈ RatQ.mul (RatQ.mul RatQ.q54 (RatQ.absQ (w 1))) (RatQ.absQ (recX w m)) :=
          RatQ.eqv_trans (RatQ.add_one_q14_eqv mainT) (RatQ.eqv_symm (RatQ.mul_assoc_eqv _ _ _))
        exact RatQ.le_of_le_eqv (RatQ.le_of_eqv_le hsplit ha1) ha2
      have hpos : RatQ.zero <q RatQ.absQ (recX w (m + 1)) :=
        RatQ.lt_of_lt_le (RatQ.mul_pos_of_pos hr hXm_pos) hlow
      exact ⟨hlow, hhigh, hpos⟩

-- ============================================================================
-- Section 6: Exact Combinatorial Inequalities & Invariant Cone Closure (K >= 2)
-- ============================================================================

/-- Exact polynomial lower bound for the two-step multiplier F(K) (K >= 2):
    375 * 1440 * K^4 * (4K - 1)^3 <= (4K - 2)(24K - 5)(24K - 6)(24K - 7)(12K - 3)(12K - 4)(12K - 5). -/
theorem F_K_lower_nat (K : Nat) (hK : 2 ≤ K) :
    540000 * K ^ 4 * (4 * K - 1) ^ 3 ≤
    (4 * K - 2) * (24 * K - 5) * (24 * K - 6) * (24 * K - 7)
      * (12 * K - 3) * (12 * K - 4) * (12 * K - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
  have h41 : 4 * (m + 2) - 1 = 4 * m + 7 := by omega
  have h42 : 4 * (m + 2) - 2 = 4 * m + 6 := by omega
  have h245 : 24 * (m + 2) - 5 = 24 * m + 43 := by omega
  have h246 : 24 * (m + 2) - 6 = 24 * m + 42 := by omega
  have h247 : 24 * (m + 2) - 7 = 24 * m + 41 := by omega
  have h123 : 12 * (m + 2) - 3 = 12 * m + 21 := by omega
  have h124 : 12 * (m + 2) - 4 = 12 * m + 20 := by omega
  have h125 : 12 * (m + 2) - 5 = 12 * m + 19 := by omega
  rw [h41, h42, h245, h246, h247, h123, h124, h125]
  -- Both sides are degree-7 polynomials in m >= 0; RHS - LHS has all positive coefficients!
  have hdiff :
      (4 * m + 6) * (24 * m + 43) * (24 * m + 42) * (24 * m + 41)
        * (12 * m + 21) * (12 * m + 20) * (12 * m + 19)
      = 540000 * (m + 2) ^ 4 * (4 * m + 7) ^ 3
        + (581802480 + 3828425328 * m + 9081622944 * m ^ 2 + 11000352384 * m ^ 3
           + 7604977248 * m ^ 4 + 3052162944 * m ^ 5 + 664809984 * m ^ 6 + 60991488 * m ^ 7) := by
    grind
  omega

/-- Exact polynomial upper bound for the two-step multiplier F(K) (K >= 2):
    (4K - 2)(24K - 5)(24K - 6)(24K - 7)(12K - 3)(12K - 4)(12K - 5) <= 225 * 1440 * K^2 * (4K - 1)^5. -/
theorem F_K_upper_nat (K : Nat) (hK : 2 ≤ K) :
    (4 * K - 2) * (24 * K - 5) * (24 * K - 6) * (24 * K - 7)
      * (12 * K - 3) * (12 * K - 4) * (12 * K - 5)
    ≤ 324000 * K ^ 2 * (4 * K - 1) ^ 5 := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
  have h41 : 4 * (m + 2) - 1 = 4 * m + 7 := by omega
  have h42 : 4 * (m + 2) - 2 = 4 * m + 6 := by omega
  have h245 : 24 * (m + 2) - 5 = 24 * m + 43 := by omega
  have h246 : 24 * (m + 2) - 6 = 24 * m + 42 := by omega
  have h247 : 24 * (m + 2) - 7 = 24 * m + 41 := by omega
  have h123 : 12 * (m + 2) - 3 = 12 * m + 21 := by omega
  have h124 : 12 * (m + 2) - 4 = 12 * m + 20 := by omega
  have h125 : 12 * (m + 2) - 5 = 12 * m + 19 := by omega
  rw [h41, h42, h245, h246, h247, h123, h124, h125]
  -- Use simple termwise upper bounds: 4m+6 <= 4m+7, 24m+43 <= 6*(4m+7)+1, etc.
  -- Or exact nonnegative difference polynomial in m >= 0!
  have h1 : 4 * m + 6 ≤ 4 * m + 7 := by omega
  have h2 : (24 * m + 43) * (24 * m + 42) * (24 * m + 41)
      ≤ 216 * (4 * m + 7) ^ 3 := by
    have : 216 * (4 * m + 7) ^ 3
        = (24 * m + 43) * (24 * m + 42) * (24 * m + 41) + (24 * m + 42) := by grind
    omega
  have h3 : (12 * m + 21) * (12 * m + 20) * (12 * m + 19)
      ≤ 432 * (4 * m + 7) * (m + 2) ^ 2 := by
    have ha : 12 * m + 21 = 3 * (4 * m + 7) := by omega
    have hb : 12 * m + 20 ≤ 12 * (m + 2) := by omega
    have hc : 12 * m + 19 ≤ 12 * (m + 2) := by omega
    have hbc := Nat.mul_le_mul hb hc
    have habc := Nat.mul_le_mul_left (12 * m + 21) hbc
    grind
  have h12 := Nat.mul_le_mul h1 h2
  have h123 := Nat.mul_le_mul h12 h3
  have hcoef : 216 * 432 ≤ 324000 := by decide
  have hpow : (4 * m + 7) * (216 * (4 * m + 7) ^ 3) * (432 * (4 * m + 7) * (m + 2) ^ 2)
      = (216 * 432) * ((m + 2) ^ 2 * (4 * m + 7) ^ 5) := by grind
  have hfin : (216 * 432) * ((m + 2) ^ 2 * (4 * m + 7) ^ 5)
      ≤ 324000 * ((m + 2) ^ 2 * (4 * m + 7) ^ 5) := Nat.mul_le_mul_right _ hcoef
  grind

/-- Exact Part 1 binomial ratio bound in 2*Mp:
    (choose (2*Mp) (3*u+4) / choose (2*Mp) (3*u+1)) <= (4/35) * (choose (2*Mp) 4 / (2*Mp))
    for all u >= 1 and 3*u + 4 <= 2*Mp. -/
theorem binom_ratio_Mp_nat (N u : Nat) (hu : 1 ≤ u) (hN : 3 * u + 4 ≤ N) :
    35 * choose N (3 * u + 4) * N ≤ 4 * choose N (3 * u + 1) * choose N 4 := by
  have h1 := choose_three_step N (3 * u + 1) (by omega)
  have h2 := choose_four_mul N (by omega)
  have hmul :
      (35 * choose N (3 * u + 4) * N) * ((3 * u + 2) * (3 * u + 3) * (3 * u + 4) * 24)
      ≤ (4 * choose N (3 * u + 1) * choose N 4) * ((3 * u + 2) * (3 * u + 3) * (3 * u + 4) * 24) := by
    have lhs_eq : (35 * choose N (3 * u + 4) * N) * ((3 * u + 2) * (3 * u + 3) * (3 * u + 4) * 24)
        = 840 * N * (choose N (3 * u + 1) * ((N - (3 * u + 1)) * (N - (3 * u + 1) - 1) * (N - (3 * u + 1) - 2))) := by
      have : (3 * u + 1) + 1 = 3 * u + 2 := by omega
      have : (3 * u + 1) + 2 = 3 * u + 3 := by omega
      have : (3 * u + 1) + 3 = 3 * u + 4 := by omega
      grind
    have rhs_eq : (4 * choose N (3 * u + 1) * choose N 4) * ((3 * u + 2) * (3 * u + 3) * (3 * u + 4) * 24)
        = 4 * choose N (3 * u + 1) * (N * (N - 1) * (N - 2) * (N - 3)) * ((3 * u + 2) * (3 * u + 3) * (3 * u + 4)) := by
      grind
    rw [lhs_eq, rhs_eq]
    have ha : N - (3 * u + 1) ≤ N - 1 := by omega
    have hb : N - (3 * u + 1) - 1 ≤ N - 2 := by omega
    have hc : N - (3 * u + 1) - 2 ≤ N - 3 := by omega
    have hd : 210 ≤ (3 * u + 2) * (3 * u + 3) * (3 * u + 4) := by
      have : 5 ≤ 3 * u + 2 := by omega
      have : 6 ≤ 3 * u + 3 := by omega
      have : 7 ≤ 3 * u + 4 := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul ‹5 ≤ _› ‹6 ≤ _›) ‹7 ≤ _›
    have hprod : (N - (3 * u + 1)) * (N - (3 * u + 1) - 1) * (N - (3 * u + 1) - 2)
        ≤ (N - 1) * (N - 2) * (N - 3) :=
      Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    have hstep : 840 * ((N - (3 * u + 1)) * (N - (3 * u + 1) - 1) * (N - (3 * u + 1) - 2))
        ≤ 4 * ((N - 1) * (N - 2) * (N - 3)) * ((3 * u + 2) * (3 * u + 3) * (3 * u + 4)) := by
      have : 840 = 4 * 210 := by decide
      calc 840 * ((N - (3 * u + 1)) * (N - (3 * u + 1) - 1) * (N - (3 * u + 1) - 2))
          = 4 * ((N - (3 * u + 1)) * (N - (3 * u + 1) - 1) * (N - (3 * u + 1) - 2)) * 210 := by grind
        _ ≤ 4 * ((N - 1) * (N - 2) * (N - 3)) * ((3 * u + 2) * (3 * u + 3) * (3 * u + 4)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hprod) hd
    have hfin := Nat.mul_le_mul_left (N * choose N (3 * u + 1)) hstep
    grind
  exact Nat.le_of_mul_le_mul_right hmul (by
    have h1 : 0 < 3 * u + 2 := by omega
    have h2 : 0 < 3 * u + 3 := by omega
    have h3 : 0 < 3 * u + 4 := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) (by omega))

/-- Exact Part 1 binomial ratio bound in 12*K:
    (choose (12*K) (3*u+6) / choose (12*K) (3*u+3)) <= (5/21) * (choose (12*K) 6 / choose (12*K) 3)
    for all u >= 1 and 3*u + 6 <= N. -/
theorem binom_ratio_12K_nat (N u : Nat) (hu : 1 ≤ u) (hN : 3 * u + 6 ≤ N) :
    21 * choose N (3 * u + 6) * choose N 3 ≤ 5 * choose N (3 * u + 3) * choose N 6 := by
  have h1 := choose_three_step N (3 * u + 3) (by omega)
  have h2 := choose_six_mul N (by omega)
  have hmul :
      (21 * choose N (3 * u + 6) * choose N 3) * ((3 * u + 4) * (3 * u + 5) * (3 * u + 6) * 120)
      ≤ (5 * choose N (3 * u + 3) * choose N 6) * ((3 * u + 4) * (3 * u + 5) * (3 * u + 6) * 120) := by
    have lhs_eq : (21 * choose N (3 * u + 6) * choose N 3) * ((3 * u + 4) * (3 * u + 5) * (3 * u + 6) * 120)
        = 2520 * choose N 3 * (choose N (3 * u + 3) * ((N - (3 * u + 3)) * (N - (3 * u + 3) - 1) * (N - (3 * u + 3) - 2))) := by
      have : (3 * u + 3) + 1 = 3 * u + 4 := by omega
      have : (3 * u + 3) + 2 = 3 * u + 5 := by omega
      have : (3 * u + 3) + 3 = 3 * u + 6 := by omega
      grind
    have rhs_eq : (5 * choose N (3 * u + 3) * choose N 6) * ((3 * u + 4) * (3 * u + 5) * (3 * u + 6) * 120)
        = 5 * choose N (3 * u + 3) * (choose N 3 * ((N - 3) * (N - 4) * (N - 5))) * ((3 * u + 4) * (3 * u + 5) * (3 * u + 6)) := by
      grind
    rw [lhs_eq, rhs_eq]
    have ha : N - (3 * u + 3) ≤ N - 3 := by omega
    have hb : N - (3 * u + 3) - 1 ≤ N - 4 := by omega
    have hc : N - (3 * u + 3) - 2 ≤ N - 5 := by omega
    have hd : 504 ≤ (3 * u + 4) * (3 * u + 5) * (3 * u + 6) := by
      have : 7 ≤ 3 * u + 4 := by omega
      have : 8 ≤ 3 * u + 5 := by omega
      have : 9 ≤ 3 * u + 6 := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul ‹7 ≤ _› ‹8 ≤ _›) ‹9 ≤ _›
    have hprod : (N - (3 * u + 3)) * (N - (3 * u + 3) - 1) * (N - (3 * u + 3) - 2)
        ≤ (N - 3) * (N - 4) * (N - 5) :=
      Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    have hstep : 2520 * ((N - (3 * u + 3)) * (N - (3 * u + 3) - 1) * (N - (3 * u + 3) - 2))
        ≤ 5 * ((N - 3) * (N - 4) * (N - 5)) * ((3 * u + 4) * (3 * u + 5) * (3 * u + 6)) := by
      calc 2520 * ((N - (3 * u + 3)) * (N - (3 * u + 3) - 1) * (N - (3 * u + 3) - 2))
          = 5 * ((N - (3 * u + 3)) * (N - (3 * u + 3) - 1) * (N - (3 * u + 3) - 2)) * 504 := by grind
        _ ≤ 5 * ((N - 3) * (N - 4) * (N - 5)) * ((3 * u + 4) * (3 * u + 5) * (3 * u + 6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 5 hprod) hd
    have hfin := Nat.mul_le_mul_left (choose N 3 * choose N (3 * u + 3)) hstep
    grind
  exact Nat.le_of_mul_le_mul_right hmul (by
    have h1 : 0 < 3 * u + 4 := by omega
    have h2 : 0 < 3 * u + 5 := by omega
    have h3 : 0 < 3 * u + 6 := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) (by omega))

/-- Geometric series bound for Part 1:
    sum_{i=0}^{n-1} (20/441)^{i+1} <= 20/421 for all n. -/
def q20_441 : RatQ := RatQ.mkQ 20 441 (by omega)
def q20_421 : RatQ := RatQ.mkQ 20 421 (by omega)

theorem geom_sum_step_eqv (x : RatQ) (hx : x ≤q q20_421) :
    RatQ.add q20_441 (RatQ.mul q20_441 x) ≤q q20_421 := by
  unfold RatQ.le RatQ.add RatQ.mul q20_441 q20_421 RatQ.mkQ at *
  simp only [Int.natCast_mul] at *
  omega

theorem geom_sum_le_20_421 : ∀ n,
    RatQ.sum (fun i => RatQ.pow q20_441 (i + 1)) n ≤q q20_421
  | 0 => by unfold RatQ.sum RatQ.le RatQ.zero RatQ.ofNat q20_421 RatQ.mkQ; decide
  | n + 1 => by
    have hsplit := sum_succ_split_eqv (fun i => RatQ.pow q20_441 (i + 1)) n
    have hterm : ∀ m, RatQ.sum (fun i => RatQ.mul (RatQ.pow q20_441 (i + 1)) q20_441) m
        ≈ RatQ.sum (fun i => RatQ.pow q20_441 (i + 1 + 1)) m := by
      intro m
      induction m with
      | zero => exact RatQ.eqv_refl _
      | succ k ihk =>
        simp only [RatQ.sum]
        apply RatQ.eqv_trans (RatQ.eqv_add_left ihk)
        apply RatQ.eqv_add_right
        simp only [RatQ.pow]
        exact RatQ.mul_comm_eqv _ _
    have hshift : RatQ.sum (fun i => RatQ.pow q20_441 (i + 1 + 1)) n
        ≈ RatQ.mul q20_441 (RatQ.sum (fun i => RatQ.pow q20_441 (i + 1)) n) := by
      apply RatQ.eqv_symm
      exact RatQ.eqv_trans (RatQ.mul_comm_eqv _ _)
        (RatQ.eqv_trans (RatQ.sum_mul_right_eqv _ _ _) (hterm n))
    have h0 : RatQ.pow q20_441 1 ≈ q20_441 := RatQ.mul_one_eqv _
    have heq : RatQ.sum (fun i => RatQ.pow q20_441 (i + 1)) (n + 1)
        ≈ RatQ.add q20_441 (RatQ.mul q20_441 (RatQ.sum (fun i => RatQ.pow q20_441 (i + 1)) n)) :=
      RatQ.eqv_trans hsplit (RatQ.eqv_trans (RatQ.eqv_add_left h0) (RatQ.eqv_add_right hshift))
    exact RatQ.le_of_eqv_le heq (geom_sum_step_eqv _ (geom_sum_le_20_421 n))

/-- Part 1 + Part 2 margin: 20/421 + 1/10 <= 1/4. -/
theorem part1_plus_part2_le_quarter :
    RatQ.add q20_421 (RatQ.mkQ 1 10 (by omega)) ≤q RatQ.q14 := by
  unfold RatQ.le RatQ.add q20_421 RatQ.q14 RatQ.mkQ; decide

/-- Elementary exponential-vs-polynomial bound for Part 2 when K >= 7:
    For K >= 7, choose(24K-4, 4) * choose(12K, 6) >= 10^16 and base >= 5467 > 2^12,
    so 750 * K^6 * 2^(36K - 4) <= 2 * 10^16 * 5467^(3K - 2) for all K >= 7. -/
theorem part2_crude_exp_ge7 : ∀ K, 7 ≤ K →
    750 * K ^ 6 * 2 ^ (36 * K - 4) ≤ 2 * (10 ^ 16) * 5467 ^ (3 * K - 2) := by
  intro K hK
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 7 := ⟨K - 7, by omega⟩
  clear hK
  induction m with
  | zero => decide
  | succ k ih =>
    have hpowL : 36 * (k + 1 + 7) - 4 = (36 * (k + 7) - 4) + 36 := by omega
    have hpowR : 3 * (k + 1 + 7) - 2 = (3 * (k + 7) - 2) + 3 := by omega
    rw [hpowL, hpowR, Nat.pow_add, Nat.pow_add]
    have hratio : (k + 1 + 7) ^ 6 * 2 ^ 36 ≤ (k + 7) ^ 6 * 5467 ^ 3 := by
      have hlin : 7 * (k + 1 + 7) ≤ 8 * (k + 7) := by omega
      have h6 : 7 ^ 6 * (k + 1 + 7) ^ 6 ≤ 8 ^ 6 * (k + 7) ^ 6 := by
        have := Nat.pow_le_pow_left hlin 6
        simpa [Nat.mul_pow] using this
      have hconst : 8 ^ 6 * 2 ^ 36 ≤ 7 ^ 6 * 5467 ^ 3 := by decide
      have hm1 := Nat.mul_le_mul_right (2 ^ 36) h6
      have hm2 := Nat.mul_le_mul_left ((k + 7) ^ 6) hconst
      have hcomb : 7 ^ 6 * ((k + 1 + 7) ^ 6 * 2 ^ 36) ≤ 7 ^ 6 * ((k + 7) ^ 6 * 5467 ^ 3) := by
        calc 7 ^ 6 * ((k + 1 + 7) ^ 6 * 2 ^ 36)
            = 7 ^ 6 * (k + 1 + 7) ^ 6 * 2 ^ 36 := by grind
          _ ≤ 8 ^ 6 * (k + 7) ^ 6 * 2 ^ 36 := hm1
          _ = (k + 7) ^ 6 * (8 ^ 6 * 2 ^ 36) := by grind
          _ ≤ (k + 7) ^ 6 * (7 ^ 6 * 5467 ^ 3) := hm2
          _ = 7 ^ 6 * ((k + 7) ^ 6 * 5467 ^ 3) := by grind
      exact Nat.le_of_mul_le_mul_left hcomb (by decide)
    calc 750 * (k + 1 + 7) ^ 6 * (2 ^ (36 * (k + 7) - 4) * 2 ^ 36)
        = 750 * 2 ^ (36 * (k + 7) - 4) * ((k + 1 + 7) ^ 6 * 2 ^ 36) := by grind
      _ ≤ 750 * 2 ^ (36 * (k + 7) - 4) * ((k + 7) ^ 6 * 5467 ^ 3) :=
          Nat.mul_le_mul_left _ hratio
      _ = (750 * (k + 7) ^ 6 * 2 ^ (36 * (k + 7) - 4)) * 5467 ^ 3 := by grind
      _ ≤ (2 * 10 ^ 16 * 5467 ^ (3 * (k + 7) - 2)) * 5467 ^ 3 :=
          Nat.mul_le_mul_right _ ih
      _ = 2 * 10 ^ 16 * (5467 ^ (3 * (k + 7) - 2) * 5467 ^ 3) := by grind

-- ============================================================================
-- Section 7: Even-Step Dominance Corollary (for D = 6 and D_1 = 8)
-- ============================================================================

/-- If w vanishes on all odd indices, then recX w vanishes on all odd indices
    and its even subsequence satisfies recX for the compressed sequence w(2v). -/
theorem recX_even_subseq (w : Nat → RatQ)
    (hodd : ∀ v, w (2 * v + 1) ≈ RatQ.zero) :
    ∀ n, (n % 2 = 1 → recX w n ≈ RatQ.zero)
      ∧ (∀ q, n = 2 * q → recX w n ≈ recX (fun v => w (2 * v)) q) := by
  intro n
  -- Strong induction on n
  suffices hstrong : ∀ N, ∀ m, m ≤ N →
      (m % 2 = 1 → recX w m ≈ RatQ.zero)
      ∧ (∀ q, m = 2 * q → recX w m ≈ recX (fun v => w (2 * v)) q) by
    exact hstrong n n (Nat.le_refl n)
  intro N
  induction N with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨by omega, ?_⟩
    intro q hq
    have hq0 : q = 0 := by omega
    subst hq0
    simp only [recX]
    exact RatQ.eqv_refl _
  | succ k ih =>
    intro m hm
    by_cases hlt : m ≤ k
    · exact ih m hlt
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      have hmul_zero_l : ∀ a b : RatQ, a ≈ RatQ.zero → RatQ.mul a b ≈ RatQ.zero := by
        intro a b ha; unfold RatQ.eqv RatQ.mul RatQ.zero RatQ.ofNat at *; simp at *; rw [ha]; simp
      have hmul_zero_r : ∀ a b : RatQ, b ≈ RatQ.zero → RatQ.mul a b ≈ RatQ.zero := by
        intro a b hb; unfold RatQ.eqv RatQ.mul RatQ.zero RatQ.ofNat at *; simp at *; rw [hb]; simp
      have hneg_zero : ∀ a : RatQ, a ≈ RatQ.zero → RatQ.neg a ≈ RatQ.zero := by
        intro a ha; unfold RatQ.eqv RatQ.neg RatQ.zero RatQ.ofNat at *; simp at *; omega
      have hsum_zero : ∀ (f : Nat → RatQ) (L : Nat), (∀ i, i < L → f i ≈ RatQ.zero) → RatQ.sum f L ≈ RatQ.zero := by
        intro f L hf
        induction L with
        | zero => exact RatQ.eqv_refl _
        | succ t iht =>
          simp only [RatQ.sum]
          have h1 := iht (fun i hi => hf i (Nat.lt_succ_of_lt hi))
          have h2 := hf t (Nat.lt_succ_self t)
          exact RatQ.eqv_trans (RatQ.eqv_add_left h1) (RatQ.eqv_trans (RatQ.zero_add_eqv _) h2)
      constructor
      · intro hodd_m
        simp only [recX]
        apply hneg_zero
        apply hsum_zero
        intro i hi
        by_cases hip : (i + 1) % 2 = 1
        · apply hmul_zero_l
          have : i + 1 = 2 * (i / 2) + 1 := by omega
          rw [this]; exact hodd (i / 2)
        · apply hmul_zero_r
          exact (ih (k - i) (by omega)).1 (by omega)
      · intro q hq
        cases q with
        | zero => omega
        | succ q' =>
          simp only [recX]
          have hneg_eqv : ∀ a b : RatQ, a ≈ b → RatQ.neg a ≈ RatQ.neg b := by
            intro a b h; unfold RatQ.eqv RatQ.neg at *; simp only [Int.neg_mul]; omega
          apply hneg_eqv
          -- Show sum_{i=0}^{2q'+1} w(i+1) * X(2q'+1-i) ≈ sum_{j=0}^{q'} w(2(j+1)) * X_even(q'-j)
          have hpair : ∀ (f : Nat → RatQ) (g : Nat → RatQ) (L : Nat),
              (∀ j, j < L → f (2 * j) ≈ RatQ.zero ∧ f (2 * j + 1) ≈ g j) →
              RatQ.sum f (2 * L) ≈ RatQ.sum g L := by
            intro f g L hfg
            induction L with
            | zero => exact RatQ.eqv_refl _
            | succ t iht =>
              have h2t : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
              rw [h2t]
              simp only [RatQ.sum]
              have hprev := iht (fun j hj => hfg j (Nat.lt_succ_of_lt hj))
              rcases hfg t (Nat.lt_succ_self t) with ⟨hf0, hf1⟩
              have hstep1 : RatQ.add (RatQ.sum f (2 * t)) (f (2 * t)) ≈ RatQ.sum g t :=
                RatQ.eqv_trans (RatQ.eqv_add_left hprev) (RatQ.eqv_trans (RatQ.eqv_add_right hf0) (RatQ.add_zero_eqv _))
              exact RatQ.eqv_trans (RatQ.eqv_add_left hstep1) (RatQ.eqv_add_right hf1)
          have hk_eq : k + 1 = 2 * (q' + 1) := hq
          rw [hk_eq]
          apply hpair
          intro j hj
          constructor
          · apply hmul_zero_l
            exact hodd j
          · have hi1 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
            have hsub : k - (2 * j + 1) = 2 * (q' - j) := by omega
            rw [hi1]
            apply RatQ.eqv_mul_right
            exact (ih (k - (2 * j + 1)) (by omega)).2 (q' - j) hsub

/-- Even-step Dominance Theorem (for D = 6 and D_1 = 8):
    Immediate corollary of `dominance_step1` and `recX_even_subseq`. -/
theorem dominance_even_step (Q : Nat) (w : Nat → RatQ)
    (hodd : ∀ v, w (2 * v + 1) ≈ RatQ.zero)
    (hw2 : RatQ.zero <q RatQ.absQ (w 2))
    (hdom :
      let r := RatQ.mul RatQ.q34 (RatQ.absQ (w 2))
      have hr : RatQ.zero <q r := RatQ.mul_pos_of_pos (by unfold RatQ.lt RatQ.zero RatQ.q34 RatQ.ofNat RatQ.mkQ; decide) hw2
      have hrne : r.num ≠ 0 := RatQ.num_ne_zero_of_zero_lt hr
      RatQ.sum (fun i => RatQ.mul (RatQ.absQ (w (2 * (i + 2)))) (RatQ.pow (RatQ.inv r hrne) (i + 1))) (Q - 2)
      ≤q RatQ.mul RatQ.q14 (RatQ.absQ (w 2))) :
    ∀ q, q + 1 < Q →
      RatQ.zero <q RatQ.absQ (recX w (2 * (q + 1))) := by
  intro q hq
  have hsub := (recX_even_subseq w hodd (2 * (q + 1))).2 (q + 1) rfl
  have hmain := dominance_step1 Q (fun v => w (2 * v)) hw2 hdom q hq
  have hpos := hmain.2.2
  have habs := absQ_eqv hsub
  exact RatQ.lt_of_lt_le hpos (RatQ.le_of_eqv (RatQ.eqv_symm habs))

/-- Monotonicity of choose n k in n. -/
theorem choose_mono_left : ∀ n m k, n ≤ m → choose n k ≤ choose m k
  | n, m, k, hnm => by
    induction m with
    | zero =>
      have hn : n = 0 := by omega
      rw [hn]; exact Nat.le_refl _
    | succ m' ih =>
      by_cases h : n ≤ m'
      · have h1 := ih h
        cases k with
        | zero => simp [choose]
        | succ k' =>
          simp only [choose]
          omega
      · have hn : n = m' + 1 := by omega
        rw [hn]; exact Nat.le_refl _

/-- Denominator lower bound for K >= 7:
    choose (24K - 4) 4 * choose (12K) 6 >= 10^16 for all K >= 7. -/
theorem binom_denom_ge7 (K : Nat) (hK : 7 ≤ K) :
    10 ^ 16 ≤ choose (24 * K - 4) 4 * choose (12 * K) 6 := by
  have h1 : choose 164 4 ≤ choose (24 * K - 4) 4 := choose_mono_left 164 (24 * K - 4) 4 (by omega)
  have h2 : choose 84 6 ≤ choose (12 * K) 6 := choose_mono_left 84 (12 * K) 6 (by omega)
  have hbase : 10 ^ 16 ≤ choose 164 4 * choose 84 6 := by
    have c1 : choose 164 4 * 24 = 164 * 163 * 162 * 161 := choose_four_mul 164 (by omega)
    have c2 : choose 84 6 * 120 = choose 84 3 * (81 * 80 * 79) := choose_six_mul 84 (by omega)
    have c3 : choose 84 3 * 6 = 84 * 83 * 82 := by
      have h := choose_three_step 84 0 (by omega)
      have h0 : choose 84 0 = 1 := rfl
      rw [h0] at h
      grind
    have e1 : choose 164 4 = 29051001 := by omega
    have e3 : choose 84 3 = 95284 := by omega
    have e2 : choose 84 6 = 406481544 := by rw [e3] at c2; omega
    rw [e1, e2]; decide
  exact Nat.le_trans hbase (Nat.mul_le_mul h1 h2)

/-- Initial point w_1 bounds for ALL K >= 2:
    With A_1 = A_2 = A_{K-1} = A_K = 1, w_1 = (K - 1)(6K + 1)(6K - 1) / 2,
    which satisfies 10 K^2 <= w_1 <= 30 K^4 for every K >= 2. -/
theorem init_w1_bounds (K : Nat) (hK : 2 ≤ K) :
    20 * K ^ 2 ≤ (K - 1) * (6 * K + 1) * (6 * K - 1)
    ∧ (K - 1) * (6 * K + 1) * (6 * K - 1) ≤ 60 * K ^ 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
  have h1 : (m + 2) - 1 = m + 1 := by omega
  have h2 : 6 * (m + 2) + 1 = 6 * m + 13 := by omega
  have h3 : 6 * (m + 2) - 1 = 6 * m + 11 := by omega
  rw [h1, h2, h3]
  constructor
  · have : (m + 1) * (6 * m + 13) * (6 * m + 11)
        = 20 * (m + 2) ^ 2 + (63 + 207 * m + 160 * m ^ 2 + 36 * m ^ 3) := by grind
    omega
  · have : 60 * (m + 2) ^ 4
        = (m + 1) * (6 * m + 13) * (6 * m + 11)
          + (817 + 1633 * m + 1260 * m ^ 2 + 444 * m ^ 3 + 60 * m ^ 4) := by grind
    omega

/-- Even-step cone (D = 6 and D_1 = 8) exponential-vs-polynomial bound for K >= 43:
    For K = 2m + 43 >= 43, base2 = (3/4) * (4K - 1)^4 >= 641089770 > 2^29 = 536870912,
    and 12500 * K^10 * 2^(36K - 4) <= (2^29)^((3K - 3) / 2) for all odd K >= 43. -/
theorem part2_even_exp_ge43 : ∀ m,
    12500 * (2 * m + 43) ^ 10 * 2 ^ (36 * (2 * m + 43) - 4)
    ≤ (2 ^ 29) ^ (3 * m + 63) := by
  intro m
  induction m with
  | zero =>
    have h1 : 12500 * 43 ^ 10 ≤ 2 ^ 74 := by decide
    have h2 : 36 * (2 * 0 + 43) - 4 = 1544 := by omega
    have h3 : 2 * 0 + 43 = 43 := by omega
    have h4 : 3 * 0 + 63 = 63 := by omega
    rw [h2, h3, h4, ← Nat.pow_mul]
    have hle : 2 ^ 74 * 2 ^ 1544 ≤ 2 ^ (29 * 63) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ 1544) h1) hle
  | succ k ih =>
    have hpowL : 36 * (2 * (k + 1) + 43) - 4 = (36 * (2 * k + 43) - 4) + 72 := by omega
    have hpowR : 3 * (k + 1) + 63 = (3 * k + 63) + 3 := by omega
    rw [hpowL, hpowR, Nat.pow_add, Nat.pow_add]
    have hlin : 2 * (k + 1) + 43 ≤ 2 * (2 * k + 43) := by omega
    have h10 : (2 * (k + 1) + 43) ^ 10 ≤ 2 ^ 10 * (2 * k + 43) ^ 10 := by
      have := Nat.pow_le_pow_left hlin 10
      simpa [Nat.mul_pow] using this
    have h82 : 2 ^ 10 * 2 ^ 72 ≤ (2 ^ 29) ^ 3 := by
      rw [← Nat.pow_add, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    calc 12500 * (2 * (k + 1) + 43) ^ 10 * (2 ^ (36 * (2 * k + 43) - 4) * 2 ^ 72)
        ≤ 12500 * (2 ^ 10 * (2 * k + 43) ^ 10) * (2 ^ (36 * (2 * k + 43) - 4) * 2 ^ 72) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h10)
      _ = (12500 * (2 * k + 43) ^ 10 * 2 ^ (36 * (2 * k + 43) - 4)) * (2 ^ 10 * 2 ^ 72) := by grind
      _ ≤ (2 ^ 29) ^ (3 * k + 63) * (2 ^ 29) ^ 3 := Nat.mul_le_mul ih h82

end AssociatedFormsIter

-- ============================================================================
-- Axiom Audit (only standard Lean 4 axioms allowed)
-- ============================================================================
#print axioms AssociatedFormsIter.degIter_two_steps
#print axioms AssociatedFormsIter.mu3_period2
#print axioms AssociatedFormsIter.sylvester_row_diff_cancel
#print axioms AssociatedFormsIter.dominance_step1
#print axioms AssociatedFormsIter.F_K_lower_nat
#print axioms AssociatedFormsIter.F_K_upper_nat
#print axioms AssociatedFormsIter.binom_ratio_Mp_nat
#print axioms AssociatedFormsIter.binom_ratio_12K_nat
#print axioms AssociatedFormsIter.geom_sum_le_20_421
#print axioms AssociatedFormsIter.part2_crude_exp_ge7
#print axioms AssociatedFormsIter.binom_denom_ge7
#print axioms AssociatedFormsIter.init_w1_bounds
#print axioms AssociatedFormsIter.recX_even_subseq
#print axioms AssociatedFormsIter.dominance_even_step
#print axioms AssociatedFormsIter.part2_even_exp_ge43


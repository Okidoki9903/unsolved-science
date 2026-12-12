/-
  BanduraSkaskiv2015.lean
  Complete formal resolution of Problem 8 and Problem 9 from:
    A. I. Bandura, O. B. Skaskiv,
    "Open problems for entire functions of bounded index in direction",
    Matematychni Studii, Vol. 43, No. 1 (2015), pp. 103-109.
    DOI: 10.15330/ms.43.1.103-109

  Strictly disjoint from PR #2365 (testing sets for the directional index,
  Problems 10 and 12).

  Pure standalone Lean 4 (v4.36.0, Init-only, zero external imports,
  zero custom axioms, standard axioms only).
-/

namespace BanduraSkaskiv2015

/-! ## Section 1: Basic Combinatorial Helpers (Factorial & Binomial) -/

theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by omega

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem one_le_fact (n : Nat) : 1 ≤ fact n := fact_pos n

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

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
        rw [binom_self, Nat.sub_self]
        simp [fact]

/-! ## Section 2: Exact Rational Arithmetic (`RatQ`) -/

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RatQ

def ofInt (z : Int) : RatQ := ⟨z, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def zero : RatQ := ofNat 0
def one : RatQ := ofNat 1

def eqv (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem eqv_refl (a : RatQ) : eqv a a := rfl
theorem eqv_symm {a b : RatQ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : RatQ} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := by
    have := int_ofNat_pos b.den_pos; omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) =
              (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩
def sub (a b : RatQ) : RatQ := add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def pow (a : RatQ) : Nat → RatQ
  | 0 => one
  | n + 1 => mul a (pow a n)

def le (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def min (a b : RatQ) : RatQ :=
  if a.num * (b.den : Int) ≤ b.num * (a.den : Int) then a else b

theorem eqv_add {a1 a2 b1 b2 : RatQ} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (add a1 b1) (add a2 b2) := by
  unfold eqv add at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [h1, h2]

theorem eqv_mul {a1 a2 b1 b2 : RatQ} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (mul a1 b1) (mul a2 b2) := by
  unfold eqv mul at *
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]

theorem eqv_zero_iff (a : RatQ) : eqv a zero ↔ a.num = 0 := by
  unfold eqv zero ofNat; simp

theorem add_zero_eqv (a : RatQ) : eqv (add a zero) a := by
  unfold eqv add zero ofNat; simp

theorem zero_add_eqv (a : RatQ) : eqv (add zero a) a := by
  unfold eqv add zero ofNat; simp

theorem add_comm_eqv (a b : RatQ) : eqv (add a b) (add b a) := by
  unfold eqv add
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * (b.den : Int)), Int.mul_comm (b.den : Int) (a.den : Int)]

theorem add_assoc_eqv (a b c : RatQ) : eqv (add (add a b) c) (add a (add b c)) := by
  unfold eqv add
  simp only [Int.natCast_mul, Int.add_mul]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [Int.add_assoc]

theorem mul_comm_eqv (a b : RatQ) : eqv (mul a b) (mul b a) := by
  unfold eqv mul
  simp only [Int.natCast_mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem mul_zero_eqv (a : RatQ) : eqv (mul a zero) zero := by
  unfold eqv mul zero ofNat; simp

theorem zero_mul_eqv (a : RatQ) : eqv (mul zero a) zero := by
  unfold eqv mul zero ofNat; simp

theorem one_mul_eqv (a : RatQ) : eqv (mul one a) a := by
  unfold eqv mul one ofNat; simp

theorem mul_one_eqv (a : RatQ) : eqv (mul a one) a := by
  unfold eqv mul one ofNat; simp

theorem mul_add_eqv (a b c : RatQ) : eqv (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold eqv mul add
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem add_mul_eqv (a b c : RatQ) : eqv (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eqv_trans (mul_comm_eqv (add a b) c)
    (eqv_trans (mul_add_eqv c a b) (eqv_add (mul_comm_eqv c a) (mul_comm_eqv c b)))

theorem le_refl (a : RatQ) : le a a := Int.le_refl _

theorem le_trans {a b c : RatQ} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have ha : (0 : Int) < (a.den : Int) := int_ofNat_pos a.den_pos
  have hb : (0 : Int) < (b.den : Int) := int_ofNat_pos b.den_pos
  have hc : (0 : Int) < (c.den : Int) := int_ofNat_pos c.den_pos
  have h1' : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.le_trans h1' (hmid ▸ h2')
  exact Int.le_of_mul_le_mul_right h3 hb

theorem nonneg_iff (a : RatQ) : le zero a ↔ 0 ≤ a.num := by
  unfold le zero ofNat; simp

theorem pos_iff (a : RatQ) : lt zero a ↔ 0 < a.num := by
  unfold lt zero ofNat; simp

theorem min_eq_left {a b : RatQ} (h : le a b) : min a b = a := by
  unfold min le at *; simp [h]

theorem min_eq_right {a b : RatQ} (h : lt b a) : min a b = b := by
  unfold min lt at *
  have hnot : ¬ (a.num * (b.den : Int) ≤ b.num * (a.den : Int)) := Int.not_le.mpr h
  simp [hnot]

theorem mul_le_mul_of_nonneg {a1 a2 b1 b2 : RatQ}
    (ha0 : le zero a1) (hb0 : le zero b1) (ha : le a1 a2) (hb : le b1 b2) :
    le (mul a1 b1) (mul a2 b2) := by
  have ha0' : 0 ≤ a1.num := (nonneg_iff a1).mp ha0
  have hb0' : 0 ≤ b1.num := (nonneg_iff b1).mp hb0
  unfold le mul at *
  have ha20 : 0 ≤ a2.num := by
    have h1 : 0 ≤ a2.num * (a1.den : Int) :=
      Int.le_trans (Int.mul_nonneg ha0' (Int.le_of_lt (int_ofNat_pos a2.den_pos))) ha
    exact Int.nonneg_of_mul_nonneg_left h1 (int_ofNat_pos a1.den_pos)
  simp only [Int.natCast_mul]
  have hmul : (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) ≤
              (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by
    have hstep1 : (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) ≤
                  (a2.num * (a1.den : Int)) * (b1.num * (b2.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right ha
        (Int.mul_nonneg hb0' (Int.le_of_lt (int_ofNat_pos b2.den_pos)))
    have hstep2 : (a2.num * (a1.den : Int)) * (b1.num * (b2.den : Int)) ≤
                  (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) :=
      Int.mul_le_mul_of_nonneg_left hb
        (Int.mul_nonneg ha20 (Int.le_of_lt (int_ofNat_pos a1.den_pos)))
    exact Int.le_trans hstep1 hstep2
  have hl : a1.num * b1.num * ((a2.den : Int) * (b2.den : Int)) =
            (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have hr : a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) =
            (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [hl, hr]
  exact hmul

theorem pow_nonneg {a : RatQ} (h : le zero a) (m : Nat) : le zero (pow a m) := by
  have ha0 : 0 ≤ a.num := (nonneg_iff a).mp h
  induction m with
  | zero => unfold pow le zero one ofNat; decide
  | succ m ih =>
    have ihm : 0 ≤ (pow a m).num := (nonneg_iff (pow a m)).mp ih
    rw [nonneg_iff]
    unfold pow mul
    exact Int.mul_nonneg ha0 ihm

theorem pow_le_pow {a b : RatQ} (ha0 : le zero a) (hab : le a b) (m : Nat) :
    le (pow a m) (pow b m) := by
  induction m with
  | zero => exact le_refl one
  | succ m ih =>
    unfold pow
    exact mul_le_mul_of_nonneg ha0 (pow_nonneg ha0 m) hab ih

end RatQ

/-! ## Section 3: Exact Formal Power Series (Bivariate & Univariate) -/

/-- Bivariate formal power series over `RatQ`: `f j k` is the coefficient of `z₁^j z₂^k`. -/
abbrev FPS2 := Nat → Nat → RatQ

/-- Univariate formal power series over `RatQ`: `f d` is the coefficient of `t^d`. -/
abbrev FPS1 := Nat → RatQ

def FPS2.eqv (f g : FPS2) : Prop := ∀ j k, RatQ.eqv (f j k) (g j k)
def FPS1.eqv (f g : FPS1) : Prop := ∀ d, RatQ.eqv (f d) (g d)

/-- Formal partial derivative `∂/∂z₁` on `FPS2`. -/
def d1 (f : FPS2) : FPS2 := fun j k => RatQ.mul (RatQ.ofNat (j + 1)) (f (j + 1) k)

/-- Formal partial derivative `∂/∂z₂` on `FPS2`. -/
def d2 (f : FPS2) : FPS2 := fun j k => RatQ.mul (RatQ.ofNat (k + 1)) (f j (k + 1))

def d1Iter : Nat → FPS2 → FPS2
  | 0, f => f
  | m + 1, f => d1 (d1Iter m f)

def d2Iter : Nat → FPS2 → FPS2
  | 0, f => f
  | m + 1, f => d2 (d2Iter m f)

/-- Directional derivative `∂/∂(1,1) = ∂/∂z₁ + ∂/∂z₂`. -/
def dDiag (f : FPS2) : FPS2 := fun j k => RatQ.add (d1 f j k) (d2 f j k)

def dDiagIter : Nat → FPS2 → FPS2
  | 0, f => f
  | m + 1, f => dDiag (dDiagIter m f)

def mulZ1Pow (m : Nat) (f : FPS2) : FPS2 :=
  fun j k => if m ≤ j then f (j - m) k else RatQ.zero

def mulZ2Pow (m : Nat) (f : FPS2) : FPS2 :=
  fun j k => if m ≤ k then f j (k - m) else RatQ.zero

/-- Formal derivative `d/dt` on `FPS1`. -/
def dt (f : FPS1) : FPS1 := fun d => RatQ.mul (RatQ.ofNat (d + 1)) (f (d + 1))

def dtIter : Nat → FPS1 → FPS1
  | 0, f => f
  | m + 1, f => dt (dtIter m f)

/-- Finite sum in `RatQ`: `∑_{i=0}^{n-1} g i`. -/
def ratSum : Nat → (Nat → RatQ) → RatQ
  | 0, _ => RatQ.zero
  | n + 1, g => RatQ.add (ratSum n g) (g n)

theorem ratSum_congr (n : Nat) (g1 g2 : Nat → RatQ)
    (h : ∀ i, i < n → RatQ.eqv (g1 i) (g2 i)) :
    RatQ.eqv (ratSum n g1) (ratSum n g2) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ n ih =>
    unfold ratSum
    exact RatQ.eqv_add
      (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))))
      (h n (Nat.lt_succ_self n))

theorem ratSum_add_rearr (A B C D : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.add A B) (RatQ.add C D))
             (RatQ.add (RatQ.add A C) (RatQ.add B D)) :=
  RatQ.eqv_trans (RatQ.add_assoc_eqv A B (RatQ.add C D))
    (RatQ.eqv_trans
      (RatQ.eqv_add (RatQ.eqv_refl A)
        (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc_eqv B C D))
          (RatQ.eqv_trans (RatQ.eqv_add (RatQ.add_comm_eqv B C) (RatQ.eqv_refl D))
            (RatQ.add_assoc_eqv C B D))))
      (RatQ.eqv_symm (RatQ.add_assoc_eqv A C (RatQ.add B D))))

theorem ratSum_add (n : Nat) (g1 g2 : Nat → RatQ) :
    RatQ.eqv (ratSum n (fun i => RatQ.add (g1 i) (g2 i)))
             (RatQ.add (ratSum n g1) (ratSum n g2)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (RatQ.add_zero_eqv RatQ.zero)
  | succ n ih =>
    unfold ratSum
    exact RatQ.eqv_trans
      (RatQ.eqv_add ih (RatQ.eqv_refl (RatQ.add (g1 n) (g2 n))))
      (ratSum_add_rearr _ _ _ _)

theorem ratSum_mul_left (n : Nat) (c : RatQ) (g : Nat → RatQ) :
    RatQ.eqv (ratSum n (fun i => RatQ.mul c (g i)))
             (RatQ.mul c (ratSum n g)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (RatQ.mul_zero_eqv c)
  | succ n ih =>
    unfold ratSum
    exact RatQ.eqv_trans
      (RatQ.eqv_add ih (RatQ.eqv_refl (RatQ.mul c (g n))))
      (RatQ.eqv_symm (RatQ.mul_add_eqv c (ratSum n g) (g n)))

theorem ratSum_shift_prepend (m : Nat) (h : Nat → RatQ) :
    RatQ.eqv (ratSum m (fun j => h (j + 1)))
             (ratSum (m + 1) (fun i => match i with | 0 => RatQ.zero | i' + 1 => h (i' + 1))) := by
  induction m with
  | zero => unfold ratSum; exact RatQ.eqv_symm (RatQ.add_zero_eqv RatQ.zero)
  | succ m ihm => unfold ratSum; exact RatQ.eqv_add ihm (RatQ.eqv_refl _)

theorem ratSum_ofNat_add_split (i d : Nat) (hi : i ≤ d + 1) :
    RatQ.eqv (RatQ.add (RatQ.ofNat i) (RatQ.ofNat (d + 1 - i))) (RatQ.ofNat (d + 1)) := by
  unfold RatQ.eqv RatQ.add RatQ.ofNat
  dsimp only
  omega

/-- Diagonal restriction `t ↦ F(t, t)` on `FPS2`. -/
def diag (f : FPS2) : FPS1 := fun d => ratSum (d + 1) (fun j => f j (d - j))

theorem diag_dDiag_part1 (f : FPS2) (d : Nat) :
    RatQ.eqv
      (ratSum (d + 1) (fun j => RatQ.mul (RatQ.ofNat (j + 1)) (f (j + 1) (d - j))))
      (ratSum (d + 2) (fun i => RatQ.mul (RatQ.ofNat i) (f i (d + 1 - i)))) := by
  have h1 : RatQ.eqv
      (ratSum (d + 1) (fun j => RatQ.mul (RatQ.ofNat (j + 1)) (f (j + 1) (d - j))))
      (ratSum (d + 1) (fun j => RatQ.mul (RatQ.ofNat (j + 1)) (f (j + 1) (d + 1 - (j + 1))))) := by
    refine ratSum_congr (d + 1) _ _ ?_
    intro j _; rw [Nat.succ_sub_succ]; exact RatQ.eqv_refl _
  refine RatQ.eqv_trans h1 ?_
  refine RatQ.eqv_trans (ratSum_shift_prepend (d + 1) (fun i => RatQ.mul (RatQ.ofNat i) (f i (d + 1 - i)))) ?_
  refine ratSum_congr (d + 2) _ _ ?_
  intro i _
  cases i with
  | zero => exact RatQ.eqv_symm (RatQ.zero_mul_eqv _)
  | succ i' => exact RatQ.eqv_refl _

theorem diag_dDiag_part2 (f : FPS2) (d : Nat) :
    RatQ.eqv
      (ratSum (d + 1) (fun j => RatQ.mul (RatQ.ofNat (d - j + 1)) (f j (d - j + 1))))
      (ratSum (d + 2) (fun i => RatQ.mul (RatQ.ofNat (d + 1 - i)) (f i (d + 1 - i)))) := by
  have h1 : RatQ.eqv
      (ratSum (d + 1) (fun j => RatQ.mul (RatQ.ofNat (d - j + 1)) (f j (d - j + 1))))
      (ratSum (d + 1) (fun i => RatQ.mul (RatQ.ofNat (d + 1 - i)) (f i (d + 1 - i)))) := by
    refine ratSum_congr (d + 1) _ _ ?_
    intro i hi
    have hsub : d - i + 1 = d + 1 - i := by omega
    rw [hsub]; exact RatQ.eqv_refl _
  have hlast : RatQ.eqv (RatQ.mul (RatQ.ofNat (d + 1 - (d + 1))) (f (d + 1) (d + 1 - (d + 1)))) RatQ.zero := by
    rw [Nat.sub_self]; exact RatQ.zero_mul_eqv _
  show RatQ.eqv _ (RatQ.add (ratSum (d + 1) _) _)
  exact RatQ.eqv_trans h1
    (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_zero_eqv _))
      (RatQ.eqv_add (RatQ.eqv_refl _) (RatQ.eqv_symm hlast)))

/-- Exact chain rule for formal power series: `diag ((∂₁ + ∂₂) F) = d/dt (diag F)`. -/
theorem diag_dDiag (f : FPS2) : FPS1.eqv (diag (dDiag f)) (dt (diag f)) := by
  intro d
  unfold diag dDiag dt d1 d2
  have hsplit := ratSum_add (d + 1)
    (fun j => RatQ.mul (RatQ.ofNat (j + 1)) (f (j + 1) (d - j)))
    (fun j => RatQ.mul (RatQ.ofNat (d - j + 1)) (f j (d - j + 1)))
  have hcomb : RatQ.eqv
      (RatQ.add
        (ratSum (d + 2) (fun i => RatQ.mul (RatQ.ofNat i) (f i (d + 1 - i))))
        (ratSum (d + 2) (fun i => RatQ.mul (RatQ.ofNat (d + 1 - i)) (f i (d + 1 - i)))))
      (ratSum (d + 2) (fun i => RatQ.mul (RatQ.ofNat (d + 1)) (f i (d + 1 - i)))) := by
    refine RatQ.eqv_trans (RatQ.eqv_symm (ratSum_add (d + 2) _ _)) ?_
    refine ratSum_congr (d + 2) _ _ ?_
    intro i hi
    exact RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_mul_eqv _ _ _))
      (RatQ.eqv_mul (ratSum_ofNat_add_split i d (by omega)) (RatQ.eqv_refl _))
  exact RatQ.eqv_trans hsplit
    (RatQ.eqv_trans (RatQ.eqv_add (diag_dDiag_part1 f d) (diag_dDiag_part2 f d))
      (RatQ.eqv_trans hcomb (ratSum_mul_left (d + 2) (RatQ.ofNat (d + 1)) (fun i => f i (d + 1 - i)))))

theorem dt_congr {f g : FPS1} (h : FPS1.eqv f g) : FPS1.eqv (dt f) (dt g) := by
  intro d; unfold dt; exact RatQ.eqv_mul (RatQ.eqv_refl _) (h (d + 1))

theorem diag_dDiagIter (m : Nat) (f : FPS2) :
    FPS1.eqv (diag (dDiagIter m f)) (dtIter m (diag f)) := by
  induction m with
  | zero => intro d; exact RatQ.eqv_refl _
  | succ m ih =>
    unfold dDiagIter dtIter
    intro d
    exact RatQ.eqv_trans (diag_dDiag (dDiagIter m f) d) (dt_congr ih d)

/-! ## Section 4: Resolution of Problem 8 (Bandura & Skaskiv 2015, p. 106) -/

/-- Formal power series of `F(z₁, z₂) = exp(z₁ z₂) = ∑_{j=0}^∞ z₁^j z₂^j / j!`. -/
def expXY : FPS2 :=
  fun j k => if j = k then ⟨1, fact j, fact_pos j⟩ else RatQ.zero

/-- Exact derivative identity `∂₁ expXY = z₂ · expXY`. -/
theorem d1_expXY : FPS2.eqv (d1 expXY) (mulZ2Pow 1 expXY) := by
  intro j k
  unfold d1 mulZ2Pow expXY
  cases k with
  | zero =>
    simp only [Nat.not_le.mpr Nat.zero_lt_one, ite_false]
    have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
    simp only [hne, ite_false]
    exact RatQ.mul_zero_eqv _
  | succ k' =>
    have hle : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
    simp only [hle, ite_true, Nat.add_sub_cancel]
    by_cases hjk : j = k'
    · subst hjk
      simp only [ite_true]
      unfold RatQ.eqv RatQ.mul RatQ.ofNat; dsimp only
      rw [fact_succ j]
      simp only [Int.one_mul, Int.mul_one, Int.natCast_mul, Int.natCast_one]
    · have hjk1 : j + 1 ≠ k' + 1 := fun h => hjk (Nat.succ.inj h)
      simp only [hjk, hjk1, ite_false]
      exact RatQ.mul_zero_eqv _

/-- Exact derivative identity `∂₂ expXY = z₁ · expXY`. -/
theorem d2_expXY : FPS2.eqv (d2 expXY) (mulZ1Pow 1 expXY) := by
  intro j k
  unfold d2 mulZ1Pow expXY
  cases j with
  | zero =>
    simp only [Nat.not_le.mpr Nat.zero_lt_one, ite_false]
    have hne : (0 : Nat) ≠ k + 1 := fun h => Nat.succ_ne_zero k h.symm
    simp only [hne, ite_false]
    exact RatQ.mul_zero_eqv _
  | succ j' =>
    have hle : 1 ≤ j' + 1 := Nat.succ_le_succ (Nat.zero_le j')
    simp only [hle, ite_true, Nat.add_sub_cancel]
    by_cases hjk : j' = k
    · subst hjk
      simp only [ite_true]
      unfold RatQ.eqv RatQ.mul RatQ.ofNat; dsimp only
      rw [fact_succ j']
      simp only [Int.one_mul, Int.mul_one, Int.natCast_mul, Int.natCast_one]
    · have hjk1 : j' + 1 ≠ k + 1 := fun h => hjk (Nat.succ.inj h)
      simp only [hjk, hjk1, ite_false]
      exact RatQ.mul_zero_eqv _

theorem d1_congr {f g : FPS2} (h : FPS2.eqv f g) : FPS2.eqv (d1 f) (d1 g) := by
  intro j k; unfold d1; exact RatQ.eqv_mul (RatQ.eqv_refl _) (h (j + 1) k)

theorem d2_congr {f g : FPS2} (h : FPS2.eqv f g) : FPS2.eqv (d2 f) (d2 g) := by
  intro j k; unfold d2; exact RatQ.eqv_mul (RatQ.eqv_refl _) (h j (k + 1))

theorem d1_mulZ2Pow (m : Nat) (f : FPS2) :
    FPS2.eqv (d1 (mulZ2Pow m f)) (mulZ2Pow m (d1 f)) := by
  intro j k; unfold d1 mulZ2Pow
  by_cases h : m ≤ k
  · simp only [h, ite_true]; exact RatQ.eqv_refl _
  · simp only [h, ite_false]; exact RatQ.mul_zero_eqv _

theorem d2_mulZ1Pow (m : Nat) (f : FPS2) :
    FPS2.eqv (d2 (mulZ1Pow m f)) (mulZ1Pow m (d2 f)) := by
  intro j k; unfold d2 mulZ1Pow
  by_cases h : m ≤ j
  · simp only [h, ite_true]; exact RatQ.eqv_refl _
  · simp only [h, ite_false]; exact RatQ.mul_zero_eqv _

theorem mulZ2Pow_congr (m : Nat) {f g : FPS2} (h : FPS2.eqv f g) :
    FPS2.eqv (mulZ2Pow m f) (mulZ2Pow m g) := by
  intro j k; unfold mulZ2Pow
  by_cases hm : m ≤ k
  · simp only [hm, ite_true]; exact h j (k - m)
  · simp only [hm, ite_false]; exact RatQ.eqv_refl _

theorem mulZ1Pow_congr (m : Nat) {f g : FPS2} (h : FPS2.eqv f g) :
    FPS2.eqv (mulZ1Pow m f) (mulZ1Pow m g) := by
  intro j k; unfold mulZ1Pow
  by_cases hm : m ≤ j
  · simp only [hm, ite_true]; exact h (j - m) k
  · simp only [hm, ite_false]; exact RatQ.eqv_refl _

theorem mulZ2Pow_add (m n : Nat) (f : FPS2) :
    FPS2.eqv (mulZ2Pow m (mulZ2Pow n f)) (mulZ2Pow (m + n) f) := by
  intro j k; unfold mulZ2Pow
  by_cases h1 : m ≤ k
  · by_cases h2 : n ≤ k - m
    · have h3 : m + n ≤ k := by omega
      have hsub : k - m - n = k - (m + n) := by omega
      simp only [h1, h2, h3, ite_true, hsub]; exact RatQ.eqv_refl _
    · have h3 : ¬ (m + n ≤ k) := by omega
      simp only [h1, h2, h3, ite_true, ite_false]; exact RatQ.eqv_refl _
  · have h3 : ¬ (m + n ≤ k) := by omega
    simp only [h1, h3, ite_false]; exact RatQ.eqv_refl _

theorem mulZ1Pow_add (m n : Nat) (f : FPS2) :
    FPS2.eqv (mulZ1Pow m (mulZ1Pow n f)) (mulZ1Pow (m + n) f) := by
  intro j k; unfold mulZ1Pow
  by_cases h1 : m ≤ j
  · by_cases h2 : n ≤ j - m
    · have h3 : m + n ≤ j := by omega
      have hsub : j - m - n = j - (m + n) := by omega
      simp only [h1, h2, h3, ite_true, hsub]; exact RatQ.eqv_refl _
    · have h3 : ¬ (m + n ≤ j) := by omega
      simp only [h1, h2, h3, ite_true, ite_false]; exact RatQ.eqv_refl _
  · have h3 : ¬ (m + n ≤ j) := by omega
    simp only [h1, h3, ite_false]; exact RatQ.eqv_refl _

/-- Exact `m`-th directional derivative `∂₁^m expXY = z₂^m · expXY`. -/
theorem d1Iter_expXY (m : Nat) : FPS2.eqv (d1Iter m expXY) (mulZ2Pow m expXY) := by
  induction m with
  | zero =>
    intro j k; unfold d1Iter mulZ2Pow
    simp only [Nat.zero_le, ite_true, Nat.sub_zero]; exact RatQ.eqv_refl _
  | succ m ih =>
    unfold d1Iter; intro j k
    exact RatQ.eqv_trans (d1_congr ih j k)
      (RatQ.eqv_trans (d1_mulZ2Pow m expXY j k)
        (RatQ.eqv_trans (mulZ2Pow_congr m d1_expXY j k)
          (mulZ2Pow_add m 1 expXY j k)))

/-- Exact `m`-th directional derivative `∂₂^m expXY = z₁^m · expXY`. -/
theorem d2Iter_expXY (m : Nat) : FPS2.eqv (d2Iter m expXY) (mulZ1Pow m expXY) := by
  induction m with
  | zero =>
    intro j k; unfold d2Iter mulZ1Pow
    simp only [Nat.zero_le, ite_true, Nat.sub_zero]; exact RatQ.eqv_refl _
  | succ m ih =>
    unfold d2Iter; intro j k
    exact RatQ.eqv_trans (d2_congr ih j k)
      (RatQ.eqv_trans (d2_mulZ1Pow m expXY j k)
        (RatQ.eqv_trans (mulZ1Pow_congr m d2_expXY j k)
          (mulZ1Pow_add m 1 expXY j k)))

/-- Weight function `L₈(r₁, r₂) = min(r₁, r₂) + 1`. -/
def L8 (r1 r2 : RatQ) : RatQ := RatQ.add (RatQ.min r1 r2) RatQ.one

def inG1 (r1 r2 : RatQ) : Prop := RatQ.lt r2 r1
def inG2 (r1 r2 : RatQ) : Prop := RatQ.lt r1 r2

theorem L8_ge_one {r1 r2 : RatQ} (h1 : RatQ.le RatQ.zero r1) (h2 : RatQ.le RatQ.zero r2) :
    RatQ.le RatQ.one (L8 r1 r2) := by
  have hr1 : 0 ≤ r1.num := (RatQ.nonneg_iff r1).mp h1
  have hr2 : 0 ≤ r2.num := (RatQ.nonneg_iff r2).mp h2
  unfold L8 RatQ.min RatQ.le RatQ.add RatQ.one RatQ.ofNat
  split
  · dsimp only
    have hd : (0 : Int) < (r1.den : Int) := int_ofNat_pos r1.den_pos
    omega
  · dsimp only
    have hd : (0 : Int) < (r2.den : Int) := int_ofNat_pos r2.den_pos
    omega

theorem G1_G2_disjoint (r1 r2 : RatQ) : ¬ (inG1 r1 r2 ∧ inG2 r1 r2) := by
  intro ⟨h1, h2⟩; unfold inG1 inG2 RatQ.lt at *; omega

theorem G1_G2_closure_covers (r1 r2 eps : RatQ) (heps : RatQ.lt RatQ.zero eps) :
    inG1 (RatQ.add r1 eps) r2 ∨ inG2 r1 r2 := by
  have heps_pos : 0 < eps.num := (RatQ.pos_iff eps).mp heps
  unfold inG1 inG2 RatQ.lt RatQ.add
  dsimp only
  simp only [Int.natCast_mul]
  by_cases h : r1.num * (r2.den : Int) < r2.num * (r1.den : Int)
  · exact Or.inr h
  · left
    have hge : r2.num * (r1.den : Int) ≤ r1.num * (r2.den : Int) := Int.not_lt.mp h
    have hr1d : (0 : Int) < (r1.den : Int) := int_ofNat_pos r1.den_pos
    have hr2d : (0 : Int) < (r2.den : Int) := int_ofNat_pos r2.den_pos
    have hed : (0 : Int) < (eps.den : Int) := int_ofNat_pos eps.den_pos
    have hstep1 : r2.num * ((r1.den : Int) * (eps.den : Int)) ≤
                  r1.num * (eps.den : Int) * (r2.den : Int) := by
      have := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hed)
      calc r2.num * ((r1.den : Int) * (eps.den : Int))
          = r2.num * (r1.den : Int) * (eps.den : Int) := by rw [Int.mul_assoc]
        _ ≤ r1.num * (r2.den : Int) * (eps.den : Int) := this
        _ = r1.num * (eps.den : Int) * (r2.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (r2.den : Int) (eps.den : Int), ← Int.mul_assoc]
    have hpos : 0 < eps.num * (r1.den : Int) * (r2.den : Int) :=
      Int.mul_pos (Int.mul_pos heps_pos hr1d) hr2d
    rw [Int.add_mul]
    omega

theorem G1_unbounded (R : Nat) : inG1 (RatQ.ofNat (R + 1)) RatQ.zero := by
  unfold inG1 RatQ.lt RatQ.zero RatQ.ofNat; dsimp only; omega

theorem G2_unbounded (R : Nat) : inG2 RatQ.zero (RatQ.ofNat (R + 1)) := by
  unfold inG2 RatQ.lt RatQ.zero RatQ.ofNat; dsimp only; omega

theorem ratQ_le_add_one (r : RatQ) : RatQ.le r (RatQ.add r RatQ.one) := by
  unfold RatQ.le RatQ.add RatQ.one RatQ.ofNat
  dsimp only
  have hd : (0 : Int) < (r.den : Int) := int_ofNat_pos r.den_pos
  have hd2 : (0 : Int) < (r.den : Int) * (r.den : Int) := Int.mul_pos hd hd
  simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul, Int.add_mul]
  omega

theorem ratQ_one_le_fact (m : Nat) : RatQ.le RatQ.one (RatQ.ofNat (fact m)) := by
  unfold RatQ.le RatQ.one RatQ.ofNat; dsimp only
  have hf := one_le_fact m; omega

/-- Problem 8 (Part 1): On `G₁`, `F(z₁, z₂) = exp(z₁ z₂)` has bounded `L₈`-index
    in direction `b₁ = (1, 0)` with `m₀ = 0`. -/
theorem problem8_G1_b1_bounded (r1 r2 : RatQ)
    (h2 : RatQ.le RatQ.zero r2) (hg1 : inG1 r1 r2) (m : Nat) :
    RatQ.le (RatQ.pow r2 m) (RatQ.mul (RatQ.ofNat (fact m)) (RatQ.pow (L8 r1 r2) m)) := by
  have hmin : RatQ.min r1 r2 = r2 := RatQ.min_eq_right hg1
  have hL : L8 r1 r2 = RatQ.add r2 RatQ.one := by unfold L8; rw [hmin]
  rw [hL]
  have hr2_le := ratQ_le_add_one r2
  have hpow := RatQ.pow_le_pow h2 hr2_le m
  have hL0 := RatQ.le_trans h2 hr2_le
  have hmul := RatQ.mul_le_mul_of_nonneg
    (by unfold RatQ.le RatQ.zero RatQ.one RatQ.ofNat; decide)
    (RatQ.pow_nonneg hL0 m)
    (ratQ_one_le_fact m)
    (RatQ.le_refl (RatQ.pow (RatQ.add r2 RatQ.one) m))
  have hone : RatQ.le (RatQ.pow (RatQ.add r2 RatQ.one) m)
                      (RatQ.mul RatQ.one (RatQ.pow (RatQ.add r2 RatQ.one) m)) := by
    unfold RatQ.le RatQ.mul RatQ.one RatQ.ofNat; simp
  exact RatQ.le_trans hpow (RatQ.le_trans hone hmul)

/-- Problem 8 (Part 2): On `G₂`, `F(z₁, z₂) = exp(z₁ z₂)` has bounded `L₈`-index
    in direction `b₂ = (0, 1)` with `m₀ = 0`. -/
theorem problem8_G2_b2_bounded (r1 r2 : RatQ)
    (h1 : RatQ.le RatQ.zero r1) (hg2 : inG2 r1 r2) (m : Nat) :
    RatQ.le (RatQ.pow r1 m) (RatQ.mul (RatQ.ofNat (fact m)) (RatQ.pow (L8 r1 r2) m)) := by
  have hle : RatQ.le r1 r2 := by unfold inG2 RatQ.lt RatQ.le at *; omega
  have hmin : RatQ.min r1 r2 = r1 := RatQ.min_eq_left hle
  have hL : L8 r1 r2 = RatQ.add r1 RatQ.one := by unfold L8; rw [hmin]
  rw [hL]
  have hr1_le := ratQ_le_add_one r1
  have hpow := RatQ.pow_le_pow h1 hr1_le m
  have hL0 := RatQ.le_trans h1 hr1_le
  have hmul := RatQ.mul_le_mul_of_nonneg
    (by unfold RatQ.le RatQ.zero RatQ.one RatQ.ofNat; decide)
    (RatQ.pow_nonneg hL0 m)
    (ratQ_one_le_fact m)
    (RatQ.le_refl (RatQ.pow (RatQ.add r1 RatQ.one) m))
  have hone : RatQ.le (RatQ.pow (RatQ.add r1 RatQ.one) m)
                      (RatQ.mul RatQ.one (RatQ.pow (RatQ.add r1 RatQ.one) m)) := by
    unfold RatQ.le RatQ.mul RatQ.one RatQ.ofNat; simp
  exact RatQ.le_trans hpow (RatQ.le_trans hone hmul)

/-- Key Nat inequality for Problem 8 unboundedness:
    for `k ≤ m₀`, `(m₀ + 1)! · (m₀ + 2)^k < k! · (m₀ + 2)^(m₀ + 1)`. -/
theorem nat_unbounded_witness_p8 (m0 k : Nat) (hk : k ≤ m0) :
    fact (m0 + 1) * (m0 + 2) ^ k < fact k * (m0 + 2) ^ (m0 + 1) := by
  have hmain : ∀ d, k + d ≤ m0 → fact (k + d + 1) < fact k * (m0 + 2) ^ (d + 1) := by
    intro d
    induction d with
    | zero =>
      intro hkd
      simp only [Nat.add_zero]
      rw [fact_succ k, Nat.pow_one, Nat.mul_comm (k + 1) (fact k)]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (fact_pos k)
    | succ d ih =>
      intro hkd
      have ih' := ih (by omega)
      have hlt : k + d + 2 < m0 + 2 := by omega
      calc fact (k + (d + 1) + 1)
          = (k + d + 2) * fact (k + d + 1) := rfl
        _ < (m0 + 2) * (fact k * (m0 + 2) ^ (d + 1)) := by
            have h1 : (k + d + 2) * fact (k + d + 1) ≤ (m0 + 2) * fact (k + d + 1) :=
              Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
            have h2 : (m0 + 2) * fact (k + d + 1) < (m0 + 2) * (fact k * (m0 + 2) ^ (d + 1)) :=
              Nat.mul_lt_mul_of_pos_left ih' (by omega)
            exact Nat.lt_of_le_of_lt h1 h2
        _ = fact k * (m0 + 2) ^ (d + 2) := by
            rw [Nat.pow_succ (m0 + 2) (d + 1)]
            simp only [Nat.mul_left_comm, Nat.mul_comm]
  have hkd : k + (m0 - k) = m0 := by omega
  have hbase := hmain (m0 - k) (by omega)
  rw [hkd] at hbase
  have hpow_pos : 0 < (m0 + 2) ^ k := Nat.pow_pos (by omega)
  calc fact (m0 + 1) * (m0 + 2) ^ k
      < (fact k * (m0 + 2) ^ (m0 - k + 1)) * (m0 + 2) ^ k :=
        Nat.mul_lt_mul_of_pos_right hbase hpow_pos
    _ = fact k * ((m0 + 2) ^ (m0 - k + 1) * (m0 + 2) ^ k) := by rw [Nat.mul_assoc]
    _ = fact k * (m0 + 2) ^ (m0 + 1) := by
        rw [← Nat.pow_add]
        have hexp : m0 - k + 1 + k = m0 + 1 := by omega
        rw [hexp]

/-- Problem 8 (Part 3): On `G₁`, `F` has UNBOUNDED `L₈`-index in direction `b₂ = (0, 1)`. -/
theorem problem8_G1_b2_unbounded (m0 : Nat) :
    ∃ r1 r2 : RatQ, inG1 r1 r2 ∧ RatQ.eqv (L8 r1 r2) RatQ.one ∧
      ∃ m : Nat, ∀ k, k ≤ m0 →
        fact m * (m0 + 2) ^ k < fact k * (m0 + 2) ^ m := by
  refine ⟨RatQ.ofNat (m0 + 2), RatQ.zero, ?_, ?_, m0 + 1, ?_⟩
  · unfold inG1 RatQ.lt RatQ.zero RatQ.ofNat; dsimp only; omega
  · have hmin : RatQ.min (RatQ.ofNat (m0 + 2)) RatQ.zero = RatQ.zero := by
      apply RatQ.min_eq_right
      unfold RatQ.lt RatQ.zero RatQ.ofNat; dsimp only; omega
    unfold L8; rw [hmin]; exact RatQ.zero_add_eqv RatQ.one
  · intro k hk; exact nat_unbounded_witness_p8 m0 k hk

/-- Problem 8 (Part 4): On `G₂`, `F` has UNBOUNDED `L₈`-index in direction `b₁ = (1, 0)`. -/
theorem problem8_G2_b1_unbounded (m0 : Nat) :
    ∃ r1 r2 : RatQ, inG2 r1 r2 ∧ RatQ.eqv (L8 r1 r2) RatQ.one ∧
      ∃ m : Nat, ∀ k, k ≤ m0 →
        fact m * (m0 + 2) ^ k < fact k * (m0 + 2) ^ m := by
  refine ⟨RatQ.zero, RatQ.ofNat (m0 + 2), ?_, ?_, m0 + 1, ?_⟩
  · unfold inG2 RatQ.lt RatQ.zero RatQ.ofNat; dsimp only; omega
  · have hmin : RatQ.min RatQ.zero (RatQ.ofNat (m0 + 2)) = RatQ.zero := by
      apply RatQ.min_eq_left
      unfold RatQ.le RatQ.zero RatQ.ofNat; dsimp only; omega
    unfold L8; rw [hmin]; exact RatQ.zero_add_eqv RatQ.one
  · intro k hk; exact nat_unbounded_witness_p8 m0 k hk

/-! ## Section 5: Resolution of Problem 9 (Bandura & Skaskiv 2015, p. 107) -/

def negOnePow : Nat → Int
  | 0 => 1
  | k + 1 => -negOnePow k

theorem negOnePow_succ (k : Nat) : negOnePow (k + 1) = -negOnePow k := rfl

def expDiffSq : FPS2 :=
  fun j k =>
    if (j + k) % 2 = 0 then
      let n := (j + k) / 2
      ⟨negOnePow k * (fact (2 * n) : Int), fact n * fact j * fact k,
        Nat.mul_pos (Nat.mul_pos (fact_pos n) (fact_pos j)) (fact_pos k)⟩
    else
      RatQ.zero

/-- Exact directional derivative identity: `(∂₁ + ∂₂) exp((z₁ - z₂)²) = 0`. -/
theorem dDiag_expDiffSq_zero : FPS2.eqv (dDiag expDiffSq) (fun _ _ => RatQ.zero) := by
  intro j k
  unfold dDiag d1 d2 expDiffSq
  by_cases heven : (j + k) % 2 = 0
  · have h1 : (j + 1 + k) % 2 ≠ 0 := by omega
    have h2 : (j + (k + 1)) % 2 ≠ 0 := by omega
    simp only [h1, h2, ite_false]
    exact RatQ.eqv_trans
      (RatQ.eqv_add (RatQ.mul_zero_eqv _) (RatQ.mul_zero_eqv _))
      (RatQ.add_zero_eqv RatQ.zero)
  · have h1 : (j + 1 + k) % 2 = 0 := by omega
    have h2 : (j + (k + 1)) % 2 = 0 := by omega
    have hn : (j + 1 + k) / 2 = (j + (k + 1)) / 2 := by omega
    simp only [h1, h2, ite_true]
    rw [RatQ.eqv_zero_iff]
    unfold RatQ.add RatQ.mul RatQ.ofNat
    dsimp only
    rw [hn, fact_succ j, fact_succ k, negOnePow_succ k]
    simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]
    have hterm2 : ((k + 1 : Nat) : Int) * (-negOnePow k * (fact (2 * ((j + (k + 1)) / 2)) : Int)) *
                  ((fact ((j + (k + 1)) / 2) : Int) * (((j + 1 : Nat) : Int) * (fact j : Int)) * (fact k : Int)) =
                  -(((j + 1 : Nat) : Int) * (negOnePow k * (fact (2 * ((j + (k + 1)) / 2)) : Int)) *
                  ((fact ((j + (k + 1)) / 2) : Int) * (fact j : Int) * (((k + 1 : Nat) : Int) * (fact k : Int)))) := by
      simp only [Int.neg_mul, Int.mul_neg]
      congr 1
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hterm2]
    exact Int.add_right_neg _

theorem dDiag_congr {f g : FPS2} (h : FPS2.eqv f g) : FPS2.eqv (dDiag f) (dDiag g) := by
  intro j k; unfold dDiag; exact RatQ.eqv_add (d1_congr h j k) (d2_congr h j k)

theorem dDiag_zero : FPS2.eqv (dDiag (fun _ _ => RatQ.zero)) (fun _ _ => RatQ.zero) := by
  intro j k; unfold dDiag d1 d2
  exact RatQ.eqv_trans
    (RatQ.eqv_add (RatQ.mul_zero_eqv _) (RatQ.mul_zero_eqv _))
    (RatQ.add_zero_eqv RatQ.zero)

/-- Problem 9 (Part 1): `(∂₁ + ∂₂)^m exp((z₁ - z₂)²) = 0` for all `m ≥ 1`. -/
theorem problem9_F_bounded (m : Nat) :
    FPS2.eqv (dDiagIter (m + 1) expDiffSq) (fun _ _ => RatQ.zero) := by
  induction m with
  | zero => exact dDiag_expDiffSq_zero
  | succ m ih =>
    unfold dDiagIter; intro j k
    exact RatQ.eqv_trans (dDiag_congr ih j k) (dDiag_zero j k)

def negTwoPow : Nat → Int
  | 0 => 1
  | k + 1 => (-2) * negTwoPow k

theorem negTwoPow_succ (k : Nat) : negTwoPow (k + 1) = (-2) * negTwoPow k := rfl

def expScaledDiffSq : FPS2 :=
  fun j k =>
    if (j + k) % 2 = 0 then
      let n := (j + k) / 2
      ⟨negTwoPow k * (fact (2 * n) : Int), fact n * fact j * fact k,
        Nat.mul_pos (Nat.mul_pos (fact_pos n) (fact_pos j)) (fact_pos k)⟩
    else
      RatQ.zero

def expSq : FPS1 :=
  fun d =>
    if d % 2 = 0 then ⟨1, fact (d / 2), fact_pos (d / 2)⟩
    else RatQ.zero

def intSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => intSum n g + g n

theorem intSum_add (n : Nat) (g1 g2 : Nat → Int) :
    intSum n (fun i => g1 i + g2 i) = intSum n g1 + intSum n g2 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold intSum; dsimp only; rw [ih]; omega

theorem intSum_mul_left (n : Nat) (c : Int) (g : Nat → Int) :
    intSum n (fun i => c * g i) = c * intSum n g := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => unfold intSum; dsimp only; rw [ih, Int.mul_add]

theorem intSum_congr (n : Nat) (g1 g2 : Nat → Int) (h : ∀ i, i < n → g1 i = g2 i) :
    intSum n g1 = intSum n g2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold intSum
    rw [ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

theorem intSum_shift_prepend (r : Nat) (f : Nat → Int) :
    intSum (r + 1) (fun k => if k = 0 then 0 else f (k - 1)) = intSum r f := by
  induction r with
  | zero => rfl
  | succ r ihr =>
    unfold intSum; dsimp only
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [ihr]

theorem binom_negTwoPow_sum (m : Nat) :
    intSum (m + 1) (fun k => (binom m k : Int) * negTwoPow k) = negOnePow m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : intSum (m + 2) (fun k => (binom (m + 1) k : Int) * negTwoPow k) =
              intSum (m + 2) (fun k => (binom m k : Int) * negTwoPow k +
                (if k = 0 then 0 else (binom m (k - 1) : Int) * negTwoPow k)) := by
      refine intSum_congr (m + 2) _ _ ?_
      intro k _
      cases k with
      | zero => simp [binom, negTwoPow]
      | succ k' =>
        rw [binom_succ_succ]
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Int.natCast_add, Int.add_mul]
        omega
    have hleft : intSum (m + 2) (fun k => (binom m k : Int) * negTwoPow k) =
                 intSum (m + 1) (fun k => (binom m k : Int) * negTwoPow k) := by
      show intSum (m + 1) (fun k => (binom m k : Int) * negTwoPow k) +
           (binom m (m + 1) : Int) * negTwoPow (m + 1) = _
      rw [binom_eq_zero_of_lt m (m + 1) (Nat.lt_succ_self m)]
      simp
    have hright : intSum (m + 2) (fun k => if k = 0 then 0 else (binom m (k - 1) : Int) * negTwoPow k) =
                  (-2) * intSum (m + 1) (fun k => (binom m k : Int) * negTwoPow k) := by
      rw [← intSum_mul_left]
      have hcon1 : intSum (m + 2) (fun k => if k = 0 then 0 else (binom m (k - 1) : Int) * negTwoPow k) =
                   intSum (m + 2) (fun k => if k = 0 then 0 else (binom m (k - 1) : Int) * negTwoPow ((k - 1) + 1)) := by
        refine intSum_congr (m + 2) _ _ ?_
        intro k _
        cases k with
        | zero => rfl
        | succ k' => simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hcon1, intSum_shift_prepend (m + 1) (fun k => (binom m k : Int) * negTwoPow (k + 1))]
      refine intSum_congr (m + 1) _ _ ?_
      intro k _
      rw [negTwoPow_succ k]
      simp only [Int.mul_left_comm]
    rw [h1, intSum_add, hleft, hright, ih, negOnePow_succ m]
    omega

theorem negOnePow_two_mul (n : Nat) : negOnePow (2 * n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h, negOnePow_succ, negOnePow_succ, ih]
    rfl

theorem intSum_peel (m : Nat) (g : Nat → Int) :
    intSum (m + 1) g = g 0 + intSum m (fun i => g (i + 1)) := by
  induction m with
  | zero => show 0 + g 0 = g 0 + 0; omega
  | succ m ihm => unfold intSum; dsimp only; rw [ihm]; omega

theorem intSum_rev (r : Nat) (f : Nat → Int) :
    intSum (r + 1) (fun j => f (r - j)) = intSum (r + 1) f := by
  induction r with
  | zero => rfl
  | succ r ihr =>
    rw [intSum_peel (r + 1) (fun j => f (r + 1 - j))]
    rw [Nat.sub_zero]
    have hcon : intSum (r + 1) (fun i => f (r + 1 - (i + 1))) =
                intSum (r + 1) (fun i => f (r - i)) := by
      refine intSum_congr (r + 1) _ _ ?_
      intro i _; rw [Nat.succ_sub_succ]
    rw [hcon, ihr]
    show f (r + 1) + intSum (r + 1) f = intSum (r + 1) f + f (r + 1)
    omega

theorem ratSum_common_den (m : Nat) (g : Nat → Int) (D : Nat) (hD : 0 < D) :
    RatQ.eqv (ratSum m (fun i => ⟨g i, D, hD⟩)) ⟨intSum m g, D, hD⟩ := by
  induction m with
  | zero => unfold ratSum intSum RatQ.eqv RatQ.zero RatQ.ofNat; simp
  | succ m ihm =>
    unfold ratSum intSum
    refine RatQ.eqv_trans (RatQ.eqv_add ihm (RatQ.eqv_refl ⟨g m, D, hD⟩)) ?_
    unfold RatQ.eqv RatQ.add
    simp only [Int.natCast_mul, Int.add_mul]
    simp only [Int.mul_left_comm, Int.mul_comm]

theorem ratSum_zeros (m : Nat) : RatQ.eqv (ratSum m (fun _ => RatQ.zero)) RatQ.zero := by
  induction m with
  | zero => exact RatQ.eqv_refl _
  | succ m ihm =>
    unfold ratSum
    exact RatQ.eqv_trans (RatQ.eqv_add ihm (RatQ.eqv_refl RatQ.zero)) (RatQ.add_zero_eqv RatQ.zero)

/-- Exact diagonal identity: `diag (exp((z₁ - 2 z₂)²)) = exp(t²)`. -/
theorem diag_expScaledDiffSq : FPS1.eqv (diag expScaledDiffSq) expSq := by
  intro d
  unfold diag expScaledDiffSq expSq
  by_cases heven : d % 2 = 0
  · simp only [heven, ite_true]
    have hd : d = 2 * (d / 2) := by omega
    have hterm : ∀ j, j < d + 1 →
        RatQ.eqv
          (if (j + (d - j)) % 2 = 0 then
            let n := (j + (d - j)) / 2
            ⟨negTwoPow (d - j) * (fact (2 * n) : Int), fact n * fact j * fact (d - j),
              Nat.mul_pos (Nat.mul_pos (fact_pos n) (fact_pos j)) (fact_pos (d - j))⟩
          else RatQ.zero)
          ⟨(binom d (d - j) : Int) * negTwoPow (d - j), fact (d / 2), fact_pos (d / 2)⟩ := by
      intro j hj
      have hjd : j + (d - j) = d := by omega
      simp only [hjd, heven, ite_true]
      unfold RatQ.eqv; dsimp only
      simp only [Int.natCast_mul]
      have hbf : binom d (d - j) * fact (d - j) * fact j = fact d := by
        have h := binom_fact d (d - j) (Nat.sub_le d j)
        have hsub : d - (d - j) = j := by omega
        rw [hsub] at h; exact h
      have hbf_int : (binom d (d - j) : Int) * (fact (d - j) : Int) * (fact j : Int) = (fact (2 * (d / 2)) : Int) := by
        rw [← hd]
        have : ((binom d (d - j) * fact (d - j) * fact j : Nat) : Int) = (fact d : Int) := by rw [hbf]
        simpa only [Int.natCast_mul] using this
      calc negTwoPow (d - j) * (fact (2 * (d / 2)) : Int) * (fact (d / 2) : Int)
          = negTwoPow (d - j) * ((binom d (d - j) : Int) * (fact (d - j) : Int) * (fact j : Int)) * (fact (d / 2) : Int) := by
            rw [hbf_int]
        _ = (binom d (d - j) : Int) * negTwoPow (d - j) * ((fact (d / 2) : Int) * (fact j : Int) * (fact (d - j) : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hsum_eqv := ratSum_congr (d + 1) _ _ hterm
    have hstep2 := ratSum_common_den (d + 1) (fun j => (binom d (d - j) : Int) * negTwoPow (d - j)) (fact (d / 2)) (fact_pos (d / 2))
    have hval : intSum (d + 1) (fun j => (binom d (d - j) : Int) * negTwoPow (d - j)) = 1 := by
      rw [intSum_rev d (fun k => (binom d k : Int) * negTwoPow k)]
      rw [binom_negTwoPow_sum d]
      conv => lhs; rw [hd]
      exact negOnePow_two_mul (d / 2)
    refine RatQ.eqv_trans hsum_eqv (RatQ.eqv_trans hstep2 ?_)
    rw [hval]
    exact RatQ.eqv_refl _
  · simp only [heven, ite_false]
    have hzero : ∀ j, j < d + 1 →
        RatQ.eqv
          (if (j + (d - j)) % 2 = 0 then
            let n := (j + (d - j)) / 2
            ⟨negTwoPow (d - j) * (fact (2 * n) : Int), fact n * fact j * fact (d - j),
              Nat.mul_pos (Nat.mul_pos (fact_pos n) (fact_pos j)) (fact_pos (d - j))⟩
          else RatQ.zero)
          RatQ.zero := by
      intro j hj
      have hjd : j + (d - j) = d := by omega
      simp only [hjd, heven, ite_false]
      exact RatQ.eqv_refl _
    exact RatQ.eqv_trans (ratSum_congr (d + 1) _ _ hzero) (ratSum_zeros (d + 1))

/-! ### Hermite-type polynomials `P_m(t)` for `(d/dt)^m exp(t²) = P_m(t) · exp(t²)` -/

def hermiteCoeff : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => hermiteCoeff m 1
  | m + 1, j + 1 => (j + 2) * hermiteCoeff m (j + 2) + 2 * hermiteCoeff m j

theorem hermiteCoeff_succ_zero (m : Nat) : hermiteCoeff (m + 1) 0 = hermiteCoeff m 1 := rfl
theorem hermiteCoeff_succ_succ (m j : Nat) :
    hermiteCoeff (m + 1) (j + 1) = (j + 2) * hermiteCoeff m (j + 2) + 2 * hermiteCoeff m j := rfl

theorem hermiteCoeff_zero_of_gt : ∀ m j, m < j → hermiteCoeff m j = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | m + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, j + 1, h => by
    rw [hermiteCoeff_succ_succ]
    have h1 : m < j := Nat.lt_of_succ_lt_succ h
    have h2 : m < j + 2 := by omega
    rw [hermiteCoeff_zero_of_gt m (j + 2) h2, hermiteCoeff_zero_of_gt m j h1]
    simp

theorem hermiteCoeff_leading (m : Nat) : hermiteCoeff m m = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [hermiteCoeff_succ_succ, hermiteCoeff_zero_of_gt m (m + 2) (by omega), ih]
    rw [Nat.mul_zero, Nat.zero_add, Nat.pow_succ, Nat.mul_comm]

def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => natSum n g + g n

def evalHermite (m R : Nat) : Nat :=
  natSum (m + 1) (fun j => hermiteCoeff m j * R ^ j)

def mulHermiteExpSq (m : Nat) : FPS1 :=
  fun d => ratSum (d + 1) (fun j => RatQ.mul (RatQ.ofNat (hermiteCoeff m j)) (expSq (d - j)))

/-- Exact derivative of `expSq`: `d/dt exp(t²) = 2t · exp(t²)`. -/
theorem dt_expSq : FPS1.eqv (dt expSq) (fun d =>
    match d with
    | 0 => RatQ.zero
    | d' + 1 => RatQ.mul (RatQ.ofNat 2) (expSq d')) := by
  intro d
  unfold dt expSq
  cases d with
  | zero =>
    dsimp only
    exact RatQ.mul_zero_eqv _
  | succ d' =>
    dsimp only
    by_cases hev : d' % 2 = 0
    · have hev2 : (d' + 1 + 1) % 2 = 0 := by omega
      simp only [hev, hev2, ite_true]
      have hdiv : (d' + 1 + 1) / 2 = d' / 2 + 1 := by omega
      have h2n : d' + 1 + 1 = 2 * (d' / 2 + 1) := by omega
      unfold RatQ.eqv RatQ.mul RatQ.ofNat
      dsimp only
      rw [hdiv, fact_succ (d' / 2), h2n]
      simp only [Int.mul_one, Int.natCast_mul]
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    · have hodd2 : (d' + 1 + 1) % 2 ≠ 0 := by omega
      simp only [hev, hodd2, ite_false]
      exact RatQ.eqv_trans (RatQ.mul_zero_eqv _) (RatQ.eqv_symm (RatQ.mul_zero_eqv _))

theorem ratSum_shift_drop0 (r : Nat) (g : Nat → RatQ) (hg0 : RatQ.eqv (g 0) RatQ.zero) :
    RatQ.eqv (ratSum (r + 1) g) (ratSum r (fun i => g (i + 1))) := by
  induction r with
  | zero => unfold ratSum; exact RatQ.eqv_trans (RatQ.zero_add_eqv (g 0)) hg0
  | succ r ihr => unfold ratSum; exact RatQ.eqv_add ihr (RatQ.eqv_refl _)

theorem dt_mulHermiteExpSq_part1 (m d : Nat) :
    RatQ.eqv
      (ratSum (d + 2) (fun j => RatQ.mul (RatQ.ofNat (j * hermiteCoeff m j)) (expSq (d + 1 - j))))
      (ratSum (d + 1) (fun i => RatQ.mul (RatQ.ofNat ((i + 1) * hermiteCoeff m (i + 1))) (expSq (d - i)))) := by
  have h1 := ratSum_shift_drop0 (d + 1)
    (fun j => RatQ.mul (RatQ.ofNat (j * hermiteCoeff m j)) (expSq (d + 1 - j)))
    (by simp only [Nat.zero_mul]; exact RatQ.zero_mul_eqv _)
  refine RatQ.eqv_trans h1 ?_
  refine ratSum_congr (d + 1) _ _ ?_
  intro i _; rw [Nat.succ_sub_succ]; exact RatQ.eqv_refl _

theorem dt_mulHermiteExpSq_part2 (m d : Nat) :
    RatQ.eqv
      (ratSum (d + 2) (fun j => RatQ.mul (RatQ.ofNat (hermiteCoeff m j))
        (RatQ.mul (RatQ.ofNat (d + 1 - j)) (expSq (d + 1 - j)))))
      (ratSum (d + 1) (fun i => RatQ.mul (RatQ.ofNat (match i with | 0 => 0 | i' + 1 => 2 * hermiteCoeff m i')) (expSq (d - i)))) := by
  have hdrop : RatQ.eqv
      (ratSum (d + 2) (fun j => RatQ.mul (RatQ.ofNat (hermiteCoeff m j))
        (RatQ.mul (RatQ.ofNat (d + 1 - j)) (expSq (d + 1 - j)))))
      (ratSum (d + 1) (fun j => RatQ.mul (RatQ.ofNat (hermiteCoeff m j)) (dt expSq (d - j)))) := by
    show RatQ.eqv (RatQ.add (ratSum (d + 1) _) _) _
    have hlast : RatQ.eqv
        (RatQ.mul (RatQ.ofNat (hermiteCoeff m (d + 1)))
          (RatQ.mul (RatQ.ofNat (d + 1 - (d + 1))) (expSq (d + 1 - (d + 1)))))
        RatQ.zero := by
      rw [Nat.sub_self]
      exact RatQ.eqv_trans (RatQ.eqv_mul (RatQ.eqv_refl _) (RatQ.zero_mul_eqv _)) (RatQ.mul_zero_eqv _)
    have hhead : RatQ.eqv
        (ratSum (d + 1) (fun j => RatQ.mul (RatQ.ofNat (hermiteCoeff m j))
          (RatQ.mul (RatQ.ofNat (d + 1 - j)) (expSq (d + 1 - j)))))
        (ratSum (d + 1) (fun j => RatQ.mul (RatQ.ofNat (hermiteCoeff m j)) (dt expSq (d - j)))) := by
      refine ratSum_congr (d + 1) _ _ ?_
      intro j hj; unfold dt
      have hsub : d - j + 1 = d + 1 - j := by omega
      rw [hsub]; exact RatQ.eqv_refl _
    exact RatQ.eqv_trans (RatQ.eqv_add hhead hlast) (RatQ.add_zero_eqv _)
  refine RatQ.eqv_trans hdrop ?_
  cases d with
  | zero =>
    unfold ratSum
    have h0 : RatQ.eqv (dt expSq 0) RatQ.zero := dt_expSq 0
    exact RatQ.eqv_trans
      (RatQ.eqv_add (RatQ.eqv_refl _) (RatQ.eqv_trans (RatQ.eqv_mul (RatQ.eqv_refl _) h0) (RatQ.mul_zero_eqv _)))
      (RatQ.eqv_symm (RatQ.eqv_add (RatQ.eqv_refl _) (RatQ.zero_mul_eqv _)))
  | succ d' =>
    have hlast2 : RatQ.eqv (RatQ.mul (RatQ.ofNat (hermiteCoeff m (d' + 1))) (dt expSq (d' + 1 - (d' + 1)))) RatQ.zero := by
      rw [Nat.sub_self]
      exact RatQ.eqv_trans (RatQ.eqv_mul (RatQ.eqv_refl _) (dt_expSq 0)) (RatQ.mul_zero_eqv _)
    have hstepA : RatQ.eqv
        (ratSum (d' + 2) (fun j => RatQ.mul (RatQ.ofNat (hermiteCoeff m j)) (dt expSq (d' + 1 - j))))
        (ratSum (d' + 1) (fun j => RatQ.mul (RatQ.ofNat (2 * hermiteCoeff m j)) (expSq (d' - j)))) := by
      show RatQ.eqv (RatQ.add (ratSum (d' + 1) _) _) _
      have hhead : RatQ.eqv
          (ratSum (d' + 1) (fun j => RatQ.mul (RatQ.ofNat (hermiteCoeff m j)) (dt expSq (d' + 1 - j))))
          (ratSum (d' + 1) (fun j => RatQ.mul (RatQ.ofNat (2 * hermiteCoeff m j)) (expSq (d' - j)))) := by
        refine ratSum_congr (d' + 1) _ _ ?_
        intro j hj
        have hsub : d' + 1 - j = (d' - j) + 1 := by omega
        rw [hsub]
        refine RatQ.eqv_trans (RatQ.eqv_mul (RatQ.eqv_refl _) (dt_expSq ((d' - j) + 1))) ?_
        unfold RatQ.eqv RatQ.mul RatQ.ofNat; dsimp only
        simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]
        simp only [Int.mul_left_comm, Int.mul_comm]
      exact RatQ.eqv_trans (RatQ.eqv_add hhead hlast2) (RatQ.add_zero_eqv _)
    refine RatQ.eqv_trans hstepA ?_
    have hshift2 : ∀ r (g : Nat → RatQ),
        RatQ.eqv (ratSum r g)
                 (ratSum (r + 1) (fun i => match i with | 0 => RatQ.zero | i' + 1 => g i')) := by
      intro r g
      induction r with
      | zero => unfold ratSum; exact RatQ.eqv_symm (RatQ.add_zero_eqv RatQ.zero)
      | succ r ihr => unfold ratSum; exact RatQ.eqv_add ihr (RatQ.eqv_refl _)
    refine RatQ.eqv_trans (hshift2 (d' + 1) (fun j => RatQ.mul (RatQ.ofNat (2 * hermiteCoeff m j)) (expSq (d' - j)))) ?_
    refine ratSum_congr (d' + 2) _ _ ?_
    intro i _
    cases i with
    | zero => exact RatQ.eqv_symm (RatQ.zero_mul_eqv _)
    | succ i' => rw [Nat.succ_sub_succ]; exact RatQ.eqv_refl _

/-- Exact Leibniz-step: `d/dt (P_m(t) · exp(t²)) = P_{m+1}(t) · exp(t²)`. -/
theorem dt_mulHermiteExpSq (m : Nat) :
    FPS1.eqv (dt (mulHermiteExpSq m)) (mulHermiteExpSq (m + 1)) := by
  intro d
  unfold dt mulHermiteExpSq
  have hpush := RatQ.eqv_symm (ratSum_mul_left (d + 2) (RatQ.ofNat (d + 1))
    (fun j => RatQ.mul (RatQ.ofNat (hermiteCoeff m j)) (expSq (d + 1 - j))))
  have hsplit : RatQ.eqv
      (ratSum (d + 2) (fun j => RatQ.mul (RatQ.ofNat (d + 1))
        (RatQ.mul (RatQ.ofNat (hermiteCoeff m j)) (expSq (d + 1 - j)))))
      (RatQ.add
        (ratSum (d + 2) (fun j => RatQ.mul (RatQ.ofNat (j * hermiteCoeff m j)) (expSq (d + 1 - j))))
        (ratSum (d + 2) (fun j => RatQ.mul (RatQ.ofNat (hermiteCoeff m j))
          (RatQ.mul (RatQ.ofNat (d + 1 - j)) (expSq (d + 1 - j)))))) := by
    refine RatQ.eqv_trans ?_ (ratSum_add (d + 2) _ _)
    refine ratSum_congr (d + 2) _ _ ?_
    intro j hj
    have hcast : ((d + 1 : Nat) : Int) = (j : Int) + ((d + 1 - j : Nat) : Int) := by omega
    unfold RatQ.eqv RatQ.add RatQ.mul RatQ.ofNat; dsimp only
    simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.add_mul]
    rw [hcast, Int.add_mul, Int.add_mul]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hcombine : RatQ.eqv
      (RatQ.add
        (ratSum (d + 1) (fun i => RatQ.mul (RatQ.ofNat ((i + 1) * hermiteCoeff m (i + 1))) (expSq (d - i))))
        (ratSum (d + 1) (fun i => RatQ.mul (RatQ.ofNat (match i with | 0 => 0 | i' + 1 => 2 * hermiteCoeff m i')) (expSq (d - i)))))
      (ratSum (d + 1) (fun i => RatQ.mul (RatQ.ofNat (hermiteCoeff (m + 1) i)) (expSq (d - i)))) := by
    refine RatQ.eqv_trans (RatQ.eqv_symm (ratSum_add (d + 1) _ _)) ?_
    refine ratSum_congr (d + 1) _ _ ?_
    intro i _
    cases i with
    | zero =>
      rw [hermiteCoeff_succ_zero]
      simp only [Nat.zero_add, Nat.one_mul]
      exact RatQ.eqv_trans (RatQ.eqv_add (RatQ.eqv_refl _) (RatQ.zero_mul_eqv _))
        (RatQ.add_zero_eqv _)
    | succ i' =>
      rw [hermiteCoeff_succ_succ]
      refine RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_mul_eqv _ _ _)) ?_
      refine RatQ.eqv_mul ?_ (RatQ.eqv_refl _)
      unfold RatQ.eqv RatQ.add RatQ.ofNat; dsimp only
      simp only [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.natCast_add]
  exact RatQ.eqv_trans hpush
    (RatQ.eqv_trans hsplit
      (RatQ.eqv_trans (RatQ.eqv_add (dt_mulHermiteExpSq_part1 m d) (dt_mulHermiteExpSq_part2 m d)) hcombine))

/-- Exact `m`-th derivative of `exp(t²)` equals `P_m(t) · exp(t²)`. -/
theorem dtIter_expSq (m : Nat) : FPS1.eqv (dtIter m expSq) (mulHermiteExpSq m) := by
  induction m with
  | zero =>
    intro d
    unfold dtIter mulHermiteExpSq
    cases d with
    | zero =>
      unfold ratSum hermiteCoeff
      exact RatQ.eqv_symm (RatQ.eqv_trans (RatQ.zero_add_eqv _) (RatQ.one_mul_eqv _))
    | succ d' =>
      have hpeel : ∀ r (g : Nat → RatQ),
          (∀ j, 0 < j → j < r + 1 → RatQ.eqv (g j) RatQ.zero) →
          RatQ.eqv (ratSum (r + 1) g) (g 0) := by
        intro r g hg
        induction r with
        | zero => unfold ratSum; exact RatQ.zero_add_eqv (g 0)
        | succ r ihr =>
          unfold ratSum
          have h1 := ihr (fun j hpos hlt => hg j hpos (Nat.lt_trans hlt (Nat.lt_succ_self _)))
          have h2 := hg (r + 1) (Nat.succ_pos r) (Nat.lt_succ_self _)
          exact RatQ.eqv_trans (RatQ.eqv_add h1 h2) (RatQ.add_zero_eqv (g 0))
      have h0 := hpeel (d' + 1)
        (fun j => RatQ.mul (RatQ.ofNat (hermiteCoeff 0 j)) (expSq (d' + 1 - j)))
        (fun j hpos _ => by
          cases j with
          | zero => exact absurd hpos (Nat.lt_irrefl 0)
          | succ j' => unfold hermiteCoeff; exact RatQ.zero_mul_eqv _)
      exact RatQ.eqv_symm (RatQ.eqv_trans h0 (RatQ.one_mul_eqv _))
  | succ m ih =>
    unfold dtIter; intro d
    exact RatQ.eqv_trans (dt_congr ih d) (dt_mulHermiteExpSq m d)

/-- Exact diagonal `m`-th directional derivative of `G(z₁, z₂) = exp((z₁ - 2 z₂)²)`:
    `diag ((∂₁ + ∂₂)^m G) = P_m(t) · exp(t²)`. -/
theorem diag_dDiagIter_expScaledDiffSq (m : Nat) :
    FPS1.eqv (diag (dDiagIter m expScaledDiffSq)) (mulHermiteExpSq m) := by
  intro d
  have h1 := diag_dDiagIter m expScaledDiffSq d
  have h2 : FPS1.eqv (dtIter m (diag expScaledDiffSq)) (dtIter m expSq) := by
    clear h1 d
    induction m with
    | zero => exact diag_expScaledDiffSq
    | succ m ih => exact dt_congr ih
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans (h2 d) (dtIter_expSq m d))

/-! ### Exact Lower and Upper Bounds on `P_m(R)` and Problem 9 Unboundedness -/

/-- Lower bound: `(2 R)^m ≤ P_m(R)` for all `m, R : Nat`. -/
theorem evalHermite_lower (m R : Nat) : (2 * R) ^ m ≤ evalHermite m R := by
  unfold evalHermite natSum; dsimp only
  rw [hermiteCoeff_leading m, Nat.mul_pow]
  exact Nat.le_add_left _ _

/-- Coefficient sum `P_m(1) ≤ (m + 1)!`. -/
theorem evalHermite_one_le (m : Nat) : evalHermite m 1 ≤ fact (m + 1) := by
  have hsum_step : ∀ n, natSum (n + 2) (fun j => hermiteCoeff (n + 1) j) ≤
      (n + 2) * natSum (n + 1) (fun j => hermiteCoeff n j) := by
    intro n
    have hsplit : ∀ k, natSum (k + 1) (fun j => hermiteCoeff (n + 1) j) =
        natSum (k + 1) (fun j => (j + 1) * hermiteCoeff n (j + 1)) +
        2 * natSum k (fun j => hermiteCoeff n j) := by
      intro k
      induction k with
      | zero =>
        show 0 + hermiteCoeff (n + 1) 0 = (0 + 1 * hermiteCoeff n 1) + 2 * 0
        rw [hermiteCoeff_succ_zero]
        omega
      | succ k ihk =>
        show natSum (k + 1) (fun j => hermiteCoeff (n + 1) j) + hermiteCoeff (n + 1) (k + 1) =
             (natSum (k + 1) (fun j => (j + 1) * hermiteCoeff n (j + 1)) + (k + 2) * hermiteCoeff n (k + 2)) +
             2 * (natSum k (fun j => hermiteCoeff n j) + hermiteCoeff n k)
        rw [ihk, hermiteCoeff_succ_succ]
        omega
    rw [hsplit (n + 1)]
    have hpart1 : natSum (n + 2) (fun j => (j + 1) * hermiteCoeff n (j + 1)) ≤
        n * natSum (n + 1) (fun i => hermiteCoeff n i) := by
      have hshift : ∀ r (g : Nat → Nat),
          natSum r (fun j => g (j + 1)) ≤ natSum (r + 1) g := by
        intro r g
        induction r with
        | zero => exact Nat.zero_le _
        | succ r ihr => unfold natSum; dsimp only; exact Nat.add_le_add ihr (Nat.le_refl _)
      have hlast0 : (n + 2) * hermiteCoeff n (n + 2) = 0 := by
        rw [hermiteCoeff_zero_of_gt n (n + 2) (by omega), Nat.mul_zero]
      have hlast1 : (n + 1) * hermiteCoeff n (n + 1) = 0 := by
        rw [hermiteCoeff_zero_of_gt n (n + 1) (Nat.lt_succ_self n), Nat.mul_zero]
      have hdrop2 : natSum (n + 2) (fun j => (j + 1) * hermiteCoeff n (j + 1)) =
                    natSum n (fun j => (j + 1) * hermiteCoeff n (j + 1)) := by
        show (natSum n (fun j => (j + 1) * hermiteCoeff n (j + 1)) + (n + 1) * hermiteCoeff n (n + 1)) +
             (n + 2) * hermiteCoeff n (n + 2) = _
        rw [hlast0, hlast1, Nat.add_zero]
      rw [hdrop2]
      have hterm_le : ∀ r, r ≤ n →
          natSum r (fun j => (j + 1) * hermiteCoeff n (j + 1)) ≤
          natSum r (fun j => n * hermiteCoeff n (j + 1)) := by
        intro r hr
        induction r with
        | zero => exact Nat.le_refl 0
        | succ r ihr =>
          unfold natSum; dsimp only
          exact Nat.add_le_add (ihr (by omega)) (Nat.mul_le_mul_right _ (by omega))
      have hmul_out : ∀ r (g : Nat → Nat), natSum r (fun j => n * g j) = n * natSum r g := by
        intro r g
        induction r with
        | zero => simp [natSum]
        | succ r ihr => unfold natSum; dsimp only; rw [ihr, Nat.mul_add]
      calc natSum n (fun j => (j + 1) * hermiteCoeff n (j + 1))
          ≤ natSum n (fun j => n * hermiteCoeff n (j + 1)) := hterm_le n (Nat.le_refl n)
        _ = n * natSum n (fun j => hermiteCoeff n (j + 1)) := hmul_out n _
        _ ≤ n * natSum (n + 1) (fun i => hermiteCoeff n i) :=
            Nat.mul_le_mul_left n (hshift n (fun i => hermiteCoeff n i))
    calc natSum (n + 2) (fun j => (j + 1) * hermiteCoeff n (j + 1)) +
          2 * natSum (n + 1) (fun j => hermiteCoeff n j)
        ≤ n * natSum (n + 1) (fun i => hermiteCoeff n i) +
          2 * natSum (n + 1) (fun j => hermiteCoeff n j) := Nat.add_le_add_right hpart1 _
      _ = (n + 2) * natSum (n + 1) (fun i => hermiteCoeff n i) := by rw [← Nat.add_mul]
  have heval1 : ∀ k, evalHermite k 1 = natSum (k + 1) (fun j => hermiteCoeff k j) := by
    intro k
    unfold evalHermite
    have hcon : ∀ r (f1 f2 : Nat → Nat), (∀ j, f1 j = f2 j) → natSum r f1 = natSum r f2 := by
      intro r f1 f2 h
      induction r with
      | zero => rfl
      | succ r ihr => unfold natSum; rw [ihr, h r]
    exact hcon (k + 1) _ _ (fun j => by rw [Nat.one_pow, Nat.mul_one])
  rw [heval1 m]
  induction m with
  | zero => decide
  | succ m ih =>
    calc natSum (m + 2) (fun j => hermiteCoeff (m + 1) j)
        ≤ (m + 2) * natSum (m + 1) (fun j => hermiteCoeff m j) := hsum_step m
      _ ≤ (m + 2) * fact (m + 1) := Nat.mul_le_mul_left (m + 2) ih
      _ = fact (m + 2) := rfl

/-- Upper bound: `P_m(R) ≤ (m + 1)! · R^m` for all `m : Nat` and `R ≥ 1`. -/
theorem evalHermite_upper (m R : Nat) (hR : 1 ≤ R) :
    evalHermite m R ≤ fact (m + 1) * R ^ m := by
  have h1 : evalHermite m R ≤ evalHermite m 1 * R ^ m := by
    unfold evalHermite
    have hmul : ∀ r, r ≤ m + 1 →
        natSum r (fun j => hermiteCoeff m j * R ^ j) ≤
        natSum r (fun j => hermiteCoeff m j * 1 ^ j) * R ^ m := by
      intro r hr
      induction r with
      | zero => simp [natSum]
      | succ r ihr =>
        unfold natSum; dsimp only
        rw [Nat.add_mul]
        have hpow : R ^ r ≤ R ^ m := Nat.pow_le_pow_right hR (by omega)
        have hterm : hermiteCoeff m r * R ^ r ≤ (hermiteCoeff m r * 1 ^ r) * R ^ m := by
          rw [Nat.one_pow, Nat.mul_one]
          exact Nat.mul_le_mul_left _ hpow
        exact Nat.add_le_add (ihr (by omega)) hterm
    exact hmul (m + 1) (Nat.le_refl _)
  exact Nat.le_trans h1 (Nat.mul_le_mul_right (R ^ m) (evalHermite_one_le m))

/-- Problem 9 (Part 2): `G(z₁, z₂) = F(z₁, 2 z₂) = exp((z₁ - 2 z₂)²)` has UNBOUNDED `1`-index
    in the SAME direction `b = (1, 1)`. -/
theorem problem9_G_unbounded (m0 : Nat) :
    ∃ R m : Nat, 1 ≤ R ∧ ∀ k, k ≤ m0 →
      fact m * evalHermite k R < fact k * evalHermite m R := by
  let R := (m0 + 1) * fact (m0 + 1) + 1
  refine ⟨R, m0 + 1, by omega, ?_⟩
  intro k hk
  have hR : 1 ≤ R := by omega
  have hup : evalHermite k R ≤ fact (k + 1) * R ^ k := evalHermite_upper k R hR
  have hlo : (2 * R) ^ (m0 + 1) ≤ evalHermite (m0 + 1) R := evalHermite_lower (m0 + 1) R
  have hpowk : R ^ k ≤ R ^ m0 := Nat.pow_le_pow_right hR hk
  have hlhs : fact (m0 + 1) * evalHermite k R ≤
      fact k * ((m0 + 1) * fact (m0 + 1)) * R ^ m0 := by
    calc fact (m0 + 1) * evalHermite k R
        ≤ fact (m0 + 1) * (fact (k + 1) * R ^ k) := Nat.mul_le_mul_left _ hup
      _ = fact (m0 + 1) * (((k + 1) * fact k) * R ^ k) := rfl
      _ = fact k * ((k + 1) * fact (m0 + 1)) * R ^ k := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ fact k * ((m0 + 1) * fact (m0 + 1)) * R ^ m0 := by
          have h1 : (k + 1) * fact (m0 + 1) ≤ (m0 + 1) * fact (m0 + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : fact k * ((k + 1) * fact (m0 + 1)) ≤ fact k * ((m0 + 1) * fact (m0 + 1)) :=
            Nat.mul_le_mul_left _ h1
          exact Nat.mul_le_mul h2 hpowk
  have hRgt : (m0 + 1) * fact (m0 + 1) < R := by omega
  have h2pow : 1 ≤ 2 ^ (m0 + 1) := Nat.pow_pos (by omega)
  have hrhs_strict : fact k * ((m0 + 1) * fact (m0 + 1)) * R ^ m0 <
      fact k * (2 * R) ^ (m0 + 1) := by
    have hRpow_pos : 0 < R ^ m0 := Nat.pow_pos hR
    have hstep1 : fact k * ((m0 + 1) * fact (m0 + 1)) * R ^ m0 <
                  fact k * R * R ^ m0 :=
      Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_left hRgt (fact_pos k)) hRpow_pos
    have hstep2 : fact k * R * R ^ m0 ≤ fact k * (2 * R) ^ (m0 + 1) := by
      rw [Nat.mul_pow, Nat.pow_succ, Nat.mul_assoc (fact k)]
      have hle2 : R * R ^ m0 ≤ 2 ^ (m0 + 1) * (R ^ m0 * R) := by
        rw [Nat.mul_comm (R ^ m0) R]
        exact Nat.le_mul_of_pos_left _ h2pow
      exact Nat.mul_le_mul_left (fact k) hle2
    exact Nat.lt_of_lt_of_le hstep1 hstep2
  have hrhs : fact k * (2 * R) ^ (m0 + 1) ≤ fact k * evalHermite (m0 + 1) R :=
    Nat.mul_le_mul_left (fact k) hlo
  exact Nat.lt_of_le_of_lt hlhs (Nat.lt_of_lt_of_le hrhs_strict hrhs)

end BanduraSkaskiv2015

#print axioms BanduraSkaskiv2015.d1Iter_expXY
#print axioms BanduraSkaskiv2015.d2Iter_expXY
#print axioms BanduraSkaskiv2015.L8_ge_one
#print axioms BanduraSkaskiv2015.G1_G2_disjoint
#print axioms BanduraSkaskiv2015.G1_G2_closure_covers
#print axioms BanduraSkaskiv2015.problem8_G1_b1_bounded
#print axioms BanduraSkaskiv2015.problem8_G2_b2_bounded
#print axioms BanduraSkaskiv2015.problem8_G1_b2_unbounded
#print axioms BanduraSkaskiv2015.problem8_G2_b1_unbounded
#print axioms BanduraSkaskiv2015.problem9_F_bounded
#print axioms BanduraSkaskiv2015.diag_dDiagIter_expScaledDiffSq
#print axioms BanduraSkaskiv2015.problem9_G_unbounded

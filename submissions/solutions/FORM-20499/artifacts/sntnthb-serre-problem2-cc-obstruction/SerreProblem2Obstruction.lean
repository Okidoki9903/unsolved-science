/-
  Exact Obstruction to Symmetric-Matrix Quadratic Compensated Compactness
  for Multi-Dimensional Scalar Conservation Laws
  (Resolution / Refutation of the Preliminary Step of Problem #2 in
   Denis Serre, "Five open problems in compressible mathematical fluid dynamics",
   Methods and Applications of Analysis 20(2), 197–210, 2013,
   DOI: 10.4310/maa.2013.v20.n2.a6)

  Pure standalone Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace SerreProblem2Obstruction

/-! ## 1. Algebraic Foundations: Ordered Commutative Rings and Fields -/

class OrderedCommRing (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  le : K → K → Prop
  add_comm : ∀ a b : K, add a b = add b a
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_comm : ∀ a b : K, mul a b = mul b a
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a : K, le a a
  le_trans : ∀ a b c : K, le a b → le b c → le a c
  le_antisymm : ∀ a b : K, le a b → le b a → a = b
  le_total : ∀ a b : K, le a b ∨ le b a
  add_le_add_left : ∀ a b : K, le a b → ∀ c : K, le (add c a) (add c b)
  mul_nonneg : ∀ a b : K, le zero a → le zero b → le zero (mul a b)
  zero_ne_one : zero ≠ one

class OrderedField (K : Type) extends OrderedCommRing K where
  inv : K → K
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

section FieldHelpers

variable {K : Type} [OrderedCommRing K]

local notation "𝟎" => OrderedCommRing.zero (K := K)
local notation "𝟏" => OrderedCommRing.one (K := K)
local infixl:65 " +ₖ " => OrderedCommRing.add
local prefix:75 "⊖ₖ" => OrderedCommRing.neg
local infixl:70 " *ₖ " => OrderedCommRing.mul
local infix:50 " ≤ₖ " => OrderedCommRing.le

def subK (a b : K) : K := a +ₖ (⊖ₖb)
local infixl:65 " -ₖ " => subK

theorem add_zeroK (a : K) : a +ₖ 𝟎 = a := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.zero_add]

theorem add_right_negK (a : K) : a +ₖ (⊖ₖa) = 𝟎 := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.add_left_neg]

theorem mul_oneK (a : K) : a *ₖ 𝟏 = a := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.one_mul]

theorem right_distribK (a b c : K) : (a +ₖ b) *ₖ c = (a *ₖ c) +ₖ (b *ₖ c) := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.left_distrib,
      OrderedCommRing.mul_comm c a, OrderedCommRing.mul_comm c b]

theorem mul_zeroK (a : K) : a *ₖ 𝟎 = 𝟎 := by
  have h : (a *ₖ 𝟎) +ₖ (a *ₖ 𝟎) = (a *ₖ 𝟎) +ₖ 𝟎 := by
    rw [← OrderedCommRing.left_distrib, OrderedCommRing.zero_add, add_zeroK]
  have h2 := congrArg (fun x => (⊖ₖ(a *ₖ 𝟎)) +ₖ x) h
  simp only [← OrderedCommRing.add_assoc, OrderedCommRing.add_left_neg,
             OrderedCommRing.zero_add, add_zeroK] at h2
  exact h2

theorem zero_mulK (a : K) : 𝟎 *ₖ a = 𝟎 := by
  rw [OrderedCommRing.mul_comm, mul_zeroK]

theorem neg_eq_of_add_eq_zeroK {a b : K} (h : a +ₖ b = 𝟎) : ⊖ₖa = b := by
  have h1 := congrArg (fun x => (⊖ₖa) +ₖ x) h
  rw [← OrderedCommRing.add_assoc, OrderedCommRing.add_left_neg,
      OrderedCommRing.zero_add, add_zeroK] at h1
  exact h1.symm

theorem neg_negK (a : K) : ⊖ₖ(⊖ₖa) = a :=
  neg_eq_of_add_eq_zeroK (OrderedCommRing.add_left_neg a)

theorem neg_zeroK : ⊖ₖ(𝟎 : K) = 𝟎 :=
  neg_eq_of_add_eq_zeroK (OrderedCommRing.zero_add 𝟎)

theorem neg_addK (a b : K) : ⊖ₖ(a +ₖ b) = (⊖ₖa) +ₖ (⊖ₖb) := by
  apply neg_eq_of_add_eq_zeroK
  rw [OrderedCommRing.add_assoc, ← OrderedCommRing.add_assoc b (⊖ₖa) (⊖ₖb),
      OrderedCommRing.add_comm b (⊖ₖa), OrderedCommRing.add_assoc (⊖ₖa) b (⊖ₖb),
      add_right_negK, add_zeroK, add_right_negK]

theorem mul_negK (a b : K) : a *ₖ (⊖ₖb) = ⊖ₖ(a *ₖ b) := by
  apply Eq.symm
  apply neg_eq_of_add_eq_zeroK
  rw [← OrderedCommRing.left_distrib, add_right_negK, mul_zeroK]

theorem neg_mulK (a b : K) : (⊖ₖa) *ₖ b = ⊖ₖ(a *ₖ b) := by
  rw [OrderedCommRing.mul_comm, mul_negK, OrderedCommRing.mul_comm]

theorem neg_mul_negK (a b : K) : (⊖ₖa) *ₖ (⊖ₖb) = a *ₖ b := by
  rw [neg_mulK, mul_negK, neg_negK]

theorem add_nonnegK {a b : K} (ha : 𝟎 ≤ₖ a) (hb : 𝟎 ≤ₖ b) : 𝟎 ≤ₖ (a +ₖ b) := by
  have h1 := OrderedCommRing.add_le_add_left 𝟎 b hb a
  rw [add_zeroK] at h1
  exact OrderedCommRing.le_trans 𝟎 a (a +ₖ b) ha h1

theorem le_of_sub_nonnegK {a b : K} (h : 𝟎 ≤ₖ (b -ₖ a)) : a ≤ₖ b := by
  have h1 := OrderedCommRing.add_le_add_left 𝟎 (b +ₖ (⊖ₖa)) h a
  rw [add_zeroK, OrderedCommRing.add_comm a (b +ₖ (⊖ₖa)), OrderedCommRing.add_assoc,
      OrderedCommRing.add_left_neg, add_zeroK] at h1
  exact h1

theorem zero_le_oneK : (𝟎 : K) ≤ₖ 𝟏 := by
  cases OrderedCommRing.le_total (𝟎 : K) 𝟏 with
  | inl h => exact h
  | inr h =>
    have hneg : 𝟎 ≤ₖ (⊖ₖ(𝟏 : K)) := by
      have h1 := OrderedCommRing.add_le_add_left 𝟏 𝟎 h (⊖ₖ𝟏)
      rw [OrderedCommRing.add_left_neg, add_zeroK] at h1
      exact h1
    have hsq := OrderedCommRing.mul_nonneg (⊖ₖ𝟏) (⊖ₖ𝟏) hneg hneg
    rw [neg_mul_negK, OrderedCommRing.one_mul] at hsq
    exact hsq

def ofNatK : Nat → K
  | 0 => 𝟎
  | n + 1 => ofNatK n +ₖ 𝟏

def ofIntK : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => ⊖ₖ(ofNatK (n + 1))

theorem ofNatK_add (m n : Nat) : ofNatK (K := K) (m + n) = ofNatK m +ₖ ofNatK n := by
  induction n with
  | zero => exact (add_zeroK (ofNatK m)).symm
  | succ n ih =>
    show ofNatK (m + n + 1) = ofNatK m +ₖ (ofNatK n +ₖ 𝟏)
    simp only [ofNatK, ih, OrderedCommRing.add_assoc]

theorem ofNatK_mul (m n : Nat) : ofNatK (K := K) (m * n) = ofNatK m *ₖ ofNatK n := by
  induction n with
  | zero => exact (mul_zeroK (ofNatK m)).symm
  | succ n ih =>
    rw [Nat.mul_succ, ofNatK_add, ih]
    show (ofNatK m *ₖ ofNatK n) +ₖ ofNatK m = ofNatK m *ₖ (ofNatK n +ₖ 𝟏)
    rw [OrderedCommRing.left_distrib, mul_oneK]

theorem ofNatK_nonneg (n : Nat) : (𝟎 : K) ≤ₖ ofNatK n := by
  induction n with
  | zero => exact OrderedCommRing.le_refl 𝟎
  | succ n ih => exact add_nonnegK ih zero_le_oneK

theorem ofNatK_pos_ne_zero {n : Nat} (hn : n > 0) : ofNatK (K := K) n ≠ 𝟎 := by
  cases n with
  | zero => cases hn
  | succ m =>
    intro heq
    have hm : 𝟎 ≤ₖ ofNatK (K := K) m := ofNatK_nonneg m
    have h1 : 𝟏 ≤ₖ (ofNatK (K := K) m +ₖ 𝟏) := by
      have h := OrderedCommRing.add_le_add_left 𝟎 (ofNatK (K := K) m) hm 𝟏
      rw [add_zeroK, OrderedCommRing.add_comm 𝟏 (ofNatK m)] at h
      exact h
    rw [show ofNatK (K := K) m +ₖ 𝟏 = ofNatK (m + 1) from rfl, heq] at h1
    exact OrderedCommRing.zero_ne_one (OrderedCommRing.le_antisymm 𝟎 𝟏 zero_le_oneK h1)

theorem ofIntK_neg (a : Int) : ofIntK (K := K) (-a) = ⊖ₖ(ofIntK a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact neg_zeroK.symm
    | succ m => rfl
  | negSucc m =>
    show ofNatK (m + 1) = ⊖ₖ(⊖ₖ(ofNatK (m + 1)))
    exact (neg_negK _).symm

theorem ofIntK_sub_nat (m n : Nat) :
    ofIntK (K := K) ((m : Int) - (n : Int)) = ofNatK m +ₖ (⊖ₖ(ofNatK n)) := by
  by_cases h : n ≤ m
  · have hsub : (m : Int) - (n : Int) = Int.ofNat (m - n) := by
      show (m : Int) - (n : Int) = ((m - n : Nat) : Int); omega
    rw [hsub]
    show ofNatK (m - n) = ofNatK m +ₖ (⊖ₖ(ofNatK n))
    have hm : m = (m - n) + n := by omega
    calc ofNatK (K := K) (m - n)
        = ofNatK (m - n) +ₖ 𝟎 := (add_zeroK _).symm
      _ = ofNatK (m - n) +ₖ (ofNatK n +ₖ (⊖ₖ(ofNatK n))) := by rw [add_right_negK]
      _ = (ofNatK (m - n) +ₖ ofNatK n) +ₖ (⊖ₖ(ofNatK n)) := (OrderedCommRing.add_assoc _ _ _).symm
      _ = ofNatK ((m - n) + n) +ₖ (⊖ₖ(ofNatK n)) := by rw [← ofNatK_add]
      _ = ofNatK m +ₖ (⊖ₖ(ofNatK n)) := by rw [← hm]
  · have hsub : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by
      show (m : Int) - (n : Int) = -((n - m - 1 + 1 : Nat) : Int); omega
    rw [hsub]
    show ⊖ₖ(ofNatK (n - m - 1 + 1)) = ofNatK m +ₖ (⊖ₖ(ofNatK n))
    have hn : n = m + (n - m - 1 + 1) := by omega
    calc ⊖ₖ(ofNatK (K := K) (n - m - 1 + 1))
        = 𝟎 +ₖ (⊖ₖ(ofNatK (n - m - 1 + 1))) := (OrderedCommRing.zero_add _).symm
      _ = (ofNatK m +ₖ (⊖ₖ(ofNatK m))) +ₖ (⊖ₖ(ofNatK (n - m - 1 + 1))) := by rw [add_right_negK]
      _ = ofNatK m +ₖ ((⊖ₖ(ofNatK m)) +ₖ (⊖ₖ(ofNatK (n - m - 1 + 1)))) := OrderedCommRing.add_assoc _ _ _
      _ = ofNatK m +ₖ (⊖ₖ(ofNatK m +ₖ ofNatK (n - m - 1 + 1))) := by rw [← neg_addK]
      _ = ofNatK m +ₖ (⊖ₖ(ofNatK (m + (n - m - 1 + 1)))) := by rw [← ofNatK_add]
      _ = ofNatK m +ₖ (⊖ₖ(ofNatK n)) := by rw [← hn]

theorem ofIntK_add (a b : Int) : ofIntK (K := K) (a + b) = ofIntK a +ₖ ofIntK b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatK_add m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        show (m : Int) + -((n + 1 : Nat) : Int) = (m : Int) - ((n + 1 : Nat) : Int); omega
      rw [h, ofIntK_sub_nat]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        show -((m + 1 : Nat) : Int) + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
      rw [h, ofIntK_sub_nat, OrderedCommRing.add_comm]; rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        show -((m + 1 : Nat) : Int) + -((n + 1 : Nat) : Int) = -((m + n + 1 + 1 : Nat) : Int); omega
      rw [h]
      show ⊖ₖ(ofNatK (m + n + 1 + 1)) = (⊖ₖ(ofNatK (m + 1))) +ₖ (⊖ₖ(ofNatK (n + 1)))
      have heq : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [heq, ofNatK_add, neg_addK]

theorem ofIntK_mul (a b : Int) : ofIntK (K := K) (a * b) = ofIntK a *ₖ ofIntK b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatK_mul m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        show (m : Int) * -((n + 1 : Nat) : Int) = -((m * (n + 1) : Nat) : Int)
        rw [Int.mul_neg, Int.natCast_mul]
      rw [h, ofIntK_neg]
      show ⊖ₖ(ofNatK (m * (n + 1))) = ofNatK m *ₖ (⊖ₖ(ofNatK (n + 1)))
      rw [ofNatK_mul, mul_negK]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        show -((m + 1 : Nat) : Int) * (n : Int) = -(((m + 1) * n : Nat) : Int)
        rw [Int.neg_mul, Int.natCast_mul]
      rw [h, ofIntK_neg]
      show ⊖ₖ(ofNatK ((m + 1) * n)) = (⊖ₖ(ofNatK (m + 1))) *ₖ ofNatK n
      rw [ofNatK_mul, neg_mulK]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        show -((m + 1 : Nat) : Int) * -((n + 1 : Nat) : Int) = (((m + 1) * (n + 1) : Nat) : Int)
        rw [Int.neg_mul_neg, Int.natCast_mul]
      rw [h]
      show ofNatK ((m + 1) * (n + 1)) = (⊖ₖ(ofNatK (m + 1))) *ₖ (⊖ₖ(ofNatK (n + 1)))
      rw [ofNatK_mul, neg_mul_negK]

theorem ofIntK_nonneg {a : Int} (ha : 0 ≤ a) : (𝟎 : K) ≤ₖ ofIntK a := by
  cases a with
  | ofNat n => exact ofNatK_nonneg n
  | negSucc n => omega

theorem nonneg_of_mul_pos_nonneg {K : Type} [OrderedField K] {c x : K}
    (hc_le : OrderedCommRing.le (K := K) OrderedCommRing.zero c)
    (hc_ne : c ≠ OrderedCommRing.zero)
    (hcx : OrderedCommRing.le (K := K) OrderedCommRing.zero (OrderedCommRing.mul c x)) :
    OrderedCommRing.le (K := K) OrderedCommRing.zero x := by
  have hinv_nn : OrderedCommRing.le (K := K) OrderedCommRing.zero (OrderedField.inv c) := by
    cases OrderedCommRing.le_total (K := K) OrderedCommRing.zero (OrderedField.inv c) with
    | inl h => exact h
    | inr h =>
      have hneg : OrderedCommRing.le (K := K) OrderedCommRing.zero
          (OrderedCommRing.neg (OrderedField.inv c)) := by
        have h1 := OrderedCommRing.add_le_add_left _ _ h (OrderedCommRing.neg (OrderedField.inv c))
        rw [OrderedCommRing.add_left_neg, add_zeroK] at h1
        exact h1
      have hprod := OrderedCommRing.mul_nonneg c _ hc_le hneg
      rw [mul_negK, OrderedField.mul_inv_cancel c hc_ne] at hprod
      have h10 : OrderedCommRing.le (K := K) OrderedCommRing.one OrderedCommRing.zero := by
        have h2 := OrderedCommRing.add_le_add_left _ _ hprod OrderedCommRing.one
        rw [add_zeroK, add_right_negK] at h2
        exact h2
      exact absurd (OrderedCommRing.le_antisymm _ _ zero_le_oneK h10) OrderedCommRing.zero_ne_one
  have hmul := OrderedCommRing.mul_nonneg (OrderedField.inv c) (OrderedCommRing.mul c x) hinv_nn hcx
  rw [← OrderedCommRing.mul_assoc, OrderedCommRing.mul_comm (OrderedField.inv c) c,
      OrderedField.mul_inv_cancel c hc_ne, OrderedCommRing.one_mul] at hmul
  exact hmul

end FieldHelpers

/-! ## 2. Symmetric 3×3 Matrices, Determinant, and Murat–Tartar Cone `C_3` -/

/-- A symmetric 3×3 matrix over `K`:
    `[[m00, m01, m02], [m01, m11, m12], [m02, m12, m22]]`. -/
structure Sym3 (K : Type) where
  m00 : K
  m01 : K
  m02 : K
  m11 : K
  m12 : K
  m22 : K

section Sym3Theory

variable {K : Type} [OrderedCommRing K]

local notation "𝟎" => OrderedCommRing.zero (K := K)
local notation "𝟏" => OrderedCommRing.one (K := K)
local infixl:65 " +ₖ " => OrderedCommRing.add
local prefix:75 "⊖ₖ" => OrderedCommRing.neg
local infixl:70 " *ₖ " => OrderedCommRing.mul
local infix:50 " ≤ₖ " => OrderedCommRing.le

def Sym3.add (A B : Sym3 K) : Sym3 K :=
  ⟨A.m00 +ₖ B.m00, A.m01 +ₖ B.m01, A.m02 +ₖ B.m02,
   A.m11 +ₖ B.m11, A.m12 +ₖ B.m12, A.m22 +ₖ B.m22⟩

def Sym3.neg (A : Sym3 K) : Sym3 K :=
  ⟨⊖ₖA.m00, ⊖ₖA.m01, ⊖ₖA.m02, ⊖ₖA.m11, ⊖ₖA.m12, ⊖ₖA.m22⟩

def Sym3.sub (A B : Sym3 K) : Sym3 K := Sym3.add A (Sym3.neg B)

def Sym3.smul (c : K) (A : Sym3 K) : Sym3 K :=
  ⟨c *ₖ A.m00, c *ₖ A.m01, c *ₖ A.m02, c *ₖ A.m11, c *ₖ A.m12, c *ₖ A.m22⟩

/-- Exact 3×3 determinant of a symmetric matrix `M ∈ Sym_3(K)`. -/
def det3 (M : Sym3 K) : K :=
  (M.m00 *ₖ ((M.m11 *ₖ M.m22) +ₖ (⊖ₖ(M.m12 *ₖ M.m12))))
  +ₖ (⊖ₖ(M.m01 *ₖ ((M.m01 *ₖ M.m22) +ₖ (⊖ₖ(M.m12 *ₖ M.m02)))))
  +ₖ (M.m02 *ₖ ((M.m01 *ₖ M.m12) +ₖ (⊖ₖ(M.m11 *ₖ M.m02))))

/-- Hankel symmetric 3×3 matrix `H(a,b,c,d,e) = [[a,b,c],[b,c,d],[c,d,e]]`. -/
def hankel3 (a b c d e : K) : Sym3 K := ⟨a, b, c, c, d, e⟩

/-- The 5 standard basis elements of the Hankel subspace of `Sym_3(K)`. -/
def E0 : Sym3 K := hankel3 𝟏 𝟎 𝟎 𝟎 𝟎
def E1 : Sym3 K := hankel3 𝟎 𝟏 𝟎 𝟎 𝟎
def E2 : Sym3 K := hankel3 𝟎 𝟎 𝟏 𝟎 𝟎
def E3 : Sym3 K := hankel3 𝟎 𝟎 𝟎 𝟏 𝟎
def E4 : Sym3 K := hankel3 𝟎 𝟎 𝟎 𝟎 𝟏

/-- A symmetric bilinear form `B : Sym_3(K) × Sym_3(K) → K`,
    which defines the general quadratic form `Q_B(M) = B(M, M)` on `Sym_3(K)`. -/
structure SymBilin (K : Type) [OrderedCommRing K] where
  eval : Sym3 K → Sym3 K → K
  symm : ∀ X Y, eval X Y = eval Y X
  add_left : ∀ X Y Z, eval (Sym3.add X Y) Z = eval X Z +ₖ eval Y Z
  smul_left : ∀ c X Y, eval (Sym3.smul c X) Y = c *ₖ eval X Y

def SymBilin.quad (B : SymBilin K) (M : Sym3 K) : K := B.eval M M

/-- The Murat–Tartar compensated compactness cone `C_3` on `Sym_3(K)` (Serre 2013, p. 201):
    quadratic forms `Q : Sym_3(K) → K` satisfying `(det M = 0) → Q(M) ≥ 0`. -/
def InMuratTartarCone (B : SymBilin K) : Prop :=
  ∀ M : Sym3 K, det3 M = 𝟎 → 𝟎 ≤ₖ B.quad M

theorem SymBilin.add_right (B : SymBilin K) (X Y Z : Sym3 K) :
    B.eval X (Sym3.add Y Z) = B.eval X Y +ₖ B.eval X Z := by
  rw [B.symm, B.add_left, B.symm Y X, B.symm Z X]

theorem SymBilin.smul_right (B : SymBilin K) (c : K) (X Y : Sym3 K) :
    B.eval X (Sym3.smul c Y) = c *ₖ B.eval X Y := by
  rw [B.symm, B.smul_left, B.symm Y X]

theorem SymBilin.quad_add (B : SymBilin K) (X Y : Sym3 K) :
    B.quad (Sym3.add X Y) = B.quad X +ₖ B.quad Y +ₖ (B.eval X Y +ₖ B.eval X Y) := by
  unfold SymBilin.quad
  rw [B.add_left, B.add_right, B.add_right, B.symm Y X]
  rw [OrderedCommRing.add_assoc (B.eval X X) (B.eval X Y),
      ← OrderedCommRing.add_assoc (B.eval X Y) (B.eval X Y) (B.eval Y Y),
      OrderedCommRing.add_comm (B.eval X Y +ₖ B.eval X Y) (B.eval Y Y),
      ← OrderedCommRing.add_assoc (B.eval X X) (B.eval Y Y)]

theorem SymBilin.neg_left (B : SymBilin K) (X Y : Sym3 K) :
    B.eval (Sym3.neg X) Y = ⊖ₖ(B.eval X Y) := by
  have hneg : Sym3.neg X = Sym3.smul (⊖ₖ𝟏) X := by
    simp only [Sym3.neg, Sym3.smul, neg_mulK, OrderedCommRing.one_mul]
  rw [hneg, B.smul_left, neg_mulK, OrderedCommRing.one_mul]

theorem SymBilin.neg_right (B : SymBilin K) (X Y : Sym3 K) :
    B.eval X (Sym3.neg Y) = ⊖ₖ(B.eval X Y) := by
  rw [B.symm, B.neg_left, B.symm]

theorem SymBilin.quad_neg (B : SymBilin K) (X : Sym3 K) :
    B.quad (Sym3.neg X) = B.quad X := by
  unfold SymBilin.quad
  rw [B.neg_left, B.neg_right, neg_negK]

/-- Key symmetry cancellation lemma (parallelogram law):
    `Q(X + Y) + Q(X - Y) = 2 Q(X) + 2 Q(Y)`. -/
theorem SymBilin.parallelogram (B : SymBilin K) (X Y : Sym3 K) :
    B.quad (Sym3.add X Y) +ₖ B.quad (Sym3.sub X Y) =
      (B.quad X +ₖ B.quad X) +ₖ (B.quad Y +ₖ B.quad Y) := by
  unfold Sym3.sub
  rw [B.quad_add X Y, B.quad_add X (Sym3.neg Y), B.quad_neg, B.neg_right]
  have hcancel : (B.eval X Y +ₖ B.eval X Y) +ₖ (⊖ₖ(B.eval X Y) +ₖ ⊖ₖ(B.eval X Y)) = 𝟎 := by
    rw [← neg_addK, add_right_negK]
  have hrearr : ∀ a b c d : K,
      ((a +ₖ b) +ₖ c) +ₖ ((a +ₖ b) +ₖ d) = ((a +ₖ a) +ₖ (b +ₖ b)) +ₖ (c +ₖ d) := by
    intro a b c d
    have h1 : ((a +ₖ b) +ₖ c) +ₖ ((a +ₖ b) +ₖ d) = ((a +ₖ b) +ₖ (a +ₖ b)) +ₖ (c +ₖ d) := by
      rw [OrderedCommRing.add_assoc (a +ₖ b) c ((a +ₖ b) +ₖ d),
          ← OrderedCommRing.add_assoc c (a +ₖ b) d,
          OrderedCommRing.add_comm c (a +ₖ b),
          OrderedCommRing.add_assoc (a +ₖ b) c d,
          ← OrderedCommRing.add_assoc (a +ₖ b) (a +ₖ b) (c +ₖ d)]
    have h2 : (a +ₖ b) +ₖ (a +ₖ b) = (a +ₖ a) +ₖ (b +ₖ b) := by
      rw [OrderedCommRing.add_assoc a b (a +ₖ b),
          ← OrderedCommRing.add_assoc b a b,
          OrderedCommRing.add_comm b a,
          OrderedCommRing.add_assoc a b b,
          ← OrderedCommRing.add_assoc a a (b +ₖ b)]
    rw [h1, h2]
  rw [hrearr, hcancel, add_zeroK]

/-- Quadratic form evaluated on an odd Hankel matrix `H(a, 0, c, 0, e)`. -/
def quadOddHankel (B : SymBilin K) (a c e : K) : K :=
  ((a *ₖ a) *ₖ B.eval E0 E0)
  +ₖ (((a *ₖ c) +ₖ (a *ₖ c)) *ₖ B.eval E0 E2)
  +ₖ (((a *ₖ e) +ₖ (a *ₖ e)) *ₖ B.eval E0 E4)
  +ₖ ((c *ₖ c) *ₖ B.eval E2 E2)
  +ₖ (((c *ₖ e) +ₖ (c *ₖ e)) *ₖ B.eval E2 E4)
  +ₖ ((e *ₖ e) *ₖ B.eval E4 E4)

/-- Quadratic form evaluated on an even Hankel matrix `H(0, b, 0, d, 0)`. -/
def quadEvenHankel (B : SymBilin K) (b d : K) : K :=
  ((b *ₖ b) *ₖ B.eval E1 E1)
  +ₖ (((b *ₖ d) +ₖ (b *ₖ d)) *ₖ B.eval E1 E3)
  +ₖ ((d *ₖ d) *ₖ B.eval E3 E3)

theorem quad_odd_hankel_eq (B : SymBilin K) (a c e : K) :
    B.quad (hankel3 a 𝟎 c 𝟎 e) = quadOddHankel B a c e := by
  have hdec : hankel3 a 𝟎 c 𝟎 e =
      Sym3.add (Sym3.smul a E0) (Sym3.add (Sym3.smul c E2) (Sym3.smul e E4)) := by
    simp only [hankel3, E0, E2, E4, Sym3.add, Sym3.smul,
               mul_oneK, mul_zeroK, OrderedCommRing.zero_add, add_zeroK]
  rw [hdec]
  rw [B.quad_add (Sym3.smul a E0) (Sym3.add (Sym3.smul c E2) (Sym3.smul e E4))]
  rw [B.quad_add (Sym3.smul c E2) (Sym3.smul e E4)]
  unfold SymBilin.quad
  rw [B.smul_left, B.smul_right, B.smul_left, B.smul_right, B.smul_left, B.smul_right]
  rw [B.add_right, B.smul_left, B.smul_right, B.smul_left, B.smul_right,
      B.smul_left, B.smul_right]
  unfold quadOddHankel
  simp only [← OrderedCommRing.mul_assoc, right_distribK]
  let t00 := (a *ₖ a) *ₖ B.eval E0 E0
  let t02 := (a *ₖ c) *ₖ B.eval E0 E2
  let t04 := (a *ₖ e) *ₖ B.eval E0 E4
  let t22 := (c *ₖ c) *ₖ B.eval E2 E2
  let t24 := (c *ₖ e) *ₖ B.eval E2 E4
  let t44 := (e *ₖ e) *ₖ B.eval E4 E4
  change (t00 +ₖ ((t22 +ₖ t44) +ₖ (t24 +ₖ t24))) +ₖ ((t02 +ₖ t04) +ₖ (t02 +ₖ t04)) =
         (((((t00 +ₖ (t02 +ₖ t02)) +ₖ (t04 +ₖ t04)) +ₖ t22) +ₖ (t24 +ₖ t24)) +ₖ t44)
  have hcomm_pair : (t02 +ₖ t04) +ₖ (t02 +ₖ t04) = (t02 +ₖ t02) +ₖ (t04 +ₖ t04) := by
    rw [OrderedCommRing.add_assoc t02 t04 (t02 +ₖ t04),
        ← OrderedCommRing.add_assoc t04 t02 t04,
        OrderedCommRing.add_comm t04 t02,
        OrderedCommRing.add_assoc t02 t04 t04,
        ← OrderedCommRing.add_assoc t02 t02 (t04 +ₖ t04)]
  rw [hcomm_pair]
  rw [OrderedCommRing.add_assoc t00 ((t22 +ₖ t44) +ₖ (t24 +ₖ t24)),
      OrderedCommRing.add_comm ((t22 +ₖ t44) +ₖ (t24 +ₖ t24)) ((t02 +ₖ t02) +ₖ (t04 +ₖ t04)),
      ← OrderedCommRing.add_assoc t00 ((t02 +ₖ t02) +ₖ (t04 +ₖ t04)),
      ← OrderedCommRing.add_assoc t00 (t02 +ₖ t02) (t04 +ₖ t04)]
  have htail : (t22 +ₖ t44) +ₖ (t24 +ₖ t24) = (t22 +ₖ (t24 +ₖ t24)) +ₖ t44 := by
    rw [OrderedCommRing.add_assoc t22 t44 (t24 +ₖ t24),
        OrderedCommRing.add_comm t44 (t24 +ₖ t24),
        ← OrderedCommRing.add_assoc t22 (t24 +ₖ t24) t44]
  rw [htail, ← OrderedCommRing.add_assoc, ← OrderedCommRing.add_assoc]

theorem quad_even_hankel_eq (B : SymBilin K) (b d : K) :
    B.quad (hankel3 𝟎 b 𝟎 d 𝟎) = quadEvenHankel B b d := by
  have hdec : hankel3 𝟎 b 𝟎 d 𝟎 = Sym3.add (Sym3.smul b E1) (Sym3.smul d E3) := by
    simp only [hankel3, E1, E3, Sym3.add, Sym3.smul,
               mul_oneK, mul_zeroK, OrderedCommRing.zero_add, add_zeroK]
  rw [hdec, B.quad_add]
  unfold SymBilin.quad quadEvenHankel
  rw [B.smul_left, B.smul_right, B.smul_left, B.smul_right, B.smul_left, B.smul_right]
  simp only [← OrderedCommRing.mul_assoc, right_distribK]
  rw [OrderedCommRing.add_assoc ((b *ₖ b) *ₖ B.eval E1 E1),
      OrderedCommRing.add_comm ((d *ₖ d) *ₖ B.eval E3 E3),
      ← OrderedCommRing.add_assoc]

theorem quad_hankel_pair_sum (B : SymBilin K) (a b c d e : K) :
    B.quad (hankel3 a b c d e) +ₖ B.quad (hankel3 a (⊖ₖb) c (⊖ₖd) e) =
      (quadOddHankel B a c e +ₖ quadOddHankel B a c e)
      +ₖ (quadEvenHankel B b d +ₖ quadEvenHankel B b d) := by
  have hplus : hankel3 a b c d e = Sym3.add (hankel3 a 𝟎 c 𝟎 e) (hankel3 𝟎 b 𝟎 d 𝟎) := by
    simp only [hankel3, Sym3.add, OrderedCommRing.zero_add, add_zeroK]
  have hminus : hankel3 a (⊖ₖb) c (⊖ₖd) e = Sym3.sub (hankel3 a 𝟎 c 𝟎 e) (hankel3 𝟎 b 𝟎 d 𝟎) := by
    simp only [hankel3, Sym3.sub, Sym3.add, Sym3.neg, neg_zeroK,
               OrderedCommRing.zero_add, add_zeroK]
  rw [hplus, hminus, B.parallelogram, quad_odd_hankel_eq, quad_even_hankel_eq]

/-- Compact 9-component covariance functional on the Hankel subspace of `Sym_3(K)`. -/
def evalCov9 (B : SymBilin K) (s00 s02 s04 s22 s24 s44 e11 e13 e33 : K) : K :=
  (s00 *ₖ B.eval E0 E0)
  +ₖ ((s02 +ₖ s02) *ₖ B.eval E0 E2)
  +ₖ ((s04 +ₖ s04) *ₖ B.eval E0 E4)
  +ₖ (s22 *ₖ B.eval E2 E2)
  +ₖ ((s24 +ₖ s24) *ₖ B.eval E2 E4)
  +ₖ (s44 *ₖ B.eval E4 E4)
  +ₖ (e11 *ₖ B.eval E1 E1)
  +ₖ ((e13 +ₖ e13) *ₖ B.eval E1 E3)
  +ₖ (e33 *ₖ B.eval E3 E3)

theorem evalCov9_add (B : SymBilin K)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : K) :
    evalCov9 B a0 a1 a2 a3 a4 a5 a6 a7 a8 +ₖ evalCov9 B b0 b1 b2 b3 b4 b5 b6 b7 b8 =
    evalCov9 B (a0 +ₖ b0) (a1 +ₖ b1) (a2 +ₖ b2) (a3 +ₖ b3) (a4 +ₖ b4) (a5 +ₖ b5)
               (a6 +ₖ b6) (a7 +ₖ b7) (a8 +ₖ b8) := by
  unfold evalCov9
  have h2 : ∀ x y z : K, ((x +ₖ x) *ₖ z) +ₖ ((y +ₖ y) *ₖ z) = ((x +ₖ y) +ₖ (x +ₖ y)) *ₖ z := by
    intro x y z
    rw [← right_distribK]
    congr 1
    rw [OrderedCommRing.add_assoc x x (y +ₖ y),
        ← OrderedCommRing.add_assoc x y y,
        OrderedCommRing.add_comm x y,
        OrderedCommRing.add_assoc y x y,
        ← OrderedCommRing.add_assoc x y (x +ₖ y),
        OrderedCommRing.add_comm x y]
  have h1 : ∀ x y z : K, (x *ₖ z) +ₖ (y *ₖ z) = (x +ₖ y) *ₖ z := fun x y z => (right_distribK x y z).symm
  have hzip : ∀ p1 q1 p2 q2 : K, (p1 +ₖ p2) +ₖ (q1 +ₖ q2) = (p1 +ₖ q1) +ₖ (p2 +ₖ q2) := by
    intro p1 q1 p2 q2
    rw [OrderedCommRing.add_assoc p1 p2 (q1 +ₖ q2),
        ← OrderedCommRing.add_assoc p2 q1 q2,
        OrderedCommRing.add_comm p2 q1,
        OrderedCommRing.add_assoc q1 p2 q2,
        ← OrderedCommRing.add_assoc p1 q1 (p2 +ₖ q2)]
  have hstep : ∀ x1 x2 y1 y2 z1 z2 : K,
      x1 +ₖ x2 = z1 → y1 +ₖ y2 = z2 → (x1 +ₖ y1) +ₖ (x2 +ₖ y2) = z1 +ₖ z2 := by
    intro x1 x2 y1 y2 z1 z2 hx hy
    rw [hzip, hx, hy]
  exact hstep _ _ _ _ _ _
    (hstep _ _ _ _ _ _
      (hstep _ _ _ _ _ _
        (hstep _ _ _ _ _ _
          (hstep _ _ _ _ _ _
            (hstep _ _ _ _ _ _
              (hstep _ _ _ _ _ _
                (hstep _ _ _ _ _ _ (h1 _ _ _) (h2 _ _ _))
                (h2 _ _ _))
              (h1 _ _ _))
            (h2 _ _ _))
          (h1 _ _ _))
        (h1 _ _ _))
      (h2 _ _ _))
    (h1 _ _ _)

theorem evalCov9_smul (B : SymBilin K) (w s00 s02 s04 s22 s24 s44 e11 e13 e33 : K) :
    w *ₖ evalCov9 B s00 s02 s04 s22 s24 s44 e11 e13 e33 =
    evalCov9 B (w *ₖ s00) (w *ₖ s02) (w *ₖ s04) (w *ₖ s22) (w *ₖ s24) (w *ₖ s44)
               (w *ₖ e11) (w *ₖ e13) (w *ₖ e33) := by
  unfold evalCov9
  have h2 : ∀ x y : K, w *ₖ ((x +ₖ x) *ₖ y) = ((w *ₖ x) +ₖ (w *ₖ x)) *ₖ y := by
    intro x y
    rw [← OrderedCommRing.mul_assoc, OrderedCommRing.left_distrib]
  have h1 : ∀ x y : K, w *ₖ (x *ₖ y) = (w *ₖ x) *ₖ y := fun x y => (OrderedCommRing.mul_assoc w x y).symm
  repeat rw [OrderedCommRing.left_distrib]
  rw [h1, h2, h2, h1, h2, h1, h1, h2, h1]

theorem quad_hankel_pair_eq_evalCov9 (B : SymBilin K) (a b c d e : K) :
    B.quad (hankel3 a b c d e) +ₖ B.quad (hankel3 a (⊖ₖb) c (⊖ₖd) e) =
      evalCov9 B (a *ₖ a) (a *ₖ c) (a *ₖ e) (c *ₖ c) (c *ₖ e) (e *ₖ e) (b *ₖ b) (b *ₖ d) (d *ₖ d)
      +ₖ evalCov9 B (a *ₖ a) (a *ₖ c) (a *ₖ e) (c *ₖ c) (c *ₖ e) (e *ₖ e) (b *ₖ b) (b *ₖ d) (d *ₖ d) := by
  rw [quad_hankel_pair_sum]
  have hsum : quadOddHankel B a c e +ₖ quadEvenHankel B b d =
      evalCov9 B (a *ₖ a) (a *ₖ c) (a *ₖ e) (c *ₖ c) (c *ₖ e) (e *ₖ e) (b *ₖ b) (b *ₖ d) (d *ₖ d) := by
    unfold quadOddHankel quadEvenHankel evalCov9
    simp only [OrderedCommRing.add_assoc]
  rw [← hsum]
  rw [OrderedCommRing.add_assoc (quadOddHankel B a c e) (quadOddHankel B a c e),
      ← OrderedCommRing.add_assoc (quadOddHankel B a c e) (quadEvenHankel B b d),
      OrderedCommRing.add_comm (quadOddHankel B a c e) (quadEvenHankel B b d),
      OrderedCommRing.add_assoc (quadEvenHankel B b d) (quadOddHankel B a c e),
      ← OrderedCommRing.add_assoc (quadOddHankel B a c e) (quadEvenHankel B b d),
      OrderedCommRing.add_comm (quadEvenHankel B b d) (quadOddHankel B a c e)]

end Sym3Theory

/-! ## 3. Exact Integer Certificate: 9 Single-Digit Singular Hankel Matrices -/

structure IntHankel where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int

def IntHankel.det (h : IntHankel) : Int :=
  h.a * (h.c * h.e - h.d * h.d)
  - h.b * (h.b * h.e - h.d * h.c)
  + h.c * (h.b * h.d - h.c * h.c)

def IntHankel.flip (h : IntHankel) : IntHankel := ⟨h.a, -h.b, h.c, -h.d, h.e⟩

def atom0 : IntHankel := ⟨1, 0, 3, 0, 9⟩
def atom1 : IntHankel := ⟨4, 2, 2, 3, 5⟩
def atom2 : IntHankel := ⟨5, 4, 5, 7, 10⟩
def atom3 : IntHankel := ⟨5, 1, 2, 1, 1⟩
def atom4 : IntHankel := ⟨1, 0, 2, 0, 4⟩
def atom5 : IntHankel := ⟨5, 4, 5, 1, 10⟩
def atom6 : IntHankel := ⟨9, 0, 6, 0, 4⟩
def atom7 : IntHankel := ⟨9, 3, 6, 7, 9⟩
def atom8 : IntHankel := ⟨9, 5, 5, 5, 5⟩

theorem atoms_det_zero :
    atom0.det = 0 ∧ atom0.flip.det = 0 ∧
    atom1.det = 0 ∧ atom1.flip.det = 0 ∧
    atom2.det = 0 ∧ atom2.flip.det = 0 ∧
    atom3.det = 0 ∧ atom3.flip.det = 0 ∧
    atom4.det = 0 ∧ atom4.flip.det = 0 ∧
    atom5.det = 0 ∧ atom5.flip.det = 0 ∧
    atom6.det = 0 ∧ atom6.flip.det = 0 ∧
    atom7.det = 0 ∧ atom7.flip.det = 0 ∧
    atom8.det = 0 ∧ atom8.flip.det = 0 := by
  decide

def IntHankel.toSym3 {K : Type} [OrderedCommRing K] (h : IntHankel) : Sym3 K :=
  hankel3 (ofIntK h.a) (ofIntK h.b) (ofIntK h.c) (ofIntK h.d) (ofIntK h.e)

theorem IntHankel.det3_eq {K : Type} [OrderedCommRing K] (h : IntHankel) :
    det3 (h.toSym3 (K := K)) = ofIntK h.det := by
  unfold det3 IntHankel.toSym3 hankel3 IntHankel.det
  simp only [Int.sub_eq_add_neg, ofIntK_add, ofIntK_mul, ofIntK_neg]

theorem IntHankel.quad_pair_nonneg {K : Type} [OrderedCommRing K]
    (B : SymBilin K) (hC : InMuratTartarCone B) (h : IntHankel)
    (hdet1 : h.det = 0) (hdet2 : h.flip.det = 0) :
    OrderedCommRing.le OrderedCommRing.zero
      (OrderedCommRing.add (B.quad (h.toSym3 (K := K))) (B.quad (h.flip.toSym3 (K := K)))) := by
  have h1 : det3 (h.toSym3 (K := K)) = OrderedCommRing.zero := by
    rw [IntHankel.det3_eq, hdet1]; rfl
  have h2 : det3 (h.flip.toSym3 (K := K)) = OrderedCommRing.zero := by
    rw [IntHankel.det3_eq, hdet2]; rfl
  exact add_nonnegK (hC _ h1) (hC _ h2)

def sumAtomCov (w0 w1 w2 w3 w4 w5 w6 w7 w8 : Int) (f : IntHankel → Int) : Int :=
  w0 * f atom0 + w1 * f atom1 + w2 * f atom2 + w3 * f atom3 + w4 * f atom4
  + w5 * f atom5 + w6 * f atom6 + w7 * f atom7 + w8 * f atom8

theorem evalCov9_nonneg_of_atom_cert {K : Type} [OrderedCommRing K]
    (B : SymBilin K) (hC : InMuratTartarCone B)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 : Int)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4)
    (hw5 : 0 ≤ w5) (hw6 : 0 ≤ w6) (hw7 : 0 ≤ w7) (hw8 : 0 ≤ w8)
    (t00 t02 t04 t22 t24 t44 t11 t13 t33 : Int)
    (h00 : sumAtomCov w0 w1 w2 w3 w4 w5 w6 w7 w8 (fun h => h.a * h.a) = t00)
    (h02 : sumAtomCov w0 w1 w2 w3 w4 w5 w6 w7 w8 (fun h => h.a * h.c) = t02)
    (h04 : sumAtomCov w0 w1 w2 w3 w4 w5 w6 w7 w8 (fun h => h.a * h.e) = t04)
    (h22 : sumAtomCov w0 w1 w2 w3 w4 w5 w6 w7 w8 (fun h => h.c * h.c) = t22)
    (h24 : sumAtomCov w0 w1 w2 w3 w4 w5 w6 w7 w8 (fun h => h.c * h.e) = t24)
    (h44 : sumAtomCov w0 w1 w2 w3 w4 w5 w6 w7 w8 (fun h => h.e * h.e) = t44)
    (h11 : sumAtomCov w0 w1 w2 w3 w4 w5 w6 w7 w8 (fun h => h.b * h.b) = t11)
    (h13 : sumAtomCov w0 w1 w2 w3 w4 w5 w6 w7 w8 (fun h => h.b * h.d) = t13)
    (h33 : sumAtomCov w0 w1 w2 w3 w4 w5 w6 w7 w8 (fun h => h.d * h.d) = t33) :
    OrderedCommRing.le OrderedCommRing.zero
      (OrderedCommRing.add
        (evalCov9 B (ofIntK t00) (ofIntK t02) (ofIntK t04) (ofIntK t22) (ofIntK t24)
                    (ofIntK t44) (ofIntK t11) (ofIntK t13) (ofIntK t33))
        (evalCov9 B (ofIntK t00) (ofIntK t02) (ofIntK t04) (ofIntK t22) (ofIntK t24)
                    (ofIntK t44) (ofIntK t11) (ofIntK t13) (ofIntK t33))) := by
  have hdet := atoms_det_zero
  have hterm : ∀ (w : Int) (h : IntHankel),
      OrderedCommRing.mul (ofIntK w)
        (OrderedCommRing.add (B.quad (h.toSym3 (K := K))) (B.quad (h.flip.toSym3 (K := K)))) =
      OrderedCommRing.add
        (evalCov9 B (ofIntK (w * (h.a * h.a))) (ofIntK (w * (h.a * h.c))) (ofIntK (w * (h.a * h.e)))
                    (ofIntK (w * (h.c * h.c))) (ofIntK (w * (h.c * h.e))) (ofIntK (w * (h.e * h.e)))
                    (ofIntK (w * (h.b * h.b))) (ofIntK (w * (h.b * h.d))) (ofIntK (w * (h.d * h.d))))
        (evalCov9 B (ofIntK (w * (h.a * h.a))) (ofIntK (w * (h.a * h.c))) (ofIntK (w * (h.a * h.e)))
                    (ofIntK (w * (h.c * h.c))) (ofIntK (w * (h.c * h.e))) (ofIntK (w * (h.e * h.e)))
                    (ofIntK (w * (h.b * h.b))) (ofIntK (w * (h.b * h.d))) (ofIntK (w * (h.d * h.d)))) := by
    intro w h
    have hflip : h.flip.toSym3 (K := K) =
        hankel3 (ofIntK h.a) (OrderedCommRing.neg (ofIntK h.b)) (ofIntK h.c)
                (OrderedCommRing.neg (ofIntK h.d)) (ofIntK h.e) := by
      unfold IntHankel.flip IntHankel.toSym3
      simp only [ofIntK_neg]
    rw [hflip]
    unfold IntHankel.toSym3
    rw [quad_hankel_pair_eq_evalCov9, OrderedCommRing.left_distrib, evalCov9_smul]
    simp only [ofIntK_mul]
  have hn0 := OrderedCommRing.mul_nonneg _ _ (ofIntK_nonneg hw0)
    (IntHankel.quad_pair_nonneg B hC atom0 hdet.1 hdet.2.1)
  have hn1 := OrderedCommRing.mul_nonneg _ _ (ofIntK_nonneg hw1)
    (IntHankel.quad_pair_nonneg B hC atom1 hdet.2.2.1 hdet.2.2.2.1)
  have hn2 := OrderedCommRing.mul_nonneg _ _ (ofIntK_nonneg hw2)
    (IntHankel.quad_pair_nonneg B hC atom2 hdet.2.2.2.2.1 hdet.2.2.2.2.2.1)
  have hn3 := OrderedCommRing.mul_nonneg _ _ (ofIntK_nonneg hw3)
    (IntHankel.quad_pair_nonneg B hC atom3 hdet.2.2.2.2.2.2.1 hdet.2.2.2.2.2.2.2.1)
  have hn4 := OrderedCommRing.mul_nonneg _ _ (ofIntK_nonneg hw4)
    (IntHankel.quad_pair_nonneg B hC atom4 hdet.2.2.2.2.2.2.2.2.1 hdet.2.2.2.2.2.2.2.2.2.1)
  have hn5 := OrderedCommRing.mul_nonneg _ _ (ofIntK_nonneg hw5)
    (IntHankel.quad_pair_nonneg B hC atom5 hdet.2.2.2.2.2.2.2.2.2.2.1 hdet.2.2.2.2.2.2.2.2.2.2.2.1)
  have hn6 := OrderedCommRing.mul_nonneg _ _ (ofIntK_nonneg hw6)
    (IntHankel.quad_pair_nonneg B hC atom6 hdet.2.2.2.2.2.2.2.2.2.2.2.2.1 hdet.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hn7 := OrderedCommRing.mul_nonneg _ _ (ofIntK_nonneg hw7)
    (IntHankel.quad_pair_nonneg B hC atom7 hdet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hdet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hn8 := OrderedCommRing.mul_nonneg _ _ (ofIntK_nonneg hw8)
    (IntHankel.quad_pair_nonneg B hC atom8 hdet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hdet.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have hsum_nn := add_nonnegK (add_nonnegK (add_nonnegK (add_nonnegK
    (add_nonnegK (add_nonnegK (add_nonnegK (add_nonnegK hn0 hn1) hn2) hn3) hn4) hn5) hn6) hn7) hn8
  rw [hterm w0 atom0, hterm w1 atom1, hterm w2 atom2, hterm w3 atom3, hterm w4 atom4,
      hterm w5 atom5, hterm w6 atom6, hterm w7 atom7, hterm w8 atom8] at hsum_nn
  simp only [evalCov9_add, ← ofIntK_add] at hsum_nn
  rw [evalCov9_add]
  simp only [← ofIntK_add]
  have h2eq : ∀ (f : IntHankel → Int) (t : Int),
      sumAtomCov w0 w1 w2 w3 w4 w5 w6 w7 w8 f = t →
      (w0 * f atom0 + w0 * f atom0) + (w1 * f atom1 + w1 * f atom1) +
      (w2 * f atom2 + w2 * f atom2) + (w3 * f atom3 + w3 * f atom3) +
      (w4 * f atom4 + w4 * f atom4) + (w5 * f atom5 + w5 * f atom5) +
      (w6 * f atom6 + w6 * f atom6) + (w7 * f atom7 + w7 * f atom7) +
      (w8 * f atom8 + w8 * f atom8) = t + t := by
    intro f t hf; unfold sumAtomCov at hf; omega
  rw [h2eq (fun h => h.a * h.a) t00 h00,
      h2eq (fun h => h.a * h.c) t02 h02,
      h2eq (fun h => h.a * h.e) t04 h04,
      h2eq (fun h => h.c * h.c) t22 h22,
      h2eq (fun h => h.c * h.e) t24 h24,
      h2eq (fun h => h.e * h.e) t44 h44,
      h2eq (fun h => h.b * h.b) t11 h11,
      h2eq (fun h => h.b * h.d) t13 h13,
      h2eq (fun h => h.d * h.d) t33 h33] at hsum_nn
  exact hsum_nn

/-! ## 4. Theorem 1: Obstruction for Continuous Uniform Measure `Uniform[-2, 2]` -/

def D_unif : Nat := 652407351750
def wu0 : Int := 4542567240
def wu1 : Int := 1115171400
def wu2 : Int := 9034553185
def wu3 : Int := 2479194830
def wu4 : Int := 35754552750
def wu5 : Int := 925019991
def wu6 : Int := 27565914
def wu7 : Int := 5512167906
def wu8 : Int := 642579840

theorem unif_cov_identities :
    sumAtomCov wu0 wu1 wu2 wu3 wu4 wu5 wu6 wu7 wu8 (fun h => h.a * h.a) = 869876469000 ∧
    sumAtomCov wu0 wu1 wu2 wu3 wu4 wu5 wu6 wu7 wu8 (fun h => h.a * h.c) = 695901175200 ∧
    sumAtomCov wu0 wu1 wu2 wu3 wu4 wu5 wu6 wu7 wu8 (fun h => h.a * h.e) = 1192973443200 ∧
    sumAtomCov wu0 wu1 wu2 wu3 wu4 wu5 wu6 wu7 wu8 (fun h => h.c * h.c) = 662763024000 ∧
    sumAtomCov wu0 wu1 wu2 wu3 wu4 wu5 wu6 wu7 wu8 (fun h => h.c * h.e) = 1237157644800 ∧
    sumAtomCov wu0 wu1 wu2 wu3 wu4 wu5 wu6 wu7 wu8 (fun h => h.e * h.e) = 2429327738880 ∧
    sumAtomCov wu0 wu1 wu2 wu3 wu4 wu5 wu6 wu7 wu8 (fun h => h.b * h.b) = 231967058400 ∧
    sumAtomCov wu0 wu1 wu2 wu3 wu4 wu5 wu6 wu7 wu8 (fun h => h.b * h.d) = 397657814400 ∧
    sumAtomCov wu0 wu1 wu2 wu3 wu4 wu5 wu6 wu7 wu8 (fun h => h.d * h.d) = 742294586880 := by
  decide

theorem unif_moments_exact :
    3 * 869876469000 = 4 * (D_unif : Int) ∧
    15 * 695901175200 = 16 * (D_unif : Int) ∧
    35 * 1192973443200 = 64 * (D_unif : Int) ∧
    63 * 662763024000 = 64 * (D_unif : Int) ∧
    135 * 1237157644800 = 256 * (D_unif : Int) ∧
    275 * 2429327738880 = 1024 * (D_unif : Int) ∧
    45 * 231967058400 = 16 * (D_unif : Int) ∧
    105 * 397657814400 = 64 * (D_unif : Int) ∧
    225 * 742294586880 = 256 * (D_unif : Int) := by
  decide

def divNatK {K : Type} [OrderedField K] (num : Int) (den : Nat) : K :=
  OrderedCommRing.mul (ofIntK num) (OrderedField.inv (ofNatK den))

theorem divNatK_mul_den {K : Type} [OrderedField K] (num : Int) {den : Nat} (hden : den > 0) :
    OrderedCommRing.mul (ofNatK den) (divNatK (K := K) num den) = ofIntK num := by
  unfold divNatK
  rw [OrderedCommRing.mul_comm (ofIntK num), ← OrderedCommRing.mul_assoc,
      OrderedField.mul_inv_cancel _ (ofNatK_pos_ne_zero hden), OrderedCommRing.one_mul]

/-- **MAIN THEOREM 1 (Continuous Uniform Measure Obstruction):**
    Over ANY ordered field `K` (including `ℝ` and `ℚ`), for the 2D maximally non-degenerate
    scalar conservation law `∂_t u + ∂_{x₁}(u²/2) + ∂_{x₂}(u³/3) = 0` and Serre's symmetric
    matrix `S(u) = H(u, u²/2, u³/3, u⁴/4, u⁵/5)`, the non-Dirac probability measure
    `ν = Uniform[-2, 2]` satisfies the Murat–Tartar inequality
      `⟨ν, Q(S(u))⟩ - Q(⟨ν, S(u)⟩) ≥ 0`
    for EVERY quadratic form `Q` in the ENTIRE Murat–Tartar cone `C_3`! -/
theorem murat_tartar_obstruction_uniform_interval {K : Type} [OrderedField K]
    (B : SymBilin K) (hC : InMuratTartarCone B) :
    OrderedCommRing.le OrderedCommRing.zero
      (evalCov9 B
        (divNatK 4 3) (divNatK 16 15) (divNatK 64 35)
        (divNatK 64 63) (divNatK 256 135) (divNatK 1024 275)
        (divNatK 16 45) (divNatK 64 105) (divNatK 256 225)) := by
  have hid := unif_cov_identities
  have hmom := unif_moments_exact
  have h2D_nn := evalCov9_nonneg_of_atom_cert B hC
    wu0 wu1 wu2 wu3 wu4 wu5 wu6 wu7 wu8
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    869876469000 695901175200 1192973443200
    662763024000 1237157644800 2429327738880
    231967058400 397657814400 742294586880
    hid.1 hid.2.1 hid.2.2.1 hid.2.2.2.1 hid.2.2.2.2.1
    hid.2.2.2.2.2.1 hid.2.2.2.2.2.2.1 hid.2.2.2.2.2.2.2.1 hid.2.2.2.2.2.2.2.2
  have hscale : ∀ (num val : Int) (den : Nat), den > 0 →
      Int.ofNat den * val = num * Int.ofNat D_unif →
      OrderedCommRing.mul (ofNatK (K := K) D_unif) (divNatK num den) = ofIntK val := by
    intro num val den hden heq
    have hden_ne : ofNatK (K := K) den ≠ OrderedCommRing.zero := ofNatK_pos_ne_zero hden
    have h1 : OrderedCommRing.mul (ofNatK (K := K) den)
        (OrderedCommRing.mul (ofNatK D_unif) (divNatK num den)) =
        OrderedCommRing.mul (ofNatK den) (ofIntK val) := by
      rw [OrderedCommRing.mul_comm (ofNatK den), OrderedCommRing.mul_assoc,
          OrderedCommRing.mul_comm (divNatK num den), divNatK_mul_den num hden,
          OrderedCommRing.mul_comm (ofNatK D_unif)]
      show OrderedCommRing.mul (ofIntK num) (ofIntK (Int.ofNat D_unif)) =
           OrderedCommRing.mul (ofIntK (Int.ofNat den)) (ofIntK val)
      rw [← ofIntK_mul, ← ofIntK_mul, heq]
    have h2 := congrArg (OrderedCommRing.mul (OrderedField.inv (ofNatK (K := K) den))) h1
    simp only [← OrderedCommRing.mul_assoc,
               OrderedCommRing.mul_comm (OrderedField.inv (ofNatK den)) (ofNatK den),
               OrderedField.mul_inv_cancel _ hden_ne, OrderedCommRing.one_mul] at h2
    exact h2
  have hE_eq :
      OrderedCommRing.mul (ofNatK (K := K) (2 * D_unif))
        (evalCov9 B
          (divNatK 4 3) (divNatK 16 15) (divNatK 64 35)
          (divNatK 64 63) (divNatK 256 135) (divNatK 1024 275)
          (divNatK 16 45) (divNatK 64 105) (divNatK 256 225)) =
      OrderedCommRing.add
        (evalCov9 B (ofIntK 869876469000) (ofIntK 695901175200) (ofIntK 1192973443200)
                    (ofIntK 662763024000) (ofIntK 1237157644800) (ofIntK 2429327738880)
                    (ofIntK 231967058400) (ofIntK 397657814400) (ofIntK 742294586880))
        (evalCov9 B (ofIntK 869876469000) (ofIntK 695901175200) (ofIntK 1192973443200)
                    (ofIntK 662763024000) (ofIntK 1237157644800) (ofIntK 2429327738880)
                    (ofIntK 231967058400) (ofIntK 397657814400) (ofIntK 742294586880)) := by
    have h2 : ofNatK (K := K) (2 * D_unif) =
        OrderedCommRing.add (ofNatK D_unif) (ofNatK D_unif) := by
      rw [show 2 * D_unif = D_unif + D_unif by omega, ofNatK_add]
    rw [h2, right_distribK, evalCov9_smul]
    rw [hscale 4 869876469000 3 (by omega) hmom.1,
        hscale 16 695901175200 15 (by omega) hmom.2.1,
        hscale 64 1192973443200 35 (by omega) hmom.2.2.1,
        hscale 64 662763024000 63 (by omega) hmom.2.2.2.1,
        hscale 256 1237157644800 135 (by omega) hmom.2.2.2.2.1,
        hscale 1024 2429327738880 275 (by omega) hmom.2.2.2.2.2.1,
        hscale 16 231967058400 45 (by omega) hmom.2.2.2.2.2.2.1,
        hscale 64 397657814400 105 (by omega) hmom.2.2.2.2.2.2.2.1,
        hscale 256 742294586880 225 (by omega) hmom.2.2.2.2.2.2.2.2]
  rw [← hE_eq] at h2D_nn
  exact nonneg_of_mul_pos_nonneg (ofNatK_nonneg (2 * D_unif))
    (ofNatK_pos_ne_zero (by unfold D_unif; omega)) h2D_nn

/-! ## 5. Theorem 2: Obstruction for Explicit 6-Point Discrete Probability Measure `ν_6` -/

def serreS {K : Type} [OrderedField K] (u : K) : Sym3 K :=
  let u2 := OrderedCommRing.mul u u
  let u3 := OrderedCommRing.mul u2 u
  let u4 := OrderedCommRing.mul u3 u
  let u5 := OrderedCommRing.mul u4 u
  hankel3 u
    (OrderedCommRing.mul u2 (OrderedField.inv (ofNatK 2)))
    (OrderedCommRing.mul u3 (OrderedField.inv (ofNatK 3)))
    (OrderedCommRing.mul u4 (OrderedField.inv (ofNatK 4)))
    (OrderedCommRing.mul u5 (OrderedField.inv (ofNatK 5)))

def nu6_u1 {K : Type} [OrderedField K] : K := divNatK 93 50
def nu6_u2 {K : Type} [OrderedField K] : K := divNatK 66 50
def nu6_u3 {K : Type} [OrderedField K] : K := divNatK 24 50

def nu6_p1 {K : Type} [OrderedField K] : K := divNatK 4 50
def nu6_p2 {K : Type} [OrderedField K] : K := divNatK 9 50
def nu6_p3 {K : Type} [OrderedField K] : K := divNatK 12 50

def nu6_expect {K : Type} [OrderedField K] (g : K → K) : K :=
  OrderedCommRing.add
    (OrderedCommRing.mul nu6_p1 (OrderedCommRing.add (g nu6_u1) (g (OrderedCommRing.neg nu6_u1))))
    (OrderedCommRing.add
      (OrderedCommRing.mul nu6_p2 (OrderedCommRing.add (g nu6_u2) (g (OrderedCommRing.neg nu6_u2))))
      (OrderedCommRing.mul nu6_p3 (OrderedCommRing.add (g nu6_u3) (g (OrderedCommRing.neg nu6_u3)))))

def nu6_meanS {K : Type} [OrderedField K] : Sym3 K :=
  Sym3.add
    (Sym3.smul nu6_p1 (Sym3.add (serreS nu6_u1) (serreS (OrderedCommRing.neg nu6_u1))))
    (Sym3.add
      (Sym3.smul nu6_p2 (Sym3.add (serreS nu6_u2) (serreS (OrderedCommRing.neg nu6_u2))))
      (Sym3.smul nu6_p3 (Sym3.add (serreS nu6_u3) (serreS (OrderedCommRing.neg nu6_u3)))))

def D6 : Nat := 4086044921875000000000000000
def w6_0 : Int := 20760036826653138926465640
def w6_1 : Int := 9025763377472953932469320
def w6_2 : Int := 54582845378934176910696825
def w6_3 : Int := 24121326910301871207340950
def w6_4 : Int := 213855374495109439706664330
def w6_5 : Int := 5651777443701867399726399
def w6_6 : Int := 471775147443504264906486
def w6_7 : Int := 29861766767929371291951354
def w6_8 : Int := 4095585924938510498737920

def nu6_cov_int (i j : Nat) : Int :=
  let n1 : Int := 93; let n2 : Int := 66; let n3 : Int := 24
  let p1 : Int := 4;  let p2 : Int := 9;  let p3 : Int := 12
  let raw_moment (k : Nat) : Int :=
    2 * (p1 * (n1 ^ k) + p2 * (n2 ^ k) + p3 * (n3 ^ k))
  if i % 2 == 0 ∧ j % 2 == 0 then
    50 * raw_moment (i + j + 2)
  else if i % 2 == 1 ∧ j % 2 == 1 then
    50 * raw_moment (i + j + 2) - raw_moment (i + 1) * raw_moment (j + 1)
  else 0

theorem nu6_prob_sum : (4 + 9 + 12 + 12 + 9 + 4 : Int) = 50 := by decide

theorem nu6_cov_identities :
    (50 ^ 4 * 1 * 1) * sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.a * h.a) = (D6 : Int) * nu6_cov_int 0 0 ∧
    (50 ^ 6 * 1 * 3) * sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.a * h.c) = (D6 : Int) * nu6_cov_int 0 2 ∧
    (50 ^ 8 * 1 * 5) * sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.a * h.e) = (D6 : Int) * nu6_cov_int 0 4 ∧
    (50 ^ 8 * 3 * 3) * sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.c * h.c) = (D6 : Int) * nu6_cov_int 2 2 ∧
    (50 ^ 10 * 3 * 5) * sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.c * h.e) = (D6 : Int) * nu6_cov_int 2 4 ∧
    (50 ^ 12 * 5 * 5) * sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.e * h.e) = (D6 : Int) * nu6_cov_int 4 4 ∧
    (50 ^ 6 * 2 * 2) * sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.b * h.b) = (D6 : Int) * nu6_cov_int 1 1 ∧
    (50 ^ 8 * 2 * 4) * sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.b * h.d) = (D6 : Int) * nu6_cov_int 1 3 ∧
    (50 ^ 10 * 4 * 4) * sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.d * h.d) = (D6 : Int) * nu6_cov_int 3 3 := by
  decide

theorem divNatK_mul {K : Type} [OrderedField K] (a b : Int) {c d : Nat} (hc : c > 0) (hd : d > 0) :
    OrderedCommRing.mul (divNatK (K := K) a c) (divNatK b d) = divNatK (a * b) (c * d) := by
  have hcd : c * d > 0 := Nat.mul_pos hc hd
  have h1 : OrderedCommRing.mul (ofNatK (K := K) (c * d))
      (OrderedCommRing.mul (divNatK a c) (divNatK b d)) = ofIntK (a * b) := by
    rw [ofNatK_mul, OrderedCommRing.mul_assoc (ofNatK c),
        ← OrderedCommRing.mul_assoc (ofNatK d),
        OrderedCommRing.mul_comm (ofNatK d) (divNatK a c),
        OrderedCommRing.mul_assoc (divNatK a c),
        divNatK_mul_den b hd, ← OrderedCommRing.mul_assoc,
        divNatK_mul_den a hc, ofIntK_mul]
  have h2 := congrArg (OrderedCommRing.mul (OrderedField.inv (ofNatK (K := K) (c * d)))) h1
  simp only [← OrderedCommRing.mul_assoc,
             OrderedCommRing.mul_comm (OrderedField.inv (ofNatK (c * d))) (ofNatK (c * d)),
             OrderedField.mul_inv_cancel _ (ofNatK_pos_ne_zero hcd),
             OrderedCommRing.one_mul] at h2
  rw [OrderedCommRing.mul_comm (OrderedField.inv (ofNatK (c * d))) (ofIntK (a * b))] at h2
  exact h2

theorem divNatK_add {K : Type} [OrderedField K] (a b : Int) (c : Nat) :
    OrderedCommRing.add (divNatK (K := K) a c) (divNatK b c) = divNatK (a + b) c := by
  unfold divNatK
  rw [← right_distribK, ← ofIntK_add]

theorem divNatK_neg {K : Type} [OrderedField K] (a : Int) (c : Nat) :
    OrderedCommRing.neg (divNatK (K := K) a c) = divNatK (-a) c := by
  unfold divNatK
  rw [ofIntK_neg, neg_mulK]

theorem divNatK_eq_of_cross {K : Type} [OrderedField K] (a b : Int) {c d : Nat}
    (hc : c > 0) (hd : d > 0) (h : a * Int.ofNat d = b * Int.ofNat c) :
    divNatK (K := K) a c = divNatK b d := by
  have hcd : c * d > 0 := Nat.mul_pos hc hd
  have h1 : OrderedCommRing.mul (ofNatK (K := K) (c * d)) (divNatK a c) =
            OrderedCommRing.mul (ofNatK (K := K) (c * d)) (divNatK b d) := by
    rw [ofNatK_mul, OrderedCommRing.mul_comm (ofNatK c) (ofNatK d),
        OrderedCommRing.mul_assoc (ofNatK d), divNatK_mul_den a hc,
        OrderedCommRing.mul_comm (ofNatK d) (ofIntK a)]
    rw [OrderedCommRing.mul_comm (ofNatK d) (ofNatK c),
        OrderedCommRing.mul_assoc (ofNatK c), divNatK_mul_den b hd,
        OrderedCommRing.mul_comm (ofNatK c) (ofIntK b)]
    show OrderedCommRing.mul (ofIntK a) (ofIntK (Int.ofNat d)) =
         OrderedCommRing.mul (ofIntK b) (ofIntK (Int.ofNat c))
    rw [← ofIntK_mul, ← ofIntK_mul, h]
  have h2 := congrArg (OrderedCommRing.mul (OrderedField.inv (ofNatK (K := K) (c * d)))) h1
  simp only [← OrderedCommRing.mul_assoc,
             OrderedCommRing.mul_comm (OrderedField.inv (ofNatK (c * d))) (ofNatK (c * d)),
             OrderedField.mul_inv_cancel _ (ofNatK_pos_ne_zero hcd),
             OrderedCommRing.one_mul] at h2
  exact h2

theorem divNatK_add_cross {K : Type} [OrderedField K] (a b : Int) {c d : Nat}
    (hc : c > 0) (hd : d > 0) :
    OrderedCommRing.add (divNatK (K := K) a c) (divNatK b d) =
    divNatK (a * Int.ofNat d + b * Int.ofNat c) (c * d) := by
  have h1 : divNatK (K := K) a c = divNatK (a * Int.ofNat d) (c * d) :=
    divNatK_eq_of_cross a (a * Int.ofNat d) hc (Nat.mul_pos hc hd) (by
      show a * ((c * d : Nat) : Int) = a * (d : Int) * (c : Int)
      rw [Int.natCast_mul, Int.mul_assoc, Int.mul_comm (c : Int) (d : Int), ← Int.mul_assoc])
  have h2 : divNatK (K := K) b d = divNatK (b * Int.ofNat c) (c * d) :=
    divNatK_eq_of_cross b (b * Int.ofNat c) hd (Nat.mul_pos hc hd) (by
      show b * ((c * d : Nat) : Int) = b * (c : Int) * (d : Int)
      rw [Int.natCast_mul, Int.mul_assoc])
  rw [h1, h2, divNatK_add]

theorem serreS_divNat50 {K : Type} [OrderedField K] (n : Int) :
    serreS (K := K) (divNatK n 50) =
    hankel3 (divNatK n 50)
            (divNatK (n ^ 2) (50 ^ 2 * 2))
            (divNatK (n ^ 3) (50 ^ 3 * 3))
            (divNatK (n ^ 4) (50 ^ 4 * 4))
            (divNatK (n ^ 5) (50 ^ 5 * 5)) := by
  have hinv : ∀ d : Nat, OrderedField.inv (ofNatK (K := K) d) = divNatK 1 d := by
    intro d; unfold divNatK
    have h1 : ofIntK (K := K) 1 = OrderedCommRing.one := OrderedCommRing.zero_add _
    rw [h1, OrderedCommRing.one_mul]
  unfold serreS
  simp only [hinv]
  have hm : ∀ (a b : Int) (c d : Nat), c > 0 → d > 0 →
      OrderedCommRing.mul (divNatK (K := K) a c) (divNatK b d) = divNatK (a * b) (c * d) :=
    fun a b c d hc hd => divNatK_mul a b hc hd
  rw [hm n n 50 50 (by omega) (by omega)]
  rw [hm (n * n) n (50 * 50) 50 (by omega) (by omega)]
  rw [hm (n * n * n) n (50 * 50 * 50) 50 (by omega) (by omega)]
  rw [hm (n * n * n * n) n (50 * 50 * 50 * 50) 50 (by omega) (by omega)]
  rw [hm (n * n) 1 (50 * 50) 2 (by omega) (by omega)]
  rw [hm (n * n * n) 1 (50 * 50 * 50) 3 (by omega) (by omega)]
  rw [hm (n * n * n * n) 1 (50 * 50 * 50 * 50) 4 (by omega) (by omega)]
  rw [hm (n * n * n * n * n) 1 (50 * 50 * 50 * 50 * 50) 5 (by omega) (by omega)]
  have e2 : n * n * 1 = n ^ 2 := by grind
  have e3 : n * n * n * 1 = n ^ 3 := by grind
  have e4 : n * n * n * n * 1 = n ^ 4 := by grind
  have e5 : n * n * n * n * n * 1 = n ^ 5 := by grind
  rw [e2, e3, e4, e5]

theorem serreS_neg_divNat50 {K : Type} [OrderedField K] (n : Int) :
    serreS (K := K) (OrderedCommRing.neg (divNatK n 50)) =
    Sym3.neg (hankel3 (divNatK n 50)
            (OrderedCommRing.neg (divNatK (n ^ 2) (50 ^ 2 * 2)))
            (divNatK (n ^ 3) (50 ^ 3 * 3))
            (OrderedCommRing.neg (divNatK (n ^ 4) (50 ^ 4 * 4)))
            (divNatK (n ^ 5) (50 ^ 5 * 5))) := by
  have h1 : OrderedCommRing.neg (divNatK (K := K) n 50) = divNatK (-n) 50 := divNatK_neg n 50
  rw [h1, serreS_divNat50]
  unfold hankel3 Sym3.neg
  simp only [divNatK_neg]
  have h2 : (-n) ^ 2 = n ^ 2 := by grind
  have h3 : (-n) ^ 3 = -(n ^ 3) := by grind
  have h4 : (-n) ^ 4 = n ^ 4 := by grind
  have h5 : (-n) ^ 5 = -(n ^ 5) := by grind
  have hnn : ∀ a : Int, -(-a) = a := fun a => Int.neg_neg a
  rw [h2, h3, h4, h5, hnn, hnn]

theorem nu6_murat_tartar_eq_evalCov9 {K : Type} [OrderedField K] (B : SymBilin K) :
    OrderedCommRing.add (nu6_expect (fun u => B.quad (serreS u)))
      (OrderedCommRing.neg (B.quad nu6_meanS)) =
    evalCov9 B
      (divNatK (nu6_cov_int 0 0) (50 ^ 4 * 1 * 1))
      (divNatK (nu6_cov_int 0 2) (50 ^ 6 * 1 * 3))
      (divNatK (nu6_cov_int 0 4) (50 ^ 8 * 1 * 5))
      (divNatK (nu6_cov_int 2 2) (50 ^ 8 * 3 * 3))
      (divNatK (nu6_cov_int 2 4) (50 ^ 10 * 3 * 5))
      (divNatK (nu6_cov_int 4 4) (50 ^ 12 * 5 * 5))
      (divNatK (nu6_cov_int 1 1) (50 ^ 6 * 2 * 2))
      (divNatK (nu6_cov_int 1 3) (50 ^ 8 * 2 * 4))
      (divNatK (nu6_cov_int 3 3) (50 ^ 10 * 4 * 4)) := by
  have hpos_pow : ∀ k m : Nat, m > 0 → 50 ^ k * m > 0 := fun k m hm =>
    Nat.mul_pos (Nat.pow_pos (by omega)) hm
  have hpair_quad : ∀ n : Int,
      OrderedCommRing.add (B.quad (serreS (divNatK (K := K) n 50)))
        (B.quad (serreS (OrderedCommRing.neg (divNatK n 50)))) =
      evalCov9 B
        (divNatK (2 * n ^ 2) (50 ^ 2))
        (divNatK (2 * n ^ 4) (50 ^ 4 * 3))
        (divNatK (2 * n ^ 6) (50 ^ 6 * 5))
        (divNatK (2 * n ^ 6) (50 ^ 6 * 9))
        (divNatK (2 * n ^ 8) (50 ^ 8 * 15))
        (divNatK (2 * n ^ 10) (50 ^ 10 * 25))
        (divNatK (2 * n ^ 4) (50 ^ 4 * 4))
        (divNatK (2 * n ^ 6) (50 ^ 6 * 8))
        (divNatK (2 * n ^ 8) (50 ^ 8 * 16)) := by
    intro n
    rw [serreS_divNat50, serreS_neg_divNat50, B.quad_neg, quad_hankel_pair_eq_evalCov9, evalCov9_add]
    have hm : ∀ (a b : Int) (c d : Nat), c > 0 → d > 0 →
        OrderedCommRing.mul (divNatK (K := K) a c) (divNatK b d) = divNatK (a * b) (c * d) :=
      fun a b c d hc hd => divNatK_mul a b hc hd
    rw [hm n n 50 50 (by omega) (by omega),
        hm n (n ^ 3) 50 (50 ^ 3 * 3) (by omega) (hpos_pow 3 3 (by omega)),
        hm n (n ^ 5) 50 (50 ^ 5 * 5) (by omega) (hpos_pow 5 5 (by omega)),
        hm (n ^ 3) (n ^ 3) (50 ^ 3 * 3) (50 ^ 3 * 3) (hpos_pow 3 3 (by omega)) (hpos_pow 3 3 (by omega)),
        hm (n ^ 3) (n ^ 5) (50 ^ 3 * 3) (50 ^ 5 * 5) (hpos_pow 3 3 (by omega)) (hpos_pow 5 5 (by omega)),
        hm (n ^ 5) (n ^ 5) (50 ^ 5 * 5) (50 ^ 5 * 5) (hpos_pow 5 5 (by omega)) (hpos_pow 5 5 (by omega)),
        hm (n ^ 2) (n ^ 2) (50 ^ 2 * 2) (50 ^ 2 * 2) (hpos_pow 2 2 (by omega)) (hpos_pow 2 2 (by omega)),
        hm (n ^ 2) (n ^ 4) (50 ^ 2 * 2) (50 ^ 4 * 4) (hpos_pow 2 2 (by omega)) (hpos_pow 4 4 (by omega)),
        hm (n ^ 4) (n ^ 4) (50 ^ 4 * 4) (50 ^ 4 * 4) (hpos_pow 4 4 (by omega)) (hpos_pow 4 4 (by omega))]
    simp only [divNatK_add]
    have e0 : n * n + n * n = 2 * n ^ 2 := by grind
    have e1 : n * n ^ 3 + n * n ^ 3 = 2 * n ^ 4 := by grind
    have e2 : n * n ^ 5 + n * n ^ 5 = 2 * n ^ 6 := by grind
    have e3 : n ^ 3 * n ^ 3 + n ^ 3 * n ^ 3 = 2 * n ^ 6 := by grind
    have e4 : n ^ 3 * n ^ 5 + n ^ 3 * n ^ 5 = 2 * n ^ 8 := by grind
    have e5 : n ^ 5 * n ^ 5 + n ^ 5 * n ^ 5 = 2 * n ^ 10 := by grind
    have e6 : n ^ 2 * n ^ 2 + n ^ 2 * n ^ 2 = 2 * n ^ 4 := by grind
    have e7 : n ^ 2 * n ^ 4 + n ^ 2 * n ^ 4 = 2 * n ^ 6 := by grind
    have e8 : n ^ 4 * n ^ 4 + n ^ 4 * n ^ 4 = 2 * n ^ 8 := by grind
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]
  have hpair_mean : ∀ n : Int,
      Sym3.add (serreS (divNatK (K := K) n 50)) (serreS (OrderedCommRing.neg (divNatK n 50))) =
      hankel3 OrderedCommRing.zero
        (divNatK (2 * n ^ 2) (50 ^ 2 * 2))
        OrderedCommRing.zero
        (divNatK (2 * n ^ 4) (50 ^ 4 * 4))
        OrderedCommRing.zero := by
    intro n
    rw [serreS_divNat50, serreS_neg_divNat50]
    unfold hankel3 Sym3.add Sym3.neg
    simp only [add_right_negK, neg_negK, divNatK_add]
    have e2 : n ^ 2 + n ^ 2 = 2 * n ^ 2 := by grind
    have e4 : n ^ 4 + n ^ 4 = 2 * n ^ 4 := by grind
    rw [e2, e4]
  have hmean_eq : nu6_meanS (K := K) =
      hankel3 OrderedCommRing.zero
        (divNatK (2 * (4 * 93 ^ 2 + 9 * 66 ^ 2 + 12 * 24 ^ 2)) (50 ^ 3 * 2))
        OrderedCommRing.zero
        (divNatK (2 * (4 * 93 ^ 4 + 9 * 66 ^ 4 + 12 * 24 ^ 4)) (50 ^ 5 * 4))
        OrderedCommRing.zero := by
    unfold nu6_meanS nu6_u1 nu6_u2 nu6_u3 nu6_p1 nu6_p2 nu6_p3
    rw [hpair_mean 93, hpair_mean 66, hpair_mean 24]
    unfold hankel3 Sym3.add Sym3.smul
    simp only [mul_zeroK, OrderedCommRing.zero_add]
    rw [divNatK_mul _ _ (by omega) (hpos_pow 2 2 (by omega)),
        divNatK_mul _ _ (by omega) (hpos_pow 4 4 (by omega)),
        divNatK_mul _ _ (by omega) (hpos_pow 2 2 (by omega)),
        divNatK_mul _ _ (by omega) (hpos_pow 4 4 (by omega)),
        divNatK_mul _ _ (by omega) (hpos_pow 2 2 (by omega)),
        divNatK_mul _ _ (by omega) (hpos_pow 4 4 (by omega))]
    simp only [divNatK_add]
    have hm1 : divNatK (K := K) (4 * (2 * 93 ^ 2) + (9 * (2 * 66 ^ 2) + 12 * (2 * 24 ^ 2))) (50 * (50 ^ 2 * 2)) =
               divNatK (2 * (4 * 93 ^ 2 + 9 * 66 ^ 2 + 12 * 24 ^ 2)) (50 ^ 3 * 2) :=
      divNatK_eq_of_cross _ _ (by omega) (by omega) (by decide)
    have hm3 : divNatK (K := K) (4 * (2 * 93 ^ 4) + (9 * (2 * 66 ^ 4) + 12 * (2 * 24 ^ 4))) (50 * (50 ^ 4 * 4)) =
               divNatK (2 * (4 * 93 ^ 4 + 9 * 66 ^ 4 + 12 * 24 ^ 4)) (50 ^ 5 * 4) :=
      divNatK_eq_of_cross _ _ (by omega) (by omega) (by decide)
    rw [hm1, hm3]
  have hneg_even : ∀ x y : K,
      OrderedCommRing.neg (quadEvenHankel B x y) =
      evalCov9 B OrderedCommRing.zero OrderedCommRing.zero OrderedCommRing.zero
                 OrderedCommRing.zero OrderedCommRing.zero OrderedCommRing.zero
                 (OrderedCommRing.neg (OrderedCommRing.mul x x))
                 (OrderedCommRing.neg (OrderedCommRing.mul x y))
                 (OrderedCommRing.neg (OrderedCommRing.mul y y)) := by
    intro x y
    unfold quadEvenHankel evalCov9
    simp only [OrderedCommRing.zero_add, zero_mulK, neg_addK, neg_mulK]
    rw [← neg_addK (OrderedCommRing.mul x y) (OrderedCommRing.mul x y), neg_mulK]
  unfold nu6_expect nu6_u1 nu6_u2 nu6_u3 nu6_p1 nu6_p2 nu6_p3
  rw [hpair_quad 93, hpair_quad 66, hpair_quad 24, hmean_eq, quad_even_hankel_eq, hneg_even]
  simp only [evalCov9_smul, evalCov9_add]
  have hmul_p : ∀ (p a : Int) (d : Nat), d > 0 →
      OrderedCommRing.mul (divNatK (K := K) p 50) (divNatK a d) = divNatK (p * a) (50 * d) :=
    fun p a d hd => divNatK_mul p a (by omega) hd
  simp only [hmul_p _ _ (50 ^ 2) (Nat.pow_pos (by omega)),
             hmul_p _ _ (50 ^ 4 * 3) (hpos_pow 4 3 (by omega)),
             hmul_p _ _ (50 ^ 6 * 5) (hpos_pow 6 5 (by omega)),
             hmul_p _ _ (50 ^ 6 * 9) (hpos_pow 6 9 (by omega)),
             hmul_p _ _ (50 ^ 8 * 15) (hpos_pow 8 15 (by omega)),
             hmul_p _ _ (50 ^ 10 * 25) (hpos_pow 10 25 (by omega)),
             hmul_p _ _ (50 ^ 4 * 4) (hpos_pow 4 4 (by omega)),
             hmul_p _ _ (50 ^ 6 * 8) (hpos_pow 6 8 (by omega)),
             hmul_p _ _ (50 ^ 8 * 16) (hpos_pow 8 16 (by omega))]
  rw [divNatK_mul _ _ (hpos_pow 3 2 (by omega)) (hpos_pow 3 2 (by omega)),
      divNatK_mul _ _ (hpos_pow 3 2 (by omega)) (hpos_pow 5 4 (by omega)),
      divNatK_mul _ _ (hpos_pow 5 4 (by omega)) (hpos_pow 5 4 (by omega))]
  simp only [divNatK_add, divNatK_neg, add_zeroK]
  have hpos_p2 : ∀ k a b : Nat, a > 0 → b > 0 → 50 ^ k * a * b > 0 := fun k a b ha hb =>
    Nat.mul_pos (hpos_pow k a ha) hb
  have hcov_congr : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : K,
      a0 = b0 → a1 = b1 → a2 = b2 → a3 = b3 → a4 = b4 →
      a5 = b5 → a6 = b6 → a7 = b7 → a8 = b8 →
      evalCov9 B a0 a1 a2 a3 a4 a5 a6 a7 a8 = evalCov9 B b0 b1 b2 b3 b4 b5 b6 b7 b8 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 h0 h1 h2 h3 h4 h5 h6 h7 h8
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  apply hcov_congr
  · exact divNatK_eq_of_cross _ _ (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (hpos_p2 4 1 1 (by omega) (by omega)) (by decide)
  · exact divNatK_eq_of_cross _ _ (Nat.mul_pos (by omega) (hpos_pow 4 3 (by omega))) (hpos_p2 6 1 3 (by omega) (by omega)) (by decide)
  · exact divNatK_eq_of_cross _ _ (Nat.mul_pos (by omega) (hpos_pow 6 5 (by omega))) (hpos_p2 8 1 5 (by omega) (by omega)) (by decide)
  · exact divNatK_eq_of_cross _ _ (Nat.mul_pos (by omega) (hpos_pow 6 9 (by omega))) (hpos_p2 8 3 3 (by omega) (by omega)) (by decide)
  · exact divNatK_eq_of_cross _ _ (Nat.mul_pos (by omega) (hpos_pow 8 15 (by omega))) (hpos_p2 10 3 5 (by omega) (by omega)) (by decide)
  · exact divNatK_eq_of_cross _ _ (Nat.mul_pos (by omega) (hpos_pow 10 25 (by omega))) (hpos_p2 12 5 5 (by omega) (by omega)) (by decide)
  · rw [divNatK_add_cross _ _ (Nat.mul_pos (by omega) (hpos_pow 4 4 (by omega)))
                              (Nat.mul_pos (hpos_pow 3 2 (by omega)) (hpos_pow 3 2 (by omega)))]
    exact divNatK_eq_of_cross _ _ (Nat.mul_pos (Nat.mul_pos (by omega) (hpos_pow 4 4 (by omega)))
      (Nat.mul_pos (hpos_pow 3 2 (by omega)) (hpos_pow 3 2 (by omega)))) (hpos_p2 6 2 2 (by omega) (by omega)) (by decide)
  · rw [divNatK_add_cross _ _ (Nat.mul_pos (by omega) (hpos_pow 6 8 (by omega)))
                              (Nat.mul_pos (hpos_pow 3 2 (by omega)) (hpos_pow 5 4 (by omega)))]
    exact divNatK_eq_of_cross _ _ (Nat.mul_pos (Nat.mul_pos (by omega) (hpos_pow 6 8 (by omega)))
      (Nat.mul_pos (hpos_pow 3 2 (by omega)) (hpos_pow 5 4 (by omega)))) (hpos_p2 8 2 4 (by omega) (by omega)) (by decide)
  · rw [divNatK_add_cross _ _ (Nat.mul_pos (by omega) (hpos_pow 8 16 (by omega)))
                              (Nat.mul_pos (hpos_pow 5 4 (by omega)) (hpos_pow 5 4 (by omega)))]
    exact divNatK_eq_of_cross _ _ (Nat.mul_pos (Nat.mul_pos (by omega) (hpos_pow 8 16 (by omega)))
      (Nat.mul_pos (hpos_pow 5 4 (by omega)) (hpos_pow 5 4 (by omega)))) (hpos_p2 10 4 4 (by omega) (by omega)) (by decide)

/-- **MAIN THEOREM 2 (Explicit 6-Point Discrete Probability Measure Obstruction):**
    Over ANY ordered field `K` (including `ℝ` and `ℚ`), for the 2D maximally non-degenerate
    scalar conservation law `∂_t u + ∂_{x₁}(u²/2) + ∂_{x₂}(u³/3) = 0` and Serre's symmetric
    matrix `S(u) = H(u, u²/2, u³/3, u⁴/4, u⁵/5)`, the explicit 6-point non-Dirac probability
    measure `ν_6` satisfies the Murat–Tartar inequality
      `⟨ν_6, Q(S(u))⟩ ≥ Q(⟨ν_6, S(u)⟩)`
    for EVERY quadratic form `Q` in the ENTIRE Murat–Tartar cone `C_3`! -/
theorem murat_tartar_obstruction_discrete_6pt {K : Type} [OrderedField K]
    (B : SymBilin K) (hC : InMuratTartarCone B) :
    OrderedCommRing.le (B.quad nu6_meanS) (nu6_expect (fun u => B.quad (serreS u))) := by
  apply le_of_sub_nonnegK
  unfold subK
  rw [nu6_murat_tartar_eq_evalCov9]
  have hid := nu6_cov_identities
  have h2D_nn := evalCov9_nonneg_of_atom_cert B hC
    w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.a * h.a))
    (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.a * h.c))
    (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.a * h.e))
    (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.c * h.c))
    (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.c * h.e))
    (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.e * h.e))
    (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.b * h.b))
    (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.b * h.d))
    (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.d * h.d))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hscale : ∀ (num val : Int) (den : Nat), den > 0 →
      Int.ofNat den * val = Int.ofNat D6 * num →
      OrderedCommRing.mul (ofNatK (K := K) D6) (divNatK num den) = ofIntK val := by
    intro num val den hden heq
    have hden_ne : ofNatK (K := K) den ≠ OrderedCommRing.zero := ofNatK_pos_ne_zero hden
    have h1 : OrderedCommRing.mul (ofNatK (K := K) den)
        (OrderedCommRing.mul (ofNatK D6) (divNatK num den)) =
        OrderedCommRing.mul (ofNatK den) (ofIntK val) := by
      rw [OrderedCommRing.mul_comm (ofNatK den), OrderedCommRing.mul_assoc,
          OrderedCommRing.mul_comm (divNatK num den), divNatK_mul_den num hden]
      show OrderedCommRing.mul (ofIntK (Int.ofNat D6)) (ofIntK num) =
           OrderedCommRing.mul (ofIntK (Int.ofNat den)) (ofIntK val)
      rw [← ofIntK_mul, ← ofIntK_mul, heq]
    have h2 := congrArg (OrderedCommRing.mul (OrderedField.inv (ofNatK (K := K) den))) h1
    simp only [← OrderedCommRing.mul_assoc,
               OrderedCommRing.mul_comm (OrderedField.inv (ofNatK den)) (ofNatK den),
               OrderedField.mul_inv_cancel _ hden_ne, OrderedCommRing.one_mul] at h2
    exact h2
  have hE_eq :
      OrderedCommRing.mul (ofNatK (K := K) (2 * D6))
        (evalCov9 B
          (divNatK (nu6_cov_int 0 0) (50 ^ 4 * 1 * 1))
          (divNatK (nu6_cov_int 0 2) (50 ^ 6 * 1 * 3))
          (divNatK (nu6_cov_int 0 4) (50 ^ 8 * 1 * 5))
          (divNatK (nu6_cov_int 2 2) (50 ^ 8 * 3 * 3))
          (divNatK (nu6_cov_int 2 4) (50 ^ 10 * 3 * 5))
          (divNatK (nu6_cov_int 4 4) (50 ^ 12 * 5 * 5))
          (divNatK (nu6_cov_int 1 1) (50 ^ 6 * 2 * 2))
          (divNatK (nu6_cov_int 1 3) (50 ^ 8 * 2 * 4))
          (divNatK (nu6_cov_int 3 3) (50 ^ 10 * 4 * 4))) =
      OrderedCommRing.add
        (evalCov9 B
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.a * h.a)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.a * h.c)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.a * h.e)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.c * h.c)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.c * h.e)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.e * h.e)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.b * h.b)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.b * h.d)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.d * h.d))))
        (evalCov9 B
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.a * h.a)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.a * h.c)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.a * h.e)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.c * h.c)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.c * h.e)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.e * h.e)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.b * h.b)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.b * h.d)))
          (ofIntK (sumAtomCov w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 (fun h => h.d * h.d)))) := by
    have h2 : ofNatK (K := K) (2 * D6) =
        OrderedCommRing.add (ofNatK D6) (ofNatK D6) := by
      rw [show 2 * D6 = D6 + D6 by omega, ofNatK_add]
    rw [h2, right_distribK, evalCov9_smul]
    rw [hscale _ _ (50 ^ 4 * 1 * 1) (by decide) hid.1,
        hscale _ _ (50 ^ 6 * 1 * 3) (by decide) hid.2.1,
        hscale _ _ (50 ^ 8 * 1 * 5) (by decide) hid.2.2.1,
        hscale _ _ (50 ^ 8 * 3 * 3) (by decide) hid.2.2.2.1,
        hscale _ _ (50 ^ 10 * 3 * 5) (by decide) hid.2.2.2.2.1,
        hscale _ _ (50 ^ 12 * 5 * 5) (by decide) hid.2.2.2.2.2.1,
        hscale _ _ (50 ^ 6 * 2 * 2) (by decide) hid.2.2.2.2.2.2.1,
        hscale _ _ (50 ^ 8 * 2 * 4) (by decide) hid.2.2.2.2.2.2.2.1,
        hscale _ _ (50 ^ 10 * 4 * 4) (by decide) hid.2.2.2.2.2.2.2.2]
  rw [← hE_eq] at h2D_nn
  exact nonneg_of_mul_pos_nonneg (ofNatK_nonneg (2 * D6))
    (ofNatK_pos_ne_zero (by unfold D6; omega)) h2D_nn

/-! ## 6. Theorem 3: Exact Genuine Nonlinearity (2-Point Chords Are Strictly Definite) -/

/-- Exact determinant of `60 * (S(b) - S(a))` over `Int`:
    `det(60 (S(b) - S(a))) = 100 * (b - a)^9`, so `det(S(b) - S(a)) = (b - a)^9 / 2160 > 0`
    for all `a < b`. -/
theorem serreS_chord_det_identity (a b : Int) :
    let d0 := 60 * (b - a)
    let d1 := 30 * (b * b - a * a)
    let d2 := 20 * (b * b * b - a * a * a)
    let d3 := 15 * (b * b * b * b - a * a * a * a)
    let d4 := 12 * (b * b * b * b * b - a * a * a * a * a)
    d0 * (d2 * d4 - d3 * d3) - d1 * (d1 * d4 - d3 * d2) + d2 * (d1 * d3 - d2 * d2) =
      100 * (b - a) ^ 9 := by
  grind

/-- Verify that `ν_6` is a genuine non-Dirac probability measure over ANY `OrderedField K`:
    total probability = 1, and two distinct support points `u1 ≠ u2` both carry strictly positive weight. -/
theorem nu6_is_non_dirac_probability {K : Type} [OrderedField K] :
    nu6_expect (K := K) (fun _ => OrderedCommRing.one) = OrderedCommRing.one ∧
    nu6_u1 (K := K) ≠ nu6_u2 (K := K) ∧
    nu6_p1 (K := K) ≠ OrderedCommRing.zero ∧
    OrderedCommRing.le OrderedCommRing.zero (nu6_p1 (K := K)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold nu6_expect nu6_p1 nu6_p2 nu6_p3
    have h11 : OrderedCommRing.add (OrderedCommRing.one (K := K)) OrderedCommRing.one = ofNatK 2 := by
      show OrderedCommRing.add OrderedCommRing.one OrderedCommRing.one =
           OrderedCommRing.add (OrderedCommRing.add OrderedCommRing.zero OrderedCommRing.one) OrderedCommRing.one
      rw [OrderedCommRing.zero_add]
    have h1div : OrderedCommRing.one (K := K) = divNatK 1 1 := by
      unfold divNatK
      have h1 : ofIntK (K := K) 1 = OrderedCommRing.one := OrderedCommRing.zero_add _
      have h1n : ofNatK (K := K) 1 = OrderedCommRing.one := OrderedCommRing.zero_add _
      rw [h1, h1n, OrderedCommRing.one_mul]
      have hinv1 := OrderedField.mul_inv_cancel (OrderedCommRing.one (K := K)) OrderedCommRing.zero_ne_one.symm
      rw [OrderedCommRing.one_mul] at hinv1
      exact hinv1.symm
    have h2div : ofNatK (K := K) 2 = divNatK 2 1 := by
      unfold divNatK
      have h1n : ofNatK (K := K) 1 = OrderedCommRing.one := OrderedCommRing.zero_add _
      have hinv1 := OrderedField.mul_inv_cancel (OrderedCommRing.one (K := K)) OrderedCommRing.zero_ne_one.symm
      rw [OrderedCommRing.one_mul] at hinv1
      rw [h1n, hinv1, mul_oneK]; rfl
    dsimp only
    rw [h11, h2div, h1div]
    rw [divNatK_mul _ _ (by omega) (by omega), divNatK_mul _ _ (by omega) (by omega),
        divNatK_mul _ _ (by omega) (by omega), divNatK_add, divNatK_add]
    exact divNatK_eq_of_cross _ _ (by omega) (by omega) (by decide)
  · intro heq
    unfold nu6_u1 nu6_u2 at heq
    have hmul := congrArg (OrderedCommRing.mul (ofNatK (K := K) 50)) heq
    rw [divNatK_mul_den 93 (by omega), divNatK_mul_den 66 (by omega)] at hmul
    have hsub : ofIntK (K := K) ((93 : Nat) - (66 : Nat)) = OrderedCommRing.zero := by
      rw [ofIntK_sub_nat 93 66]
      show OrderedCommRing.add (ofIntK (K := K) 93) (OrderedCommRing.neg (ofIntK 66)) = OrderedCommRing.zero
      rw [hmul, add_right_negK]
    exact ofNatK_pos_ne_zero (K := K) (n := 27) (by omega) hsub
  · intro heq
    unfold nu6_p1 at heq
    have hmul := congrArg (OrderedCommRing.mul (ofNatK (K := K) 50)) heq
    rw [divNatK_mul_den 4 (by omega), mul_zeroK] at hmul
    exact ofNatK_pos_ne_zero (K := K) (n := 4) (by omega) hmul
  · unfold nu6_p1
    apply nonneg_of_mul_pos_nonneg (ofNatK_nonneg 50) (ofNatK_pos_ne_zero (by omega))
    rw [divNatK_mul_den 4 (by omega)]
    exact ofNatK_nonneg 4

end SerreProblem2Obstruction

#print axioms SerreProblem2Obstruction.atoms_det_zero
#print axioms SerreProblem2Obstruction.murat_tartar_obstruction_uniform_interval
#print axioms SerreProblem2Obstruction.murat_tartar_obstruction_discrete_6pt
#print axioms SerreProblem2Obstruction.nu6_is_non_dirac_probability
#print axioms SerreProblem2Obstruction.serreS_chord_det_identity

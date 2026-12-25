/-
  Complete Classification of Four-Dimensional Simple Evolution Algebras over Arbitrary Fields
  Resolution of Question 25 (q:simple) of Kaygorodov–Martín González–Viruel (arXiv:2610.22248).

  Self-contained pure Lean 4 (leanprover/lean4:v4.36.0), Init-only, zero external imports.
-/

namespace SimpleEvolution4D

/-! ## Part 1: Arbitrary Field Typeclass, Multiplicative Group, and Integer Powers -/

class KField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

section FieldLemmas
variable {K : Type u} [KField K]

scoped notation "𝟎" => KField.zero
scoped notation "𝟏" => KField.one
scoped infixl:65 " ⊞ " => KField.add
scoped prefix:75 "⊟" => KField.neg
scoped infixl:70 " ⊠ " => KField.mul
scoped postfix:max "⁻¹" => KField.inv

def ksub (a b : K) : K := a ⊞ (⊟b)
scoped infixl:65 " ⊝ " => ksub

theorem add_zero (a : K) : a ⊞ 𝟎 = a := by
  rw [KField.add_comm, KField.zero_add]

theorem add_right_neg (a : K) : a ⊞ (⊟a) = 𝟎 := by
  rw [KField.add_comm, KField.add_left_neg]

theorem mul_one (a : K) : a ⊠ 𝟏 = a := by
  rw [KField.mul_comm, KField.one_mul]

theorem right_distrib (a b c : K) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [KField.mul_comm, KField.left_distrib, KField.mul_comm c a, KField.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊟a) ⊞ (a ⊞ b) = (⊟a) ⊞ (a ⊞ c) := congrArg (KField.add (⊟a)) h
  rw [← KField.add_assoc, ← KField.add_assoc, KField.add_left_neg, KField.zero_add, KField.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a ⊞ c = b ⊞ c) : a = b := by
  rw [KField.add_comm a c, KField.add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : a ⊠ 𝟎 = 𝟎 := by
  have h : (a ⊠ 𝟎) ⊞ (a ⊠ 𝟎) = (a ⊠ 𝟎) ⊞ 𝟎 := by
    rw [← KField.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 𝟎 ⊠ a = 𝟎 := by
  rw [KField.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : a ⊞ b = 𝟎) : b = ⊟a := by
  have h1 : a ⊞ b = a ⊞ (⊟a) := by rw [h, add_right_neg]
  exact add_left_cancel h1

theorem neg_zero : (⊟(𝟎 : K)) = 𝟎 :=
  (neg_eq_of_add_eq_zero (add_zero (𝟎 : K))).symm

theorem neg_neg (a : K) : ⊟(⊟a) = a :=
  (neg_eq_of_add_eq_zero (KField.add_left_neg a)).symm

theorem neg_add (a b : K) : ⊟(a ⊞ b) = (⊟a) ⊞ (⊟b) := by
  symm; apply neg_eq_of_add_eq_zero
  calc (a ⊞ b) ⊞ ((⊟a) ⊞ (⊟b))
      = (a ⊞ (⊟a)) ⊞ (b ⊞ (⊟b)) := by
          rw [KField.add_assoc, ← KField.add_assoc b, KField.add_comm b (⊟a),
              KField.add_assoc (⊟a), ← KField.add_assoc]
    _ = 𝟎 ⊞ 𝟎 := by rw [add_right_neg, add_right_neg]
    _ = 𝟎 := add_zero 𝟎

theorem mul_neg (a b : K) : a ⊠ (⊟b) = ⊟(a ⊠ b) := by
  apply neg_eq_of_add_eq_zero
  rw [← KField.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : (⊟a) ⊠ b = ⊟(a ⊠ b) := by
  rw [KField.mul_comm, mul_neg, KField.mul_comm]

theorem sub_self (a : K) : a ⊝ a = 𝟎 := add_right_neg a

theorem sub_eq_zero {a b : K} : a ⊝ b = 𝟎 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a ⊝ b) ⊞ b = 𝟎 ⊞ b := congrArg (fun x => x ⊞ b) h
    rw [KField.zero_add] at h1
    unfold ksub at h1
    rw [KField.add_assoc, KField.add_left_neg, add_zero] at h1
    exact h1
  · intro h; rw [h]; exact sub_self b

theorem inv_mul_cancel {a : K} (ha : a ≠ 𝟎) : a⁻¹ ⊠ a = 𝟏 := by
  rw [KField.mul_comm, KField.mul_inv_cancel a ha]

theorem mul_ne_zero {a b : K} (ha : a ≠ 𝟎) (hb : b ≠ 𝟎) : a ⊠ b ≠ 𝟎 := by
  intro h
  have h1 : a⁻¹ ⊠ (a ⊠ b) = a⁻¹ ⊠ 𝟎 := congrArg (KField.mul a⁻¹) h
  rw [← KField.mul_assoc, inv_mul_cancel ha, KField.one_mul, mul_zero] at h1
  exact hb h1

theorem mul_eq_zero {a b : K} (h : a ⊠ b = 𝟎) : a = 𝟎 ∨ b = 𝟎 := by
  by_cases ha : a = 𝟎
  · exact Or.inl ha
  · right
    by_cases hb : b = 𝟎
    · exact hb
    · exact absurd h (mul_ne_zero ha hb)

theorem inv_ne_zero {a : K} (ha : a ≠ 𝟎) : a⁻¹ ≠ 𝟎 := by
  intro h
  have h1 := KField.mul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact KField.zero_ne_one h1

theorem mul_left_cancel {a b c : K} (ha : a ≠ 𝟎) (h : a ⊠ b = a ⊠ c) : b = c := by
  have h1 : a⁻¹ ⊠ (a ⊠ b) = a⁻¹ ⊠ (a ⊠ c) := congrArg (KField.mul a⁻¹) h
  rw [← KField.mul_assoc, ← KField.mul_assoc, inv_mul_cancel ha, KField.one_mul, KField.one_mul] at h1
  exact h1

theorem inv_unique {a b : K} (h : a ⊠ b = 𝟏) : b = a⁻¹ := by
  have ha : a ≠ 𝟎 := by
    intro h0; rw [h0, zero_mul] at h; exact KField.zero_ne_one h
  exact mul_left_cancel ha (by rw [h, KField.mul_inv_cancel a ha])

theorem one_inv : (𝟏 : K)⁻¹ = 𝟏 :=
  (inv_unique (mul_one (𝟏 : K))).symm

theorem mul_inv (a b : K) (ha : a ≠ 𝟎) (hb : b ≠ 𝟎) : (a ⊠ b)⁻¹ = a⁻¹ ⊠ b⁻¹ := by
  symm; apply inv_unique
  calc (a ⊠ b) ⊠ (a⁻¹ ⊠ b⁻¹)
      = (a ⊠ a⁻¹) ⊠ (b ⊠ b⁻¹) := by
          rw [KField.mul_assoc, ← KField.mul_assoc b, KField.mul_comm b a⁻¹,
              KField.mul_assoc a⁻¹, ← KField.mul_assoc]
    _ = 𝟏 ⊠ 𝟏 := by rw [KField.mul_inv_cancel a ha, KField.mul_inv_cancel b hb]
    _ = 𝟏 := mul_one 𝟏

theorem inv_inv {a : K} (ha : a ≠ 𝟎) : (a⁻¹)⁻¹ = a := by
  symm; apply inv_unique
  exact inv_mul_cancel ha

/-! ### Multiplicative Group `KUnit K` and Integer Powers -/

structure KUnit (K : Type u) [KField K] where
  val : K
  ne_zero : val ≠ 𝟎

namespace KUnit

theorem ext {x y : KUnit K} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp at h; subst h; rfl

def one : KUnit K := ⟨𝟏, KField.zero_ne_one.symm⟩
def mul (x y : KUnit K) : KUnit K := ⟨x.val ⊠ y.val, mul_ne_zero x.ne_zero y.ne_zero⟩
def inv (x : KUnit K) : KUnit K := ⟨x.val⁻¹, inv_ne_zero x.ne_zero⟩

theorem mul_assoc (x y z : KUnit K) : mul (mul x y) z = mul x (mul y z) :=
  ext (KField.mul_assoc x.val y.val z.val)

theorem mul_comm (x y : KUnit K) : mul x y = mul y x :=
  ext (KField.mul_comm x.val y.val)

theorem one_mul (x : KUnit K) : mul one x = x :=
  ext (KField.one_mul x.val)

theorem mul_one (x : KUnit K) : mul x one = x :=
  ext (SimpleEvolution4D.mul_one x.val)

theorem mul_inv (x : KUnit K) : mul x (inv x) = one :=
  ext (KField.mul_inv_cancel x.val x.ne_zero)

theorem inv_mul (x : KUnit K) : mul (inv x) x = one :=
  ext (inv_mul_cancel x.ne_zero)

theorem inv_one : inv (one : KUnit K) = one :=
  ext one_inv

theorem inv_inv (x : KUnit K) : inv (inv x) = x :=
  ext (SimpleEvolution4D.inv_inv x.ne_zero)

theorem inv_mul_distrib (x y : KUnit K) : inv (mul x y) = mul (inv x) (inv y) :=
  ext (SimpleEvolution4D.mul_inv x.val y.val x.ne_zero y.ne_zero)

def npow (x : KUnit K) : Nat → KUnit K
  | 0 => one
  | n + 1 => mul (npow x n) x

theorem npow_zero (x : KUnit K) : npow x 0 = one := rfl
theorem npow_succ (x : KUnit K) (n : Nat) : npow x (n + 1) = mul (npow x n) x := rfl

theorem npow_one (x : KUnit K) : npow x 1 = x := one_mul x

theorem npow_add (x : KUnit K) (a b : Nat) : npow x (a + b) = mul (npow x a) (npow x b) := by
  induction b with
  | zero => rw [Nat.add_zero, npow_zero, mul_one]
  | succ b ih => rw [Nat.add_succ, npow_succ, ih, npow_succ, mul_assoc]

theorem npow_one_base (n : Nat) : npow (one : KUnit K) n = one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [npow_succ, ih, one_mul]

theorem npow_mul_base (x y : KUnit K) (n : Nat) : npow (mul x y) n = mul (npow x n) (npow y n) := by
  induction n with
  | zero => rw [npow_zero, npow_zero, npow_zero, one_mul]
  | succ n ih =>
    rw [npow_succ, ih, npow_succ, npow_succ]
    rw [mul_assoc, ← mul_assoc (npow y n), mul_comm (npow y n) x, mul_assoc x, ← mul_assoc]

theorem npow_inv (x : KUnit K) (n : Nat) : npow (inv x) n = inv (npow x n) := by
  induction n with
  | zero => rw [npow_zero, npow_zero, inv_one]
  | succ n ih => rw [npow_succ, ih, npow_succ, inv_mul_distrib]

theorem npow_mul (x : KUnit K) (a b : Nat) : npow x (a * b) = npow (npow x a) b := by
  induction b with
  | zero => rw [Nat.mul_zero, npow_zero, npow_zero]
  | succ b ih => rw [Nat.mul_succ, npow_add, ih, npow_succ]

def zpow (x : KUnit K) : Int → KUnit K
  | Int.ofNat n => npow x n
  | Int.negSucc n => inv (npow x (n + 1))

theorem zpow_zero (x : KUnit K) : zpow x 0 = one := rfl
theorem zpow_one (x : KUnit K) : zpow x 1 = x := npow_one x
theorem zpow_neg_one (x : KUnit K) : zpow x (-1) = inv x := by
  show inv (npow x 1) = inv x
  rw [npow_one]

theorem zpow_ofNat (x : KUnit K) (n : Nat) : zpow x (Int.ofNat n) = npow x n := rfl

theorem zpow_neg (x : KUnit K) (a : Int) : zpow x (-a) = inv (zpow x a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact inv_one.symm
    | succ k => rfl
  | negSucc k =>
    show npow x (k + 1) = inv (inv (npow x (k + 1)))
    exact (inv_inv _).symm

theorem zpow_one_base (a : Int) : zpow (one : KUnit K) a = one := by
  cases a with
  | ofNat n => exact npow_one_base n
  | negSucc n => show inv (npow one (n + 1)) = one; rw [npow_one_base, inv_one]

theorem zpow_mul_base (x y : KUnit K) (a : Int) : zpow (mul x y) a = mul (zpow x a) (zpow y a) := by
  cases a with
  | ofNat n => exact npow_mul_base x y n
  | negSucc n =>
    show inv (npow (mul x y) (n + 1)) = mul (inv (npow x (n + 1))) (inv (npow y (n + 1)))
    rw [npow_mul_base, inv_mul_distrib]

theorem zpow_inv_base (x : KUnit K) (a : Int) : zpow (inv x) a = inv (zpow x a) := by
  cases a with
  | ofNat n => exact npow_inv x n
  | negSucc n =>
    show inv (npow (inv x) (n + 1)) = inv (inv (npow x (n + 1)))
    rw [npow_inv]

private theorem mul_npow_inv_npow (x : KUnit K) (a b : Nat) :
    mul (npow x a) (inv (npow x b)) = zpow x ((a : Int) - (b : Int)) := by
  by_cases h : b ≤ a
  · have hsub : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
    rw [hsub, show ((a - b : Nat) : Int) = Int.ofNat (a - b) from rfl, zpow_ofNat]
    have ha : a = (a - b) + b := by omega
    calc mul (npow x a) (inv (npow x b))
        = mul (npow x ((a - b) + b)) (inv (npow x b)) := by rw [← ha]
      _ = mul (mul (npow x (a - b)) (npow x b)) (inv (npow x b)) := by rw [npow_add]
      _ = npow x (a - b) := by rw [mul_assoc, mul_inv, mul_one]
  · have hlt : a < b := by omega
    have hsub : (a : Int) - (b : Int) = Int.negSucc (b - a - 1) := by
      have : Int.negSucc (b - a - 1) = -((b - a : Nat) : Int) := by
        rw [Int.negSucc_eq]; omega
      omega
    rw [hsub]
    show mul (npow x a) (inv (npow x b)) = inv (npow x (b - a - 1 + 1))
    have hb : b = a + (b - a - 1 + 1) := by omega
    calc mul (npow x a) (inv (npow x b))
        = mul (npow x a) (inv (npow x (a + (b - a - 1 + 1)))) := by rw [← hb]
      _ = mul (npow x a) (mul (inv (npow x a)) (inv (npow x (b - a - 1 + 1)))) := by
          rw [npow_add, inv_mul_distrib]
      _ = inv (npow x (b - a - 1 + 1)) := by rw [← mul_assoc, mul_inv, one_mul]

theorem zpow_add (x : KUnit K) (a b : Int) : zpow x (a + b) = mul (zpow x a) (zpow x b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show npow x (m + n) = mul (npow x m) (npow x n)
      exact npow_add x m n
    | negSucc n =>
      have heq : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq, ← mul_npow_inv_npow]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq, ← mul_npow_inv_npow, mul_comm]
      rfl
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [heq]
      show inv (npow x (m + n + 1 + 1)) = mul (inv (npow x (m + 1))) (inv (npow x (n + 1)))
      have hmn : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hmn, npow_add, inv_mul_distrib]

theorem zpow_mul (x : KUnit K) (a b : Int) : zpow x (a * b) = zpow (zpow x a) b := by
  cases b with
  | ofNat n =>
    induction n with
    | zero =>
      have h0 : a * (0 : Int) = 0 := Int.mul_zero a
      rw [show Int.ofNat 0 = (0 : Int) from rfl, h0, zpow_zero, zpow_zero]
    | succ k ih =>
      have h1 : a * Int.ofNat (k + 1) = a * Int.ofNat k + a := by
        rw [show Int.ofNat (k + 1) = Int.ofNat k + 1 from rfl, Int.mul_add, Int.mul_one]
      rw [h1, zpow_add, ih]
      rfl
  | negSucc n =>
    have h1 : a * Int.negSucc n = -(a * Int.ofNat (n + 1)) := by
      have hns : Int.negSucc n = -(Int.ofNat (n + 1)) := by
        rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
      rw [hns, Int.mul_neg]
    rw [h1, zpow_neg]
    have ih_pos : zpow x (a * Int.ofNat (n + 1)) = npow (zpow x a) (n + 1) := by
      clear h1
      induction (n + 1) with
      | zero => rw [show Int.ofNat 0 = (0 : Int) from rfl, Int.mul_zero, zpow_zero, npow_zero]
      | succ k ih =>
        have hk : a * Int.ofNat (k + 1) = a * Int.ofNat k + a := by
          rw [show Int.ofNat (k + 1) = Int.ofNat k + 1 from rfl, Int.mul_add, Int.mul_one]
        rw [hk, zpow_add, ih, npow_succ]
    rw [ih_pos]
    rfl

end KUnit

/-! ### Finite Field `F2` Instance -/

inductive F2 : Type where
  | z : F2
  | o : F2
  deriving DecidableEq

instance : KField F2 where
  zero := F2.z
  one := F2.o
  add a b := match a, b with | F2.z, x => x | x, F2.z => x | F2.o, F2.o => F2.z
  neg a := a
  mul a b := match a, b with | F2.o, F2.o => F2.o | _, _ => F2.z
  inv a := a
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_left_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_ne_one := by intro h; cases h
  mul_inv_cancel := by intro a ha; cases a; exact absurd rfl ha; rfl

end FieldLemmas

/-! ## Part 2: Finite Sums, Evolution Algebras, and Simplicity Characterization -/

section EvolutionBasics
variable {K : Type u} [KField K]

def finSum : {n : Nat} → (Fin n → K) → K
  | 0, _ => 𝟎
  | _ + 1, f => finSum (fun i => f i.castSucc) ⊞ f (Fin.last _)

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (𝟎 : K)) = 𝟎 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold finSum; rw [ih, add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i ⊞ g i) = finSum f ⊞ finSum g := by
  induction n with
  | zero => exact (add_zero (𝟎 : K)).symm
  | succ n ih =>
    unfold finSum
    rw [ih]
    calc (finSum (fun i => f i.castSucc) ⊞ finSum (fun i => g i.castSucc)) ⊞ (f (Fin.last n) ⊞ g (Fin.last n))
        = (finSum (fun i => f i.castSucc) ⊞ f (Fin.last n)) ⊞
          (finSum (fun i => g i.castSucc) ⊞ g (Fin.last n)) := by
            rw [KField.add_assoc, ← KField.add_assoc (finSum (fun i => g i.castSucc)),
                KField.add_comm (finSum (fun i => g i.castSucc)) (f (Fin.last n)),
                KField.add_assoc (f (Fin.last n)), ← KField.add_assoc]

theorem finSum_smul {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => c ⊠ f i) = c ⊠ finSum f := by
  induction n with
  | zero => exact (mul_zero c).symm
  | succ n ih =>
    unfold finSum
    rw [ih, KField.left_distrib]

theorem finSum_smul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => f i ⊠ c) = finSum f ⊠ c := by
  have h : (fun i => f i ⊠ c) = (fun i => c ⊠ f i) := funext (fun i => KField.mul_comm _ _)
  rw [h, finSum_smul, KField.mul_comm]

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have heq : f = g := funext h
  rw [heq]

theorem finSum_eq_single {n : Nat} (f : Fin n → K) (k : Fin n)
    (h0 : ∀ i : Fin n, i ≠ k → f i = 𝟎) : finSum f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    unfold finSum
    by_cases hk : k = Fin.last n
    · subst hk
      have hrest : finSum (fun i : Fin n => f i.castSucc) = 𝟎 := by
        rw [finSum_congr (fun i => h0 i.castSucc (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)))]
        exact finSum_zero
      rw [hrest, KField.zero_add]
    · have hlast : f (Fin.last n) = 𝟎 := h0 (Fin.last n) (Ne.symm hk)
      rw [hlast, add_zero]
      have hklt : k.val < n := by
        have hlt := k.isLt
        have hne : k.val ≠ n := fun hv => hk (Fin.ext hv)
        omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hk'eq : k'.castSucc = k := Fin.ext rfl
      rw [← hk'eq]
      exact ih (fun i => f i.castSucc) k' (fun i hi => h0 i.castSucc (fun heq => hi (Fin.castSucc_inj.mp (heq.trans hk'eq.symm))))

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    show (𝟎 : K) = finSum (fun _ : Fin n => (𝟎 : K))
    exact finSum_zero.symm
  | succ m ih =>
    show finSum (fun i : Fin m => finSum (fun j => f i.castSucc j)) ⊞ finSum (fun j => f (Fin.last m) j) =
         finSum (fun j => finSum (fun i : Fin m => f i.castSucc j) ⊞ f (Fin.last m) j)
    rw [ih, ← finSum_add]

abbrev Vec (K : Type u) (n : Nat) := Fin n → K
abbrev Mat (K : Type u) (n : Nat) := Fin n → Fin n → K

def vecZero {n : Nat} : Vec K n := fun _ => 𝟎
def vecAdd {n : Nat} (x y : Vec K n) : Vec K n := fun j => x j ⊞ y j
def vecSmul {n : Nat} (c : K) (x : Vec K n) : Vec K n := fun j => c ⊠ x j
def basisVec {n : Nat} (i : Fin n) : Vec K n := fun j => if j = i then 𝟏 else 𝟎

/-- Evolution algebra multiplication with structure matrix `M` (`e_i * e_i = ∑_j M j i • e_j`). -/
def evoMul {n : Nat} (M : Mat K n) (x y : Vec K n) : Vec K n :=
  fun j => finSum (fun i => (x i ⊠ y i) ⊠ M j i)

theorem evoMul_comm {n : Nat} (M : Mat K n) (x y : Vec K n) :
    evoMul M x y = evoMul M y x := by
  funext j; apply finSum_congr; intro i; rw [KField.mul_comm (x i) (y i)]

theorem evoMul_basis_self {n : Nat} (M : Mat K n) (i : Fin n) :
    evoMul M (basisVec i) (basisVec i) = fun j => M j i := by
  funext j
  unfold evoMul
  rw [finSum_eq_single _ i]
  · simp [basisVec, mul_one, KField.one_mul]
  · intro k hk; simp [basisVec, hk, zero_mul]

theorem evoMul_basis_ne {n : Nat} (M : Mat K n) {i k : Fin n} (hik : i ≠ k) :
    evoMul M (basisVec i) (basisVec k) = vecZero := by
  funext j
  unfold evoMul vecZero
  have h0 : ∀ r : Fin n, (basisVec i r ⊠ basisVec k r) ⊠ M j r = 𝟎 := by
    intro r
    by_cases hri : r = i
    · subst hri; simp [basisVec, hik, mul_zero, zero_mul]
    · simp [basisVec, hri, zero_mul]
  rw [finSum_congr h0]
  exact finSum_zero

theorem evoMul_with_basis {n : Nat} (M : Mat K n) (x : Vec K n) (i : Fin n) :
    evoMul M x (basisVec i) = vecSmul (x i) (fun j => M j i) := by
  funext j
  unfold evoMul vecSmul
  rw [finSum_eq_single _ i]
  · simp [basisVec, mul_one]
  · intro k hk; simp [basisVec, hk, mul_zero, zero_mul]

/-- An ideal of the evolution algebra `(K^n, M)`. -/
structure IsIdeal {n : Nat} (M : Mat K n) (I : Vec K n → Prop) : Prop where
  zero_mem : I vecZero
  add_mem : ∀ {x y}, I x → I y → I (vecAdd x y)
  smul_mem : ∀ (c : K) {x}, I x → I (vecSmul c x)
  mul_mem : ∀ {x}, I x → ∀ y, I (evoMul M x y)

/-- Simplicity of an evolution algebra: nonzero square and no proper nonzero ideals. -/
def IsSimple {n : Nat} (M : Mat K n) : Prop :=
  (∃ x y : Vec K n, evoMul M x y ≠ vecZero) ∧
  (∀ I : Vec K n → Prop, IsIdeal M I → (∀ x, I x → x = vecZero) ∨ (∀ x, I x))

/-- Perfection (`A^2 = A`): the columns `{e_i^2}` span `K^n`. -/
def IsPerfect {n : Nat} (M : Mat K n) : Prop :=
  ∀ y : Vec K n, ∃ c : Vec K n, ∀ j, y j = finSum (fun i => c i ⊠ M j i)

/-- Support digraph `Γ(M)`: arrow `i → j` iff `M j i ≠ 0`. -/
def supportGraph {n : Nat} (M : Mat K n) : Fin n → Fin n → Prop :=
  fun i j => M j i ≠ 𝟎

/-- Directed reachability in a digraph `G`. -/
inductive Reachable {n : Nat} (G : Fin n → Fin n → Prop) : Fin n → Fin n → Prop where
  | refl (i : Fin n) : Reachable G i i
  | step {i j k : Fin n} : Reachable G i j → G j k → Reachable G i k

def IsStronglyConnected {n : Nat} (G : Fin n → Fin n → Prop) : Prop :=
  ∀ i j : Fin n, Reachable G i j

theorem ideal_span_mem {n : Nat} {M : Mat K n} {I : Vec K n → Prop} (hI : IsIdeal M I)
    (v : Fin n → Vec K n) (hv : ∀ i, I (v i)) (c : Vec K n) :
    I (fun j => finSum (fun i => c i ⊠ v i j)) := by
  suffices ∀ (k : Nat) (hk : k ≤ n) (g : Fin k → Vec K n),
      (∀ i, I (g i)) → ∀ (d : Fin k → K), I (fun j => finSum (fun i => d i ⊠ g i j)) by
    exact this n (Nat.le_refl n) v hv c
  intro k
  induction k with
  | zero =>
    intro _ _ _ _
    exact hI.zero_mem
  | succ k ih =>
    intro hk g hg d
    have h1 := ih (Nat.le_of_succ_le hk) (fun i => g i.castSucc) (fun i => hg i.castSucc) (fun i => d i.castSucc)
    have h2 := hI.smul_mem (d (Fin.last k)) (hg (Fin.last k))
    exact hI.add_mem h1 h2

/-- Theorem 1 (Simplicity Criterion): over any field `K` and any dimension `n ≥ 1`,
    an evolution algebra is simple if and only if it is perfect and its support graph
    is strongly connected. -/
theorem simple_iff_perfect_and_stronglyConnected {n : Nat} (hn : 0 < n) (M : Mat K n) :
    IsSimple M ↔ IsPerfect M ∧ IsStronglyConnected (supportGraph M) := by
  constructor
  · rintro ⟨⟨x0, y0, hmul0⟩, hsim⟩
    constructor
    · -- A^2 is a nonzero ideal, hence A^2 = A (IsPerfect M)
      let I2 : Vec K n → Prop := fun y => ∃ c : Vec K n, ∀ j, y j = finSum (fun i => c i ⊠ M j i)
      have hI2 : IsIdeal M I2 := {
        zero_mem := ⟨vecZero, fun j => by
          unfold vecZero
          rw [finSum_congr (fun i => zero_mul (M j i)), finSum_zero]⟩
        add_mem := fun ⟨c1, hc1⟩ ⟨c2, hc2⟩ => ⟨vecAdd c1 c2, fun j => by
          unfold vecAdd; rw [hc1 j, hc2 j, ← finSum_add]
          exact finSum_congr (fun i => (right_distrib (c1 i) (c2 i) (M j i)).symm)⟩
        smul_mem := fun a {x} hx => by
          rcases hx with ⟨c, hc⟩
          exact ⟨vecSmul a c, fun j => by
            unfold vecSmul; rw [hc j, ← finSum_smul]
            exact finSum_congr (fun i => (KField.mul_assoc a (c i) (M j i)).symm)⟩
        mul_mem := fun {x} _ y => ⟨fun i => x i ⊠ y i, fun _ => rfl⟩
      }
      rcases hsim I2 hI2 with hzero | hall
      · exfalso
        have hmem : I2 (evoMul M x0 y0) := ⟨fun i => x0 i ⊠ y0 i, fun _ => rfl⟩
        exact hmul0 (hzero _ hmem)
      · exact hall
    · -- For each i, span {e_j : Reachable i j} is a nonzero ideal, hence = A
      intro i j
      let Ri : Vec K n → Prop := fun x => ∀ k, ¬ Reachable (supportGraph M) i k → x k = 𝟎
      have hRi : IsIdeal M Ri := {
        zero_mem := fun _ _ => rfl
        add_mem := fun hx hy k hk => by unfold vecAdd; rw [hx k hk, hy k hk, add_zero]
        smul_mem := fun a {_} hx k hk => by unfold vecSmul; rw [hx k hk, mul_zero]
        mul_mem := fun {x} hx y l hl => by
          unfold evoMul
          rw [finSum_congr (fun k => by
            by_cases hreach : Reachable (supportGraph M) i k
            · by_cases hM : M l k = 𝟎
              · rw [hM, mul_zero]
              · exact absurd (Reachable.step hreach hM) hl
            · rw [hx k hreach, zero_mul, zero_mul])]
          exact finSum_zero
      }
      have hei : Ri (basisVec i) := fun k hk => by
        unfold basisVec
        by_cases hki : k = i
        · subst hki; exact absurd (Reachable.refl k) hk
        · simp [hki]
      have hei_ne : basisVec (K := K) i ≠ vecZero := by
        intro h
        have h1 := congrFun h i
        simp [basisVec, vecZero] at h1
        exact KField.zero_ne_one h1.symm
      rcases hsim Ri hRi with hzero | hall
      · exact absurd (hzero _ hei) hei_ne
      · by_cases hreach : Reachable (supportGraph M) i j
        · exact hreach
        · exfalso
          have h1 := hall (basisVec j) j hreach
          simp [basisVec] at h1
          exact KField.zero_ne_one h1.symm
  · rintro ⟨hperf, hsc⟩
    constructor
    · -- A^2 = A ≠ 0 since n > 0
      let i0 : Fin n := ⟨0, hn⟩
      rcases hperf (basisVec i0) with ⟨c, hc⟩
      have hex : ∃ k : Fin n, M i0 k ≠ 𝟎 := by
        by_cases hall0 : ∀ k : Fin n, M i0 k = 𝟎
        · exfalso
          have h1 := hc i0
          simp [basisVec] at h1
          rw [finSum_congr (fun k => by rw [hall0 k, mul_zero]), finSum_zero] at h1
          exact KField.zero_ne_one h1.symm
        · -- classical witness
          exact Classical.byContradiction (fun h => hall0 (fun k =>
            Classical.byContradiction (fun hk => h ⟨k, hk⟩)))
      rcases hex with ⟨k, hk⟩
      refine ⟨basisVec k, basisVec k, fun h => ?_⟩
      rw [evoMul_basis_self] at h
      exact hk (congrFun h i0)
    · -- Every nonzero ideal contains all e_k^2, hence all of A
      intro I hI
      by_cases hzero : ∀ x, I x → x = vecZero
      · exact Or.inl hzero
      · right
        have hex : ∃ x, I x ∧ x ≠ vecZero :=
          Classical.byContradiction (fun h => hzero (fun x hx =>
            Classical.byContradiction (fun hne => h ⟨x, hx, hne⟩)))
        rcases hex with ⟨x, hxI, hxne⟩
        have hex_i : ∃ i : Fin n, x i ≠ 𝟎 :=
          Classical.byContradiction (fun h => hxne (funext fun i =>
            Classical.byContradiction (fun hne => h ⟨i, hne⟩)))
        rcases hex_i with ⟨i, hxi⟩
        have hsq_mem : ∀ k : Fin n, I (fun j => M j k) := by
          have hi_mem : I (fun j => M j i) := by
            have h1 := hI.mul_mem hxI (basisVec i)
            rw [evoMul_with_basis] at h1
            have h2 := hI.smul_mem (x i)⁻¹ h1
            have heq : vecSmul (x i)⁻¹ (vecSmul (x i) (fun j => M j i)) = fun j => M j i := by
              funext j; unfold vecSmul
              rw [← KField.mul_assoc, inv_mul_cancel hxi, KField.one_mul]
            rw [heq] at h2
            exact h2
          intro k
          have hreach := hsc i k
          induction hreach with
          | refl => exact hi_mem
          | @step u v _ hstep ih =>
            have h1 := hI.mul_mem ih (basisVec v)
            rw [evoMul_with_basis] at h1
            have h2 := hI.smul_mem (M v u)⁻¹ h1
            have heq : vecSmul (M v u)⁻¹ (vecSmul (M v u) (fun j => M j v)) = fun j => M j v := by
              funext j; unfold vecSmul
              rw [← KField.mul_assoc, inv_mul_cancel hstep, KField.one_mul]
            rw [heq] at h2
            exact h2
        intro y
        rcases hperf y with ⟨c, hc⟩
        have heq : y = fun j => finSum (fun k => c k ⊠ M j k) := funext hc
        rw [heq]
        exact ideal_span_mem hI (fun k j => M j k) hsq_mem c

/-! ## Part 3: Natural Basis Rigidity for Perfect Evolution Algebras -/

/-- A bijection on `Fin n`. -/
structure FinEquiv (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

/-- An isomorphism between two `n`-dimensional evolution `K`-algebras. -/
structure EvoIso {n : Nat} (M M' : Mat K n) where
  toFun : Vec K n → Vec K n
  invFun : Vec K n → Vec K n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_add : ∀ x y, toFun (vecAdd x y) = vecAdd (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (vecSmul c x) = vecSmul c (toFun x)
  map_mul : ∀ x y, toFun (evoMul M x y) = evoMul M' (toFun x) (toFun y)

theorem evoIso_map_zero {n : Nat} {M M' : Mat K n} (φ : EvoIso M M') :
    φ.toFun vecZero = vecZero := by
  have h := φ.map_smul 𝟎 vecZero
  have hz : vecSmul (𝟎 : K) (vecZero (n := n)) = vecZero := by
    funext j; exact zero_mul 𝟎
  rw [hz] at h
  rw [h]
  funext j; exact zero_mul _

theorem evoIso_map_linComb {n : Nat} {M M' : Mat K n} (φ : EvoIso M M')
    (c : Vec K n) (v : Fin n → Vec K n) :
    φ.toFun (fun j => finSum (fun i => c i ⊠ v i j)) =
    fun j => finSum (fun i => c i ⊠ φ.toFun (v i) j) := by
  suffices ∀ (k : Nat) (g : Fin k → Vec K n) (d : Fin k → K),
      φ.toFun (fun j => finSum (fun i => d i ⊠ g i j)) =
      fun j => finSum (fun i => d i ⊠ φ.toFun (g i) j) by
    exact this n v c
  intro k
  induction k with
  | zero =>
    intro _ _
    exact evoIso_map_zero φ
  | succ k ih =>
    intro g d
    have h1 : (fun j => finSum (fun i : Fin (k + 1) => d i ⊠ g i j)) =
              vecAdd (fun j => finSum (fun i : Fin k => d i.castSucc ⊠ g i.castSucc j))
                     (vecSmul (d (Fin.last k)) (g (Fin.last k))) := rfl
    rw [h1, φ.map_add, φ.map_smul, ih]
    rfl

theorem vec_eq_linComb_basis {n : Nat} (x : Vec K n) :
    x = fun j => finSum (fun i => x i ⊠ basisVec i j) := by
  funext j
  rw [finSum_eq_single _ j]
  · simp [basisVec, mul_one]
  · intro i hi; simp [basisVec, Ne.symm hi, mul_zero]

/-- Deleting index `p : Fin (n + 1)` from `Fin (n + 1)` gives `Fin n → Fin (n + 1)`. -/
def skipIdx {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < p.val then ⟨i.val, Nat.lt_trans h p.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem skipIdx_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : skipIdx p i ≠ p := by
  unfold skipIdx
  by_cases h : i.val < p.val
  · simp only [dite_eq_left, h]; intro heq; have := congrArg Fin.val heq; simp at this; omega
  · simp only [h, dite_false]; intro heq; have := congrArg Fin.val heq; simp at this; omega

theorem skipIdx_inj {n : Nat} (p : Fin (n + 1)) {i j : Fin n}
    (h : skipIdx p i = skipIdx p j) : i = j := by
  unfold skipIdx at h
  by_cases hi : i.val < p.val <;> by_cases hj : j.val < p.val
  · simp only [dite_eq_left, hi, hj] at h
    have hv := congrArg Fin.val h; simp at hv; exact Fin.ext hv
  · simp only [dite_eq_left, hi, hj, dite_false] at h
    have hv := congrArg Fin.val h; simp at hv; omega
  · simp only [dite_eq_left, hi, hj, dite_false] at h
    have hv := congrArg Fin.val h; simp at hv; omega
  · simp only [hi, hj, dite_false] at h
    have hv := congrArg Fin.val h; simp at hv; exact Fin.ext (by omega)

theorem exists_skipIdx_of_ne {n : Nat} (p q : Fin (n + 1)) (h : q ≠ p) :
    ∃ i : Fin n, skipIdx p i = q := by
  have hval : q.val ≠ p.val := fun hv => h (Fin.ext hv)
  by_cases hlt : q.val < p.val
  · refine ⟨⟨q.val, by omega⟩, ?_⟩
    unfold skipIdx; simp [hlt]
  · refine ⟨⟨q.val - 1, by omega⟩, ?_⟩
    unfold skipIdx
    have hge : ¬ (q.val - 1 < p.val) := by omega
    simp only [hge, dite_false]
    exact Fin.ext (by simp; omega)

theorem finSum_split_idx {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → K) :
    finSum f = f p ⊞ finSum (fun i : Fin n => f (skipIdx p i)) := by
  induction n with
  | zero =>
    have hp : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hp
    show (𝟎 ⊞ f ⟨0, Nat.zero_lt_one⟩) = f ⟨0, Nat.zero_lt_one⟩ ⊞ 𝟎
    rw [KField.zero_add, add_zero]
  | succ n ih =>
    by_cases hp : p = Fin.last (n + 1)
    · subst hp
      show finSum (fun i : Fin (n + 1) => f i.castSucc) ⊞ f (Fin.last (n + 1)) =
           f (Fin.last (n + 1)) ⊞ finSum (fun i : Fin (n + 1) => f (skipIdx (Fin.last (n + 1)) i))
      rw [KField.add_comm]
      congr 1
      apply finSum_congr; intro i
      unfold skipIdx; simp [Fin.last, i.isLt]; rfl
    · have hplt : p.val < n + 1 := by
        have h1 := p.isLt
        have h2 : p.val ≠ n + 1 := fun hv => hp (Fin.ext hv)
        omega
      let p' : Fin (n + 1) := ⟨p.val, hplt⟩
      have hcast : p'.castSucc = p := Fin.ext rfl
      show finSum (fun i : Fin (n + 1) => f i.castSucc) ⊞ f (Fin.last (n + 1)) =
           f p ⊞ (finSum (fun i : Fin n => f (skipIdx p i.castSucc)) ⊞ f (skipIdx p (Fin.last n)))
      rw [ih p' (fun i => f i.castSucc)]
      have hfp : f p'.castSucc = f p := congrArg f hcast
      have hlast : skipIdx p (Fin.last n) = Fin.last (n + 1) := by
        unfold skipIdx
        have hnot : ¬ ((Fin.last n).val < p.val) := by simp [Fin.last]; omega
        simp only [hnot, dite_false]
        exact Fin.ext (by simp [Fin.last])
      have hskip : ∀ i : Fin n, (skipIdx p' i).castSucc = skipIdx p i.castSucc := by
        intro i; unfold skipIdx
        by_cases hi : i.val < p.val
        · simp [p', hi]
        · simp [p', hi]
      rw [hfp, hlast, finSum_congr (fun i => congrArg f (hskip i))]
      rw [KField.add_assoc]

/-- Steinitz dimension bound: fewer than `n` vectors cannot span `K^n`. -/
theorem no_span_fewer {m n : Nat} (hmn : m < n) (v : Fin m → Vec K n) :
    ¬ (∀ y : Vec K n, ∃ c : Fin m → K, ∀ j, y j = finSum (fun i => c i ⊠ v i j)) := by
  induction m generalizing n with
  | zero =>
    intro hspan
    let j0 : Fin n := ⟨0, hmn⟩
    rcases hspan (basisVec j0) with ⟨_, hc⟩
    have h1 := hc j0
    simp [basisVec, finSum] at h1
    exact KField.zero_ne_one h1.symm
  | succ m ih =>
    intro hspan
    cases n with
    | zero => omega
    | succ n =>
      by_cases hlast0 : ∀ q : Fin (n + 1), v (Fin.last m) q = 𝟎
      · apply ih (by omega : m < n + 1) (fun i => v i.castSucc)
        intro y
        rcases hspan y with ⟨c, hc⟩
        refine ⟨fun i => c i.castSucc, fun j => ?_⟩
        rw [hc j]
        show finSum (fun i : Fin m => c i.castSucc ⊠ v i.castSucc j) ⊞
             (c (Fin.last m) ⊠ v (Fin.last m) j) =
             finSum (fun i : Fin m => c i.castSucc ⊠ v i.castSucc j)
        rw [hlast0 j, mul_zero, add_zero]
      · have hex : ∃ p : Fin (n + 1), v (Fin.last m) p ≠ 𝟎 :=
          Classical.byContradiction (fun h => hlast0 (fun p =>
            Classical.byContradiction (fun hp => h ⟨p, hp⟩)))
        rcases hex with ⟨p, hp⟩
        let w : Fin m → Vec K n := fun i q =>
          v i.castSucc (skipIdx p q) ⊝ ((v i.castSucc p ⊠ (v (Fin.last m) p)⁻¹) ⊠ v (Fin.last m) (skipIdx p q))
        apply ih (by omega : m < n) w
        intro y
        let y' : Vec K (n + 1) := fun r =>
          if h : r = p then 𝟎
          else if hlt : r.val < p.val then y ⟨r.val, by omega⟩
          else y ⟨r.val - 1, by
            have := r.isLt
            have hnev : r.val ≠ p.val := fun hv => h (Fin.ext hv)
            omega⟩
        have hy'_p : y' p = 𝟎 := by simp [y']
        have hy'_skip : ∀ q : Fin n, y' (skipIdx p q) = y q := by
          intro q
          have hne := skipIdx_ne p q
          simp only [y', hne, dite_false]
          unfold skipIdx
          by_cases hq : q.val < p.val
          · simp [hq]
          · simp [hq]
            have hnot : ¬ (q.val + 1 < p.val) := by omega
            simp [hnot]
        rcases hspan y' with ⟨c, hc⟩
        have hcp : 𝟎 = finSum (fun i : Fin m => c i.castSucc ⊠ v i.castSucc p) ⊞
                       (c (Fin.last m) ⊠ v (Fin.last m) p) := by
          rw [← hy'_p]; exact hc p
        have hclast : c (Fin.last m) =
            ⊟(finSum (fun i : Fin m => c i.castSucc ⊠ v i.castSucc p) ⊠ (v (Fin.last m) p)⁻¹) := by
          have h1 : c (Fin.last m) ⊠ v (Fin.last m) p =
              ⊟(finSum (fun i : Fin m => c i.castSucc ⊠ v i.castSucc p)) :=
            neg_eq_of_add_eq_zero hcp.symm
          calc c (Fin.last m)
              = (c (Fin.last m) ⊠ v (Fin.last m) p) ⊠ (v (Fin.last m) p)⁻¹ := by
                  rw [KField.mul_assoc, KField.mul_inv_cancel _ hp, mul_one]
            _ = (⊟(finSum (fun i : Fin m => c i.castSucc ⊠ v i.castSucc p))) ⊠ (v (Fin.last m) p)⁻¹ := by
                  rw [h1]
            _ = ⊟(finSum (fun i : Fin m => c i.castSucc ⊠ v i.castSucc p) ⊠ (v (Fin.last m) p)⁻¹) :=
                  neg_mul _ _
        refine ⟨fun i => c i.castSucc, fun q => ?_⟩
        have hq := hc (skipIdx p q)
        rw [hy'_skip q] at hq
        rw [hq]
        show finSum (fun i : Fin m => c i.castSucc ⊠ v i.castSucc (skipIdx p q)) ⊞
             (c (Fin.last m) ⊠ v (Fin.last m) (skipIdx p q)) =
             finSum (fun i : Fin m => c i.castSucc ⊠ w i q)
        rw [hclast, neg_mul]
        have hsum2 : (finSum (fun i : Fin m => c i.castSucc ⊠ v i.castSucc p) ⊠ (v (Fin.last m) p)⁻¹) ⊠
                      v (Fin.last m) (skipIdx p q) =
                     finSum (fun i : Fin m => c i.castSucc ⊠
                       ((v i.castSucc p ⊠ (v (Fin.last m) p)⁻¹) ⊠ v (Fin.last m) (skipIdx p q))) := by
          rw [← finSum_smul_right, ← finSum_smul_right]
          apply finSum_congr; intro i
          rw [KField.mul_assoc, KField.mul_assoc, ← KField.mul_assoc (v i.castSucc p)]
        rw [hsum2]
        have hneg_sum : ∀ {k : Nat} (f : Fin k → K), ⊟(finSum f) = finSum (fun i => ⊟(f i)) := by
          intro k f
          induction k with
          | zero => exact neg_zero
          | succ k ihk =>
            show ⊟(finSum (fun i : Fin k => f i.castSucc) ⊞ f (Fin.last k)) =
                 finSum (fun i : Fin k => ⊟(f i.castSucc)) ⊞ ⊟(f (Fin.last k))
            rw [neg_add, ihk]
        rw [hneg_sum, ← finSum_add]
        apply finSum_congr; intro i
        unfold w ksub
        rw [KField.left_distrib, mul_neg]

/-- Columns of a perfect structure matrix are linearly independent. -/
theorem perfect_linIndep {n : Nat} {M : Mat K n} (hperf : IsPerfect M)
    (c : Vec K n) (hc : ∀ j, finSum (fun i => c i ⊠ M j i) = 𝟎) :
    c = vecZero := by
  funext k
  by_cases hck : c k = 𝟎
  · exact hck
  · exfalso
    cases n with
    | zero => exact Fin.elim0 k
    | succ n =>
      let v : Fin n → Vec K (n + 1) := fun i j => M j (skipIdx k i)
      apply no_span_fewer (Nat.lt_succ_self n) v
      intro y
      rcases hperf y with ⟨d, hd⟩
      have hMk : ∀ j, M j k =
          ⊟(finSum (fun i : Fin n => ((c k)⁻¹ ⊠ c (skipIdx k i)) ⊠ M j (skipIdx k i))) := by
        intro j
        have h1 := hc j
        rw [finSum_split_idx k] at h1
        have h2 : c k ⊠ M j k = ⊟(finSum (fun i : Fin n => c (skipIdx k i) ⊠ M j (skipIdx k i))) := by
          rw [KField.add_comm] at h1
          exact neg_eq_of_add_eq_zero h1
        calc M j k
            = (c k)⁻¹ ⊠ (c k ⊠ M j k) := by rw [← KField.mul_assoc, inv_mul_cancel hck, KField.one_mul]
          _ = (c k)⁻¹ ⊠ (⊟(finSum (fun i : Fin n => c (skipIdx k i) ⊠ M j (skipIdx k i)))) := by rw [h2]
          _ = ⊟((c k)⁻¹ ⊠ finSum (fun i : Fin n => c (skipIdx k i) ⊠ M j (skipIdx k i))) := mul_neg _ _
          _ = ⊟(finSum (fun i : Fin n => ((c k)⁻¹ ⊠ c (skipIdx k i)) ⊠ M j (skipIdx k i))) := by
                rw [← finSum_smul]
                congr 1; apply finSum_congr; intro i; rw [KField.mul_assoc]
      refine ⟨fun i => d (skipIdx k i) ⊝ (d k ⊠ ((c k)⁻¹ ⊠ c (skipIdx k i))), fun j => ?_⟩
      rw [hd j, finSum_split_idx k, hMk j, mul_neg]
      have hneg_sum : ∀ {r : Nat} (f : Fin r → K), ⊟(finSum f) = finSum (fun i => ⊟(f i)) := by
        intro r f
        induction r with
        | zero => exact neg_zero
        | succ r ihr =>
          show ⊟(finSum (fun i : Fin r => f i.castSucc) ⊞ f (Fin.last r)) =
               finSum (fun i : Fin r => ⊟(f i.castSucc)) ⊞ ⊟(f (Fin.last r))
          rw [neg_add, ihr]
      rw [← finSum_smul, hneg_sum, KField.add_comm, ← finSum_add]
      apply finSum_congr; intro i
      unfold v ksub
      rw [right_distrib, neg_mul]
      congr 2
      rw [KField.mul_assoc (d k)]

/-- Pigeonhole on `Fin n`: every injective function `Fin n → Fin n` is surjective. -/
theorem fin_surj_of_inj {n : Nat} (f : Fin n → Fin n) (hinj : ∀ i j, f i = f j → i = j) :
    ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  induction n with
  | zero => intro y; exact Fin.elim0 y
  | succ n ih =>
    intro y
    by_cases hy : y = f (Fin.last n)
    · exact ⟨Fin.last n, hy.symm⟩
    · -- restrict f to Fin n → Fin n avoiding f (Fin.last n)
      let p := f (Fin.last n)
      have hne : ∀ i : Fin n, f i.castSucc ≠ p := fun i h =>
        Nat.ne_of_lt i.isLt (congrArg Fin.val (hinj i.castSucc (Fin.last n) h))
      let g : Fin n → Fin n := fun i =>
        if hlt : (f i.castSucc).val < p.val then ⟨(f i.castSucc).val, by omega⟩
        else ⟨(f i.castSucc).val - 1, by
          have := (f i.castSucc).isLt
          have hnev : (f i.castSucc).val ≠ p.val := fun hv => hne i (Fin.ext hv)
          omega⟩
      have hskip_g : ∀ i : Fin n, skipIdx p (g i) = f i.castSucc := by
        intro i
        have hnev : (f i.castSucc).val ≠ p.val := fun hv => hne i (Fin.ext hv)
        unfold g skipIdx
        by_cases hlt : (f i.castSucc).val < p.val
        · simp [hlt]
        · simp [hlt]
          have hnot : ¬ ((f i.castSucc).val - 1 < p.val) := by omega
          simp only [hnot, dite_false]
          exact Fin.ext (by simp; omega)
      have hginj : ∀ i j : Fin n, g i = g j → i = j := by
        intro i j hij
        have h1 : f i.castSucc = f j.castSucc := by rw [← hskip_g i, ← hskip_g j, hij]
        exact Fin.castSucc_inj.mp (hinj i.castSucc j.castSucc h1)
      rcases exists_skipIdx_of_ne p y hy with ⟨y', hy'⟩
      rcases ih g hginj y' with ⟨x', hx'⟩
      refine ⟨x'.castSucc, ?_⟩
      rw [← hskip_g x', hx', hy']

/-- Theorem 2 (Natural Basis Rigidity): two perfect `n`-dimensional evolution `K`-algebras
    are isomorphic if and only if their structure matrices are related by a permutation
    `σ ∈ S_n` and diagonal scaling `d ∈ (K^\times)^n`:
      `M' (σ j) (σ i) = (d j)⁻¹ * (d i)^2 * M j i`. -/
theorem perfect_iso_iff_monomial {n : Nat} {M M' : Mat K n}
    (hperf' : IsPerfect M') :
    Nonempty (EvoIso M M') ↔
    ∃ (σ : FinEquiv n) (d : Fin n → KUnit K),
      ∀ i j : Fin n, M' (σ.toFun j) (σ.toFun i) = (d j).inv.val ⊠ ((d i).val ⊠ (d i).val) ⊠ M j i := by
  constructor
  · rintro ⟨φ⟩
    -- Matrix entries P k i = (φ (basisVec i)) k
    let P : Mat K n := fun k i => φ.toFun (basisVec i) k
    -- For i ≠ j, 0 = φ(e_i * e_j) = ∑_k P k i * P k j * (e_k')^2
    have hprod0 : ∀ i j : Fin n, i ≠ j → ∀ k : Fin n, P k i ⊠ P k j = 𝟎 := by
      intro i j hij
      have h0 : evoMul M' (φ.toFun (basisVec i)) (φ.toFun (basisVec j)) = vecZero := by
        rw [← φ.map_mul, evoMul_basis_ne M hij, evoIso_map_zero φ]
      have hc := perfect_linIndep hperf' (fun k => P k i ⊠ P k j) (fun l => congrFun h0 l)
      intro k
      exact congrFun hc k
    -- Every column i of P is nonzero (otherwise φ(e_i) = 0, contradicting injectivity)
    have hcol_ne : ∀ i : Fin n, ∃ k : Fin n, P k i ≠ 𝟎 := by
      intro i
      by_cases hall : ∀ k : Fin n, P k i = 𝟎
      · exfalso
        have h0 : φ.toFun (basisVec i) = vecZero := funext hall
        have h1 : basisVec (K := K) i = vecZero := by
          calc basisVec (K := K) i
              = φ.invFun (φ.toFun (basisVec i)) := (φ.left_inv _).symm
            _ = φ.invFun vecZero := by rw [h0]
            _ = φ.invFun (φ.toFun vecZero) := by rw [evoIso_map_zero φ]
            _ = vecZero := φ.left_inv _
        have h2 := congrFun h1 i
        simp [basisVec, vecZero] at h2
        exact KField.zero_ne_one h2.symm
      · exact Classical.byContradiction (fun h => hall (fun k =>
          Classical.byContradiction (fun hk => h ⟨k, hk⟩)))
    -- Pick σ(i) with P (σ i) i ≠ 0 via Classical.choose
    let σfun : Fin n → Fin n := fun i => Classical.choose (hcol_ne i)
    have hσ_ne : ∀ i : Fin n, P (σfun i) i ≠ 𝟎 := fun i => Classical.choose_spec (hcol_ne i)
    have hσ_inj : ∀ i j : Fin n, σfun i = σfun j → i = j := by
      intro i j hij
      by_cases hne : i = j
      · exact hne
      · exfalso
        have h0 := hprod0 i j hne (σfun i)
        rw [hij] at h0
        have h1 := hσ_ne i
        rw [hij] at h1
        exact mul_ne_zero h1 (hσ_ne j) h0
    have hσ_surj := fin_surj_of_inj σfun hσ_inj
    let σinv : Fin n → Fin n := fun k => Classical.choose (hσ_surj k)
    have hσ_right : ∀ k, σfun (σinv k) = k := fun k => Classical.choose_spec (hσ_surj k)
    have hσ_left : ∀ i, σinv (σfun i) = i := fun i => hσ_inj _ _ (hσ_right (σfun i))
    let σ : FinEquiv n := ⟨σfun, σinv, hσ_left, hσ_right⟩
    let d : Fin n → KUnit K := fun i => ⟨P (σfun i) i, hσ_ne i⟩
    -- P k i = 0 whenever k ≠ σ i
    have hP_zero : ∀ k i : Fin n, k ≠ σfun i → P k i = 𝟎 := by
      intro k i hki
      have hj_ne : σinv k ≠ i := fun h => hki (by rw [← h, hσ_right k])
      have h0 := hprod0 (σinv k) i hj_ne k
      have hne_j : P k (σinv k) ≠ 𝟎 := by
        have := hσ_ne (σinv k); rw [hσ_right k] at this; exact this
      rcases mul_eq_zero h0 with h | h
      · exact absurd h hne_j
      · exact h
    -- Hence φ(e_i) = d_i • e_{σ(i)}
    have hφ_basis : ∀ i : Fin n, φ.toFun (basisVec i) = vecSmul (d i).val (basisVec (σfun i)) := by
      intro i; funext k
      by_cases hk : k = σfun i
      · subst hk; simp [vecSmul, basisVec, d, P, mul_one]
      · have h0 : φ.toFun (basisVec i) k = 𝟎 := hP_zero k i hk
        rw [h0]; simp [vecSmul, basisVec, hk, mul_zero]
    refine ⟨σ, fun i => (d i).inv, fun i j => ?_⟩
    -- Compare φ(e_i^2) and φ(e_i)^2 at coordinate σ(j)
    have hsq := φ.map_mul (basisVec i) (basisVec i)
    rw [evoMul_basis_self] at hsq
    have hlhs : φ.toFun (fun r => M r i) (σfun j) = (d j).val ⊠ M j i := by
      have hvec : (fun r => M r i) = fun r => finSum (fun t => M t i ⊠ basisVec t r) :=
        vec_eq_linComb_basis (fun r => M r i)
      rw [hvec, evoIso_map_linComb]
      dsimp only
      rw [finSum_eq_single _ j]
      · rw [hφ_basis j]; simp [vecSmul, basisVec, KField.mul_comm, KField.one_mul]
      · intro t ht
        rw [hφ_basis t]
        have hne : σfun j ≠ σfun t := fun h => ht (hσ_inj j t h).symm
        simp [vecSmul, basisVec, hne, mul_zero]
    have hrhs : evoMul M' (φ.toFun (basisVec i)) (φ.toFun (basisVec i)) (σfun j) =
                ((d i).val ⊠ (d i).val) ⊠ M' (σfun j) (σfun i) := by
      rw [hφ_basis i]
      unfold evoMul
      rw [finSum_eq_single _ (σfun i)]
      · simp [vecSmul, basisVec, mul_one]
      · intro r hr
        simp [vecSmul, basisVec, hr, mul_zero, zero_mul]
    have heq := congrFun hsq (σfun j)
    rw [hlhs, hrhs] at heq
    -- heq : (d j).val ⊠ M j i = ((d i).val ⊠ (d i).val) ⊠ M' (σ j) (σ i)
    have hdi2 : (d i).val ⊠ (d i).val ≠ 𝟎 := mul_ne_zero (d i).ne_zero (d i).ne_zero
    have hinv_di : ((d i).val ⊠ (d i).val)⁻¹ = (d i).inv.val ⊠ (d i).inv.val :=
      mul_inv (d i).val (d i).val (d i).ne_zero (d i).ne_zero
    have hdj_inv_inv : (d j).inv.inv.val = (d j).val := inv_inv (d j).ne_zero
    calc M' (σ.toFun j) (σ.toFun i)
        = ((d i).val ⊠ (d i).val)⁻¹ ⊠ (((d i).val ⊠ (d i).val) ⊠ M' (σfun j) (σfun i)) := by
            rw [← KField.mul_assoc, inv_mul_cancel hdi2, KField.one_mul]
      _ = ((d i).inv.val ⊠ (d i).inv.val) ⊠ ((d j).val ⊠ M j i) := by rw [hinv_di, ← heq]
      _ = ((d j).inv.inv.val ⊠ ((d i).inv.val ⊠ (d i).inv.val)) ⊠ M j i := by
            rw [hdj_inv_inv, ← KField.mul_assoc, KField.mul_comm ((d i).inv.val ⊠ (d i).inv.val) (d j).val]
  · rintro ⟨σ, d, hM⟩
    -- Define φ(x)_k = (d (σ⁻¹ k))⁻¹ * x (σ⁻¹ k), inverse ψ(y)_i = d i * y (σ i)
    refine ⟨{
      toFun := fun x k => (d (σ.invFun k)).inv.val ⊠ x (σ.invFun k)
      invFun := fun y i => (d i).val ⊠ y (σ.toFun i)
      left_inv := fun x => by
        funext i; dsimp only
        rw [σ.left_inv i, ← KField.mul_assoc]
        show ((d i).val ⊠ (d i).val⁻¹) ⊠ x i = x i
        rw [KField.mul_inv_cancel _ (d i).ne_zero, KField.one_mul]
      right_inv := fun y => by
        funext k; dsimp only
        rw [σ.right_inv k, ← KField.mul_assoc]
        show ((d (σ.invFun k)).val⁻¹ ⊠ (d (σ.invFun k)).val) ⊠ y k = y k
        rw [inv_mul_cancel (d (σ.invFun k)).ne_zero, KField.one_mul]
      map_add := fun x y => by
        funext k; unfold vecAdd; exact KField.left_distrib _ _ _
      map_smul := fun c x => by
        funext k; unfold vecSmul
        rw [← KField.mul_assoc, KField.mul_comm (d (σ.invFun k)).inv.val c, KField.mul_assoc]
      map_mul := fun x y => by
        funext k
        unfold evoMul
        have hreindex : ∀ (g : Fin n → K), finSum (fun r => g r) = finSum (fun i => g (σ.toFun i)) := by
          intro g
          have h1 : ∀ r : Fin n, g r = finSum (fun i => if r = σ.toFun i then g r else 𝟎) := by
            intro r
            rw [finSum_eq_single _ (σ.invFun r)]
            · simp [σ.right_inv r]
            · intro i hi
              have hne : r ≠ σ.toFun i := fun heq => hi (by rw [heq, σ.left_inv i])
              simp [hne]
          rw [finSum_congr h1, finSum_swap]
          apply finSum_congr; intro i
          rw [finSum_eq_single _ (σ.toFun i)]
          · simp
          · intro r hr; simp [hr]
        rw [← finSum_smul]
        rw [hreindex (fun r => (((d (σ.invFun r)).inv.val ⊠ x (σ.invFun r)) ⊠
                                ((d (σ.invFun r)).inv.val ⊠ y (σ.invFun r))) ⊠ M' k r)]
        apply finSum_congr; intro i
        rw [σ.left_inv i]
        have hentry := hM i (σ.invFun k)
        rw [σ.right_inv k] at hentry
        rw [hentry]
        -- Goal: (d (σ⁻¹ k))⁻¹ * ((x i * y i) * M (σ⁻¹ k) i) =
        --       (((d i)⁻¹ * x i) * ((d i)⁻¹ * y i)) * (((d (σ⁻¹ k))⁻¹ * (d i * d i)) * M (σ⁻¹ k) i)
        have hcancel : ((d i).inv.val ⊠ (d i).inv.val) ⊠ ((d i).val ⊠ (d i).val) = 𝟏 := by
          have h1 : (d i).inv.val ⊠ (d i).val = 𝟏 := inv_mul_cancel (d i).ne_zero
          calc ((d i).inv.val ⊠ (d i).inv.val) ⊠ ((d i).val ⊠ (d i).val)
              = ((d i).inv.val ⊠ (d i).val) ⊠ ((d i).inv.val ⊠ (d i).val) := by
                  rw [KField.mul_assoc, ← KField.mul_assoc (d i).inv.val (d i).val,
                      KField.mul_comm (d i).inv.val (d i).val, KField.mul_assoc (d i).val,
                      ← KField.mul_assoc, KField.mul_comm (d i).inv.val (d i).val]
            _ = 𝟏 ⊠ 𝟏 := by rw [h1]
            _ = 𝟏 := mul_one 𝟏
        have hxy : ((d i).inv.val ⊠ x i) ⊠ ((d i).inv.val ⊠ y i) =
                   (x i ⊠ y i) ⊠ ((d i).inv.val ⊠ (d i).inv.val) := by
          rw [KField.mul_assoc, ← KField.mul_assoc (x i), KField.mul_comm (x i) (d i).inv.val,
              KField.mul_assoc (d i).inv.val, ← KField.mul_assoc, KField.mul_comm]
        rw [hxy]
        calc (d (σ.invFun k)).inv.val ⊠ ((x i ⊠ y i) ⊠ M (σ.invFun k) i)
            = ((x i ⊠ y i) ⊠ (d (σ.invFun k)).inv.val) ⊠ M (σ.invFun k) i := by
                rw [← KField.mul_assoc, KField.mul_comm (d (σ.invFun k)).inv.val (x i ⊠ y i)]
          _ = (((x i ⊠ y i) ⊠ 𝟏) ⊠ (d (σ.invFun k)).inv.val) ⊠ M (σ.invFun k) i := by rw [mul_one]
          _ = (((x i ⊠ y i) ⊠ (((d i).inv.val ⊠ (d i).inv.val) ⊠ ((d i).val ⊠ (d i).val))) ⊠
               (d (σ.invFun k)).inv.val) ⊠ M (σ.invFun k) i := by rw [hcancel]
          _ = ((x i ⊠ y i) ⊠ ((d i).inv.val ⊠ (d i).inv.val)) ⊠
              (((d (σ.invFun k)).inv.val ⊠ ((d i).val ⊠ (d i).val)) ⊠ M (σ.invFun k) i) := by
                rw [← KField.mul_assoc ((x i ⊠ y i) ⊠ ((d i).inv.val ⊠ (d i).inv.val))]
                congr 1
                rw [← KField.mul_assoc (x i ⊠ y i), KField.mul_assoc ((x i ⊠ y i) ⊠ ((d i).inv.val ⊠ (d i).inv.val)),
                    KField.mul_comm ((d i).val ⊠ (d i).val) (d (σ.invFun k)).inv.val]
    }⟩

/-! ## Part 4: 4×4 Determinant, Realizability Dichotomy, and Period Divisibility -/

/-- All 24 permutations of `Fin 4` paired with parity (`false` = even / `+1`, `true` = odd / `-1`). -/
def perms4 : List (Bool × (Fin 4 → Fin 4)) :=
  let mk (a b c d : Fin 4) : Fin 4 → Fin 4 := fun i =>
    match i.val with | 0 => a | 1 => b | 2 => c | _ => d
  [ (false, mk 0 1 2 3), (true,  mk 0 1 3 2), (true,  mk 0 2 1 3), (false, mk 0 2 3 1),
    (false, mk 0 3 1 2), (true,  mk 0 3 2 1), (true,  mk 1 0 2 3), (false, mk 1 0 3 2),
    (false, mk 1 2 0 3), (true,  mk 1 2 3 0), (true,  mk 1 3 0 2), (false, mk 1 3 2 0),
    (false, mk 2 0 1 3), (true,  mk 2 0 3 1), (true,  mk 2 1 0 3), (false, mk 2 1 3 0),
    (false, mk 2 3 0 1), (true,  mk 2 3 1 0), (true,  mk 3 0 1 2), (false, mk 3 0 2 1),
    (false, mk 3 1 0 2), (true,  mk 3 1 2 0), (true,  mk 3 2 0 1), (false, mk 3 2 1 0) ]

def prod4 (M : Mat K 4) (π : Fin 4 → Fin 4) : K :=
  M (π 0) 0 ⊠ M (π 1) 1 ⊠ M (π 2) 2 ⊠ M (π 3) 3

def signedTerm (sgn : Bool) (x : K) : K :=
  if sgn then ⊟x else x

def det4List (M : Mat K 4) : List (Bool × (Fin 4 → Fin 4)) → K
  | [] => 𝟎
  | (sgn, π) :: rest => signedTerm sgn (prod4 M π) ⊞ det4List M rest

/-- The 4×4 determinant over an arbitrary field `K` (24-term Leibniz formula). -/
def det4 (M : Mat K 4) : K := det4List M perms4

def updateEntry (M : Mat K 4) (v u : Fin 4) (val : K) : Mat K 4 :=
  fun j i => if j = v ∧ i = u then val else M j i

def prod4Skip (M : Mat K 4) (π : Fin 4 → Fin 4) (u : Fin 4) : K :=
  (if (0 : Fin 4) = u then 𝟏 else M (π 0) 0) ⊠
  (if (1 : Fin 4) = u then 𝟏 else M (π 1) 1) ⊠
  (if (2 : Fin 4) = u then 𝟏 else M (π 2) 2) ⊠
  (if (3 : Fin 4) = u then 𝟏 else M (π 3) 3)

def cofactor4List (M : Mat K 4) (v u : Fin 4) : List (Bool × (Fin 4 → Fin 4)) → K
  | [] => 𝟎
  | (sgn, π) :: rest =>
      (if π u = v then signedTerm sgn (prod4Skip M π u) else 𝟎) ⊞ cofactor4List M v u rest

def cofactor4 (M : Mat K 4) (v u : Fin 4) : K := cofactor4List M v u perms4

private theorem signedTerm_add (sgn : Bool) (a b : K) :
    signedTerm sgn (a ⊞ b) = signedTerm sgn a ⊞ signedTerm sgn b := by
  cases sgn <;> simp [signedTerm, neg_add]

private theorem signedTerm_mul_left (sgn : Bool) (t a : K) :
    signedTerm sgn (t ⊠ a) = t ⊠ signedTerm sgn a := by
  cases sgn <;> simp [signedTerm, mul_neg]

private theorem prod4_updateEntry (M : Mat K 4) (π : Fin 4 → Fin 4) (v u : Fin 4) (t : K) :
    prod4 (updateEntry M v u (M v u ⊞ t)) π =
    prod4 M π ⊞ (if π u = v then t ⊠ prod4Skip M π u else 𝟎) := by
  rcases u with ⟨uv, huv⟩
  match uv with
  | 0 =>
    have hu : (⟨0, huv⟩ : Fin 4) = 0 := rfl
    rw [hu]
    unfold prod4 prod4Skip updateEntry
    have h1 : ¬ ((1 : Fin 4) = 0) := by decide
    have h2 : ¬ ((2 : Fin 4) = 0) := by decide
    have h3 : ¬ ((3 : Fin 4) = 0) := by decide
    simp only [h1, h2, h3, and_false, ite_false, ite_true, KField.one_mul]
    by_cases h0 : π 0 = v
    · simp only [h0, and_true, ite_true]
      rw [right_distrib, right_distrib, right_distrib]
      congr 1
      rw [KField.mul_assoc t, KField.mul_assoc t]
    · simp only [h0, false_and, ite_false, add_zero]
  | 1 =>
    have hu : (⟨1, huv⟩ : Fin 4) = 1 := rfl
    rw [hu]
    unfold prod4 prod4Skip updateEntry
    have h0 : ¬ ((0 : Fin 4) = 1) := by decide
    have h2 : ¬ ((2 : Fin 4) = 1) := by decide
    have h3 : ¬ ((3 : Fin 4) = 1) := by decide
    simp only [h0, h2, h3, and_false, ite_false, ite_true, mul_one]
    by_cases h1 : π 1 = v
    · simp only [h1, and_true, ite_true]
      rw [KField.left_distrib, right_distrib, right_distrib]
      congr 1
      rw [KField.mul_comm (M (π 0) 0) t, KField.mul_assoc t, KField.mul_assoc t]
    · simp only [h1, false_and, ite_false, add_zero]
  | 2 =>
    have hu : (⟨2, huv⟩ : Fin 4) = 2 := rfl
    rw [hu]
    unfold prod4 prod4Skip updateEntry
    have h0 : ¬ ((0 : Fin 4) = 2) := by decide
    have h1 : ¬ ((1 : Fin 4) = 2) := by decide
    have h3 : ¬ ((3 : Fin 4) = 2) := by decide
    simp only [h0, h1, h3, and_false, ite_false, ite_true, mul_one]
    by_cases h2 : π 2 = v
    · simp only [h2, and_true, ite_true]
      rw [KField.left_distrib, right_distrib]
      congr 1
      rw [KField.mul_comm (M (π 0) 0 ⊠ M (π 1) 1) t, KField.mul_assoc t]
    · simp only [h2, false_and, ite_false, add_zero]
  | 3 =>
    have hu : (⟨3, huv⟩ : Fin 4) = 3 := rfl
    rw [hu]
    unfold prod4 prod4Skip updateEntry
    have h0 : ¬ ((0 : Fin 4) = 3) := by decide
    have h1 : ¬ ((1 : Fin 4) = 3) := by decide
    have h2 : ¬ ((2 : Fin 4) = 3) := by decide
    simp only [h0, h1, h2, and_false, ite_false, ite_true, mul_one]
    by_cases h3 : π 3 = v
    · simp only [h3, and_true, ite_true]
      rw [KField.left_distrib, KField.mul_comm (M (π 0) 0 ⊠ M (π 1) 1 ⊠ M (π 2) 2) t]
    · simp only [h3, false_and, ite_false, add_zero]

/-- Linearity of `det4` in a single matrix entry `(v, u)`. -/
theorem det4_updateEntry (M : Mat K 4) (v u : Fin 4) (t : K) :
    det4 (updateEntry M v u (M v u ⊞ t)) = det4 M ⊞ t ⊠ cofactor4 M v u := by
  unfold det4 cofactor4
  induction perms4 with
  | nil => simp [det4List, cofactor4List, mul_zero, add_zero]
  | cons hd tl ih =>
    rcases hd with ⟨sgn, π⟩
    simp only [det4List, cofactor4List]
    rw [ih, prod4_updateEntry, signedTerm_add, KField.left_distrib]
    have hterm : signedTerm sgn (if π u = v then t ⊠ prod4Skip M π u else 𝟎) =
                 t ⊠ (if π u = v then signedTerm sgn (prod4Skip M π u) else 𝟎) := by
      by_cases h : π u = v
      · simp only [h, ite_true]; exact signedTerm_mul_left sgn t _
      · simp only [h, ite_false, mul_zero]; cases sgn <;> simp [signedTerm, neg_zero]
    rw [hterm]
    rw [KField.add_assoc, ← KField.add_assoc (t ⊠ _), KField.add_comm (t ⊠ _) (det4List M tl),
        KField.add_assoc (det4List M tl), ← KField.add_assoc]

/-- A 4-vertex digraph `G` has a cycle cover iff some permutation `π ∈ S_4` lies in `G`. -/
def HasCycleCover4 (G : Fin 4 → Fin 4 → Bool) : Prop :=
  ∃ p ∈ perms4, ∀ i : Fin 4, G i (p.2 i) = true

/-- Number of cycle covers of a 4-vertex digraph `G`. -/
def cycleCoverCount4 (G : Fin 4 → Fin 4 → Bool) : Nat :=
  (perms4.filter (fun p => G 0 (p.2 0) && G 1 (p.2 1) && G 2 (p.2 2) && G 3 (p.2 3))).length

private theorem perms4_sgn_unique :
    ∀ p ∈ perms4, ∀ q ∈ perms4,
      (p.2 0 = q.2 0 ∧ p.2 1 = q.2 1 ∧ p.2 2 = q.2 2 ∧ p.2 3 = q.2 3) → p.1 = q.1 := by
  decide

private theorem perms4_count_one :
    ∀ p ∈ perms4, (perms4.filter (fun q => decide (q.2 0 = p.2 0 ∧ q.2 1 = p.2 1 ∧ q.2 2 = p.2 2 ∧ q.2 3 = p.2 3))).length = 1 := by
  decide

private theorem det4_permMat (p : Bool × (Fin 4 → Fin 4)) (hp : p ∈ perms4) :
    det4 (fun j i => if j = p.2 i then (𝟏 : K) else 𝟎) = signedTerm p.1 𝟏 := by
  unfold det4
  have hgen : ∀ (L : List (Bool × (Fin 4 → Fin 4))),
      (∀ q ∈ L, q ∈ perms4) →
      ((L.filter (fun q => decide (q.2 0 = p.2 0 ∧ q.2 1 = p.2 1 ∧ q.2 2 = p.2 2 ∧ q.2 3 = p.2 3))).length = 0 →
        det4List (fun j i => if j = p.2 i then (𝟏 : K) else 𝟎) L = 𝟎) ∧
      ((L.filter (fun q => decide (q.2 0 = p.2 0 ∧ q.2 1 = p.2 1 ∧ q.2 2 = p.2 2 ∧ q.2 3 = p.2 3))).length = 1 →
        det4List (fun j i => if j = p.2 i then (𝟏 : K) else 𝟎) L = signedTerm p.1 𝟏) := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨fun _ => rfl, fun h => by simp at h⟩
    | cons hd tl ih =>
      intro hsub
      have hhd : hd ∈ perms4 := hsub hd (List.Mem.head tl)
      have htl := ih (fun q hq => hsub q (List.Mem.tail hd hq))
      by_cases hcond : hd.2 0 = p.2 0 ∧ hd.2 1 = p.2 1 ∧ hd.2 2 = p.2 2 ∧ hd.2 3 = p.2 3
      · have hsgn : hd.1 = p.1 := perms4_sgn_unique hd hhd p hp hcond
        have hprod1 : prod4 (fun j i => if j = p.2 i then (𝟏 : K) else 𝟎) hd.2 = 𝟏 := by
          unfold prod4
          rcases hcond with ⟨h0, h1, h2, h3⟩
          simp [h0, h1, h2, h3, mul_one]
        constructor
        · intro hlen; simp [hcond] at hlen
        · intro hlen
          simp only [List.filter_cons, decide_eq_true hcond, ite_true, List.length_cons] at hlen
          have htl0 : (tl.filter (fun q => decide (q.2 0 = p.2 0 ∧ q.2 1 = p.2 1 ∧ q.2 2 = p.2 2 ∧ q.2 3 = p.2 3))).length = 0 := by omega
          simp only [det4List, hprod1, hsgn, htl.1 htl0, add_zero]
      · have hprod0 : prod4 (fun j i => if j = p.2 i then (𝟏 : K) else 𝟎) hd.2 = 𝟎 := by
          unfold prod4
          by_cases h0 : hd.2 0 = p.2 0
          · by_cases h1 : hd.2 1 = p.2 1
            · by_cases h2 : hd.2 2 = p.2 2
              · have h3 : hd.2 3 ≠ p.2 3 := fun h3 => hcond ⟨h0, h1, h2, h3⟩
                simp [h3, mul_zero]
              · simp [h2, mul_zero, zero_mul]
            · simp [h1, mul_zero, zero_mul]
          · simp [h0, zero_mul]
        have hsgn0 : signedTerm hd.1 (𝟎 : K) = 𝟎 := by cases hd.1 <;> simp [signedTerm, neg_zero]
        constructor
        · intro hlen
          simp only [List.filter_cons, decide_eq_false hcond] at hlen
          simp only [det4List, hprod0, hsgn0, KField.zero_add]
          exact htl.1 hlen
        · intro hlen
          simp only [List.filter_cons, decide_eq_false hcond] at hlen
          simp only [det4List, hprod0, hsgn0, KField.zero_add]
          exact htl.2 hlen
  exact (hgen perms4 (fun _ h => h)).2 (perms4_count_one p hp)

/-- Theorem 3a (Realizability over fields with `|K| ≥ 3`):
    a 4-vertex digraph `G` supports an invertible 4×4 matrix over `K` if and only if
    `G` has a cycle cover. -/
theorem realizable_iff_cycleCover_ge3 (a : K) (ha0 : a ≠ 𝟎) (ha1 : a ≠ 𝟏)
    (G : Fin 4 → Fin 4 → Bool) :
    (∃ M : Mat K 4, (∀ i j : Fin 4, M j i ≠ 𝟎 ↔ G i j = true) ∧ det4 M ≠ 𝟎) ↔
    HasCycleCover4 G := by
  constructor
  · rintro ⟨M, hsupp, hdet⟩
    by_cases hcc : HasCycleCover4 G
    · exact hcc
    · exfalso; apply hdet
      unfold det4
      have hzero : ∀ (L : List (Bool × (Fin 4 → Fin 4))),
          (∀ p ∈ L, ∃ i : Fin 4, G i (p.2 i) = false) → det4List M L = 𝟎 := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons hd tl ih =>
          intro hL
          simp only [det4List]
          rw [ih (fun q hq => hL q (List.Mem.tail hd hq))]
          rcases hL hd (List.Mem.head tl) with ⟨i, hi⟩
          have hMi : M (hd.2 i) i = 𝟎 := by
            by_cases h0 : M (hd.2 i) i = 𝟎
            · exact h0
            · have := (hsupp i (hd.2 i)).mp h0; rw [hi] at this; cases this
          have hprod0 : prod4 M hd.2 = 𝟎 := by
            unfold prod4
            rcases i with ⟨iv, hiv⟩
            match iv with
            | 0 => have : (⟨0, hiv⟩ : Fin 4) = 0 := rfl; rw [this] at hMi; rw [hMi, zero_mul, zero_mul, zero_mul]
            | 1 => have : (⟨1, hiv⟩ : Fin 4) = 1 := rfl; rw [this] at hMi; rw [hMi, mul_zero, zero_mul, zero_mul]
            | 2 => have : (⟨2, hiv⟩ : Fin 4) = 2 := rfl; rw [this] at hMi; rw [hMi, mul_zero, zero_mul]
            | 3 => have : (⟨3, hiv⟩ : Fin 4) = 3 := rfl; rw [this] at hMi; rw [hMi, mul_zero]
          rw [hprod0, add_zero]
          cases hd.1 <;> simp [signedTerm, neg_zero]
      apply hzero perms4
      intro p hp
      by_cases hall : ∀ i : Fin 4, G i (p.2 i) = true
      · exact absurd ⟨p, hp, hall⟩ hcc
      · exact Classical.byContradiction (fun h => hall (fun i =>
          by cases hgi : G i (p.2 i); exact absurd ⟨i, hgi⟩ h; rfl))
  · rintro ⟨p, hp, hG⟩
    -- Start with the permutation matrix M0 of p, which has det4 = ±1 ≠ 0
    let M0 : Mat K 4 := fun j i => if j = p.2 i then 𝟏 else 𝟎
    have hdet0 : det4 M0 ≠ 𝟎 := by
      rw [det4_permMat p hp]
      cases p.1
      · exact KField.zero_ne_one.symm
      · intro h
        have h1 : ⊟(⊟(𝟏 : K)) = ⊟(𝟎 : K) := congrArg KField.neg h
        rw [neg_neg, neg_zero] at h1
        exact KField.zero_ne_one h1.symm
    -- Iteratively populate all remaining edges (i, j) with G i j = true and j ≠ p.2 i
    let allPairs : List (Fin 4 × Fin 4) :=
      [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3)]
    have hallPairs : ∀ i j : Fin 4, (i, j) ∈ allPairs := by decide
    let extraEdges : List (Fin 4 × Fin 4) :=
      allPairs.filter (fun ij => G ij.1 ij.2 && decide (ij.2 ≠ p.2 ij.1))
    -- Prove by induction on any list L of pairs that we can fill them with nonzero values keeping det4 ≠ 0
    have hfill : ∀ (L : List (Fin 4 × Fin 4)) (M : Mat K 4),
        det4 M ≠ 𝟎 →
        (∀ i j : Fin 4, M j i ≠ 𝟎 → G i j = true) →
        (∀ ij ∈ L, G ij.1 ij.2 = true) →
        ∃ M' : Mat K 4, det4 M' ≠ 𝟎 ∧
          (∀ i j : Fin 4, M' j i ≠ 𝟎 → G i j = true) ∧
          (∀ i j : Fin 4, M j i ≠ 𝟎 → M' j i ≠ 𝟎) ∧
          (∀ ij ∈ L, M' ij.2 ij.1 ≠ 𝟎) := by
      intro L
      induction L with
      | nil =>
        intro M hdet hsub _
        exact ⟨M, hdet, hsub, fun _ _ h => h, fun _ h => nomatch h⟩
      | cons hd tl ih =>
        intro M hdet hsub hL
        rcases hd with ⟨u, v⟩
        have hGuv : G u v = true := hL (u, v) (List.Mem.head tl)
        by_cases hMuv : M v u ≠ 𝟎
        · rcases ih M hdet hsub (fun ij hij => hL ij (List.Mem.tail (u, v) hij)) with
            ⟨M', hdet', hsub', hpres, htl⟩
          exact ⟨M', hdet', hsub', hpres, fun ij hij => by
            cases hij with
            | head => exact hpres u v hMuv
            | tail _ h => exact htl ij h⟩
        · have hM0 : M v u = 𝟎 := Classical.byContradiction hMuv
          -- Pick t ∈ {𝟏, a} such that det4 (updateEntry M v u t) ≠ 𝟎
          have hex_t : ∃ t : K, t ≠ 𝟎 ∧ det4 (updateEntry M v u t) ≠ 𝟎 := by
            by_cases h1 : det4 (updateEntry M v u 𝟏) ≠ 𝟎
            · exact ⟨𝟏, KField.zero_ne_one.symm, h1⟩
            · refine ⟨a, ha0, ?_⟩
              intro ha_det
              have he1 : det4 M ⊞ 𝟏 ⊠ cofactor4 M v u = 𝟎 := by
                have := det4_updateEntry M v u 𝟏
                rw [hM0, KField.zero_add] at this
                rw [← this]; exact Classical.byContradiction h1
              have hea : det4 M ⊞ a ⊠ cofactor4 M v u = 𝟎 := by
                have := det4_updateEntry M v u a
                rw [hM0, KField.zero_add] at this
                rw [← this]; exact ha_det
              have hdiff : 𝟏 ⊠ cofactor4 M v u = a ⊠ cofactor4 M v u :=
                add_left_cancel (he1.trans hea.symm)
              have hsub0 : (𝟏 ⊝ a) ⊠ cofactor4 M v u = 𝟎 := by
                unfold ksub
                rw [right_distrib, neg_mul, hdiff, add_right_neg]
              rcases mul_eq_zero hsub0 with h1a | hC0
              · exact ha1 (sub_eq_zero.mp h1a).symm
              · rw [hC0, mul_zero, add_zero] at he1; exact hdet he1
          rcases hex_t with ⟨t, ht0, hdet_t⟩
          let M1 := updateEntry M v u t
          have hsub1 : ∀ i j : Fin 4, M1 j i ≠ 𝟎 → G i j = true := by
            intro i j hne
            unfold M1 updateEntry at hne
            by_cases hij : j = v ∧ i = u
            · rcases hij with ⟨rfl, rfl⟩; exact hGuv
            · simp only [hij, ite_false] at hne; exact hsub i j hne
          have hpres1 : ∀ i j : Fin 4, M j i ≠ 𝟎 → M1 j i ≠ 𝟎 := by
            intro i j hne
            unfold M1 updateEntry
            by_cases hij : j = v ∧ i = u
            · rcases hij with ⟨rfl, rfl⟩; simp [ht0]
            · simp only [hij, ite_false]; exact hne
          have hM1uv : M1 v u ≠ 𝟎 := by simp [M1, updateEntry, ht0]
          rcases ih M1 hdet_t hsub1 (fun ij hij => hL ij (List.Mem.tail (u, v) hij)) with
            ⟨M', hdet', hsub', hpres', htl⟩
          exact ⟨M', hdet', hsub', fun i j h => hpres' i j (hpres1 i j h), fun ij hij => by
            cases hij with
            | head => exact hpres' u v hM1uv
            | tail _ h => exact htl ij h⟩
    have hsub0 : ∀ i j : Fin 4, M0 j i ≠ 𝟎 → G i j = true := by
      intro i j hne
      unfold M0 at hne
      by_cases hj : j = p.2 i
      · subst hj; exact hG i
      · simp only [hj, ite_false] at hne; exact absurd rfl hne
    have hL0 : ∀ ij ∈ extraEdges, G ij.1 ij.2 = true := by
      intro ij hij
      have := (List.mem_filter.mp hij).2
      simp only [Bool.and_eq_true] at this
      exact this.1
    rcases hfill extraEdges M0 hdet0 hsub0 hL0 with ⟨M', hdet', hsub', hpres', hcov⟩
    refine ⟨M', fun i j => ⟨hsub' i j, fun hGij => ?_⟩, hdet'⟩
    by_cases hj : j = p.2 i
    · subst hj
      apply hpres' i (p.2 i)
      simp [M0, KField.zero_ne_one.symm]
    · apply hcov (i, j)
      exact List.mem_filter.mpr ⟨hallPairs i j, by simp [hGij, hj]⟩

/-- Adjacency matrix of a 4-vertex digraph over `F2`. -/
def adjMatF2 (G : Fin 4 → Fin 4 → Bool) : Mat F2 4 :=
  fun j i => if G i j then F2.o else F2.z

/-- Theorem 3b (Realizability over `F2`): over `F2`, a 4-vertex digraph `G` supports
    an invertible structure matrix iff its number of cycle covers is odd. -/
theorem realizable_F2_iff_oddCycleCovers (G : Fin 4 → Fin 4 → Bool) :
    det4 (adjMatF2 G) = F2.o ↔ cycleCoverCount4 G % 2 = 1 := by
  unfold det4 cycleCoverCount4
  suffices ∀ (L : List (Bool × (Fin 4 → Fin 4))),
      det4List (adjMatF2 G) L =
      if (L.filter (fun p => G 0 (p.2 0) && G 1 (p.2 1) && G 2 (p.2 2) && G 3 (p.2 3))).length % 2 = 1
      then F2.o else F2.z by
    rw [this perms4]
    by_cases h : (perms4.filter (fun p => G 0 (p.2 0) && G 1 (p.2 1) && G 2 (p.2 2) && G 3 (p.2 3))).length % 2 = 1
    · simp [h]
    · simp [h]
  intro L
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [det4List, List.filter_cons]
    have hprod : prod4 (adjMatF2 G) hd.2 =
        if (G 0 (hd.2 0) && G 1 (hd.2 1) && G 2 (hd.2 2) && G 3 (hd.2 3)) then F2.o else F2.z := by
      unfold prod4 adjMatF2
      cases G 0 (hd.2 0) <;> cases G 1 (hd.2 1) <;> cases G 2 (hd.2 2) <;> cases G 3 (hd.2 3) <;> rfl
    have hsgn : ∀ x : F2, signedTerm hd.1 x = x := by intro x; cases hd.1 <;> rfl
    rw [hsgn, hprod, ih]
    cases G 0 (hd.2 0) && G 1 (hd.2 1) && G 2 (hd.2 2) && G 3 (hd.2 3)
    · simp only [Bool.false_eq_true, ite_false]
      exact KField.zero_add _
    · simp only [ite_true, List.length_cons]
      have hmod : ((tl.filter (fun p => G 0 (p.2 0) && G 1 (p.2 1) && G 2 (p.2 2) && G 3 (p.2 3))).length + 1) % 2 = 1 ↔
                  ¬ ((tl.filter (fun p => G 0 (p.2 0) && G 1 (p.2 1) && G 2 (p.2 2) && G 3 (p.2 3))).length % 2 = 1) := by
        omega
      by_cases h : (tl.filter (fun p => G 0 (p.2 0) && G 1 (p.2 1) && G 2 (p.2 2) && G 3 (p.2 3))).length % 2 = 1
      · have hnot : ¬ (((tl.filter (fun p => G 0 (p.2 0) && G 1 (p.2 1) && G 2 (p.2 2) && G 3 (p.2 3))).length + 1) % 2 = 1) := by omega
        simp only [h, hnot, ite_true, ite_false]; rfl
      · have hyes : ((tl.filter (fun p => G 0 (p.2 0) && G 1 (p.2 1) && G 2 (p.2 2) && G 3 (p.2 3))).length + 1) % 2 = 1 := by omega
        simp only [h, hyes, ite_true, ite_false]; rfl

/-- Theorem 4 (Period Divisibility): if a digraph `G` on `Fin n` has a periodic `d`-coloring
    and a cycle cover `π ∈ S_n`, then `d ∣ n`. In particular for `n = 4`, `d ∈ {1, 2, 4}`. -/
theorem period_divides_n {n d : Nat} (hd : 0 < d) (G : Fin n → Fin n → Prop)
    (col : Fin n → Fin d) (hcol : ∀ u v, G u v → (col u + 1) % d = col v)
    (π : FinEquiv n) (hπ : ∀ u, G u (π.toFun u)) :
    d ∣ n := by
  -- Use FinSum over Nat directly!
  let natSum : {k : Nat} → (Fin k → Nat) → Nat := fun {k} f =>
    Nat.rec (motive := fun m => (Fin m → Nat) → Nat)
      (fun _ => 0) (fun m ih g => ih (fun i => g i.castSucc) + g (Fin.last m)) k f
  have hnatSum_const : ∀ (k c : Nat), natSum (fun _ : Fin k => c) = k * c := by
    intro k c
    induction k with
    | zero => exact (Nat.zero_mul c).symm
    | succ k ih =>
      show natSum (fun _ : Fin k => c) + c = (k + 1) * c
      rw [ih, Nat.succ_mul]
  have hnatSum_congr : ∀ {k : Nat} {f g : Fin k → Nat}, (∀ i, f i = g i) → natSum f = natSum g := by
    intro k f g h; rw [funext h]
  have hnatSum_add : ∀ {k : Nat} (f g : Fin k → Nat),
      natSum (fun i => f i + g i) = natSum f + natSum g := by
    intro k f g
    induction k with
    | zero => rfl
    | succ k ih =>
      show natSum (fun i : Fin k => f i.castSucc + g i.castSucc) + (f (Fin.last k) + g (Fin.last k)) =
           (natSum (fun i : Fin k => f i.castSucc) + f (Fin.last k)) +
           (natSum (fun i : Fin k => g i.castSucc) + g (Fin.last k))
      rw [ih]; omega
  have hnatSum_swap : ∀ {a b : Nat} (f : Fin a → Fin b → Nat),
      natSum (fun i => natSum (fun j => f i j)) = natSum (fun j => natSum (fun i => f i j)) := by
    intro a b f
    induction a with
    | zero =>
      show 0 = natSum (fun _ : Fin b => 0)
      rw [hnatSum_const, Nat.mul_zero]
    | succ a ih =>
      show natSum (fun i : Fin a => natSum (fun j => f i.castSucc j)) + natSum (fun j => f (Fin.last a) j) =
           natSum (fun j => natSum (fun i : Fin a => f i.castSucc j) + f (Fin.last a) j)
      rw [ih, ← hnatSum_add]
  have hnatSum_single : ∀ {k : Nat} (f : Fin k → Nat) (p : Fin k),
      (∀ i, i ≠ p → f i = 0) → natSum f = f p := by
    intro k f p h0
    induction k with
    | zero => exact Fin.elim0 p
    | succ k ih =>
      show natSum (fun i : Fin k => f i.castSucc) + f (Fin.last k) = f p
      by_cases hp : p = Fin.last k
      · subst hp
        rw [hnatSum_congr (fun i => h0 i.castSucc (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h))),
            hnatSum_const, Nat.mul_zero, Nat.zero_add]
      · have hlast : f (Fin.last k) = 0 := h0 (Fin.last k) (Ne.symm hp)
        have hplt : p.val < k := by
          have := p.isLt; have hne : p.val ≠ k := fun hv => hp (Fin.ext hv); omega
        let p' : Fin k := ⟨p.val, hplt⟩
        have hp'eq : p'.castSucc = p := Fin.ext rfl
        rw [hlast, Nat.add_zero, ← hp'eq]
        exact ih (fun i => f i.castSucc) p'
          (fun i hi => h0 i.castSucc (fun heq => hi (Fin.castSucc_inj.mp (heq.trans hp'eq.symm))))
  have hnatSum_reindex : ∀ (g : Fin n → Nat), natSum g = natSum (fun i => g (π.toFun i)) := by
    intro g
    have h1 : ∀ r : Fin n, g r = natSum (fun i => if r = π.toFun i then g r else 0) := by
      intro r
      rw [hnatSum_single _ (π.invFun r)]
      · simp [π.right_inv r]
      · intro i hi
        have hne : r ≠ π.toFun i := fun heq => hi (by rw [heq, π.left_inv i])
        simp [hne]
    rw [hnatSum_congr h1, hnatSum_swap]
    apply hnatSum_congr; intro i
    rw [hnatSum_single _ (π.toFun i)]
    · simp
    · intro r hr; simp [hr]
  -- Define class size cnt r = #{u : col u = r}
  let cnt (r : Fin d) : Nat := natSum (fun u : Fin n => if col u = r then 1 else 0)
  -- Show cnt ((r + 1) % d) = cnt r using π
  have hcnt_step : ∀ r : Fin d, cnt ⟨(r.val + 1) % d, Nat.mod_lt _ hd⟩ = cnt r := by
    intro r
    unfold cnt
    rw [hnatSum_reindex]
    apply hnatSum_congr; intro u
    have hstep : (col u + 1) % d = col (π.toFun u) := hcol u (π.toFun u) (hπ u)
    have hiff : col (π.toFun u) = ⟨(r.val + 1) % d, Nat.mod_lt _ hd⟩ ↔ col u = r := by
      constructor
      · intro h
        have hv : (col u + 1) % d = (r.val + 1) % d := by
          rw [hstep]; exact congrArg Fin.val h
        have h1 : col u < d := (col u).isLt
        have h2 : r.val < d := r.isLt
        have hmod : (col u : Nat) = r.val := by
          by_cases hc1 : (col u : Nat) + 1 < d <;> by_cases hc2 : r.val + 1 < d
          · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hv; omega
          · have hr : r.val + 1 = d := by omega
            rw [Nat.mod_eq_of_lt hc1, hr, Nat.mod_self] at hv; omega
          · have hu : (col u : Nat) + 1 = d := by omega
            rw [hu, Nat.mod_self, Nat.mod_eq_of_lt hc2] at hv; omega
          · omega
        exact Fin.ext hmod
      · intro h; subst h; exact Fin.ext hstep.symm
    by_cases h : col u = r
    · simp [h, hiff.mpr h]
    · have h' : col (π.toFun u) ≠ ⟨(r.val + 1) % d, Nat.mod_lt _ hd⟩ := fun hh => h (hiff.mp hh)
      simp [h, h']
  have hcnt_all : ∀ r : Fin d, cnt r = cnt ⟨0, hd⟩ := by
    intro r
    rcases r with ⟨rv, hrv⟩
    induction rv with
    | zero => rfl
    | succ k ih =>
      have hk : k < d := by omega
      have h1 := hcnt_step ⟨k, hk⟩
      have hmod : (k + 1) % d = k + 1 := Nat.mod_eq_of_lt hrv
      have hfin : (⟨(k + 1) % d, Nat.mod_lt _ hd⟩ : Fin d) = ⟨k + 1, hrv⟩ := Fin.ext hmod
      rw [hfin] at h1
      rw [h1, ih hk]
  -- Sum of cnt r over r : Fin d equals n
  have hsum_cnt : natSum cnt = n := by
    unfold cnt
    rw [hnatSum_swap]
    have h1 : ∀ u : Fin n, natSum (fun r : Fin d => if col u = r then 1 else 0) = 1 := by
      intro u
      rw [hnatSum_single _ (col u)]
      · simp
      · intro r hr; simp [Ne.symm hr]
    rw [hnatSum_congr h1, hnatSum_const, Nat.mul_one]
  refine ⟨cnt ⟨0, hd⟩, ?_⟩
  rw [← hsum_cnt, hnatSum_congr hcnt_all, hnatSum_const]

theorem period_4_cases {d : Nat} (hd : 0 < d) (hdiv : d ∣ 4) : d = 1 ∨ d = 2 ∨ d = 4 := by
  rcases hdiv with ⟨k, hk⟩
  match k with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | k' + 5 =>
    have hge : d * (k' + 5) ≥ 1 * 5 := Nat.mul_le_mul hd (by omega)
    omega

/-! ## Part 5: Universal SNF Diagonal-Orbit Theorem & Strongly Connected Diagonal Automorphisms -/

def finProd : {n : Nat} → (Fin n → KUnit K) → KUnit K
  | 0, _ => KUnit.one
  | _ + 1, f => (finProd (fun i => f i.castSucc)).mul (f (Fin.last _))

theorem finProd_congr {n : Nat} {f g : Fin n → KUnit K} (h : ∀ i, f i = g i) :
    finProd f = finProd g := by
  rw [funext h]

theorem finProd_one {n : Nat} : finProd (fun _ : Fin n => (KUnit.one : KUnit K)) = KUnit.one := by
  induction n with
  | zero => rfl
  | succ n ih => show (finProd (fun _ : Fin n => KUnit.one)).mul KUnit.one = KUnit.one; rw [ih, KUnit.mul_one]

theorem finProd_mul {n : Nat} (f g : Fin n → KUnit K) :
    finProd (fun i => (f i).mul (g i)) = (finProd f).mul (finProd g) := by
  induction n with
  | zero => exact (KUnit.mul_one KUnit.one).symm
  | succ n ih =>
    show (finProd (fun i : Fin n => (f i.castSucc).mul (g i.castSucc))).mul ((f (Fin.last n)).mul (g (Fin.last n))) =
         ((finProd (fun i : Fin n => f i.castSucc)).mul (f (Fin.last n))).mul
         ((finProd (fun i : Fin n => g i.castSucc)).mul (g (Fin.last n)))
    rw [ih]
    rw [KUnit.mul_assoc, ← KUnit.mul_assoc (finProd (fun i => g i.castSucc)),
        KUnit.mul_comm (finProd (fun i => g i.castSucc)) (f (Fin.last n)),
        KUnit.mul_assoc (f (Fin.last n)), ← KUnit.mul_assoc]

theorem finProd_zpow {n : Nat} (f : Fin n → KUnit K) (a : Int) :
    (finProd f).zpow a = finProd (fun i => (f i).zpow a) := by
  induction n with
  | zero => exact KUnit.zpow_one_base a
  | succ n ih =>
    show ((finProd (fun i : Fin n => f i.castSucc)).mul (f (Fin.last n))).zpow a =
         (finProd (fun i : Fin n => (f i.castSucc).zpow a)).mul ((f (Fin.last n)).zpow a)
    rw [KUnit.zpow_mul_base, ih]

theorem finProd_swap {m n : Nat} (f : Fin m → Fin n → KUnit K) :
    finProd (fun i => finProd (fun j => f i j)) = finProd (fun j => finProd (fun i => f i j)) := by
  induction m with
  | zero => exact finProd_one.symm
  | succ m ih =>
    show (finProd (fun i : Fin m => finProd (fun j => f i.castSucc j))).mul (finProd (fun j => f (Fin.last m) j)) =
         finProd (fun j => (finProd (fun i : Fin m => f i.castSucc j)).mul (f (Fin.last m) j))
    rw [ih, ← finProd_mul]

theorem finProd_eq_single {n : Nat} (f : Fin n → KUnit K) (k : Fin n)
    (h1 : ∀ i : Fin n, i ≠ k → f i = KUnit.one) : finProd f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    show (finProd (fun i : Fin n => f i.castSucc)).mul (f (Fin.last n)) = f k
    by_cases hk : k = Fin.last n
    · subst hk
      rw [finProd_congr (fun i => h1 i.castSucc (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h))),
          finProd_one, KUnit.one_mul]
    · have hlast : f (Fin.last n) = KUnit.one := h1 (Fin.last n) (Ne.symm hk)
      have hklt : k.val < n := by
        have := k.isLt; have hne : k.val ≠ n := fun hv => hk (Fin.ext hv); omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hk'eq : k'.castSucc = k := Fin.ext rfl
      rw [hlast, KUnit.mul_one, ← hk'eq]
      exact ih (fun i => f i.castSucc) k'
        (fun i hi => h1 i.castSucc (fun heq => hi (Fin.castSucc_inj.mp (heq.trans hk'eq.symm))))

def intSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => intSum (fun i => f i.castSucc) + f (Fin.last _)

theorem zpow_intSum {n : Nat} (x : KUnit K) (f : Fin n → Int) :
    x.zpow (intSum f) = finProd (fun i => x.zpow (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show x.zpow (intSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)) =
         (finProd (fun i : Fin n => x.zpow (f i.castSucc))).mul (x.zpow (f (Fin.last n)))
    rw [KUnit.zpow_add, ih]

def intMatMul {p q r : Nat} (A : Fin p → Fin q → Int) (B : Fin q → Fin r → Int) :
    Fin p → Fin r → Int :=
  fun i k => intSum (fun j => A i j * B j k)

def intMatId (n : Nat) : Fin n → Fin n → Int :=
  fun i j => if i = j then 1 else 0

/-- Monomial homomorphism `(K^\times)^q → (K^\times)^p` induced by an integer matrix `A`. -/
def matPow {p q : Nat} (A : Fin p → Fin q → Int) (x : Fin q → KUnit K) : Fin p → KUnit K :=
  fun i => finProd (fun j => (x j).zpow (A i j))

def unitVecOne (n : Nat) : Fin n → KUnit K := fun _ => KUnit.one
def unitVecMul {n : Nat} (x y : Fin n → KUnit K) : Fin n → KUnit K := fun i => (x i).mul (y i)
def unitVecInv {n : Nat} (x : Fin n → KUnit K) : Fin n → KUnit K := fun i => (x i).inv

theorem matPow_mul {p q r : Nat} (A : Fin p → Fin q → Int) (B : Fin q → Fin r → Int)
    (x : Fin r → KUnit K) :
    matPow A (matPow B x) = matPow (intMatMul A B) x := by
  funext i
  unfold matPow intMatMul
  have h1 : ∀ j : Fin q, (finProd (fun k => (x k).zpow (B j k))).zpow (A i j) =
                         finProd (fun k => (x k).zpow (A i j * B j k)) := by
    intro j
    rw [finProd_zpow]
    apply finProd_congr; intro k
    rw [← KUnit.zpow_mul, Int.mul_comm]
  rw [finProd_congr h1, finProd_swap]
  apply finProd_congr; intro k
  exact (zpow_intSum (x k) (fun j => A i j * B j k)).symm

theorem matPow_id {n : Nat} (x : Fin n → KUnit K) :
    matPow (intMatId n) x = x := by
  funext i
  unfold matPow intMatId
  rw [finProd_eq_single _ i]
  · simp [KUnit.zpow_one]
  · intro j hj; simp [Ne.symm hj, KUnit.zpow_zero]

theorem matPow_unitVecMul {p q : Nat} (A : Fin p → Fin q → Int) (x y : Fin q → KUnit K) :
    matPow A (unitVecMul x y) = unitVecMul (matPow A x) (matPow A y) := by
  funext i
  unfold matPow unitVecMul
  rw [← finProd_mul]
  apply finProd_congr; intro j
  exact KUnit.zpow_mul_base (x j) (y j) (A i j)

theorem matPow_unitVecOne {p q : Nat} (A : Fin p → Fin q → Int) :
    matPow A (unitVecOne (K := K) q) = unitVecOne (K := K) p := by
  funext i
  unfold matPow unitVecOne
  rw [finProd_congr (fun _ => KUnit.zpow_one_base _)]
  exact finProd_one

/-- Standard SNF matrix of size `m × n` (`n ≤ m`, `n ≥ 1`) with diagonal `(1, ..., 1, N)`. -/
def snfDiag (m n : Nat) (N : Int) : Fin m → Fin n → Int :=
  fun i j =>
    if i.val = j.val then
      if j.val + 1 = n then N else 1
    else 0

theorem matPow_snfDiag {m n : Nat} (N : Int)
    (y : Fin n → KUnit K) (i : Fin m) :
    matPow (snfDiag m n N) y i =
      if h : i.val < n then
        if i.val + 1 = n then (y ⟨i.val, h⟩).zpow N else y ⟨i.val, h⟩
      else KUnit.one := by
  unfold matPow snfDiag
  by_cases h : i.val < n
  · simp only [dite_eq_left, h]
    let k : Fin n := ⟨i.val, h⟩
    rw [finProd_eq_single _ k]
    · by_cases hlast : i.val + 1 = n
      · simp [k, hlast]
      · simp [k, hlast, KUnit.zpow_one]
    · intro j hj
      have hnev : i.val ≠ j.val := fun hv => hj (Fin.ext hv.symm)
      simp [hnev, KUnit.zpow_zero]
  · simp only [h, dite_false]
    have hall : ∀ j : Fin n, (y j).zpow (if i.val = j.val then if j.val + 1 = n then N else 1 else 0) = KUnit.one := by
      intro j
      have hnev : i.val ≠ j.val := by have := j.isLt; omega
      simp [hnev, KUnit.zpow_zero]
    rw [finProd_congr hall]
    exact finProd_one

/-- Pack canonical parameters `(c, t)` into `(1, ..., 1, c, t_0, ..., t_{m-n-1})`. -/
def packParams (m n : Nat) (c : KUnit K) (t : Fin (m - n) → KUnit K) : Fin m → KUnit K :=
  fun i =>
    if h1 : i.val + 1 = n then c
    else if h2 : n ≤ i.val then t ⟨i.val - n, by omega⟩
    else KUnit.one

/-- Last coordinate vector `(1, ..., 1, ζ) ∈ (K^\times)^n`. -/
def lastCoord (n : Nat) (ζ : KUnit K) : Fin n → KUnit K :=
  fun j => if j.val + 1 = n then ζ else KUnit.one

/-- Theorem 5a (Universal SNF Diagonal-Orbit Classification):
    Given any unimodular Smith decomposition `U * E * V = diag(1, ..., 1, N)` (`U ∈ GL_m(ℤ)`, `V ∈ GL_n(ℤ)`),
    over EVERY field `K`:
    (1) `ker(matPow E) ≃ μ_N(K)`;
    (2) Every `w ∈ (K^\times)^m` is `E`-equivalent to a canonical representative `matPow Uinv (packParams m n c t)`;
    (3) Two canonical representatives `(c₁, t₁)` and `(c₂, t₂)` are `E`-equivalent iff
        `c₂ = c₁ * u^N` for some `u ∈ K^\times` and `t₁ = t₂`. -/
theorem snf_diagonal_orbit_theorem {m n : Nat} (hnm : n ≤ m) (hn : 0 < n) (N : Int)
    (E : Fin m → Fin n → Int)
    (U Uinv : Fin m → Fin m → Int) (V Vinv : Fin n → Fin n → Int)
    (hUU : intMatMul U Uinv = intMatId m) (hUinvU : intMatMul Uinv U = intMatId m)
    (hVV : intMatMul V Vinv = intMatId n) (hVinvV : intMatMul Vinv V = intMatId n)
    (hSNF : intMatMul U (intMatMul E V) = snfDiag m n N) :
    (∀ x : Fin n → KUnit K,
      matPow E x = unitVecOne m ↔ ∃ ζ : KUnit K, ζ.zpow N = KUnit.one ∧ x = matPow V (lastCoord n ζ)) ∧
    (∀ w : Fin m → KUnit K, ∃ (c : KUnit K) (t : Fin (m - n) → KUnit K) (d : Fin n → KUnit K),
      w = unitVecMul (matPow E d) (matPow Uinv (packParams m n c t))) ∧
    (∀ (c₁ c₂ : KUnit K) (t₁ t₂ : Fin (m - n) → KUnit K),
      (∃ d : Fin n → KUnit K,
        matPow Uinv (packParams m n c₂ t₂) = unitVecMul (matPow E d) (matPow Uinv (packParams m n c₁ t₁))) ↔
      (∃ u : KUnit K, c₂ = c₁.mul (u.zpow N)) ∧ t₁ = t₂) := by
  have hU_left : ∀ z : Fin m → KUnit K, matPow U (matPow Uinv z) = z := by
    intro z; rw [matPow_mul, hUU, matPow_id]
  have hU_right : ∀ z : Fin m → KUnit K, matPow Uinv (matPow U z) = z := by
    intro z; rw [matPow_mul, hUinvU, matPow_id]
  have hV_left : ∀ z : Fin n → KUnit K, matPow V (matPow Vinv z) = z := by
    intro z; rw [matPow_mul, hVV, matPow_id]
  have hV_right : ∀ z : Fin n → KUnit K, matPow Vinv (matPow V z) = z := by
    intro z; rw [matPow_mul, hVinvV, matPow_id]
  have hUEV : ∀ y : Fin n → KUnit K, matPow U (matPow E (matPow V y)) = matPow (snfDiag m n N) y := by
    intro y
    rw [matPow_mul E V y, matPow_mul U (intMatMul E V) y, hSNF]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Kernel = μ_N(K)
    intro x
    constructor
    · intro hEx
      let y := matPow Vinv x
      have hyx : matPow V y = x := hV_left x
      have hSy : matPow (snfDiag m n N) y = unitVecOne m := by
        rw [← hUEV y, hyx, hEx, matPow_unitVecOne]
      let jlast : Fin n := ⟨n - 1, by omega⟩
      refine ⟨y jlast, ?_, ?_⟩
      · have h1 := congrFun hSy ⟨n - 1, by omega⟩
        rw [matPow_snfDiag N y ⟨n - 1, by omega⟩] at h1
        have hlt : n - 1 < n := by omega
        have heq : n - 1 + 1 = n := by omega
        simp only [dite_eq_left, hlt, heq, ite_true] at h1
        exact h1
      · rw [← hyx]; congr 1
        funext j
        unfold lastCoord
        by_cases hj : j.val + 1 = n
        · simp only [hj, ite_true]; exact congrArg y (Fin.ext (by simp [jlast]; omega))
        · simp only [hj, ite_false]
          have h1 := congrFun hSy ⟨j.val, by omega⟩
          rw [matPow_snfDiag N y ⟨j.val, by omega⟩] at h1
          have hlt : j.val < n := j.isLt
          simp only [dite_eq_left, hlt, hj, ite_false] at h1
          exact h1
    · rintro ⟨ζ, hζ, rfl⟩
      have h1 : matPow U (matPow E (matPow V (lastCoord n ζ))) = unitVecOne m := by
        rw [hUEV]
        funext i
        rw [matPow_snfDiag N (lastCoord n ζ) i]
        by_cases h : i.val < n
        · simp only [dite_eq_left, h]
          by_cases hlast : i.val + 1 = n
          · simp only [hlast, ite_true, lastCoord]; exact hζ
          · simp only [hlast, ite_false, lastCoord]; rfl
        · simp only [h, dite_false]; rfl
      calc matPow E (matPow V (lastCoord n ζ))
          = matPow Uinv (matPow U (matPow E (matPow V (lastCoord n ζ)))) := (hU_right _).symm
        _ = matPow Uinv (unitVecOne m) := by rw [h1]
        _ = unitVecOne m := matPow_unitVecOne Uinv
  · -- Part 2: Every w is E-equivalent to a canonical representative
    intro w
    let z := matPow U w
    let c : KUnit K := z ⟨n - 1, by omega⟩
    let t : Fin (m - n) → KUnit K := fun r => z ⟨n + r.val, by omega⟩
    let y : Fin n → KUnit K := fun j => if j.val + 1 = n then KUnit.one else z ⟨j.val, by omega⟩
    refine ⟨c, t, matPow V y, ?_⟩
    have hz : z = unitVecMul (matPow (snfDiag m n N) y) (packParams m n c t) := by
      funext i
      unfold unitVecMul
      rw [matPow_snfDiag N y i]
      by_cases h : i.val < n
      · simp only [dite_eq_left, h]
        by_cases hlast : i.val + 1 = n
        · simp only [hlast, ite_true, y, KUnit.zpow_one_base, KUnit.one_mul, packParams, c]
          exact congrArg z (Fin.ext (by simp; omega))
        · have hnotge : ¬ (n ≤ i.val) := by omega
          simp only [hlast, ite_false, y, packParams, hnotge, dite_false, KUnit.mul_one]
      · have hge : n ≤ i.val := by omega
        have hnotlast : ¬ (i.val + 1 = n) := by omega
        simp only [h, dite_false, KUnit.one_mul, packParams, hnotlast, hge, dite_true, t]
        exact congrArg z (Fin.ext (by simp; omega))
    calc w = matPow Uinv z := (hU_right w).symm
      _ = matPow Uinv (unitVecMul (matPow U (matPow E (matPow V y))) (packParams m n c t)) := by
            rw [hUEV y, ← hz]
      _ = unitVecMul (matPow Uinv (matPow U (matPow E (matPow V y)))) (matPow Uinv (packParams m n c t)) :=
            matPow_unitVecMul Uinv _ _
      _ = unitVecMul (matPow E (matPow V y)) (matPow Uinv (packParams m n c t)) := by rw [hU_right]
  · -- Part 3: Equivalence of canonical representatives
    intro c₁ c₂ t₁ t₂
    constructor
    · rintro ⟨d, hd⟩
      let y := matPow Vinv d
      have hyd : matPow V y = d := hV_left d
      have hUeq : packParams m n c₂ t₂ = unitVecMul (matPow (snfDiag m n N) y) (packParams m n c₁ t₁) := by
        calc packParams m n c₂ t₂
            = matPow U (matPow Uinv (packParams m n c₂ t₂)) := (hU_left _).symm
          _ = matPow U (unitVecMul (matPow E (matPow V y)) (matPow Uinv (packParams m n c₁ t₁))) := by
                rw [hd, hyd]
          _ = unitVecMul (matPow U (matPow E (matPow V y))) (matPow U (matPow Uinv (packParams m n c₁ t₁))) :=
                matPow_unitVecMul U _ _
          _ = unitVecMul (matPow (snfDiag m n N) y) (packParams m n c₁ t₁) := by rw [hUEV, hU_left]
      constructor
      · refine ⟨y ⟨n - 1, by omega⟩, ?_⟩
        have h1 := congrFun hUeq ⟨n - 1, by omega⟩
        unfold unitVecMul at h1
        rw [matPow_snfDiag N y ⟨n - 1, by omega⟩] at h1
        have hlt : n - 1 < n := by omega
        have heq : n - 1 + 1 = n := by omega
        simp only [packParams, dite_eq_left, hlt, heq, ite_true] at h1
        rw [KUnit.mul_comm] at h1
        exact h1
      · funext r
        have h1 := congrFun hUeq ⟨n + r.val, by omega⟩
        unfold unitVecMul at h1
        rw [matPow_snfDiag N y ⟨n + r.val, by omega⟩] at h1
        have hnotlt : ¬ (n + r.val < n) := by omega
        have hnotlast : ¬ (n + r.val + 1 = n) := by omega
        have hge : n ≤ n + r.val := by omega
        simp only [packParams, hnotlt, hnotlast, hge, dite_false, dite_true, KUnit.one_mul] at h1
        have hr : (⟨n + r.val - n, by omega⟩ : Fin (m - n)) = r := Fin.ext (by simp)
        rw [hr] at h1
        exact h1.symm
    · rintro ⟨⟨u, hu⟩, rfl⟩
      let y : Fin n → KUnit K := lastCoord n u
      refine ⟨matPow V y, ?_⟩
      have hUeq : packParams m n c₂ t₁ = unitVecMul (matPow (snfDiag m n N) y) (packParams m n c₁ t₁) := by
        funext i
        unfold unitVecMul
        rw [matPow_snfDiag N y i]
        by_cases h : i.val < n
        · simp only [dite_eq_left, h]
          by_cases hlast : i.val + 1 = n
          · simp only [hlast, ite_true, packParams, y, lastCoord, hu]
            exact KUnit.mul_comm c₁ (u.zpow N)
          · have hnotge : ¬ (n ≤ i.val) := by omega
            simp only [hlast, ite_false, packParams, hnotge, dite_false, y, lastCoord, KUnit.one_mul]
        · have hge : n ≤ i.val := by omega
          have hnotlast : ¬ (i.val + 1 = n) := by omega
          simp only [h, dite_false, packParams, hnotlast, hge, dite_true, KUnit.one_mul]
      calc matPow Uinv (packParams m n c₂ t₁)
          = matPow Uinv (unitVecMul (matPow U (matPow E (matPow V y))) (packParams m n c₁ t₁)) := by
              rw [hUEV y, ← hUeq]
        _ = unitVecMul (matPow Uinv (matPow U (matPow E (matPow V y)))) (matPow Uinv (packParams m n c₁ t₁)) :=
              matPow_unitVecMul Uinv _ _
        _ = unitVecMul (matPow E (matPow V y)) (matPow Uinv (packParams m n c₁ t₁)) := by rw [hU_right]

/-! ### Universal Diagonal Automorphism Theorem for Strongly Connected Digraphs -/

/-- Directed path of length `L` from `u` to `v` in digraph `G`. -/
inductive DirPath {n : Nat} (G : Fin n → Fin n → Prop) : Nat → Fin n → Fin n → Prop where
  | nil (u : Fin n) : DirPath G 0 u u
  | cons {L : Nat} {u v w : Fin n} : G u v → DirPath G L v w → DirPath G (L + 1) u w

/-- A diagonal automorphism of `G` satisfies `x v = (x u)^2` on every arrow `u → v`. -/
def IsDiagAut {n : Nat} (G : Fin n → Fin n → Prop) (x : Fin n → KUnit K) : Prop :=
  ∀ u v : Fin n, G u v → x v = (x u).mul (x u)

theorem diagAut_along_path {n : Nat} {G : Fin n → Fin n → Prop} {x : Fin n → KUnit K}
    (hx : IsDiagAut G x) {L : Nat} {u v : Fin n} (hpath : DirPath G L u v) :
    x v = (x u).npow (2 ^ L) := by
  induction hpath with
  | nil u =>
    simp [Nat.pow_zero, KUnit.npow_one]
  | @cons L u v w huv _ ih =>
    rw [ih, hx u v huv]
    have hsq : (x u).mul (x u) = (x u).npow 2 := by
      show (x u).mul (x u) = ((KUnit.one.mul (x u)).mul (x u))
      rw [KUnit.one_mul]
    rw [hsq, ← KUnit.npow_mul, Nat.pow_succ, Nat.mul_comm]

theorem diagAut_cycle_order {n : Nat} {G : Fin n → Fin n → Prop} {x : Fin n → KUnit K}
    (hx : IsDiagAut G x) {L : Nat} {v0 : Fin n} (hcyc : DirPath G L v0 v0) :
    (x v0).npow (2 ^ L - 1) = KUnit.one := by
  have h1 := diagAut_along_path hx hcyc
  have hpow_ge : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
  have hsplit : 2 ^ L = (2 ^ L - 1) + 1 := by omega
  rw [hsplit, KUnit.npow_add, KUnit.npow_one] at h1
  -- h1 : x v0 = ((x v0).npow (2^L - 1)).mul (x v0)
  have h2 := congrArg (fun z => z.mul (x v0).inv) h1
  rw [KUnit.mul_inv, KUnit.mul_assoc, KUnit.mul_inv, KUnit.mul_one] at h2
  exact h2.symm

/-- Classic Mersenne-order lemma: if `ζ^(2^a - 1) = 1` and `ζ^(2^b - 1) = 1`,
    then `ζ^(2^(gcd a b) - 1) = 1`. -/
theorem npow_mersenne_gcd (ζ : KUnit K) (a b : Nat)
    (ha : ζ.npow (2 ^ a - 1) = KUnit.one) (hb : ζ.npow (2 ^ b - 1) = KUnit.one) :
    ζ.npow (2 ^ Nat.gcd a b - 1) = KUnit.one := by
  -- Strong induction on a + b using Euclidean step
  suffices ∀ (s a b : Nat), a + b ≤ s →
      ζ.npow (2 ^ a - 1) = KUnit.one → ζ.npow (2 ^ b - 1) = KUnit.one →
      ζ.npow (2 ^ Nat.gcd a b - 1) = KUnit.one by
    exact this (a + b) a b (Nat.le_refl _) ha hb
  intro s
  induction s with
  | zero =>
    intro a b hsum ha _
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; exact ha
  | succ s ih =>
    intro a b hsum ha hb
    by_cases ha0 : a = 0
    · subst ha0; simp [Nat.gcd_zero_left]; exact hb
    · by_cases hb0 : b = 0
      · subst hb0; simp [Nat.gcd_zero_right]; exact ha
      · by_cases hle : b ≤ a
        · -- Step: (2^a - 1) = 2^(a-b)*(2^b - 1) + (2^(a-b) - 1)
          have hsub : ζ.npow (2 ^ (a - b) - 1) = KUnit.one := by
            have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
            have h2 : 1 ≤ 2 ^ (a - b) := Nat.one_le_pow (a - b) 2 (by omega)
            have hpow : 2 ^ a = 2 ^ (a - b) * 2 ^ b := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hle]
            have heq : 2 ^ a - 1 = (2 ^ b - 1) * 2 ^ (a - b) + (2 ^ (a - b) - 1) := by
              have hmul : (2 ^ b - 1) * 2 ^ (a - b) + 2 ^ (a - b) = 2 ^ b * 2 ^ (a - b) := by
                rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h1)]
              rw [Nat.mul_comm (2 ^ b)] at hmul
              omega
            rw [heq, KUnit.npow_add, KUnit.npow_mul, hb, KUnit.npow_one_base, KUnit.one_mul] at ha
            exact ha
          have hgcd : Nat.gcd a b = Nat.gcd (a - b) b := by
            have h1 : a = b + (a - b) := by omega
            calc Nat.gcd a b = Nat.gcd (b + (a - b)) b := by rw [← h1]
              _ = Nat.gcd (a - b) b := Nat.gcd_self_add_left b (a - b)
          rw [hgcd]
          exact ih (a - b) b (by omega) hsub hb
        · have hle' : a ≤ b := by omega
          rw [Nat.gcd_comm]
          have hsub : ζ.npow (2 ^ (b - a) - 1) = KUnit.one := by
            have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
            have h2 : 1 ≤ 2 ^ (b - a) := Nat.one_le_pow (b - a) 2 (by omega)
            have hpow : 2 ^ b = 2 ^ (b - a) * 2 ^ a := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hle']
            have heq : 2 ^ b - 1 = (2 ^ a - 1) * 2 ^ (b - a) + (2 ^ (b - a) - 1) := by
              have hmul : (2 ^ a - 1) * 2 ^ (b - a) + 2 ^ (b - a) = 2 ^ a * 2 ^ (b - a) := by
                rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h1)]
              rw [Nat.mul_comm (2 ^ a)] at hmul
              omega
            rw [heq, KUnit.npow_add, KUnit.npow_mul, ha, KUnit.npow_one_base, KUnit.one_mul] at hb
            exact hb
          have hgcd : Nat.gcd b a = Nat.gcd (b - a) a := by
            have h1 : b = a + (b - a) := by omega
            calc Nat.gcd b a = Nat.gcd (a + (b - a)) a := by rw [← h1]
              _ = Nat.gcd (b - a) a := Nat.gcd_self_add_left a (b - a)
          rw [hgcd]
          exact ih (b - a) a (by omega) hsub ha

/-- Theorem 5b (Universal Diagonal Automorphism Theorem for Strongly Connected Digraphs):
    If `G` is strongly connected with periodic `d`-coloring `col` and two directed cycles
    at `v0` of lengths `L₁, L₂` with `gcd(L₁, L₂) = d`, then over EVERY field `K`:
    (1) Every diagonal automorphism `x` satisfies `(x v0)^(2^d - 1) = 1`;
    (2) Every `ζ ∈ μ_{2^d - 1}(K)` yields a diagonal automorphism `v ↦ ζ^(2^(col v))`;
    (3) When `d = 1` (aperiodic), the diagonal automorphism group is trivial (`x v = 1` for all `v`). -/
theorem diag_aut_cyclic_of_stronglyConnected {n d : Nat}
    (G : Fin n → Fin n → Prop) (v0 : Fin n)
    (hreach : ∀ v : Fin n, ∃ L : Nat, DirPath G L v0 v)
    (col : Fin n → Fin d) (hcol : ∀ u v, G u v → (col u + 1) % d = col v)
    (L1 L2 : Nat)
    (hcyc1 : DirPath G L1 v0 v0) (hcyc2 : DirPath G L2 v0 v0)
    (hgcd : Nat.gcd L1 L2 = d) :
    (∀ x : Fin n → KUnit K, IsDiagAut G x → (x v0).npow (2 ^ d - 1) = KUnit.one) ∧
    (∀ ζ : KUnit K, ζ.npow (2 ^ d - 1) = KUnit.one →
      IsDiagAut G (fun v => ζ.npow (2 ^ (col v).val))) ∧
    (d = 1 → ∀ x : Fin n → KUnit K, IsDiagAut G x → ∀ v : Fin n, x v = KUnit.one) := by
  have h1 : ∀ x : Fin n → KUnit K, IsDiagAut G x → (x v0).npow (2 ^ d - 1) = KUnit.one := by
    intro x hx
    rw [← hgcd]
    exact npow_mersenne_gcd (x v0) L1 L2 (diagAut_cycle_order hx hcyc1) (diagAut_cycle_order hx hcyc2)
  refine ⟨h1, ?_, ?_⟩
  · intro ζ hζ u v huv
    dsimp only
    have hstep : (col u + 1) % d = col v := hcol u v huv
    have hsq : (ζ.npow (2 ^ (col u).val)).mul (ζ.npow (2 ^ (col u).val)) =
               ζ.npow (2 ^ ((col u).val + 1)) := by
      rw [← KUnit.npow_add, Nat.pow_succ, Nat.mul_two]
    rw [hsq]
    by_cases hlt : (col u).val + 1 < d
    · have heq : (col v).val = (col u).val + 1 := by
        rw [← hstep, Nat.mod_eq_of_lt hlt]
      rw [heq]
    · have heqd : (col u).val + 1 = d := by have := (col u).isLt; omega
      have hcv0 : (col v).val = 0 := by rw [← hstep, heqd, Nat.mod_self]
      rw [heqd, hcv0, Nat.pow_zero, KUnit.npow_one]
      have hpow_ge : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      have hsplit : 2 ^ d = (2 ^ d - 1) + 1 := by omega
      rw [hsplit, KUnit.npow_add, hζ, KUnit.one_mul, KUnit.npow_one]
  · intro hd1 x hx v
    have hv0 : x v0 = KUnit.one := by
      have h := h1 x hx
      rw [hd1] at h
      simpa [KUnit.npow_one] using h
    rcases hreach v with ⟨L, hpath⟩
    rw [diagAut_along_path hx hpath, hv0, KUnit.npow_one_base]

/-! ## Part 6: Complete Explicit 4-Dimensional Classification (Families I, II, III) -/

/-- Helper: build an integer matrix from a `List (List Int)`. -/
def matFromList {p q : Nat} (rows : List (List Int)) : Fin p → Fin q → Int :=
  fun i j => ((rows.getD i.val []).getD j.val 0)

/-- Incidence-exponent matrix `E_Γ` of a list of directed edges `edges : List (Fin 4 × Fin 4)`. -/
def edgeExpMat (edges : List (Fin 4 × Fin 4)) : Fin edges.length → Fin 4 → Int :=
  fun e v =>
    let uv := edges.get e
    (if uv.1 = v then (2 : Int) else 0) - (if uv.2 = v then (1 : Int) else 0)

/-- Decidable check for integer matrix equality. -/
abbrev intMatEq {p q : Nat} (A B : Fin p → Fin q → Int) : Prop :=
  ∀ i : Fin p, ∀ j : Fin q, A i j = B i j

theorem intMatEq_to_eq {p q : Nat} {A B : Fin p → Fin q → Int} (h : intMatEq A B) : A = B := by
  funext i j; exact h i j

/-! ### Family I (Period 4): The Directed 4-Cycle `C_4` -/

def edgesC4 : List (Fin 4 × Fin 4) := [(0,1), (1,2), (2,3), (3,0)]
def E_C4 : Fin 4 → Fin 4 → Int := edgeExpMat edgesC4
def U_C4 : Fin 4 → Fin 4 → Int := matFromList [[0,0,0,-1],[-1,0,0,-2],[-2,-1,0,-4],[4,2,1,8]]
def Uinv_C4 : Fin 4 → Fin 4 → Int := matFromList [[2,-1,0,0],[0,2,-1,0],[0,0,2,1],[-1,0,0,0]]
def V_C4 : Fin 4 → Fin 4 → Int := matFromList [[1,0,0,2],[0,1,0,4],[0,0,1,8],[0,0,0,1]]
def Vinv_C4 : Fin 4 → Fin 4 → Int := matFromList [[1,0,0,-2],[0,1,0,-4],[0,0,1,-8],[0,0,0,1]]

private theorem hC4_UU : intMatEq (intMatMul U_C4 Uinv_C4) (intMatId 4) := by decide
private theorem hC4_UinvU : intMatEq (intMatMul Uinv_C4 U_C4) (intMatId 4) := by decide
private theorem hC4_VV : intMatEq (intMatMul V_C4 Vinv_C4) (intMatId 4) := by decide
private theorem hC4_VinvV : intMatEq (intMatMul Vinv_C4 V_C4) (intMatId 4) := by decide
private theorem hC4_SNF : intMatEq (intMatMul U_C4 (intMatMul E_C4 V_C4)) (snfDiag 4 4 15) := by decide

/-- Theorem 6.1a (SNF Moduli for `C_4` over any field `K`):
    `D(K) ≅ μ_15(K)` and diagonal orbits are in exact bijection with `K^\times / (K^\times)^15`. -/
theorem classification_C4_diagonal :
    (∀ x : Fin 4 → KUnit K,
      matPow E_C4 x = unitVecOne 4 ↔ ∃ ζ : KUnit K, ζ.zpow 15 = KUnit.one ∧ x = matPow V_C4 (lastCoord 4 ζ)) ∧
    (∀ w : Fin 4 → KUnit K, ∃ (c : KUnit K) (t : Fin 0 → KUnit K) (d : Fin 4 → KUnit K),
      w = unitVecMul (matPow E_C4 d) (matPow Uinv_C4 (packParams 4 4 c t))) ∧
    (∀ (c₁ c₂ : KUnit K) (t₁ t₂ : Fin 0 → KUnit K),
      (∃ d : Fin 4 → KUnit K,
        matPow Uinv_C4 (packParams 4 4 c₂ t₂) = unitVecMul (matPow E_C4 d) (matPow Uinv_C4 (packParams 4 4 c₁ t₁))) ↔
      (∃ u : KUnit K, c₂ = c₁.mul (u.zpow 15)) ∧ t₁ = t₂) :=
  snf_diagonal_orbit_theorem (Nat.le_refl 4) (by omega) 15 E_C4 U_C4 Uinv_C4 V_C4 Vinv_C4
    (intMatEq_to_eq hC4_UU) (intMatEq_to_eq hC4_UinvU)
    (intMatEq_to_eq hC4_VV) (intMatEq_to_eq hC4_VinvV) (intMatEq_to_eq hC4_SNF)

/-- Canonical structure matrix `M_{C_4}(c)` for `C_4`: `e_0^2 = e_1, e_1^2 = e_2, e_2^2 = e_3, e_3^2 = c e_0`. -/
def matC4 (c : KUnit K) : Mat K 4 :=
  fun j i =>
    match j.val, i.val with
    | 1, 0 => 𝟏
    | 2, 1 => 𝟏
    | 3, 2 => 𝟏
    | 0, 3 => c.val
    | _, _ => 𝟎

theorem isPerfect_matC4 (c : KUnit K) : IsPerfect (matC4 c) := by
  intro y
  refine ⟨fun i => match i.val with
    | 0 => y 1 | 1 => y 2 | 2 => y 3 | _ => y 0 ⊠ c.inv.val, fun j => ?_⟩
  rcases j with ⟨jv, hjv⟩
  match jv with
  | 0 =>
    show y 0 = ((((𝟎 ⊞ (y 1 ⊠ 𝟎)) ⊞ (y 2 ⊠ 𝟎)) ⊞ (y 3 ⊠ 𝟎)) ⊞ ((y 0 ⊠ c.inv.val) ⊠ c.val))
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, KField.zero_add, KField.mul_assoc]
    show y 0 = y 0 ⊠ (c.val⁻¹ ⊠ c.val)
    rw [inv_mul_cancel c.ne_zero, mul_one]
  | 1 =>
    show y 1 = ((((𝟎 ⊞ (y 1 ⊠ 𝟏)) ⊞ (y 2 ⊠ 𝟎)) ⊞ (y 3 ⊠ 𝟎)) ⊞ ((y 0 ⊠ c.inv.val) ⊠ 𝟎))
    rw [mul_one, mul_zero, mul_zero, mul_zero, KField.zero_add, add_zero, add_zero, add_zero]
  | 2 =>
    show y 2 = ((((𝟎 ⊞ (y 1 ⊠ 𝟎)) ⊞ (y 2 ⊠ 𝟏)) ⊞ (y 3 ⊠ 𝟎)) ⊞ ((y 0 ⊠ c.inv.val) ⊠ 𝟎))
    rw [mul_zero, mul_one, mul_zero, mul_zero, add_zero, add_zero, add_zero, KField.zero_add]
  | 3 =>
    show y 3 = ((((𝟎 ⊞ (y 1 ⊠ 𝟎)) ⊞ (y 2 ⊠ 𝟎)) ⊞ (y 3 ⊠ 𝟏)) ⊞ ((y 0 ⊠ c.inv.val) ⊠ 𝟎))
    rw [mul_zero, mul_zero, mul_one, mul_zero, add_zero, add_zero, add_zero, KField.zero_add]

theorem isSimple_matC4 (c : KUnit K) : IsSimple (matC4 c) := by
  rw [simple_iff_perfect_and_stronglyConnected (by omega)]
  refine ⟨isPerfect_matC4 c, ?_⟩
  have h01 : supportGraph (matC4 c) 0 1 := KField.zero_ne_one.symm
  have h12 : supportGraph (matC4 c) 1 2 := KField.zero_ne_one.symm
  have h23 : supportGraph (matC4 c) 2 3 := KField.zero_ne_one.symm
  have h30 : supportGraph (matC4 c) 3 0 := c.ne_zero
  have r0 : ∀ j : Fin 4, Reachable (supportGraph (matC4 c)) 0 j := by
    intro j; rcases j with ⟨jv, hjv⟩
    match jv with
    | 0 => exact Reachable.refl 0
    | 1 => exact Reachable.step (Reachable.refl 0) h01
    | 2 => exact Reachable.step (Reachable.step (Reachable.refl 0) h01) h12
    | 3 => exact Reachable.step (Reachable.step (Reachable.step (Reachable.refl 0) h01) h12) h23
  have r_to0 : ∀ i : Fin 4, Reachable (supportGraph (matC4 c)) i 0 := by
    intro i; rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => exact Reachable.refl 0
    | 1 => exact Reachable.step (Reachable.step (Reachable.step (Reachable.refl 1) h12) h23) h30
    | 2 => exact Reachable.step (Reachable.step (Reachable.refl 2) h23) h30
    | 3 => exact Reachable.step (Reachable.refl 3) h30
  have htrans : ∀ {a b d : Fin 4}, Reachable (supportGraph (matC4 c)) a b →
      Reachable (supportGraph (matC4 c)) b d → Reachable (supportGraph (matC4 c)) a d := by
    intro a b d hab hbd
    induction hbd with
    | refl => exact hab
    | step _ hstep ih => exact Reachable.step ih hstep
  intro i j
  exact htrans (r_to0 i) (r0 j)

/-- Theorem 6.1b (Complete Isomorphism Criterion for `C_4` over ANY field `K`):
    `M_{C_4}(c₁) ≅ M_{C_4}(c₂)` iff `c₂ ≡ c₁^(2^r) (mod (K^\times)^15)` for some `r ∈ {0, 1, 2, 3}`. -/
theorem iso_matC4_iff (c₁ c₂ : KUnit K) :
    Nonempty (EvoIso (matC4 c₁) (matC4 c₂)) ↔
    (∃ u : KUnit K, c₂ = c₁.mul (u.zpow 15)) ∨
    (∃ u : KUnit K, c₂ = (c₁.npow 2).mul (u.zpow 15)) ∨
    (∃ u : KUnit K, c₂ = (c₁.npow 4).mul (u.zpow 15)) ∨
    (∃ u : KUnit K, c₂ = (c₁.npow 8).mul (u.zpow 15)) := by
  rw [perfect_iso_iff_monomial (isPerfect_matC4 c₂)]
  -- Helper: check the 4 cyclic shifts of C_4
  have hpow15 : ∀ x : KUnit K, x.zpow 15 = x.npow 15 := fun _ => rfl
  constructor
  · rintro ⟨σ, d, hM⟩
    -- σ must preserve edges of C_4: 0→1, 1→2, 2→3, 3→0
    have hedge : ∀ i j : Fin 4, matC4 c₁ j i ≠ 𝟎 → matC4 c₂ (σ.toFun j) (σ.toFun i) ≠ 𝟎 := by
      intro i j hij
      rw [hM i j]
      exact mul_ne_zero (mul_ne_zero (d j).inv.ne_zero (mul_ne_zero (d i).ne_zero (d i).ne_zero)) hij
    have h01 := hedge 0 1 KField.zero_ne_one.symm
    have h12 := hedge 1 2 KField.zero_ne_one.symm
    have h23 := hedge 2 3 KField.zero_ne_one.symm
    have h30 := hedge 3 0 c₁.ne_zero
    -- Extract scalar equations from hM:
    -- Let a_r = matC4 c2 (σ (r+1)) (σ r) = (d (r+1))⁻¹ * (d r)^2 * (matC4 c1 (r+1) r)
    -- Product a_0^8 * a_1^4 * a_2^2 * a_3 = (d 0)^15 * c1!
    have hinv_calc : ∀ (w0 w1 w2 w3 : KUnit K),
        w0.val = (d 1).inv.val ⊠ ((d 0).val ⊠ (d 0).val) →
        w1.val = (d 2).inv.val ⊠ ((d 1).val ⊠ (d 1).val) →
        w2.val = (d 3).inv.val ⊠ ((d 2).val ⊠ (d 2).val) →
        w3.val = (d 0).inv.val ⊠ ((d 3).val ⊠ (d 3).val) ⊠ c₁.val →
        (((w0.npow 8).mul (w1.npow 4)).mul (w2.npow 2)).mul w3 = c₁.mul ((d 0).zpow 15) := by
      intro w0 w1 w2 w3 hw0 hw1 hw2 hw3
      have hnp2 : ∀ x : KUnit K, (x.npow 2).val = x.val ⊠ x.val := fun x => by
        show (KUnit.one.mul x).val ⊠ x.val = x.val ⊠ x.val; rw [KUnit.one_mul]
      have hmul_val : ∀ x y : KUnit K, (x.mul y).val = x.val ⊠ y.val := fun _ _ => rfl
      have ew0 : w0 = (d 1).inv.mul ((d 0).npow 2) := KUnit.ext (by rw [hw0, hmul_val, hnp2])
      have ew1 : w1 = (d 2).inv.mul ((d 1).npow 2) := KUnit.ext (by rw [hw1, hmul_val, hnp2])
      have ew2 : w2 = (d 3).inv.mul ((d 2).npow 2) := KUnit.ext (by rw [hw2, hmul_val, hnp2])
      have ew3 : w3 = ((d 0).inv.mul ((d 3).npow 2)).mul c₁ := KUnit.ext (by rw [hw3, hmul_val, hmul_val, hnp2])
      rw [ew0, ew1, ew2, ew3]
      -- Simplify using zpow laws!
      have h2 : ∀ x : KUnit K, x.npow 2 = x.zpow 2 := fun _ => rfl
      have h4 : ∀ x : KUnit K, x.npow 4 = x.zpow 4 := fun _ => rfl
      have h8 : ∀ x : KUnit K, x.npow 8 = x.zpow 8 := fun _ => rfl
      have hinv : ∀ x : KUnit K, x.inv = x.zpow (-1) := fun x => (KUnit.zpow_neg_one x).symm
      rw [hinv, hinv, hinv, hinv, h2, h2, h2, h2, h8, h4, h2]
      rw [KUnit.zpow_mul_base, KUnit.zpow_mul_base, KUnit.zpow_mul_base]
      rw [← KUnit.zpow_mul, ← KUnit.zpow_mul, ← KUnit.zpow_mul, ← KUnit.zpow_mul, ← KUnit.zpow_mul, ← KUnit.zpow_mul]
      have hd1 : ((d 1).zpow (-1 * 8)).mul ((d 1).zpow (2 * 4)) = KUnit.one := by
        rw [← KUnit.zpow_add]; rfl
      have hd2 : ((d 2).zpow (-1 * 4)).mul ((d 2).zpow (2 * 2)) = KUnit.one := by
        rw [← KUnit.zpow_add]; rfl
      have hd3 : ((d 3).zpow (-1 * 2)).mul ((d 3).zpow 2) = KUnit.one := by
        rw [← KUnit.zpow_add]; rfl
      have hd0 : ((d 0).zpow (2 * 8)).mul ((d 0).zpow (-1)) = (d 0).zpow 15 := by
        rw [← KUnit.zpow_add]; rfl
      have hrearr :
          (((((d 1).zpow (-1 * 8)).mul ((d 0).zpow (2 * 8))).mul
            (((d 2).zpow (-1 * 4)).mul ((d 1).zpow (2 * 4)))).mul
           (((d 3).zpow (-1 * 2)).mul ((d 2).zpow (2 * 2)))).mul
           ((((d 0).zpow (-1)).mul ((d 3).zpow 2)).mul c₁) =
          (((((d 1).zpow (-1 * 8)).mul ((d 1).zpow (2 * 4))).mul
            (((d 2).zpow (-1 * 4)).mul ((d 2).zpow (2 * 2)))).mul
           (((d 3).zpow (-1 * 2)).mul ((d 3).zpow 2))).mul
           ((((d 0).zpow (2 * 8)).mul ((d 0).zpow (-1))).mul c₁) := by
        -- Use a clean 4-pair rearrangement helper
        have hpair : ∀ a1 a2 b1 b2 e1 e2 f1 f2 g : KUnit K,
            (((a1.mul f1).mul (b1.mul a2)).mul (e1.mul b2)).mul ((f2.mul e2).mul g) =
            (((a1.mul a2).mul (b1.mul b2)).mul (e1.mul e2)).mul ((f1.mul f2).mul g) := by
          intro a1 a2 b1 b2 e1 e2 f1 f2 g
          have hswap : ∀ x y z w : KUnit K, (x.mul y).mul (z.mul w) = (x.mul z).mul (y.mul w) := by
            intro x y z w
            rw [KUnit.mul_assoc, ← KUnit.mul_assoc y, KUnit.mul_comm y z, KUnit.mul_assoc z, ← KUnit.mul_assoc]
          have h1 : (a1.mul f1).mul (b1.mul a2) = (a1.mul a2).mul (b1.mul f1) := by
            rw [KUnit.mul_comm b1 a2, hswap, KUnit.mul_comm f1 b1]
          have h2 : ((a1.mul a2).mul (b1.mul f1)).mul (e1.mul b2) =
                    ((a1.mul a2).mul (b1.mul b2)).mul (e1.mul f1) := by
            rw [KUnit.mul_assoc (a1.mul a2), KUnit.mul_comm e1 b2, hswap b1 f1 b2 e1,
                KUnit.mul_comm f1 e1, ← KUnit.mul_assoc]
          have h3 : (((a1.mul a2).mul (b1.mul b2)).mul (e1.mul f1)).mul ((f2.mul e2).mul g) =
                    (((a1.mul a2).mul (b1.mul b2)).mul (e1.mul e2)).mul ((f1.mul f2).mul g) := by
            rw [KUnit.mul_assoc ((a1.mul a2).mul (b1.mul b2)),
                ← KUnit.mul_assoc (e1.mul f1) (f2.mul e2) g,
                KUnit.mul_comm f2 e2, hswap e1 f1 e2 f2,
                KUnit.mul_assoc (e1.mul e2), ← KUnit.mul_assoc]
          rw [h1, h2, h3]
        exact hpair _ _ _ _ _ _ _ _ _
      rw [hrearr, hd1, hd2, hd3, hd0, KUnit.one_mul, KUnit.one_mul, KUnit.one_mul, KUnit.mul_comm]
    -- Now case split on σ(0) ∈ {0, 1, 2, 3}: each fixes σ(1), σ(2), σ(3) uniquely!
    have hstep : ∀ a b : Fin 4, matC4 c₂ b a ≠ 𝟎 → b.val = (a.val + 1) % 4 := by
      intro a b hab
      rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
      match av, bv with
      | 0, 1 => rfl | 1, 2 => rfl | 2, 3 => rfl | 3, 0 => simp
      | 0, 0 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 3 | 2, 0 | 2, 1 | 2, 2 | 3, 1 | 3, 2 | 3, 3 =>
        exact absurd rfl hab
    have hs1 := hstep _ _ h01
    have hs2 := hstep _ _ h12
    have hs3 := hstep _ _ h23
    have hm0 := hM 0 1; rw [show matC4 c₁ 1 0 = 𝟏 from rfl, mul_one] at hm0
    have hm1 := hM 1 2; rw [show matC4 c₁ 2 1 = 𝟏 from rfl, mul_one] at hm1
    have hm2 := hM 2 3; rw [show matC4 c₁ 3 2 = 𝟏 from rfl, mul_one] at hm2
    have hm3 := hM 3 0; rw [show matC4 c₁ 0 3 = c₁.val from rfl] at hm3
    rcases hσ0 : σ.toFun 0 with ⟨v0, hv0⟩
    match v0 with
    | 0 =>
      have e0 : σ.toFun 0 = 0 := Fin.ext (by simp [hσ0])
      have e1 : σ.toFun 1 = 1 := Fin.ext (by rw [hs1, e0]; rfl)
      have e2 : σ.toFun 2 = 2 := Fin.ext (by rw [hs2, e1]; rfl)
      have e3 : σ.toFun 3 = 3 := Fin.ext (by rw [hs3, e2]; rfl)
      rw [e0, e1] at hm0; rw [e1, e2] at hm1; rw [e2, e3] at hm2; rw [e3, e0] at hm3
      have hc := hinv_calc KUnit.one KUnit.one KUnit.one c₂ hm0 hm1 hm2 hm3
      simp only [KUnit.npow_one_base, KUnit.one_mul] at hc
      exact Or.inl ⟨d 0, hc⟩
    | 1 =>
      have e0 : σ.toFun 0 = 1 := Fin.ext (by simp [hσ0])
      have e1 : σ.toFun 1 = 2 := Fin.ext (by rw [hs1, e0]; rfl)
      have e2 : σ.toFun 2 = 3 := Fin.ext (by rw [hs2, e1]; rfl)
      have e3 : σ.toFun 3 = 0 := Fin.ext (by rw [hs3, e2]; rfl)
      rw [e0, e1] at hm0; rw [e1, e2] at hm1; rw [e2, e3] at hm2; rw [e3, e0] at hm3
      have hc := hinv_calc KUnit.one KUnit.one c₂ KUnit.one hm0 hm1 hm2 hm3
      simp only [KUnit.npow_one_base, KUnit.one_mul, KUnit.mul_one] at hc
      -- hc : c₂^2 = c₁ * (d 0)^15 => c₂ = c₂^16 / c₂^15 = (c₂^2)^8 * c₂^(-15) = c₁^8 * ((d 0)^8 * c₂⁻¹)^15!
      right; right; right
      refine ⟨((d 0).npow 8).mul c₂.inv, ?_⟩
      have h16 : c₂.npow 16 = c₂.mul (c₂.npow 15) := by
        rw [show (16 : Nat) = 1 + 15 from rfl, KUnit.npow_add, KUnit.npow_one]
      have h28 : (c₂.npow 2).npow 8 = c₂.npow 16 := (KUnit.npow_mul c₂ 2 8).symm
      have h8 := congrArg (fun z => z.npow 8) hc
      rw [h28, h16, KUnit.npow_mul_base] at h8
      have hcancel := congrArg (fun z => z.mul (c₂.inv.npow 15)) h8
      rw [KUnit.mul_assoc c₂, ← KUnit.npow_mul_base, KUnit.mul_inv, KUnit.npow_one_base, KUnit.mul_one] at hcancel
      calc c₂ = ((c₁.npow 8).mul (((d 0).zpow 15).npow 8)).mul (c₂.inv.npow 15) := hcancel
        _ = (c₁.npow 8).mul ((((d 0).npow 15).npow 8).mul (c₂.inv.npow 15)) := by rw [KUnit.mul_assoc, hpow15]
        _ = (c₁.npow 8).mul ((((d 0).npow 8).mul c₂.inv).zpow 15) := by
              rw [hpow15, KUnit.npow_mul_base, ← KUnit.npow_mul, ← KUnit.npow_mul, Nat.mul_comm 15 8]
    | 2 =>
      have e0 : σ.toFun 0 = 2 := Fin.ext (by simp [hσ0])
      have e1 : σ.toFun 1 = 3 := Fin.ext (by rw [hs1, e0]; rfl)
      have e2 : σ.toFun 2 = 0 := Fin.ext (by rw [hs2, e1]; rfl)
      have e3 : σ.toFun 3 = 1 := Fin.ext (by rw [hs3, e2]; rfl)
      rw [e0, e1] at hm0; rw [e1, e2] at hm1; rw [e2, e3] at hm2; rw [e3, e0] at hm3
      have hc := hinv_calc KUnit.one c₂ KUnit.one KUnit.one hm0 hm1 hm2 hm3
      simp only [KUnit.npow_one_base, KUnit.one_mul, KUnit.mul_one] at hc
      right; right; left
      refine ⟨((d 0).npow 4).mul c₂.inv, ?_⟩
      have h16 : c₂.npow 16 = c₂.mul (c₂.npow 15) := by
        rw [show (16 : Nat) = 1 + 15 from rfl, KUnit.npow_add, KUnit.npow_one]
      have h44 : (c₂.npow 4).npow 4 = c₂.npow 16 := (KUnit.npow_mul c₂ 4 4).symm
      have h4 := congrArg (fun z => z.npow 4) hc
      rw [h44, h16, KUnit.npow_mul_base] at h4
      have hcancel := congrArg (fun z => z.mul (c₂.inv.npow 15)) h4
      rw [KUnit.mul_assoc c₂, ← KUnit.npow_mul_base, KUnit.mul_inv, KUnit.npow_one_base, KUnit.mul_one] at hcancel
      calc c₂ = ((c₁.npow 4).mul (((d 0).zpow 15).npow 4)).mul (c₂.inv.npow 15) := hcancel
        _ = (c₁.npow 4).mul ((((d 0).npow 15).npow 4).mul (c₂.inv.npow 15)) := by rw [KUnit.mul_assoc, hpow15]
        _ = (c₁.npow 4).mul ((((d 0).npow 4).mul c₂.inv).zpow 15) := by
              rw [hpow15, KUnit.npow_mul_base, ← KUnit.npow_mul, ← KUnit.npow_mul, Nat.mul_comm 15 4]
    | 3 =>
      have e0 : σ.toFun 0 = 3 := Fin.ext (by simp [hσ0])
      have e1 : σ.toFun 1 = 0 := Fin.ext (by rw [hs1, e0]; rfl)
      have e2 : σ.toFun 2 = 1 := Fin.ext (by rw [hs2, e1]; rfl)
      have e3 : σ.toFun 3 = 2 := Fin.ext (by rw [hs3, e2]; rfl)
      rw [e0, e1] at hm0; rw [e1, e2] at hm1; rw [e2, e3] at hm2; rw [e3, e0] at hm3
      have hc := hinv_calc c₂ KUnit.one KUnit.one KUnit.one hm0 hm1 hm2 hm3
      simp only [KUnit.npow_one_base, KUnit.mul_one] at hc
      right; left
      refine ⟨((d 0).npow 2).mul c₂.inv, ?_⟩
      have h16 : c₂.npow 16 = c₂.mul (c₂.npow 15) := by
        rw [show (16 : Nat) = 1 + 15 from rfl, KUnit.npow_add, KUnit.npow_one]
      have h82 : (c₂.npow 8).npow 2 = c₂.npow 16 := (KUnit.npow_mul c₂ 8 2).symm
      have h2 := congrArg (fun z => z.npow 2) hc
      rw [h82, h16, KUnit.npow_mul_base] at h2
      have hcancel := congrArg (fun z => z.mul (c₂.inv.npow 15)) h2
      rw [KUnit.mul_assoc c₂, ← KUnit.npow_mul_base, KUnit.mul_inv, KUnit.npow_one_base, KUnit.mul_one] at hcancel
      calc c₂ = ((c₁.npow 2).mul (((d 0).zpow 15).npow 2)).mul (c₂.inv.npow 15) := hcancel
        _ = (c₁.npow 2).mul ((((d 0).npow 15).npow 2).mul (c₂.inv.npow 15)) := by rw [KUnit.mul_assoc, hpow15]
        _ = (c₁.npow 2).mul ((((d 0).npow 2).mul c₂.inv).zpow 15) := by
              rw [hpow15, KUnit.npow_mul_base, ← KUnit.npow_mul, ← KUnit.npow_mul, Nat.mul_comm 15 2]
  · -- Backward direction: construct explicit (σ, d) for each of the 4 cases
    have hdiag : ∀ (a b : KUnit K), (∃ u : KUnit K, b = a.mul (u.zpow 15)) →
        ∃ d : Fin 4 → KUnit K, ∀ i j : Fin 4,
          matC4 b j i = (d j).inv.val ⊠ ((d i).val ⊠ (d i).val) ⊠ matC4 a j i := by
      rintro a b ⟨u, rfl⟩
      refine ⟨fun i => match i.val with
        | 0 => u | 1 => u.npow 2 | 2 => u.npow 4 | _ => u.npow 8, fun i j => ?_⟩
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      match iv, jv with
      | 0, 1 =>
        show 𝟏 = ((u.npow 2).inv.val ⊠ (u.val ⊠ u.val)) ⊠ 𝟏
        have h : ((u.npow 2).inv.mul (u.mul u)).val = 𝟏 := by
          have : u.mul u = u.npow 2 := by show u.mul u = (KUnit.one.mul u).mul u; rw [KUnit.one_mul]
          rw [this, KUnit.inv_mul]; rfl
        rw [mul_one]; exact h.symm
      | 1, 2 =>
        show 𝟏 = ((u.npow 4).inv.val ⊠ ((u.npow 2).val ⊠ (u.npow 2).val)) ⊠ 𝟏
        have h : ((u.npow 4).inv.mul ((u.npow 2).mul (u.npow 2))).val = 𝟏 := by
          rw [← KUnit.npow_add, KUnit.inv_mul]; rfl
        rw [mul_one]; exact h.symm
      | 2, 3 =>
        show 𝟏 = ((u.npow 8).inv.val ⊠ ((u.npow 4).val ⊠ (u.npow 4).val)) ⊠ 𝟏
        have h : ((u.npow 8).inv.mul ((u.npow 4).mul (u.npow 4))).val = 𝟏 := by
          rw [← KUnit.npow_add, KUnit.inv_mul]; rfl
        rw [mul_one]; exact h.symm
      | 3, 0 =>
        show (a.mul (u.zpow 15)).val = (u.inv.val ⊠ ((u.npow 8).val ⊠ (u.npow 8).val)) ⊠ a.val
        have h : (u.inv.mul ((u.npow 8).mul (u.npow 8))).mul a = a.mul (u.zpow 15) := by
          rw [← KUnit.npow_add, show (8 + 8 : Nat) = 1 + 15 from rfl, KUnit.npow_add, KUnit.npow_one,
              ← KUnit.mul_assoc, KUnit.inv_mul, KUnit.one_mul, KUnit.mul_comm]; rfl
        exact (congrArg KUnit.val h).symm
      | 0, 0 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 3 | 2, 0 | 2, 1 | 2, 2 | 3, 1 | 3, 2 | 3, 3 =>
        show 𝟎 = _ ⊠ 𝟎; exact (mul_zero _).symm
    -- Cyclic shift by +1 maps matC4 a to matC4 (a^2):
    have hshift : ∀ a : KUnit K,
        ∃ (σ : FinEquiv 4) (d : Fin 4 → KUnit K), ∀ i j : Fin 4,
          matC4 (a.npow 2) (σ.toFun j) (σ.toFun i) = (d j).inv.val ⊠ ((d i).val ⊠ (d i).val) ⊠ matC4 a j i := by
      intro a
      let σ : FinEquiv 4 := {
        toFun := fun i => ⟨(i.val + 3) % 4, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
        left_inv := by decide
        right_inv := by decide
      }
      -- σ(0)=3, σ(1)=0, σ(2)=1, σ(3)=2. Want:
      -- (0→1): 3→0 has a^2 = d1⁻¹ d0^2 * 1
      -- (1→2): 0→1 has 1   = d2⁻¹ d1^2 * 1
      -- (2→3): 1→2 has 1   = d3⁻¹ d2^2 * 1
      -- (3→0): 2→3 has 1   = d0⁻¹ d3^2 * a
      -- Pick d0 = a, d1 = 1, d2 = 1, d3 = 1! Check:
      -- d1⁻¹ d0^2 = a^2; d2⁻¹ d1^2 = 1; d3⁻¹ d2^2 = 1; d0⁻¹ d3^2 * a = a⁻¹ * 1 * a = 1!
      refine ⟨σ, fun i => if i.val = 0 then a else KUnit.one, fun i j => ?_⟩
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      dsimp only [σ]
      match iv, jv with
      | 0, 1 =>
        show (a.npow 2).val = ((KUnit.one (K := K)).inv.val ⊠ (a.val ⊠ a.val)) ⊠ 𝟏
        have h : (KUnit.one (K := K)).inv.val = 𝟏 := one_inv
        rw [h, KField.one_mul, mul_one]; show (KUnit.one.mul a).val ⊠ a.val = a.val ⊠ a.val; rw [KUnit.one_mul]
      | 1, 2 =>
        show 𝟏 = ((KUnit.one (K := K)).inv.val ⊠ (𝟏 ⊠ 𝟏)) ⊠ 𝟏
        have h : (KUnit.one (K := K)).inv.val = 𝟏 := one_inv
        rw [h, mul_one, mul_one, mul_one]
      | 2, 3 =>
        show 𝟏 = ((KUnit.one (K := K)).inv.val ⊠ (𝟏 ⊠ 𝟏)) ⊠ 𝟏
        have h : (KUnit.one (K := K)).inv.val = 𝟏 := one_inv
        rw [h, mul_one, mul_one, mul_one]
      | 3, 0 =>
        show 𝟏 = (a.inv.val ⊠ (𝟏 ⊠ 𝟏)) ⊠ a.val
        rw [mul_one, mul_one]; exact (inv_mul_cancel a.ne_zero).symm
      | 0, 0 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 3 | 2, 0 | 2, 1 | 2, 2 | 3, 1 | 3, 2 | 3, 3 =>
        show 𝟎 = _ ⊠ 𝟎; exact (mul_zero _).symm
    -- Compose shift and diagonal scaling
    have hcomp : ∀ {A B C : Mat K 4},
        (∃ (σ : FinEquiv 4) (d : Fin 4 → KUnit K), ∀ i j, B (σ.toFun j) (σ.toFun i) = (d j).inv.val ⊠ ((d i).val ⊠ (d i).val) ⊠ A j i) →
        (∃ (τ : FinEquiv 4) (e : Fin 4 → KUnit K), ∀ i j, C (τ.toFun j) (τ.toFun i) = (e j).inv.val ⊠ ((e i).val ⊠ (e i).val) ⊠ B j i) →
        (∃ (ρ : FinEquiv 4) (f : Fin 4 → KUnit K), ∀ i j, C (ρ.toFun j) (ρ.toFun i) = (f j).inv.val ⊠ ((f i).val ⊠ (f i).val) ⊠ A j i) := by
      rintro A B C ⟨σ, d, hAB⟩ ⟨τ, e, hBC⟩
      refine ⟨⟨fun i => τ.toFun (σ.toFun i), fun i => σ.invFun (τ.invFun i),
               fun i => by rw [τ.left_inv, σ.left_inv],
               fun i => by rw [σ.right_inv, τ.right_inv]⟩,
              fun i => (e (σ.toFun i)).mul (d i), fun i j => ?_⟩
      dsimp only
      rw [hBC (σ.toFun i) (σ.toFun j), hAB i j]
      have hinv : ((e (σ.toFun j)).mul (d j)).inv.val = (e (σ.toFun j)).inv.val ⊠ (d j).inv.val :=
        mul_inv _ _ (e (σ.toFun j)).ne_zero (d j).ne_zero
      rw [hinv]
      show ((e (σ.toFun j)).inv.val ⊠ ((e (σ.toFun i)).val ⊠ (e (σ.toFun i)).val)) ⊠
           (((d j).inv.val ⊠ ((d i).val ⊠ (d i).val)) ⊠ A j i) =
           (((e (σ.toFun j)).inv.val ⊠ (d j).inv.val) ⊠
            (((e (σ.toFun i)).val ⊠ (d i).val) ⊠ ((e (σ.toFun i)).val ⊠ (d i).val))) ⊠ A j i
      rw [← KField.mul_assoc]
      congr 1
      have hsq : ((e (σ.toFun i)).val ⊠ (d i).val) ⊠ ((e (σ.toFun i)).val ⊠ (d i).val) =
                 ((e (σ.toFun i)).val ⊠ (e (σ.toFun i)).val) ⊠ ((d i).val ⊠ (d i).val) := by
        rw [KField.mul_assoc, ← KField.mul_assoc (d i).val, KField.mul_comm (d i).val (e (σ.toFun i)).val,
            KField.mul_assoc (e (σ.toFun i)).val, ← KField.mul_assoc]
      rw [hsq]
      have hswap4 : ∀ a b x y : K, (a ⊠ b) ⊠ (x ⊠ y) = (a ⊠ x) ⊠ (b ⊠ y) := by
        intro a b x y
        rw [KField.mul_assoc, ← KField.mul_assoc b, KField.mul_comm b x, KField.mul_assoc x, ← KField.mul_assoc]
      exact hswap4 _ _ _ _
    let idEquiv : FinEquiv 4 := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
    rintro (h0 | h1 | h2 | h3)
    · rcases hdiag c₁ c₂ h0 with ⟨d, hd⟩; exact ⟨idEquiv, d, hd⟩
    · rcases hdiag (c₁.npow 2) c₂ h1 with ⟨d, hd⟩
      exact hcomp (hshift c₁) ⟨idEquiv, d, hd⟩
    · rcases hdiag (c₁.npow 4) c₂ h2 with ⟨d, hd⟩
      have h4 : (c₁.npow 2).npow 2 = c₁.npow 4 := (KUnit.npow_mul c₁ 2 2).symm
      have hs2 := hcomp (hshift c₁) (hshift (c₁.npow 2))
      rw [h4] at hs2
      exact hcomp hs2 ⟨idEquiv, d, hd⟩
    · rcases hdiag (c₁.npow 8) c₂ h3 with ⟨d, hd⟩
      have h4 : (c₁.npow 2).npow 2 = c₁.npow 4 := (KUnit.npow_mul c₁ 2 2).symm
      have h8 : (c₁.npow 4).npow 2 = c₁.npow 8 := (KUnit.npow_mul c₁ 4 2).symm
      have hs2 := hcomp (hshift c₁) (hshift (c₁.npow 2))
      rw [h4] at hs2
      have hs3 := hcomp hs2 (hshift (c₁.npow 4))
      rw [h8] at hs3
      exact hcomp hs3 ⟨idEquiv, d, hd⟩

/-! ### Family II (Period 2): Exhaustive 6-Graph Enumeration & Exact Moduli Classification -/

/-- Bipartite `2 × 2`-block digraph encoded by `(aMask, bMask) : Fin 16 × Fin 16`
    where `A_{j,i}` is bit `2*j + i` of `aMask` (arrow `i → 2+j`) and
    `B_{j,i}` is bit `2*j + i` of `bMask` (arrow `2+i → j`). -/
def bipGraph (aMask bMask : Nat) : Fin 4 → Fin 4 → Bool :=
  fun u v =>
    if u.val < 2 && 2 ≤ v.val then ((aMask >>> (2 * (v.val - 2) + u.val)) &&& 1) == 1
    else if 2 ≤ u.val && v.val < 2 then ((bMask >>> (2 * v.val + (u.val - 2))) &&& 1) == 1
    else false

def isSC4Bool (G : Fin 4 → Fin 4 → Bool) : Bool :=
  -- 4-step reachability (boolean matrix power (I + G)^3 has all entries true)
  let step (R : Fin 4 → Fin 4 → Bool) : Fin 4 → Fin 4 → Bool :=
    fun i j => R i j || (R i 0 && G 0 j) || (R i 1 && G 1 j) || (R i 2 && G 2 j) || (R i 3 && G 3 j)
  let R0 : Fin 4 → Fin 4 → Bool := fun i j => decide (i = j)
  let R3 := step (step (step R0))
  R3 0 0 && R3 0 1 && R3 0 2 && R3 0 3 &&
  R3 1 0 && R3 1 1 && R3 1 2 && R3 1 3 &&
  R3 2 0 && R3 2 1 && R3 2 2 && R3 2 3 &&
  R3 3 0 && R3 3 1 && R3 3 2 && R3 3 3

def hasCC4Bool (G : Fin 4 → Fin 4 → Bool) : Bool :=
  perms4.any (fun p => G 0 (p.2 0) && G 1 (p.2 1) && G 2 (p.2 2) && G 3 (p.2 3))

def graphIso4Bool (G H : Fin 4 → Fin 4 → Bool) : Bool :=
  perms4.any (fun p =>
    (G 0 0 == H (p.2 0) (p.2 0)) && (G 0 1 == H (p.2 0) (p.2 1)) && (G 0 2 == H (p.2 0) (p.2 2)) && (G 0 3 == H (p.2 0) (p.2 3)) &&
    (G 1 0 == H (p.2 1) (p.2 0)) && (G 1 1 == H (p.2 1) (p.2 1)) && (G 1 2 == H (p.2 1) (p.2 2)) && (G 1 3 == H (p.2 1) (p.2 3)) &&
    (G 2 0 == H (p.2 2) (p.2 0)) && (G 2 1 == H (p.2 2) (p.2 1)) && (G 2 2 == H (p.2 2) (p.2 2)) && (G 2 3 == H (p.2 2) (p.2 3)) &&
    (G 3 0 == H (p.2 3) (p.2 0)) && (G 3 1 == H (p.2 3) (p.2 1)) && (G 3 2 == H (p.2 3) (p.2 2)) && (G 3 3 == H (p.2 3) (p.2 3)))

/-- The 6 canonical Period-2 strongly connected 4-vertex digraphs with a cycle cover
    (and NOT period 4, i.e., not isomorphic to `C_4`):
    `G21`: A=I, B=[[0,1],[1,1]] (5 edges)
    `G22`: A=[[1,1],[0,1]], B=[[0,1],[1,1]] (6 edges)
    `G23`: A=[[1,1],[0,1]], B=[[1,0],[1,1]] (6 edges)
    `G24`: A=I, B=[[1,1],[1,1]] (6 edges)
    `G25`: A=[[1,1],[0,1]], B=[[1,1],[1,1]] (7 edges)
    `G26`: A=[[1,1],[1,1]], B=[[1,1],[1,1]] (8 edges, K_{2,2}) -/
def G_C4_bip : Fin 4 → Fin 4 → Bool := bipGraph 9 6   -- A=I, B=[[0,1],[1,0]] (4-cycle!)
def G21 : Fin 4 → Fin 4 → Bool := bipGraph 9 14       -- A=[[1,0],[0,1]], B=[[0,1],[1,1]]
def G22 : Fin 4 → Fin 4 → Bool := bipGraph 11 14      -- A=[[1,1],[0,1]], B=[[0,1],[1,1]]
def G23 : Fin 4 → Fin 4 → Bool := bipGraph 11 13      -- A=[[1,1],[0,1]], B=[[1,0],[1,1]]
def G24 : Fin 4 → Fin 4 → Bool := bipGraph 9 15       -- A=[[1,0],[0,1]], B=[[1,1],[1,1]]
def G25 : Fin 4 → Fin 4 → Bool := bipGraph 11 15      -- A=[[1,1],[0,1]], B=[[1,1],[1,1]]
def G26 : Fin 4 → Fin 4 → Bool := bipGraph 15 15      -- A=[[1,1],[1,1]], B=[[1,1],[1,1]]

/-- Theorem 6.2a (Exhaustive Period-2 & Period-4 Bipartite Enumeration):
    Among ALL 256 bipartite `2 × 2`-block digraphs on 4 vertices, a graph is strongly connected
    with a cycle cover IF AND ONLY IF it is isomorphic to `C_4` or one of `G21, ..., G26`,
    and these 7 graphs are pairwise non-isomorphic! -/
theorem bipartite_4_exhaustive_classification :
    (∀ a : Fin 16, ∀ b : Fin 16,
      (isSC4Bool (bipGraph a.val b.val) && hasCC4Bool (bipGraph a.val b.val)) = true ↔
      (graphIso4Bool (bipGraph a.val b.val) G_C4_bip ||
       graphIso4Bool (bipGraph a.val b.val) G21 ||
       graphIso4Bool (bipGraph a.val b.val) G22 ||
       graphIso4Bool (bipGraph a.val b.val) G23 ||
       graphIso4Bool (bipGraph a.val b.val) G24 ||
       graphIso4Bool (bipGraph a.val b.val) G25 ||
       graphIso4Bool (bipGraph a.val b.val) G26) = true) ∧
    (graphIso4Bool G_C4_bip G21 = false ∧ graphIso4Bool G_C4_bip G22 = false ∧
     graphIso4Bool G_C4_bip G23 = false ∧ graphIso4Bool G_C4_bip G24 = false ∧
     graphIso4Bool G_C4_bip G25 = false ∧ graphIso4Bool G_C4_bip G26 = false ∧
     graphIso4Bool G21 G22 = false ∧ graphIso4Bool G21 G23 = false ∧
     graphIso4Bool G21 G24 = false ∧ graphIso4Bool G21 G25 = false ∧ graphIso4Bool G21 G26 = false ∧
     graphIso4Bool G22 G23 = false ∧ graphIso4Bool G22 G24 = false ∧
     graphIso4Bool G22 G25 = false ∧ graphIso4Bool G22 G26 = false ∧
     graphIso4Bool G23 G24 = false ∧ graphIso4Bool G23 G25 = false ∧ graphIso4Bool G23 G26 = false ∧
     graphIso4Bool G24 G25 = false ∧ graphIso4Bool G24 G26 = false ∧
     graphIso4Bool G25 G26 = false) := by
  decide

/-! #### Explicit SNF Decompositions `(1, 1, 1, 3)` for All 6 Period-2 Graphs `G21..G26` -/

def E_G21 : Fin 5 → Fin 4 → Int := edgeExpMat [(0,2),(1,3),(2,1),(3,0),(3,1)]
def U_G21 : Fin 5 → Fin 5 → Int := matFromList [[0,0,0,-1,0],[0,0,-1,0,0],[-1,0,0,-2,0],[0,1,0,0,2],[-2,2,-1,-4,5]]
def Uinv_G21 : Fin 5 → Fin 5 → Int := matFromList [[2,0,-1,0,0],[0,2,4,5,-2],[0,-1,0,0,0],[-1,0,0,0,0],[0,-1,-2,-2,1]]
def V_G21 : Fin 4 → Fin 4 → Int := matFromList [[1,0,0,2],[0,1,2,8],[0,0,1,4],[0,0,0,1]]
def Vinv_G21 : Fin 4 → Fin 4 → Int := matFromList [[1,0,0,-2],[0,1,-2,0],[0,0,1,-4],[0,0,0,1]]

def E_G22 : Fin 6 → Fin 4 → Int := edgeExpMat [(0,2),(1,2),(1,3),(2,1),(3,0),(3,1)]
def U_G22 : Fin 6 → Fin 6 → Int := matFromList [[0,0,0,0,-1,0],[0,0,0,-1,0,0],[0,-1,1,0,0,0],[0,4,-3,2,0,0],[-1,5,-4,2,-2,0],[0,-2,2,-1,0,1]]
def Uinv_G22 : Fin 6 → Fin 6 → Int := matFromList [[2,0,-1,1,-1,0],[0,2,3,1,0,0],[0,2,4,1,0,0],[0,-1,0,0,0,0],[-1,0,0,0,0,0],[0,-1,-2,0,0,1]]
def V_G22 : Fin 4 → Fin 4 → Int := matFromList [[1,0,0,2],[0,1,2,2],[0,0,1,1],[0,0,0,1]]
def Vinv_G22 : Fin 4 → Fin 4 → Int := matFromList [[1,0,0,-2],[0,1,-2,0],[0,0,1,-1],[0,0,0,1]]

def E_G23 : Fin 6 → Fin 4 → Int := edgeExpMat [(0,2),(1,2),(1,3),(2,0),(2,1),(3,1)]
def U_G23 : Fin 6 → Fin 6 → Int := matFromList [[0,0,0,-1,0,0],[0,0,0,0,-1,0],[0,-1,1,0,0,0],[1,3,-3,2,0,0],[1,-1,0,2,-2,0],[0,-2,2,0,-1,1]]
def Uinv_G23 : Fin 6 → Fin 6 → Int := matFromList [[2,0,3,1,0,0],[0,2,3,1,-1,0],[0,2,4,1,-1,0],[-1,0,0,0,0,0],[0,-1,0,0,0,0],[0,-1,-2,0,0,1]]
def V_G23 : Fin 4 → Fin 4 → Int := matFromList [[1,0,2,2],[0,1,2,2],[0,0,1,1],[0,0,0,1]]
def Vinv_G23 : Fin 4 → Fin 4 → Int := matFromList [[1,0,-2,0],[0,1,-2,0],[0,0,1,-1],[0,0,0,1]]

def E_G24 : Fin 6 → Fin 4 → Int := edgeExpMat [(0,2),(1,3),(2,0),(2,1),(3,0),(3,1)]
def U_G24 : Fin 6 → Fin 6 → Int := matFromList [[0,0,-1,0,0,0],[0,0,0,-1,0,0],[-1,1,-2,2,0,0],[4,-3,8,-6,0,0],[-2,2,-5,4,1,0],[-2,2,-4,3,0,1]]
def Uinv_G24 : Fin 6 → Fin 6 → Int := matFromList [[2,0,3,1,0,0],[0,2,4,1,0,0],[-1,0,0,0,0,0],[0,-1,0,0,0,0],[-1,0,-2,0,1,0],[0,-1,-2,0,0,1]]
def V_G24 : Fin 4 → Fin 4 → Int := matFromList [[1,0,2,2],[0,1,2,2],[0,0,1,1],[0,0,0,1]]
def Vinv_G24 : Fin 4 → Fin 4 → Int := matFromList [[1,0,-2,0],[0,1,-2,0],[0,0,1,-1],[0,0,0,1]]

def E_G25 : Fin 7 → Fin 4 → Int := edgeExpMat [(0,2),(1,2),(1,3),(2,0),(2,1),(3,0),(3,1)]
def U_G25 : Fin 7 → Fin 7 → Int := matFromList [[0,0,0,-1,0,0,0],[0,0,0,0,-1,0,0],[0,-1,1,0,0,0,0],[1,3,-3,2,0,0,0],[1,-1,0,2,-2,0,0],[0,-2,2,-1,0,1,0],[0,-2,2,0,-1,0,1]]
def Uinv_G25 : Fin 7 → Fin 7 → Int := matFromList [[2,0,3,1,0,0,0],[0,2,3,1,-1,0,0],[0,2,4,1,-1,0,0],[-1,0,0,0,0,0,0],[0,-1,0,0,0,0,0],[-1,0,-2,0,0,1,0],[0,-1,-2,0,0,0,1]]
def V_G25 : Fin 4 → Fin 4 → Int := matFromList [[1,0,2,2],[0,1,2,2],[0,0,1,1],[0,0,0,1]]
def Vinv_G25 : Fin 4 → Fin 4 → Int := matFromList [[1,0,-2,0],[0,1,-2,0],[0,0,1,-1],[0,0,0,1]]

def E_G26 : Fin 8 → Fin 4 → Int := edgeExpMat [(0,2),(0,3),(1,2),(1,3),(2,0),(2,1),(3,0),(3,1)]
def U_G26 : Fin 8 → Fin 8 → Int := matFromList [[0,0,0,0,-1,0,0,0],[0,0,0,0,0,-1,0,0],[-1,1,0,0,0,0,0,0],[4,-3,0,0,2,0,0,0],[1,-1,-1,1,0,0,0,0],[1,0,-1,0,2,-2,0,0],[-2,2,0,0,-1,0,1,0],[-2,2,0,0,0,-1,0,1]]
def Uinv_G26 : Fin 8 → Fin 8 → Int := matFromList [[2,0,3,1,0,0,0,0],[2,0,4,1,0,0,0,0],[0,2,3,1,0,-1,0,0],[0,2,4,1,1,-1,0,0],[-1,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0],[-1,0,-2,0,0,0,1,0],[0,-1,-2,0,0,0,0,1]]
def V_G26 : Fin 4 → Fin 4 → Int := matFromList [[1,0,2,2],[0,1,2,2],[0,0,1,1],[0,0,0,1]]
def Vinv_G26 : Fin 4 → Fin 4 → Int := matFromList [[1,0,-2,0],[0,1,-2,0],[0,0,1,-1],[0,0,0,1]]

private theorem hG21_all :
    intMatEq (intMatMul U_G21 Uinv_G21) (intMatId 5) ∧ intMatEq (intMatMul Uinv_G21 U_G21) (intMatId 5) ∧
    intMatEq (intMatMul V_G21 Vinv_G21) (intMatId 4) ∧ intMatEq (intMatMul Vinv_G21 V_G21) (intMatId 4) ∧
    intMatEq (intMatMul U_G21 (intMatMul E_G21 V_G21)) (snfDiag 5 4 3) := by decide

private theorem hG22_all :
    intMatEq (intMatMul U_G22 Uinv_G22) (intMatId 6) ∧ intMatEq (intMatMul Uinv_G22 U_G22) (intMatId 6) ∧
    intMatEq (intMatMul V_G22 Vinv_G22) (intMatId 4) ∧ intMatEq (intMatMul Vinv_G22 V_G22) (intMatId 4) ∧
    intMatEq (intMatMul U_G22 (intMatMul E_G22 V_G22)) (snfDiag 6 4 3) := by decide

private theorem hG23_all :
    intMatEq (intMatMul U_G23 Uinv_G23) (intMatId 6) ∧ intMatEq (intMatMul Uinv_G23 U_G23) (intMatId 6) ∧
    intMatEq (intMatMul V_G23 Vinv_G23) (intMatId 4) ∧ intMatEq (intMatMul Vinv_G23 V_G23) (intMatId 4) ∧
    intMatEq (intMatMul U_G23 (intMatMul E_G23 V_G23)) (snfDiag 6 4 3) := by decide

private theorem hG24_all :
    intMatEq (intMatMul U_G24 Uinv_G24) (intMatId 6) ∧ intMatEq (intMatMul Uinv_G24 U_G24) (intMatId 6) ∧
    intMatEq (intMatMul V_G24 Vinv_G24) (intMatId 4) ∧ intMatEq (intMatMul Vinv_G24 V_G24) (intMatId 4) ∧
    intMatEq (intMatMul U_G24 (intMatMul E_G24 V_G24)) (snfDiag 6 4 3) := by decide

private theorem hG25_all :
    intMatEq (intMatMul U_G25 Uinv_G25) (intMatId 7) ∧ intMatEq (intMatMul Uinv_G25 U_G25) (intMatId 7) ∧
    intMatEq (intMatMul V_G25 Vinv_G25) (intMatId 4) ∧ intMatEq (intMatMul Vinv_G25 V_G25) (intMatId 4) ∧
    intMatEq (intMatMul U_G25 (intMatMul E_G25 V_G25)) (snfDiag 7 4 3) := by decide

private theorem hG26_all :
    intMatEq (intMatMul U_G26 Uinv_G26) (intMatId 8) ∧ intMatEq (intMatMul Uinv_G26 U_G26) (intMatId 8) ∧
    intMatEq (intMatMul V_G26 Vinv_G26) (intMatId 4) ∧ intMatEq (intMatMul Vinv_G26 V_G26) (intMatId 4) ∧
    intMatEq (intMatMul U_G26 (intMatMul E_G26 V_G26)) (snfDiag 8 4 3) := by decide

/-- Theorem 6.2b (Complete Diagonal-Orbit Moduli for ALL 6 Period-2 Graphs over ANY Field `K`):
    Every one of `G21..G26` has `D(K) ≅ μ_3(K)` and diagonal orbit space
    `(K^\times / (K^\times)^3) × (K^\times)^{m - 4}` (`m ∈ {5, 6, 6, 6, 7, 8}`). -/
theorem classification_period2_all_six :
    (∀ (c₁ c₂ : KUnit K) (t₁ t₂ : Fin 1 → KUnit K),
      (∃ d : Fin 4 → KUnit K, matPow Uinv_G21 (packParams 5 4 c₂ t₂) = unitVecMul (matPow E_G21 d) (matPow Uinv_G21 (packParams 5 4 c₁ t₁))) ↔
      (∃ u : KUnit K, c₂ = c₁.mul (u.zpow 3)) ∧ t₁ = t₂) ∧
    (∀ (c₁ c₂ : KUnit K) (t₁ t₂ : Fin 2 → KUnit K),
      (∃ d : Fin 4 → KUnit K, matPow Uinv_G22 (packParams 6 4 c₂ t₂) = unitVecMul (matPow E_G22 d) (matPow Uinv_G22 (packParams 6 4 c₁ t₁))) ↔
      (∃ u : KUnit K, c₂ = c₁.mul (u.zpow 3)) ∧ t₁ = t₂) ∧
    (∀ (c₁ c₂ : KUnit K) (t₁ t₂ : Fin 2 → KUnit K),
      (∃ d : Fin 4 → KUnit K, matPow Uinv_G23 (packParams 6 4 c₂ t₂) = unitVecMul (matPow E_G23 d) (matPow Uinv_G23 (packParams 6 4 c₁ t₁))) ↔
      (∃ u : KUnit K, c₂ = c₁.mul (u.zpow 3)) ∧ t₁ = t₂) ∧
    (∀ (c₁ c₂ : KUnit K) (t₁ t₂ : Fin 2 → KUnit K),
      (∃ d : Fin 4 → KUnit K, matPow Uinv_G24 (packParams 6 4 c₂ t₂) = unitVecMul (matPow E_G24 d) (matPow Uinv_G24 (packParams 6 4 c₁ t₁))) ↔
      (∃ u : KUnit K, c₂ = c₁.mul (u.zpow 3)) ∧ t₁ = t₂) ∧
    (∀ (c₁ c₂ : KUnit K) (t₁ t₂ : Fin 3 → KUnit K),
      (∃ d : Fin 4 → KUnit K, matPow Uinv_G25 (packParams 7 4 c₂ t₂) = unitVecMul (matPow E_G25 d) (matPow Uinv_G25 (packParams 7 4 c₁ t₁))) ↔
      (∃ u : KUnit K, c₂ = c₁.mul (u.zpow 3)) ∧ t₁ = t₂) ∧
    (∀ (c₁ c₂ : KUnit K) (t₁ t₂ : Fin 4 → KUnit K),
      (∃ d : Fin 4 → KUnit K, matPow Uinv_G26 (packParams 8 4 c₂ t₂) = unitVecMul (matPow E_G26 d) (matPow Uinv_G26 (packParams 8 4 c₁ t₁))) ↔
      (∃ u : KUnit K, c₂ = c₁.mul (u.zpow 3)) ∧ t₁ = t₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (snf_diagonal_orbit_theorem (by omega) (by omega) 3 E_G21 U_G21 Uinv_G21 V_G21 Vinv_G21
      (intMatEq_to_eq hG21_all.1) (intMatEq_to_eq hG21_all.2.1)
      (intMatEq_to_eq hG21_all.2.2.1) (intMatEq_to_eq hG21_all.2.2.2.1) (intMatEq_to_eq hG21_all.2.2.2.2)).2.2
  · exact (snf_diagonal_orbit_theorem (by omega) (by omega) 3 E_G22 U_G22 Uinv_G22 V_G22 Vinv_G22
      (intMatEq_to_eq hG22_all.1) (intMatEq_to_eq hG22_all.2.1)
      (intMatEq_to_eq hG22_all.2.2.1) (intMatEq_to_eq hG22_all.2.2.2.1) (intMatEq_to_eq hG22_all.2.2.2.2)).2.2
  · exact (snf_diagonal_orbit_theorem (by omega) (by omega) 3 E_G23 U_G23 Uinv_G23 V_G23 Vinv_G23
      (intMatEq_to_eq hG23_all.1) (intMatEq_to_eq hG23_all.2.1)
      (intMatEq_to_eq hG23_all.2.2.1) (intMatEq_to_eq hG23_all.2.2.2.1) (intMatEq_to_eq hG23_all.2.2.2.2)).2.2
  · exact (snf_diagonal_orbit_theorem (by omega) (by omega) 3 E_G24 U_G24 Uinv_G24 V_G24 Vinv_G24
      (intMatEq_to_eq hG24_all.1) (intMatEq_to_eq hG24_all.2.1)
      (intMatEq_to_eq hG24_all.2.2.1) (intMatEq_to_eq hG24_all.2.2.2.1) (intMatEq_to_eq hG24_all.2.2.2.2)).2.2
  · exact (snf_diagonal_orbit_theorem (by omega) (by omega) 3 E_G25 U_G25 Uinv_G25 V_G25 Vinv_G25
      (intMatEq_to_eq hG25_all.1) (intMatEq_to_eq hG25_all.2.1)
      (intMatEq_to_eq hG25_all.2.2.1) (intMatEq_to_eq hG25_all.2.2.2.1) (intMatEq_to_eq hG25_all.2.2.2.2)).2.2
  · exact (snf_diagonal_orbit_theorem (by omega) (by omega) 3 E_G26 U_G26 Uinv_G26 V_G26 Vinv_G26
      (intMatEq_to_eq hG26_all.1) (intMatEq_to_eq hG26_all.2.1)
      (intMatEq_to_eq hG26_all.2.2.1) (intMatEq_to_eq hG26_all.2.2.2.1) (intMatEq_to_eq hG26_all.2.2.2.2)).2.2

/-! ### Family III (Period 1): Loopless Non-Unimodular-Minor Obstruction & Free Moduli -/

def E_G1L : Fin 6 → Fin 4 → Int := edgeExpMat [(0,1),(1,2),(2,0),(2,3),(3,0),(3,1)]
def U_G1L : Fin 6 → Fin 6 → Int := matFromList [[0,0,-1,0,0,0],[-1,0,-2,0,0,0],[2,1,4,-3,0,0],[0,0,-1,1,1,0],[4,2,15,-14,-7,0],[7,4,28,-26,-14,1]]
def Uinv_G1L : Fin 6 → Fin 6 → Int := matFromList [[2,-1,0,0,0,0],[0,2,7,-21,-3,0],[-1,0,0,0,0,0],[0,0,2,-7,-1,0],[-1,0,-2,8,1,0],[0,-1,-4,14,0,1]]
def V_G1L : Fin 4 → Fin 4 → Int := matFromList [[1,0,2,-6],[0,1,4,-12],[0,0,1,-3],[0,0,0,1]]
def Vinv_G1L : Fin 4 → Fin 4 → Int := matFromList [[1,0,-2,0],[0,1,-4,0],[0,0,1,3],[0,0,0,1]]

private theorem hG1L_all :
    intMatEq (intMatMul U_G1L Uinv_G1L) (intMatId 6) ∧ intMatEq (intMatMul Uinv_G1L U_G1L) (intMatId 6) ∧
    intMatEq (intMatMul V_G1L Vinv_G1L) (intMatId 4) ∧ intMatEq (intMatMul Vinv_G1L V_G1L) (intMatId 4) ∧
    intMatEq (intMatMul U_G1L (intMatMul E_G1L V_G1L)) (snfDiag 6 4 1) := by decide

/-- Fast integer 4×4 determinant via 2×2 Laplace expansion. -/
def intDet4 (M : Fin 4 → Fin 4 → Int) : Int :=
  let d2 (r1 r2 c1 c2 : Fin 4) := M r1 c1 * M r2 c2 - M r1 c2 * M r2 c1
  d2 0 1 0 1 * d2 2 3 2 3 - d2 0 1 0 2 * d2 2 3 1 3 + d2 0 1 0 3 * d2 2 3 1 2 +
  d2 0 1 1 2 * d2 2 3 0 3 - d2 0 1 1 3 * d2 2 3 0 2 + d2 0 1 2 3 * d2 2 3 0 1

/-- Theorem 6.3a (Loopless Period-1 Obstruction):
    For the 6-edge loopless period-1 graph `G1_loopless`, NO 4-edge subset has a unimodular
    `4 × 4` minor (`|det| = 1`), so naive 4-edge normalization fails over arbitrary fields;
    yet its full SNF is `(1, 1, 1, 1)`, yielding `D(K) = {1}` and a free `(K^\times)^2` moduli
    parametrization over EVERY field `K` without root extraction! -/
theorem period1_loopless_obstruction_and_free_moduli :
    (∀ r0 r1 r2 r3 : Fin 6, r0.val < r1.val → r1.val < r2.val → r2.val < r3.val →
      let d := intDet4 (fun i j => match i.val with
        | 0 => E_G1L r0 j | 1 => E_G1L r1 j | 2 => E_G1L r2 j | _ => E_G1L r3 j)
      d ≠ 1 ∧ d ≠ -1) ∧
    (∀ x : Fin 4 → KUnit K, matPow E_G1L x = unitVecOne 6 ↔ x = unitVecOne 4) ∧
    (∀ (c₁ c₂ : KUnit K) (t₁ t₂ : Fin 2 → KUnit K),
      (∃ d : Fin 4 → KUnit K, matPow Uinv_G1L (packParams 6 4 c₂ t₂) = unitVecMul (matPow E_G1L d) (matPow Uinv_G1L (packParams 6 4 c₁ t₁))) ↔
      t₁ = t₂) := by
  have hno : ∀ r0 r1 r2 r3 : Fin 6, r0.val < r1.val → r1.val < r2.val → r2.val < r3.val →
      let d := intDet4 (fun i j => match i.val with
        | 0 => E_G1L r0 j | 1 => E_G1L r1 j | 2 => E_G1L r2 j | _ => E_G1L r3 j)
      d ≠ 1 ∧ d ≠ -1 := by decide
  have hsnf := snf_diagonal_orbit_theorem (K := K) (by omega) (by omega) 1 E_G1L U_G1L Uinv_G1L V_G1L Vinv_G1L
    (intMatEq_to_eq hG1L_all.1) (intMatEq_to_eq hG1L_all.2.1)
    (intMatEq_to_eq hG1L_all.2.2.1) (intMatEq_to_eq hG1L_all.2.2.2.1) (intMatEq_to_eq hG1L_all.2.2.2.2)
  refine ⟨hno, ?_, ?_⟩
  · intro x
    rw [hsnf.1 x]
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      rw [KUnit.zpow_one] at hζ
      subst hζ
      have hl : lastCoord (K := K) 4 KUnit.one = unitVecOne 4 := by
        funext j; unfold lastCoord unitVecOne; split <;> rfl
      rw [hl, matPow_unitVecOne]
    · intro hx; subst hx
      refine ⟨KUnit.one, KUnit.zpow_one KUnit.one, ?_⟩
      have hl : lastCoord (K := K) 4 KUnit.one = unitVecOne 4 := by
        funext j; unfold lastCoord unitVecOne; split <;> rfl
      rw [hl, matPow_unitVecOne]
  · intro c₁ c₂ t₁ t₂
    rw [hsnf.2.2 c₁ c₂ t₁ t₂]
    constructor
    · exact fun ⟨_, ht⟩ => ht
    · intro ht
      refine ⟨⟨c₂.mul c₁.inv, ?_⟩, ht⟩
      rw [KUnit.zpow_one, KUnit.mul_comm c₂ c₁.inv, ← KUnit.mul_assoc, KUnit.mul_inv, KUnit.one_mul]

end EvolutionBasics

end SimpleEvolution4D

#print axioms SimpleEvolution4D.simple_iff_perfect_and_stronglyConnected
#print axioms SimpleEvolution4D.perfect_iso_iff_monomial
#print axioms SimpleEvolution4D.realizable_iff_cycleCover_ge3
#print axioms SimpleEvolution4D.realizable_F2_iff_oddCycleCovers
#print axioms SimpleEvolution4D.period_divides_n
#print axioms SimpleEvolution4D.snf_diagonal_orbit_theorem
#print axioms SimpleEvolution4D.diag_aut_cyclic_of_stronglyConnected
#print axioms SimpleEvolution4D.iso_matC4_iff
#print axioms SimpleEvolution4D.bipartite_4_exhaustive_classification
#print axioms SimpleEvolution4D.classification_period2_all_six
#print axioms SimpleEvolution4D.period1_loopless_obstruction_and_free_moduli

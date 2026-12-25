/-!
# Derivation Algebras of Evolution Algebras: Sharp Nilpotency-Class Bound and Obstructions

Standalone pure Lean 4 (`Init`-only) resolution of the explicit yes/no subquestion in
Question 36 (`q:der`) of I. Kaygorodov, C. Martín González, and A. Viruel,
*"Evolution algebras: a survey of results and a list of open problems"* (`arXiv:2610.22248`):

> **Question 36 (`q:der`):** *"Which finite-dimensional Lie algebras are isomorphic to
> $\operatorname{Der}(A)$ for an evolution algebra $A$? Can every nilpotent or solvable
> Lie algebra be realised? Which semisimple ones?"*

Main results formalized here:
1. **Theorem 1 (`der_nilpotent_class_le_three`):** Over any algebraically closed field $K$
   of characteristic $0$, if $A$ is a finite-dimensional evolution $K$-algebra whose
   derivation Lie algebra $\operatorname{Der}(A)$ is nilpotent, then $\operatorname{Der}(A)$
   has nilpotency class at most $3$: every 4-fold iterated commutator vanishes.
2. **Corollary (`filiform5_not_realizable`):** The 5-dimensional nilpotent (hence solvable)
   filiform Lie algebra $\mathfrak{f}_5$ of nilpotency class $4$ is not realizable as
   $\operatorname{Der}(A)$ for any finite-dimensional evolution $K$-algebra $A$.
   This resolves the explicit yes/no subquestion *"Can every nilpotent or solvable Lie algebra
   be realised?"* in the **negative** for both nilpotent and solvable Lie algebras.
3. **Theorem 2 (`classThreeEvoAlg_exact_class_three`):** The bound $\le 3$ is sharp over
   every field $K$ of characteristic $0$, witnessed by the explicit 8-dimensional
   $\mathbb{Q}$-rational evolution algebra `classThreeEvoAlg K` whose derivation algebra
   is nilpotent of exact nilpotency class $3$.
-/

namespace EvolutionDerivationObstruction

/-! ## Section 1: Fields, Characteristic Zero, Algebraically Closed Fields, Finite Sums, Matrices -/

class Field (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero

section FieldOps

variable {K : Type u} [Field K]

instance : Zero K := ⟨Field.zero⟩
instance : One K := ⟨Field.one⟩
instance : Add K := ⟨Field.add⟩
instance : Neg K := ⟨Field.neg⟩
instance : Sub K := ⟨fun a b => Field.add a (Field.neg b)⟩
instance : Mul K := ⟨Field.mul⟩

def fInv (a : K) : K := Field.inv a

def ofNatK : Nat → K
  | 0 => 0
  | n + 1 => ofNatK n + 1

def ofIntK : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => -(ofNatK (n + 1))

theorem add_assoc_k (a b c : K) : (a + b) + c = a + (b + c) := Field.add_assoc a b c
theorem zero_add_k (a : K) : 0 + a = a := Field.zero_add a
theorem add_zero_k (a : K) : a + 0 = a := Field.add_zero a
theorem add_comm_k (a b : K) : a + b = b + a := Field.add_comm a b
theorem add_left_neg_k (a : K) : -a + a = 0 := Field.add_left_neg a
theorem add_right_neg_k (a : K) : a + -a = 0 := by rw [add_comm_k, add_left_neg_k]
theorem sub_eq_add_neg (a b : K) : a - b = a + -b := rfl
theorem sub_self_k (a : K) : a - a = 0 := add_right_neg_k a
theorem mul_assoc_k (a b c : K) : (a * b) * c = a * (b * c) := Field.mul_assoc a b c
theorem one_mul_k (a : K) : 1 * a = a := Field.one_mul a
theorem mul_one_k (a : K) : a * 1 = a := Field.mul_one a
theorem mul_comm_k (a b : K) : a * b = b * a := Field.mul_comm a b
theorem left_distrib_k (a b c : K) : a * (b + c) = a * b + a * c := Field.left_distrib a b c
theorem right_distrib_k (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm_k, left_distrib_k, mul_comm_k c a, mul_comm_k c b]
theorem one_ne_zero_k : (1 : K) ≠ 0 := Field.one_ne_zero
theorem mul_inv_cancel_k {a : K} (ha : a ≠ 0) : a * fInv a = 1 := Field.mul_inv_cancel a ha
theorem inv_mul_cancel_k {a : K} (ha : a ≠ 0) : fInv a * a = 1 := by
  rw [mul_comm_k, mul_inv_cancel_k ha]

theorem add_left_cancel_k {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (-a + ·) h
  rw [← add_assoc_k, ← add_assoc_k, add_left_neg_k, zero_add_k, zero_add_k] at h1
  exact h1

theorem add_right_cancel_k {a b c : K} (h : a + c = b + c) : a = b := by
  rw [add_comm_k a c, add_comm_k b c] at h
  exact add_left_cancel_k h

theorem eq_neg_of_add_eq_zero {a b : K} (h : a + b = 0) : a = -b := by
  apply add_right_cancel_k (c := b)
  rw [h, add_left_neg_k]

theorem neg_neg_k (a : K) : -(-a) = a := by
  symm; exact eq_neg_of_add_eq_zero (add_right_neg_k a)

theorem neg_zero_k : -(0 : K) = 0 := by
  symm; exact eq_neg_of_add_eq_zero (zero_add_k 0)

theorem neg_add_k (a b : K) : -(a + b) = -a + -b := by
  symm
  apply eq_neg_of_add_eq_zero
  rw [add_assoc_k, ← add_assoc_k (-b) a b, add_comm_k (-b) a, add_assoc_k a (-b) b,
      add_left_neg_k, add_zero_k, add_left_neg_k]

theorem mul_zero_k (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib_k, zero_add_k, add_zero_k]
  exact add_left_cancel_k h

theorem zero_mul_k (a : K) : 0 * a = 0 := by rw [mul_comm_k, mul_zero_k]

theorem mul_neg_k (a b : K) : a * (-b) = -(a * b) := by
  apply eq_neg_of_add_eq_zero
  rw [← left_distrib_k, add_left_neg_k, mul_zero_k]

theorem neg_mul_k (a b : K) : (-a) * b = -(a * b) := by
  rw [mul_comm_k, mul_neg_k, mul_comm_k]

theorem neg_one_mul_k (a : K) : (-1) * a = -a := by
  rw [neg_mul_k, one_mul_k]

theorem left_distrib_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib_k, mul_neg_k]

theorem right_distrib_sub (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib_k, neg_mul_k]

theorem sub_eq_zero_iff (a b : K) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a + -b + b = 0 + b := congrArg (· + b) h
    rw [add_assoc_k, add_left_neg_k, add_zero_k, zero_add_k] at h1
    exact h1
  · intro h; rw [h, sub_self_k]

theorem mul_eq_zero_iff {a b : K} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    cases Classical.em (a = 0) with
    | inl ha => exact Or.inl ha
    | inr ha =>
      right
      have h1 : fInv a * (a * b) = fInv a * 0 := congrArg (fInv a * ·) h
      rw [← mul_assoc_k, inv_mul_cancel_k ha, one_mul_k, mul_zero_k] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => rw [ha, zero_mul_k]
    | inr hb => rw [hb, mul_zero_k]

theorem mul_left_cancel_k {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : fInv a * (a * b) = fInv a * (a * c) := congrArg (fInv a * ·) h
  rw [← mul_assoc_k, ← mul_assoc_k, inv_mul_cancel_k ha, one_mul_k, one_mul_k] at h1
  exact h1

def fPow (a : K) : Nat → K
  | 0 => 1
  | n + 1 => a * fPow a n

theorem fPow_zero_eq (a : K) : fPow a 0 = 1 := rfl
theorem fPow_succ_eq (a : K) (n : Nat) : fPow a (n + 1) = a * fPow a n := rfl

theorem fPow_ne_zero {a : K} (ha : a ≠ 0) : ∀ n, fPow a n ≠ 0
  | 0 => one_ne_zero_k
  | n + 1 => by
    intro h
    rw [fPow_succ_eq, mul_eq_zero_iff] at h
    cases h with
    | inl h1 => exact ha h1
    | inr h2 => exact fPow_ne_zero ha n h2

theorem ofNatK_add (m n : Nat) : ofNatK (K := K) (m + n) = ofNatK m + ofNatK n := by
  induction n with
  | zero => simp [ofNatK, add_zero_k]
  | succ n ih =>
    rw [Nat.add_succ, ofNatK, ofNatK, ih, add_assoc_k]

theorem ofNatK_mul (m n : Nat) : ofNatK (K := K) (m * n) = ofNatK m * ofNatK n := by
  induction n with
  | zero => simp [ofNatK, mul_zero_k]
  | succ n ih =>
    rw [Nat.mul_succ, ofNatK_add, ih, ofNatK, left_distrib_k, mul_one_k]

end FieldOps

class CharZero (K : Type u) [Field K] : Prop where
  ofNat_ne_zero : ∀ n : Nat, n ≠ 0 → ofNatK (K := K) n ≠ 0

theorem two_ne_zero {K : Type u} [Field K] [CharZero K] : (1 : K) + 1 ≠ 0 := by
  have h := CharZero.ofNat_ne_zero (K := K) 2 (by decide)
  simpa [ofNatK, zero_add_k] using h

/-! ### Finite sums over `Fin n` -/

section FinSum

variable {K : Type u} [Field K]

def finSum : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih, zero_add_k]

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum, zero_add_k]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [add_assoc_k, add_assoc_k]
    apply congrArg (finSum (fun i : Fin n => f i.castSucc) + ·)
    rw [← add_assoc_k, add_comm_k (finSum (fun i : Fin n => g i.castSucc)) (f (Fin.last n)),
        add_assoc_k]

theorem finSum_neg {n : Nat} (f : Fin n → K) :
    finSum (fun i => -(f i)) = -(finSum f) := by
  induction n with
  | zero => simp [finSum, neg_zero_k]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), neg_add_k]

theorem finSum_sub {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  simp only [sub_eq_add_neg, finSum_add, finSum_neg]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum, mul_zero_k]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), left_distrib_k]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum, zero_mul_k]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), right_distrib_k]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem fin_castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have h1 : i.val = n := congrArg Fin.val h
  omega

theorem fin_castSucc_inj {n : Nat} {i j : Fin n} (h : i.castSucc = j.castSucc) : i = j := by
  exact Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) h)

theorem finSum_ite_eq {n : Nat} (a : Fin n) (f : Fin n → K) :
    finSum (fun i : Fin n => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [finSum]
    by_cases ha : a.val = n
    · have ha_eq : a = Fin.last n := Fin.ext ha
      subst ha_eq
      have h1 : finSum (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else 0) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : K))]
        · exact finSum_zero
        · intro i
          have hne : i.castSucc ≠ Fin.last n := fin_castSucc_ne_last i
          simp [hne]
      rw [h1, zero_add_k]
      simp
    · have hlt : a.val < n := by have := a.isLt; omega
      let j : Fin n := ⟨a.val, hlt⟩
      have ha_eq : a = j.castSucc := Fin.ext rfl
      rw [ha_eq]
      have h2 : (if Fin.last n = j.castSucc then f (Fin.last n) else 0) = 0 := by
        have hne : Fin.last n ≠ j.castSucc := Ne.symm (fin_castSucc_ne_last j)
        simp [hne]
      rw [h2, add_zero_k]
      have h3 : finSum (fun i : Fin n => if i.castSucc = j.castSucc then f i.castSucc else 0) =
                finSum (fun i : Fin n => if i = j then f i.castSucc else 0) := by
        apply finSum_congr; intro i
        by_cases hij : i = j
        · subst hij; simp
        · have : i.castSucc ≠ j.castSucc := fun h => hij (fin_castSucc_inj h)
          simp [hij, this]
      rw [h3, ih j (fun i => f i.castSucc)]

theorem finSum_ite_eq' {n : Nat} (a : Fin n) (f : Fin n → K) :
    finSum (fun i : Fin n => if a = i then f i else 0) = f a := by
  rw [finSum_congr (g := fun i => if i = a then f i else 0)]
  · exact finSum_ite_eq a f
  · intro i; by_cases h : a = i <;> simp [h, eq_comm]

theorem finSum_eq_zero_of_all_zero {n : Nat} {f : Fin n → K} (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  rw [finSum_congr h, finSum_zero]

end FinSum

/-! ### Vectors and Matrices -/

section MatOps

variable {K : Type u} [Field K]

abbrev Vec (K : Type u) (n : Nat) := Fin n → K
abbrev Mat (K : Type u) (n : Nat) := Fin n → Fin n → K

def vecZero (n : Nat) : Vec K n := fun _ => 0
def vecAdd {n : Nat} (u v : Vec K n) : Vec K n := fun i => u i + v i
def vecNeg {n : Nat} (u : Vec K n) : Vec K n := fun i => -(u i)
def vecSub {n : Nat} (u v : Vec K n) : Vec K n := fun i => u i - v i
def vecSmul {n : Nat} (c : K) (u : Vec K n) : Vec K n := fun i => c * u i
def stdBasis {n : Nat} (i : Fin n) : Vec K n := fun j => if j = i then 1 else 0

def matZero (n : Nat) : Mat K n := fun _ _ => 0
def matId (n : Nat) : Mat K n := fun i j => if i = j then 1 else 0
def matAdd {n : Nat} (A B : Mat K n) : Mat K n := fun i j => A i j + B i j
def matNeg {n : Nat} (A : Mat K n) : Mat K n := fun i j => -(A i j)
def matSub {n : Nat} (A B : Mat K n) : Mat K n := fun i j => A i j - B i j
def matSmul {n : Nat} (c : K) (A : Mat K n) : Mat K n := fun i j => c * A i j
def matMul {n : Nat} (A B : Mat K n) : Mat K n :=
  fun i j => finSum (fun k => A i k * B k j)
def matBracket {n : Nat} (A B : Mat K n) : Mat K n :=
  matSub (matMul A B) (matMul B A)
def matVecMul {n : Nat} (A : Mat K n) (v : Vec K n) : Vec K n :=
  fun i => finSum (fun j => A i j * v j)
def matTrace {n : Nat} (A : Mat K n) : K := finSum (fun i => A i i)

def matPow {n : Nat} (A : Mat K n) : Nat → Mat K n
  | 0 => matId n
  | k + 1 => matMul A (matPow A k)

def adPow {n : Nat} (A : Mat K n) : Nat → Mat K n → Mat K n
  | 0, T => T
  | k + 1, T => matBracket A (adPow A k T)

theorem matMul_assoc {n : Nat} (A B C : Mat K n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc finSum (fun k => finSum (fun l => A i l * B l k) * C k j)
      = finSum (fun k => finSum (fun l => (A i l * B l k) * C k j)) := by
          apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum (fun l => finSum (fun k => (A i l * B l k) * C k j)) := finSum_comm _
    _ = finSum (fun l => A i l * finSum (fun k => B l k * C k j)) := by
          apply finSum_congr; intro l
          rw [← finSum_mul_left]
          apply finSum_congr; intro k
          exact mul_assoc_k _ _ _

theorem matMul_id_left {n : Nat} (A : Mat K n) : matMul (matId n) A = A := by
  funext i j
  simp only [matMul, matId]
  calc finSum (fun k => (if i = k then (1 : K) else 0) * A k j)
      = finSum (fun k => if i = k then A k j else 0) := by
          apply finSum_congr; intro k
          by_cases h : i = k <;> simp [h, one_mul_k, zero_mul_k]
    _ = A i j := finSum_ite_eq' i (fun k => A k j)

theorem matMul_id_right {n : Nat} (A : Mat K n) : matMul A (matId n) = A := by
  funext i j
  simp only [matMul, matId]
  calc finSum (fun k => A i k * (if k = j then (1 : K) else 0))
      = finSum (fun k => if k = j then A i k else 0) := by
          apply finSum_congr; intro k
          by_cases h : k = j <;> simp [h, mul_one_k, mul_zero_k]
    _ = A i j := finSum_ite_eq j (fun k => A i k)

theorem matMul_zero_left {n : Nat} (A : Mat K n) : matMul (matZero n) A = matZero n := by
  funext i j; simp only [matMul, matZero]
  exact finSum_eq_zero_of_all_zero (fun k => zero_mul_k _)

theorem matMul_zero_right {n : Nat} (A : Mat K n) : matMul A (matZero n) = matZero n := by
  funext i j; simp only [matMul, matZero]
  exact finSum_eq_zero_of_all_zero (fun k => mul_zero_k _)

theorem matMul_add_left {n : Nat} (A B C : Mat K n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; simp only [matMul, matAdd]
  rw [← finSum_add]
  apply finSum_congr; intro k; exact right_distrib_k _ _ _

theorem matMul_add_right {n : Nat} (A B C : Mat K n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; simp only [matMul, matAdd]
  rw [← finSum_add]
  apply finSum_congr; intro k; exact left_distrib_k _ _ _

theorem matMul_sub_left {n : Nat} (A B C : Mat K n) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j; simp only [matMul, matSub]
  rw [← finSum_sub]
  apply finSum_congr; intro k; exact right_distrib_sub _ _ _

theorem matMul_sub_right {n : Nat} (A B C : Mat K n) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j; simp only [matMul, matSub]
  rw [← finSum_sub]
  apply finSum_congr; intro k; exact left_distrib_sub _ _ _

theorem matMul_smul_left {n : Nat} (c : K) (A B : Mat K n) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j; simp only [matMul, matSmul]
  rw [← finSum_mul_left]
  apply finSum_congr; intro k; exact mul_assoc_k _ _ _

theorem matMul_smul_right {n : Nat} (c : K) (A B : Mat K n) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j; simp only [matMul, matSmul]
  rw [← finSum_mul_left]
  apply finSum_congr; intro k
  rw [← mul_assoc_k, mul_comm_k (A i k) c, mul_assoc_k]

theorem matVecMul_mul {n : Nat} (A B : Mat K n) (v : Vec K n) :
    matVecMul (matMul A B) v = matVecMul A (matVecMul B v) := by
  funext i; simp only [matVecMul, matMul]
  calc finSum (fun k => finSum (fun l => A i l * B l k) * v k)
      = finSum (fun k => finSum (fun l => (A i l * B l k) * v k)) := by
          apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum (fun l => finSum (fun k => (A i l * B l k) * v k)) := finSum_comm _
    _ = finSum (fun l => A i l * finSum (fun k => B l k * v k)) := by
          apply finSum_congr; intro l
          rw [← finSum_mul_left]
          apply finSum_congr; intro k; exact mul_assoc_k _ _ _

theorem matVecMul_stdBasis {n : Nat} (A : Mat K n) (j : Fin n) :
    matVecMul A (stdBasis j) = fun i => A i j := by
  funext i; simp only [matVecMul, stdBasis]
  calc finSum (fun k => A i k * (if k = j then (1 : K) else 0))
      = finSum (fun k => if k = j then A i k else 0) := by
          apply finSum_congr; intro k
          by_cases h : k = j <;> simp [h, mul_one_k, mul_zero_k]
    _ = A i j := finSum_ite_eq j (fun k => A i k)

theorem matVecMul_add {n : Nat} (A : Mat K n) (u v : Vec K n) :
    matVecMul A (vecAdd u v) = vecAdd (matVecMul A u) (matVecMul A v) := by
  funext i; simp only [matVecMul, vecAdd]
  rw [← finSum_add]
  apply finSum_congr; intro k; exact left_distrib_k _ _ _

theorem matVecMul_smul {n : Nat} (A : Mat K n) (c : K) (v : Vec K n) :
    matVecMul A (vecSmul c v) = vecSmul c (matVecMul A v) := by
  funext i; simp only [matVecMul, vecSmul]
  rw [← finSum_mul_left]
  apply finSum_congr; intro k
  rw [← mul_assoc_k, mul_comm_k (A i k) c, mul_assoc_k]

theorem matPow_comm {n : Nat} (A : Mat K n) (k : Nat) :
    matMul (matPow A k) A = matMul A (matPow A k) := by
  induction k with
  | zero => rw [matPow, matMul_id_left, matMul_id_right]
  | succ k ih => rw [matPow, matMul_assoc, ih]

theorem matPow_add {n : Nat} (A : Mat K n) (a b : Nat) :
    matPow A (a + b) = matMul (matPow A a) (matPow A b) := by
  induction a with
  | zero => simp [matPow, matMul_id_left]
  | succ a ih =>
    rw [Nat.succ_add, matPow, matPow, ih, matMul_assoc]

theorem matPow_mul_comm {n : Nat} {A B : Mat K n} (h : matMul A B = matMul B A) (k : Nat) :
    matMul (matPow A k) B = matMul B (matPow A k) := by
  induction k with
  | zero => rw [matPow, matMul_id_left, matMul_id_right]
  | succ k ih =>
    rw [matPow, matMul_assoc, ih, ← matMul_assoc, h, matMul_assoc]

theorem matBracket_zero_left {n : Nat} (A : Mat K n) : matBracket (matZero n) A = matZero n := by
  funext i j; simp only [matBracket, matSub, matMul_zero_left, matMul_zero_right, matZero, sub_self_k]

theorem matBracket_zero_right {n : Nat} (A : Mat K n) : matBracket A (matZero n) = matZero n := by
  funext i j; simp only [matBracket, matSub, matMul_zero_left, matMul_zero_right, matZero, sub_self_k]

theorem matBracket_add_left {n : Nat} (A B C : Mat K n) :
    matBracket (matAdd A B) C = matAdd (matBracket A C) (matBracket B C) := by
  funext i j
  simp only [matBracket, matSub, matAdd, matMul_add_left, matMul_add_right, sub_eq_add_neg, neg_add_k]
  rw [add_assoc_k, add_assoc_k]
  apply congrArg (matMul A C i j + ·)
  rw [← add_assoc_k, add_comm_k (matMul B C i j) (-(matMul C A i j)), add_assoc_k]

theorem matBracket_add_right {n : Nat} (A B C : Mat K n) :
    matBracket A (matAdd B C) = matAdd (matBracket A B) (matBracket A C) := by
  funext i j
  simp only [matBracket, matSub, matAdd, matMul_add_left, matMul_add_right, sub_eq_add_neg, neg_add_k]
  rw [add_assoc_k, add_assoc_k]
  apply congrArg (matMul A B i j + ·)
  rw [← add_assoc_k, add_comm_k (matMul A C i j) (-(matMul B A i j)), add_assoc_k]

theorem matBracket_smul_left {n : Nat} (c : K) (A B : Mat K n) :
    matBracket (matSmul c A) B = matSmul c (matBracket A B) := by
  funext i j
  simp only [matBracket, matSub, matSmul, matMul_smul_left, matMul_smul_right, left_distrib_sub]

theorem matBracket_smul_right {n : Nat} (c : K) (A B : Mat K n) :
    matBracket A (matSmul c B) = matSmul c (matBracket A B) := by
  funext i j
  simp only [matBracket, matSub, matSmul, matMul_smul_left, matMul_smul_right, left_distrib_sub]

theorem matBracket_comm_eq_zero {n : Nat} {A B : Mat K n} (h : matMul A B = matMul B A) :
    matBracket A B = matZero n := by
  funext i j; simp only [matBracket, matSub, matZero, h, sub_self_k]

theorem matBracket_eq_zero_iff {n : Nat} (A B : Mat K n) :
    matBracket A B = matZero n ↔ matMul A B = matMul B A := by
  constructor
  · intro h; funext i j
    have hij := congrFun (congrFun h i) j
    exact (sub_eq_zero_iff _ _).mp hij
  · exact matBracket_comm_eq_zero

theorem matAdd_zero_left {n : Nat} (A : Mat K n) : matAdd (matZero n) A = A := by
  funext i j; exact zero_add_k _

theorem matAdd_zero_right {n : Nat} (A : Mat K n) : matAdd A (matZero n) = A := by
  funext i j; exact add_zero_k _

theorem matAdd_comm {n : Nat} (A B : Mat K n) : matAdd A B = matAdd B A := by
  funext i j; exact add_comm_k _ _

theorem matAdd_assoc {n : Nat} (A B C : Mat K n) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact add_assoc_k _ _ _

theorem matSub_self {n : Nat} (A : Mat K n) : matSub A A = matZero n := by
  funext i j; exact sub_self_k _

theorem matAdd_sub_cancel {n : Nat} (A B : Mat K n) : matAdd A (matSub B A) = B := by
  funext i j
  simp only [matAdd, matSub, sub_eq_add_neg]
  rw [add_comm_k (A i j), add_assoc_k, add_left_neg_k, add_zero_k]

theorem matSmul_zero {n : Nat} (A : Mat K n) : matSmul (0 : K) A = matZero n := by
  funext i j; exact zero_mul_k _

theorem matSmul_one {n : Nat} (A : Mat K n) : matSmul (1 : K) A = A := by
  funext i j; exact one_mul_k _

theorem matSmul_smul {n : Nat} (a b : K) (A : Mat K n) :
    matSmul a (matSmul b A) = matSmul (a * b) A := by
  funext i j; exact (mul_assoc_k _ _ _).symm

theorem matSmul_add {n : Nat} (c : K) (A B : Mat K n) :
    matSmul c (matAdd A B) = matAdd (matSmul c A) (matSmul c B) := by
  funext i j; exact left_distrib_k _ _ _

theorem matSmul_zero_mat {n : Nat} (c : K) : matSmul c (matZero n) = matZero n := by
  funext i j; exact mul_zero_k _

def matSum {n : Nat} : List (Mat K n) → Mat K n
  | [] => matZero n
  | M :: Ms => matAdd M (matSum Ms)

theorem matMul_sum_left {n : Nat} (L : List (Mat K n)) (B : Mat K n) :
    matMul (matSum L) B = matSum (L.map (fun M => matMul M B)) := by
  induction L with
  | nil => simp [matSum, matMul_zero_left]
  | cons M Ms ih => simp [matSum, matMul_add_left, ih]

theorem matMul_sum_right {n : Nat} (A : Mat K n) (L : List (Mat K n)) :
    matMul A (matSum L) = matSum (L.map (fun M => matMul A M)) := by
  induction L with
  | nil => simp [matSum, matMul_zero_right]
  | cons M Ms ih => simp [matSum, matMul_add_right, ih]

theorem matSum_all_zero {n : Nat} (L : List (Mat K n)) (h : ∀ M ∈ L, M = matZero n) :
    matSum L = matZero n := by
  induction L with
  | nil => rfl
  | cons M Ms ih =>
    simp only [matSum]
    rw [h M (List.Mem.head _), ih (fun X hX => h X (List.Mem.tail _ hX)), matAdd_zero_left]

end MatOps

/-! ## Section 2: Univariate Polynomials, Linear Dependence, and Spectral Decomposition -/

section PolyAndSpectral

open Classical

variable {K : Type u} [Field K]

abbrev Poly (K : Type u) := List K

def pEval : Poly K → K → K
  | [], _ => 0
  | a :: p, x => a + x * pEval p x

def pAdd : Poly K → Poly K → Poly K
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: pAdd p q

def pSmul (c : K) : Poly K → Poly K
  | [] => []
  | a :: p => (c * a) :: pSmul c p

def pMul : Poly K → Poly K → Poly K
  | [], _ => []
  | a :: p, q => pAdd (pSmul a q) (0 :: pMul p q)

def pOne : Poly K := [1]
def pLinear (r : K) : Poly K := [-r, 1]

def pPow (p : Poly K) : Nat → Poly K
  | 0 => pOne
  | k + 1 => pMul p (pPow p k)

def matEval {n : Nat} : Poly K → Mat K n → Mat K n
  | [], _ => matZero n
  | a :: p, D => matAdd (matSmul a (matId n)) (matMul D (matEval p D))

theorem pEval_add (p q : Poly K) (x : K) : pEval (pAdd p q) x = pEval p x + pEval q x := by
  induction p generalizing q with
  | nil => simp [pAdd, pEval, zero_add_k]
  | cons a p ih =>
    cases q with
    | nil => simp [pAdd, pEval, add_zero_k]
    | cons b q =>
      simp only [pAdd, pEval, ih q, left_distrib_k]
      rw [add_assoc_k, add_assoc_k]
      apply congrArg (a + ·)
      rw [← add_assoc_k, add_comm_k b (x * pEval p x), add_assoc_k]

theorem pEval_smul (c : K) (p : Poly K) (x : K) : pEval (pSmul c p) x = c * pEval p x := by
  induction p with
  | nil => simp [pSmul, pEval, mul_zero_k]
  | cons a p ih =>
    simp only [pSmul, pEval, ih, left_distrib_k]
    apply congrArg (c * a + ·)
    rw [← mul_assoc_k, mul_comm_k x c, mul_assoc_k]

theorem pEval_mul (p q : Poly K) (x : K) : pEval (pMul p q) x = pEval p x * pEval q x := by
  induction p with
  | nil => simp [pMul, pEval, zero_mul_k]
  | cons a p ih =>
    simp only [pMul, pEval, pEval_add, pEval_smul, ih, zero_add_k, right_distrib_k, mul_assoc_k]

theorem pEval_linear (r x : K) : pEval (pLinear r) x = x - r := by
  simp only [pLinear, pEval, mul_zero_k, add_zero_k, mul_one_k, sub_eq_add_neg]
  rw [add_comm_k]

theorem matEval_add {n : Nat} (p q : Poly K) (D : Mat K n) :
    matEval (pAdd p q) D = matAdd (matEval p D) (matEval q D) := by
  induction p generalizing q with
  | nil => simp [pAdd, matEval, matAdd_zero_left]
  | cons a p ih =>
    cases q with
    | nil => simp [pAdd, matEval, matAdd_zero_right]
    | cons b q =>
      simp only [pAdd, matEval, ih q, matMul_add_right]
      funext i j
      simp only [matAdd, matSmul, right_distrib_k]
      rw [add_assoc_k, add_assoc_k]
      apply congrArg (a * matId n i j + ·)
      rw [← add_assoc_k, add_comm_k (b * matId n i j), add_assoc_k]

theorem matEval_smul {n : Nat} (c : K) (p : Poly K) (D : Mat K n) :
    matEval (pSmul c p) D = matSmul c (matEval p D) := by
  induction p with
  | nil => simp [pSmul, matEval, matSmul_zero_mat]
  | cons a p ih =>
    simp only [pSmul, matEval, ih, matSmul_add, matSmul_smul, matMul_smul_right]

theorem matEval_comm_D {n : Nat} (p : Poly K) (D : Mat K n) :
    matMul D (matEval p D) = matMul (matEval p D) D := by
  induction p with
  | nil => simp [matEval, matMul_zero_left, matMul_zero_right]
  | cons a p ih =>
    simp only [matEval, matMul_add_left, matMul_add_right, matMul_smul_left, matMul_smul_right,
               matMul_id_left, matMul_id_right, ← matMul_assoc, ih]

theorem matEval_mul {n : Nat} (p q : Poly K) (D : Mat K n) :
    matEval (pMul p q) D = matMul (matEval p D) (matEval q D) := by
  induction p with
  | nil => simp [pMul, matEval, matMul_zero_left]
  | cons a p ih =>
    simp only [pMul, matEval_add, matEval_smul, matEval, ih, matSmul_zero, matAdd_zero_left,
               matMul_add_left, matMul_smul_left, matMul_id_left, matMul_assoc]

theorem matEval_one {n : Nat} (D : Mat K n) : matEval pOne D = matId n := by
  simp only [pOne, matEval, matSmul_one, matMul_zero_right, matAdd_zero_right]

theorem matEval_linear {n : Nat} (r : K) (D : Mat K n) :
    matEval (pLinear r) D = matSub D (matSmul r (matId n)) := by
  funext i j
  simp only [pLinear, matEval, matMul_zero_right, matAdd_zero_right, matSmul_one,
             matMul_id_right, matAdd, matSub, matSmul, sub_eq_add_neg, neg_mul_k, add_comm_k]

theorem matEval_pow {n : Nat} (p : Poly K) (k : Nat) (D : Mat K n) :
    matEval (pPow p k) D = matPow (matEval p D) k := by
  induction k with
  | zero => exact matEval_one D
  | succ k ih => rw [pPow, matEval_mul, ih, matPow]

theorem matEval_comm {n : Nat} (p q : Poly K) (D : Mat K n) :
    matMul (matEval p D) (matEval q D) = matMul (matEval q D) (matEval p D) := by
  induction p with
  | nil => simp [matEval, matMul_zero_left, matMul_zero_right]
  | cons a p ih =>
    simp only [matEval, matMul_add_left, matMul_add_right, matMul_smul_left, matMul_smul_right,
               matMul_id_left, matMul_id_right]
    rw [matMul_assoc, ih, ← matMul_assoc, matEval_comm_D q D, matMul_assoc]

/-- Nonzero predicate for polynomials (at least one nonzero coefficient). -/
def pNonZero : Poly K → Prop
  | [] => False
  | a :: p => a ≠ 0 ∨ pNonZero p

/-- Degree of a polynomial: highest index with nonzero coefficient (0 if zero or constant). -/
noncomputable def pDeg : Poly K → Nat
  | [] => 0
  | _ :: p => if pNonZero p then pDeg p + 1 else 0

theorem pNonZero_of_deg_pos {p : Poly K} (h : pDeg p ≥ 1) : pNonZero p := by
  cases p with
  | nil => simp [pDeg] at h
  | cons a p =>
    simp only [pDeg] at h
    by_cases hp : pNonZero p
    · exact Or.inr hp
    · simp [hp] at h

/-- Synthetic division by `(X - r)`: returns `(quotient, remainder)` with
    `p = (X - r) * q + [rem]` in evaluation. -/
def pDivLinear (r : K) : Poly K → Poly K × K
  | [] => ([], 0)
  | a :: p =>
    let (q, rem) := pDivLinear r p
    (rem :: q, a + r * rem)

theorem pDivLinear_rem (r : K) (p : Poly K) : (pDivLinear r p).2 = pEval p r := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [pDivLinear, pEval]
    rw [ih]

theorem pDivLinear_matEval {n : Nat} (r : K) (p : Poly K) (D : Mat K n) :
    matEval p D = matAdd (matMul (matEval (pLinear r) D) (matEval (pDivLinear r p).1 D))
                         (matSmul (pDivLinear r p).2 (matId n)) := by
  induction p with
  | nil =>
    simp only [pDivLinear, matEval, matMul_zero_right, matSmul_zero, matAdd_zero_left]
  | cons a p ih =>
    simp only [pDivLinear]
    let q := (pDivLinear r p).1
    let rem := (pDivLinear r p).2
    change matEval (a :: p) D =
      matAdd (matMul (matEval (pLinear r) D) (matEval (rem :: q) D))
             (matSmul (a + r * rem) (matId n))
    simp only [matEval]
    rw [ih, matEval_linear]
    rw [matMul_add_right, matMul_sub_left, matMul_sub_right, matMul_smul_left, matMul_id_left,
        matMul_smul_right, matMul_smul_right, matMul_id_right]
    rw [matMul_sub_left, matMul_add_right, matMul_add_right,
        matMul_smul_left, matMul_id_left, matMul_smul_right, matMul_id_right,
        matMul_smul_left, matMul_id_left]
    funext i j
    simp only [matAdd, matSub, matSmul, sub_eq_add_neg, right_distrib_k,
               neg_add_k, mul_assoc_k]
    let A1 := a * matId n i j
    let B1 := matMul D (matMul D (matEval q D)) i j
    let C1 := r * matMul D (matEval q D) i j
    let E1 := rem * D i j
    let F1 := r * (rem * matId n i j)
    change A1 + ((B1 + -C1) + E1) = ((E1 + B1) + (-F1 + -C1)) + (A1 + F1)
    have h1 : A1 + ((B1 + -C1) + E1) = (E1 + B1) + (-C1 + A1) := by
      calc A1 + ((B1 + -C1) + E1)
          = ((B1 + -C1) + E1) + A1 := add_comm_k _ _
        _ = (E1 + (B1 + -C1)) + A1 := by rw [add_comm_k (B1 + -C1) E1]
        _ = ((E1 + B1) + -C1) + A1 := by rw [← add_assoc_k E1 B1 (-C1)]
        _ = (E1 + B1) + (-C1 + A1) := add_assoc_k _ _ _
    have h2 : ((E1 + B1) + (-F1 + -C1)) + (A1 + F1) = (E1 + B1) + (-C1 + A1) := by
      rw [add_assoc_k (E1 + B1)]
      apply congrArg ((E1 + B1) + ·)
      rw [add_comm_k (-F1) (-C1), add_assoc_k (-C1) (-F1), ← add_assoc_k (-F1) A1 F1,
          add_comm_k (-F1) A1, add_assoc_k A1 (-F1) F1, add_left_neg_k, add_zero_k]
    rw [h1, h2]

theorem pDivLinear_deg {r : K} {p : Poly K} (hp : pDeg p ≥ 1) :
    pDeg (pDivLinear r p).1 < pDeg p := by
  induction p with
  | nil => simp [pDeg] at hp
  | cons a p ih =>
    simp only [pDeg] at hp ⊢
    by_cases hnz : pNonZero p
    · simp only [hnz, ite_true] at hp ⊢
      simp only [pDivLinear]
      by_cases hdeg : pDeg p ≥ 1
      · have hlt := ih hdeg
        simp only [pDeg]
        by_cases hq : pNonZero (pDivLinear r p).1
        · simp only [hq, ite_true]; omega
        · simp only [hq, ite_false]; omega
      · -- pDeg p = 0 and pNonZero p means p = [c, 0, 0, ...] so (pDivLinear r p).1 is all zeros!
        have hq0 : ¬ pNonZero (pDivLinear r p).1 := by
          clear ih hp
          induction p with
          | nil => exact False.elim hnz
          | cons b ps ihp =>
            simp only [pDeg] at hdeg
            by_cases hps : pNonZero ps
            · simp [hps] at hdeg
            · simp only [pDivLinear]
              have hrem0 : pEval ps r = 0 := by
                clear ihp hdeg hnz
                induction ps with
                | nil => rfl
                | cons c cs ihc =>
                  have hc : c = 0 := Classical.byContradiction (fun hne => hps (Or.inl hne))
                  have hcs : ¬ pNonZero cs := fun h => hps (Or.inr h)
                  simp [pEval, hc, ihc hcs, mul_zero_k, zero_add_k]
              have hqps : ¬ pNonZero (pDivLinear r ps).1 := by
                clear ihp hdeg hnz hrem0
                induction ps with
                | nil => simp [pDivLinear, pNonZero]
                | cons c cs ihc =>
                  have hc : c = 0 := Classical.byContradiction (fun hne => hps (Or.inl hne))
                  have hcs : ¬ pNonZero cs := fun h => hps (Or.inr h)
                  have hrem_cs : (pDivLinear r cs).2 = 0 := by
                    rw [pDivLinear_rem]
                    clear ihc hps hc
                    induction cs with
                    | nil => rfl
                    | cons d ds ihd =>
                      have hd : d = 0 := Classical.byContradiction (fun hne => hcs (Or.inl hne))
                      have hds : ¬ pNonZero ds := fun h => hcs (Or.inr h)
                      simp [pEval, hd, ihd hds, mul_zero_k, zero_add_k]
                  simp only [pDivLinear, pNonZero, hrem_cs, not_or, not_not]
                  exact ⟨trivial, ihc hcs⟩
              rw [pDivLinear_rem]
              simp only [pNonZero, hrem0, not_or, not_not]
              exact ⟨trivial, hqps⟩
        simp only [pDeg, hq0, ite_false]
        omega
    · simp [hnz] at hp

theorem pDivLinear_nonZero {r : K} {p : Poly K} (hp : pDeg p ≥ 1) :
    pNonZero (pDivLinear r p).1 := by
  induction p with
  | nil => simp [pDeg] at hp
  | cons a p ih =>
    simp only [pDeg] at hp
    by_cases hnz : pNonZero p
    · by_cases hdeg : pDeg p ≥ 1
      · simp only [pDivLinear, pNonZero]
        exact Or.inr (ih hdeg)
      · simp only [pDivLinear, pNonZero]
        left
        rw [pDivLinear_rem]
        -- p has pNonZero p and pDeg p = 0, so p = b :: ps with b ≠ 0 and ¬ pNonZero ps
        cases p with
        | nil => exact False.elim hnz
        | cons b ps =>
          simp only [pDeg] at hdeg
          by_cases hps : pNonZero ps
          · simp [hps] at hdeg
          · have hb : b ≠ 0 := by
              cases hnz with
              | inl h => exact h
              | inr h => exact False.elim (hps h)
            have heval0 : pEval ps r = 0 := by
              clear ih hp hnz hdeg hb
              induction ps with
              | nil => rfl
              | cons c cs ihc =>
                have hc : c = 0 := Classical.byContradiction (fun hne => hps (Or.inl hne))
                have hcs : ¬ pNonZero cs := fun h => hps (Or.inr h)
                simp [pEval, hc, ihc hcs, mul_zero_k, zero_add_k]
            simp only [pEval, heval0, mul_zero_k, add_zero_k]
            exact hb
    · simp [hnz] at hp

theorem pDivLinear_pEval (r : K) (p : Poly K) (x : K) :
    pEval p x = (x - r) * pEval (pDivLinear r p).1 x + (pDivLinear r p).2 := by
  induction p with
  | nil => simp [pDivLinear, pEval, mul_zero_k, zero_add_k]
  | cons a p ih =>
    simp only [pDivLinear]
    let q := (pDivLinear r p).1
    let rem := (pDivLinear r p).2
    change pEval (a :: p) x = (x - r) * pEval (rem :: q) x + (a + r * rem)
    simp only [pEval]
    rw [ih, left_distrib_k, left_distrib_k, right_distrib_sub, right_distrib_sub,
        left_distrib_sub, right_distrib_sub]
    simp only [sub_eq_add_neg]
    have hcomm : x * (r * pEval q x) = r * (x * pEval q x) := by
      rw [← mul_assoc_k, mul_comm_k x r, mul_assoc_k]
    rw [hcomm]
    let T1 := a
    let T2 := x * (x * pEval q x)
    let T3 := r * (x * pEval q x)
    let T4 := x * rem
    let T5 := r * rem
    change T1 + ((T2 + -T3) + T4) = ((T4 + -T5) + (T2 + -T3)) + (T1 + T5)
    have hL : T1 + ((T2 + -T3) + T4) = (T4 + T2) + (-T3 + T1) := by
      calc T1 + ((T2 + -T3) + T4)
          = ((T2 + -T3) + T4) + T1 := add_comm_k _ _
        _ = (T4 + (T2 + -T3)) + T1 := by rw [add_comm_k (T2 + -T3) T4]
        _ = ((T4 + T2) + -T3) + T1 := by rw [← add_assoc_k T4 T2 (-T3)]
        _ = (T4 + T2) + (-T3 + T1) := add_assoc_k _ _ _
    have hR : ((T4 + -T5) + (T2 + -T3)) + (T1 + T5) = (T4 + T2) + (-T3 + T1) := by
      calc ((T4 + -T5) + (T2 + -T3)) + (T1 + T5)
          = (T4 + (-T5 + (T2 + -T3))) + (T1 + T5) := by rw [add_assoc_k T4 (-T5)]
        _ = (T4 + ((T2 + -T5) + -T3)) + (T1 + T5) := by
              rw [← add_assoc_k (-T5) T2 (-T3), add_comm_k (-T5) T2]
        _ = ((T4 + T2) + (-T5 + -T3)) + (T1 + T5) := by
              rw [add_assoc_k T2 (-T5) (-T3), ← add_assoc_k T4 T2 (-T5 + -T3)]
        _ = (T4 + T2) + ((-T5 + -T3) + (T1 + T5)) := add_assoc_k _ _ _
        _ = (T4 + T2) + (-T3 + T1) := by
              apply congrArg ((T4 + T2) + ·)
              rw [add_comm_k (-T5) (-T3), add_assoc_k (-T3) (-T5), ← add_assoc_k (-T5) T1 T5,
                  add_comm_k (-T5) T1, add_assoc_k T1 (-T5) T5, add_left_neg_k, add_zero_k]
    rw [hL, hR]

/-- Algebraically closed field: every polynomial of degree ≥ 1 has a root. -/
class AlgClosed (K : Type u) [Field K] : Prop where
  exists_root : ∀ p : Poly K, pDeg p ≥ 1 → ∃ r : K, pEval p r = 0

/-- Product of linear factors `∏ (X - r_i)^{m_i}`. -/
def prodFactors : List (K × Nat) → Poly K
  | [] => pOne
  | (r, m) :: rest => pMul (pPow (pLinear r) m) (prodFactors rest)

/-- Insert a root `r` into a list of `(root, multiplicity)` pairs with distinct roots. -/
noncomputable def insertRoot (r : K) : List (K × Nat) → List (K × Nat)
  | [] => [(r, 1)]
  | (a, m) :: rest =>
    if a = r then (a, m + 1) :: rest
    else (a, m) :: insertRoot r rest

omit [Field K] in
theorem insertRoot_nodup (r : K) (L : List (K × Nat))
    (h : (L.map Prod.fst).Nodup) :
    ((insertRoot r L).map Prod.fst).Nodup := by
  induction L with
  | nil => simp [insertRoot]
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [insertRoot]
    by_cases har : a = r
    · subst har
      simp only [ite_true, List.map_cons, List.nodup_cons]
      exact h
    · simp only [har, ite_false, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      have : a ∈ r :: tl.map Prod.fst := by
        clear ih h har
        induction tl with
        | nil =>
          simp only [insertRoot, List.map_cons, List.map_nil] at hmem
          exact hmem
        | cons x xs ihx =>
          rcases x with ⟨b, k⟩
          simp only [insertRoot] at hmem
          by_cases hbr : b = r
          · simp only [hbr, ite_true, List.map_cons, List.mem_cons] at hmem
            cases hmem with
            | inl h1 => rw [h1]; exact List.Mem.head _
            | inr h2 => exact List.Mem.tail _ (List.Mem.tail _ h2)
          · simp only [hbr, ite_false, List.map_cons, List.mem_cons] at hmem
            cases hmem with
            | inl h1 => exact List.Mem.tail _ (by rw [h1]; exact List.Mem.head _)
            | inr h2 =>
              have h3 := ihx h2
              cases h3 with
              | head => exact List.Mem.head _
              | tail _ h4 => exact List.Mem.tail _ (List.Mem.tail _ h4)
      cases this with
      | head => exact har rfl
      | tail _ hmem2 => exact h.1 hmem2

theorem prodFactors_insertRoot {n : Nat} (r : K) (L : List (K × Nat)) (D : Mat K n) :
    matEval (prodFactors (insertRoot r L)) D =
    matMul (matEval (pLinear r) D) (matEval (prodFactors L) D) := by
  induction L with
  | nil =>
    simp only [insertRoot, prodFactors, pPow, matEval_mul, matEval_one, matMul_id_right]
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    simp only [insertRoot]
    by_cases har : a = r
    · subst har
      simp only [ite_true, prodFactors, pPow, matEval_mul, matMul_assoc]
    · simp only [har, ite_false, prodFactors, matEval_mul, ih]
      rw [← matMul_assoc, matEval_comm (pPow (pLinear a) m) (pLinear r) D, matMul_assoc]

/-- Over an algebraically closed field, every nonzero polynomial factors into a nonzero scalar
    times a product of powers of distinct linear factors `(X - r_i)^{m_i}`. -/
theorem exists_poly_factorization [AlgClosed K] :
    ∀ (d : Nat) (p : Poly K), pDeg p ≤ d → pNonZero p →
      ∃ (c : K) (L : List (K × Nat)), c ≠ 0 ∧ (L.map Prod.fst).Nodup ∧
        ∀ {n : Nat} (D : Mat K n), matEval p D = matSmul c (matEval (prodFactors L) D) := by
  intro d
  induction d with
  | zero =>
    intro p hdeg hnz
    cases p with
    | nil => exact False.elim hnz
    | cons c rest =>
      simp only [pDeg] at hdeg
      by_cases hrest : pNonZero rest
      · simp [hrest] at hdeg
      · have hc : c ≠ 0 := by
          cases hnz with
          | inl h => exact h
          | inr h => exact False.elim (hrest h)
        refine ⟨c, [], hc, List.nodup_nil, ?_⟩
        intro n D
        have hrest0 : matEval rest D = matZero n := by
          clear hdeg hnz hc
          induction rest with
          | nil => rfl
          | cons a as iha =>
            have ha : a = 0 := Classical.byContradiction (fun hne => hrest (Or.inl hne))
            have has : ¬ pNonZero as := fun h => hrest (Or.inr h)
            simp [matEval, ha, iha has, matSmul_zero, matMul_zero_right, matAdd_zero_left]
        simp only [matEval, hrest0, matMul_zero_right, matAdd_zero_right, prodFactors, matEval_one]
  | succ d ih =>
    intro p hdeg hnz
    by_cases hpos : pDeg p ≥ 1
    · obtain ⟨r, hr⟩ := AlgClosed.exists_root p hpos
      have hdeg_q : pDeg (pDivLinear r p).1 ≤ d := by
        have := pDivLinear_deg (r := r) hpos
        omega
      have hnz_q : pNonZero (pDivLinear r p).1 := pDivLinear_nonZero hpos
      obtain ⟨c, L, hc, hnodup, hfac⟩ := ih (pDivLinear r p).1 hdeg_q hnz_q
      refine ⟨c, insertRoot r L, hc, insertRoot_nodup r L hnodup, ?_⟩
      intro n D
      have hdiv := pDivLinear_matEval r p D
      rw [pDivLinear_rem, hr, matSmul_zero, matAdd_zero_right, hfac D,
          matMul_smul_right, ← prodFactors_insertRoot r L D] at hdiv
      exact hdiv
    · exact ih p (by omega) hnz

/-- Bezout identity for powers of two distinct linear factors:
    for `a ≠ b` and any `m, k : Nat`, there exist polynomials `u, v` such that
    `u(D) * (D - a I)^m + v(D) * (D - b I)^k = I` for every matrix `D`. -/
theorem bezout_linear_pow {a b : K} (hab : a ≠ b) (m k : Nat) :
    ∃ u v : Poly K, ∀ {n : Nat} (D : Mat K n),
      matAdd (matMul (matEval u D) (matEval (pPow (pLinear a) m) D))
             (matMul (matEval v D) (matEval (pPow (pLinear b) k) D)) = matId n := by
  have hba : b - a ≠ 0 := by
    intro h; exact hab ((sub_eq_zero_iff b a).mp h).symm
  -- Base: c * (X - a) + (-c) * (X - b) = 1 where c = (b - a)^{-1}
  let c := fInv (b - a)
  have hbase : ∀ {n : Nat} (D : Mat K n),
      matAdd (matSmul c (matEval (pLinear a) D))
             (matSmul (-c) (matEval (pLinear b) D)) = matId n := by
    intro n D
    funext i j
    simp only [matEval_linear, matAdd, matSub, matSmul, sub_eq_add_neg, left_distrib_k,
               neg_mul_k, mul_neg_k, neg_neg_k]
    -- c*D + -(c*(a*I)) + (-(c*D) + c*(b*I)) = (c*(b-a))*I = I
    have h1 : (c * D i j + -(c * (a * matId n i j))) + (-(c * D i j) + c * (b * matId n i j)) =
              c * (b * matId n i j) + -(c * (a * matId n i j)) := by
      calc (c * D i j + -(c * (a * matId n i j))) + (-(c * D i j) + c * (b * matId n i j))
          = (c * D i j + -(c * D i j)) + (-(c * (a * matId n i j)) + c * (b * matId n i j)) := by
              rw [add_assoc_k (c * D i j), ← add_assoc_k (-(c * (a * matId n i j))),
                  add_comm_k (-(c * (a * matId n i j))) (-(c * D i j)),
                  add_assoc_k (-(c * D i j)), ← add_assoc_k (c * D i j)]
        _ = c * (b * matId n i j) + -(c * (a * matId n i j)) := by
              rw [add_right_neg_k, zero_add_k, add_comm_k]
    rw [h1]
    have h2 : c * (b * matId n i j) + -(c * (a * matId n i j)) = (c * (b - a)) * matId n i j := by
      rw [← mul_assoc_k, ← mul_assoc_k, ← neg_mul_k, ← right_distrib_k,
          ← mul_neg_k, ← left_distrib_k, ← sub_eq_add_neg]
    rw [h2, inv_mul_cancel_k hba, one_mul_k]
  -- Now prove by induction on (m + k) that ∃ u v, u * (X - a)^m + v * (X - b)^k = 1
  suffices h : ∀ s m k, m + k ≤ s →
      ∃ u v : Poly K, ∀ {n : Nat} (D : Mat K n),
        matAdd (matMul (matEval u D) (matEval (pPow (pLinear a) m) D))
               (matMul (matEval v D) (matEval (pPow (pLinear b) k) D)) = matId n by
    exact h (m + k) m k (Nat.le_refl _)
  intro s
  induction s with
  | zero =>
    intro m k hmk
    have hm : m = 0 := by omega
    subst hm
    refine ⟨pOne, [], ?_⟩
    intro n D
    simp [pPow, matEval_one, matEval, matMul_id_left, matMul_zero_left, matAdd_zero_right]
  | succ s ih =>
    intro m k hmk
    cases m with
    | zero =>
      refine ⟨pOne, [], ?_⟩
      intro n D
      simp [pPow, matEval_one, matEval, matMul_id_left, matMul_zero_left, matAdd_zero_right]
    | succ m' =>
      cases k with
      | zero =>
        refine ⟨[], pOne, ?_⟩
        intro n D
        simp [pPow, matEval_one, matEval, matMul_id_left, matMul_zero_left, matAdd_zero_left]
      | succ k' =>
        obtain ⟨u1, v1, h1⟩ := ih m' (k' + 1) (by omega)
        obtain ⟨u2, v2, h2⟩ := ih (m' + 1) k' (by omega)
        -- 1 = c*(X-a)*1 + (-c)*(X-b)*1
        --   = c*(X-a)*(u1*(X-a)^m' + v1*(X-b)^(k'+1)) + (-c)*(X-b)*(u2*(X-a)^(m'+1) + v2*(X-b)^k')
        --   = (c*u1 + (-c)*(X-b)*u2)*(X-a)^(m'+1) + (c*(X-a)*v1 + (-c)*v2)*(X-b)^(k'+1)
        refine ⟨pAdd (pSmul c u1) (pSmul (-c) (pMul (pLinear b) u2)),
                pAdd (pSmul c (pMul (pLinear a) v1)) (pSmul (-c) v2), ?_⟩
        intro n D
        have hstep := hbase D
        -- Multiply h1 D by c*(D - a I) and h2 D by (-c)*(D - b I) and add!
        have h1' := congrArg (matMul (matSmul c (matEval (pLinear a) D))) (h1 D)
        have h2' := congrArg (matMul (matSmul (-c) (matEval (pLinear b) D))) (h2 D)
        rw [matMul_id_right] at h1' h2'
        have hsum : matAdd (matMul (matSmul c (matEval (pLinear a) D))
                      (matAdd (matMul (matEval u1 D) (matEval (pPow (pLinear a) m') D))
                              (matMul (matEval v1 D) (matEval (pPow (pLinear b) (k' + 1)) D))))
                    (matMul (matSmul (-c) (matEval (pLinear b) D))
                      (matAdd (matMul (matEval u2 D) (matEval (pPow (pLinear a) (m' + 1)) D))
                              (matMul (matEval v2 D) (matEval (pPow (pLinear b) k') D)))) =
                    matAdd (matSmul c (matEval (pLinear a) D)) (matSmul (-c) (matEval (pLinear b) D)) := by
          rw [h1', h2']
        rw [hstep] at hsum
        rw [← hsum]
        simp only [matEval_add, matEval_smul, matEval_mul, pPow, matMul_add_left, matMul_add_right,
                   matMul_smul_left]
        let A := matEval (pLinear a) D
        let B := matEval (pLinear b) D
        let Am := matEval (pPow (pLinear a) m') D
        let Bk := matEval (pPow (pLinear b) k') D
        let U1 := matEval u1 D
        let V1 := matEval v1 D
        let U2 := matEval u2 D
        let V2 := matEval v2 D
        have t1 : matMul U1 (matMul A Am) = matMul A (matMul U1 Am) := by
          rw [← matMul_assoc, matEval_comm u1 (pLinear a) D, matMul_assoc]
        have t2 : matMul (matMul B U2) (matMul A Am) = matMul B (matMul U2 (matMul A Am)) := by
          rw [matMul_assoc]
        have t3 : matMul (matMul A V1) (matMul B Bk) = matMul A (matMul V1 (matMul B Bk)) := by
          rw [matMul_assoc]
        have t4 : matMul V2 (matMul B Bk) = matMul B (matMul V2 Bk) := by
          rw [← matMul_assoc, matEval_comm v2 (pLinear b) D, matMul_assoc]
        change matAdd (matAdd (matSmul c (matMul U1 (matMul A Am))) (matSmul (-c) (matMul (matMul B U2) (matMul A Am))))
                      (matAdd (matSmul c (matMul (matMul A V1) (matMul B Bk))) (matSmul (-c) (matMul V2 (matMul B Bk)))) =
               matAdd (matAdd (matSmul c (matMul A (matMul U1 Am))) (matSmul c (matMul A (matMul V1 (matMul B Bk)))))
                      (matAdd (matSmul (-c) (matMul B (matMul U2 (matMul A Am)))) (matSmul (-c) (matMul B (matMul V2 Bk))))
        rw [t1, t2, t3, t4]
        rw [matAdd_assoc, matAdd_assoc]
        apply congrArg (matAdd _)
        rw [← matAdd_assoc, matAdd_comm (matSmul (-c) _), matAdd_assoc]

/-- Bezout identity between `(X - a)^m` and `prodFactors L` when `a ∉ L.map Prod.fst`. -/
theorem bezout_linear_prodFactors {a : K} {m : Nat} {L : List (K × Nat)}
    (ha : a ∉ L.map Prod.fst) :
    ∃ u v : Poly K, ∀ {n : Nat} (D : Mat K n),
      matAdd (matMul (matEval u D) (matEval (pPow (pLinear a) m) D))
             (matMul (matEval v D) (matEval (prodFactors L) D)) = matId n := by
  induction L with
  | nil =>
    refine ⟨[], pOne, ?_⟩
    intro n D
    simp [prodFactors, matEval_one, matEval, matMul_id_left, matMul_zero_left, matAdd_zero_left]
  | cons hd tl ih =>
    rcases hd with ⟨b, k⟩
    simp only [List.map_cons, List.mem_cons, not_or] at ha
    obtain ⟨u1, v1, h1⟩ := bezout_linear_pow ha.1 m k
    obtain ⟨u2, v2, h2⟩ := ih ha.2
    -- 1 = u1 * A + v1 * B, 1 = u2 * A + v2 * C
    -- => 1 = (u1 + v1 * B * u2) * A + (v1 * v2) * (B * C)
    refine ⟨pAdd u1 (pMul v1 (pMul (pPow (pLinear b) k) u2)), pMul v1 v2, ?_⟩
    intro n D
    have hmul := congrArg (matMul (matMul (matEval v1 D) (matEval (pPow (pLinear b) k) D))) (h2 D)
    rw [matMul_id_right] at hmul
    have hcomb := h1 D
    rw [← hmul] at hcomb
    rw [← hcomb]
    simp only [prodFactors, matEval_add, matEval_mul, matMul_add_left, matMul_add_right, matMul_assoc]
    rw [matAdd_assoc]
    congr 1; congr 1; congr 1
    have hc : matMul (matEval (pPow (pLinear b) k) D) (matEval v2 D) =
              matMul (matEval v2 D) (matEval (pPow (pLinear b) k) D) :=
      matEval_comm _ _ D
    rw [← matMul_assoc (matEval (pPow (pLinear b) k) D) (matEval v2 D), hc, matMul_assoc]

/-- Spectral idempotent polynomials for a nonempty nodup list `L` of `(eigenvalue, multiplicity)`:
    1. `∑ Q_j(D) = I` identically for all matrices `D`,
    2. Each `(X - λ_j)^{m_j} * Q_j` is a polynomial multiple of `prodFactors L`,
    3. For `i ≠ j`, `Q_i * Q_j` is a polynomial multiple of `prodFactors L`. -/
theorem exists_spectral_polys :
    ∀ (L : List (K × Nat)), L ≠ [] → (L.map Prod.fst).Nodup →
      ∃ Qs : List (K × Nat × Poly K),
        Qs.map (fun x => (x.1, x.2.1)) = L ∧
        (∀ {n : Nat} (D : Mat K n),
          matSum (Qs.map (fun x => matEval x.2.2 D)) = matId n) ∧
        (∀ x ∈ Qs, ∃ w : Poly K, ∀ {n : Nat} (D : Mat K n),
          matMul (matEval (pPow (pLinear x.1) x.2.1) D) (matEval x.2.2 D) =
          matMul (matEval w D) (matEval (prodFactors L) D)) ∧
        (∀ i j : Nat, (hi : i < Qs.length) → (hj : j < Qs.length) → i ≠ j →
          ∃ w : Poly K, ∀ {n : Nat} (D : Mat K n),
            matMul (matEval (Qs[i]'hi).2.2 D) (matEval (Qs[j]'hj).2.2 D) =
            matMul (matEval w D) (matEval (prodFactors L) D)) := by
  intro L
  induction L with
  | nil => intro hne; exact False.elim (hne rfl)
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    intro _ hnodup
    cases tl with
    | nil =>
      refine ⟨[(a, m, pOne)], rfl, ?_, ?_, ?_⟩
      · intro n D
        simp [matSum, matEval_one, matAdd_zero_right]
      · intro x hx
        cases hx with
        | head =>
          refine ⟨pOne, ?_⟩
          intro n D
          simp [prodFactors, matEval_mul, matEval_one, matMul_id_left, matMul_id_right]
        | tail _ h => cases h
      · intro i j hi hj hne
        simp only [List.length_cons, List.length_nil] at hi hj
        omega
    | cons hd2 tl2 =>
      let tl' := hd2 :: tl2
      have hnodup' : a ∉ tl'.map Prod.fst ∧ (tl'.map Prod.fst).Nodup := by
        simpa [tl', List.map_cons, List.nodup_cons] using hnodup
      have htl_ne : tl' ≠ [] := List.cons_ne_nil hd2 tl2
      obtain ⟨u, v, huv⟩ := bezout_linear_prodFactors (a := a) (m := m) (L := tl') hnodup'.1
      obtain ⟨Qs, hmap, hsum, hann, horth⟩ := ih htl_ne hnodup'.2
      let P_head : Poly K := pMul v (prodFactors tl')
      let P_tail : Poly K := pMul u (pPow (pLinear a) m)
      let Qs' : List (K × Nat × Poly K) :=
        (a, m, P_head) :: Qs.map (fun x => (x.1, x.2.1, pMul P_tail x.2.2))
      refine ⟨Qs', ?_, ?_, ?_, ?_⟩
      · simp only [Qs', List.map_cons, List.map_map]
        exact congrArg ((a, m) :: ·) hmap
      · intro n D
        simp only [Qs', List.map_cons, List.map_map, matSum]
        have htail_sum :
            matSum (Qs.map ((fun x : K × Nat × Poly K => matEval x.2.2 D) ∘
                            fun x => (x.1, x.2.1, pMul P_tail x.2.2))) =
            matMul (matEval P_tail D) (matSum (Qs.map (fun x => matEval x.2.2 D))) := by
          rw [matMul_sum_right, List.map_map]
          congr 1
          apply List.map_congr_left
          intro x _
          exact matEval_mul P_tail x.2.2 D
        rw [htail_sum, hsum D, matMul_id_right]
        simp only [P_head, P_tail, matEval_mul]
        rw [matAdd_comm]
        exact huv D
      · intro x hx
        simp only [Qs', List.mem_cons] at hx
        cases hx with
        | inl hhead =>
          subst hhead
          refine ⟨v, ?_⟩
          intro n D
          change matMul (matEval (pPow (pLinear a) m) D) (matEval P_head D) =
                 matMul (matEval v D) (matEval (prodFactors ((a, m) :: tl')) D)
          simp only [P_head, prodFactors, matEval_mul]
          rw [← matMul_assoc, matEval_comm (pPow (pLinear a) m) v D, matMul_assoc]
        | inr hx' =>
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
          obtain ⟨w, hw⟩ := hann y hy
          refine ⟨pMul u w, ?_⟩
          intro n D
          change matMul (matEval (pPow (pLinear y.1) y.2.1) D) (matEval (pMul P_tail y.2.2) D) =
                 matMul (matEval (pMul u w) D) (matEval (prodFactors ((a, m) :: tl')) D)
          simp only [P_tail, prodFactors, matEval_mul]
          rw [← matMul_assoc, ← matEval_mul u (pPow (pLinear a) m) D,
              matEval_comm (pPow (pLinear y.1) y.2.1) (pMul u (pPow (pLinear a) m)) D,
              matEval_mul, matMul_assoc, matMul_assoc, hw D]
          rw [← matMul_assoc (matEval (pPow (pLinear a) m) D) (matEval w D),
              matEval_comm (pPow (pLinear a) m) w D, matMul_assoc, ← matMul_assoc]
      · intro i j hi hj hne
        simp only [Qs', List.length_cons, List.length_map] at hi hj
        cases i with
        | zero =>
          cases j with
          | zero => exact False.elim (hne rfl)
          | succ j' =>
            have hj' : j' < Qs.length := by omega
            refine ⟨pMul v (pMul u (Qs[j']'hj').2.2), ?_⟩
            intro n D
            simp only [Qs', List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
            change matMul (matEval P_head D) (matEval (pMul P_tail (Qs[j']'hj').2.2) D) =
                   matMul (matEval (pMul v (pMul u (Qs[j']'hj').2.2)) D) (matEval (prodFactors ((a, m) :: tl')) D)
            simp only [P_head, P_tail, matEval_mul]
            have hpf : matEval (prodFactors ((a, m) :: tl')) D =
                       matMul (matEval (pPow (pLinear a) m) D) (matEval (prodFactors tl') D) := by
              simp [prodFactors, matEval_mul]
            rw [hpf]
            let V := matEval v D
            let U := matEval u D
            let Pa := matEval (pPow (pLinear a) m) D
            let Ptl := matEval (prodFactors tl') D
            let Qj := matEval (Qs[j']'hj').2.2 D
            have c1 : matMul Ptl U = matMul U Ptl := matEval_comm _ _ D
            have c2 : matMul Ptl Pa = matMul Pa Ptl := matEval_comm _ _ D
            have c3 : matMul (matMul Pa Ptl) Qj = matMul Qj (matMul Pa Ptl) := by
              rw [← matEval_mul]; exact matEval_comm _ _ D
            change matMul (matMul V Ptl) (matMul (matMul U Pa) Qj) =
                   matMul (matMul V (matMul U Qj)) (matMul Pa Ptl)
            calc matMul (matMul V Ptl) (matMul (matMul U Pa) Qj)
                = matMul V (matMul (matMul Ptl (matMul U Pa)) Qj) := by
                    simp only [matMul_assoc]
              _ = matMul V (matMul (matMul U (matMul Pa Ptl)) Qj) := by
                    rw [← matMul_assoc Ptl U Pa, c1, matMul_assoc U Ptl Pa, c2]
              _ = matMul V (matMul U (matMul (matMul Pa Ptl) Qj)) := by
                    simp only [matMul_assoc]
              _ = matMul V (matMul U (matMul Qj (matMul Pa Ptl))) := by
                    rw [c3]
              _ = matMul (matMul V (matMul U Qj)) (matMul Pa Ptl) := by
                    simp only [matMul_assoc]
        | succ i' =>
          cases j with
          | zero =>
            have hi' : i' < Qs.length := by omega
            refine ⟨pMul u (pMul v (Qs[i']'hi').2.2), ?_⟩
            intro n D
            simp only [Qs', List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
            change matMul (matEval (pMul P_tail (Qs[i']'hi').2.2) D) (matEval P_head D) =
                   matMul (matEval (pMul u (pMul v (Qs[i']'hi').2.2)) D) (matEval (prodFactors ((a, m) :: tl')) D)
            simp only [P_head, P_tail, matEval_mul]
            have hpf : matEval (prodFactors ((a, m) :: tl')) D =
                       matMul (matEval (pPow (pLinear a) m) D) (matEval (prodFactors tl') D) := by
              simp [prodFactors, matEval_mul]
            rw [hpf]
            let V := matEval v D
            let U := matEval u D
            let Pa := matEval (pPow (pLinear a) m) D
            let Ptl := matEval (prodFactors tl') D
            let Qi := matEval (Qs[i']'hi').2.2 D
            have c1 : matMul Qi V = matMul V Qi := matEval_comm _ _ D
            have c2 : matMul Pa V = matMul V Pa := matEval_comm _ _ D
            have c3 : matMul Pa Qi = matMul Qi Pa := matEval_comm _ _ D
            change matMul (matMul (matMul U Pa) Qi) (matMul V Ptl) =
                   matMul (matMul U (matMul V Qi)) (matMul Pa Ptl)
            calc matMul (matMul (matMul U Pa) Qi) (matMul V Ptl)
                = matMul U (matMul Pa (matMul (matMul Qi V) Ptl)) := by
                    simp only [matMul_assoc]
              _ = matMul U (matMul (matMul Pa V) (matMul Qi Ptl)) := by
                    rw [c1]; simp only [matMul_assoc]
              _ = matMul U (matMul V (matMul (matMul Pa Qi) Ptl)) := by
                    rw [c2]; simp only [matMul_assoc]
              _ = matMul (matMul U (matMul V Qi)) (matMul Pa Ptl) := by
                    rw [c3]; simp only [matMul_assoc]
          | succ j' =>
            have hi' : i' < Qs.length := by omega
            have hj' : j' < Qs.length := by omega
            have hne' : i' ≠ j' := by omega
            obtain ⟨w, hw⟩ := horth i' j' hi' hj' hne'
            refine ⟨pMul P_tail (pMul u w), ?_⟩
            intro n D
            simp only [Qs', List.getElem_cons_succ, List.getElem_map]
            change matMul (matEval (pMul P_tail (Qs[i']'hi').2.2) D) (matEval (pMul P_tail (Qs[j']'hj').2.2) D) =
                   matMul (matEval (pMul P_tail (pMul u w)) D) (matEval (prodFactors ((a, m) :: tl')) D)
            simp only [matEval_mul]
            have hpf : matEval (prodFactors ((a, m) :: tl')) D =
                       matMul (matEval (pPow (pLinear a) m) D) (matEval (prodFactors tl') D) := by
              simp [prodFactors, matEval_mul]
            rw [hpf]
            let Pt := matEval P_tail D
            let Qi := matEval (Qs[i']'hi').2.2 D
            let Qj := matEval (Qs[j']'hj').2.2 D
            have c1 : matMul Qi Pt = matMul Pt Qi := matEval_comm _ _ D
            have c2 : matMul (matEval (pPow (pLinear a) m) D) (matEval w D) =
                      matMul (matEval w D) (matEval (pPow (pLinear a) m) D) := matEval_comm _ _ D
            change matMul (matMul Pt Qi) (matMul Pt Qj) =
                   matMul (matMul Pt (matMul (matEval u D) (matEval w D)))
                          (matMul (matEval (pPow (pLinear a) m) D) (matEval (prodFactors tl') D))
            calc matMul (matMul Pt Qi) (matMul Pt Qj)
                = matMul Pt (matMul (matMul Qi Pt) Qj) := by simp only [matMul_assoc]
              _ = matMul Pt (matMul Pt (matMul Qi Qj)) := by rw [c1]; simp only [matMul_assoc]
              _ = matMul Pt (matMul (matMul (matEval u D) (matEval (pPow (pLinear a) m) D))
                                    (matMul (matEval w D) (matEval (prodFactors tl') D))) := by
                    have hPt : Pt = matMul (matEval u D) (matEval (pPow (pLinear a) m) D) :=
                      matEval_mul u (pPow (pLinear a) m) D
                    rw [hw D]; congr 1; rw [hPt]
              _ = matMul (matMul Pt (matMul (matEval u D) (matEval w D)))
                         (matMul (matEval (pPow (pLinear a) m) D) (matEval (prodFactors tl') D)) := by
                    simp only [matMul_assoc]
                    congr 1; congr 1
                    rw [← matMul_assoc (matEval (pPow (pLinear a) m) D) (matEval w D), c2,
                        matMul_assoc]

/-! ### Linear Dependence and Existence of an Annihilating Polynomial -/

/-- Any `m + 1` vectors in `K^m` are linearly dependent. -/
theorem exists_lin_dep :
    ∀ (m : Nat) (vs : Fin (m + 1) → Vec K m),
      ∃ c : Vec K (m + 1), (∃ i, c i ≠ 0) ∧
        ∀ j : Fin m, finSum (fun i => c i * vs i j) = 0 := by
  intro m
  induction m with
  | zero =>
    intro vs
    refine ⟨fun _ => 1, ⟨⟨0, by omega⟩, one_ne_zero_k⟩, fun j => Fin.elim0 j⟩
  | succ m ih =>
    intro vs
    -- Check whether all vectors have 0 in the last coordinate `Fin.last m`
    by_cases hall : ∀ i : Fin (m + 2), vs i (Fin.last m) = 0
    · -- Apply IH to the first `m + 1` vectors restricted to the first `m` coordinates
      let vs' : Fin (m + 1) → Vec K m := fun i j => vs i.castSucc j.castSucc
      obtain ⟨c', ⟨i0, hi0⟩, hsum'⟩ := ih vs'
      let c : Vec K (m + 2) := fun i =>
        if h : i.val < m + 1 then c' ⟨i.val, h⟩ else 0
      refine ⟨c, ⟨i0.castSucc, ?_⟩, ?_⟩
      · show c i0.castSucc ≠ 0
        have hlt : i0.castSucc.val < m + 1 := i0.isLt
        simp only [c, hlt, dite_true]
        exact hi0
      · intro j
        rw [finSum]
        have hlast : c (Fin.last (m + 1)) = 0 := by simp [c]
        rw [hlast, zero_mul_k, add_zero_k]
        by_cases hj : j.val = m
        · have hj_eq : j = Fin.last m := Fin.ext hj
          rw [hj_eq]
          apply finSum_eq_zero_of_all_zero
          intro i; rw [hall i.castSucc, mul_zero_k]
        · have hlt : j.val < m := by have := j.isLt; omega
          let j' : Fin m := ⟨j.val, hlt⟩
          have hj_eq : j = j'.castSucc := Fin.ext rfl
          rw [hj_eq]
          have heq : finSum (fun i : Fin (m + 1) => c i.castSucc * vs i.castSucc j'.castSucc) =
                     finSum (fun i : Fin (m + 1) => c' i * vs' i j') := by
            apply finSum_congr; intro i
            simp [c, vs', i.isLt]
          rw [heq]
          exact hsum' j'
    · -- Some `p` has `vs p (Fin.last m) ≠ 0`; eliminate the last coordinate!
      have hex : ∃ p : Fin (m + 2), vs p (Fin.last m) ≠ 0 :=
        Classical.byContradiction fun h => hall fun i =>
          Classical.byContradiction fun hne => h ⟨i, hne⟩
      obtain ⟨p, hp⟩ := hex
      -- Map `Fin (m + 1)` to `Fin (m + 2) \ {p}` via `p.succAbove`
      let idx : Fin (m + 1) → Fin (m + 2) := fun i =>
        if i.val < p.val then i.castSucc else i.succ
      have hidx_ne : ∀ i : Fin (m + 1), idx i ≠ p := by
        intro i h
        simp only [idx] at h
        by_cases hi : i.val < p.val
        · simp only [hi, ite_true] at h
          have : i.val = p.val := congrArg Fin.val h
          omega
        · simp only [hi, ite_false] at h
          have : i.val + 1 = p.val := congrArg Fin.val h
          omega
      let alpha : Fin (m + 1) → K := fun i => vs (idx i) (Fin.last m) * fInv (vs p (Fin.last m))
      let ws : Fin (m + 1) → Vec K m := fun i j =>
        vs (idx i) j.castSucc - alpha i * vs p j.castSucc
      obtain ⟨d, ⟨i0, hi0⟩, hsum_w⟩ := ih ws
      -- Combine: c(idx i) = d i, c(p) = - ∑_i d i * alpha i
      let c : Vec K (m + 2) := fun k =>
        if hlt : k.val < p.val then d ⟨k.val, by omega⟩
        else if heq : k.val = p.val then -(finSum (fun i => d i * alpha i))
        else d ⟨k.val - 1, by have := k.isLt; omega⟩
      have hc_p : c p = -(finSum (fun i => d i * alpha i)) := by
        simp [c]
      have hc_idx : ∀ i : Fin (m + 1), c (idx i) = d i := by
        intro i
        simp only [idx]
        by_cases hi : i.val < p.val
        · simp only [hi, ite_true, c, Fin.val_castSucc, dite_true]
        · simp only [hi, ite_false, c, Fin.val_succ]
          have h1 : ¬ (i.val + 1 < p.val) := by omega
          have h2 : ¬ (i.val + 1 = p.val) := by omega
          simp only [h1, h2, dite_false]
          have hfin : (⟨i.val + 1 - 1, by have := i.isLt; omega⟩ : Fin (m + 1)) = i :=
            Fin.ext (by simp)
          exact congrArg d hfin
      -- Split `finSum` over `Fin (m + 2)` into `p` plus `idx i` for `i : Fin (m + 1)`
      have hsplit_sum : ∀ f : Fin (m + 2) → K,
          finSum f = f p + finSum (fun i : Fin (m + 1) => f (idx i)) := by
        intro f
        have hgen : ∀ (N : Nat) (q : Fin (N + 1)) (g : Fin (N + 1) → K),
            finSum g = g q + finSum (fun i : Fin N => g (if i.val < q.val then i.castSucc else i.succ)) := by
          intro N
          induction N with
          | zero =>
            intro q g
            have hq : q = Fin.last 0 := Fin.ext (by have := q.isLt; omega)
            subst hq
            simp [finSum, zero_add_k, add_zero_k]
          | succ N ihN =>
            intro q g
            by_cases hq : q.val = N + 1
            · have hq_eq : q = Fin.last (N + 1) := Fin.ext hq
              subst hq_eq
              rw [finSum, add_comm_k]
              apply congrArg (g (Fin.last (N + 1)) + ·)
              apply finSum_congr; intro i
              simp [i.isLt]
            · have hqlt : q.val < N + 1 := by have := q.isLt; omega
              let q' : Fin (N + 1) := ⟨q.val, hqlt⟩
              have hq_eq : q = q'.castSucc := Fin.ext rfl
              rw [hq_eq, finSum, ihN q' (fun i => g i.castSucc), add_assoc_k]
              apply congrArg (g q'.castSucc + ·)
              rw [finSum]
              have hlast_idx : ¬ (N < q'.val) := by omega
              simp only [Fin.val_last, Fin.val_castSucc, hlast_idx, ite_false]
              have hlast_eq : (Fin.last N).succ = Fin.last (N + 1) := Fin.ext rfl
              rw [hlast_eq]
              congr 1
              apply finSum_congr; intro i
              by_cases hi : i.val < q'.val
              · simp [hi]
              · simp [hi]
        exact hgen (m + 1) p f
      refine ⟨c, ⟨idx i0, by rw [hc_idx i0]; exact hi0⟩, ?_⟩
      intro j
      rw [hsplit_sum (fun k => c k * vs k j)]
      rw [hc_p]
      have hterm_eq : finSum (fun i : Fin (m + 1) => c (idx i) * vs (idx i) j) =
                      finSum (fun i : Fin (m + 1) => d i * vs (idx i) j) := by
        apply finSum_congr; intro i; rw [hc_idx i]
      rw [hterm_eq]
      by_cases hj : j.val = m
      · have hj_eq : j = Fin.last m := Fin.ext hj
        rw [hj_eq]
        rw [neg_mul_k, ← finSum_mul_right]
        have hmatch : finSum (fun i : Fin (m + 1) => (d i * alpha i) * vs p (Fin.last m)) =
                      finSum (fun i : Fin (m + 1) => d i * vs (idx i) (Fin.last m)) := by
          apply finSum_congr; intro i
          simp only [alpha]
          rw [mul_assoc_k, mul_assoc_k, inv_mul_cancel_k hp, mul_one_k]
        rw [hmatch, add_left_neg_k]
      · have hlt : j.val < m := by have := j.isLt; omega
        let j' : Fin m := ⟨j.val, hlt⟩
        have hj_eq : j = j'.castSucc := Fin.ext rfl
        rw [hj_eq]
        rw [neg_mul_k, ← finSum_mul_right, add_comm_k, ← sub_eq_add_neg, ← finSum_sub]
        have hmatch : finSum (fun i : Fin (m + 1) => d i * vs (idx i) j'.castSucc - (d i * alpha i) * vs p j'.castSucc) =
                      finSum (fun i : Fin (m + 1) => d i * ws i j') := by
          apply finSum_congr; intro i
          simp only [ws, left_distrib_sub, mul_assoc_k]
        rw [hmatch]
        exact hsum_w j'

/-- Convert a coefficient vector `c : Fin m → K` into a polynomial `Poly K`. -/
def vecToPoly : {m : Nat} → Vec K m → Poly K
  | 0, _ => []
  | m + 1, c => c ⟨0, by omega⟩ :: vecToPoly (fun i : Fin m => c i.succ)

theorem matEval_vecToPoly {n : Nat} :
    ∀ (m : Nat) (c : Vec K m) (D : Mat K n) (i j : Fin n),
      matEval (vecToPoly c) D i j = finSum (fun k : Fin m => c k * matPow D k.val i j) := by
  intro m
  induction m with
  | zero =>
    intro c D i j; rfl
  | succ m ih =>
    intro c D i j
    simp only [vecToPoly, matEval, matAdd, matSmul]
    -- Split `finSum` over `Fin (m + 1)` at index 0
    have hsplit0 : ∀ (N : Nat) (g : Fin (N + 1) → K),
        finSum g = g ⟨0, by omega⟩ + finSum (fun k : Fin N => g k.succ) := by
      intro N
      induction N with
      | zero => intro g; simp [finSum, zero_add_k, add_zero_k]
      | succ N' ihN' =>
        intro g
        rw [finSum, ihN' (fun k => g k.castSucc), add_assoc_k]
        rfl
    rw [hsplit0 m]
    simp only [matPow]
    apply congrArg (c ⟨0, by omega⟩ * matId n i j + ·)
    -- Show `(D * matEval (vecToPoly c') D) i j = finSum (fun k => c k.succ * (D * D^k) i j)`
    have hmul : matMul D (matEval (vecToPoly (fun k : Fin m => c k.succ)) D) i j =
                finSum (fun r : Fin n => D i r * finSum (fun k : Fin m => c k.succ * matPow D k.val r j)) := by
      simp only [matMul]
      apply finSum_congr; intro r
      rw [ih (fun k => c k.succ) D r j]
    rw [hmul]
    calc finSum (fun r : Fin n => D i r * finSum (fun k : Fin m => c k.succ * matPow D k.val r j))
        = finSum (fun r : Fin n => finSum (fun k : Fin m => D i r * (c k.succ * matPow D k.val r j))) := by
            apply finSum_congr; intro r; rw [← finSum_mul_left]
      _ = finSum (fun k : Fin m => finSum (fun r : Fin n => D i r * (c k.succ * matPow D k.val r j))) :=
            finSum_comm _
      _ = finSum (fun k : Fin m => c k.succ * matMul D (matPow D k.val) i j) := by
            apply finSum_congr; intro k
            simp only [matMul]
            rw [← finSum_mul_left]
            apply finSum_congr; intro r
            rw [← mul_assoc_k, mul_comm_k (D i r) (c k.succ), mul_assoc_k]

theorem pNonZero_vecToPoly :
    ∀ {m : Nat} {c : Vec K m}, (∃ i, c i ≠ 0) → pNonZero (vecToPoly c) := by
  intro m
  induction m with
  | zero => intro c ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    intro c ⟨i, hi⟩
    simp only [vecToPoly, pNonZero]
    by_cases h0 : i.val = 0
    · left
      have heq : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [← heq]; exact hi
    · right
      have hpos : i.val - 1 < m := by have := i.isLt; omega
      let i' : Fin m := ⟨i.val - 1, hpos⟩
      have heq : i = i'.succ := Fin.ext (by simp [i']; omega)
      rw [heq] at hi
      exact ih ⟨i', hi⟩

/-- Every `n × n` matrix `D` over a field `K` has a nonzero annihilating polynomial. -/
theorem exists_annihilating_poly {n : Nat} (D : Mat K n) :
    ∃ p : Poly K, pNonZero p ∧ matEval p D = matZero n := by
  -- Flatten `Mat K n` into `Vec K (n * n)`
  by_cases hn : n = 0
  · subst hn
    refine ⟨pOne, Or.inl one_ne_zero_k, ?_⟩
    funext i; exact Fin.elim0 i
  · have hpos : n > 0 := Nat.pos_of_ne_zero hn
    let vs : Fin (n * n + 1) → Vec K (n * n) := fun k idx =>
      let r : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
      let c : Fin n := ⟨idx.val % n, Nat.mod_lt idx.val hpos⟩
      matPow D k.val r c
    obtain ⟨coeff, hne, hsum⟩ := exists_lin_dep (n * n) vs
    refine ⟨vecToPoly coeff, pNonZero_vecToPoly hne, ?_⟩
    funext i j
    rw [matEval_vecToPoly]
    have hidx : i.val * n + j.val < n * n := by
      have hi := i.isLt; have hj := j.isLt
      have h1 : i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left hj (i.val * n)
      have h2 : i.val * n + n = (i.val + 1) * n := by rw [Nat.succ_mul]
      have h3 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
      omega
    have h0 := hsum ⟨i.val * n + j.val, hidx⟩
    have hdiv : (i.val * n + j.val) / n = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * n + j.val) % n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have heq : finSum (fun k : Fin (n * n + 1) => coeff k * matPow D k.val i j) =
               finSum (fun k : Fin (n * n + 1) => coeff k * vs k ⟨i.val * n + j.val, hidx⟩) := by
      apply finSum_congr; intro k
      simp only [vs]
      congr 1
      have hr : i = ⟨(i.val * n + j.val) / n, Nat.div_lt_of_lt_mul hidx⟩ := Fin.ext hdiv.symm
      have hc : j = ⟨(i.val * n + j.val) % n, Nat.mod_lt (i.val * n + j.val) hpos⟩ := Fin.ext hmod.symm
      rw [← hr, ← hc]
    rw [heq, h0]
    rfl

/-- **Spectral / Jordan–Chevalley Decomposition Theorem** for any matrix `D : Mat K n`
    over an algebraically closed field `K`:
    There exist finitely many distinct eigenvalues `λ_j`, positive multiplicities `m_j`,
    and spectral projection matrices `P_j` (polynomials in `D`) such that:
    1. `∑ P_j = I`,
    2. `P_i * P_j = 0` for `i ≠ j`, `P_j * P_j = P_j`,
    3. `(D - λ_j I)^{m_j} * P_j = 0`,
    4. Setting `D_s = ∑ λ_j P_j` and `D_n = D - D_s`, we have `D = D_s + D_n`,
       `D_s` and `D_n` commute with `D` and each other, and `D_n^M = 0` for some `M`. -/
structure SpectralDecomp {K : Type u} [Field K] {n : Nat} (D : Mat K n) where
  blocks : List (K × Nat × Mat K n)
  nodup_eigs : (blocks.map Prod.fst).Nodup
  sum_proj : matSum (blocks.map (fun x => x.2.2)) = matId n
  comm_D : ∀ x ∈ blocks, matMul D x.2.2 = matMul x.2.2 D
  orth : ∀ i j : Nat, (hi : i < blocks.length) → (hj : j < blocks.length) → i ≠ j →
    matMul (blocks[i]'hi).2.2 (blocks[j]'hj).2.2 = matZero n
  nilp_block : ∀ x ∈ blocks,
    matMul (matPow (matSub D (matSmul x.1 (matId n))) x.2.1) x.2.2 = matZero n

def SpectralDecomp.semisimple {n : Nat} {D : Mat K n} (S : SpectralDecomp D) : Mat K n :=
  matSum (S.blocks.map (fun x => matSmul x.1 x.2.2))

def SpectralDecomp.nilpotent {n : Nat} {D : Mat K n} (S : SpectralDecomp D) : Mat K n :=
  matSub D S.semisimple

theorem exists_spectral_decomp [AlgClosed K] {n : Nat} (D : Mat K n) :
    Nonempty (SpectralDecomp D) := by
  obtain ⟨p, hnz, hp0⟩ := exists_annihilating_poly D
  obtain ⟨c, L, hc, hnodup, hfac⟩ := exists_poly_factorization (pDeg p) p (Nat.le_refl _) hnz
  have hL0 : matEval (prodFactors L) D = matZero n := by
    have h1 := hfac D
    rw [hp0] at h1
    have h2 := congrArg (matSmul (fInv c)) h1.symm
    rw [matSmul_smul, inv_mul_cancel_k hc, matSmul_one, matSmul_zero_mat] at h2
    exact h2
  by_cases hL : L = []
  · subst hL
    simp only [prodFactors, matEval_one] at hL0
    exact ⟨⟨[], List.nodup_nil, hL0.symm, fun _ h => False.elim (by cases h),
            fun _ _ hi => False.elim (by cases hi), fun _ h => False.elim (by cases h)⟩⟩
  · obtain ⟨Qs, hmap, hsum, hann, horth⟩ := exists_spectral_polys L hL hnodup
    let blocks := Qs.map (fun x => (x.1, x.2.1, matEval x.2.2 D))
    refine ⟨⟨blocks, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have : blocks.map Prod.fst = L.map Prod.fst := by
        rw [← hmap]; simp [blocks, List.map_map]
      rw [this]; exact hnodup
    · simp only [blocks, List.map_map]
      exact hsum D
    · intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact matEval_comm_D y.2.2 D
    · intro i j hi hj hne
      simp only [blocks, List.length_map] at hi hj
      obtain ⟨w, hw⟩ := horth i j hi hj hne
      simp only [blocks, List.getElem_map]
      rw [hw D, hL0, matMul_zero_right]
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨w, hw⟩ := hann y hy
      simp only []
      rw [← matEval_linear y.1 D, ← matEval_pow, hw D, hL0, matMul_zero_right]

/-! ### Properties of Spectral Decomposition -/

theorem matSum_pick {n : Nat} : ∀ (L : List (Mat K n)) (k : Nat) (hk : k < L.length),
    (∀ r : Nat, (hr : r < L.length) → r ≠ k → L[r]'hr = matZero n) →
    matSum L = L[k]'hk := by
  intro L
  induction L with
  | nil => intro k hk; cases hk
  | cons hd tl ih =>
    intro k hk hzero
    cases k with
    | zero =>
      simp only [matSum, List.getElem_cons_zero]
      have htl : matSum tl = matZero n := by
        apply matSum_all_zero; intro M hM
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hM
        exact hzero (r + 1) (by simp; omega) (by omega)
      rw [htl, matAdd_zero_right]
    | succ k' =>
      simp only [matSum, List.getElem_cons_succ]
      have hhd : hd = matZero n := hzero 0 (by simp) (by omega)
      rw [hhd, matAdd_zero_left]
      apply ih k' (by simp at hk; omega)
      intro r hr hrne
      exact hzero (r + 1) (by simp; omega) (by omega)

theorem SpectralDecomp.mem_comm {n : Nat} {D : Mat K n} (S : SpectralDecomp D)
    {i j : Nat} (hi : i < S.blocks.length) (hj : j < S.blocks.length) :
    matMul (S.blocks[i]'hi).2.2 (S.blocks[j]'hj).2.2 =
    if i = j then (S.blocks[i]'hi).2.2 else matZero n := by
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have hsum : matMul (S.blocks[i]'hi).2.2 (matSum (S.blocks.map (fun x => x.2.2))) =
                (S.blocks[i]'hi).2.2 := by
      rw [S.sum_proj, matMul_id_right]
    rw [matMul_sum_right, List.map_map] at hsum
    have hlen : (S.blocks.map ((fun M => matMul (S.blocks[i]'hi).2.2 M) ∘ fun x => x.2.2)).length =
                S.blocks.length := by simp
    have hres := matSum_pick _ i (by rw [hlen]; exact hi) (by
      intro r hr hrne
      rw [List.getElem_map]
      exact S.orth i r hi (by rw [hlen] at hr; exact hr) (Ne.symm hrne))
    rw [List.getElem_map] at hres
    exact hres.symm.trans hsum
  · simp only [hij, ite_false]
    exact S.orth i j hi hj hij

theorem SpectralDecomp.semisimple_mul_proj {n : Nat} {D : Mat K n} (S : SpectralDecomp D)
    {j : Nat} (hj : j < S.blocks.length) :
    matMul S.semisimple (S.blocks[j]'hj).2.2 =
    matSmul (S.blocks[j]'hj).1 (S.blocks[j]'hj).2.2 := by
  simp only [SpectralDecomp.semisimple]
  rw [matMul_sum_left, List.map_map]
  have hlen : (S.blocks.map ((fun M => matMul M (S.blocks[j]'hj).2.2) ∘ fun x => matSmul x.1 x.2.2)).length =
              S.blocks.length := by simp
  have hres := matSum_pick _ j (by rw [hlen]; exact hj) (by
    intro r hr hrne
    rw [List.getElem_map]
    simp only [Function.comp_apply, matMul_smul_left]
    rw [S.orth r j (by rw [hlen] at hr; exact hr) hj hrne, matSmul_zero_mat])
  rw [hres, List.getElem_map]
  simp only [Function.comp_apply, matMul_smul_left]
  have hidem := S.mem_comm hj hj
  simp only [ite_true] at hidem
  rw [hidem]

theorem SpectralDecomp.proj_mul_semisimple {n : Nat} {D : Mat K n} (S : SpectralDecomp D)
    {j : Nat} (hj : j < S.blocks.length) :
    matMul (S.blocks[j]'hj).2.2 S.semisimple =
    matSmul (S.blocks[j]'hj).1 (S.blocks[j]'hj).2.2 := by
  simp only [SpectralDecomp.semisimple]
  rw [matMul_sum_right, List.map_map]
  have hlen : (S.blocks.map ((fun M => matMul (S.blocks[j]'hj).2.2 M) ∘ fun x => matSmul x.1 x.2.2)).length =
              S.blocks.length := by simp
  have hres := matSum_pick _ j (by rw [hlen]; exact hj) (by
    intro r hr hrne
    rw [List.getElem_map]
    simp only [Function.comp_apply, matMul_smul_right]
    rw [S.orth j r hj (by rw [hlen] at hr; exact hr) (Ne.symm hrne), matSmul_zero_mat])
  rw [hres, List.getElem_map]
  simp only [Function.comp_apply, matMul_smul_right]
  have hidem := S.mem_comm hj hj
  simp only [ite_true] at hidem
  rw [hidem]

theorem SpectralDecomp.nilpotent_mul_proj {n : Nat} {D : Mat K n} (S : SpectralDecomp D)
    {j : Nat} (hj : j < S.blocks.length) :
    matMul S.nilpotent (S.blocks[j]'hj).2.2 =
    matMul (matSub D (matSmul (S.blocks[j]'hj).1 (matId n))) (S.blocks[j]'hj).2.2 := by
  simp only [SpectralDecomp.nilpotent, matMul_sub_left, S.semisimple_mul_proj hj,
             matMul_smul_left, matMul_id_left]

theorem SpectralDecomp.nilpotent_comm_proj {n : Nat} {D : Mat K n} (S : SpectralDecomp D)
    {j : Nat} (hj : j < S.blocks.length) :
    matMul S.nilpotent (S.blocks[j]'hj).2.2 = matMul (S.blocks[j]'hj).2.2 S.nilpotent := by
  simp only [SpectralDecomp.nilpotent, matMul_sub_left, matMul_sub_right,
             S.semisimple_mul_proj hj, S.proj_mul_semisimple hj,
             S.comm_D (S.blocks[j]'hj) (List.getElem_mem hj)]

theorem SpectralDecomp.nilpotent_pow_proj {n : Nat} {D : Mat K n} (S : SpectralDecomp D)
    {j : Nat} (hj : j < S.blocks.length) :
    ∀ k : Nat, matMul (matPow S.nilpotent k) (S.blocks[j]'hj).2.2 =
      matMul (matPow (matSub D (matSmul (S.blocks[j]'hj).1 (matId n))) k) (S.blocks[j]'hj).2.2 := by
  intro k
  induction k with
  | zero => simp [matPow]
  | succ k ih =>
    have hidem := S.mem_comm hj hj
    simp only [ite_true] at hidem
    have hcomm : matMul (matSub D (matSmul (S.blocks[j]'hj).1 (matId n))) (S.blocks[j]'hj).2.2 =
                 matMul (S.blocks[j]'hj).2.2 (matSub D (matSmul (S.blocks[j]'hj).1 (matId n))) := by
      rw [matMul_sub_left, matMul_sub_right, S.comm_D _ (List.getElem_mem hj),
          matMul_smul_left, matMul_id_left, matMul_smul_right, matMul_id_right]
    have hcomm_k := matPow_mul_comm hcomm k
    calc matMul (matPow S.nilpotent (k + 1)) (S.blocks[j]'hj).2.2
        = matMul S.nilpotent (matMul (matPow S.nilpotent k) (S.blocks[j]'hj).2.2) := by
            rw [matPow, matMul_assoc]
      _ = matMul S.nilpotent (matMul (matPow (matSub D (matSmul (S.blocks[j]'hj).1 (matId n))) k) (S.blocks[j]'hj).2.2) := by
            rw [ih]
      _ = matMul S.nilpotent (matMul (S.blocks[j]'hj).2.2 (matPow (matSub D (matSmul (S.blocks[j]'hj).1 (matId n))) k)) := by
            rw [hcomm_k]
      _ = matMul (matMul S.nilpotent (S.blocks[j]'hj).2.2) (matPow (matSub D (matSmul (S.blocks[j]'hj).1 (matId n))) k) := by
            rw [← matMul_assoc]
      _ = matMul (matMul (matSub D (matSmul (S.blocks[j]'hj).1 (matId n))) (S.blocks[j]'hj).2.2)
                 (matPow (matSub D (matSmul (S.blocks[j]'hj).1 (matId n))) k) := by
            rw [S.nilpotent_mul_proj hj]
      _ = matMul (matSub D (matSmul (S.blocks[j]'hj).1 (matId n)))
                 (matMul (S.blocks[j]'hj).2.2 (matPow (matSub D (matSmul (S.blocks[j]'hj).1 (matId n))) k)) := by
            rw [matMul_assoc]
      _ = matMul (matPow (matSub D (matSmul (S.blocks[j]'hj).1 (matId n))) (k + 1)) (S.blocks[j]'hj).2.2 := by
            rw [← hcomm_k, ← matMul_assoc]; rfl

def listMax : List Nat → Nat
  | [] => 0
  | a :: as => max a (listMax as)

theorem le_listMax : ∀ {L : List Nat} {a : Nat}, a ∈ L → a ≤ listMax L
  | [], _, h => False.elim (by cases h)
  | b :: bs, a, h => by
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ h' => exact Nat.le_trans (le_listMax h') (Nat.le_max_right _ _)

theorem SpectralDecomp.nilpotent_is_nilpotent {n : Nat} {D : Mat K n} (S : SpectralDecomp D) :
    ∃ M : Nat, matPow S.nilpotent M = matZero n := by
  let M := listMax (S.blocks.map (fun x => x.2.1))
  refine ⟨M, ?_⟩
  rw [← matMul_id_right (matPow S.nilpotent M), ← S.sum_proj, matMul_sum_right, List.map_map]
  apply matSum_all_zero
  intro X hX
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hX
  rw [List.getElem_map]
  have hr' : r < S.blocks.length := by simp at hr; exact hr
  simp only [Function.comp_apply]
  rw [S.nilpotent_pow_proj hr' M]
  have hle : (S.blocks[r]'hr').2.1 ≤ M :=
    le_listMax (List.mem_map.mpr ⟨S.blocks[r]'hr', List.getElem_mem hr', rfl⟩)
  have hM : M = (M - (S.blocks[r]'hr').2.1) + (S.blocks[r]'hr').2.1 := by omega
  rw [hM, matPow_add, matMul_assoc, S.nilp_block _ (List.getElem_mem hr'), matMul_zero_right]

end PolyAndSpectral

/-! ## Section 3: General Algebras, Derivations, and Jordan–Chevalley for Der(A) -/

section GenAlgAndDerivations

open Classical

variable {K : Type u} [Field K]

/-- An arbitrary finite-dimensional bilinear algebra on `K^n`. -/
structure GenAlg (K : Type u) [Field K] (n : Nat) where
  mul : Vec K n → Vec K n → Vec K n
  mul_add_left : ∀ x y z, mul (vecAdd x y) z = vecAdd (mul x z) (mul y z)
  mul_add_right : ∀ x y z, mul x (vecAdd y z) = vecAdd (mul x y) (mul x z)
  mul_smul_left : ∀ c x y, mul (vecSmul c x) y = vecSmul c (mul x y)
  mul_smul_right : ∀ c x y, mul x (vecSmul c y) = vecSmul c (mul x y)

def IsGenDer {n : Nat} (A : GenAlg K n) (D : Mat K n) : Prop :=
  ∀ x y : Vec K n,
    matVecMul D (A.mul x y) = vecAdd (A.mul (matVecMul D x) y) (A.mul x (matVecMul D y))

theorem IsGenDer.add {n : Nat} {A : GenAlg K n} {D1 D2 : Mat K n}
    (h1 : IsGenDer A D1) (h2 : IsGenDer A D2) : IsGenDer A (matAdd D1 D2) := by
  intro x y
  have hmv : ∀ (M1 M2 : Mat K n) (v : Vec K n),
      matVecMul (matAdd M1 M2) v = vecAdd (matVecMul M1 v) (matVecMul M2 v) := by
    intro M1 M2 v; funext i; simp only [matVecMul, matAdd, vecAdd]
    rw [← finSum_add]; apply finSum_congr; intro k; exact right_distrib_k _ _ _
  rw [hmv, hmv, hmv, h1 x y, h2 x y, A.mul_add_left, A.mul_add_right]
  funext i; simp only [vecAdd]
  rw [add_assoc_k, add_assoc_k]
  apply congrArg (A.mul (matVecMul D1 x) y i + ·)
  rw [← add_assoc_k, add_comm_k (A.mul x (matVecMul D1 y) i) (A.mul (matVecMul D2 x) y i),
      add_assoc_k]

theorem IsGenDer.smul {n : Nat} {A : GenAlg K n} {D : Mat K n} (c : K)
    (h : IsGenDer A D) : IsGenDer A (matSmul c D) := by
  intro x y
  have hmv : ∀ (v : Vec K n), matVecMul (matSmul c D) v = vecSmul c (matVecMul D v) := by
    intro v; funext i; simp only [matVecMul, matSmul, vecSmul]
    rw [← finSum_mul_left]; apply finSum_congr; intro k; exact mul_assoc_k _ _ _
  rw [hmv, hmv, hmv, h x y, A.mul_smul_left, A.mul_smul_right]
  funext i; simp only [vecSmul, vecAdd, left_distrib_k]

theorem IsGenDer.sub {n : Nat} {A : GenAlg K n} {D1 D2 : Mat K n}
    (h1 : IsGenDer A D1) (h2 : IsGenDer A D2) : IsGenDer A (matSub D1 D2) := by
  have heq : matSub D1 D2 = matAdd D1 (matSmul (-1 : K) D2) := by
    funext i j; simp only [matSub, matAdd, matSmul, sub_eq_add_neg, neg_one_mul_k]
  rw [heq]
  exact h1.add (h2.smul (-1))

theorem IsGenDer.bracket {n : Nat} {A : GenAlg K n} {D1 D2 : Mat K n}
    (h1 : IsGenDer A D1) (h2 : IsGenDer A D2) : IsGenDer A (matBracket D1 D2) := by
  intro x y
  have hmv_sub : ∀ (M1 M2 : Mat K n) (v : Vec K n),
      matVecMul (matSub M1 M2) v = vecSub (matVecMul M1 v) (matVecMul M2 v) := by
    intro M1 M2 v; funext i; simp only [matVecMul, matSub, vecSub]
    rw [← finSum_sub]; apply finSum_congr; intro k; exact right_distrib_sub _ _ _
  have hmul_sub_l : ∀ u v w, A.mul (vecSub u v) w = vecSub (A.mul u w) (A.mul v w) := by
    intro u v w
    have : vecSub u v = vecAdd u (vecSmul (-1 : K) v) := by
      funext i; simp [vecSub, vecAdd, vecSmul, sub_eq_add_neg, neg_one_mul_k]
    rw [this, A.mul_add_left, A.mul_smul_left]
    funext i; simp [vecSub, vecAdd, vecSmul, sub_eq_add_neg, neg_one_mul_k]
  have hmul_sub_r : ∀ u v w, A.mul u (vecSub v w) = vecSub (A.mul u v) (A.mul u w) := by
    intro u v w
    have : vecSub v w = vecAdd v (vecSmul (-1 : K) w) := by
      funext i; simp [vecSub, vecAdd, vecSmul, sub_eq_add_neg, neg_one_mul_k]
    rw [this, A.mul_add_right, A.mul_smul_right]
    funext i; simp [vecSub, vecAdd, vecSmul, sub_eq_add_neg, neg_one_mul_k]
  simp only [matBracket, hmv_sub, matVecMul_mul, hmul_sub_l, hmul_sub_r]
  rw [h2 x y, matVecMul_add, h1 _ y, h1 x _]
  rw [h1 x y, matVecMul_add, h2 _ y, h2 x _]
  funext i
  simp only [vecAdd, vecSub, sub_eq_add_neg, neg_add_k]
  -- Cancel the two cross terms A.mul (D1 x) (D2 y) and A.mul (D2 x) (D1 y)
  let a1 := A.mul (matVecMul D1 (matVecMul D2 x)) y i
  let a2 := A.mul (matVecMul D2 x) (matVecMul D1 y) i
  let a3 := A.mul (matVecMul D1 x) (matVecMul D2 y) i
  let a4 := A.mul x (matVecMul D1 (matVecMul D2 y)) i
  let b1 := A.mul (matVecMul D2 (matVecMul D1 x)) y i
  let b4 := A.mul x (matVecMul D2 (matVecMul D1 y)) i
  change ((a1 + a2) + (a3 + a4)) + ((-b1 + -a3) + (-a2 + -b4)) = (a1 + -b1) + (a4 + -b4)
  -- Group (a1 + -b1), (a2 + -a2), (a3 + -a3), (a4 + -b4)
  calc ((a1 + a2) + (a3 + a4)) + ((-b1 + -a3) + (-a2 + -b4))
      = ((a1 + a4) + (a2 + a3)) + ((-b1 + -b4) + (-a2 + -a3)) := by
          congr 1
          · rw [add_assoc_k a1 a2, ← add_assoc_k a2 a3 a4, add_comm_k (a2 + a3) a4,
                ← add_assoc_k a1 a4]
          · rw [add_assoc_k (-b1) (-a3), add_comm_k (-a3) (-a2 + -b4),
                ← add_assoc_k (-b1) (-a2 + -b4) (-a3), add_comm_k (-a2) (-b4),
                ← add_assoc_k (-b1) (-b4) (-a2), add_assoc_k (-b1 + -b4)]
    _ = ((a1 + a4) + (-b1 + -b4)) + ((a2 + a3) + (-a2 + -a3)) := by
          rw [add_assoc_k (a1 + a4), ← add_assoc_k (a2 + a3),
              add_comm_k (a2 + a3) (-b1 + -b4), add_assoc_k (-b1 + -b4),
              ← add_assoc_k (a1 + a4)]
    _ = ((a1 + -b1) + (a4 + -b4)) + 0 := by
          congr 1
          · rw [add_assoc_k a1 a4, ← add_assoc_k a4 (-b1), add_comm_k a4 (-b1),
                add_assoc_k (-b1) a4, ← add_assoc_k a1 (-b1)]
          · rw [← neg_add_k, add_right_neg_k]
    _ = (a1 + -b1) + (a4 + -b4) := add_zero_k _

/-- Shifted Leibniz rule: for a derivation `D` and scalars `a, b`,
    `(D - (a + b) I)(x * y) = ((D - a I) x) * y + x * ((D - b I) y)`. -/
theorem shifted_leibniz {n : Nat} {A : GenAlg K n} {D : Mat K n} (hD : IsGenDer A D)
    (a b : K) (x y : Vec K n) :
    matVecMul (matSub D (matSmul (a + b) (matId n))) (A.mul x y) =
    vecAdd (A.mul (matVecMul (matSub D (matSmul a (matId n))) x) y)
           (A.mul x (matVecMul (matSub D (matSmul b (matId n))) y)) := by
  have hshift : ∀ (c : K) (v : Vec K n),
      matVecMul (matSub D (matSmul c (matId n))) v = vecSub (matVecMul D v) (vecSmul c v) := by
    intro c v; funext i
    simp only [matVecMul, matSub, matSmul, vecSub, vecSmul]
    have h1 : finSum (fun j => (D i j - c * matId n i j) * v j) =
              finSum (fun j => D i j * v j) - finSum (fun j => (c * matId n i j) * v j) := by
      rw [← finSum_sub]; apply finSum_congr; intro j; exact right_distrib_sub _ _ _
    rw [h1]
    congr 1
    calc finSum (fun j => (c * matId n i j) * v j)
        = finSum (fun j => if i = j then c * v j else 0) := by
            apply finSum_congr; intro j
            simp only [matId]
            by_cases hij : i = j
            · simp [hij, mul_one_k]
            · simp [hij, mul_zero_k, zero_mul_k]
      _ = c * v i := finSum_ite_eq' i (fun j => c * v j)
  have hmul_sub_l : ∀ u v w, A.mul (vecSub u v) w = vecSub (A.mul u w) (A.mul v w) := by
    intro u v w
    have : vecSub u v = vecAdd u (vecSmul (-1 : K) v) := by
      funext i; simp [vecSub, vecAdd, vecSmul, sub_eq_add_neg, neg_one_mul_k]
    rw [this, A.mul_add_left, A.mul_smul_left]
    funext i; simp [vecSub, vecAdd, vecSmul, sub_eq_add_neg, neg_one_mul_k]
  have hmul_sub_r : ∀ u v w, A.mul u (vecSub v w) = vecSub (A.mul u v) (A.mul u w) := by
    intro u v w
    have : vecSub v w = vecAdd v (vecSmul (-1 : K) w) := by
      funext i; simp [vecSub, vecAdd, vecSmul, sub_eq_add_neg, neg_one_mul_k]
    rw [this, A.mul_add_right, A.mul_smul_right]
    funext i; simp [vecSub, vecAdd, vecSmul, sub_eq_add_neg, neg_one_mul_k]
  rw [hshift, hshift, hshift, hD x y, hmul_sub_l, hmul_sub_r, A.mul_smul_left, A.mul_smul_right]
  funext i
  simp only [vecAdd, vecSub, vecSmul, sub_eq_add_neg, right_distrib_k, neg_add_k]
  rw [add_assoc_k, add_assoc_k]
  apply congrArg (A.mul (matVecMul D x) y i + ·)
  rw [← add_assoc_k, add_comm_k (A.mul x (matVecMul D y) i) (-(a * A.mul x y i)), add_assoc_k]

/-- Generalized eigenspace grading: if `(D - a I)^k x = 0` and `(D - b I)^l y = 0`,
    then `(D - (a + b) I)^(k + l) (x * y) = 0`. -/
theorem gen_eigenspace_mul {n : Nat} {A : GenAlg K n} {D : Mat K n} (hD : IsGenDer A D)
    (a b : K) :
    ∀ s k l : Nat, k + l ≤ s →
      ∀ x y : Vec K n,
        matVecMul (matPow (matSub D (matSmul a (matId n))) k) x = vecZero n →
        matVecMul (matPow (matSub D (matSmul b (matId n))) l) y = vecZero n →
        matVecMul (matPow (matSub D (matSmul (a + b) (matId n))) s) (A.mul x y) = vecZero n := by
  intro s
  induction s with
  | zero =>
    intro k l hkl x y hx _
    have hk : k = 0 := by omega
    subst hk
    simp only [matPow] at hx ⊢
    have hx0 : x = vecZero n := by
      have hid : ∀ v : Vec K n, matVecMul (matId n) v = v := by
        intro v; funext i; simp only [matVecMul, matId]
        calc finSum (fun j => (if i = j then (1 : K) else 0) * v j)
            = finSum (fun j => if i = j then v j else 0) := by
                apply finSum_congr; intro j; by_cases h : i = j <;> simp [h, one_mul_k, zero_mul_k]
          _ = v i := finSum_ite_eq' i v
      rw [hid] at hx; exact hx
    have hmul0 : A.mul (vecZero n) y = vecZero n := by
      have : vecZero (K := K) n = vecSmul (0 : K) (vecZero n) := by
        funext i; simp [vecZero, vecSmul, zero_mul_k]
      rw [this, A.mul_smul_left]; funext i; simp [vecSmul, vecZero, zero_mul_k]
    rw [hx0, hmul0]
    funext i; simp only [matVecMul, vecZero]
    exact finSum_eq_zero_of_all_zero (fun j => mul_zero_k _)
  | succ s ih =>
    intro k l hkl x y hx hy
    cases k with
    | zero =>
      have hx0 : x = vecZero n := by
        simp only [matPow] at hx
        funext i
        have hi := congrFun hx i
        simp only [matVecMul, matId, vecZero] at hi
        have h1 : finSum (fun j => (if i = j then (1 : K) else 0) * x j) = x i := by
          calc finSum (fun j => (if i = j then (1 : K) else 0) * x j)
              = finSum (fun j => if i = j then x j else 0) := by
                  apply finSum_congr; intro j; by_cases h : i = j <;> simp [h, one_mul_k, zero_mul_k]
            _ = x i := finSum_ite_eq' i x
        rw [h1] at hi; exact hi
      have hmul0 : A.mul (vecZero n) y = vecZero n := by
        have : vecZero (K := K) n = vecSmul (0 : K) (vecZero n) := by
          funext i; simp [vecZero, vecSmul, zero_mul_k]
        rw [this, A.mul_smul_left]; funext i; simp [vecSmul, vecZero, zero_mul_k]
      rw [hx0, hmul0]
      funext i; simp only [matVecMul, vecZero]
      exact finSum_eq_zero_of_all_zero (fun j => mul_zero_k _)
    | succ k' =>
      cases l with
      | zero =>
        have hy0 : y = vecZero n := by
          simp only [matPow] at hy
          funext i
          have hi := congrFun hy i
          simp only [matVecMul, matId, vecZero] at hi
          have h1 : finSum (fun j => (if i = j then (1 : K) else 0) * y j) = y i := by
            calc finSum (fun j => (if i = j then (1 : K) else 0) * y j)
                = finSum (fun j => if i = j then y j else 0) := by
                    apply finSum_congr; intro j; by_cases h : i = j <;> simp [h, one_mul_k, zero_mul_k]
              _ = y i := finSum_ite_eq' i y
          rw [h1] at hi; exact hi
        have hmul0 : A.mul x (vecZero n) = vecZero n := by
          have : vecZero (K := K) n = vecSmul (0 : K) (vecZero n) := by
            funext i; simp [vecZero, vecSmul, zero_mul_k]
          rw [this, A.mul_smul_right]; funext i; simp [vecSmul, vecZero, zero_mul_k]
        rw [hy0, hmul0]
        funext i; simp only [matVecMul, vecZero]
        exact finSum_eq_zero_of_all_zero (fun j => mul_zero_k _)
      | succ l' =>
        rw [matPow, ← matPow_comm, matVecMul_mul, shifted_leibniz hD a b x y, matVecMul_add]
        have hx' : matVecMul (matPow (matSub D (matSmul a (matId n))) k')
                     (matVecMul (matSub D (matSmul a (matId n))) x) = vecZero n := by
          rw [← matVecMul_mul, matPow_comm]; exact hx
        have hy' : matVecMul (matPow (matSub D (matSmul b (matId n))) l')
                     (matVecMul (matSub D (matSmul b (matId n))) y) = vecZero n := by
          rw [← matVecMul_mul, matPow_comm]; exact hy
        rw [ih k' (l' + 1) (by omega) _ y hx' hy, ih (k' + 1) l' (by omega) x _ hx hy']
        funext i; simp [vecAdd, vecZero, zero_add_k]

/-- Any additive function `f : K → K` (`f(a + b) = f(a) + f(b)`) applied to the eigenvalues
    of a derivation `D` yields another derivation `D_f = ∑ f(λ_j) P_j`. -/
theorem spectral_additive_isDer {n : Nat} {A : GenAlg K n} {D : Mat K n} (hD : IsGenDer A D)
    (S : SpectralDecomp D) (f : K → K) (hf : ∀ a b, f (a + b) = f a + f b) :
    IsGenDer A (matSum (S.blocks.map (fun x => matSmul (f x.1) x.2.2))) := by
  let Df := matSum (S.blocks.map (fun x => matSmul (f x.1) x.2.2))
  -- First, show Df * P_i = f(λ_i) * P_i
  have hDf_proj : ∀ (i : Nat) (hi : i < S.blocks.length),
      matMul Df (S.blocks[i]'hi).2.2 = matSmul (f (S.blocks[i]'hi).1) (S.blocks[i]'hi).2.2 := by
    intro i hi
    simp only [Df]
    rw [matMul_sum_left, List.map_map]
    have hlen : (S.blocks.map ((fun M => matMul M (S.blocks[i]'hi).2.2) ∘ fun x => matSmul (f x.1) x.2.2)).length =
                S.blocks.length := by simp
    have hres := matSum_pick _ i (by rw [hlen]; exact hi) (by
      intro r hr hrne
      rw [List.getElem_map]
      simp only [Function.comp_apply, matMul_smul_left]
      rw [S.orth r i (by rw [hlen] at hr; exact hr) hi hrne, matSmul_zero_mat])
    rw [hres, List.getElem_map]
    simp only [Function.comp_apply, matMul_smul_left]
    have hidem := S.mem_comm hi hi
    simp only [ite_true] at hidem
    rw [hidem]
  -- Key step: for any x = P_i u and y = P_j v, Df (x * y) = (f λ_i + f λ_j) (x * y)!
  have hblocks : ∀ (i j : Nat) (hi : i < S.blocks.length) (hj : j < S.blocks.length)
      (u v : Vec K n),
      let x := matVecMul (S.blocks[i]'hi).2.2 u
      let y := matVecMul (S.blocks[j]'hj).2.2 v
      matVecMul Df (A.mul x y) = vecAdd (A.mul (matVecMul Df x) y) (A.mul x (matVecMul Df y)) := by
    intro i j hi hj u v x y
    -- Note Df x = f(λ_i) x and Df y = f(λ_j) y
    have hDfx : matVecMul Df x = vecSmul (f (S.blocks[i]'hi).1) x := by
      simp only [x, ← matVecMul_mul, hDf_proj i hi]
      funext r; simp only [matVecMul, matSmul, vecSmul]
      rw [← finSum_mul_left]; apply finSum_congr; intro k; exact mul_assoc_k _ _ _
    have hDfy : matVecMul Df y = vecSmul (f (S.blocks[j]'hj).1) y := by
      simp only [y, ← matVecMul_mul, hDf_proj j hj]
      funext r; simp only [matVecMul, matSmul, vecSmul]
      rw [← finSum_mul_left]; apply finSum_congr; intro k; exact mul_assoc_k _ _ _
    rw [hDfx, hDfy, A.mul_smul_left, A.mul_smul_right]
    -- Show P_k (x * y) = 0 whenever λ_k ≠ λ_i + λ_j!
    have hxy_ann : matVecMul (matPow (matSub D (matSmul ((S.blocks[i]'hi).1 + (S.blocks[j]'hj).1) (matId n)))
                              ((S.blocks[i]'hi).2.1 + (S.blocks[j]'hj).2.1)) (A.mul x y) = vecZero n := by
      apply gen_eigenspace_mul hD (S.blocks[i]'hi).1 (S.blocks[j]'hj).1 _ _ _ (Nat.le_refl _)
      · simp only [x, ← matVecMul_mul, S.nilp_block _ (List.getElem_mem hi)]
        funext r; simp only [matVecMul, matZero, vecZero]
        exact finSum_eq_zero_of_all_zero (fun k => zero_mul_k _)
      · simp only [y, ← matVecMul_mul, S.nilp_block _ (List.getElem_mem hj)]
        funext r; simp only [matVecMul, matZero, vecZero]
        exact finSum_eq_zero_of_all_zero (fun k => zero_mul_k _)
    -- For every k, P_k (x * y) = 0 if λ_k ≠ λ_i + λ_j (by Bezout for (D - λ_k I)^m_k and (D - (λ_i+λ_j) I)^s!)
    have hPk : ∀ (k : Nat) (hk : k < S.blocks.length),
        (S.blocks[k]'hk).1 ≠ (S.blocks[i]'hi).1 + (S.blocks[j]'hj).1 →
        matVecMul (S.blocks[k]'hk).2.2 (A.mul x y) = vecZero n := by
      intro k hk hne
      obtain ⟨p1, p2, hp⟩ := bezout_linear_pow hne (S.blocks[k]'hk).2.1 ((S.blocks[i]'hi).2.1 + (S.blocks[j]'hj).2.1)
      have hI := hp D
      have h1 : matVecMul (matId n) (matVecMul (S.blocks[k]'hk).2.2 (A.mul x y)) =
                matVecMul (S.blocks[k]'hk).2.2 (A.mul x y) := by
        funext r; simp only [matVecMul, matId]
        calc finSum (fun c => (if r = c then (1 : K) else 0) * matVecMul (S.blocks[k]'hk).2.2 (A.mul x y) c)
            = finSum (fun c => if r = c then matVecMul (S.blocks[k]'hk).2.2 (A.mul x y) c else 0) := by
                apply finSum_congr; intro c; by_cases h : r = c <;> simp [h, one_mul_k, zero_mul_k]
          _ = matVecMul (S.blocks[k]'hk).2.2 (A.mul x y) r := finSum_ite_eq' r _
      rw [← h1, ← hI]
      have hmv_add : ∀ (M1 M2 : Mat K n) (w : Vec K n),
          matVecMul (matAdd M1 M2) w = vecAdd (matVecMul M1 w) (matVecMul M2 w) := by
        intro M1 M2 w; funext r; simp only [matVecMul, matAdd, vecAdd]
        rw [← finSum_add]; apply finSum_congr; intro c; exact right_distrib_k _ _ _
      rw [hmv_add, matVecMul_mul, matVecMul_mul]
      -- First term: p1(D) * (D - λ_k I)^{m_k} * P_k (x * y) = 0
      have ht1 : matVecMul (matEval (pPow (pLinear (S.blocks[k]'hk).1) (S.blocks[k]'hk).2.1) D)
                   (matVecMul (S.blocks[k]'hk).2.2 (A.mul x y)) = vecZero n := by
        rw [← matVecMul_mul, matEval_pow, matEval_linear, S.nilp_block _ (List.getElem_mem hk)]
        funext r; simp only [matVecMul, matZero, vecZero]
        exact finSum_eq_zero_of_all_zero (fun c => zero_mul_k _)
      -- Second term: p2(D) * (D - (λ_i+λ_j)I)^s * P_k (x * y) = p2(D) * P_k * (D - (λ_i+λ_j)I)^s (x * y) = 0
      have hcomm_p : matMul (matEval (pPow (pLinear ((S.blocks[i]'hi).1 + (S.blocks[j]'hj).1))
                              ((S.blocks[i]'hi).2.1 + (S.blocks[j]'hj).2.1)) D) (S.blocks[k]'hk).2.2 =
                     matMul (S.blocks[k]'hk).2.2 (matEval (pPow (pLinear ((S.blocks[i]'hi).1 + (S.blocks[j]'hj).1))
                              ((S.blocks[i]'hi).2.1 + (S.blocks[j]'hj).2.1)) D) := by
        rw [matEval_pow, matEval_linear]
        apply matPow_mul_comm
        rw [matMul_sub_left, matMul_sub_right, S.comm_D _ (List.getElem_mem hk),
            matMul_smul_left, matMul_id_left, matMul_smul_right, matMul_id_right]
      have ht2 : matVecMul (matEval (pPow (pLinear ((S.blocks[i]'hi).1 + (S.blocks[j]'hj).1))
                              ((S.blocks[i]'hi).2.1 + (S.blocks[j]'hj).2.1)) D)
                   (matVecMul (S.blocks[k]'hk).2.2 (A.mul x y)) = vecZero n := by
        rw [← matVecMul_mul, hcomm_p, matVecMul_mul, matEval_pow, matEval_linear, hxy_ann]
        funext r; simp only [matVecMul, vecZero]
        exact finSum_eq_zero_of_all_zero (fun c => mul_zero_k _)
      rw [ht1, ht2]
      have hmv0 : ∀ (M : Mat K n), matVecMul M (vecZero n) = vecZero n := by
        intro M; funext r; simp only [matVecMul, vecZero]
        exact finSum_eq_zero_of_all_zero (fun c => mul_zero_k _)
      rw [hmv0, hmv0]; funext r; simp [vecAdd, vecZero, zero_add_k]
    -- Now: Df (x * y) = ∑_k f(λ_k) P_k (x * y) = ∑_k f(λ_i + λ_j) P_k (x * y) = f(λ_i + λ_j) (x * y)
    have hsum_vec : ∀ (L : List (Mat K n)) (w : Vec K n),
        matVecMul (matSum L) w = fun r => (L.map (fun M => matVecMul M w r)).foldr (· + ·) 0 := by
      intro L w
      induction L with
      | nil =>
        funext r; simp only [matSum, List.map_nil, List.foldr_nil, matVecMul, matZero]
        exact finSum_eq_zero_of_all_zero (fun c => zero_mul_k _)
      | cons hd tl ih =>
        funext r
        simp only [matSum, List.map_cons, List.foldr_cons]
        have hmv_add : matVecMul (matAdd hd (matSum tl)) w r =
                       matVecMul hd w r + matVecMul (matSum tl) w r := by
          simp only [matVecMul, matAdd]; rw [← finSum_add]
          apply finSum_congr; intro c; exact right_distrib_k _ _ _
        rw [hmv_add, ih]
    -- Compare Df (x * y) with (f (λ_i + λ_j)) * (I (x * y)) = (f (λ_i + λ_j)) * (∑ P_k) (x * y)
    have hI_xy : matVecMul (matSmul (f ((S.blocks[i]'hi).1 + (S.blocks[j]'hj).1)) (matId n)) (A.mul x y) =
                 vecAdd (vecSmul (f (S.blocks[i]'hi).1) (A.mul x y))
                        (vecSmul (f (S.blocks[j]'hj).1) (A.mul x y)) := by
      funext r
      simp only [matVecMul, matSmul, matId, vecAdd, vecSmul]
      rw [hf]
      calc finSum (fun c => ((f (S.blocks[i]'hi).1 + f (S.blocks[j]'hj).1) * (if r = c then (1 : K) else 0)) * A.mul x y c)
          = finSum (fun c => if r = c then (f (S.blocks[i]'hi).1 + f (S.blocks[j]'hj).1) * A.mul x y c else 0) := by
              apply finSum_congr; intro c
              by_cases h : r = c <;> simp [h, mul_one_k, mul_zero_k, zero_mul_k]
        _ = (f (S.blocks[i]'hi).1 + f (S.blocks[j]'hj).1) * A.mul x y r := finSum_ite_eq' r _
        _ = f (S.blocks[i]'hi).1 * A.mul x y r + f (S.blocks[j]'hj).1 * A.mul x y r := right_distrib_k _ _ _
    rw [← hI_xy, ← S.sum_proj]
    have hsmul_sum : ∀ (c : K) (L : List (Mat K n)),
        matSmul c (matSum L) = matSum (L.map (matSmul c)) := by
      intro c L
      induction L with
      | nil => simp [matSum, matSmul_zero_mat]
      | cons hd tl ih => simp [matSum, matSmul_add, ih]
    rw [hsmul_sum, List.map_map]
    simp only [Df]
    rw [hsum_vec, hsum_vec]
    funext r
    congr 1
    -- Both lists have the same length and equal elements at every index `k`!
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hk : k < S.blocks.length := by simp at hk1; exact hk1
    simp only [List.getElem_map, Function.comp_apply]
    by_cases hlam : (S.blocks[k]'hk).1 = (S.blocks[i]'hi).1 + (S.blocks[j]'hj).1
    · rw [hlam]
    · have h0 := hPk k hk hlam
      have hmv_smul : ∀ (c : K) (M : Mat K n) (w : Vec K n),
          matVecMul (matSmul c M) w r = c * matVecMul M w r := by
        intro c M w; simp only [matVecMul, matSmul]
        rw [← finSum_mul_left]; apply finSum_congr; intro c'; exact mul_assoc_k _ _ _
      rw [hmv_smul, hmv_smul, h0]
      simp [vecZero, mul_zero_k]
  -- Finally, sum `hblocks` over all `i, j` using `I = ∑ P_i`!
  intro x y
  have hsum_v : ∀ (L : List (Mat K n)) (w : Vec K n),
      matVecMul (matSum L) w = L.foldr (fun M acc => vecAdd (matVecMul M w) acc) (vecZero n) := by
    intro L w
    induction L with
    | nil =>
      funext r; simp only [matSum, List.foldr_nil, matVecMul, matZero, vecZero]
      exact finSum_eq_zero_of_all_zero (fun c => zero_mul_k _)
    | cons hd tl ih =>
      simp only [matSum, List.foldr_cons, ← ih]
      funext r; simp only [matVecMul, matAdd, vecAdd]
      rw [← finSum_add]; apply finSum_congr; intro c; exact right_distrib_k _ _ _
  have hid_v : ∀ w : Vec K n, matVecMul (matId n) w = w := by
    intro w; funext r; simp only [matVecMul, matId]
    calc finSum (fun c => (if r = c then (1 : K) else 0) * w c)
        = finSum (fun c => if r = c then w c else 0) := by
            apply finSum_congr; intro c; by_cases h : r = c <;> simp [h, one_mul_k, zero_mul_k]
      _ = w r := finSum_ite_eq' r w
  have hx_decomp : x = (S.blocks.map (fun b => b.2.2)).foldr (fun M acc => vecAdd (matVecMul M x) acc) (vecZero n) := by
    rw [← hsum_v, S.sum_proj, hid_v]
  have hy_decomp : y = (S.blocks.map (fun b => b.2.2)).foldr (fun M acc => vecAdd (matVecMul M y) acc) (vecZero n) := by
    rw [← hsum_v, S.sum_proj, hid_v]
  -- Helper: if Df satisfies the Leibniz rule on (u, v) for all u ∈ L1 and v ∈ L2,
  -- then it satisfies the Leibniz rule on (foldr vecAdd 0 L1, foldr vecAdd 0 L2)!
  have hfold : ∀ (L1 L2 : List (Vec K n)),
      (∀ u ∈ L1, ∀ v ∈ L2,
        matVecMul Df (A.mul u v) = vecAdd (A.mul (matVecMul Df u) v) (A.mul u (matVecMul Df v))) →
      matVecMul Df (A.mul (L1.foldr vecAdd (vecZero n)) (L2.foldr vecAdd (vecZero n))) =
      vecAdd (A.mul (matVecMul Df (L1.foldr vecAdd (vecZero n))) (L2.foldr vecAdd (vecZero n)))
             (A.mul (L1.foldr vecAdd (vecZero n)) (matVecMul Df (L2.foldr vecAdd (vecZero n)))) := by
    intro L1 L2 hpair
    have hmul0_l : ∀ w, A.mul (vecZero n) w = vecZero n := by
      intro w
      have : vecZero (K := K) n = vecSmul (0 : K) (vecZero n) := by
        funext r; simp [vecZero, vecSmul, zero_mul_k]
      rw [this, A.mul_smul_left]; funext r; simp [vecSmul, vecZero, zero_mul_k]
    have hmul0_r : ∀ w, A.mul w (vecZero n) = vecZero n := by
      intro w
      have : vecZero (K := K) n = vecSmul (0 : K) (vecZero n) := by
        funext r; simp [vecZero, vecSmul, zero_mul_k]
      rw [this, A.mul_smul_right]; funext r; simp [vecSmul, vecZero, zero_mul_k]
    have hDf0 : matVecMul Df (vecZero n) = vecZero n := by
      funext r; simp only [matVecMul, vecZero]
      exact finSum_eq_zero_of_all_zero (fun c => mul_zero_k _)
    have hvec_step : ∀ u1 u2 w,
        matVecMul Df (A.mul u1 w) = vecAdd (A.mul (matVecMul Df u1) w) (A.mul u1 (matVecMul Df w)) →
        matVecMul Df (A.mul u2 w) = vecAdd (A.mul (matVecMul Df u2) w) (A.mul u2 (matVecMul Df w)) →
        matVecMul Df (A.mul (vecAdd u1 u2) w) =
        vecAdd (A.mul (matVecMul Df (vecAdd u1 u2)) w) (A.mul (vecAdd u1 u2) (matVecMul Df w)) := by
      intro u1 u2 w hu1 hu2
      rw [A.mul_add_left, matVecMul_add, hu1, hu2, matVecMul_add, A.mul_add_left, A.mul_add_left]
      funext r; simp only [vecAdd]
      rw [add_assoc_k, add_assoc_k]
      apply congrArg (A.mul (matVecMul Df u1) w r + ·)
      rw [← add_assoc_k, add_comm_k (A.mul u1 (matVecMul Df w) r) (A.mul (matVecMul Df u2) w r),
          add_assoc_k]
    have hvec_step_r : ∀ u v1 v2,
        matVecMul Df (A.mul u v1) = vecAdd (A.mul (matVecMul Df u) v1) (A.mul u (matVecMul Df v1)) →
        matVecMul Df (A.mul u v2) = vecAdd (A.mul (matVecMul Df u) v2) (A.mul u (matVecMul Df v2)) →
        matVecMul Df (A.mul u (vecAdd v1 v2)) =
        vecAdd (A.mul (matVecMul Df u) (vecAdd v1 v2)) (A.mul u (matVecMul Df (vecAdd v1 v2))) := by
      intro u v1 v2 hv1 hv2
      rw [A.mul_add_right, matVecMul_add, hv1, hv2, matVecMul_add, A.mul_add_right, A.mul_add_right]
      funext r; simp only [vecAdd]
      rw [add_assoc_k, add_assoc_k]
      apply congrArg (A.mul (matVecMul Df u) v1 r + ·)
      rw [← add_assoc_k, add_comm_k (A.mul u (matVecMul Df v1) r) (A.mul (matVecMul Df u) v2 r),
          add_assoc_k]
    induction L1 with
    | nil =>
      simp only [List.foldr_nil, hmul0_l, hDf0]
      funext r; simp [vecAdd, vecZero, zero_add_k]
    | cons u us ih1 =>
      simp only [List.foldr_cons]
      apply hvec_step
      · clear ih1
        induction L2 with
        | nil =>
          simp only [List.foldr_nil, hmul0_r, hDf0]
          funext r; simp [vecAdd, vecZero, zero_add_k]
        | cons v vs ih2 =>
          simp only [List.foldr_cons]
          apply hvec_step_r
          · exact hpair u (List.Mem.head _) v (List.Mem.head _)
          · exact ih2 (fun u' hu' v' hv' => hpair u' hu' v' (List.Mem.tail _ hv'))
      · exact ih1 (fun u' hu' v' hv' => hpair u' (List.Mem.tail _ hu') v' hv')
  have hfold_map : ∀ (L : List (Mat K n)) (w : Vec K n),
      L.foldr (fun M acc => vecAdd (matVecMul M w) acc) (vecZero n) =
      (L.map (fun M => matVecMul M w)).foldr vecAdd (vecZero n) := by
    intro L w
    induction L with
    | nil => rfl
    | cons hd tl ih => simp [List.foldr_cons, ih]
  rw [hx_decomp, hy_decomp, hfold_map, hfold_map]
  apply hfold
  intro u hu v hv
  obtain ⟨M1, hM1, rfl⟩ := List.mem_map.mp hu
  obtain ⟨M2, hM2, rfl⟩ := List.mem_map.mp hv
  obtain ⟨i, hi, hMi⟩ := List.getElem_of_mem hM1
  obtain ⟨j, hj, hMj⟩ := List.getElem_of_mem hM2
  have hi' : i < S.blocks.length := by simp at hi; exact hi
  have hj' : j < S.blocks.length := by simp at hj; exact hj
  rw [List.getElem_map] at hMi hMj
  rw [← hMi, ← hMj]
  exact hblocks i j hi' hj' x y

/-- The semisimple and nilpotent parts of a derivation are derivations. -/
theorem SpectralDecomp.semisimple_isDer {n : Nat} {A : GenAlg K n} {D : Mat K n}
    (hD : IsGenDer A D) (S : SpectralDecomp D) : IsGenDer A S.semisimple :=
  spectral_additive_isDer hD S id (fun _ _ => rfl)

theorem SpectralDecomp.nilpotent_isDer {n : Nat} {A : GenAlg K n} {D : Mat K n}
    (hD : IsGenDer A D) (S : SpectralDecomp D) : IsGenDer A S.nilpotent :=
  hD.sub (S.semisimple_isDer hD)

/-- Helper: if `N` is nilpotent (`N^M = 0`), then `ad(N)^{2M}(T) = 0` for all `T`. -/
theorem adPow_nilpotent {n : Nat} {N : Mat K n} {M : Nat} (hN : matPow N M = matZero n) :
    ∀ (T : Mat K n), adPow N (2 * M) T = matZero n := by
  -- Prove by induction on `k` that `adPow N k T` is a sum of terms `± N^a * T * N^b` with `a + b = k`.
  -- Actually, even cleaner: prove `∀ k a b, a + b = k → matPow N a * T * matPow N b` is spanned!
  -- Induct on `k` with predicate: `∀ S, (∀ a b, a + b = k → matMul (matPow N a) (matMul T (matPow N b)) = 0) → adPow N k T = 0`!
  have hgen : ∀ k (T : Mat K n),
      (∀ a b : Nat, a + b = k → matMul (matPow N a) (matMul T (matPow N b)) = matZero n) →
      adPow N k T = matZero n := by
    intro k
    induction k with
    | zero =>
      intro T h
      have h0 := h 0 0 rfl
      simp only [matPow, matMul_id_left, matMul_id_right] at h0
      exact h0
    | succ k ih =>
      intro T h
      -- adPow N (k+1) T = adPow N k (N*T - T*N) = adPow N k (N*T) - adPow N k (T*N)
      have had_succ : ∀ r (X : Mat K n), adPow N (r + 1) X = adPow N r (matBracket N X) := by
        intro r
        induction r with
        | zero => intro X; rfl
        | succ r ihr => intro X; change matBracket N (adPow N (r + 1) X) = matBracket N (adPow N r (matBracket N X)); rw [ihr X]
      have had_sub : ∀ r (X Y : Mat K n), adPow N r (matSub X Y) = matSub (adPow N r X) (adPow N r Y) := by
        intro r
        induction r with
        | zero => intro X Y; rfl
        | succ r ihr =>
          intro X Y
          simp only [adPow, ihr]
          funext i j
          simp only [matBracket, matSub, matMul_sub_right, matMul_sub_left, sub_eq_add_neg, neg_add_k, neg_neg_k]
          rw [add_assoc_k, add_assoc_k]
          apply congrArg (matMul N (adPow N r X) i j + ·)
          rw [← add_assoc_k, add_comm_k (-(matMul N (adPow N r Y) i j)) (-(matMul (adPow N r X) N i j)),
              add_assoc_k]
      rw [had_succ, matBracket, had_sub]
      have h1 : adPow N k (matMul N T) = matZero n := by
        apply ih
        intro a b hab
        have hstep := h (a + 1) b (by omega)
        rw [matPow, ← matPow_comm, matMul_assoc] at hstep
        simpa [matMul_assoc] using hstep
      have h2 : adPow N k (matMul T N) = matZero n := by
        apply ih
        intro a b hab
        have hstep := h a (b + 1) (by omega)
        rw [matPow] at hstep
        simpa [matMul_assoc] using hstep
      rw [h1, h2, matSub_self]
  intro T
  apply hgen
  intro a b hab
  by_cases ha : M ≤ a
  · have hMa : a = (a - M) + M := by omega
    rw [hMa, matPow_add, hN, matMul_zero_right, matMul_zero_left]
  · have hMb : b = (b - M) + M := by omega
    rw [hMb, matPow_add, hN, matMul_zero_right, matMul_zero_right, matMul_zero_right]

/-- **Centrality of the semisimple part**: if `ad(D)^N(T) = 0`, then `[D_s, T] = 0`. -/
theorem SpectralDecomp.semisimple_central {n : Nat} {D : Mat K n} (S : SpectralDecomp D)
    {T : Mat K n} {N : Nat} (hN : adPow D N T = matZero n) :
    matBracket S.semisimple T = matZero n := by
  obtain ⟨M, hM⟩ := S.nilpotent_is_nilpotent
  -- Show P_i * T * P_j = 0 whenever i ≠ j
  have hoff : ∀ (i j : Nat) (hi : i < S.blocks.length) (hj : j < S.blocks.length),
      i ≠ j → matMul (S.blocks[i]'hi).2.2 (matMul T (S.blocks[j]'hj).2.2) = matZero n := by
    intro i j hi hj hne
    -- Eigenvalues λ_i ≠ λ_j because nodup_eigs!
    have hlam_ne : (S.blocks[i]'hi).1 ≠ (S.blocks[j]'hj).1 := by
      intro heq
      have hnodup := S.nodup_eigs
      -- Use List.Nodup indexing: distinct indices have distinct elements
      have hidx : ∀ (L : List K), L.Nodup → ∀ (a b : Nat) (ha : a < L.length) (hb : b < L.length),
          L[a]'ha = L[b]'hb → a = b := by
        intro L
        induction L with
        | nil => intro _ _ _ ha; cases ha
        | cons x xs ih =>
          intro hnd a b ha hb hval
          rw [List.nodup_cons] at hnd
          cases a with
          | zero =>
            cases b with
            | zero => rfl
            | succ b' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hval
              exact False.elim (hnd.1 (hval ▸ List.getElem_mem (by simp at hb; omega)))
          | succ a' =>
            cases b with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hval
              exact False.elim (hnd.1 (hval.symm ▸ List.getElem_mem (by simp at ha; omega)))
            | succ b' =>
              simp only [List.getElem_cons_succ] at hval
              exact congrArg Nat.succ (ih hnd.2 a' b' (by simp at ha; omega) (by simp at hb; omega) hval)
      have heq_map : (S.blocks.map Prod.fst)[i]'(by simp; exact hi) =
                     (S.blocks.map Prod.fst)[j]'(by simp; exact hj) := by
        simp only [List.getElem_map]; exact heq
      exact hne (hidx _ hnodup i j _ _ heq_map)
    let δ := (S.blocks[i]'hi).1 - (S.blocks[j]'hj).1
    have hδ : δ ≠ 0 := fun h => hlam_ne ((sub_eq_zero_iff _ _).mp h)
    -- For any X of the form P_i * Y * P_j, ad(D)(X) = δ * X + ad(D_n)(X), and P_i * ad(D)(Y) * P_j = ad(D)(P_i * Y * P_j)
    have had_proj : ∀ k (Y : Mat K n),
        adPow D k (matMul (S.blocks[i]'hi).2.2 (matMul Y (S.blocks[j]'hj).2.2)) =
        matMul (S.blocks[i]'hi).2.2 (matMul (adPow D k Y) (S.blocks[j]'hj).2.2) := by
      intro k
      induction k with
      | zero => intro Y; rfl
      | succ k ih =>
        intro Y
        simp only [adPow, ih Y]
        simp only [matBracket, matMul_sub_left, matMul_sub_right]
        congr 1
        · rw [← matMul_assoc D, S.comm_D _ (List.getElem_mem hi), matMul_assoc, matMul_assoc]
        · rw [matMul_assoc (S.blocks[i]'hi).2.2, matMul_assoc (adPow D k Y),
              ← S.comm_D _ (List.getElem_mem hj), ← matMul_assoc (adPow D k Y), ← matMul_assoc]
    -- Show: if Y = P_i * Z * P_j and ad(D) Y = 0, then Y = 0!
    have hker : ∀ (Z : Mat K n),
        let Y := matMul (S.blocks[i]'hi).2.2 (matMul Z (S.blocks[j]'hj).2.2)
        matBracket D Y = matZero n → Y = matZero n := by
      intro Z Y hbr
      -- [D_s, Y] = δ * Y
      have hDsY : matBracket S.semisimple Y = matSmul δ Y := by
        simp only [Y, matBracket]
        rw [← matMul_assoc S.semisimple, S.semisimple_mul_proj hi,
            matMul_assoc (S.blocks[i]'hi).2.2, matMul_assoc Z, S.proj_mul_semisimple hj,
            matMul_smul_left, matMul_smul_right, matMul_smul_right]
        funext r c
        simp only [matSub, matSmul, δ, right_distrib_sub]
      -- D = D_s + D_n => [D, Y] = δ * Y + [D_n, Y] = 0 => Y = (-δ^{-1}) * [D_n, Y]
      have hD_eq : D = matAdd S.semisimple S.nilpotent := (matAdd_sub_cancel S.semisimple D).symm
      have hstep : Y = matSmul (-(fInv δ)) (matBracket S.nilpotent Y) := by
        have h1 : matAdd (matSmul δ Y) (matBracket S.nilpotent Y) = matZero n := by
          rw [← hDsY, ← matBracket_add_left, ← hD_eq]; exact hbr
        have h2 : matSmul δ Y = matSmul (-1 : K) (matBracket S.nilpotent Y) := by
          funext r c
          have hrc := congrFun (congrFun h1 r) c
          simp only [matAdd, matZero] at hrc
          simp only [matSmul, neg_one_mul_k]
          exact eq_neg_of_add_eq_zero hrc
        have h3 := congrArg (matSmul (fInv δ)) h2
        rw [matSmul_smul, inv_mul_cancel_k hδ, matSmul_one, matSmul_smul, mul_neg_k, mul_one_k] at h3
        exact h3
      have hbr_smul : ∀ (r : Nat) (c : K) (X : Mat K n),
          matSmul c (adPow S.nilpotent r X) = adPow S.nilpotent r (matSmul c X) := by
        intro r
        induction r with
        | zero => intro c X; rfl
        | succ r ihr => intro c X; simp only [adPow, ← ihr, matBracket_smul_right]
      have had_s : ∀ (r : Nat) (X : Mat K n),
          adPow S.nilpotent r (matBracket S.nilpotent X) = adPow S.nilpotent (r + 1) X := by
        intro r
        induction r with
        | zero => intro X; rfl
        | succ r ihr => intro X; change matBracket S.nilpotent (adPow S.nilpotent r (matBracket S.nilpotent X)) = matBracket S.nilpotent (adPow S.nilpotent (r + 1) X); rw [ihr X]
      have hiter : ∀ k : Nat, Y = matSmul (fPow (-(fInv δ)) k) (adPow S.nilpotent k Y) := by
        intro k
        induction k with
        | zero => simp [fPow, adPow, matSmul_one]
        | succ k ihk =>
          calc Y = matSmul (fPow (-(fInv δ)) k) (adPow S.nilpotent k Y) := ihk
            _ = matSmul (fPow (-(fInv δ)) k) (adPow S.nilpotent k (matSmul (-(fInv δ)) (matBracket S.nilpotent Y))) := by
                  rw [← hstep]
            _ = matSmul (fPow (-(fInv δ)) k) (matSmul (-(fInv δ)) (adPow S.nilpotent k (matBracket S.nilpotent Y))) := by
                  rw [← hbr_smul]
            _ = matSmul (fPow (-(fInv δ)) (k + 1)) (adPow S.nilpotent (k + 1) Y) := by
                  rw [matSmul_smul, had_s, fPow_succ_eq, mul_comm_k]
      rw [hiter (2 * M), adPow_nilpotent hM Y, matSmul_zero_mat]
    -- Now induct on `N`!
    have had_shift_D : ∀ (r : Nat) (X : Mat K n), adPow D r (matBracket D X) = adPow D (r + 1) X := by
      intro r
      induction r with
      | zero => intro X; rfl
      | succ r ihr => intro X; change matBracket D (adPow D r (matBracket D X)) = matBracket D (adPow D (r + 1) X); rw [ihr X]
    have hind : ∀ k (Z : Mat K n),
        adPow D k Z = matZero n →
        matMul (S.blocks[i]'hi).2.2 (matMul Z (S.blocks[j]'hj).2.2) = matZero n := by
      intro k
      induction k with
      | zero =>
        intro Z h0; simp only [adPow] at h0; rw [h0, matMul_zero_left, matMul_zero_right]
      | succ k ihk =>
        intro Z h0
        have h1 : matMul (S.blocks[i]'hi).2.2 (matMul (matBracket D Z) (S.blocks[j]'hj).2.2) = matZero n :=
          ihk (matBracket D Z) ((had_shift_D k Z).trans h0)
        apply hker Z
        have h1' := had_proj 1 Z
        simp only [adPow] at h1'
        exact h1'.trans h1
    exact hind N T hN
  -- Finally, D_s * T = ∑_i ∑_j λ_i P_i T P_j = ∑_i λ_i P_i T P_i = ∑_i ∑_j λ_j P_i T P_j = T * D_s!
  rw [matBracket_eq_zero_iff]
  have hL : matMul S.semisimple T =
            matSum (S.blocks.map (fun b => matSmul b.1 (matMul b.2.2 (matMul T b.2.2)))) := by
    rw [← matMul_id_right (matMul S.semisimple T), ← S.sum_proj]
    simp only [SpectralDecomp.semisimple]
    rw [matMul_sum_left, matMul_sum_left, List.map_map, List.map_map]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    have hi : i < S.blocks.length := by simp at hi1; exact hi1
    simp only [List.getElem_map, Function.comp_apply]
    rw [matMul_smul_left, matMul_smul_left, matMul_sum_right, List.map_map]
    congr 1
    have hlen : (S.blocks.map ((fun M => matMul (matMul (S.blocks[i]'hi).2.2 T) M) ∘ fun x => x.2.2)).length =
                S.blocks.length := by simp
    have hres := matSum_pick _ i (by rw [hlen]; exact hi) (by
      intro r hr hrne
      rw [List.getElem_map]
      simp only [Function.comp_apply, matMul_assoc]
      exact hoff i r hi (by rw [hlen] at hr; exact hr) (Ne.symm hrne))
    rw [hres, List.getElem_map]
    simp only [Function.comp_apply, matMul_assoc]
  have hR : matMul T S.semisimple =
            matSum (S.blocks.map (fun b => matSmul b.1 (matMul b.2.2 (matMul T b.2.2)))) := by
    calc matMul T S.semisimple
        = matMul (matMul (matId n) T) S.semisimple := by rw [matMul_id_left]
      _ = matMul (matMul (matSum (S.blocks.map (fun x => x.2.2))) T)
                 (matSum (S.blocks.map (fun x => matSmul x.1 x.2.2))) := by
            rw [S.sum_proj]; rfl
      _ = matSum (S.blocks.map (fun b => matSmul b.1 (matMul b.2.2 (matMul T b.2.2)))) := by
            rw [matMul_sum_right, List.map_map]
            congr 1
            apply List.ext_getElem (by simp)
            intro j hj1 hj2
            have hj : j < S.blocks.length := by simp at hj1; exact hj1
            simp only [List.getElem_map, Function.comp_apply]
            change matMul (matMul (matSum (S.blocks.map (fun x => x.2.2))) T) (matSmul (S.blocks[j]'hj).1 (S.blocks[j]'hj).2.2) =
                   matSmul (S.blocks[j]'hj).1 (matMul (S.blocks[j]'hj).2.2 (matMul T (S.blocks[j]'hj).2.2))
            clear hj1 hj2
            rw [matMul_smul_right, matMul_sum_left, matMul_sum_left, List.map_map, List.map_map]
            congr 1
            have hlen : (S.blocks.map (((fun M => matMul M (S.blocks[j]'hj).2.2) ∘
                         fun M => matMul M T) ∘ fun x => x.2.2)).length = S.blocks.length := by simp
            have hres := matSum_pick _ j (by rw [hlen]; exact hj) (by
              intro r hr hrne
              rw [List.getElem_map]
              simp only [Function.comp_apply, matMul_assoc]
              exact hoff r j (by rw [hlen] at hr; exact hr) hj hrne)
            rw [hres, List.getElem_map]
            simp only [Function.comp_apply, matMul_assoc]
  rw [hL, hR]

end GenAlgAndDerivations

/-! ## Section 4: Evolution Algebras and Block Structure of Derivations -/

section EvoAlgStructure

open Classical

variable {K : Type u} [Field K]

/-- An `n`-dimensional evolution algebra over `K`, given by its structure matrix `M`
    in a natural basis `{e_0, ..., e_{n-1}}`, where `e_i * e_j = 0` for `i ≠ j`
    and `e_i^2 = ∑_k M i k * e_k`. -/
structure EvoAlg (K : Type u) [Field K] (n : Nat) where
  M : Fin n → Fin n → K

def EvoAlg.mul {n : Nat} (A : EvoAlg K n) (x y : Vec K n) : Vec K n :=
  fun k => finSum (fun i => (x i * y i) * A.M i k)

def EvoAlg.toGenAlg {n : Nat} (A : EvoAlg K n) : GenAlg K n where
  mul := A.mul
  mul_add_left := by
    intro x y z; funext k; simp only [EvoAlg.mul, vecAdd]
    rw [← finSum_add]; apply finSum_congr; intro i
    rw [right_distrib_k, right_distrib_k]
  mul_add_right := by
    intro x y z; funext k; simp only [EvoAlg.mul, vecAdd]
    rw [← finSum_add]; apply finSum_congr; intro i
    rw [left_distrib_k, right_distrib_k]
  mul_smul_left := by
    intro c x y; funext k; simp only [EvoAlg.mul, vecSmul]
    rw [← finSum_mul_left]; apply finSum_congr; intro i
    rw [mul_assoc_k, mul_assoc_k, ← mul_assoc_k (x i)]
  mul_smul_right := by
    intro c x y; funext k; simp only [EvoAlg.mul, vecSmul]
    rw [← finSum_mul_left]; apply finSum_congr; intro i
    rw [← mul_assoc_k (x i), mul_comm_k (x i) c, mul_assoc_k c (x i), mul_assoc_k]

def IsDerivation {n : Nat} (A : EvoAlg K n) (D : Mat K n) : Prop :=
  IsGenDer A.toGenAlg D

/-- `Der(A)` is nilpotent if there is a bound `c` such that every `c`-fold adjoint
    action `ad(D_1) ... ad(D_c)(D_0)` vanishes (equivalently, the lower central series reaches 0).
    In particular, we use the even weaker hypothesis: `∃ c, ∀ D T, IsDerivation A D → IsDerivation A T → adPow D c T = 0`
    (Engel's condition — strictly weaker than nilpotency of `Der(A)`!). -/
def IsNilpotentDer {n : Nat} (A : EvoAlg K n) : Prop :=
  ∃ c : Nat, ∀ D T : Mat K n, IsDerivation A D → IsDerivation A T → adPow D c T = matZero n

theorem EvoAlg.mul_stdBasis {n : Nat} (A : EvoAlg K n) (i j : Fin n) :
    A.mul (stdBasis i) (stdBasis j) = fun k => if i = j then A.M i k else 0 := by
  funext k; simp only [EvoAlg.mul, stdBasis]
  by_cases hij : i = j
  · subst hij; simp only [ite_true]
    calc finSum (fun r => ((if r = i then (1 : K) else 0) * (if r = i then 1 else 0)) * A.M r k)
        = finSum (fun r => if r = i then A.M r k else 0) := by
            apply finSum_congr; intro r
            by_cases h : r = i <;> simp [h, one_mul_k, zero_mul_k]
      _ = A.M i k := finSum_ite_eq i (fun r => A.M r k)
  · simp only [hij, ite_false]
    apply finSum_eq_zero_of_all_zero; intro r
    by_cases h1 : r = i
    · subst h1; simp [hij, mul_zero_k, zero_mul_k]
    · simp [h1, zero_mul_k]

/-- Basis characterization of derivations of an evolution algebra:
    `D ∈ Der(A)` iff:
    1. For `i ≠ j` and all `k`: `D j i * M j k + D i j * M i k = 0`,
    2. For all `i, k`: `∑_m D k m * M i m = (1 + 1) * D i i * M i k`. -/
theorem isDer_iff_basis {n : Nat} (A : EvoAlg K n) (D : Mat K n) :
    IsDerivation A D ↔
    (∀ i j : Fin n, i ≠ j → ∀ k : Fin n, D j i * A.M j k + D i j * A.M i k = 0) ∧
    (∀ i k : Fin n, finSum (fun m => D k m * A.M i m) = ((1 : K) + 1) * D i i * A.M i k) := by
  constructor
  · intro hD
    constructor
    · intro i j hij k
      have h := congrFun (hD (stdBasis i) (stdBasis j)) k
      simp only [EvoAlg.toGenAlg, EvoAlg.mul_stdBasis, hij, ite_false, matVecMul_stdBasis] at h
      have hL : matVecMul D (fun _ => (0 : K)) k = 0 := by
        simp only [matVecMul]; exact finSum_eq_zero_of_all_zero (fun r => mul_zero_k _)
      have hR1 : A.mul (fun r => D r i) (stdBasis j) k = D j i * A.M j k := by
        simp only [EvoAlg.mul, stdBasis]
        calc finSum (fun r => (D r i * if r = j then (1 : K) else 0) * A.M r k)
            = finSum (fun r => if r = j then D r i * A.M r k else 0) := by
                apply finSum_congr; intro r
                by_cases hr : r = j <;> simp [hr, mul_one_k, mul_zero_k, zero_mul_k]
          _ = D j i * A.M j k := finSum_ite_eq j (fun r => D r i * A.M r k)
      have hR2 : A.mul (stdBasis i) (fun r => D r j) k = D i j * A.M i k := by
        simp only [EvoAlg.mul, stdBasis]
        calc finSum (fun r => ((if r = i then (1 : K) else 0) * D r j) * A.M r k)
            = finSum (fun r => if r = i then D r j * A.M r k else 0) := by
                apply finSum_congr; intro r
                by_cases hr : r = i <;> simp [hr, one_mul_k, zero_mul_k]
          _ = D i j * A.M i k := finSum_ite_eq i (fun r => D r j * A.M r k)
      simp only [vecAdd, hL, hR1, hR2] at h
      exact h.symm
    · intro i k
      have h := congrFun (hD (stdBasis i) (stdBasis i)) k
      simp only [EvoAlg.toGenAlg, EvoAlg.mul_stdBasis, ite_true, matVecMul_stdBasis] at h
      have hR1 : A.mul (fun r => D r i) (stdBasis i) k = D i i * A.M i k := by
        simp only [EvoAlg.mul, stdBasis]
        calc finSum (fun r => (D r i * if r = i then (1 : K) else 0) * A.M r k)
            = finSum (fun r => if r = i then D r i * A.M r k else 0) := by
                apply finSum_congr; intro r
                by_cases hr : r = i <;> simp [hr, mul_one_k, mul_zero_k, zero_mul_k]
          _ = D i i * A.M i k := finSum_ite_eq i (fun r => D r i * A.M r k)
      have hR2 : A.mul (stdBasis i) (fun r => D r i) k = D i i * A.M i k := by
        simp only [EvoAlg.mul, stdBasis]
        calc finSum (fun r => ((if r = i then (1 : K) else 0) * D r i) * A.M r k)
            = finSum (fun r => if r = i then D r i * A.M r k else 0) := by
                apply finSum_congr; intro r
                by_cases hr : r = i <;> simp [hr, one_mul_k, zero_mul_k]
          _ = D i i * A.M i k := finSum_ite_eq i (fun r => D r i * A.M r k)
      simp only [matVecMul, vecAdd, hR1, hR2] at h
      rw [h, right_distrib_k, one_mul_k, right_distrib_k]
  · intro ⟨h1, h2⟩ x y
    funext k
    simp only [EvoAlg.toGenAlg, EvoAlg.mul, matVecMul, vecAdd]
    -- LHS: ∑_m D k m * (∑_i (x i * y i) * M i m) = ∑_i (x i * y i) * (∑_m D k m * M i m)
    --    = ∑_i (x i * y i) * (2 * D i i * M i k)
    have hL : finSum (fun m => D k m * finSum (fun i => (x i * y i) * A.M i m)) =
              finSum (fun i => (x i * y i) * (((1 : K) + 1) * D i i * A.M i k)) := by
      calc finSum (fun m => D k m * finSum (fun i => (x i * y i) * A.M i m))
          = finSum (fun m => finSum (fun i => D k m * ((x i * y i) * A.M i m))) := by
              apply finSum_congr; intro m; rw [← finSum_mul_left]
        _ = finSum (fun i => finSum (fun m => D k m * ((x i * y i) * A.M i m))) := finSum_comm _
        _ = finSum (fun i => (x i * y i) * finSum (fun m => D k m * A.M i m)) := by
              apply finSum_congr; intro i; rw [← finSum_mul_left]
              apply finSum_congr; intro m
              rw [← mul_assoc_k, mul_comm_k (D k m) (x i * y i), mul_assoc_k]
        _ = finSum (fun i => (x i * y i) * (((1 : K) + 1) * D i i * A.M i k)) := by
              apply finSum_congr; intro i; rw [h2 i k]
    -- RHS: ∑_i ((∑_j D i j x j) * y i + x i * (∑_j D i j y j)) * M i k
    --    = ∑_i ∑_j (x j * y i) * (D i j * M i k + D j i * M j k)
    have hR : finSum (fun i => (finSum (fun j => D i j * x j) * y i) * A.M i k) +
              finSum (fun i => (x i * finSum (fun j => D i j * y j)) * A.M i k) =
              finSum (fun i => finSum (fun j => (x j * y i) * (D i j * A.M i k + D j i * A.M j k))) := by
      have hR1 : finSum (fun i => (finSum (fun j => D i j * x j) * y i) * A.M i k) =
                 finSum (fun i => finSum (fun j => (x j * y i) * (D i j * A.M i k))) := by
        apply finSum_congr; intro i
        rw [← finSum_mul_right, ← finSum_mul_right]
        apply finSum_congr; intro j
        calc ((D i j * x j) * y i) * A.M i k
            = (D i j * (x j * y i)) * A.M i k := by rw [mul_assoc_k (D i j)]
          _ = ((x j * y i) * D i j) * A.M i k := by rw [mul_comm_k (D i j)]
          _ = (x j * y i) * (D i j * A.M i k) := mul_assoc_k _ _ _
      have hR2 : finSum (fun i => (x i * finSum (fun j => D i j * y j)) * A.M i k) =
                 finSum (fun i => finSum (fun j => (x j * y i) * (D j i * A.M j k))) := by
        calc finSum (fun i => (x i * finSum (fun j => D i j * y j)) * A.M i k)
            = finSum (fun j => finSum (fun i => (x j * (D j i * y i)) * A.M j k)) := by
                apply finSum_congr; intro j
                rw [← finSum_mul_left, ← finSum_mul_right]
          _ = finSum (fun i => finSum (fun j => (x j * (D j i * y i)) * A.M j k)) := finSum_comm _
          _ = finSum (fun i => finSum (fun j => (x j * y i) * (D j i * A.M j k))) := by
                apply finSum_congr; intro i; apply finSum_congr; intro j
                calc (x j * (D j i * y i)) * A.M j k
                    = (x j * (y i * D j i)) * A.M j k := by rw [mul_comm_k (D j i) (y i)]
                  _ = ((x j * y i) * D j i) * A.M j k := by rw [← mul_assoc_k (x j)]
                  _ = (x j * y i) * (D j i * A.M j k) := mul_assoc_k _ _ _
      rw [hR1, hR2, ← finSum_add]
      apply finSum_congr; intro i
      rw [← finSum_add]
      apply finSum_congr; intro j
      exact (left_distrib_k _ _ _).symm
    rw [hL, hR]
    apply finSum_congr; intro i
    have hdiag : finSum (fun j => (x j * y i) * (D i j * A.M i k + D j i * A.M j k)) =
                 finSum (fun j => if j = i then (x j * y i) * (D i j * A.M i k + D j i * A.M j k) else 0) := by
      apply finSum_congr; intro j
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ite_false]
        have h0 := h1 j i hji k
        rw [h0, mul_zero_k]
    rw [hdiag, finSum_ite_eq i]
    congr 1
    rw [right_distrib_k, one_mul_k, right_distrib_k]

/-- Row `i` is a zero row (`e_i^2 = 0`, i.e., `e_i ∈ Ann(A)`). -/
def isZeroRow {n : Nat} (A : EvoAlg K n) (i : Fin n) : Prop :=
  ∀ k : Fin n, A.M i k = 0

/-- Rows `i` and `j` are nonzero and collinear (`e_j^2 = c * e_i^2` for some `c ≠ 0`). -/
def collinear {n : Nat} (A : EvoAlg K n) (i j : Fin n) : Prop :=
  ¬ isZeroRow A i ∧ ¬ isZeroRow A j ∧ ∃ c : K, c ≠ 0 ∧ ∀ k : Fin n, A.M j k = c * A.M i k

theorem collinear_refl {n : Nat} {A : EvoAlg K n} {i : Fin n} (hi : ¬ isZeroRow A i) :
    collinear A i i :=
  ⟨hi, hi, 1, one_ne_zero_k, fun _ => (one_mul_k _).symm⟩

theorem collinear_symm {n : Nat} {A : EvoAlg K n} {i j : Fin n} (h : collinear A i j) :
    collinear A j i := by
  rcases h with ⟨hi, hj, c, hc, hM⟩
  refine ⟨hj, hi, fInv c, fun h0 => ?_, fun k => ?_⟩
  · have := mul_inv_cancel_k hc; rw [h0, mul_zero_k] at this; exact one_ne_zero_k this.symm
  · rw [hM k, ← mul_assoc_k, inv_mul_cancel_k hc, one_mul_k]

theorem collinear_trans {n : Nat} {A : EvoAlg K n} {i j l : Fin n}
    (h1 : collinear A i j) (h2 : collinear A j l) : collinear A i l := by
  rcases h1 with ⟨hi, _, c1, hc1, hM1⟩
  rcases h2 with ⟨_, hl, c2, hc2, hM2⟩
  refine ⟨hi, hl, c2 * c1, fun h0 => ?_, fun k => ?_⟩
  · cases mul_eq_zero_iff.mp h0 with
    | inl h => exact hc2 h
    | inr h => exact hc1 h
  · rw [hM2 k, hM1 k, mul_assoc_k]

/-- Block structure (1): If `i ∈ Z` and `j ∉ Z`, then `D j i = 0`. -/
theorem der_zero_row_col {n : Nat} {A : EvoAlg K n} {D : Mat K n} (hD : IsDerivation A D)
    {i j : Fin n} (hi : isZeroRow A i) (hj : ¬ isZeroRow A j) : D j i = 0 := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  have hex : ∃ k, A.M j k ≠ 0 :=
    Classical.byContradiction fun h => hj fun k =>
      Classical.byContradiction fun hne => h ⟨k, hne⟩
  obtain ⟨k, hk⟩ := hex
  have h1 := ((isDer_iff_basis A D).mp hD).1 i j hij k
  rw [hi k, mul_zero_k, add_zero_k] at h1
  cases mul_eq_zero_iff.mp h1 with
  | inl h => exact h
  | inr h => exact False.elim (hk h)

/-- Block structure (2): If `i, j ∉ Z` and `¬ collinear A i j`, then `D j i = 0`. -/
theorem der_non_collinear_zero {n : Nat} {A : EvoAlg K n} {D : Mat K n} (hD : IsDerivation A D)
    {i j : Fin n} (hi : ¬ isZeroRow A i) (hj : ¬ isZeroRow A j) (hnc : ¬ collinear A i j) :
    D j i = 0 := by
  have hij : i ≠ j := fun h => hnc (h ▸ collinear_refl hi)
  apply Classical.byContradiction; intro hDji
  apply hnc
  refine ⟨hi, hj, -(D i j * fInv (D j i)), ?_, ?_⟩
  · intro h0
    have hex : ∃ k, A.M j k ≠ 0 :=
      Classical.byContradiction fun h => hj fun k =>
        Classical.byContradiction fun hne => h ⟨k, hne⟩
    obtain ⟨k, hk⟩ := hex
    have h1 := ((isDer_iff_basis A D).mp hD).1 i j hij k
    have hDij0 : D i j = 0 := by
      have h2 : D i j * fInv (D j i) = 0 := by
        have := congrArg Neg.neg h0; rw [neg_neg_k, neg_zero_k] at this; exact this
      cases mul_eq_zero_iff.mp h2 with
      | inl h => exact h
      | inr h =>
        have := mul_inv_cancel_k hDji; rw [h, mul_zero_k] at this
        exact False.elim (one_ne_zero_k this.symm)
    rw [hDij0, zero_mul_k, add_zero_k] at h1
    cases mul_eq_zero_iff.mp h1 with
    | inl h => exact hDji h
    | inr h => exact hk h
  · intro k
    have h1 := ((isDer_iff_basis A D).mp hD).1 i j hij k
    have h2 : D j i * A.M j k = -(D i j * A.M i k) := eq_neg_of_add_eq_zero h1
    have h3 := congrArg (fInv (D j i) * ·) h2
    rw [← mul_assoc_k, inv_mul_cancel_k hDji, one_mul_k, mul_neg_k, ← mul_assoc_k,
        mul_comm_k (fInv (D j i)) (D i j), ← neg_mul_k] at h3
    exact h3

/-- Block structure (3): If `collinear A i j` with `A.M j = c * A.M i`, then `D i i = D j j`
    (assuming `1 + 1 ≠ 0`) and `c * D j i + D i j = 0` (when `i ≠ j`). -/
theorem der_collinear_diag_eq [CharZero K] {n : Nat} {A : EvoAlg K n} {D : Mat K n}
    (hD : IsDerivation A D) {i j : Fin n} (hcol : collinear A i j) : D i i = D j j := by
  rcases hcol with ⟨hi, _, c, hc, hM⟩
  have hex : ∃ k, A.M i k ≠ 0 :=
    Classical.byContradiction fun h => hi fun k =>
      Classical.byContradiction fun hne => h ⟨k, hne⟩
  obtain ⟨k, hk⟩ := hex
  have h2i := ((isDer_iff_basis A D).mp hD).2 i k
  have h2j := ((isDer_iff_basis A D).mp hD).2 j k
  have hsum_j : finSum (fun m => D k m * A.M j m) = c * finSum (fun m => D k m * A.M i m) := by
    rw [← finSum_mul_left]; apply finSum_congr; intro m
    rw [hM m, ← mul_assoc_k, mul_comm_k (D k m) c, mul_assoc_k]
  rw [hsum_j, h2i, hM k] at h2j
  -- c * ((1+1) * D i i * M i k) = (1+1) * D j j * (c * M i k)
  have heq : (c * ((1 + 1 : K) * A.M i k)) * D i i = (c * ((1 + 1 : K) * A.M i k)) * D j j := by
    calc (c * ((1 + 1 : K) * A.M i k)) * D i i
        = c * (((1 + 1 : K) * D i i) * A.M i k) := by
            rw [mul_assoc_k c, mul_assoc_k (1 + 1 : K), mul_comm_k (A.M i k) (D i i), ← mul_assoc_k (1 + 1 : K)]
      _ = ((1 + 1 : K) * D j j) * (c * A.M i k) := h2j
      _ = (c * ((1 + 1 : K) * A.M i k)) * D j j := by
            rw [mul_assoc_k (1 + 1 : K), mul_comm_k (D j j) (c * A.M i k), ← mul_assoc_k (1 + 1 : K),
                ← mul_assoc_k (1 + 1 : K), mul_comm_k (1 + 1 : K) c, mul_assoc_k c]
  have hnz : c * ((1 + 1 : K) * A.M i k) ≠ 0 := by
    intro h0
    cases mul_eq_zero_iff.mp h0 with
    | inl h => exact hc h
    | inr h =>
      cases mul_eq_zero_iff.mp h with
      | inl h2 => exact two_ne_zero h2
      | inr hm => exact hk hm
  exact mul_left_cancel_k hnz heq

theorem der_collinear_skew {n : Nat} {A : EvoAlg K n} {D : Mat K n} (hD : IsDerivation A D)
    {i j : Fin n} (hij : i ≠ j) {c : K} (hi : ¬ isZeroRow A i)
    (hM : ∀ k, A.M j k = c * A.M i k) : c * D j i + D i j = 0 := by
  have hex : ∃ k, A.M i k ≠ 0 :=
    Classical.byContradiction fun h => hi fun k =>
      Classical.byContradiction fun hne => h ⟨k, hne⟩
  obtain ⟨k, hk⟩ := hex
  have h1 := ((isDer_iff_basis A D).mp hD).1 i j hij k
  rw [hM k] at h1
  have h2 : (c * D j i + D i j) * A.M i k = 0 := by
    rw [right_distrib_k, mul_assoc_k c (D j i), mul_comm_k c (D j i * A.M i k),
        mul_assoc_k (D j i), mul_comm_k (A.M i k) c]
    exact h1
  cases mul_eq_zero_iff.mp h2 with
  | inl h => exact h
  | inr h => exact False.elim (hk h)

/-- Helper: trace of a nilpotent matrix is 0 in characteristic 0 (via SpectralDecomp, or even simpler:
    for a block-diagonal matrix whose block `I` has all diagonal entries equal to `s` and off-diagonal
    entries skew-symmetric with respect to a positive/nonzero diagonal weight `λ`, if `B^M = 0` then `s = 0`!).
    Even simpler: for any `D` with `D^M = 0`, its restriction `B` to a collinearity class `I` satisfies `B^M = 0`,
    and since `B = s * Id + X` where `X` has zero trace (`X i i = 0`) and `s * Id` commutes with `X`:
    WAIT: if `B` is nilpotent (`B^M = 0`), then `tr(B) = 0`!
    Let's prove `matTrace_of_nilpotent`: for ANY nilpotent matrix `B` over `K` (with `[AlgClosed K]` `[CharZero K]`),
    `matTrace B = 0`? Wait: over `[AlgClosed K]`, `B^M = 0` implies every eigenvalue is `0`, wait: `tr(B)` is
    `∑ λ_i * dim(V_i)`! Even simpler: we don't even need `tr(B) = 0` for arbitrary `B`!
    WATCH THIS: on a collinearity class `I`, `B = s * Id + X` where `X` is skew-symmetric w.r.t. `λ`!
    So `B^T_λ = s * Id - X`!
    If `B^M = 0`, then `(B^T_λ)^M = 0` too!
    Wait: `B` and `B^T_λ` COMMUTE (since `s * Id` commutes with `X`)!!
    SO `(2 s * Id) = B + B^T_λ` IS A SUM OF TWO COMMUTING NILPOTENT MATRICES, HENCE **NILPOTENT**!!
    SO `(2 s)^{2M} * Id = (B + B^T_λ)^{2M} = 0`!!
    SO `2 s = 0`, HENCE `s = 0`!!
    NO TRACE, NO EIGENVALUES, WORKS IN **ANY** CHARACTERISTIC `≠ 2`!! -/
theorem nilp_der_diag_zero [CharZero K] {n : Nat} {A : EvoAlg K n} {D : Mat K n}
    (hD : IsDerivation A D) {M : Nat} (hM : matPow D M = matZero n)
    {i0 : Fin n} (hi0 : ¬ isZeroRow A i0) : D i0 i0 = 0 := by
  -- Restrict D to the collinearity class C = { i : collinear A i0 i }
  let inC (i : Fin n) : Prop := collinear A i0 i
  let B : Mat K n := fun i j => if inC i ∧ inC j then D i j else 0
  -- First, show B^k has the exact same (C, C) entries as D^k!
  have hB_pow : ∀ k : Nat, ∀ i j : Fin n, inC i → inC j → matPow B k i j = matPow D k i j := by
    intro k
    induction k with
    | zero => intro i j _ _; rfl
    | succ k ih =>
      intro i j hi hj
      simp only [matPow, matMul]
      apply finSum_congr; intro r
      by_cases hr : inC r
      · simp only [B, hi, hr, and_self, ite_true, ih r j hr hj]
      · simp only [B, hr, and_false, ite_false, zero_mul_k]
        -- Show D i r = 0!
        have hDir : D i r = 0 := by
          by_cases hrz : isZeroRow A r
          · exact der_zero_row_col hD hrz hi.2.1
          · exact der_non_collinear_zero hD hrz hi.2.1 (fun hcol => hr (collinear_trans hi (collinear_symm hcol)))
        rw [hDir, zero_mul_k]
  have hB_nilp : matPow B M = matZero n := by
    funext i j
    by_cases hij : inC i ∧ inC j
    · rw [hB_pow M i j hij.1 hij.2, hM]
    · -- For any k ≥ 1, B^k is 0 outside C × C; if M = 0 then B^0 = I = D^0 = 0!
      cases M with
      | zero => exact congrFun (congrFun hM i) j
      | succ M' =>
        have hB_out : ∀ k : Nat, ∀ a b : Fin n, ¬ (inC a ∧ inC b) → matPow B (k + 1) a b = 0 := by
          intro k
          induction k with
          | zero =>
            intro a b hab
            rw [matPow, matPow, matMul_id_right]
            simp [B, hab]
          | succ k ihk =>
            intro a b hab
            rw [matPow]
            simp only [matMul]
            apply finSum_eq_zero_of_all_zero; intro r
            by_cases ha : inC a
            · by_cases hr : inC r
              · have hrb : ¬ (inC r ∧ inC b) := fun h => hab ⟨ha, h.2⟩
                rw [ihk r b hrb, mul_zero_k]
              · simp [B, hr, zero_mul_k]
            · simp [B, ha, zero_mul_k]
        exact hB_out M' i j hij
  -- Pick scaling weights `lam i` on `C` such that `A.M i = lam i * A.M i0` (and `lam i ≠ 0` on `C`)
  let lam : Fin n → K := fun i =>
    if h : inC i then Classical.choose h.2.2 else 1
  have hlam_spec : ∀ i, (hi : inC i) → lam i ≠ 0 ∧ ∀ k, A.M i k = lam i * A.M i0 k := by
    intro i hi
    simp only [lam, hi, dite_true]
    exact Classical.choose_spec hi.2.2
  -- Define the λ-adjoint `Bt i j = (lam j / lam i) * B j i`
  let Bt : Mat K n := fun i j => (lam j * fInv (lam i)) * B j i
  -- Key property 1: `B + Bt = (2 * s) * Id_C` where `s = D i0 i0`!
  let s := D i0 i0
  let IdC : Mat K n := fun i j => if inC i ∧ i = j then 1 else 0
  have hsum : matAdd B Bt = matSmul ((1 : K) + 1) (matSmul s IdC) := by
    funext i j
    simp only [matAdd, matSmul, B, Bt, IdC]
    by_cases hij : inC i ∧ inC j
    · rcases hij with ⟨hi, hj⟩
      simp only [hi, hj, and_self, ite_true]
      by_cases heq : i = j
      · subst heq
        simp only [and_self, ite_true]
        have hli : lam i ≠ 0 := (hlam_spec i hi).1
        rw [mul_inv_cancel_k hli, one_mul_k]
        have hDii : D i i = s := (der_collinear_diag_eq hD hi).symm
        rw [hDii, mul_one_k, right_distrib_k, one_mul_k]
      · simp only [heq, and_false, ite_false, mul_zero_k]
        have hli := hlam_spec i hi
        have hlj := hlam_spec j hj
        have hMji : ∀ k, A.M j k = (lam j * fInv (lam i)) * A.M i k := by
          intro k
          rw [hlj.2 k, hli.2 k, mul_assoc_k, ← mul_assoc_k (fInv (lam i)), inv_mul_cancel_k hli.1, one_mul_k]
        have hskew := der_collinear_skew hD heq hi.2.1 hMji
        rw [add_comm_k] at hskew
        exact hskew
    · have hji : ¬ (inC j ∧ inC i) := fun h => hij ⟨h.2, h.1⟩
      have hdiag : ¬ (inC i ∧ i = j) := fun h => hij ⟨h.1, h.2 ▸ h.1⟩
      simp only [hij, hji, hdiag, ite_false, mul_zero_k, add_zero_k]
  -- Key property 2: `(Bt)^k i j = (lam j / lam i) * (B^k) j i`, so `Bt^M = 0`!
  have hBt_pow : ∀ k : Nat, ∀ i j : Fin n, inC i → inC j →
      matPow Bt k i j = (lam j * fInv (lam i)) * matPow B k j i := by
    intro k
    induction k with
    | zero =>
      intro i j hi _
      simp only [matPow, matId]
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel_k (hlam_spec i hi).1, mul_one_k]
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji, mul_zero_k]
    | succ k ih =>
      intro i j hi hj
      rw [matPow, matPow, ← matPow_comm B k]
      simp only [matMul]
      rw [← finSum_mul_left]
      apply finSum_congr; intro r
      by_cases hr : inC r
      · rw [ih r j hr hj]
        simp only [Bt]
        have hlr : lam r ≠ 0 := (hlam_spec r hr).1
        calc ((lam r * fInv (lam i)) * B r i) * ((lam j * fInv (lam r)) * matPow B k j r)
            = ((lam r * fInv (lam i)) * (lam j * fInv (lam r))) * (B r i * matPow B k j r) := by
                rw [mul_assoc_k, ← mul_assoc_k (B r i), mul_comm_k (B r i) (lam j * fInv (lam r)),
                    mul_assoc_k (lam j * fInv (lam r)), ← mul_assoc_k]
          _ = ((lam r * fInv (lam r)) * (lam j * fInv (lam i))) * (matPow B k j r * B r i) := by
                congr 1
                · calc (lam r * fInv (lam i)) * (lam j * fInv (lam r))
                      = lam r * (fInv (lam i) * (lam j * fInv (lam r))) := mul_assoc_k _ _ _
                    _ = lam r * ((lam j * fInv (lam r)) * fInv (lam i)) := by rw [mul_comm_k (fInv (lam i))]
                    _ = lam r * ((fInv (lam r) * lam j) * fInv (lam i)) := by rw [mul_comm_k (lam j) (fInv (lam r))]
                    _ = lam r * (fInv (lam r) * (lam j * fInv (lam i))) := by rw [mul_assoc_k (fInv (lam r))]
                    _ = (lam r * fInv (lam r)) * (lam j * fInv (lam i)) := (mul_assoc_k _ _ _).symm
                · exact mul_comm_k _ _
          _ = (lam j * fInv (lam i)) * (matPow B k j r * B r i) := by
                rw [mul_inv_cancel_k hlr, one_mul_k]
      · simp only [Bt, B, hr, false_and, ite_false, mul_zero_k, zero_mul_k]
  have hBt_nilp : matPow Bt M = matZero n := by
    funext i j
    by_cases hij : inC i ∧ inC j
    · rw [hBt_pow M i j hij.1 hij.2, hB_nilp]
      simp [matZero, mul_zero_k]
    · cases M with
      | zero => exact congrFun (congrFun hB_nilp i) j
      | succ M' =>
        have hBt_out : ∀ k : Nat, ∀ a b : Fin n, ¬ (inC a ∧ inC b) → matPow Bt (k + 1) a b = 0 := by
          intro k
          induction k with
          | zero =>
            intro a b hab
            rw [matPow, matPow, matMul_id_right]
            have hba : ¬ (inC b ∧ inC a) := fun h => hab ⟨h.2, h.1⟩
            simp [Bt, B, hba, mul_zero_k]
          | succ k ihk =>
            intro a b hab
            rw [matPow]
            simp only [matMul]
            apply finSum_eq_zero_of_all_zero; intro r
            by_cases ha : inC a
            · by_cases hr : inC r
              · have hrb : ¬ (inC r ∧ inC b) := fun h => hab ⟨ha, h.2⟩
                rw [ihk r b hrb, mul_zero_k]
              · have hra : ¬ (inC r ∧ inC a) := fun h => hr h.1
                simp [Bt, B, hra, mul_zero_k, zero_mul_k]
            · have hra : ¬ (inC r ∧ inC a) := fun h => ha h.2
              simp [Bt, B, hra, mul_zero_k, zero_mul_k]
        exact hBt_out M' i j hij
  have hIdC_B : matMul IdC B = B := by
    funext i j; simp only [matMul, IdC, B]
    by_cases hi : inC i
    · calc finSum (fun r => (if inC i ∧ i = r then (1 : K) else 0) * (if inC r ∧ inC j then D r j else 0))
          = finSum (fun r => if i = r then (if inC r ∧ inC j then D r j else 0) else 0) := by
              apply finSum_congr; intro r
              by_cases hir : i = r
              · subst hir; simp [hi, one_mul_k]
              · simp [hi, hir, zero_mul_k]
        _ = (if inC i ∧ inC j then D i j else 0) := finSum_ite_eq' i _
    · simp only [hi, false_and, ite_false]
      exact finSum_eq_zero_of_all_zero (fun r => zero_mul_k _)
  have hB_IdC : matMul B IdC = B := by
    funext i j; simp only [matMul, IdC, B]
    by_cases hj : inC j
    · calc finSum (fun r => (if inC i ∧ inC r then D i r else 0) * (if inC r ∧ r = j then (1 : K) else 0))
          = finSum (fun r => if r = j then (if inC i ∧ inC r then D i r else 0) else 0) := by
              apply finSum_congr; intro r
              by_cases hrj : r = j
              · subst hrj; simp [hj, mul_one_k]
              · simp [hrj, mul_zero_k]
        _ = (if inC i ∧ inC j then D i j else 0) := finSum_ite_eq j _
    · simp only [hj, and_false, ite_false]
      apply finSum_eq_zero_of_all_zero; intro r
      by_cases hrj : r = j
      · subst hrj; simp [hj, mul_zero_k]
      · simp [hrj, mul_zero_k]
  have hB_comm_Bt : matMul B Bt = matMul Bt B := by
    have h1 : matMul B (matAdd B Bt) = matMul (matAdd B Bt) B := by
      rw [hsum, matMul_smul_right, matMul_smul_right, matMul_smul_left, matMul_smul_left, hB_IdC, hIdC_B]
    rw [matMul_add_right, matMul_add_left] at h1
    funext i j
    exact add_left_cancel_k (congrFun (congrFun h1 i) j)
  have hsum_nilp : matPow (matAdd B Bt) (2 * M) = matZero n := by
    have hgen : ∀ k (Z : Mat K n),
        (∀ a b : Nat, a + b = k → matMul (matMul (matPow B a) (matPow Bt b)) Z = matZero n) →
        matMul (matPow (matAdd B Bt) k) Z = matZero n := by
      intro k
      induction k with
      | zero =>
        intro Z h
        have h0 := h 0 0 rfl
        simp only [matPow, matMul_id_left] at h0 ⊢
        exact h0
      | succ k ih =>
        intro Z h
        rw [matPow, ← matPow_comm, matMul_assoc, matMul_add_left, matMul_add_right]
        have h1 : matMul (matPow (matAdd B Bt) k) (matMul B Z) = matZero n := by
          apply ih; intro a b hab
          have hstep := h (a + 1) b (by omega)
          rw [matPow, ← matPow_comm, matMul_assoc (matPow B a),
              ← matPow_mul_comm hB_comm_Bt.symm b, ← matMul_assoc (matPow B a),
              matMul_assoc (matMul (matPow B a) (matPow Bt b))] at hstep
          exact hstep
        have h2 : matMul (matPow (matAdd B Bt) k) (matMul Bt Z) = matZero n := by
          apply ih; intro a b hab
          have hstep := h a (b + 1) (by omega)
          rw [matPow, ← matPow_comm, ← matMul_assoc (matPow B a), matMul_assoc] at hstep
          simpa [matMul_assoc] using hstep
        rw [h1, h2, matAdd_zero_left]
    rw [← matMul_id_right (matPow (matAdd B Bt) (2 * M))]
    apply hgen
    intro a b hab
    by_cases ha : M ≤ a
    · have hMa : a = (a - M) + M := by omega
      rw [hMa, matPow_add, hB_nilp, matMul_zero_right, matMul_zero_left, matMul_zero_left]
    · have hMb : b = (b - M) + M := by omega
      rw [hMb, matPow_add, hBt_nilp, matMul_zero_right, matMul_zero_right, matMul_zero_left]
  have hIdC_pow : ∀ k : Nat, k ≥ 1 → matPow (matSmul ((1 : K) + 1) (matSmul s IdC)) k i0 i0 =
      fPow (((1 : K) + 1) * s) k := by
    intro k hk
    have hIdC_sq : matMul IdC IdC = IdC := by
      funext i j; simp only [matMul, IdC]
      by_cases hi : inC i
      · calc finSum (fun r => (if inC i ∧ i = r then (1 : K) else 0) * (if inC r ∧ r = j then 1 else 0))
            = finSum (fun r => if i = r then (if inC r ∧ r = j then (1 : K) else 0) else 0) := by
                apply finSum_congr; intro r
                by_cases hir : i = r
                · subst hir; simp [hi, one_mul_k]
                · simp [hi, hir, zero_mul_k]
          _ = (if inC i ∧ i = j then 1 else 0) := finSum_ite_eq' i _
      · simp only [hi, false_and, ite_false]
        exact finSum_eq_zero_of_all_zero (fun r => zero_mul_k _)
    have hpow_IdC : ∀ m : Nat, matPow (matSmul (((1 : K) + 1) * s) IdC) (m + 1) =
        matSmul (fPow (((1 : K) + 1) * s) (m + 1)) IdC := by
      intro m
      induction m with
      | zero =>
        rw [matPow, matPow, matMul_id_right, fPow, fPow, mul_one_k]
      | succ m ihm =>
        rw [matPow, ihm, matMul_smul_left, matMul_smul_right, hIdC_sq, matSmul_smul]; rfl
    have hsmul_eq : matSmul ((1 : K) + 1) (matSmul s IdC) = matSmul (((1 : K) + 1) * s) IdC :=
      matSmul_smul _ _ _
    cases k with
    | zero => omega
    | succ k' =>
      rw [hsmul_eq, hpow_IdC k']
      simp [matSmul, IdC, inC, collinear_refl hi0, mul_one_k]
  rw [hsum] at hsum_nilp
  cases M with
  | zero =>
    have h1 := congrFun (congrFun hM i0) i0
    simp [matPow, matId, matZero] at h1
    exact False.elim (one_ne_zero_k h1)
  | succ M' =>
    have hpos : 2 * (M' + 1) ≥ 1 := by omega
    have h0 := congrFun (congrFun hsum_nilp i0) i0
    rw [hIdC_pow (2 * (M' + 1)) hpos] at h0
    simp only [matZero] at h0
    have h2s : ((1 : K) + 1) * s = 0 :=
      Classical.byContradiction fun hne => fPow_ne_zero hne (2 * (M' + 1)) h0
    cases mul_eq_zero_iff.mp h2s with
    | inl h2 => exact False.elim (two_ne_zero h2)
    | inr hs => exact hs

/-! ## Section 5: Left Ideal Lemma for the Annihilator Block Z -/

/-- If `D ∈ Der(A)` has `D i i = 0` for all `i ∉ Z`, then its `Z`-row block `D_bot` is in `Der(A)`. -/
theorem der_split_bot {n : Nat} {A : EvoAlg K n} {D : Mat K n}
    (hD : IsDerivation A D) (hdiag : ∀ i : Fin n, ¬ isZeroRow A i → D i i = 0) :
    IsDerivation A (fun i j => if isZeroRow A i then D i j else 0) := by
  let Dbot : Mat K n := fun i j => if isZeroRow A i then D i j else 0
  rw [isDer_iff_basis]
  have hDb := (isDer_iff_basis A D).mp hD
  constructor
  · intro i j hij k
    by_cases hj : isZeroRow A j
    · by_cases hi : isZeroRow A i
      · rw [hj k, hi k, mul_zero_k, mul_zero_k, zero_add_k]
      · rw [hj k, mul_zero_k, zero_add_k]; simp [hi, zero_mul_k]
    · by_cases hi : isZeroRow A i
      · rw [hi k, mul_zero_k, add_zero_k]; simp [hj, zero_mul_k]
      · simp [hi, hj, zero_mul_k, zero_add_k]
  · intro i k
    by_cases hi : isZeroRow A i
    · have hL : finSum (fun m => Dbot k m * A.M i m) = 0 :=
        finSum_eq_zero_of_all_zero (fun m => by rw [hi m, mul_zero_k])
      rw [hL, hi k, mul_zero_k]
    · simp only [hi, ite_false, mul_zero_k, zero_mul_k]
      by_cases hk : isZeroRow A k
      · simp only [hk, ite_true]
        have h2 := hDb.2 i k
        rw [hdiag i hi, mul_zero_k, zero_mul_k] at h2
        exact h2
      · simp only [hk, ite_false]
        exact finSum_eq_zero_of_all_zero (fun m => zero_mul_k _)

/-- Left-ideal closure on the `Z`-block: for any `D_bot ∈ Der(A)` supported in `Z`-rows
    and any `i0, r0 ∈ Z`, placing row `i0` of `D_bot` into row `r0` yields a derivation. -/
theorem der_bot_row_move {n : Nat} {A : EvoAlg K n} {Dbot : Mat K n}
    (hDbot : IsDerivation A Dbot)
    (hsupp : ∀ i j : Fin n, ¬ isZeroRow A i → Dbot i j = 0)
    {i0 r0 : Fin n} (hr0 : isZeroRow A r0) :
    IsDerivation A (fun i j => if i = r0 then Dbot i0 j else 0) := by
  let E : Mat K n := fun i j => if i = r0 then Dbot i0 j else 0
  rw [isDer_iff_basis]
  have hDb := (isDer_iff_basis A Dbot).mp hDbot
  constructor
  · intro i j hij k
    by_cases hj : j = r0
    · subst hj
      by_cases hi : i = j
      · exact False.elim (hij hi)
      · rw [hr0 k, mul_zero_k, zero_add_k]; simp [hi, zero_mul_k]
    · by_cases hi : i = r0
      · subst hi; rw [hr0 k, mul_zero_k, add_zero_k]; simp [hj, zero_mul_k]
      · simp [hi, hj, zero_mul_k, zero_add_k]
  · intro i k
    by_cases hi : isZeroRow A i
    · have hL : finSum (fun m => E k m * A.M i m) = 0 :=
        finSum_eq_zero_of_all_zero (fun m => by rw [hi m, mul_zero_k])
      rw [hL, hi k, mul_zero_k]
    · have hir0 : i ≠ r0 := fun h => hi (h ▸ hr0)
      simp only [hir0, ite_false, mul_zero_k, zero_mul_k]
      by_cases hk : k = r0
      · subst hk
        simp only [ite_true]
        have h2 := hDb.2 i i0
        rw [hsupp i i hi, mul_zero_k, zero_mul_k] at h2
        exact h2
      · simp only [hk, ite_false]
        exact finSum_eq_zero_of_all_zero (fun m => zero_mul_k _)

/-- **Z-Block Vanishing Theorem**: If `Der(A)` is nilpotent (`IsNilpotentDer A`) and `D ∈ Der(A)`
    is a nilpotent matrix (`D^M = 0`), then `D i j = 0` for all `i, j ∈ Z` (`isZeroRow A`). -/
theorem nilp_der_Z_block_zero [CharZero K] {n : Nat} {A : EvoAlg K n}
    (hNil : IsNilpotentDer A) {D : Mat K n} (hD : IsDerivation A D)
    {M : Nat} (hM : matPow D M = matZero n) :
    ∀ i j : Fin n, isZeroRow A i → isZeroRow A j → D i j = 0 := by
  have hdiag : ∀ r : Fin n, ¬ isZeroRow A r → D r r = 0 :=
    fun r hr => nilp_der_diag_zero hD hM hr
  let Dbot : Mat K n := fun i j => if isZeroRow A i then D i j else 0
  have hDbot : IsDerivation A Dbot := der_split_bot hD hdiag
  have hsupp : ∀ i j : Fin n, ¬ isZeroRow A i → Dbot i j = 0 := by
    intro i j hi; simp [Dbot, hi]
  intro i0 j0 hi0 hj0
  apply Classical.byContradiction; intro hne
  by_cases hex : ∃ k0 : Fin n, isZeroRow A k0 ∧ k0 ≠ j0
  · obtain ⟨k0, hk0, hk0_ne⟩ := hex
    let H : Mat K n := fun i j => if i = j0 then Dbot i0 j else 0
    let E : Mat K n := fun i j => if i = k0 then Dbot i0 j else 0
    have hH : IsDerivation A H := der_bot_row_move hDbot hsupp hj0
    have hE : IsDerivation A E := der_bot_row_move hDbot hsupp hk0
    let c := Dbot i0 j0
    have hc : c ≠ 0 := by simp [c, Dbot, hi0, hne]
    let d := Dbot i0 k0
    have hHH : matMul H H = matSmul c H := by
      funext r s; simp only [matMul, matSmul, H]
      by_cases hr : r = j0
      · subst hr; simp only [ite_true]
        calc finSum (fun m => Dbot i0 m * (if m = r then Dbot i0 s else 0))
            = finSum (fun m => if m = r then Dbot i0 m * Dbot i0 s else 0) := by
                apply finSum_congr; intro m; by_cases hm : m = r <;> simp [hm, mul_zero_k]
          _ = c * Dbot i0 s := finSum_ite_eq r _
      · simp only [hr, ite_false, mul_zero_k]
        exact finSum_eq_zero_of_all_zero (fun m => zero_mul_k _)
    have hHE : matMul H E = matSmul d H := by
      funext r s; simp only [matMul, matSmul, H, E]
      by_cases hr : r = j0
      · subst hr; simp only [ite_true]
        calc finSum (fun m => Dbot i0 m * (if m = k0 then Dbot i0 s else 0))
            = finSum (fun m => if m = k0 then Dbot i0 m * Dbot i0 s else 0) := by
                apply finSum_congr; intro m; by_cases hm : m = k0 <;> simp [hm, mul_zero_k]
          _ = d * Dbot i0 s := finSum_ite_eq k0 _
      · simp only [hr, ite_false, mul_zero_k]
        exact finSum_eq_zero_of_all_zero (fun m => zero_mul_k _)
    have hEH : matMul E H = matSmul c E := by
      funext r s; simp only [matMul, matSmul, H, E]
      by_cases hr : r = k0
      · subst hr; simp only [ite_true]
        calc finSum (fun m => Dbot i0 m * (if m = j0 then Dbot i0 s else 0))
            = finSum (fun m => if m = j0 then Dbot i0 m * Dbot i0 s else 0) := by
                apply finSum_congr; intro m; by_cases hm : m = j0 <;> simp [hm, mul_zero_k]
          _ = c * Dbot i0 s := finSum_ite_eq j0 _
      · simp only [hr, ite_false, mul_zero_k]
        exact finSum_eq_zero_of_all_zero (fun m => zero_mul_k _)
    let U : Mat K n := matSub (matSmul c E) (matSmul d H)
    have hU : IsDerivation A U := (hE.smul c).sub (hH.smul d)
    have hHU : matBracket H U = matSmul (-c) U := by
      simp only [U, matBracket, matMul_sub_right, matMul_sub_left,
                 matMul_smul_right, matMul_smul_left, hHE, hHH, hEH, matSmul_smul]
      rw [mul_comm_k c d, matSub_self]
      funext r s
      simp only [matSub, matZero, matSmul, sub_eq_add_neg, zero_add_k, neg_add_k, neg_neg_k,
                 neg_mul_k, mul_neg_k, left_distrib_k]
      rw [mul_assoc_k c c, mul_comm_k d c, mul_assoc_k c d, add_comm_k]
    have had : ∀ k : Nat, adPow H k U = matSmul (fPow (-c) k) U := by
      intro k
      induction k with
      | zero => simp [adPow, fPow, matSmul_one]
      | succ k ih =>
        rw [adPow, ih, matBracket_smul_right, hHU, matSmul_smul, fPow, mul_comm_k]
    obtain ⟨N, hN⟩ := hNil
    have h0 := congrFun (congrFun (hN H U hH hU) k0) j0
    rw [had N] at h0
    simp only [matSmul, matZero, U, matSub, E, H, hk0_ne, ite_true, ite_false, mul_zero_k,
               sub_eq_add_neg, neg_zero_k, add_zero_k] at h0
    have hnegc : -c ≠ 0 := fun h => hc (by have := congrArg Neg.neg h; rw [neg_neg_k, neg_zero_k] at this; exact this)
    cases mul_eq_zero_iff.mp h0 with
    | inl h1 => exact fPow_ne_zero hnegc N h1
    | inr h2 =>
      cases mul_eq_zero_iff.mp h2 with
      | inl h => exact hc h
      | inr h => exact hc h
  · have honly : ∀ r : Fin n, isZeroRow A r → r = j0 := by
      intro r hr
      exact Classical.byContradiction fun hne_r => hex ⟨r, hr, hne_r⟩
    have hi0_eq : i0 = j0 := honly i0 hi0
    subst hi0_eq
    have hpow_j0 : ∀ k : Nat, matPow D k i0 i0 = fPow (D i0 i0) k := by
      intro k
      induction k with
      | zero => simp [matPow, matId, fPow]
      | succ k ih =>
        simp only [matPow, matMul, fPow]
        rw [← ih]
        calc finSum (fun r => D i0 r * matPow D k r i0)
            = finSum (fun r => if r = i0 then D i0 r * matPow D k r i0 else 0) := by
                apply finSum_congr; intro r
                by_cases hr : r = i0
                · simp [hr]
                · simp only [hr, ite_false]
                  have hrz : ¬ isZeroRow A r := fun h => hr (honly r h)
                  have hDk_col : ∀ m : Nat, ∀ a : Fin n, ¬ isZeroRow A a → matPow D m a i0 = 0 := by
                    intro m
                    induction m with
                    | zero =>
                      intro a ha
                      have hai : a ≠ i0 := fun h => ha (h ▸ hi0)
                      simp [matPow, matId, hai]
                    | succ m ihm =>
                      intro a ha
                      simp only [matPow, matMul]
                      apply finSum_eq_zero_of_all_zero; intro s
                      by_cases hs : isZeroRow A s
                      · rw [der_zero_row_col hD hs ha, zero_mul_k]
                      · rw [ihm s hs, mul_zero_k]
                  rw [hDk_col k r hrz, mul_zero_k]
          _ = D i0 i0 * matPow D k i0 i0 := finSum_ite_eq i0 _
    have h0 := congrFun (congrFun hM i0) i0
    rw [hpow_j0 M] at h0
    exact fPow_ne_zero hne M h0

end EvoAlgStructure

/-! ## Section 6: Orthogonal Stabilizer Nilpotency Lemma -/

section OrthStabilizer

open Classical

variable {K : Type u} [Field K]

/-- Linear span membership for a list of vectors in `Vec K n`. -/
def inSpan {n : Nat} : List (Vec K n) → Vec K n → Prop
  | [], v => v = vecZero n
  | w :: ws, v => ∃ c : K, inSpan ws (vecSub v (vecSmul c w))

theorem inSpan_zero {n : Nat} (L : List (Vec K n)) : inSpan L (vecZero n) := by
  induction L with
  | nil => rfl
  | cons w ws ih =>
    refine ⟨0, ?_⟩
    have h : vecSub (vecZero n) (vecSmul (0 : K) w) = vecZero n := by
      funext i; simp [vecSub, vecZero, vecSmul, zero_mul_k, sub_eq_add_neg, neg_zero_k, zero_add_k]
    rw [h]; exact ih

theorem inSpan_mem {n : Nat} : ∀ {L : List (Vec K n)} {w : Vec K n}, w ∈ L → inSpan L w := by
  intro L
  induction L with
  | nil => intro _ h; cases h
  | cons a as ih =>
    intro w hw
    cases hw with
    | head =>
      refine ⟨1, ?_⟩
      have h : vecSub a (vecSmul (1 : K) a) = vecZero n := by
        funext i; simp [vecSub, vecSmul, vecZero, one_mul_k, sub_self_k]
      rw [h]; exact inSpan_zero as
    | tail _ h' =>
      refine ⟨0, ?_⟩
      have h : vecSub w (vecSmul (0 : K) a) = w := by
        funext i; simp [vecSub, vecSmul, zero_mul_k, sub_eq_add_neg, neg_zero_k, add_zero_k]
      rw [h]; exact ih h'

theorem matVecMul_eq_zero_of_inSpan {n : Nat} {X : Mat K n} :
    ∀ {L : List (Vec K n)} {v : Vec K n},
      (∀ w ∈ L, matVecMul X w = vecZero n) → inSpan L v → matVecMul X v = vecZero n := by
  intro L
  induction L with
  | nil =>
    intro v _ hv
    rw [hv]; funext i; simp only [matVecMul, vecZero]
    exact finSum_eq_zero_of_all_zero (fun j => mul_zero_k _)
  | cons w ws ih =>
    intro v hL ⟨c, hsub⟩
    have hws := ih (fun u hu => hL u (List.Mem.tail _ hu)) hsub
    have hw0 := hL w (List.Mem.head _)
    have hv : v = vecAdd (vecSub v (vecSmul c w)) (vecSmul c w) := by
      funext i; simp only [vecAdd, vecSub, vecSmul, sub_eq_add_neg]
      rw [add_assoc_k, add_left_neg_k, add_zero_k]
    rw [hv, matVecMul_add, matVecMul_smul, hws, hw0]
    funext i; simp [vecAdd, vecSmul, vecZero, mul_zero_k, zero_add_k]

/-- Standard dot product on `Vec K n`. -/
def dotProd {n : Nat} (u v : Vec K n) : K :=
  finSum (fun i => u i * v i)

theorem dotProd_comm {n : Nat} (u v : Vec K n) : dotProd u v = dotProd v u := by
  simp only [dotProd]; apply finSum_congr; intro i; exact mul_comm_k _ _

theorem dotProd_add_right {n : Nat} (u v w : Vec K n) :
    dotProd u (vecAdd v w) = dotProd u v + dotProd u w := by
  simp only [dotProd, vecAdd]; rw [← finSum_add]; apply finSum_congr; intro i; exact left_distrib_k _ _ _

theorem dotProd_sub_right {n : Nat} (u v w : Vec K n) :
    dotProd u (vecSub v w) = dotProd u v - dotProd u w := by
  simp only [dotProd, vecSub]; rw [← finSum_sub]; apply finSum_congr; intro i; exact left_distrib_sub _ _ _

theorem dotProd_smul_right {n : Nat} (c : K) (u v : Vec K n) :
    dotProd u (vecSmul c v) = c * dotProd u v := by
  simp only [dotProd, vecSmul]; rw [← finSum_mul_left]; apply finSum_congr; intro i
  rw [← mul_assoc_k, mul_comm_k (u i) c, mul_assoc_k]

/-- Separation lemma: if `v ∉ inSpan L`, there exists `z : Vec K n` orthogonal to every
    `w ∈ L` under `dotProd` such that `dotProd z v ≠ 0`. -/
theorem exists_dot_sep {n : Nat} :
    ∀ (L : List (Vec K n)) (v : Vec K n), ¬ inSpan L v →
      ∃ z : Vec K n, (∀ w ∈ L, dotProd z w = 0) ∧ dotProd z v ≠ 0 := by
  intro L
  induction L with
  | nil =>
    intro v hv
    have hex : ∃ i : Fin n, v i ≠ 0 :=
      Classical.byContradiction fun h => hv (by
        funext i; exact Classical.byContradiction fun hne => h ⟨i, hne⟩)
    obtain ⟨i0, hi0⟩ := hex
    refine ⟨stdBasis i0, fun _ h => False.elim (by cases h), ?_⟩
    have hdot : dotProd (stdBasis i0) v = v i0 := by
      simp only [dotProd, stdBasis]
      calc finSum (fun i => (if i = i0 then (1 : K) else 0) * v i)
          = finSum (fun i => if i = i0 then v i else 0) := by
              apply finSum_congr; intro i; by_cases h : i = i0 <;> simp [h, one_mul_k, zero_mul_k]
        _ = v i0 := finSum_ite_eq i0 v
    rw [hdot]; exact hi0
  | cons w ws ih =>
    intro v hv
    -- If w ∈ inSpan ws, then ¬ inSpan ws v, so IH gives z directly!
    by_cases hw : inSpan ws w
    · have hv_ws : ¬ inSpan ws v := fun h => hv ⟨0, by
        have heq : vecSub v (vecSmul (0 : K) w) = v := by
          funext i; simp [vecSub, vecSmul, zero_mul_k, sub_eq_add_neg, neg_zero_k, add_zero_k]
        rw [heq]; exact h⟩
      obtain ⟨z, hz_ws, hz_v⟩ := ih v hv_ws
      refine ⟨z, ?_, hz_v⟩
      intro u hu
      cases hu with
      | head =>
        -- z is orthogonal to everything in ws, and w ∈ inSpan ws, so dotProd z w = 0!
        have hdot_span : ∀ (M : List (Vec K n)) (x : Vec K n),
            (∀ y ∈ M, dotProd z y = 0) → inSpan M x → dotProd z x = 0 := by
          intro M
          induction M with
          | nil =>
            intro x _ hx; rw [hx]; simp only [dotProd, vecZero]
            exact finSum_eq_zero_of_all_zero (fun i => mul_zero_k _)
          | cons a as iha =>
            intro x hM ⟨c, hsub⟩
            have h1 := iha _ (fun y hy => hM y (List.Mem.tail _ hy)) hsub
            rw [dotProd_sub_right, dotProd_smul_right, hM a (List.Mem.head _), mul_zero_k,
                sub_eq_add_neg, neg_zero_k, add_zero_k] at h1
            exact h1
        exact hdot_span ws w hz_ws hw
      | tail _ h' => exact hz_ws u h'
    · -- w ∉ inSpan ws: get z1 ⊥ ws with dotProd z1 w ≠ 0!
      obtain ⟨z1, hz1_ws, hz1_w⟩ := ih w hw
      -- Also v - (dotProd z1 v / dotProd z1 w) * w ∉ inSpan ws!
      let c := dotProd z1 v * fInv (dotProd z1 w)
      let v' := vecSub v (vecSmul c w)
      have hv' : ¬ inSpan ws v' := fun h => hv ⟨c, h⟩
      obtain ⟨z2, hz2_ws, hz2_v'⟩ := ih v' hv'
      -- Eliminate w from z2 using z1: z := z2 - (dotProd z2 w / dotProd z1 w) * z1
      let d := dotProd z2 w * fInv (dotProd z1 w)
      let z := vecSub z2 (vecSmul d z1)
      have hdot_z : ∀ x, dotProd z x = dotProd z2 x - d * dotProd z1 x := by
        intro x
        rw [dotProd_comm z x, dotProd_sub_right, dotProd_smul_right, dotProd_comm x z2, dotProd_comm x z1]
      refine ⟨z, ?_, ?_⟩
      · intro u hu
        cases hu with
        | head =>
          rw [hdot_z w]
          simp only [d]
          rw [mul_assoc_k, inv_mul_cancel_k hz1_w, mul_one_k, sub_self_k]
        | tail _ h' =>
          rw [hdot_z u, hz2_ws u h', hz1_ws u h', mul_zero_k, sub_self_k]
      · -- Note dotProd z v = dotProd z v' = dotProd z2 v' - d * dotProd z1 v' = dotProd z2 v' ≠ 0!
        have hz1_v' : dotProd z1 v' = 0 := by
          simp only [v', c, dotProd_sub_right, dotProd_smul_right]
          rw [mul_assoc_k, inv_mul_cancel_k hz1_w, mul_one_k, sub_self_k]
        have hz_w : dotProd z w = 0 := by
          rw [hdot_z w]; simp only [d]
          rw [mul_assoc_k, inv_mul_cancel_k hz1_w, mul_one_k, sub_self_k]
        have hzv : dotProd z v = dotProd z2 v' := by
          have hv_eq : v = vecAdd v' (vecSmul c w) := by
            funext i; simp only [v', vecAdd, vecSub, vecSmul, sub_eq_add_neg]
            rw [add_assoc_k, add_left_neg_k, add_zero_k]
          rw [hv_eq, dotProd_add_right, dotProd_smul_right, hz_w, mul_zero_k, add_zero_k,
              hdot_z v', hz1_v', mul_zero_k, sub_eq_add_neg, neg_zero_k, add_zero_k]
        rw [hzv]; exact hz2_v'

/-- **Orthogonal Stabilizer Triple-Zero Theorem**:
    Fix an evolution algebra `A` with `IsNilpotentDer A` and a non-zero row `i0` (defining
    collinearity class `C = { i : collinear A i0 i }`).
    For any three nilpotent derivations `D1, D2, D3 ∈ Der(A)`, the product of their
    `C × C` blocks is identically zero:
    `∀ i j, inC i → inC j → matMul D1_C (matMul D2_C D3_C) i j = 0`. -/
theorem nilp_der_block_triple_zero [CharZero K] {n : Nat} {A : EvoAlg K n}
    (hNil : IsNilpotentDer A) {i0 : Fin n} (_hi0 : ¬ isZeroRow A i0)
    {D1 D2 D3 : Mat K n}
    (hD1 : IsDerivation A D1) (hD2 : IsDerivation A D2) (hD3 : IsDerivation A D3)
    {M1 M2 M3 : Nat}
    (hM1 : matPow D1 M1 = matZero n) (hM2 : matPow D2 M2 = matZero n) (hM3 : matPow D3 M3 = matZero n) :
    let inC (i : Fin n) : Prop := collinear A i0 i
    let restr (D : Mat K n) : Mat K n := fun i j => if inC i ∧ inC j then D i j else 0
    matMul (restr D1) (matMul (restr D2) (restr D3)) = matZero n := by
  intro inC restr
  -- Scaling weights `lam i ≠ 0` on `C` such that `A.M i = lam i * A.M i0`
  let lam : Fin n → K := fun i => if h : inC i then Classical.choose h.2.2 else 1
  have hlam_spec : ∀ i, (hi : inC i) → lam i ≠ 0 ∧ ∀ k, A.M i k = lam i * A.M i0 k := by
    intro i hi; simp only [lam, hi, dite_true]; exact Classical.choose_spec hi.2.2
  have hlam_ne : ∀ i : Fin n, lam i ≠ 0 := by
    intro i; by_cases hi : inC i
    · exact (hlam_spec i hi).1
    · simp [lam, hi, one_ne_zero_k]
  -- Weighted symmetric bilinear form `q(u, v) = ∑_{i ∈ C} lam i * u i * v i`
  let q (u v : Vec K n) : K := finSum (fun i => if inC i then (lam i * u i) * v i else 0)
  have hq_comm : ∀ u v, q u v = q v u := by
    intro u v; simp only [q]; apply finSum_congr; intro i
    by_cases hi : inC i
    · simp only [hi, ite_true]; rw [mul_assoc_k, mul_comm_k (u i) (v i), ← mul_assoc_k]
    · simp [hi]
  have hq_add_r : ∀ u v w, q u (vecAdd v w) = q u v + q u w := by
    intro u v w; simp only [q, vecAdd]; rw [← finSum_add]; apply finSum_congr; intro i
    by_cases hi : inC i
    · simp only [hi, ite_true]; exact left_distrib_k _ _ _
    · simp [hi, zero_add_k]
  have hq_sub_r : ∀ u v w, q u (vecSub v w) = q u v - q u w := by
    intro u v w; simp only [q, vecSub]; rw [← finSum_sub]; apply finSum_congr; intro i
    by_cases hi : inC i
    · simp only [hi, ite_true]; exact left_distrib_sub _ _ _
    · simp [hi, sub_self_k]
  have hq_smul_r : ∀ c u v, q u (vecSmul c v) = c * q u v := by
    intro c u v; simp only [q, vecSmul]; rw [← finSum_mul_left]; apply finSum_congr; intro i
    by_cases hi : inC i
    · simp only [hi, ite_true]; rw [← mul_assoc_k, mul_comm_k (lam i * u i) c, mul_assoc_k]
    · simp [hi, mul_zero_k]
  -- Projection of row `m` of `A.M` onto `C`
  let rowC (m : Fin n) : Vec K n := fun i => if inC i then A.M m i else 0
  -- Predicate `inHC X`: `X` is supported on `C × C`, `q`-skew-symmetric, and `X (rowC m) = 0` for all `m`
  let inHC (X : Mat K n) : Prop :=
    (∀ i j, ¬ (inC i ∧ inC j) → X i j = 0) ∧
    (∀ i j, inC i → inC j → lam i * X i j + lam j * X j i = 0) ∧
    (∀ m : Fin n, matVecMul X (rowC m) = vecZero n)
  -- (1) Every `X` satisfying `inHC X` is a derivation of `A`!
  have hC_isDer : ∀ X : Mat K n, inHC X → IsDerivation A X := by
    intro X ⟨hsupp, hskew, hann⟩
    rw [isDer_iff_basis]
    constructor
    · intro i j hij k
      by_cases hijC : inC i ∧ inC j
      · rcases hijC with ⟨hi, hj⟩
        have hli := hlam_spec i hi
        have hlj := hlam_spec j hj
        rw [hlj.2 k, hli.2 k]
        have hsk := hskew i j hi hj
        rw [add_comm_k] at hsk
        have hcomb : X j i * (lam j * A.M i0 k) + X i j * (lam i * A.M i0 k) =
                     (lam j * X j i + lam i * X i j) * A.M i0 k := by
          rw [right_distrib_k]
          congr 1
          · rw [← mul_assoc_k, mul_comm_k (X j i) (lam j)]
          · rw [← mul_assoc_k, mul_comm_k (X i j) (lam i)]
        rw [hcomb, hsk, zero_mul_k]
      · have hjiC : ¬ (inC j ∧ inC i) := fun h => hijC ⟨h.2, h.1⟩
        rw [hsupp j i hjiC, hsupp i j hijC, zero_mul_k, zero_mul_k, zero_add_k]
    · intro i k
      have hXii : X i i = 0 := by
        by_cases hi : inC i
        · have hsk := hskew i i hi hi
          have h2 : (((1 : K) + 1) * lam i) * X i i = 0 := by
            rw [right_distrib_k, one_mul_k, right_distrib_k]
            exact hsk
          cases mul_eq_zero_iff.mp h2 with
          | inl h =>
            cases mul_eq_zero_iff.mp h with
            | inl h20 => exact False.elim (two_ne_zero h20)
            | inr hl0 => exact False.elim ((hlam_spec i hi).1 hl0)
          | inr hx => exact hx
        · exact hsupp i i (fun h => hi h.1)
      rw [hXii, mul_zero_k, zero_mul_k]
      have h0 := congrFun (hann i) k
      simp only [matVecMul, rowC, vecZero] at h0
      rw [← h0]
      apply finSum_congr; intro m
      by_cases hm : inC m
      · simp [hm]
      · simp only [hm, ite_false, mul_zero_k]
        rw [hsupp k m (fun h => hm h.2), zero_mul_k]
  -- (2) For any nilpotent derivation `D`, `restr D` satisfies `inHC (restr D)`!
  have hrestr_inHC : ∀ (D : Mat K n) (M : Nat), IsDerivation A D → matPow D M = matZero n → inHC (restr D) := by
    intro D M hD hM
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij; simp [restr, hij]
    · intro i j hi hj
      simp only [restr, hi, hj, and_self, ite_true]
      by_cases heq : i = j
      · subst heq
        rw [nilp_der_diag_zero hD hM hi.2.1, mul_zero_k, zero_add_k]
      · have hli := hlam_spec i hi
        have hlj := hlam_spec j hj
        have hMji : ∀ k, A.M j k = (lam j * fInv (lam i)) * A.M i k := by
          intro k
          rw [hlj.2 k, hli.2 k, mul_assoc_k, ← mul_assoc_k (fInv (lam i)), inv_mul_cancel_k hli.1, one_mul_k]
        have hsk := der_collinear_skew hD heq hi.2.1 hMji
        have hmul := congrArg (lam i * ·) hsk
        rw [left_distrib_k, mul_zero_k, ← mul_assoc_k, ← mul_assoc_k,
            mul_comm_k (lam i) (lam j), mul_assoc_k (lam j), mul_inv_cancel_k hli.1,
            mul_one_k, add_comm_k] at hmul
        exact hmul
    · intro m
      funext k
      simp only [matVecMul, rowC, restr, vecZero]
      by_cases hk : inC k
      · have h2 := ((isDer_iff_basis A D).mp hD).2 m k
        by_cases hmz : isZeroRow A m
        · apply finSum_eq_zero_of_all_zero; intro r
          by_cases hr : inC r <;> simp [hr, hmz r, mul_zero_k]
        · rw [nilp_der_diag_zero hD hM hmz, mul_zero_k, zero_mul_k] at h2
          calc finSum (fun r => (if inC k ∧ inC r then D k r else 0) * (if inC r then A.M m r else 0))
              = finSum (fun r => D k r * A.M m r) := by
                  apply finSum_congr; intro r
                  by_cases hr : inC r
                  · simp [hk, hr]
                  · have hDkr : D k r = 0 := by
                      by_cases hrz : isZeroRow A r
                      · exact der_zero_row_col hD hrz hk.2.1
                      · exact der_non_collinear_zero hD hrz hk.2.1 (fun hcol => hr (collinear_trans hk (collinear_symm hcol)))
                    simp [hk, hr, hDkr, zero_mul_k]
            _ = 0 := h2
      · apply finSum_eq_zero_of_all_zero; intro r; simp [hk, zero_mul_k]
  -- (3) Skew-symmetry of `X ∈ inHC` w.r.t. `q`: `q (X u) v = - q u (X v)`
  have hHC_q_skew : ∀ {X : Mat K n}, inHC X → ∀ u v : Vec K n,
      q (matVecMul X u) v + q u (matVecMul X v) = 0 := by
    intro X ⟨hsupp, hskew, _⟩ u v
    simp only [q, matVecMul]
    rw [← finSum_add]
    have h1 : finSum (fun i => if inC i then (lam i * finSum (fun j => X i j * u j)) * v i else 0) =
              finSum (fun i => finSum (fun j => if inC i ∧ inC j then (lam i * X i j) * (u j * v i) else 0)) := by
      apply finSum_congr; intro i
      by_cases hi : inC i
      · simp only [hi, ite_true, true_and]
        rw [← finSum_mul_left, ← finSum_mul_right]
        apply finSum_congr; intro j
        by_cases hj : inC j
        · simp only [hj, ite_true]
          calc ((lam i * (X i j * u j)) * v i)
              = ((lam i * X i j) * u j) * v i := by rw [← mul_assoc_k (lam i)]
            _ = (lam i * X i j) * (u j * v i) := mul_assoc_k _ _ _
        · simp only [hj, ite_false]
          rw [hsupp i j (fun h => hj h.2), zero_mul_k, mul_zero_k, zero_mul_k]
      · simp only [hi, ite_false, false_and]
        symm; exact finSum_zero
    have h2 : finSum (fun i => if inC i then (lam i * u i) * finSum (fun j => X i j * v j) else 0) =
              finSum (fun i => finSum (fun j => if inC i ∧ inC j then (lam j * X j i) * (u j * v i) else 0)) := by
      calc finSum (fun i => if inC i then (lam i * u i) * finSum (fun j => X i j * v j) else 0)
          = finSum (fun j => finSum (fun i => if inC j ∧ inC i then (lam j * X j i) * (u j * v i) else 0)) := by
              apply finSum_congr; intro j
              by_cases hj : inC j
              · simp only [hj, ite_true, true_and]
                rw [← finSum_mul_left]
                apply finSum_congr; intro i
                by_cases hi : inC i
                · simp only [hi, ite_true]
                  calc (lam j * u j) * (X j i * v i)
                      = lam j * (u j * (X j i * v i)) := mul_assoc_k _ _ _
                    _ = lam j * (X j i * (u j * v i)) := by
                          rw [← mul_assoc_k (u j), mul_comm_k (u j) (X j i), mul_assoc_k (X j i)]
                    _ = (lam j * X j i) * (u j * v i) := (mul_assoc_k _ _ _).symm
                · simp only [hi, ite_false]
                  rw [hsupp j i (fun h => hi h.2), zero_mul_k, mul_zero_k]
              · simp only [hj, ite_false, false_and]
                symm; exact finSum_zero
        _ = finSum (fun i => finSum (fun j => if inC i ∧ inC j then (lam j * X j i) * (u j * v i) else 0)) := by
              rw [finSum_comm]
              apply finSum_congr; intro i; apply finSum_congr; intro j
              by_cases hi : inC i <;> by_cases hj : inC j <;> simp [hi, hj]
    rw [finSum_add, h1, h2, ← finSum_add]
    apply finSum_eq_zero_of_all_zero; intro i
    rw [← finSum_add]
    apply finSum_eq_zero_of_all_zero; intro j
    by_cases hij : inC i ∧ inC j
    · simp only [hij.1, hij.2, and_self, ite_true]
      rw [← right_distrib_k, hskew i j hij.1 hij.2, zero_mul_k]
    · simp [hij, zero_add_k]
  -- (4) Define `inWperp v`: supported on `C` and `q`-orthogonal to all `rowC m`
  let inWperp (v : Vec K n) : Prop :=
    (∀ i, ¬ inC i → v i = 0) ∧ (∀ m : Fin n, q v (rowC m) = 0)
  have hHC_im_Wperp : ∀ {X : Mat K n}, inHC X → ∀ u : Vec K n, inWperp (matVecMul X u) := by
    intro X hX u
    constructor
    · intro i hi; simp only [matVecMul]
      apply finSum_eq_zero_of_all_zero; intro j
      rw [hX.1 i j (fun h => hi h.1), zero_mul_k]
    · intro m
      have hsk := hHC_q_skew hX u (rowC m)
      rw [hX.2.2 m] at hsk
      have hq0 : q u (vecZero n) = 0 := by
        simp only [q, vecZero]; apply finSum_eq_zero_of_all_zero; intro i
        by_cases hi : inC i <;> simp [hi, mul_zero_k]
      rw [hq0, add_zero_k] at hsk
      exact hsk
  -- (5) Rank-2 operator `R u v` for `u, v ∈ inWperp`: `(R u v) x = q(v, x) u - q(u, x) v`
  let R (u v : Vec K n) : Mat K n :=
    fun i j => if inC i ∧ inC j then lam j * (u i * v j - v i * u j) else 0
  have hR_mul : ∀ (u v x : Vec K n), inWperp u → inWperp v →
      matVecMul (R u v) x = vecSub (vecSmul (q v x) u) (vecSmul (q u x) v) := by
    intro u v x hu hv
    funext i
    simp only [matVecMul, R, vecSub, vecSmul, q]
    by_cases hi : inC i
    · simp only [hi, true_and]
      rw [← finSum_mul_right, ← finSum_mul_right, ← finSum_sub]
      apply finSum_congr; intro j
      by_cases hj : inC j
      · simp only [hj, ite_true]
        rw [left_distrib_sub, right_distrib_sub]
        congr 1
        · calc (lam j * (u i * v j)) * x j
              = ((lam j * v j) * u i) * x j := by
                  rw [mul_comm_k (u i) (v j), ← mul_assoc_k]
            _ = ((lam j * v j) * x j) * u i := by
                  rw [mul_assoc_k (lam j * v j), mul_comm_k (u i) (x j), ← mul_assoc_k]
        · calc (lam j * (v i * u j)) * x j
              = ((lam j * u j) * v i) * x j := by
                  rw [mul_comm_k (v i) (u j), ← mul_assoc_k]
            _ = ((lam j * u j) * x j) * v i := by
                  rw [mul_assoc_k (lam j * u j), mul_comm_k (v i) (x j), ← mul_assoc_k]
      · simp [hj, zero_mul_k, sub_self_k]
    · simp only [hi, false_and, ite_false]
      rw [hu.1 i hi, hv.1 i hi, mul_zero_k, mul_zero_k, sub_self_k]
      exact finSum_eq_zero_of_all_zero (fun j => zero_mul_k _)
  have hR_inHC : ∀ {u v : Vec K n}, inWperp u → inWperp v → inHC (R u v) := by
    intro u v hu hv
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij; simp [R, hij]
    · intro i j hi hj
      simp only [R, hi, hj, and_self, ite_true]
      have hcomm : lam i * (lam j * (u i * v j - v i * u j)) +
                   lam j * (lam i * (u j * v i - v j * u i)) =
                   (lam i * lam j) * ((u i * v j - v i * u j) + (u j * v i - v j * u i)) := by
        rw [← mul_assoc_k, ← mul_assoc_k, mul_comm_k (lam j) (lam i), ← left_distrib_k]
      rw [hcomm]
      have h0 : (u i * v j - v i * u j) + (u j * v i - v j * u i) = 0 := by
        rw [mul_comm_k (u j) (v i), mul_comm_k (v j) (u i)]
        simp only [sub_eq_add_neg]
        rw [add_assoc_k (u i * v j), ← add_assoc_k (-(v i * u j)), add_left_neg_k, zero_add_k, add_right_neg_k]
      rw [h0, mul_zero_k]
    · intro m
      rw [hR_mul u v (rowC m) hu hv, hv.2 m, hu.2 m]
      funext i; simp [vecSub, vecSmul, vecZero, zero_mul_k, sub_self_k]
  -- (6) Bracket formula: for `X ∈ inHC` and `u, v ∈ inWperp`, `[X, R u v] = R (X u) v + R u (X v)`!
  have hbracket_R : ∀ {X : Mat K n} {u v : Vec K n}, inHC X → inWperp u → inWperp v →
      matBracket X (R u v) = matAdd (R (matVecMul X u) v) (R u (matVecMul X v)) := by
    intro X u v hX hu hv
    -- Check equality by applying both sides to every standard basis vector `stdBasis j`!
    have hvec : ∀ x : Vec K n,
        matVecMul (matBracket X (R u v)) x =
        matVecMul (matAdd (R (matVecMul X u) v) (R u (matVecMul X v))) x := by
      intro x
      have hmv_sub : matVecMul (matBracket X (R u v)) x =
                     vecSub (matVecMul X (matVecMul (R u v) x)) (matVecMul (R u v) (matVecMul X x)) := by
        rw [← matVecMul_mul, ← matVecMul_mul]
        funext i; simp only [matBracket, matVecMul, matSub, vecSub]
        rw [← finSum_sub]; apply finSum_congr; intro j; exact right_distrib_sub _ _ _
      have hmv_add : matVecMul (matAdd (R (matVecMul X u) v) (R u (matVecMul X v))) x =
                     vecAdd (matVecMul (R (matVecMul X u) v) x) (matVecMul (R u (matVecMul X v)) x) := by
        funext i; simp only [matVecMul, matAdd, vecAdd]
        rw [← finSum_add]; apply finSum_congr; intro j; exact right_distrib_k _ _ _
      rw [hmv_sub, hmv_add, hR_mul u v x hu hv, hR_mul u v (matVecMul X x) hu hv,
          hR_mul _ v x (hHC_im_Wperp hX u) hv, hR_mul u _ x hu (hHC_im_Wperp hX v)]
      have hmv_sub_X : ∀ a b, matVecMul X (vecSub a b) = vecSub (matVecMul X a) (matVecMul X b) := by
        intro a b; funext i; simp only [matVecMul, vecSub]; rw [← finSum_sub]
        apply finSum_congr; intro j; exact left_distrib_sub _ _ _
      rw [hmv_sub_X, matVecMul_smul, matVecMul_smul]
      -- Use q v (X x) = - q (X v) x and q u (X x) = - q (X u) x!
      have hqv : q v (matVecMul X x) = -(q (matVecMul X v) x) := by
        have h := hHC_q_skew hX v x
        rw [add_comm_k] at h
        exact eq_neg_of_add_eq_zero h
      have hqu : q u (matVecMul X x) = -(q (matVecMul X u) x) := by
        have h := hHC_q_skew hX u x
        rw [add_comm_k] at h
        exact eq_neg_of_add_eq_zero h
      rw [hqv, hqu]
      funext i
      simp only [vecSub, vecAdd, vecSmul, sub_eq_add_neg, neg_mul_k, neg_add_k, neg_neg_k]
      -- LHS: (a1 + -a2) + (b1 + -b2) = (a1 + -b2) + (b1 + -a2)
      let a1 := q v x * matVecMul X u i
      let a2 := q u x * matVecMul X v i
      let b1 := q (matVecMul X v) x * u i
      let b2 := q (matVecMul X u) x * v i
      change (a1 + -a2) + (b1 + -b2) = (a1 + -b2) + (b1 + -a2)
      calc (a1 + -a2) + (b1 + -b2)
          = a1 + (-a2 + (b1 + -b2)) := add_assoc_k _ _ _
        _ = a1 + ((b1 + -b2) + -a2) := by rw [add_comm_k (-a2)]
        _ = a1 + ((-b2 + b1) + -a2) := by rw [add_comm_k b1 (-b2)]
        _ = a1 + (-b2 + (b1 + -a2)) := by rw [add_assoc_k (-b2)]
        _ = (a1 + -b2) + (b1 + -a2) := (add_assoc_k _ _ _).symm
    funext i j
    have hj := congrFun (hvec (stdBasis j)) i
    rw [matVecMul_stdBasis, matVecMul_stdBasis] at hj
    exact hj
  -- (7) Obstruction A: No 3 pairwise orthogonal non-isotropic vectors in `W^⊥`!
  have hno3 : ∀ u1 u2 u3 : Vec K n,
      inWperp u1 → inWperp u2 → inWperp u3 →
      q u1 u1 ≠ 0 → q u2 u2 ≠ 0 → q u3 u3 ≠ 0 →
      q u1 u2 = 0 → q u1 u3 = 0 → q u2 u3 = 0 → False := by
    intro u1 u2 u3 hu1 hu2 hu3 ha1 ha2 ha3 h12 h13 h23
    let E12 := R u1 u2
    let E23 := R u2 u3
    let E31 := R u3 u1
    have hE12_hc : inHC E12 := hR_inHC hu1 hu2
    have hE12 : IsDerivation A E12 := hC_isDer E12 hE12_hc
    have hE23 : IsDerivation A E23 := hC_isDer E23 (hR_inHC hu2 hu3)
    -- E12 u1 = -a1 u2, E12 u2 = a2 u1, E12 u3 = 0
    have hE12_u1 : matVecMul E12 u1 = vecSmul (-(q u1 u1)) u2 := by
      rw [hR_mul u1 u2 u1 hu1 hu2, hq_comm u2 u1, h12]
      funext i; simp [vecSub, vecSmul, zero_mul_k, sub_eq_add_neg, zero_add_k, neg_mul_k]
    have hE12_u2 : matVecMul E12 u2 = vecSmul (q u2 u2) u1 := by
      rw [hR_mul u1 u2 u2 hu1 hu2, h12]
      funext i; simp [vecSub, vecSmul, zero_mul_k, sub_eq_add_neg, neg_zero_k, add_zero_k]
    have hE12_u3 : matVecMul E12 u3 = vecZero n := by
      rw [hR_mul u1 u2 u3 hu1 hu2, h23, h13]
      funext i; simp [vecSub, vecSmul, vecZero, zero_mul_k, sub_self_k]
    -- Helper: R (c u) v = c * R u v, R u (c v) = c * R u v, R 0 v = 0, R u 0 = 0, R u v = - R v u
    have hR_smul_l : ∀ c u v, R (vecSmul c u) v = matSmul c (R u v) := by
      intro c u v; funext i j; simp only [R, vecSmul, matSmul]
      by_cases hij : inC i ∧ inC j
      · simp only [hij.1, hij.2, and_self, ite_true]
        calc lam j * ((c * u i) * v j - v i * (c * u j))
            = lam j * (c * (u i * v j - v i * u j)) := by
                congr 1; rw [left_distrib_sub, mul_assoc_k, ← mul_assoc_k (v i) c, mul_comm_k (v i) c, mul_assoc_k]
          _ = c * (lam j * (u i * v j - v i * u j)) := by
                rw [← mul_assoc_k, mul_comm_k (lam j) c, mul_assoc_k]
      · simp [hij, mul_zero_k]
    have hR_smul_r : ∀ c u v, R u (vecSmul c v) = matSmul c (R u v) := by
      intro c u v; funext i j; simp only [R, vecSmul, matSmul]
      by_cases hij : inC i ∧ inC j
      · simp only [hij.1, hij.2, and_self, ite_true]
        calc lam j * (u i * (c * v j) - (c * v i) * u j)
            = lam j * (c * (u i * v j - v i * u j)) := by
                congr 1; rw [left_distrib_sub, ← mul_assoc_k (u i) c, mul_comm_k (u i) c, mul_assoc_k, mul_assoc_k]
          _ = c * (lam j * (u i * v j - v i * u j)) := by
                rw [← mul_assoc_k, mul_comm_k (lam j) c, mul_assoc_k]
      · simp [hij, mul_zero_k]
    have hR_zero_r : ∀ u, R u (vecZero n) = matZero n := by
      intro u; funext i j; simp only [R, vecZero, matZero]
      by_cases hij : inC i ∧ inC j <;> simp [hij, mul_zero_k, zero_mul_k, sub_self_k]
    have hR_zero_l : ∀ v, R (vecZero n) v = matZero n := by
      intro v; funext i j; simp only [R, vecZero, matZero]
      by_cases hij : inC i ∧ inC j <;> simp [hij, mul_zero_k, zero_mul_k, sub_self_k]
    have hR_anti : ∀ u v, R u v = matSmul (-1 : K) (R v u) := by
      intro u v; funext i j; simp only [R, matSmul]
      by_cases hij : inC i ∧ inC j
      · simp only [hij.1, hij.2, and_self, ite_true, neg_one_mul_k]
        rw [← mul_neg_k]
        congr 1; simp only [sub_eq_add_neg, neg_add_k, neg_neg_k]; rw [add_comm_k]
      · simp [hij, mul_zero_k]
    -- [E12, E23] = -a2 * E31, [E12, E31] = a1 * E23
    have hbr1 : matBracket E12 E23 = matSmul (-(q u2 u2)) E31 := by
      rw [hbracket_R hE12_hc hu2 hu3, hE12_u2, hE12_u3, hR_smul_l, hR_zero_r, matAdd_zero_right,
          hR_anti u1 u3, matSmul_smul, mul_neg_k, mul_one_k]
    have hbr2 : matBracket E12 E31 = matSmul (q u1 u1) E23 := by
      rw [hbracket_R hE12_hc hu3 hu1, hE12_u3, hE12_u1, hR_zero_l, hR_smul_r, matAdd_zero_left,
          hR_anti u3 u2, matSmul_smul, neg_mul_k, mul_neg_k, mul_one_k, neg_neg_k]
    have had2 : ∀ k : Nat, adPow E12 (2 * k) E23 = matSmul (fPow (-(q u1 u1 * q u2 u2)) k) E23 := by
      intro k
      induction k with
      | zero => simp [adPow, fPow, matSmul_one]
      | succ k ih =>
        have hstep : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [hstep, adPow, adPow, ih, matBracket_smul_right, hbr1,
            matBracket_smul_right, matBracket_smul_right, hbr2,
            matSmul_smul, matSmul_smul]
        congr 1
        simp only [fPow]
        calc fPow (-(q u1 u1 * q u2 u2)) k * -(q u2 u2) * q u1 u1
            = fPow (-(q u1 u1 * q u2 u2)) k * (-(q u2 u2) * q u1 u1) := mul_assoc_k _ _ _
          _ = (-(q u2 u2) * q u1 u1) * fPow (-(q u1 u1 * q u2 u2)) k := mul_comm_k _ _
          _ = -(q u1 u1 * q u2 u2) * fPow (-(q u1 u1 * q u2 u2)) k := by
                rw [neg_mul_k, mul_comm_k (q u2 u2) (q u1 u1)]
    obtain ⟨N, hN⟩ := hNil
    have h2N : adPow E12 (2 * N) E23 = matZero n := by
      -- Since adPow E12 N E23 = 0, applying ad(E12) N more times gives 0!
      have had_add : ∀ a b (T : Mat K n), adPow E12 (a + b) T = adPow E12 a (adPow E12 b T) := by
        intro a b T; induction a with
        | zero => simp [adPow]
        | succ a iha => rw [Nat.succ_add, adPow, adPow, iha]
      have had0 : ∀ a, adPow E12 a (matZero n) = matZero n := by
        intro a; induction a with
        | zero => rfl
        | succ a iha => rw [adPow, iha, matBracket_zero_right]
      have h2N_eq : 2 * N = N + N := by omega
      rw [h2N_eq, had_add, hN E12 E23 hE12 hE23, had0]
    rw [had2 N] at h2N
    -- Evaluate at u3: E23 u3 = q(u3, u3) u2 - 0 ≠ 0!
    have hE23_u3 : matVecMul E23 u3 = vecSmul (q u3 u3) u2 := by
      rw [hR_mul u2 u3 u3 hu2 hu3, h23]
      funext i; simp [vecSub, vecSmul, zero_mul_k, sub_eq_add_neg, neg_zero_k, add_zero_k]
    have hcoeff_ne : -(q u1 u1 * q u2 u2) ≠ 0 := by
      intro h0
      have h1 : q u1 u1 * q u2 u2 = 0 := by
        have := congrArg Neg.neg h0; rw [neg_neg_k, neg_zero_k] at this; exact this
      cases mul_eq_zero_iff.mp h1 with
      | inl h => exact ha1 h
      | inr h => exact ha2 h
    have hE23_ne : E23 ≠ matZero n := by
      intro h0
      have hu2_0 : vecSmul (q u3 u3) u2 = vecZero n := by
        rw [← hE23_u3, h0]; funext i; simp only [matVecMul, matZero, vecZero]
        exact finSum_eq_zero_of_all_zero (fun j => zero_mul_k _)
      have hq2_0 : q u2 u2 = 0 := by
        have h1 : q u2 (vecSmul (q u3 u3) u2) = 0 := by
          rw [hu2_0]; simp only [q, vecZero]; apply finSum_eq_zero_of_all_zero; intro i
          by_cases hi : inC i <;> simp [hi, mul_zero_k]
        rw [hq_smul_r] at h1
        cases mul_eq_zero_iff.mp h1 with
        | inl h => exact False.elim (ha3 h)
        | inr h => exact h
      exact ha2 hq2_0
    apply hE23_ne
    have hinv := congrArg (matSmul (fInv (fPow (-(q u1 u1 * q u2 u2)) N))) h2N
    rw [matSmul_smul, inv_mul_cancel_k (fPow_ne_zero hcoeff_ne N), matSmul_one, matSmul_zero_mat] at hinv
    exact hinv
  -- (8) Obstruction B: No 2 orthogonal non-isotropic vectors + 1 nonzero radical vector in `W^⊥`!
  have hno2rad : ∀ u1 u2 u0 : Vec K n,
      inWperp u1 → inWperp u2 → inWperp u0 →
      q u1 u1 ≠ 0 → q u2 u2 ≠ 0 → q u1 u2 = 0 →
      q u0 u1 = 0 → q u0 u2 = 0 → u0 ≠ vecZero n → False := by
    intro u1 u2 u0 hu1 hu2 hu0 ha1 ha2 h12 h01 h02 hu0_ne
    let Y := R u1 u2
    let Z1 := R u0 u1
    let Z2 := R u0 u2
    have hY_hc : inHC Y := hR_inHC hu1 hu2
    have hY : IsDerivation A Y := hC_isDer Y hY_hc
    have hZ1 : IsDerivation A Z1 := hC_isDer Z1 (hR_inHC hu0 hu1)
    have hY_u1 : matVecMul Y u1 = vecSmul (-(q u1 u1)) u2 := by
      rw [hR_mul u1 u2 u1 hu1 hu2, hq_comm u2 u1, h12]
      funext i; simp [vecSub, vecSmul, zero_mul_k, sub_eq_add_neg, zero_add_k, neg_mul_k]
    have hY_u2 : matVecMul Y u2 = vecSmul (q u2 u2) u1 := by
      rw [hR_mul u1 u2 u2 hu1 hu2, h12]
      funext i; simp [vecSub, vecSmul, zero_mul_k, sub_eq_add_neg, neg_zero_k, add_zero_k]
    have hY_u0 : matVecMul Y u0 = vecZero n := by
      rw [hR_mul u1 u2 u0 hu1 hu2, hq_comm u2 u0, h02, hq_comm u1 u0, h01]
      funext i; simp [vecSub, vecSmul, vecZero, zero_mul_k, sub_self_k]
    have hR_smul_r : ∀ c u v, R u (vecSmul c v) = matSmul c (R u v) := by
      intro c u v; funext i j; simp only [R, vecSmul, matSmul]
      by_cases hij : inC i ∧ inC j
      · simp only [hij.1, hij.2, and_self, ite_true]
        calc lam j * (u i * (c * v j) - (c * v i) * u j)
            = lam j * (c * (u i * v j - v i * u j)) := by
                congr 1; rw [left_distrib_sub, ← mul_assoc_k (u i) c, mul_comm_k (u i) c, mul_assoc_k, mul_assoc_k]
          _ = c * (lam j * (u i * v j - v i * u j)) := by
                rw [← mul_assoc_k, mul_comm_k (lam j) c, mul_assoc_k]
      · simp [hij, mul_zero_k]
    have hR_zero_l : ∀ v, R (vecZero n) v = matZero n := by
      intro v; funext i j; simp only [R, vecZero, matZero]
      by_cases hij : inC i ∧ inC j <;> simp [hij, mul_zero_k, zero_mul_k, sub_self_k]
    have hbr1 : matBracket Y Z1 = matSmul (-(q u1 u1)) Z2 := by
      rw [hbracket_R hY_hc hu0 hu1, hY_u0, hY_u1, hR_zero_l, hR_smul_r, matAdd_zero_left]
    have hbr2 : matBracket Y Z2 = matSmul (q u2 u2) Z1 := by
      rw [hbracket_R hY_hc hu0 hu2, hY_u0, hY_u2, hR_zero_l, hR_smul_r, matAdd_zero_left]
    have had2 : ∀ k : Nat, adPow Y (2 * k) Z1 = matSmul (fPow (-(q u1 u1 * q u2 u2)) k) Z1 := by
      intro k
      induction k with
      | zero => simp [adPow, fPow, matSmul_one]
      | succ k ih =>
        have hstep : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [hstep, adPow, adPow, ih, matBracket_smul_right, hbr1,
            matBracket_smul_right, matBracket_smul_right, hbr2,
            matSmul_smul, matSmul_smul]
        congr 1
        simp only [fPow]
        calc fPow (-(q u1 u1 * q u2 u2)) k * -(q u1 u1) * q u2 u2
            = fPow (-(q u1 u1 * q u2 u2)) k * (-(q u1 u1) * q u2 u2) := mul_assoc_k _ _ _
          _ = (-(q u1 u1) * q u2 u2) * fPow (-(q u1 u1 * q u2 u2)) k := mul_comm_k _ _
          _ = -(q u1 u1 * q u2 u2) * fPow (-(q u1 u1 * q u2 u2)) k := by rw [neg_mul_k]
    obtain ⟨N, hN⟩ := hNil
    have h2N : adPow Y (2 * N) Z1 = matZero n := by
      have had_add : ∀ a b (T : Mat K n), adPow Y (a + b) T = adPow Y a (adPow Y b T) := by
        intro a b T; induction a with
        | zero => simp [adPow]
        | succ a iha => rw [Nat.succ_add, adPow, adPow, iha]
      have had0 : ∀ a, adPow Y a (matZero n) = matZero n := by
        intro a; induction a with
        | zero => rfl
        | succ a iha => rw [adPow, iha, matBracket_zero_right]
      have h2N_eq : 2 * N = N + N := by omega
      rw [h2N_eq, had_add, hN Y Z1 hY hZ1, had0]
    rw [had2 N] at h2N
    have hZ1_u1 : matVecMul Z1 u1 = vecSmul (q u1 u1) u0 := by
      rw [hR_mul u0 u1 u1 hu0 hu1, h01]
      funext i; simp [vecSub, vecSmul, zero_mul_k, sub_eq_add_neg, neg_zero_k, add_zero_k]
    have hcoeff_ne : -(q u1 u1 * q u2 u2) ≠ 0 := by
      intro h0
      have h1 : q u1 u1 * q u2 u2 = 0 := by
        have := congrArg Neg.neg h0; rw [neg_neg_k, neg_zero_k] at this; exact this
      cases mul_eq_zero_iff.mp h1 with
      | inl h => exact ha1 h
      | inr h => exact ha2 h
    have hZ1_ne : Z1 ≠ matZero n := by
      intro h0
      have hu0_smul : vecSmul (q u1 u1) u0 = vecZero n := by
        rw [← hZ1_u1, h0]; funext i; simp only [matVecMul, matZero, vecZero]
        exact finSum_eq_zero_of_all_zero (fun j => zero_mul_k _)
      apply hu0_ne; funext i
      have hi := congrFun hu0_smul i
      simp only [vecSmul, vecZero] at hi
      cases mul_eq_zero_iff.mp hi with
      | inl h => exact False.elim (ha1 h)
      | inr h => exact h
    apply hZ1_ne
    have hinv := congrArg (matSmul (fInv (fPow (-(q u1 u1 * q u2 u2)) N))) h2N
    rw [matSmul_smul, inv_mul_cancel_k (fPow_ne_zero hcoeff_ne N), matSmul_one, matSmul_zero_mat] at hinv
    exact hinv
  -- (9) Radical lemma: if `u ∈ inWperp` satisfies `∀ w, inWperp w → q u w = 0`, then `X u = 0` for all `X ∈ inHC`!
  have hrad_ann : ∀ {X : Mat K n} {u : Vec K n}, inHC X → inWperp u →
      (∀ w, inWperp w → q u w = 0) → matVecMul X u = vecZero n := by
    intro X u hX hu hrad
    -- Build the list `L_rows` of all `rowC m` (`m : Fin n`)
    let L_rows : List (Vec K n) := (List.finRange n).map rowC
    -- If `u ∈ inSpan L_rows`, then `X u = 0` because `X (rowC m) = 0` for all `m`!
    by_cases hsp : inSpan L_rows u
    · apply matVecMul_eq_zero_of_inSpan _ hsp
      intro w hw
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hw
      exact hX.2.2 m
    · -- Otherwise, by `exists_dot_sep`, there is `z` with `dotProd z (rowC m) = 0` and `dotProd z u ≠ 0`!
      -- Convert `z` to `w i = if inC i then z i / lam i else 0`: then `q w x = dotProd z x` for `x` supported on `C`!
      obtain ⟨z, hz_rows, hz_u⟩ := exists_dot_sep L_rows u hsp
      let w : Vec K n := fun i => if inC i then z i * fInv (lam i) else 0
      have hq_w : ∀ x : Vec K n, (∀ i, ¬ inC i → x i = 0) → q w x = dotProd z x := by
        intro x hx
        simp only [q, dotProd, w]
        apply finSum_congr; intro i
        by_cases hi : inC i
        · simp only [hi, ite_true]
          rw [← mul_assoc_k (lam i), mul_comm_k (lam i) (z i), mul_assoc_k (z i),
              mul_inv_cancel_k (hlam_ne i), mul_one_k]
        · simp only [hi, ite_false, hx i hi, mul_zero_k]
      have hw_Wperp : inWperp w := by
        refine ⟨fun i hi => by simp [w, hi], fun m => ?_⟩
        rw [hq_w (rowC m) (fun i hi => by simp [rowC, hi])]
        exact hz_rows (rowC m) (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
      have h0 := hrad w hw_Wperp
      rw [hq_comm, hq_w u hu.1] at h0
      exact False.elim (hz_u h0)
  -- (10) Now prove `restr D1 * (restr D2 * restr D3) = 0`!
  have hX1 : inHC (restr D1) := hrestr_inHC D1 M1 hD1 hM1
  have hX2 : inHC (restr D2) := hrestr_inHC D2 M2 hD2 hM2
  have hX3 : inHC (restr D3) := hrestr_inHC D3 M3 hD3 hM3
  -- Check whether there exist two orthogonal non-isotropic vectors `u1, u2 ∈ inWperp`!
  by_cases hpair : ∃ u1 u2 : Vec K n, inWperp u1 ∧ inWperp u2 ∧ q u1 u1 ≠ 0 ∧ q u2 u2 ≠ 0 ∧ q u1 u2 = 0
  · -- Case B: `W^⊥ = span{u1, u2}` (no 3rd non-isotropic, no nonzero radical)!
    obtain ⟨u1, u2, hu1, hu2, ha1, ha2, h12⟩ := hpair
    -- Show every `w ∈ inWperp` is in `span{u1, u2}`: `w = c1 u1 + c2 u2`!
    have hWperp_span : ∀ w : Vec K n, inWperp w →
        w = vecAdd (vecSmul (q w u1 * fInv (q u1 u1)) u1) (vecSmul (q w u2 * fInv (q u2 u2)) u2) := by
      intro w hw
      let c1 := q w u1 * fInv (q u1 u1)
      let c2 := q w u2 * fInv (q u2 u2)
      let u0 := vecSub w (vecAdd (vecSmul c1 u1) (vecSmul c2 u2))
      have hu0_Wperp : inWperp u0 := by
        constructor
        · intro i hi; simp [u0, vecSub, vecAdd, vecSmul, hw.1 i hi, hu1.1 i hi, hu2.1 i hi,
                            mul_zero_k, zero_add_k, sub_self_k]
        · intro m
          simp only [u0]
          rw [hq_comm, hq_sub_r, hq_add_r, hq_smul_r, hq_smul_r,
              hq_comm (rowC m) w, hw.2 m, hq_comm (rowC m) u1, hu1.2 m,
              hq_comm (rowC m) u2, hu2.2 m, mul_zero_k, mul_zero_k, zero_add_k, sub_self_k]
      have h01 : q u0 u1 = 0 := by
        simp only [u0, c1, c2]
        rw [hq_comm, hq_sub_r, hq_add_r, hq_smul_r, hq_smul_r, hq_comm u1 w, h12,
            mul_zero_k, add_zero_k, mul_assoc_k, inv_mul_cancel_k ha1, mul_one_k, sub_self_k]
      have h02 : q u0 u2 = 0 := by
        simp only [u0, c1, c2]
        rw [hq_comm, hq_sub_r, hq_add_r, hq_smul_r, hq_smul_r, hq_comm u2 w, hq_comm u2 u1, h12,
            mul_zero_k, zero_add_k, mul_assoc_k, inv_mul_cancel_k ha2, mul_one_k, sub_self_k]
      have hu0_zero : u0 = vecZero n :=
        Classical.byContradiction fun hne => hno2rad u1 u2 u0 hu1 hu2 hu0_Wperp ha1 ha2 h12 h01 h02 hne
      funext i
      have hi := congrFun hu0_zero i
      exact (sub_eq_zero_iff _ _).mp hi
    -- Show `restr D1` vanishes on `u1` and `u2` (since `restr D1` is nilpotent on `span{u1, u2}`!)
    -- First, `(restr D1)^M1 = 0`!
    have hX1_pow : ∀ k : Nat, ∀ i j : Fin n, inC i → inC j → matPow (restr D1) k i j = matPow D1 k i j := by
      intro k; induction k with
      | zero => intro i j _ _; rfl
      | succ k ih =>
        intro i j hi hj; simp only [matPow, matMul]; apply finSum_congr; intro r
        by_cases hr : inC r
        · simp only [restr, hi, hr, and_self, ite_true, ih r j hr hj]
        · simp only [restr, hr, and_false, ite_false, zero_mul_k]
          have hDir : D1 i r = 0 := by
            by_cases hrz : isZeroRow A r
            · exact der_zero_row_col hD1 hrz hi.2.1
            · exact der_non_collinear_zero hD1 hrz hi.2.1 (fun hcol => hr (collinear_trans hi (collinear_symm hcol)))
          rw [hDir, zero_mul_k]
    -- On `span{u1, u2}`, `X1 u1 = c * u2` and `X1 u2 = -(c * a2 / a1) * u1`!
    let X1 := restr D1
    let c := q (matVecMul X1 u1) u2 * fInv (q u2 u2)
    have hX1_u1 : matVecMul X1 u1 = vecSmul c u2 := by
      have hsp := hWperp_span (matVecMul X1 u1) (hHC_im_Wperp hX1 u1)
      have hq11 : q (matVecMul X1 u1) u1 = 0 := by
        have h := hHC_q_skew hX1 u1 u1
        rw [hq_comm u1 (matVecMul X1 u1)] at h
        have h2 : ((1 : K) + 1) * q (matVecMul X1 u1) u1 = 0 := by
          rw [right_distrib_k, one_mul_k]; exact h
        cases mul_eq_zero_iff.mp h2 with
        | inl h20 => exact False.elim (two_ne_zero h20)
        | inr h0 => exact h0
      rw [hq11, zero_mul_k] at hsp
      rw [hsp]; funext i; simp [c, vecAdd, vecSmul, zero_mul_k, zero_add_k]
    have hX1_u2 : matVecMul X1 u2 = vecSmul (-(c * q u2 u2 * fInv (q u1 u1))) u1 := by
      have hsp := hWperp_span (matVecMul X1 u2) (hHC_im_Wperp hX1 u2)
      have hq22 : q (matVecMul X1 u2) u2 = 0 := by
        have h := hHC_q_skew hX1 u2 u2
        rw [hq_comm u2 (matVecMul X1 u2)] at h
        have h2 : ((1 : K) + 1) * q (matVecMul X1 u2) u2 = 0 := by
          rw [right_distrib_k, one_mul_k]; exact h
        cases mul_eq_zero_iff.mp h2 with
        | inl h20 => exact False.elim (two_ne_zero h20)
        | inr h0 => exact h0
      have hq21 : q (matVecMul X1 u2) u1 = -(c * q u2 u2) := by
        have h := hHC_q_skew hX1 u2 u1
        rw [hX1_u1, hq_smul_r] at h
        exact eq_neg_of_add_eq_zero h
      rw [hq22, zero_mul_k, hq21, neg_mul_k] at hsp
      rw [hsp]; funext i; simp [vecAdd, vecSmul, zero_mul_k, add_zero_k]
    have hX1_even : ∀ k : Nat, matVecMul (matPow X1 (2 * k)) u1 =
        vecSmul (fPow (-(c * c * q u2 u2 * fInv (q u1 u1))) k) u1 := by
      intro k
      induction k with
      | zero =>
        simp only [matPow, fPow]
        funext i; simp only [matVecMul, matId, vecSmul, one_mul_k]
        calc finSum (fun j => (if i = j then (1 : K) else 0) * u1 j)
            = finSum (fun j => if i = j then u1 j else 0) := by
                apply finSum_congr; intro j; by_cases h : i = j <;> simp [h, one_mul_k, zero_mul_k]
          _ = u1 i := finSum_ite_eq' i u1
      | succ k ih =>
        have hstep : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [hstep, matPow, matPow, matVecMul_mul, matVecMul_mul, ih,
            matVecMul_smul, matVecMul_smul, hX1_u1, matVecMul_smul, hX1_u2]
        funext i; simp only [vecSmul, fPow]
        rw [← mul_assoc_k, ← mul_assoc_k]
        congr 1
        let P := fPow (-(c * c * q u2 u2 * fInv (q u1 u1))) k
        change (P * c) * -(c * q u2 u2 * fInv (q u1 u1)) =
               -(c * c * q u2 u2 * fInv (q u1 u1)) * P
        calc (P * c) * -(c * q u2 u2 * fInv (q u1 u1))
            = P * (c * -(c * q u2 u2 * fInv (q u1 u1))) := mul_assoc_k _ _ _
          _ = (c * -(c * q u2 u2 * fInv (q u1 u1))) * P := mul_comm_k _ _
          _ = -(c * (c * q u2 u2 * fInv (q u1 u1))) * P := by rw [mul_neg_k]
          _ = -(c * c * q u2 u2 * fInv (q u1 u1)) * P := by rw [← mul_assoc_k c, ← mul_assoc_k c]
    have hc0 : c = 0 := by
      apply Classical.byContradiction; intro hc_ne
      -- Show X1^(2*M1) u1 = 0 (since D1^M1 = 0 => X1^M1 u1 = 0 => X1^(2*M1) u1 = 0)!
      have hX1_M1 : matVecMul (matPow X1 M1) u1 = vecZero n := by
        funext i
        by_cases hi : inC i
        · simp only [matVecMul, vecZero]
          calc finSum (fun j => matPow X1 M1 i j * u1 j)
              = finSum (fun j => matPow D1 M1 i j * u1 j) := by
                  apply finSum_congr; intro j
                  by_cases hj : inC j
                  · rw [hX1_pow M1 i j hi hj]
                  · rw [hu1.1 j hj, mul_zero_k, mul_zero_k]
            _ = 0 := by rw [hM1]; exact finSum_eq_zero_of_all_zero (fun j => zero_mul_k _)
        · cases M1 with
          | zero =>
            have h1 := congrFun (congrFun hM1 i0) i0
            simp [matPow, matId, matZero] at h1
            exact False.elim (one_ne_zero_k h1)
          | succ M1' =>
            simp only [matPow, matMul, matVecMul, vecZero]
            apply finSum_eq_zero_of_all_zero; intro j
            have h0 : finSum (fun r => X1 i r * matPow X1 M1' r j) = 0 :=
              finSum_eq_zero_of_all_zero (fun r => by simp [X1, restr, hi, zero_mul_k])
            rw [h0, zero_mul_k]
      have hX1_2M1 : matVecMul (matPow X1 (2 * M1)) u1 = vecZero n := by
        have h2 : 2 * M1 = M1 + M1 := by omega
        rw [h2, matPow_add, matVecMul_mul, hX1_M1]
        funext i; simp only [matVecMul, vecZero]
        exact finSum_eq_zero_of_all_zero (fun j => mul_zero_k _)
      rw [hX1_even M1] at hX1_2M1
      have hscalar_ne : -(c * c * q u2 u2 * fInv (q u1 u1)) ≠ 0 := by
        intro h0
        have h1 : c * c * q u2 u2 * fInv (q u1 u1) = 0 := by
          have := congrArg Neg.neg h0; rw [neg_neg_k, neg_zero_k] at this; exact this
        cases mul_eq_zero_iff.mp h1 with
        | inl h2 =>
          cases mul_eq_zero_iff.mp h2 with
          | inl h3 =>
            cases mul_eq_zero_iff.mp h3 with
            | inl h => exact hc_ne h
            | inr h => exact hc_ne h
          | inr h => exact ha2 h
        | inr h =>
          have := mul_inv_cancel_k ha1; rw [h, mul_zero_k] at this; exact one_ne_zero_k this.symm
      have hu1_0 : u1 = vecZero n := by
        funext i
        have hi := congrFun hX1_2M1 i
        simp only [vecSmul, vecZero] at hi
        cases mul_eq_zero_iff.mp hi with
        | inl h => exact False.elim (fPow_ne_zero hscalar_ne M1 h)
        | inr h => exact h
      apply ha1
      rw [hu1_0]; simp only [q, vecZero]; apply finSum_eq_zero_of_all_zero; intro i
      by_cases hi : inC i <;> simp [hi, mul_zero_k]
    have hX1_Wperp : ∀ w : Vec K n, inWperp w → matVecMul X1 w = vecZero n := by
      intro w hw
      rw [hWperp_span w hw, matVecMul_add, matVecMul_smul, matVecMul_smul, hX1_u1, hX1_u2, hc0]
      funext i; simp [vecAdd, vecSmul, vecZero, zero_mul_k, mul_zero_k, neg_zero_k, zero_add_k]
    -- Hence X1 * (X2 * X3) = 0!
    funext i j
    have hv := congrFun (hX1_Wperp (matVecMul (restr D2) (matVecMul (restr D3) (stdBasis j)))
                         (hHC_im_Wperp hX2 _)) i
    rw [← matVecMul_mul, ← matVecMul_mul, matVecMul_stdBasis] at hv
    rw [← matMul_assoc]; exact hv
  · -- Case A: No pair of orthogonal non-isotropic vectors in `W^⊥`!
    -- Show that for EVERY `w ∈ inWperp`, `X2 w` is in the radical of `W^⊥` (`∀ z ∈ inWperp, q (X2 w) z = 0`)!
    have hX2_rad : ∀ w : Vec K n, inWperp w → ∀ z : Vec K n, inWperp z →
        q (matVecMul (restr D2) w) z = 0 := by
      intro w hw z hz
      -- Polarization helper: if every vector in a subspace is isotropic, then `q` is identically 0 on it!
      by_cases hex1 : ∃ u1 : Vec K n, inWperp u1 ∧ q u1 u1 ≠ 0
      · obtain ⟨u1, hu1, ha1⟩ := hex1
        -- Every `a ∈ inWperp` with `q a u1 = 0` is isotropic (`q a a = 0`)!
        have hiso : ∀ a : Vec K n, inWperp a → q a u1 = 0 → q a a = 0 := fun a ha ha1_0 =>
          Classical.byContradiction fun hne => hpair ⟨u1, a, hu1, ha, ha1, hne, by rw [hq_comm]; exact ha1_0⟩
        -- By polarization, any two `a, b ∈ inWperp` orthogonal to `u1` satisfy `q a b = 0`!
        have hpol : ∀ a b : Vec K n, inWperp a → inWperp b → q a u1 = 0 → q b u1 = 0 → q a b = 0 := by
          intro a b ha hb ha0 hb0
          have hab_W : inWperp (vecAdd a b) := by
            constructor
            · intro i hi; simp [vecAdd, ha.1 i hi, hb.1 i hi, zero_add_k]
            · intro m; rw [hq_comm, hq_add_r, hq_comm (rowC m) a, ha.2 m, hq_comm (rowC m) b, hb.2 m, zero_add_k]
          have hab_u1 : q (vecAdd a b) u1 = 0 := by
            rw [hq_comm, hq_add_r, hq_comm u1 a, ha0, hq_comm u1 b, hb0, zero_add_k]
          have h0 := hiso (vecAdd a b) hab_W hab_u1
          rw [hq_add_r, hq_comm (vecAdd a b) a, hq_add_r, hq_comm (vecAdd a b) b, hq_add_r,
              hiso a ha ha0, hiso b hb hb0, zero_add_k, add_zero_k, hq_comm b a] at h0
          have h2 : ((1 : K) + 1) * q a b = 0 := by rw [right_distrib_k, one_mul_k]; exact h0
          cases mul_eq_zero_iff.mp h2 with
          | inl h20 => exact False.elim (two_ne_zero h20)
          | inr h => exact h
        -- Decompose `w = c_w u1 + w'` and `z = c_z u1 + z'` with `w', z' ⊥ u1`!
        let cw := q w u1 * fInv (q u1 u1)
        let w' := vecSub w (vecSmul cw u1)
        have hw'_W : inWperp w' := by
          constructor
          · intro i hi; simp [w', vecSub, vecSmul, hw.1 i hi, hu1.1 i hi, mul_zero_k, sub_self_k]
          · intro m; simp only [w']; rw [hq_comm, hq_sub_r, hq_smul_r, hq_comm (rowC m) w, hw.2 m,
                                         hq_comm (rowC m) u1, hu1.2 m, mul_zero_k, sub_self_k]
        have hw'_u1 : q w' u1 = 0 := by
          simp only [w', cw]; rw [hq_comm, hq_sub_r, hq_smul_r, hq_comm u1 w, mul_assoc_k,
                                  inv_mul_cancel_k ha1, mul_one_k, sub_self_k]
        -- Note `w'` is in the radical of `W^⊥` (orthogonal to `u1` and to all `z' ⊥ u1`), so `X2 w' = 0`!
        have hw'_rad : ∀ y : Vec K n, inWperp y → q w' y = 0 := by
          intro y hy
          let cy := q y u1 * fInv (q u1 u1)
          let y' := vecSub y (vecSmul cy u1)
          have hy'_W : inWperp y' := by
            constructor
            · intro i hi; simp [y', vecSub, vecSmul, hy.1 i hi, hu1.1 i hi, mul_zero_k, sub_self_k]
            · intro m; simp only [y']; rw [hq_comm, hq_sub_r, hq_smul_r, hq_comm (rowC m) y, hy.2 m,
                                           hq_comm (rowC m) u1, hu1.2 m, mul_zero_k, sub_self_k]
          have hy'_u1 : q y' u1 = 0 := by
            simp only [y', cy]; rw [hq_comm, hq_sub_r, hq_smul_r, hq_comm u1 y, mul_assoc_k,
                                    inv_mul_cancel_k ha1, mul_one_k, sub_self_k]
          have hy_eq : y = vecAdd y' (vecSmul cy u1) := by
            funext i; simp only [y', vecAdd, vecSub, vecSmul, sub_eq_add_neg]
            rw [add_assoc_k, add_left_neg_k, add_zero_k]
          rw [hy_eq, hq_add_r, hq_smul_r, hpol w' y' hw'_W hy'_W hw'_u1 hy'_u1, hw'_u1, mul_zero_k, zero_add_k]
        have hX2_w' : matVecMul (restr D2) w' = vecZero n := hrad_ann hX2 hw'_W hw'_rad
        -- And `X2 u1` is in `W^⊥` AND orthogonal to `u1` (by skew-symmetry!), hence in the radical!
        have hX2_u1_u1 : q (matVecMul (restr D2) u1) u1 = 0 := by
          have h := hHC_q_skew hX2 u1 u1
          rw [hq_comm u1 (matVecMul (restr D2) u1)] at h
          have h2 : ((1 : K) + 1) * q (matVecMul (restr D2) u1) u1 = 0 := by
            rw [right_distrib_k, one_mul_k]; exact h
          cases mul_eq_zero_iff.mp h2 with
          | inl h20 => exact False.elim (two_ne_zero h20)
          | inr h0 => exact h0
        -- Decompose `z = cz u1 + z'`
        let cz := q z u1 * fInv (q u1 u1)
        let z' := vecSub z (vecSmul cz u1)
        have hz'_W : inWperp z' := by
          constructor
          · intro i hi; simp [z', vecSub, vecSmul, hz.1 i hi, hu1.1 i hi, mul_zero_k, sub_self_k]
          · intro m; simp only [z']; rw [hq_comm, hq_sub_r, hq_smul_r, hq_comm (rowC m) z, hz.2 m,
                                         hq_comm (rowC m) u1, hu1.2 m, mul_zero_k, sub_self_k]
        have hz'_u1 : q z' u1 = 0 := by
          simp only [z', cz]; rw [hq_comm, hq_sub_r, hq_smul_r, hq_comm u1 z, mul_assoc_k,
                                  inv_mul_cancel_k ha1, mul_one_k, sub_self_k]
        have hw_eq : w = vecAdd w' (vecSmul cw u1) := by
          funext i; simp only [w', vecAdd, vecSub, vecSmul, sub_eq_add_neg]
          rw [add_assoc_k, add_left_neg_k, add_zero_k]
        have hz_eq : z = vecAdd z' (vecSmul cz u1) := by
          funext i; simp only [z', vecAdd, vecSub, vecSmul, sub_eq_add_neg]
          rw [add_assoc_k, add_left_neg_k, add_zero_k]
        rw [hw_eq, matVecMul_add, matVecMul_smul, hX2_w']
        have hzero_add : vecAdd (vecZero n) (vecSmul cw (matVecMul (restr D2) u1)) =
                         vecSmul cw (matVecMul (restr D2) u1) := by
          funext i; simp [vecAdd, vecZero, zero_add_k]
        rw [hzero_add, hq_comm, hq_smul_r, hq_comm, hz_eq, hq_add_r, hq_smul_r,
            hpol (matVecMul (restr D2) u1) z' (hHC_im_Wperp hX2 u1) hz'_W hX2_u1_u1 hz'_u1,
            hX2_u1_u1, mul_zero_k, zero_add_k, mul_zero_k]
      · -- Every vector in `W^⊥` is isotropic -> by polarization, `q` vanishes identically on `W^⊥`!
        have hiso : ∀ a : Vec K n, inWperp a → q a a = 0 := fun a ha =>
          Classical.byContradiction fun hne => hex1 ⟨a, ha, hne⟩
        have hX2w := hHC_im_Wperp hX2 w
        have hadd_W : inWperp (vecAdd (matVecMul (restr D2) w) z) := by
          constructor
          · intro i hi; simp [vecAdd, hX2w.1 i hi, hz.1 i hi, zero_add_k]
          · intro m; rw [hq_comm, hq_add_r, hq_comm (rowC m), hX2w.2 m, hq_comm (rowC m), hz.2 m, zero_add_k]
        have h0 := hiso _ hadd_W
        rw [hq_add_r, hq_comm (vecAdd _ z) (matVecMul (restr D2) w), hq_add_r,
            hq_comm (vecAdd _ z) z, hq_add_r, hiso _ hX2w, hiso z hz, zero_add_k, add_zero_k, hq_comm z] at h0
        have h2 : ((1 : K) + 1) * q (matVecMul (restr D2) w) z = 0 := by
          rw [right_distrib_k, one_mul_k]; exact h0
        cases mul_eq_zero_iff.mp h2 with
        | inl h20 => exact False.elim (two_ne_zero h20)
        | inr h => exact h
    -- Therefore `X1 (X2 (X3 v)) = 0` for all `v`!
    funext i j
    have hv := congrFun (hrad_ann hX1 (hHC_im_Wperp hX2 (matVecMul (restr D3) (stdBasis j)))
                         (hX2_rad (matVecMul (restr D3) (stdBasis j)) (hHC_im_Wperp hX3 (stdBasis j)))) i
    rw [← matVecMul_mul, ← matVecMul_mul, matVecMul_stdBasis] at hv
    rw [← matMul_assoc]; exact hv

end OrthStabilizer

/-! ## Section 7: Assembly of Theorem 1 (Nilpotency Class ≤ 3) and Filiform-5 Obstruction -/

section MainTheorem

open Classical

variable {K : Type u} [Field K]

/-- Every 4-fold associative product of nilpotent derivations of an evolution algebra `A`
    with nilpotent `Der(A)` is identically zero! -/
theorem nilp_der_quad_mul_zero [CharZero K] {n : Nat} {A : EvoAlg K n}
    (hNil : IsNilpotentDer A)
    {D1 D2 D3 D4 : Mat K n}
    (hD1 : IsDerivation A D1) (hD2 : IsDerivation A D2)
    (hD3 : IsDerivation A D3) (hD4 : IsDerivation A D4)
    {M1 M2 M3 M4 : Nat}
    (hM1 : matPow D1 M1 = matZero n) (hM2 : matPow D2 M2 = matZero n)
    (hM3 : matPow D3 M3 = matZero n) (hM4 : matPow D4 M4 = matZero n) :
    matMul D1 (matMul D2 (matMul D3 D4)) = matZero n := by
  -- Helper: for any nilpotent derivation `D`, `D i j = 0` unless either
  -- (`i ∈ Z` and `j ∉ Z`), or (`collinear A i j`).
  have hblock : ∀ {D : Mat K n} {M : Nat}, IsDerivation A D → matPow D M = matZero n →
      ∀ i j : Fin n, D i j ≠ 0 → (isZeroRow A i ∧ ¬ isZeroRow A j) ∨ collinear A i j := by
    intro D M hD hM i j hne
    by_cases hi : isZeroRow A i
    · by_cases hj : isZeroRow A j
      · exact False.elim (hne (nilp_der_Z_block_zero hNil hD hM i j hi hj))
      · exact Or.inl ⟨hi, hj⟩
    · by_cases hj : isZeroRow A j
      · exact False.elim (hne (der_zero_row_col hD hj hi))
      · right
        exact Classical.byContradiction fun hnc => hne (der_non_collinear_zero hD hj hi (fun h => hnc (collinear_symm h)))
  -- Key step: show `(D2 * (D3 * D4)) r j = 0` whenever `r ∉ Z`!
  have htop3 : ∀ r j : Fin n, ¬ isZeroRow A r → matMul D2 (matMul D3 D4) r j = 0 := by
    intro r j hr
    let inC (x : Fin n) : Prop := collinear A r x
    let restr (D : Mat K n) : Mat K n := fun a b => if inC a ∧ inC b then D a b else 0
    have htriple := nilp_der_block_triple_zero hNil hr hD2 hD3 hD4 hM2 hM3 hM4
    have h0 := congrFun (congrFun htriple r) j
    -- Show `(D2 * (D3 * D4)) r j = (restr D2 * (restr D3 * restr D4)) r j`!
    have hmatch : matMul D2 (matMul D3 D4) r j = matMul (restr D2) (matMul (restr D3) (restr D4)) r j := by
      simp only [matMul]
      apply finSum_congr; intro a
      by_cases ha : inC a
      · have hrr : inC r := collinear_refl hr
        have hD2 : restr D2 r a = D2 r a := by simp [restr, hrr, ha]
        rw [hD2]
        congr 1
        apply finSum_congr; intro b
        by_cases hb : inC b
        · have hD3 : restr D3 a b = D3 a b := by simp [restr, ha, hb]
          rw [hD3]
          by_cases hj : inC j
          · have hD4 : restr D4 b j = D4 b j := by simp [restr, hb, hj]
            rw [hD4]
          · have hD4r : restr D4 b j = 0 := by simp [restr, hj]
            have hD4_0 : D4 b j = 0 := Classical.byContradiction fun hne => by
              cases hblock hD4 hM4 b j hne with
              | inl h => exact hb.2.1 h.1
              | inr h => exact hj (collinear_trans hb h)
            rw [hD4r, hD4_0, mul_zero_k]
        · have hD3r : restr D3 a b = 0 := by simp [restr, hb]
          have hD3_0 : D3 a b = 0 := Classical.byContradiction fun hne => by
            cases hblock hD3 hM3 a b hne with
            | inl h => exact ha.2.1 h.1
            | inr h => exact hb (collinear_trans ha h)
          rw [hD3r, hD3_0, zero_mul_k, zero_mul_k]
      · have hD2r : restr D2 r a = 0 := by simp [restr, ha]
        have hD2_0 : D2 r a = 0 := Classical.byContradiction fun hne => by
          cases hblock hD2 hM2 r a hne with
          | inl h => exact hr h.1
          | inr h => exact ha h
        rw [hD2r, hD2_0, zero_mul_k, zero_mul_k]
    rw [hmatch]; exact h0
  -- Now `(D1 * (D2 * (D3 * D4))) i j = ∑_r D1 i r * (D2 * (D3 * D4)) r j = 0`!
  -- For `r ∉ Z`, `(D2 * (D3 * D4)) r j = 0` by `htop3`!
  -- For `r ∈ Z`, `D1 i r = 0` (since `D1 i r ≠ 0 → r ∉ Z` by `hblock`)!
  funext i j
  simp only [matMul, matZero]
  apply finSum_eq_zero_of_all_zero; intro r
  by_cases hr : isZeroRow A r
  · have hD1_0 : D1 i r = 0 := Classical.byContradiction fun hne => by
      cases hblock hD1 hM1 i r hne with
      | inl h => exact h.2 hr
      | inr h => exact h.2.1 hr
    rw [hD1_0, zero_mul_k]
  · change D1 i r * matMul D2 (matMul D3 D4) r j = 0
    rw [htop3 r j hr, mul_zero_k]

/-- **Main Theorem 1 (Sharp Nilpotency-Class Bound ≤ 3)**:
    Over any algebraically closed field `K` of characteristic `0`, if `A` is any
    finite-dimensional evolution `K`-algebra whose derivation Lie algebra `Der(A)` is
    nilpotent, then `Der(A)` has nilpotency class at most `3`:
    `[[[D1, D2], D3], D4] = 0` for all `D1, D2, D3, D4 ∈ Der(A)`. -/
theorem der_nilpotent_class_le_three [CharZero K] [AlgClosed K] {n : Nat}
    (A : EvoAlg K n) (hNil : IsNilpotentDer A)
    (D1 D2 D3 D4 : Mat K n)
    (hD1 : IsDerivation A D1) (hD2 : IsDerivation A D2)
    (hD3 : IsDerivation A D3) (hD4 : IsDerivation A D4) :
    matBracket (matBracket (matBracket D1 D2) D3) D4 = matZero n := by
  -- Obtain Jordan–Chevalley decompositions of D1, D2, D3, D4
  obtain ⟨S1⟩ := exists_spectral_decomp D1
  obtain ⟨S2⟩ := exists_spectral_decomp D2
  obtain ⟨S3⟩ := exists_spectral_decomp D3
  obtain ⟨S4⟩ := exists_spectral_decomp D4
  rcases hNil with ⟨c, hc⟩
  have hNil' : IsNilpotentDer A := ⟨c, hc⟩
  -- Semisimple parts are central in Der(A)!
  have hS1_cent : ∀ T, IsDerivation A T → matBracket S1.semisimple T = matZero n :=
    fun T hT => S1.semisimple_central (hc D1 T hD1 hT)
  have hS2_cent : ∀ T, IsDerivation A T → matBracket S2.semisimple T = matZero n :=
    fun T hT => S2.semisimple_central (hc D2 T hD2 hT)
  have hS3_cent : ∀ T, IsDerivation A T → matBracket S3.semisimple T = matZero n :=
    fun T hT => S3.semisimple_central (hc D3 T hD3 hT)
  have hS4_cent : ∀ T, IsDerivation A T → matBracket S4.semisimple T = matZero n :=
    fun T hT => S4.semisimple_central (hc D4 T hD4 hT)
  -- Replace D1, D2, D3, D4 by their nilpotent parts directly:
  have h12 : matBracket D1 D2 = matBracket S1.nilpotent S2.nilpotent := by
    have hD1_eq : D1 = matAdd S1.semisimple S1.nilpotent := (matAdd_sub_cancel S1.semisimple D1).symm
    have hD2_eq : D2 = matAdd S2.semisimple S2.nilpotent := (matAdd_sub_cancel S2.semisimple D2).symm
    have hstep1 : matBracket D1 D2 = matBracket S1.nilpotent D2 := by
      calc matBracket D1 D2 = matBracket (matAdd S1.semisimple S1.nilpotent) D2 := by rw [← hD1_eq]
        _ = matAdd (matBracket S1.semisimple D2) (matBracket S1.nilpotent D2) := matBracket_add_left _ _ _
        _ = matBracket S1.nilpotent D2 := by rw [hS1_cent D2 hD2, matAdd_zero_left]
    have hstep2 : matBracket S1.nilpotent D2 = matBracket S1.nilpotent S2.nilpotent := by
      have hcomm : matBracket S1.nilpotent S2.semisimple = matZero n := by
        have h := hS2_cent S1.nilpotent (S1.nilpotent_isDer hD1)
        rw [matBracket_eq_zero_iff] at h ⊢; exact h.symm
      calc matBracket S1.nilpotent D2 = matBracket S1.nilpotent (matAdd S2.semisimple S2.nilpotent) := by rw [← hD2_eq]
        _ = matAdd (matBracket S1.nilpotent S2.semisimple) (matBracket S1.nilpotent S2.nilpotent) := matBracket_add_right _ _ _
        _ = matBracket S1.nilpotent S2.nilpotent := by rw [hcomm, matAdd_zero_left]
    exact hstep1.trans hstep2
  have h12_der : IsDerivation A (matBracket S1.nilpotent S2.nilpotent) :=
    (S1.nilpotent_isDer hD1).bracket (S2.nilpotent_isDer hD2)
  have h123 : matBracket (matBracket D1 D2) D3 = matBracket (matBracket S1.nilpotent S2.nilpotent) S3.nilpotent := by
    rw [h12]
    have hD3_eq : D3 = matAdd S3.semisimple S3.nilpotent := (matAdd_sub_cancel S3.semisimple D3).symm
    have hcomm : matBracket (matBracket S1.nilpotent S2.nilpotent) S3.semisimple = matZero n := by
      have h := hS3_cent _ h12_der
      rw [matBracket_eq_zero_iff] at h ⊢; exact h.symm
    calc matBracket (matBracket S1.nilpotent S2.nilpotent) D3
        = matBracket (matBracket S1.nilpotent S2.nilpotent) (matAdd S3.semisimple S3.nilpotent) := by rw [← hD3_eq]
      _ = matAdd (matBracket (matBracket S1.nilpotent S2.nilpotent) S3.semisimple)
                 (matBracket (matBracket S1.nilpotent S2.nilpotent) S3.nilpotent) := matBracket_add_right _ _ _
      _ = matBracket (matBracket S1.nilpotent S2.nilpotent) S3.nilpotent := by rw [hcomm, matAdd_zero_left]
  have h123_der : IsDerivation A (matBracket (matBracket S1.nilpotent S2.nilpotent) S3.nilpotent) :=
    h12_der.bracket (S3.nilpotent_isDer hD3)
  have h1234 : matBracket (matBracket (matBracket D1 D2) D3) D4 =
      matBracket (matBracket (matBracket S1.nilpotent S2.nilpotent) S3.nilpotent) S4.nilpotent := by
    rw [h123]
    have hD4_eq : D4 = matAdd S4.semisimple S4.nilpotent := (matAdd_sub_cancel S4.semisimple D4).symm
    have hcomm : matBracket (matBracket (matBracket S1.nilpotent S2.nilpotent) S3.nilpotent) S4.semisimple = matZero n := by
      have h := hS4_cent _ h123_der
      rw [matBracket_eq_zero_iff] at h ⊢; exact h.symm
    calc matBracket (matBracket (matBracket S1.nilpotent S2.nilpotent) S3.nilpotent) D4
        = matBracket (matBracket (matBracket S1.nilpotent S2.nilpotent) S3.nilpotent) (matAdd S4.semisimple S4.nilpotent) := by rw [← hD4_eq]
      _ = matAdd (matBracket (matBracket (matBracket S1.nilpotent S2.nilpotent) S3.nilpotent) S4.semisimple)
                 (matBracket (matBracket (matBracket S1.nilpotent S2.nilpotent) S3.nilpotent) S4.nilpotent) := matBracket_add_right _ _ _
      _ = matBracket (matBracket (matBracket S1.nilpotent S2.nilpotent) S3.nilpotent) S4.nilpotent := by rw [hcomm, matAdd_zero_left]
  rw [h1234]
  -- Now expand `[[[N1, N2], N3], N4]` into 4-fold products of `{N1, N2, N3, N4}` — every one is 0!
  obtain ⟨M1, hM1⟩ := S1.nilpotent_is_nilpotent
  obtain ⟨M2, hM2⟩ := S2.nilpotent_is_nilpotent
  obtain ⟨M3, hM3⟩ := S3.nilpotent_is_nilpotent
  obtain ⟨M4, hM4⟩ := S4.nilpotent_is_nilpotent
  have hN1 := S1.nilpotent_isDer hD1
  have hN2 := S2.nilpotent_isDer hD2
  have hN3 := S3.nilpotent_isDer hD3
  have hN4 := S4.nilpotent_isDer hD4
  let N1 := S1.nilpotent; let N2 := S2.nilpotent; let N3 := S3.nilpotent; let N4 := S4.nilpotent
  have hq : ∀ {A1 A2 A3 A4 : Mat K n},
      (∃ M, IsDerivation A A1 ∧ matPow A1 M = matZero n) →
      (∃ M, IsDerivation A A2 ∧ matPow A2 M = matZero n) →
      (∃ M, IsDerivation A A3 ∧ matPow A3 M = matZero n) →
      (∃ M, IsDerivation A A4 ∧ matPow A4 M = matZero n) →
      matMul A1 (matMul A2 (matMul A3 A4)) = matZero n := by
    intro A1 A2 A3 A4 ⟨m1, hd1, hm1⟩ ⟨m2, hd2, hm2⟩ ⟨m3, hd3, hm3⟩ ⟨m4, hd4, hm4⟩
    exact nilp_der_quad_mul_zero hNil' hd1 hd2 hd3 hd4 hm1 hm2 hm3 hm4
  have p1 : ∃ M, IsDerivation A N1 ∧ matPow N1 M = matZero n := ⟨M1, hN1, hM1⟩
  have p2 : ∃ M, IsDerivation A N2 ∧ matPow N2 M = matZero n := ⟨M2, hN2, hM2⟩
  have p3 : ∃ M, IsDerivation A N3 ∧ matPow N3 M = matZero n := ⟨M3, hN3, hM3⟩
  have p4 : ∃ M, IsDerivation A N4 ∧ matPow N4 M = matZero n := ⟨M4, hN4, hM4⟩
  simp only [matBracket, matMul_sub_left, matMul_sub_right, matMul_assoc]
  rw [hq p1 p2 p3 p4, hq p2 p1 p3 p4, hq p3 p1 p2 p4, hq p3 p2 p1 p4,
      hq p4 p1 p2 p3, hq p4 p2 p1 p3, hq p4 p3 p1 p2, hq p4 p3 p2 p1]
  simp only [matSub_self]

/-- A finite-dimensional Lie algebra over `K` on `Vec K m`. -/
structure LieAlg (K : Type u) [Field K] (m : Nat) where
  br : Vec K m → Vec K m → Vec K m

/-- Realizability of a Lie algebra `L` as `Der(A)` for an evolution algebra `A`:
    there exists a linear isomorphism `Φ : Vec K m → { D // IsDerivation A D }` preserving the bracket. -/
def IsRealizableAsDer {m n : Nat} (A : EvoAlg K n) (L : LieAlg K m) : Prop :=
  ∃ Φ : Vec K m → Mat K n,
    (∀ x, IsDerivation A (Φ x)) ∧
    (∀ x y, Φ (L.br x y) = matBracket (Φ x) (Φ y)) ∧
    (∀ x y, Φ x = Φ y → x = y) ∧
    (∀ D, IsDerivation A D → ∃ x, Φ x = D) ∧
    (Φ (vecZero m) = matZero n)

/-- The 5-dimensional filiform nilpotent (hence solvable) Lie algebra `f_5` of nilpotency class 4:
    `[e_0, e_1] = e_2`, `[e_0, e_2] = e_3`, `[e_0, e_3] = e_4`. -/
def filiform5LieAlg (K : Type u) [Field K] : LieAlg K 5 where
  br x y := fun k =>
    match k.val with
    | 2 => x ⟨0, by omega⟩ * y ⟨1, by omega⟩ - y ⟨0, by omega⟩ * x ⟨1, by omega⟩
    | 3 => x ⟨0, by omega⟩ * y ⟨2, by omega⟩ - y ⟨0, by omega⟩ * x ⟨2, by omega⟩
    | 4 => x ⟨0, by omega⟩ * y ⟨3, by omega⟩ - y ⟨0, by omega⟩ * x ⟨3, by omega⟩
    | _ => 0

/-- **Corollary (Negative Answer to Question 36 for Nilpotent and Solvable Lie Algebras)**:
    Over any algebraically closed field `K` of characteristic `0`, the 5-dimensional filiform
    nilpotent (and hence solvable) Lie algebra `f_5` is NOT isomorphic to `Der(A)` for any
    finite-dimensional evolution `K`-algebra `A`. -/
theorem filiform5_not_realizable [CharZero K] [AlgClosed K] {n : Nat} (A : EvoAlg K n) :
    ¬ IsRealizableAsDer A (filiform5LieAlg K) := by
  intro ⟨Φ, hDer, hBr, hInj, hSurj, hZero⟩
  -- First, `f_5` is nilpotent of class 4, hence `IsNilpotentDer A` holds with bound `c = 4`!
  have hNil : IsNilpotentDer A := by
    refine ⟨4, ?_⟩
    intro D T hD hT
    obtain ⟨x, rfl⟩ := hSurj D hD
    obtain ⟨y, rfl⟩ := hSurj T hT
    -- Show `adPow (Φ x) 4 (Φ y) = Φ (br x (br x (br x (br x y)))) = Φ 0 = 0`!
    have had : adPow (Φ x) 4 (Φ y) =
        Φ ((filiform5LieAlg K).br x ((filiform5LieAlg K).br x
          ((filiform5LieAlg K).br x ((filiform5LieAlg K).br x y)))) := by
      simp only [adPow, ← hBr]
    rw [had]
    have h0 : (filiform5LieAlg K).br x ((filiform5LieAlg K).br x
        ((filiform5LieAlg K).br x ((filiform5LieAlg K).br x y))) = vecZero 5 := by
      -- Prove step by step: br x z has coords 0, 1 equal to 0; br^2 has 0,1,2 = 0; br^3 has 0,1,2,3 = 0; br^4 = 0!
      let b1 := (filiform5LieAlg K).br x y
      let b2 := (filiform5LieAlg K).br x b1
      let b3 := (filiform5LieAlg K).br x b2
      let b4 := (filiform5LieAlg K).br x b3
      have hb1_0 : b1 ⟨0, by omega⟩ = 0 := rfl
      have hb1_1 : b1 ⟨1, by omega⟩ = 0 := rfl
      have hb2_0 : b2 ⟨0, by omega⟩ = 0 := rfl
      have hb2_1 : b2 ⟨1, by omega⟩ = 0 := rfl
      have hb2_2 : b2 ⟨2, by omega⟩ = 0 := by
        change x ⟨0, by omega⟩ * b1 ⟨1, by omega⟩ - b1 ⟨0, by omega⟩ * x ⟨1, by omega⟩ = 0
        rw [hb1_0, hb1_1, mul_zero_k, zero_mul_k, sub_self_k]
      have hb3_0 : b3 ⟨0, by omega⟩ = 0 := rfl
      have hb3_1 : b3 ⟨1, by omega⟩ = 0 := rfl
      have hb3_2 : b3 ⟨2, by omega⟩ = 0 := by
        change x ⟨0, by omega⟩ * b2 ⟨1, by omega⟩ - b2 ⟨0, by omega⟩ * x ⟨1, by omega⟩ = 0
        rw [hb2_0, hb2_1, mul_zero_k, zero_mul_k, sub_self_k]
      have hb3_3 : b3 ⟨3, by omega⟩ = 0 := by
        change x ⟨0, by omega⟩ * b2 ⟨2, by omega⟩ - b2 ⟨0, by omega⟩ * x ⟨2, by omega⟩ = 0
        rw [hb2_0, hb2_2, mul_zero_k, zero_mul_k, sub_self_k]
      funext k
      match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ =>
        change x ⟨0, by omega⟩ * b3 ⟨1, by omega⟩ - b3 ⟨0, by omega⟩ * x ⟨1, by omega⟩ = 0
        rw [hb3_0, hb3_1, mul_zero_k, zero_mul_k, sub_self_k]
      | ⟨3, _⟩ =>
        change x ⟨0, by omega⟩ * b3 ⟨2, by omega⟩ - b3 ⟨0, by omega⟩ * x ⟨2, by omega⟩ = 0
        rw [hb3_0, hb3_2, mul_zero_k, zero_mul_k, sub_self_k]
      | ⟨4, _⟩ =>
        change x ⟨0, by omega⟩ * b3 ⟨3, by omega⟩ - b3 ⟨0, by omega⟩ * x ⟨3, by omega⟩ = 0
        rw [hb3_0, hb3_3, mul_zero_k, zero_mul_k, sub_self_k]
    rw [h0, hZero]
  -- Now apply `der_nilpotent_class_le_three` to `e_0, e_1, e_0, e_0`!
  let e0 : Vec K 5 := stdBasis ⟨0, by omega⟩
  let e1 : Vec K 5 := stdBasis ⟨1, by omega⟩
  have h0 := der_nilpotent_class_le_three A hNil (Φ e0) (Φ e1) (Φ e0) (Φ e0)
    (hDer e0) (hDer e1) (hDer e0) (hDer e0)
  rw [← hBr, ← hBr, ← hBr] at h0
  have hvec0 : (filiform5LieAlg K).br ((filiform5LieAlg K).br ((filiform5LieAlg K).br e0 e1) e0) e0 = vecZero 5 :=
    hInj _ _ (h0.trans hZero.symm)
  -- Evaluate coordinate 4 of `[[[e0, e1], e0], e0]`:
  let c1 := (filiform5LieAlg K).br e0 e1
  let c2 := (filiform5LieAlg K).br c1 e0
  let c3 := (filiform5LieAlg K).br c2 e0
  have hc1_2 : c1 ⟨2, by omega⟩ = 1 := by
    change e0 ⟨0, by omega⟩ * e1 ⟨1, by omega⟩ - e1 ⟨0, by omega⟩ * e0 ⟨1, by omega⟩ = 1
    simp [e0, e1, stdBasis, one_mul_k, zero_mul_k, sub_eq_add_neg, neg_zero_k, add_zero_k]
  have hc2_3 : c2 ⟨3, by omega⟩ = -1 := by
    change c1 ⟨0, by omega⟩ * e0 ⟨2, by omega⟩ - e0 ⟨0, by omega⟩ * c1 ⟨2, by omega⟩ = -1
    have hc1_0 : c1 ⟨0, by omega⟩ = 0 := rfl
    have he0_0 : e0 ⟨0, by omega⟩ = 1 := by simp [e0, stdBasis]
    rw [hc1_0, he0_0, hc1_2, zero_mul_k, one_mul_k, sub_eq_add_neg, zero_add_k]
  have hc3_4 : c3 ⟨4, by omega⟩ = 1 := by
    change c2 ⟨0, by omega⟩ * e0 ⟨3, by omega⟩ - e0 ⟨0, by omega⟩ * c2 ⟨3, by omega⟩ = 1
    have hc2_0 : c2 ⟨0, by omega⟩ = 0 := rfl
    have he0_0 : e0 ⟨0, by omega⟩ = 1 := by simp [e0, stdBasis]
    rw [hc2_0, he0_0, hc2_3, zero_mul_k, one_mul_k, sub_eq_add_neg, zero_add_k, neg_neg_k]
  have h4 : c3 ⟨4, by omega⟩ = 0 := congrFun hvec0 ⟨4, by omega⟩
  rw [hc3_4] at h4
  exact one_ne_zero_k h4

end MainTheorem

/-! ## Section 8: Sharpness of the Bound (Exact Nilpotency Class 3 Over Every Field of Char 0) -/

section Sharpness

open Classical

variable {K : Type u} [Field K]

def c3Lam (K : Type u) [Field K] (i : Nat) : K :=
  if i = 1 ∨ i = 3 then -1 else 1

def c3Entry (K : Type u) [Field K] (i j : Nat) : K :=
  if i < 5 then
    if j = 0 ∨ j = 1 ∨ j = 5 then c3Lam K i else 0
  else if i = 5 then
    if j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 6 then 1 else 0
  else if i = 7 then
    if j = 2 ∨ j = 3 ∨ j = 5 then 1 else if j = 6 then (1 : K) + 1 else 0
  else 0

/-- Explicit 8-dimensional `ℚ`-rational evolution algebra `A_3` whose derivation algebra
    is 8-dimensional and nilpotent of exact nilpotency class `3`. -/
def classThreeEvoAlg (K : Type u) [Field K] : EvoAlg K 8 where
  M i j := c3Entry K i.val j.val

/-- Witness derivation `B1` of `classThreeEvoAlg K`. -/
def classThreeB1 (K : Type u) [Field K] : Mat K 8 := fun i j =>
  if (i.val = 0 ∨ i.val = 1) ∧ j.val = 4 then 1
  else if i.val = 4 ∧ j.val = 0 then -1
  else if i.val = 4 ∧ j.val = 1 then 1
  else 0

/-- Witness derivation `B2` of `classThreeEvoAlg K`. -/
def classThreeB2 (K : Type u) [Field K] : Mat K 8 := fun i j =>
  if (i.val = 2 ∨ i.val = 3) ∧ j.val = 4 then 1
  else if i.val = 4 ∧ j.val = 2 then -1
  else if i.val = 4 ∧ j.val = 3 then 1
  else 0

/-- Witness derivation `B6` of `classThreeEvoAlg K`. -/
def classThreeB6 (K : Type u) [Field K] : Mat K 8 := fun i j =>
  if i.val = 6 ∧ (j.val = 0 ∨ j.val = 2) then -1
  else if i.val = 6 ∧ j.val = 5 then 1
  else 0

/-- Expand `finSum` on `Fin 8` explicitly into 8 terms. -/
theorem finSum_8 (f : Fin 8 → K) :
    finSum f =
      ((((((f ⟨0, by omega⟩ + f ⟨1, by omega⟩) + f ⟨2, by omega⟩) + f ⟨3, by omega⟩) +
         f ⟨4, by omega⟩) + f ⟨5, by omega⟩) + f ⟨6, by omega⟩) + f ⟨7, by omega⟩ := by
  simp only [finSum, zero_add_k]; rfl

theorem classThreeB1_isDer : IsDerivation (classThreeEvoAlg K) (classThreeB1 K) := by
  rw [isDer_iff_basis]
  constructor
  · intro i j _ k
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩; rcases k with ⟨kv, hk⟩
    change classThreeB1 K ⟨jv, hj⟩ ⟨iv, hi⟩ * c3Entry K jv kv +
           classThreeB1 K ⟨iv, hi⟩ ⟨jv, hj⟩ * c3Entry K iv kv = 0
    simp only [classThreeB1, c3Entry, c3Lam]
    by_cases h04 : iv = 0 ∧ jv = 4
    · rcases h04 with ⟨rfl, rfl⟩
      by_cases hkv : kv = 0 ∨ kv = 1 ∨ kv = 5 <;>
        simp [hkv, one_mul_k, neg_one_mul_k, add_left_neg_k, mul_zero_k, zero_add_k]
    · by_cases h40 : iv = 4 ∧ jv = 0
      · rcases h40 with ⟨rfl, rfl⟩
        by_cases hkv : kv = 0 ∨ kv = 1 ∨ kv = 5 <;>
          simp [hkv, one_mul_k, neg_one_mul_k, add_right_neg_k, mul_zero_k, zero_add_k]
      · by_cases h14 : iv = 1 ∧ jv = 4
        · rcases h14 with ⟨rfl, rfl⟩
          by_cases hkv : kv = 0 ∨ kv = 1 ∨ kv = 5 <;>
            simp [hkv, one_mul_k, add_right_neg_k, mul_zero_k, zero_add_k]
        · by_cases h41 : iv = 4 ∧ jv = 1
          · rcases h41 with ⟨rfl, rfl⟩
            by_cases hkv : kv = 0 ∨ kv = 1 ∨ kv = 5 <;>
              simp [hkv, one_mul_k, add_left_neg_k, mul_zero_k, zero_add_k]
          · have h1 : ¬ ((jv = 0 ∨ jv = 1) ∧ iv = 4) := by omega
            have h2 : ¬ (jv = 4 ∧ iv = 0) := by omega
            have h3 : ¬ (jv = 4 ∧ iv = 1) := by omega
            have h4 : ¬ ((iv = 0 ∨ iv = 1) ∧ jv = 4) := by omega
            have h5 : ¬ (iv = 4 ∧ jv = 0) := by omega
            have h6 : ¬ (iv = 4 ∧ jv = 1) := by omega
            simp [h1, h2, h3, h4, h5, h6, zero_mul_k, zero_add_k]
  · intro i k
    rcases i with ⟨iv, hi⟩; rcases k with ⟨kv, hk⟩
    rw [finSum_8]
    have hdiag : classThreeB1 K ⟨iv, hi⟩ ⟨iv, hi⟩ = 0 := by
      simp only [classThreeB1]
      have h1 : ¬ ((iv = 0 ∨ iv = 1) ∧ iv = 4) := by omega
      have h2 : ¬ (iv = 4 ∧ iv = 0) := by omega
      have h3 : ¬ (iv = 4 ∧ iv = 1) := by omega
      simp [h1, h2, h3]
    rw [hdiag, mul_zero_k, zero_mul_k]
    by_cases hk4 : kv = 4
    · subst hk4
      simp only [classThreeB1, classThreeEvoAlg, c3Entry, c3Lam, ite_true]
      by_cases hi5 : iv < 5
      · by_cases h13 : iv = 1 ∨ iv = 3 <;>
          simp [hi5, h13, one_mul_k, neg_one_mul_k, mul_neg_k, neg_neg_k, neg_zero_k,
                add_left_neg_k, add_right_neg_k, mul_zero_k, zero_mul_k, add_zero_k]
      · by_cases hi5e : iv = 5
        · subst hi5e; simp [mul_zero_k, zero_mul_k, add_zero_k]
        · by_cases hi7 : iv = 7
          · subst hi7; simp [mul_zero_k, zero_mul_k, add_zero_k]
          · simp [hi5, hi5e, hi7, mul_zero_k, add_zero_k]
    · by_cases hk01 : kv = 0 ∨ kv = 1
      · have hzero_m : ∀ (m : Fin 8), m.val ≠ 4 → classThreeB1 K ⟨kv, hk⟩ m = 0 := by
          intro m hne; simp only [classThreeB1]
          have h1 : ¬ ((kv = 0 ∨ kv = 1) ∧ m.val = 4) := by omega
          simp [hk4, h1]
        have hM4 : (classThreeEvoAlg K).M ⟨iv, hi⟩ ⟨4, by omega⟩ = 0 := by
          change c3Entry K iv 4 = 0
          simp only [c3Entry]
          split <;> simp
        rw [hzero_m ⟨0, by omega⟩ (by simp), hzero_m ⟨1, by omega⟩ (by simp),
            hzero_m ⟨2, by omega⟩ (by simp), hzero_m ⟨3, by omega⟩ (by simp),
            hM4,
            hzero_m ⟨5, by omega⟩ (by simp), hzero_m ⟨6, by omega⟩ (by simp),
            hzero_m ⟨7, by omega⟩ (by simp)]
        simp [zero_mul_k, mul_zero_k, add_zero_k]
      · have h0 : ∀ (m : Fin 8), classThreeB1 K ⟨kv, hk⟩ m = 0 := by
          intro m; simp only [classThreeB1]
          have h1 : ¬ ((kv = 0 ∨ kv = 1) ∧ m.val = 4) := by omega
          simp [hk4, h1]
        simp [h0, zero_mul_k, add_zero_k]

theorem classThreeB2_isDer : IsDerivation (classThreeEvoAlg K) (classThreeB2 K) := by
  rw [isDer_iff_basis]
  constructor
  · intro i j _ k
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩; rcases k with ⟨kv, hk⟩
    change classThreeB2 K ⟨jv, hj⟩ ⟨iv, hi⟩ * c3Entry K jv kv +
           classThreeB2 K ⟨iv, hi⟩ ⟨jv, hj⟩ * c3Entry K iv kv = 0
    simp only [classThreeB2, c3Entry, c3Lam]
    by_cases h24 : iv = 2 ∧ jv = 4
    · rcases h24 with ⟨rfl, rfl⟩
      by_cases hkv : kv = 0 ∨ kv = 1 ∨ kv = 5 <;>
        simp [hkv, one_mul_k, neg_one_mul_k, add_left_neg_k, mul_zero_k, zero_add_k]
    · by_cases h42 : iv = 4 ∧ jv = 2
      · rcases h42 with ⟨rfl, rfl⟩
        by_cases hkv : kv = 0 ∨ kv = 1 ∨ kv = 5 <;>
          simp [hkv, one_mul_k, neg_one_mul_k, add_right_neg_k, mul_zero_k, zero_add_k]
      · by_cases h34 : iv = 3 ∧ jv = 4
        · rcases h34 with ⟨rfl, rfl⟩
          by_cases hkv : kv = 0 ∨ kv = 1 ∨ kv = 5 <;>
            simp [hkv, one_mul_k, add_right_neg_k, mul_zero_k, zero_add_k]
        · by_cases h43 : iv = 4 ∧ jv = 3
          · rcases h43 with ⟨rfl, rfl⟩
            by_cases hkv : kv = 0 ∨ kv = 1 ∨ kv = 5 <;>
              simp [hkv, one_mul_k, add_left_neg_k, mul_zero_k, zero_add_k]
          · have h1 : ¬ ((jv = 2 ∨ jv = 3) ∧ iv = 4) := by omega
            have h2 : ¬ (jv = 4 ∧ iv = 2) := by omega
            have h3 : ¬ (jv = 4 ∧ iv = 3) := by omega
            have h4 : ¬ ((iv = 2 ∨ iv = 3) ∧ jv = 4) := by omega
            have h5 : ¬ (iv = 4 ∧ jv = 2) := by omega
            have h6 : ¬ (iv = 4 ∧ jv = 3) := by omega
            simp [h1, h2, h3, h4, h5, h6, zero_mul_k, zero_add_k]
  · intro i k
    rcases i with ⟨iv, hi⟩; rcases k with ⟨kv, hk⟩
    rw [finSum_8]
    have hdiag : classThreeB2 K ⟨iv, hi⟩ ⟨iv, hi⟩ = 0 := by
      simp only [classThreeB2]
      have h1 : ¬ ((iv = 2 ∨ iv = 3) ∧ iv = 4) := by omega
      have h2 : ¬ (iv = 4 ∧ iv = 2) := by omega
      have h3 : ¬ (iv = 4 ∧ iv = 3) := by omega
      simp [h1, h2, h3]
    rw [hdiag, mul_zero_k, zero_mul_k]
    by_cases hk4 : kv = 4
    · subst hk4
      simp only [classThreeB2, classThreeEvoAlg, c3Entry, c3Lam, ite_true]
      by_cases hi5 : iv < 5
      · simp [hi5, mul_zero_k, zero_mul_k, add_zero_k]
      · by_cases hi5e : iv = 5
        · subst hi5e; simp [one_mul_k, neg_one_mul_k, add_left_neg_k, mul_zero_k, zero_mul_k, add_zero_k, zero_add_k]
        · by_cases hi7 : iv = 7
          · subst hi7; simp [one_mul_k, neg_one_mul_k, add_left_neg_k, mul_zero_k, zero_mul_k, add_zero_k, zero_add_k]
          · simp [hi5, hi5e, hi7, mul_zero_k, add_zero_k]
    · by_cases hk23 : kv = 2 ∨ kv = 3
      · have hzero_m : ∀ (m : Fin 8), m.val ≠ 4 → classThreeB2 K ⟨kv, hk⟩ m = 0 := by
          intro m hne; simp only [classThreeB2]
          have h1 : ¬ ((kv = 2 ∨ kv = 3) ∧ m.val = 4) := by omega
          have h2 : ¬ (kv = 4 ∧ m.val = 2) := by omega
          have h3 : ¬ (kv = 4 ∧ m.val = 3) := by omega
          simp [h1, h2, h3]
        have hM4 : (classThreeEvoAlg K).M ⟨iv, hi⟩ ⟨4, by omega⟩ = 0 := by
          change c3Entry K iv 4 = 0
          simp only [c3Entry]
          split <;> simp
        rw [hzero_m ⟨0, by omega⟩ (by simp), hzero_m ⟨1, by omega⟩ (by simp),
            hzero_m ⟨2, by omega⟩ (by simp), hzero_m ⟨3, by omega⟩ (by simp),
            hM4,
            hzero_m ⟨5, by omega⟩ (by simp), hzero_m ⟨6, by omega⟩ (by simp),
            hzero_m ⟨7, by omega⟩ (by simp)]
        simp [zero_mul_k, mul_zero_k, add_zero_k]
      · have h0 : ∀ (m : Fin 8), classThreeB2 K ⟨kv, hk⟩ m = 0 := by
          intro m; simp only [classThreeB2]
          have h1 : ¬ ((kv = 2 ∨ kv = 3) ∧ m.val = 4) := by omega
          have h2 : ¬ (kv = 4 ∧ m.val = 2) := by omega
          have h3 : ¬ (kv = 4 ∧ m.val = 3) := by omega
          simp [h1, h2, h3]
        simp [h0, zero_mul_k, add_zero_k]

theorem classThreeB6_isDer : IsDerivation (classThreeEvoAlg K) (classThreeB6 K) := by
  rw [isDer_iff_basis]
  constructor
  · intro i j hij k
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩; rcases k with ⟨kv, hk⟩
    change classThreeB6 K ⟨jv, hj⟩ ⟨iv, hi⟩ * c3Entry K jv kv +
           classThreeB6 K ⟨iv, hi⟩ ⟨jv, hj⟩ * c3Entry K iv kv = 0
    simp only [classThreeB6, c3Entry]
    by_cases hj6 : jv = 6
    · subst hj6
      by_cases hi6 : iv = 6
      · exact False.elim (hij (Fin.ext hi6))
      · simp [hi6, zero_mul_k, mul_zero_k, zero_add_k]
    · by_cases hi6 : iv = 6
      · subst hi6; simp [hj6, zero_mul_k, mul_zero_k, zero_add_k]
      · simp [hj6, hi6, zero_mul_k, zero_add_k]
  · intro i k
    rcases i with ⟨iv, hi⟩; rcases k with ⟨kv, hk⟩
    rw [finSum_8]
    have hdiag : classThreeB6 K ⟨iv, hi⟩ ⟨iv, hi⟩ = 0 := by
      simp only [classThreeB6]
      have h1 : ¬ (iv = 6 ∧ (iv = 0 ∨ iv = 2)) := by omega
      have h2 : ¬ (iv = 6 ∧ iv = 5) := by omega
      simp [h1, h2]
    rw [hdiag, mul_zero_k, zero_mul_k]
    by_cases hk6 : kv = 6
    · subst hk6
      simp only [classThreeB6, classThreeEvoAlg, c3Entry, c3Lam, ite_true]
      by_cases hi5 : iv < 5
      · by_cases h13 : iv = 1 ∨ iv = 3 <;>
          simp [hi5, h13, one_mul_k, neg_one_mul_k, mul_neg_k, neg_neg_k, neg_zero_k,
                add_left_neg_k, add_right_neg_k, mul_zero_k, zero_mul_k, add_zero_k]
      · by_cases hi5e : iv = 5
        · subst hi5e; simp [one_mul_k, neg_one_mul_k, add_left_neg_k, mul_zero_k, zero_mul_k, add_zero_k, zero_add_k]
        · by_cases hi7 : iv = 7
          · subst hi7; simp [one_mul_k, neg_one_mul_k, add_left_neg_k, mul_zero_k, zero_mul_k, add_zero_k, zero_add_k]
          · simp [hi5, hi5e, hi7, mul_zero_k, add_zero_k]
    · have h0 : ∀ (m : Fin 8), classThreeB6 K ⟨kv, hk⟩ m = 0 := by
        intro m; simp [classThreeB6, hk6]
      simp [h0, zero_mul_k, add_zero_k]

/-- Entry `(6, 0)` of `[[B1, B2], B6]` is `1 ≠ 0`, so `Der(classThreeEvoAlg K)` has
    nilpotency class at least `3` over every field `K`. -/
theorem classThreeEvoAlg_not_class_two :
    matBracket (matBracket (classThreeB1 K) (classThreeB2 K)) (classThreeB6 K) ≠ matZero 8 := by
  intro h0
  have h60 := congrFun (congrFun h0 ⟨6, by omega⟩) ⟨0, by omega⟩
  simp only [matBracket, matSub, matMul, matZero, finSum_8,
             classThreeB1, classThreeB2, classThreeB6] at h60
  exact one_ne_zero_k (by simpa [one_mul_k, neg_one_mul_k, mul_one_k, mul_neg_k, neg_neg_k,
             zero_mul_k, mul_zero_k, sub_eq_add_neg, neg_zero_k,
             add_zero_k, zero_add_k] using h60)

/-- Every derivation `D` of `classThreeEvoAlg K` (in char 0) has a rigid 8-parameter form
    whose 4-fold associative products all vanish (`D1 * D2 * D3 * D4 = 0`), proving that
    `Der(classThreeEvoAlg K)` is nilpotent of **exact nilpotency class 3**. -/
theorem classThreeEvoAlg_quad_zero [CharZero K]
    (D1 D2 D3 D4 : Mat K 8)
    (hD1 : IsDerivation (classThreeEvoAlg K) D1)
    (hD2 : IsDerivation (classThreeEvoAlg K) D2)
    (hD3 : IsDerivation (classThreeEvoAlg K) D3)
    (hD4 : IsDerivation (classThreeEvoAlg K) D4) :
    matMul D1 (matMul D2 (matMul D3 D4)) = matZero 8 := by
  have hchar : ∀ D : Mat K 8, IsDerivation (classThreeEvoAlg K) D →
      (∀ i : Fin 8, D i ⟨6, by omega⟩ = 0) ∧
      (∀ i j : Fin 8, i.val ≠ 6 → (i.val ≥ 5 ∨ j.val ≥ 5) → D i j = 0) ∧
      (∀ k : Fin 5, D ⟨k.val, by omega⟩ ⟨0, by omega⟩ + D ⟨k.val, by omega⟩ ⟨1, by omega⟩ = 0) ∧
      (∀ k : Fin 5, D ⟨k.val, by omega⟩ ⟨2, by omega⟩ + D ⟨k.val, by omega⟩ ⟨3, by omega⟩ = 0) ∧
      (D ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 ∧ D ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 ∧
       D ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 ∧ D ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 ∧
       D ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 ∧ D ⟨2, by omega⟩ ⟨3, by omega⟩ = 0 ∧
       D ⟨3, by omega⟩ ⟨2, by omega⟩ = 0 ∧ D ⟨3, by omega⟩ ⟨3, by omega⟩ = 0 ∧
       D ⟨4, by omega⟩ ⟨4, by omega⟩ = 0 ∧
       D ⟨0, by omega⟩ ⟨2, by omega⟩ = D ⟨1, by omega⟩ ⟨2, by omega⟩ ∧
       D ⟨0, by omega⟩ ⟨4, by omega⟩ = D ⟨1, by omega⟩ ⟨4, by omega⟩ ∧
       D ⟨2, by omega⟩ ⟨0, by omega⟩ = D ⟨3, by omega⟩ ⟨0, by omega⟩ ∧
       D ⟨2, by omega⟩ ⟨4, by omega⟩ = D ⟨3, by omega⟩ ⟨4, by omega⟩) := by
    intro D hD
    have hDb := (isDer_iff_basis (classThreeEvoAlg K) D).mp hD
    have hz6 : isZeroRow (classThreeEvoAlg K) ⟨6, by omega⟩ := by
      intro k; change c3Entry K 6 k.val = 0; simp [c3Entry]
    have hnz : ∀ i : Fin 8, i.val ≠ 6 → ¬ isZeroRow (classThreeEvoAlg K) i := by
      intro i hi h0
      have hilt := i.isLt
      by_cases h5 : i.val < 5
      · have h := h0 ⟨0, by omega⟩
        change c3Entry K i.val 0 = 0 at h
        simp only [c3Entry, c3Lam, h5, ite_true, true_or] at h
        by_cases h13 : i.val = 1 ∨ i.val = 3
        · simp only [h13, ite_true] at h
          have := congrArg Neg.neg h; rw [neg_neg_k, neg_zero_k] at this; exact one_ne_zero_k this
        · simp only [h13, ite_false] at h; exact one_ne_zero_k h
      · have h := h0 ⟨5, by omega⟩
        change c3Entry K i.val 5 = 0 at h
        have h57 : i.val = 5 ∨ i.val = 7 := by omega
        cases h57 with
        | inl h5eq => rw [h5eq] at h; simp [c3Entry] at h; exact one_ne_zero_k h
        | inr h7eq => rw [h7eq] at h; simp [c3Entry] at h; exact one_ne_zero_k h
    have hnc_5 : ∀ i : Fin 8, i.val < 5 → ¬ collinear (classThreeEvoAlg K) i ⟨5, by omega⟩ := by
      intro i hi ⟨_, _, c, _, hM⟩
      have h2 := hM ⟨2, by omega⟩
      change c3Entry K 5 2 = c * c3Entry K i.val 2 at h2
      have h52 : c3Entry K 5 2 = 1 := by simp [c3Entry]
      have hi2 : c3Entry K i.val 2 = 0 := by simp [c3Entry, hi]
      rw [h52, hi2, mul_zero_k] at h2
      exact one_ne_zero_k h2
    have hnc_7 : ∀ i : Fin 8, i.val < 5 → ¬ collinear (classThreeEvoAlg K) i ⟨7, by omega⟩ := by
      intro i hi ⟨_, _, c, _, hM⟩
      have h2 := hM ⟨2, by omega⟩
      change c3Entry K 7 2 = c * c3Entry K i.val 2 at h2
      have h72 : c3Entry K 7 2 = 1 := by simp [c3Entry]
      have hi2 : c3Entry K i.val 2 = 0 := by simp [c3Entry, hi]
      rw [h72, hi2, mul_zero_k] at h2
      exact one_ne_zero_k h2
    have hnc_57 : ¬ collinear (classThreeEvoAlg K) ⟨5, by omega⟩ ⟨7, by omega⟩ := by
      intro ⟨_, _, c, _, hM⟩
      have h5 := hM ⟨5, by omega⟩
      have h6 := hM ⟨6, by omega⟩
      change c3Entry K 7 5 = c * c3Entry K 5 5 at h5
      change c3Entry K 7 6 = c * c3Entry K 5 6 at h6
      have e75 : c3Entry K 7 5 = 1 := by simp [c3Entry]
      have e55 : c3Entry K 5 5 = 1 := by simp [c3Entry]
      have e76 : c3Entry K 7 6 = 1 + 1 := by simp [c3Entry]
      have e56 : c3Entry K 5 6 = 1 := by simp [c3Entry]
      rw [e75, e55, mul_one_k] at h5
      rw [e76, e56, mul_one_k, ← h5] at h6
      exact one_ne_zero_k (add_left_cancel_k (h6.trans (add_zero_k 1).symm))
    have hoff : ∀ i j : Fin 8, i.val ≠ 6 → (i.val ≥ 5 ∨ j.val ≥ 5) → i ≠ j → D i j = 0 := by
      intro i j hi6 hij hne
      by_cases hj6 : j.val = 6
      · rw [show j = ⟨6, by omega⟩ from Fin.ext hj6]
        exact der_zero_row_col hD hz6 (hnz i hi6)
      · apply der_non_collinear_zero hD (hnz j hj6) (hnz i hi6)
        intro hcol
        have hilt := i.isLt; have hjlt := j.isLt
        by_cases hi5 : i.val < 5
        · have hj57 : j.val = 5 ∨ j.val = 7 := by omega
          cases hj57 with
          | inl hj5 => rw [show j = ⟨5, by omega⟩ from Fin.ext hj5] at hcol; exact hnc_5 i hi5 (collinear_symm hcol)
          | inr hj7 => rw [show j = ⟨7, by omega⟩ from Fin.ext hj7] at hcol; exact hnc_7 i hi5 (collinear_symm hcol)
        · by_cases hj5 : j.val < 5
          · have hi57 : i.val = 5 ∨ i.val = 7 := by omega
            cases hi57 with
            | inl hi5eq => rw [show i = ⟨5, by omega⟩ from Fin.ext hi5eq] at hcol; exact hnc_5 j hj5 hcol
            | inr hi7eq => rw [show i = ⟨7, by omega⟩ from Fin.ext hi7eq] at hcol; exact hnc_7 j hj5 hcol
          · have hcases : (i.val = 5 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 5) := by
              have hneq : i.val ≠ j.val := fun h => hne (Fin.ext h)
              omega
            cases hcases with
            | inl h =>
              rw [show i = ⟨5, by omega⟩ from Fin.ext h.1, show j = ⟨7, by omega⟩ from Fin.ext h.2] at hcol
              exact hnc_57 (collinear_symm hcol)
            | inr h =>
              rw [show i = ⟨7, by omega⟩ from Fin.ext h.1, show j = ⟨5, by omega⟩ from Fin.ext h.2] at hcol
              exact hnc_57 hcol
    have hD55 : D ⟨5, by omega⟩ ⟨5, by omega⟩ = 0 := by
      have h := hDb.2 ⟨5, by omega⟩ ⟨5, by omega⟩
      rw [finSum_8] at h
      have z2 := hoff ⟨5, by omega⟩ ⟨2, by omega⟩ (by simp) (Or.inl (by simp)) (by decide)
      have z3 := hoff ⟨5, by omega⟩ ⟨3, by omega⟩ (by simp) (Or.inl (by simp)) (by decide)
      have z6 := hoff ⟨5, by omega⟩ ⟨6, by omega⟩ (by simp) (Or.inl (by simp)) (by decide)
      dsimp only [classThreeEvoAlg] at h
      rw [z2, z3, z6] at h
      simp [c3Entry, mul_zero_k, mul_one_k, add_zero_k, zero_add_k] at h
      rw [right_distrib_k, one_mul_k] at h
      exact (add_left_cancel_k ((add_zero_k _).trans h)).symm
    have hD77 : D ⟨7, by omega⟩ ⟨7, by omega⟩ = 0 := by
      have h := hDb.2 ⟨7, by omega⟩ ⟨5, by omega⟩
      rw [finSum_8] at h
      have z2 := hoff ⟨5, by omega⟩ ⟨2, by omega⟩ (by simp) (Or.inl (by simp)) (by decide)
      have z3 := hoff ⟨5, by omega⟩ ⟨3, by omega⟩ (by simp) (Or.inl (by simp)) (by decide)
      have z6 := hoff ⟨5, by omega⟩ ⟨6, by omega⟩ (by simp) (Or.inl (by simp)) (by decide)
      dsimp only [classThreeEvoAlg] at h
      rw [z2, z3, z6, hD55] at h
      simp [c3Entry, mul_zero_k, zero_mul_k, mul_one_k, add_zero_k] at h
      cases mul_eq_zero_iff.mp h.symm with
      | inl h2 => exact False.elim (two_ne_zero h2)
      | inr h7 => exact h7
    have hD00 : D ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
      have h := hDb.2 ⟨0, by omega⟩ ⟨5, by omega⟩
      rw [finSum_8] at h
      have z0 := hoff ⟨5, by omega⟩ ⟨0, by omega⟩ (by simp) (Or.inl (by simp)) (by decide)
      have z1 := hoff ⟨5, by omega⟩ ⟨1, by omega⟩ (by simp) (Or.inl (by simp)) (by decide)
      dsimp only [classThreeEvoAlg] at h
      rw [z0, z1, hD55] at h
      simp [c3Entry, c3Lam, mul_zero_k, mul_one_k, add_zero_k] at h
      cases mul_eq_zero_iff.mp h.symm with
      | inl h2 => exact False.elim (two_ne_zero h2)
      | inr h0 => exact h0
    have hD66 : D ⟨6, by omega⟩ ⟨6, by omega⟩ = 0 := by
      have h5 := hDb.2 ⟨5, by omega⟩ ⟨6, by omega⟩
      have h7 := hDb.2 ⟨7, by omega⟩ ⟨6, by omega⟩
      rw [finSum_8] at h5 h7
      dsimp only [classThreeEvoAlg] at h5 h7
      rw [hD55] at h5; rw [hD77] at h7
      simp [c3Entry, mul_zero_k, zero_mul_k, mul_one_k, add_zero_k, zero_add_k] at h5 h7
      have h5' : (((D ⟨6, by omega⟩ ⟨2, by omega⟩ + D ⟨6, by omega⟩ ⟨3, by omega⟩) +
                   D ⟨6, by omega⟩ ⟨5, by omega⟩) + D ⟨6, by omega⟩ ⟨6, by omega⟩) = 0 := h5
      have h7' : (((D ⟨6, by omega⟩ ⟨2, by omega⟩ + D ⟨6, by omega⟩ ⟨3, by omega⟩) +
                   D ⟨6, by omega⟩ ⟨5, by omega⟩) + D ⟨6, by omega⟩ ⟨6, by omega⟩ * (1 + 1)) = 0 := h7
      rw [left_distrib_k, mul_one_k, ← add_assoc_k, h5', zero_add_k] at h7'
      exact h7'
    have hcol0 : ∀ i : Fin 5, collinear (classThreeEvoAlg K) ⟨0, by omega⟩ ⟨i.val, by omega⟩ := by
      intro i
      have hi := i.isLt
      refine ⟨hnz ⟨0, by omega⟩ (by simp), hnz ⟨i.val, by omega⟩ (by show i.val ≠ 6; omega), c3Lam K i.val, ?_, ?_⟩
      · simp only [c3Lam]
        by_cases h13 : i.val = 1 ∨ i.val = 3
        · simp only [h13, ite_true]; intro h0
          have := congrArg Neg.neg h0; rw [neg_neg_k, neg_zero_k] at this; exact one_ne_zero_k this
        · simp only [h13, ite_false]; exact one_ne_zero_k
      · intro k
        rcases k with ⟨kv, hkv⟩
        change c3Entry K i.val kv = c3Lam K i.val * c3Entry K 0 kv
        by_cases hk : kv = 0 ∨ kv = 1 ∨ kv = 5
        · simp [c3Entry, c3Lam, hi, hk, mul_one_k]
        · simp [c3Entry, hi, hk, mul_zero_k]
    have hdiag04 : ∀ i : Fin 5, D ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ = 0 := by
      intro i; rw [← der_collinear_diag_eq hD (hcol0 i), hD00]
    have hsum01 : ∀ k : Fin 5, D ⟨k.val, by omega⟩ ⟨0, by omega⟩ + D ⟨k.val, by omega⟩ ⟨1, by omega⟩ = 0 := by
      intro k
      have hk := k.isLt
      have h := hDb.2 ⟨0, by omega⟩ ⟨k.val, by omega⟩
      rw [finSum_8] at h
      have z5 := hoff ⟨k.val, by omega⟩ ⟨5, by omega⟩ (by show k.val ≠ 6; omega) (Or.inr (by simp)) (fun heq => by have : k.val = 5 := congrArg Fin.val heq; omega)
      dsimp only [classThreeEvoAlg] at h
      rw [z5, hD00] at h
      simp [c3Entry, c3Lam, mul_zero_k, zero_mul_k, mul_one_k, add_zero_k] at h
      exact h
    have hsum23 : ∀ k : Fin 5, D ⟨k.val, by omega⟩ ⟨2, by omega⟩ + D ⟨k.val, by omega⟩ ⟨3, by omega⟩ = 0 := by
      intro k
      have hk := k.isLt
      have h := hDb.2 ⟨5, by omega⟩ ⟨k.val, by omega⟩
      rw [finSum_8] at h
      have z5 := hoff ⟨k.val, by omega⟩ ⟨5, by omega⟩ (by show k.val ≠ 6; omega) (Or.inr (by simp)) (fun heq => by have : k.val = 5 := congrArg Fin.val heq; omega)
      have z6 := hoff ⟨k.val, by omega⟩ ⟨6, by omega⟩ (by show k.val ≠ 6; omega) (Or.inr (by simp)) (fun heq => by have : k.val = 6 := congrArg Fin.val heq; omega)
      dsimp only [classThreeEvoAlg] at h
      rw [z5, z6, hD55] at h
      simp [c3Entry, mul_zero_k, zero_mul_k, mul_one_k, add_zero_k, zero_add_k] at h
      exact h
    have hsk : ∀ (i j : Fin 5), i ≠ j →
        c3Lam K i.val * D ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ +
        c3Lam K j.val * D ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ = 0 := by
      intro i j hij
      have h := hDb.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (fun heq => hij (Fin.ext (congrArg (fun x : Fin 8 => x.val) heq))) ⟨0, by omega⟩
      simp only [classThreeEvoAlg, c3Entry, i.isLt, j.isLt, ite_true, true_or] at h
      rw [mul_comm_k (D ⟨j.val, by omega⟩ ⟨i.val, by omega⟩), mul_comm_k (D ⟨i.val, by omega⟩ ⟨j.val, by omega⟩), add_comm_k] at h
      exact h
    refine ⟨?_, ?_, hsum01, hsum23, ?_⟩
    · intro i
      by_cases hi : i.val = 6
      · rw [show i = ⟨6, by omega⟩ from Fin.ext hi]; exact hD66
      · exact der_zero_row_col hD hz6 (hnz i hi)
    · intro i j hi6 hij
      by_cases heq : i = j
      · subst heq
        have h57 : i.val = 5 ∨ i.val = 7 := by have := i.isLt; omega
        cases h57 with
        | inl h5 => rw [show i = ⟨5, by omega⟩ from Fin.ext h5]; exact hD55
        | inr h7 => rw [show i = ⟨7, by omega⟩ from Fin.ext h7]; exact hD77
      · exact hoff i j hi6 hij heq
    · have d00 := hdiag04 ⟨0, by omega⟩
      have d11 := hdiag04 ⟨1, by omega⟩
      have d22 := hdiag04 ⟨2, by omega⟩
      have d33 := hdiag04 ⟨3, by omega⟩
      have d44 := hdiag04 ⟨4, by omega⟩
      have d01 : D ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
        have h := hsum01 ⟨0, by omega⟩; rw [d00, zero_add_k] at h; exact h
      have d10 : D ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := by
        have h := hsum01 ⟨1, by omega⟩; rw [d11, add_zero_k] at h; exact h
      have d23 : D ⟨2, by omega⟩ ⟨3, by omega⟩ = 0 := by
        have h := hsum23 ⟨2, by omega⟩; rw [d22, zero_add_k] at h; exact h
      have d32 : D ⟨3, by omega⟩ ⟨2, by omega⟩ = 0 := by
        have h := hsum23 ⟨3, by omega⟩; rw [d33, add_zero_k] at h; exact h
      have d02_12 : D ⟨0, by omega⟩ ⟨2, by omega⟩ = D ⟨1, by omega⟩ ⟨2, by omega⟩ := by
        have h1 := hsk ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
        have h2 := hsk ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide)
        have h3 := hsum01 ⟨2, by omega⟩
        simp [c3Lam, one_mul_k, neg_one_mul_k] at h1 h2
        have e1 : D ⟨0, by omega⟩ ⟨2, by omega⟩ = -(D ⟨2, by omega⟩ ⟨0, by omega⟩) := eq_neg_of_add_eq_zero h1
        have e2 : D ⟨2, by omega⟩ ⟨1, by omega⟩ = -(D ⟨2, by omega⟩ ⟨0, by omega⟩) := by
          rw [add_comm_k] at h3; exact eq_neg_of_add_eq_zero h3
        have e3 : -(D ⟨1, by omega⟩ ⟨2, by omega⟩) = -(D ⟨2, by omega⟩ ⟨1, by omega⟩) := eq_neg_of_add_eq_zero h2
        have e4 : D ⟨1, by omega⟩ ⟨2, by omega⟩ = D ⟨2, by omega⟩ ⟨1, by omega⟩ := by
          have := congrArg Neg.neg e3; rw [neg_neg_k, neg_neg_k] at this; exact this
        rw [e1, e4, e2]
      have d04_14 : D ⟨0, by omega⟩ ⟨4, by omega⟩ = D ⟨1, by omega⟩ ⟨4, by omega⟩ := by
        have h1 := hsk ⟨0, by omega⟩ ⟨4, by omega⟩ (by decide)
        have h2 := hsk ⟨1, by omega⟩ ⟨4, by omega⟩ (by decide)
        have h3 := hsum01 ⟨4, by omega⟩
        simp [c3Lam, one_mul_k, neg_one_mul_k] at h1 h2
        have e1 : D ⟨0, by omega⟩ ⟨4, by omega⟩ = -(D ⟨4, by omega⟩ ⟨0, by omega⟩) := eq_neg_of_add_eq_zero h1
        have e2 : D ⟨4, by omega⟩ ⟨1, by omega⟩ = -(D ⟨4, by omega⟩ ⟨0, by omega⟩) := by
          rw [add_comm_k] at h3; exact eq_neg_of_add_eq_zero h3
        have e3 : -(D ⟨1, by omega⟩ ⟨4, by omega⟩) = -(D ⟨4, by omega⟩ ⟨1, by omega⟩) := eq_neg_of_add_eq_zero h2
        have e4 : D ⟨1, by omega⟩ ⟨4, by omega⟩ = D ⟨4, by omega⟩ ⟨1, by omega⟩ := by
          have := congrArg Neg.neg e3; rw [neg_neg_k, neg_neg_k] at this; exact this
        rw [e1, e4, e2]
      have d20_30 : D ⟨2, by omega⟩ ⟨0, by omega⟩ = D ⟨3, by omega⟩ ⟨0, by omega⟩ := by
        have h1 := hsk ⟨2, by omega⟩ ⟨0, by omega⟩ (by decide)
        have h2 := hsk ⟨3, by omega⟩ ⟨0, by omega⟩ (by decide)
        have h3 := hsum23 ⟨0, by omega⟩
        simp [c3Lam, one_mul_k, neg_one_mul_k] at h1 h2
        have e1 : D ⟨2, by omega⟩ ⟨0, by omega⟩ = -(D ⟨0, by omega⟩ ⟨2, by omega⟩) := eq_neg_of_add_eq_zero h1
        have e2 : D ⟨0, by omega⟩ ⟨3, by omega⟩ = -(D ⟨0, by omega⟩ ⟨2, by omega⟩) := by
          rw [add_comm_k] at h3; exact eq_neg_of_add_eq_zero h3
        have e3 : -(D ⟨3, by omega⟩ ⟨0, by omega⟩) = -(D ⟨0, by omega⟩ ⟨3, by omega⟩) := eq_neg_of_add_eq_zero h2
        have e4 : D ⟨3, by omega⟩ ⟨0, by omega⟩ = D ⟨0, by omega⟩ ⟨3, by omega⟩ := by
          have := congrArg Neg.neg e3; rw [neg_neg_k, neg_neg_k] at this; exact this
        rw [e1, e4, e2]
      have d24_34 : D ⟨2, by omega⟩ ⟨4, by omega⟩ = D ⟨3, by omega⟩ ⟨4, by omega⟩ := by
        have h1 := hsk ⟨2, by omega⟩ ⟨4, by omega⟩ (by decide)
        have h2 := hsk ⟨3, by omega⟩ ⟨4, by omega⟩ (by decide)
        have h3 := hsum23 ⟨4, by omega⟩
        simp [c3Lam, one_mul_k, neg_one_mul_k] at h1 h2
        have e1 : D ⟨2, by omega⟩ ⟨4, by omega⟩ = -(D ⟨4, by omega⟩ ⟨2, by omega⟩) := eq_neg_of_add_eq_zero h1
        have e2 : D ⟨4, by omega⟩ ⟨3, by omega⟩ = -(D ⟨4, by omega⟩ ⟨2, by omega⟩) := by
          rw [add_comm_k] at h3; exact eq_neg_of_add_eq_zero h3
        have e3 : -(D ⟨3, by omega⟩ ⟨4, by omega⟩) = -(D ⟨4, by omega⟩ ⟨3, by omega⟩) := eq_neg_of_add_eq_zero h2
        have e4 : D ⟨3, by omega⟩ ⟨4, by omega⟩ = D ⟨4, by omega⟩ ⟨3, by omega⟩ := by
          have := congrArg Neg.neg e3; rw [neg_neg_k, neg_neg_k] at this; exact this
        rw [e1, e4, e2]
      exact ⟨d00, d01, d10, d11, d22, d23, d32, d33, d44, d02_12, d04_14, d20_30, d24_34⟩
  have c1 := hchar D1 hD1
  have hrow_eq : ∀ (D : Mat K 8) (hD : IsDerivation (classThreeEvoAlg K) D) (j : Fin 8),
      D ⟨0, by omega⟩ j = D ⟨1, by omega⟩ j ∧ D ⟨2, by omega⟩ j = D ⟨3, by omega⟩ j := by
    intro D hD j
    have c := hchar D hD
    rcases c with ⟨_, hoff, h01, h23, d00, d01, d10, d11, d22, d23, d32, d33, _, d02, d04, d20, d24⟩
    rcases j with ⟨jv, jlt⟩
    match jv with
    | 0 => exact ⟨d00.trans d10.symm, d20⟩
    | 1 => exact ⟨d01.trans d11.symm, by
        have h2 := h01 ⟨2, by omega⟩
        have h3 := h01 ⟨3, by omega⟩
        rw [d20] at h2
        have e2 : D ⟨2, by omega⟩ ⟨1, by omega⟩ = -(D ⟨3, by omega⟩ ⟨0, by omega⟩) := by
          rw [add_comm_k] at h2; exact eq_neg_of_add_eq_zero h2
        have e3 : D ⟨3, by omega⟩ ⟨1, by omega⟩ = -(D ⟨3, by omega⟩ ⟨0, by omega⟩) := by
          rw [add_comm_k] at h3; exact eq_neg_of_add_eq_zero h3
        rw [e2, e3]⟩
    | 2 => exact ⟨d02, d22.trans d32.symm⟩
    | 3 => exact ⟨by
        have h0 := h23 ⟨0, by omega⟩
        have h1 := h23 ⟨1, by omega⟩
        rw [d02] at h0
        have e0 : D ⟨0, by omega⟩ ⟨3, by omega⟩ = -(D ⟨1, by omega⟩ ⟨2, by omega⟩) := by
          rw [add_comm_k] at h0; exact eq_neg_of_add_eq_zero h0
        have e1 : D ⟨1, by omega⟩ ⟨3, by omega⟩ = -(D ⟨1, by omega⟩ ⟨2, by omega⟩) := by
          rw [add_comm_k] at h1; exact eq_neg_of_add_eq_zero h1
        rw [e0, e1], d23.trans d33.symm⟩
    | 4 => exact ⟨d04, d24⟩
    | 5 =>
      exact ⟨(hoff ⟨0, by omega⟩ ⟨5, by omega⟩ (by simp) (Or.inr (by simp))).trans
               (hoff ⟨1, by omega⟩ ⟨5, by omega⟩ (by simp) (Or.inr (by simp))).symm,
             (hoff ⟨2, by omega⟩ ⟨5, by omega⟩ (by simp) (Or.inr (by simp))).trans
               (hoff ⟨3, by omega⟩ ⟨5, by omega⟩ (by simp) (Or.inr (by simp))).symm⟩
    | 6 =>
      exact ⟨(hoff ⟨0, by omega⟩ ⟨6, by omega⟩ (by simp) (Or.inr (by simp))).trans
               (hoff ⟨1, by omega⟩ ⟨6, by omega⟩ (by simp) (Or.inr (by simp))).symm,
             (hoff ⟨2, by omega⟩ ⟨6, by omega⟩ (by simp) (Or.inr (by simp))).trans
               (hoff ⟨3, by omega⟩ ⟨6, by omega⟩ (by simp) (Or.inr (by simp))).symm⟩
    | 7 =>
      exact ⟨(hoff ⟨0, by omega⟩ ⟨7, by omega⟩ (by simp) (Or.inr (by simp))).trans
               (hoff ⟨1, by omega⟩ ⟨7, by omega⟩ (by simp) (Or.inr (by simp))).symm,
             (hoff ⟨2, by omega⟩ ⟨7, by omega⟩ (by simp) (Or.inr (by simp))).trans
               (hoff ⟨3, by omega⟩ ⟨7, by omega⟩ (by simp) (Or.inr (by simp))).symm⟩
  have hstep1 : ∀ (D : Mat K 8) (hD : IsDerivation (classThreeEvoAlg K) D) (v : Vec K 8),
      v ⟨0, by omega⟩ = v ⟨1, by omega⟩ → v ⟨2, by omega⟩ = v ⟨3, by omega⟩ →
      matVecMul D v ⟨4, by omega⟩ = 0 ∧
      matVecMul D v ⟨0, by omega⟩ = matVecMul D v ⟨1, by omega⟩ ∧
      matVecMul D v ⟨2, by omega⟩ = matVecMul D v ⟨3, by omega⟩ := by
    intro D hD v hv01 hv23
    have c := hchar D hD
    rcases c with ⟨hcol6, hoff, h01, h23, _, _, _, _, _, _, _, _, d44, _, _, _, _⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [matVecMul, finSum_8]
      have h45 := hoff ⟨4, by omega⟩ ⟨5, by omega⟩ (by simp) (Or.inr (by simp))
      have h46 := hcol6 ⟨4, by omega⟩
      have h47 := hoff ⟨4, by omega⟩ ⟨7, by omega⟩ (by simp) (Or.inr (by simp))
      simp only [d44, h45, h46, h47, zero_mul_k, add_zero_k, hv01, hv23]
      rw [← right_distrib_k, h01 ⟨4, by omega⟩, zero_mul_k, zero_add_k,
          ← right_distrib_k, h23 ⟨4, by omega⟩, zero_mul_k]
    · simp only [matVecMul]; apply finSum_congr; intro j; rw [(hrow_eq D hD j).1]
    · simp only [matVecMul]; apply finSum_congr; intro j; rw [(hrow_eq D hD j).2]
  have hstep2 : ∀ (D : Mat K 8) (hD : IsDerivation (classThreeEvoAlg K) D) (v : Vec K 8),
      v ⟨0, by omega⟩ = v ⟨1, by omega⟩ → v ⟨2, by omega⟩ = v ⟨3, by omega⟩ → v ⟨4, by omega⟩ = 0 →
      ∀ k : Fin 8, k.val ≠ 6 → matVecMul D v k = 0 := by
    intro D hD v hv01 hv23 hv4 k hk6
    have c := hchar D hD
    rcases c with ⟨hcol6, hoff, h01, h23, _⟩
    by_cases hk5 : k.val ≥ 5
    · simp only [matVecMul]; apply finSum_eq_zero_of_all_zero; intro j
      rw [hoff k j hk6 (Or.inl hk5), zero_mul_k]
    · simp only [matVecMul, finSum_8]
      have hk_lt : k.val < 5 := by omega
      have h5 := hoff k ⟨5, by omega⟩ hk6 (Or.inr (by simp))
      have h6 := hcol6 k
      have h7 := hoff k ⟨7, by omega⟩ hk6 (Or.inr (by simp))
      simp only [hv4, h5, h6, h7, mul_zero_k, zero_mul_k, add_zero_k, hv01, hv23]
      have hk01 : D k ⟨0, by omega⟩ + D k ⟨1, by omega⟩ = 0 := h01 ⟨k.val, hk_lt⟩
      have hk23 : D k ⟨2, by omega⟩ + D k ⟨3, by omega⟩ = 0 := h23 ⟨k.val, hk_lt⟩
      rw [← right_distrib_k, hk01, zero_mul_k, zero_add_k, ← right_distrib_k, hk23, zero_mul_k]
  funext i j
  let v1 := matVecMul D4 (stdBasis j)
  let v2 := matVecMul D3 v1
  let v3 := matVecMul D2 v2
  have hv1_eq : v1 ⟨0, by omega⟩ = v1 ⟨1, by omega⟩ ∧ v1 ⟨2, by omega⟩ = v1 ⟨3, by omega⟩ := by
    simp only [v1, matVecMul_stdBasis]; exact hrow_eq D4 hD4 j
  have hv2_prop := hstep1 D3 hD3 v1 hv1_eq.1 hv1_eq.2
  have hv3_zero : ∀ k : Fin 8, k.val ≠ 6 → v3 k = 0 :=
    hstep2 D2 hD2 v2 hv2_prop.2.1 hv2_prop.2.2 hv2_prop.1
  have hfinal : matVecMul D1 v3 i = 0 := by
    simp only [matVecMul]
    apply finSum_eq_zero_of_all_zero; intro k
    by_cases hk : k.val = 6
    · rw [show k = ⟨6, by omega⟩ from Fin.ext hk, c1.1 i, zero_mul_k]
    · rw [hv3_zero k hk, mul_zero_k]
  have hmatch : matMul D1 (matMul D2 (matMul D3 D4)) i j = matVecMul D1 v3 i := by
    calc matMul D1 (matMul D2 (matMul D3 D4)) i j
        = matVecMul (matMul D1 (matMul D2 (matMul D3 D4))) (stdBasis j) i := by
            rw [matVecMul_stdBasis]
      _ = matVecMul D1 (matVecMul D2 (matVecMul D3 (matVecMul D4 (stdBasis j)))) i := by
            rw [matVecMul_mul, matVecMul_mul, matVecMul_mul]
      _ = matVecMul D1 v3 i := rfl
  rw [hmatch, hfinal]
  rfl

/-- **Theorem 2 (Sharpness of the Bound ≤ 3)**:
    Over every field `K` of characteristic `0`, `classThreeEvoAlg K` is an 8-dimensional
    evolution algebra whose derivation algebra `Der(classThreeEvoAlg K)` is nilpotent of
    **exact nilpotency class 3**: every 4-fold iterated commutator vanishes, while there
    exist derivations `B1, B2, B6` with `[[B1, B2], B6] ≠ 0`. -/
theorem classThreeEvoAlg_exact_class_three [CharZero K] :
    (∀ D1 D2 D3 D4 : Mat K 8,
      IsDerivation (classThreeEvoAlg K) D1 → IsDerivation (classThreeEvoAlg K) D2 →
      IsDerivation (classThreeEvoAlg K) D3 → IsDerivation (classThreeEvoAlg K) D4 →
      matBracket (matBracket (matBracket D1 D2) D3) D4 = matZero 8) ∧
    (∃ D1 D2 D3 : Mat K 8,
      IsDerivation (classThreeEvoAlg K) D1 ∧ IsDerivation (classThreeEvoAlg K) D2 ∧
      IsDerivation (classThreeEvoAlg K) D3 ∧
      matBracket (matBracket D1 D2) D3 ≠ matZero 8) := by
  constructor
  · intro D1 D2 D3 D4 h1 h2 h3 h4
    simp only [matBracket, matMul_sub_left, matMul_sub_right, matMul_assoc]
    rw [classThreeEvoAlg_quad_zero D1 D2 D3 D4 h1 h2 h3 h4,
        classThreeEvoAlg_quad_zero D2 D1 D3 D4 h2 h1 h3 h4,
        classThreeEvoAlg_quad_zero D3 D1 D2 D4 h3 h1 h2 h4,
        classThreeEvoAlg_quad_zero D3 D2 D1 D4 h3 h2 h1 h4,
        classThreeEvoAlg_quad_zero D4 D1 D2 D3 h4 h1 h2 h3,
        classThreeEvoAlg_quad_zero D4 D2 D1 D3 h4 h2 h1 h3,
        classThreeEvoAlg_quad_zero D4 D3 D1 D2 h4 h3 h1 h2,
        classThreeEvoAlg_quad_zero D4 D3 D2 D1 h4 h3 h2 h1]
    simp only [matSub_self]
  · exact ⟨classThreeB1 K, classThreeB2 K, classThreeB6 K,
           classThreeB1_isDer, classThreeB2_isDer, classThreeB6_isDer,
           classThreeEvoAlg_not_class_two⟩

end Sharpness

#print axioms der_nilpotent_class_le_three
#print axioms filiform5_not_realizable
#print axioms classThreeEvoAlg_exact_class_three

end EvolutionDerivationObstruction




/-
  EvolutionRotaBaxter.lean
  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports) formalization
  resolving Question 39 Part 1 (q:rb) of:
    I. Kaygorodov, C. Martin Gonzalez, and A. Viruel,
    "Evolution algebras: a survey of results and a list of open problems",
    arXiv:2610.22248 (October 2026).

  Main results formalized from first principles:
  1. Exact spectral characterization of rank-1 weight-0 Rota-Baxter operators on
     any n-dimensional perfect evolution algebra over any field of char != 2.
  2. Complete classification of Rota-Baxter operators of arbitrary weight lambda
     on the entire 1-parameter family of 2D symmetric K_2^o perfect (absolutely
     simple) evolution algebras A(a, b).
  3. Complete negative resolution of graphical classification for ALL weights
     lambda in K: explicit pair A_1 = A(3, 1), A_2 = A(3, -2) with identical
     complete directed graph K_2^o, where:
       - at lambda = 0: RB_0(A_1) is a 1-dimensional affine line, RB_0(A_2) = {0};
       - at lambda != 0: |RB_lambda(A_1)| = 2, while |RB_lambda(A_2)| = 8.
  4. All-dimension lifting (n >= 2): n-dimensional perfect evolution algebras
     A_1^(n), A_2^(n) with identical graphs where RB_0(A_1^(n)) contains a 1D
     line while RB_0(A_2^(n)) = {0}.
  5. Sharp weight-0 rigidity for all permutation-graph perfect evolution algebras
     whenever 2^L != 1 on every cycle, plus the exact char 3 2-cycle witness.
-/

namespace EvolutionRotaBaxter

/-! ## Section 1: Minimal Self-Contained Field Interface -/

class Field (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  neg_add_cancel : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

section FieldInstances

variable {K : Type} [Field K]

instance : Add K := ⟨Field.add⟩
instance : Neg K := ⟨Field.neg⟩
instance : Mul K := ⟨Field.mul⟩
instance : Sub K := ⟨fun a b => Field.add a (Field.neg b)⟩

def ofNat (n : Nat) : K :=
  match n with
  | 0 => Field.zero
  | n + 1 => Field.add (ofNat n) Field.one

instance (n : Nat) : OfNat K n := ⟨ofNat n⟩

def div (a b : K) : K := a * Field.inv b

def pow (a : K) : Nat → K
  | 0 => 1
  | n + 1 => pow a n * a

end FieldInstances

section FieldLemmas

variable {K : Type} [Field K]

theorem zero_def : (0 : K) = Field.zero := rfl
theorem one_def : (1 : K) = Field.one := Field.zero_add Field.one
theorem add_assoc (a b c : K) : (a + b) + c = a + (b + c) := Field.add_assoc a b c
theorem add_comm (a b : K) : a + b = b + a := Field.add_comm a b
theorem zero_add (a : K) : (0 : K) + a = a := Field.zero_add a
theorem neg_add_cancel (a : K) : (-a) + a = (0 : K) := Field.neg_add_cancel a
theorem mul_assoc (a b c : K) : (a * b) * c = a * (b * c) := Field.mul_assoc a b c
theorem mul_comm (a b : K) : a * b = b * a := Field.mul_comm a b
theorem one_mul (a : K) : (1 : K) * a = a := by
  change Field.mul (Field.add Field.zero Field.one) a = a
  rw [Field.zero_add]; exact Field.one_mul a
theorem left_distrib (a b c : K) : a * (b + c) = a * b + a * c := Field.left_distrib a b c
theorem zero_ne_one : (0 : K) ≠ (1 : K) := by
  intro h; apply Field.zero_ne_one (K := K); rw [← zero_def, ← one_def]; exact h
theorem mul_inv_cancel {a : K} (ha : a ≠ 0) : a * Field.inv a = 1 := by
  rw [one_def]; exact Field.mul_inv_cancel a ha
theorem sub_def (a b : K) : a - b = a + (-b) := rfl

theorem add_zero (a : K) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : K) : a + (-a) = 0 := by
  rw [add_comm, neg_add_cancel]

theorem mul_one (a : K) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (Field.add (-a)) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel,
      zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  have h1 : a + (-a) = a + b := by rw [add_neg_cancel, h]
  exact add_left_cancel h1

theorem neg_zero : -(0 : K) = 0 :=
  neg_eq_of_add_eq_zero (zero_add 0)

theorem neg_neg (a : K) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a),
      add_assoc (-a) b (-b), add_neg_cancel, add_zero, add_neg_cancel]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_one_mul (a : K) : (-1) * a = -a := by
  rw [neg_mul, one_mul]

theorem sub_self (a : K) : a - a = 0 := add_neg_cancel a

theorem sub_zero (a : K) : a - 0 = a := by
  rw [sub_def]; rw [neg_zero, add_zero]

theorem zero_sub (a : K) : 0 - a = -a := by
  rw [sub_def]; rw [zero_add]

theorem eq_of_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by
  have h1 : a + (-b) + b = 0 + b := congrArg (fun x => x + b) h
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

theorem sub_eq_zero_of_eq {a b : K} (h : a = b) : a - b = 0 := by
  rw [h, sub_self]

theorem inv_mul_cancel {a : K} (ha : a ≠ 0) : Field.inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem mul_left_cancel {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : Field.inv a * (a * b) = Field.inv a * (a * c) :=
    congrArg (Field.mul (Field.inv a)) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel ha,
      one_mul, one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : K} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact mul_left_cancel hc h

theorem mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : a * b = a * 0 := by rw [h, mul_zero]
    exact mul_left_cancel ha h1

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem eq_zero_of_mul_self_eq_zero {a : K} (h : a * a = 0) : a = 0 := by
  rcases mul_eq_zero h with h1 | h1 <;> exact h1

theorem neg_eq_zero_iff {a : K} : -a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 : -(-a) = -(0 : K) := congrArg (fun x => -x) h
    rw [neg_neg, neg_zero] at h1
    exact h1
  · intro h; rw [h, neg_zero]

theorem neg_ne_zero {a : K} (ha : a ≠ 0) : -a ≠ 0 := by
  intro h; exact ha (neg_eq_zero_iff.mp h)

theorem mul_div_cancel {a b : K} (hb : b ≠ 0) : div a b * b = a := by
  unfold div
  rw [mul_assoc, inv_mul_cancel hb, mul_one]

theorem div_mul_cancel {a b : K} (hb : b ≠ 0) : b * div a b = a := by
  rw [mul_comm, mul_div_cancel hb]

theorem ofNat_zero : ofNat (K := K) 0 = 0 := rfl
theorem ofNat_one : ofNat (K := K) 1 = 1 := rfl
theorem ofNat_succ (n : Nat) : ofNat (K := K) (n + 1) = ofNat n + 1 := by
  change Field.add (ofNat n) Field.one = ofNat n + (1 : K)
  rw [one_def]; rfl
theorem ofNat_two : ofNat (K := K) 2 = 1 + 1 := ofNat_succ 1
theorem ofNat_three : ofNat (K := K) 3 = (1 + 1) + 1 := by
  rw [ofNat_succ 2, ofNat_two]

theorem two_mul (a : K) : (2 : K) * a = a + a := by
  change ofNat 2 * a = a + a
  rw [ofNat_two, right_distrib, one_mul]

theorem mul_two (a : K) : a * (2 : K) = a + a := by
  rw [mul_comm, two_mul]

theorem eq_or_eq_neg_of_sq_eq {a b : K} (h : a * a = b * b) : a = b ∨ a = -b := by
  have h1 : (a - b) * (a + b) = 0 := by
    rw [sub_def]
    rw [right_distrib, left_distrib, left_distrib,
        neg_mul, mul_comm b a, h, add_assoc,
        ← add_assoc (a * b) (-(a * b)), add_neg_cancel, zero_add,
        neg_mul, add_neg_cancel]
  rcases mul_eq_zero h1 with h2 | h2
  · exact Or.inl (eq_of_sub_eq_zero h2)
  · right
    have h3 : a = -b := by
      have h4 := neg_eq_of_add_eq_zero (K := K) (by rw [add_comm]; exact h2)
      exact h4.symm
    exact h3

end FieldLemmas

/-! ## Section 2: Finite Sums over `Fin n` -/

section FinSum

variable {K : Type} [Field K]

def finSum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih, add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp only [finSum]; rw [add_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (finSum n (fun i => g i.castSucc)),
        add_assoc]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp only [finSum]; rw [mul_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), ← left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp only [finSum]; rw [zero_mul]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), ← right_distrib]

theorem finSum_swap {n m : Nat} (f : Fin n → Fin m → K) :
    finSum n (fun i => finSum m (fun j => f i j)) =
    finSum m (fun j => finSum n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero m
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_eq_single {n : Nat} (k : Fin n) (f : Fin n → K)
    (h : ∀ i : Fin n, i ≠ k → f i = 0) :
    finSum n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last n
    · subst hk
      have hz : finSum n (fun i => f i.castSucc) = 0 := by
        rw [finSum_congr (fun i => h i.castSucc (fun heq => Nat.ne_of_lt i.isLt (congrArg Fin.val heq)))]
        exact finSum_zero n
      rw [hz, zero_add]
    · have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun heq => by
        apply hk; exact Fin.ext heq)
      let k' : Fin n := ⟨k.val, hlt⟩
      have hk' : k'.castSucc = k := Fin.ext rfl
      have hlast : f (Fin.last n) = 0 := h (Fin.last n) (Ne.symm hk)
      rw [hlast, add_zero]
      rw [ih k' (fun i => f i.castSucc) (fun i hi => by
        apply h i.castSucc
        intro heq
        apply hi
        exact Fin.ext (by
          have := congrArg Fin.val heq
          exact this))]
      rw [hk']

theorem finSum_two (f : Fin 2 → K) :
    finSum 2 f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  simp only [finSum]
  rw [zero_add]
  rfl

end FinSum

/-! ## Section 3: Evolution Algebras, Perfection, Graphs, and Rota-Baxter Operators -/

section EvoAlgDefs

variable {K : Type} [Field K]

/-- An `n`-dimensional evolution algebra over `K`, specified by its structure matrix `M`
    with respect to the natural basis `{e_0, ..., e_{n-1}}`:
    `e_i * e_i = sum_k M k i • e_k` and `e_i * e_j = 0` for `i ≠ j`. -/
structure EvoAlg (K : Type) [Field K] (n : Nat) where
  M : Fin n → Fin n → K

/-- Standard basis vector `e_i` in `K^n`. -/
def basisVec {n : Nat} (i : Fin n) : Fin n → K :=
  fun k => if k = i then 1 else 0

def vecZero {n : Nat} : Fin n → K := fun _ => 0

def vecAdd {n : Nat} (x y : Fin n → K) : Fin n → K := fun k => x k + y k

def vecScale {n : Nat} (c : K) (x : Fin n → K) : Fin n → K := fun k => c * x k

/-- Product in the evolution algebra `A`: `(x * y)_k = sum_i x_i * y_i * M k i`. -/
def EvoAlg.mul {n : Nat} (A : EvoAlg K n) (x y : Fin n → K) : Fin n → K :=
  fun k => finSum n (fun i => x i * y i * A.M k i)

/-- Matrix-vector application `(Rmat * x)_k = sum_i Rmat k i * x_i`. -/
def applyMat {n : Nat} (Rmat : Fin n → Fin n → K) (x : Fin n → K) : Fin n → K :=
  fun k => finSum n (fun i => Rmat k i * x i)

/-- Matrix multiplication `(P * Q)_{k, j} = sum_i P k i * Q i j`. -/
def matMul {n : Nat} (P Q : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun k j => finSum n (fun i => P k i * Q i j)

def matZero {n : Nat} : Fin n → Fin n → K := fun _ _ => 0

def matId {n : Nat} : Fin n → Fin n → K := fun k j => if k = j then 1 else 0

def matScale {n : Nat} (c : K) (P : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun k j => c * P k j

/-- An evolution algebra `A` is perfect (`A^2 = A`) iff its structure matrix `M` is invertible. -/
def IsPerfect {n : Nat} (A : EvoAlg K n) : Prop :=
  ∃ Minv : Fin n → Fin n → K, matMul A.M Minv = matId ∧ matMul Minv A.M = matId

/-- Two evolution algebras of the same dimension have the exact same directed graph
    (with respect to their natural bases) iff their structure matrices have identical support. -/
def HasSameGraph {n : Nat} (A B : EvoAlg K n) : Prop :=
  ∀ k i : Fin n, A.M k i ≠ 0 ↔ B.M k i ≠ 0

/-- The directed graph of `A` is the complete digraph with loops `K_n^o`
    (strongly connected of period 1; combined with perfection this implies absolute simplicity). -/
def HasCompleteGraphWithLoops {n : Nat} (A : EvoAlg K n) : Prop :=
  ∀ k i : Fin n, A.M k i ≠ 0

/-- A linear map `R` (given by matrix `Rmat`) is a Rota-Baxter operator of weight `lam` on `A`
    iff `R(x) * R(y) = R(R(x) * y + x * R(y) + lam * (x * y))` for all `x, y : K^n`. -/
def IsRotaBaxter {n : Nat} (A : EvoAlg K n) (lam : K) (Rmat : Fin n → Fin n → K) : Prop :=
  ∀ x y : Fin n → K,
    A.mul (applyMat Rmat x) (applyMat Rmat y) =
      applyMat Rmat (vecAdd (vecAdd (A.mul (applyMat Rmat x) y) (A.mul x (applyMat Rmat y)))
        (vecScale lam (A.mul x y)))

theorem applyMat_basis {n : Nat} (Rmat : Fin n → Fin n → K) (i : Fin n) :
    applyMat Rmat (basisVec i) = fun k => Rmat k i := by
  funext k
  unfold applyMat basisVec
  rw [finSum_eq_single i]
  · simp only [ite_true]; exact mul_one _
  · intro j hj; simp only [hj, ite_false]; exact mul_zero _

theorem applyMat_add {n : Nat} (Rmat : Fin n → Fin n → K) (x y : Fin n → K) :
    applyMat Rmat (vecAdd x y) = vecAdd (applyMat Rmat x) (applyMat Rmat y) := by
  funext k
  unfold applyMat vecAdd
  rw [← finSum_add]
  apply finSum_congr
  intro i
  exact left_distrib _ _ _

theorem applyMat_scale {n : Nat} (Rmat : Fin n → Fin n → K) (c : K) (x : Fin n → K) :
    applyMat Rmat (vecScale c x) = vecScale c (applyMat Rmat x) := by
  funext k
  unfold applyMat vecScale
  rw [← finSum_mul_left]
  apply finSum_congr
  intro i
  rw [← mul_assoc, mul_comm (Rmat k i) c, mul_assoc]

theorem applyMat_zero {n : Nat} (x : Fin n → K) :
    applyMat (matZero (K := K) (n := n)) x = vecZero := by
  funext k
  unfold applyMat matZero vecZero
  rw [finSum_congr (fun i => zero_mul (x i))]
  exact finSum_zero n

theorem applyMat_id {n : Nat} (x : Fin n → K) :
    applyMat (matId (K := K) (n := n)) x = x := by
  funext k
  unfold applyMat matId
  rw [finSum_eq_single k]
  · simp only [ite_true]; exact one_mul _
  · intro j hj; simp only [Ne.symm hj, ite_false]; exact zero_mul _

theorem applyMat_matScale {n : Nat} (c : K) (Rmat : Fin n → Fin n → K) (x : Fin n → K) :
    applyMat (matScale c Rmat) x = vecScale c (applyMat Rmat x) := by
  funext k
  unfold applyMat matScale vecScale
  rw [← finSum_mul_left]
  apply finSum_congr
  intro i
  exact mul_assoc _ _ _

theorem evoMul_basis_self {n : Nat} (A : EvoAlg K n) (i : Fin n) :
    A.mul (basisVec i) (basisVec i) = fun k => A.M k i := by
  funext k
  unfold EvoAlg.mul basisVec
  rw [finSum_eq_single i]
  · simp only [ite_true]; rw [one_mul, one_mul]
  · intro j hj; simp only [hj, ite_false]; rw [zero_mul, zero_mul]

theorem evoMul_basis_ne {n : Nat} (A : EvoAlg K n) {i j : Fin n} (hij : i ≠ j) :
    A.mul (basisVec i) (basisVec j) = vecZero := by
  funext k
  unfold EvoAlg.mul basisVec vecZero
  rw [finSum_congr (f := fun m => (if m = i then (1 : K) else 0) * (if m = j then 1 else 0) * A.M k m)
        (g := fun _ => (0 : K)) (fun m => by
    by_cases h1 : m = i
    · subst h1
      simp only [ite_true, hij, ite_false]
      rw [mul_zero, zero_mul]
    · simp only [h1, ite_false]
      rw [zero_mul, zero_mul])]
  exact finSum_zero n

theorem evoMul_comm {n : Nat} (A : EvoAlg K n) (x y : Fin n → K) :
    A.mul x y = A.mul y x := by
  funext k
  unfold EvoAlg.mul
  apply finSum_congr
  intro i
  rw [mul_comm (x i) (y i)]

theorem evoMul_add_left {n : Nat} (A : EvoAlg K n) (x y z : Fin n → K) :
    A.mul (vecAdd x y) z = vecAdd (A.mul x z) (A.mul y z) := by
  funext k
  unfold EvoAlg.mul vecAdd
  rw [← finSum_add]
  apply finSum_congr
  intro i
  rw [right_distrib, right_distrib]

theorem evoMul_scale_left {n : Nat} (A : EvoAlg K n) (c : K) (x y : Fin n → K) :
    A.mul (vecScale c x) y = vecScale c (A.mul x y) := by
  funext k
  unfold EvoAlg.mul vecScale
  rw [← finSum_mul_left]
  apply finSum_congr
  intro i
  rw [mul_assoc c (x i) (y i), mul_assoc c (x i * y i) (A.M k i)]

/-- Decomposition of any vector in the natural basis. -/
theorem vec_eq_finSum_basis {n : Nat} (x : Fin n → K) (k : Fin n) :
    x k = finSum n (fun i => x i * basisVec i k) := by
  unfold basisVec
  rw [finSum_eq_single k]
  · simp only [ite_true]; exact (mul_one _).symm
  · intro i hi; simp only [Ne.symm hi, ite_false]; exact mul_zero _

/-- Helper: bilinear identity holds for all `x, y` iff it holds on all basis pairs `(e_i, e_j)`. -/
theorem isRotaBaxter_iff_basis {n : Nat} (A : EvoAlg K n) (lam : K)
    (Rmat : Fin n → Fin n → K) :
    IsRotaBaxter A lam Rmat ↔
      ∀ i j k : Fin n,
        finSum n (fun m => Rmat m i * Rmat m j * A.M k m) =
        finSum n (fun r => Rmat k r * (Rmat j i * A.M r j + Rmat i j * A.M r i +
          (if i = j then lam * A.M r i else 0))) := by
  constructor
  · intro hRB i j k
    have h := congrFun (hRB (basisVec i) (basisVec j)) k
    rw [applyMat_basis, applyMat_basis] at h
    unfold EvoAlg.mul applyMat vecAdd vecScale at h
    -- Simplify LHS
    have hL : finSum n (fun m => Rmat m i * Rmat m j * A.M k m) =
        finSum n (fun m => Rmat m i * Rmat m j * A.M k m) := rfl
    -- Simplify RHS inside applyMat
    have hR1 : ∀ r : Fin n,
        finSum n (fun m => Rmat m i * basisVec j m * A.M r m) = Rmat j i * A.M r j := by
      intro r
      rw [finSum_eq_single j]
      · unfold basisVec; simp only [ite_true]; rw [mul_one]
      · intro m hm; unfold basisVec; simp only [hm, ite_false]; rw [mul_zero, zero_mul]
    have hR2 : ∀ r : Fin n,
        finSum n (fun m => basisVec i m * Rmat m j * A.M r m) = Rmat i j * A.M r i := by
      intro r
      rw [finSum_eq_single i]
      · unfold basisVec; simp only [ite_true]; rw [one_mul]
      · intro m hm; unfold basisVec; simp only [hm, ite_false]; rw [zero_mul, zero_mul]
    have hR3 : ∀ r : Fin n,
        lam * finSum n (fun m => basisVec i m * basisVec j m * A.M r m) =
        if i = j then lam * A.M r i else 0 := by
      intro r
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        rw [finSum_eq_single i]
        · unfold basisVec; simp only [ite_true]; rw [one_mul, one_mul]
        · intro m hm; unfold basisVec; simp only [hm, ite_false]; rw [zero_mul, zero_mul]
      · simp only [hij, ite_false]
        have hz : finSum n (fun m => basisVec i m * basisVec j m * A.M r m) = 0 := by
          rw [finSum_congr (f := fun m => basisVec i m * basisVec j m * A.M r m)
                (g := fun _ => (0 : K)) (fun m => by
            by_cases h1 : m = i
            · subst h1; unfold basisVec; simp only [ite_true, hij, ite_false]; rw [mul_zero, zero_mul]
            · unfold basisVec; simp only [h1, ite_false]; rw [zero_mul, zero_mul])]
          exact finSum_zero n
        rw [hz, mul_zero]
    dsimp only at h
    rw [h]
    apply finSum_congr
    intro r
    rw [hR1 r, hR2 r, hR3 r]
  · intro hB x y
    funext k
    -- Expand LHS as double sum over i, j
    have hLHS : A.mul (applyMat Rmat x) (applyMat Rmat y) k =
        finSum n (fun i => finSum n (fun j =>
          x i * y j * finSum n (fun m => Rmat m i * Rmat m j * A.M k m))) := by
      unfold EvoAlg.mul applyMat
      calc finSum n (fun m => finSum n (fun i => Rmat m i * x i) *
              finSum n (fun j => Rmat m j * y j) * A.M k m)
          = finSum n (fun m => finSum n (fun i => finSum n (fun j =>
              (Rmat m i * x i) * (Rmat m j * y j) * A.M k m))) := by
            apply finSum_congr; intro m
            rw [← finSum_mul_right]
            rw [← finSum_mul_right]
            apply finSum_congr; intro i
            rw [← finSum_mul_left, ← finSum_mul_right]
        _ = finSum n (fun i => finSum n (fun m => finSum n (fun j =>
              (Rmat m i * x i) * (Rmat m j * y j) * A.M k m))) := finSum_swap _
        _ = finSum n (fun i => finSum n (fun j => finSum n (fun m =>
              (Rmat m i * x i) * (Rmat m j * y j) * A.M k m))) := by
            apply finSum_congr; intro i; exact finSum_swap _
        _ = finSum n (fun i => finSum n (fun j =>
              x i * y j * finSum n (fun m => Rmat m i * Rmat m j * A.M k m))) := by
            apply finSum_congr; intro i
            apply finSum_congr; intro j
            rw [← finSum_mul_left]
            apply finSum_congr; intro m
            rw [mul_assoc (Rmat m i) (x i),
                mul_comm (x i) (Rmat m j * y j),
                mul_assoc (Rmat m j) (y j) (x i),
                mul_comm (y j) (x i),
                ← mul_assoc (Rmat m i) (Rmat m j),
                ← mul_assoc (Rmat m i * Rmat m j) (x i) (y j),
                mul_assoc (Rmat m i * Rmat m j) (x i) (y j),
                mul_comm (Rmat m i * Rmat m j) (x i * y j),
                mul_assoc (x i * y j)]
    -- Expand RHS as double sum over i, j
    have hRHS : applyMat Rmat (vecAdd (vecAdd (A.mul (applyMat Rmat x) y)
          (A.mul x (applyMat Rmat y))) (vecScale lam (A.mul x y))) k =
        finSum n (fun i => finSum n (fun j =>
          x i * y j * finSum n (fun r => Rmat k r *
            (Rmat j i * A.M r j + Rmat i j * A.M r i +
              (if i = j then lam * A.M r i else 0))))) := by
      unfold applyMat vecAdd vecScale EvoAlg.mul
      -- Split into 3 terms
      have hT1 : finSum n (fun r => Rmat k r *
            finSum n (fun j => finSum n (fun i => Rmat j i * x i) * y j * A.M r j)) =
          finSum n (fun i => finSum n (fun j =>
            x i * y j * finSum n (fun r => Rmat k r * (Rmat j i * A.M r j)))) := by
        calc finSum n (fun r => Rmat k r *
                finSum n (fun j => finSum n (fun i => Rmat j i * x i) * y j * A.M r j))
            = finSum n (fun r => finSum n (fun j => finSum n (fun i =>
                Rmat k r * ((Rmat j i * x i) * y j * A.M r j)))) := by
              apply finSum_congr; intro r
              rw [← finSum_mul_left]
              apply finSum_congr; intro j
              rw [← finSum_mul_right, ← finSum_mul_right, ← finSum_mul_left]
          _ = finSum n (fun j => finSum n (fun r => finSum n (fun i =>
                Rmat k r * ((Rmat j i * x i) * y j * A.M r j)))) := finSum_swap _
          _ = finSum n (fun j => finSum n (fun i => finSum n (fun r =>
                Rmat k r * ((Rmat j i * x i) * y j * A.M r j)))) := by
              apply finSum_congr; intro j; exact finSum_swap _
          _ = finSum n (fun i => finSum n (fun j => finSum n (fun r =>
                Rmat k r * ((Rmat j i * x i) * y j * A.M r j)))) := finSum_swap _
          _ = finSum n (fun i => finSum n (fun j =>
                x i * y j * finSum n (fun r => Rmat k r * (Rmat j i * A.M r j)))) := by
              apply finSum_congr; intro i
              apply finSum_congr; intro j
              rw [← finSum_mul_left]
              apply finSum_congr; intro r
              rw [mul_comm (Rmat j i) (x i),
                  mul_assoc (x i) (Rmat j i) (y j),
                  mul_comm (Rmat j i) (y j),
                  ← mul_assoc (x i) (y j) (Rmat j i),
                  mul_assoc (x i * y j) (Rmat j i) (A.M r j),
                  ← mul_assoc (Rmat k r),
                  mul_comm (Rmat k r) (x i * y j),
                  mul_assoc (x i * y j)]
      have hT2 : finSum n (fun r => Rmat k r *
            finSum n (fun i => x i * finSum n (fun j => Rmat i j * y j) * A.M r i)) =
          finSum n (fun i => finSum n (fun j =>
            x i * y j * finSum n (fun r => Rmat k r * (Rmat i j * A.M r i)))) := by
        calc finSum n (fun r => Rmat k r *
                finSum n (fun i => x i * finSum n (fun j => Rmat i j * y j) * A.M r i))
            = finSum n (fun r => finSum n (fun i => finSum n (fun j =>
                Rmat k r * (x i * (Rmat i j * y j) * A.M r i)))) := by
              apply finSum_congr; intro r
              rw [← finSum_mul_left]
              apply finSum_congr; intro i
              rw [← finSum_mul_left, ← finSum_mul_right, ← finSum_mul_left]
          _ = finSum n (fun i => finSum n (fun r => finSum n (fun j =>
                Rmat k r * (x i * (Rmat i j * y j) * A.M r i)))) := finSum_swap _
          _ = finSum n (fun i => finSum n (fun j => finSum n (fun r =>
                Rmat k r * (x i * (Rmat i j * y j) * A.M r i)))) := by
              apply finSum_congr; intro i; exact finSum_swap _
          _ = finSum n (fun i => finSum n (fun j =>
                x i * y j * finSum n (fun r => Rmat k r * (Rmat i j * A.M r i)))) := by
              apply finSum_congr; intro i
              apply finSum_congr; intro j
              rw [← finSum_mul_left]
              apply finSum_congr; intro r
              rw [mul_comm (Rmat i j) (y j),
                  ← mul_assoc (x i) (y j) (Rmat i j),
                  mul_assoc (x i * y j) (Rmat i j) (A.M r i),
                  ← mul_assoc (Rmat k r),
                  mul_comm (Rmat k r) (x i * y j),
                  mul_assoc (x i * y j)]
      have hT3 : finSum n (fun r => Rmat k r *
            (lam * finSum n (fun i => x i * y i * A.M r i))) =
          finSum n (fun i => finSum n (fun j =>
            x i * y j * finSum n (fun r => Rmat k r * (if i = j then lam * A.M r i else 0)))) := by
        have hDiag : ∀ i : Fin n,
            finSum n (fun j => x i * y j *
              finSum n (fun r => Rmat k r * (if i = j then lam * A.M r i else 0))) =
            x i * y i * finSum n (fun r => Rmat k r * (lam * A.M r i)) := by
          intro i
          rw [finSum_eq_single i]
          · simp only [ite_true]
          · intro j hj
            have hne : i ≠ j := Ne.symm hj
            simp only [hne, ite_false]
            rw [finSum_congr (fun r => mul_zero _), finSum_zero, mul_zero]
        rw [finSum_congr hDiag]
        calc finSum n (fun r => Rmat k r * (lam * finSum n (fun i => x i * y i * A.M r i)))
            = finSum n (fun r => finSum n (fun i => Rmat k r * (lam * (x i * y i * A.M r i)))) := by
              apply finSum_congr; intro r
              rw [← finSum_mul_left, ← finSum_mul_left]
          _ = finSum n (fun i => finSum n (fun r => Rmat k r * (lam * (x i * y i * A.M r i)))) :=
              finSum_swap _
          _ = finSum n (fun i => x i * y i * finSum n (fun r => Rmat k r * (lam * A.M r i))) := by
              apply finSum_congr; intro i
              rw [← finSum_mul_left]
              apply finSum_congr; intro r
              rw [← mul_assoc lam (x i * y i) (A.M r i),
                  mul_comm lam (x i * y i),
                  mul_assoc (x i * y i) lam (A.M r i),
                  ← mul_assoc (Rmat k r),
                  mul_comm (Rmat k r) (x i * y i),
                  mul_assoc (x i * y i)]
      -- Combine the 3 terms
      calc finSum n (fun r => Rmat k r *
              (finSum n (fun j => finSum n (fun i => Rmat j i * x i) * y j * A.M r j) +
               finSum n (fun i => x i * finSum n (fun j => Rmat i j * y j) * A.M r i) +
               lam * finSum n (fun i => x i * y i * A.M r i)))
          = finSum n (fun r => Rmat k r *
              finSum n (fun j => finSum n (fun i => Rmat j i * x i) * y j * A.M r j)) +
            finSum n (fun r => Rmat k r *
              finSum n (fun i => x i * finSum n (fun j => Rmat i j * y j) * A.M r i)) +
            finSum n (fun r => Rmat k r * (lam * finSum n (fun i => x i * y i * A.M r i))) := by
            rw [← finSum_add, ← finSum_add]
            apply finSum_congr; intro r
            rw [left_distrib, left_distrib]
        _ = finSum n (fun i => finSum n (fun j =>
              x i * y j * finSum n (fun r => Rmat k r * (Rmat j i * A.M r j)))) +
            finSum n (fun i => finSum n (fun j =>
              x i * y j * finSum n (fun r => Rmat k r * (Rmat i j * A.M r i)))) +
            finSum n (fun i => finSum n (fun j =>
              x i * y j * finSum n (fun r => Rmat k r * (if i = j then lam * A.M r i else 0)))) := by
            rw [hT1, hT2, hT3]
        _ = finSum n (fun i => finSum n (fun j =>
              x i * y j * finSum n (fun r => Rmat k r *
                (Rmat j i * A.M r j + Rmat i j * A.M r i +
                  (if i = j then lam * A.M r i else 0))))) := by
            rw [← finSum_add, ← finSum_add]
            apply finSum_congr; intro i
            rw [← finSum_add, ← finSum_add]
            apply finSum_congr; intro j
            rw [← left_distrib, ← left_distrib, ← finSum_add, ← finSum_add]
            congr 1
            apply finSum_congr; intro r
            rw [left_distrib, left_distrib]
    rw [hLHS, hRHS]
    apply finSum_congr; intro i
    apply finSum_congr; intro j
    rw [hB i j k]

/-- Trivial Rota-Baxter operators: `0` and `-lam • I` are always Rota-Baxter of weight `lam`. -/
theorem isRotaBaxter_zero {n : Nat} (A : EvoAlg K n) (lam : K) :
    IsRotaBaxter A lam matZero := by
  intro x y
  rw [applyMat_zero, applyMat_zero, applyMat_zero]
  funext k
  unfold EvoAlg.mul vecZero
  rw [finSum_congr (fun i => by rw [zero_mul, zero_mul])]
  exact finSum_zero n

theorem isRotaBaxter_neg_lam_id {n : Nat} (A : EvoAlg K n) (lam : K) :
    IsRotaBaxter A lam (matScale (-lam) matId) := by
  intro x y
  rw [applyMat_matScale, applyMat_matScale, applyMat_matScale,
      applyMat_id, applyMat_id, applyMat_id]
  funext k
  unfold EvoAlg.mul vecAdd vecScale
  dsimp only
  rw [← finSum_mul_left, ← finSum_add, ← finSum_add, ← finSum_mul_left]
  apply finSum_congr; intro i
  -- LHS: ((-lam) * x i) * ((-lam) * y i) * M k i
  -- RHS: (-lam) * (((-lam)*x i)*y i*M + x i*((-lam)*y i)*M + lam*(x i*y i*M))
  -- Simplify RHS inner sum: (-lam + -lam + lam) * (x i * y i * M) = (-lam) * (x i * y i * M)
  have h1 : (-lam) * x i * y i * A.M k i = (-lam) * (x i * y i * A.M k i) := by
    rw [mul_assoc (-lam) (x i) (y i), mul_assoc (-lam) (x i * y i) (A.M k i)]
  have h2 : x i * ((-lam) * y i) * A.M k i = (-lam) * (x i * y i * A.M k i) := by
    rw [← mul_assoc (x i) (-lam) (y i), mul_comm (x i) (-lam),
        mul_assoc (-lam) (x i) (y i), mul_assoc (-lam) (x i * y i) (A.M k i)]
  rw [h1, h2]
  have h3 : (-lam) * (x i * y i * A.M k i) + (-lam) * (x i * y i * A.M k i) +
      lam * (x i * y i * A.M k i) = (-lam) * (x i * y i * A.M k i) := by
    rw [add_assoc, ← right_distrib, neg_add_cancel, zero_mul, add_zero]
  rw [h3]
  rw [mul_assoc (-lam) (x i), ← mul_assoc (x i) (-lam) (y i),
      mul_comm (x i) (-lam), mul_assoc (-lam) (x i) (y i),
      mul_assoc (-lam) ((-lam) * (x i * y i)) (A.M k i),
      mul_assoc (-lam) (x i * y i) (A.M k i)]

/-- Weight-0 Rota-Baxter operators form an affine cone (closed under scalar multiplication). -/
theorem isRotaBaxter_weight0_scale {n : Nat} (A : EvoAlg K n)
    (Rmat : Fin n → Fin n → K) (t : K) (hR : IsRotaBaxter A 0 Rmat) :
    IsRotaBaxter A 0 (matScale t Rmat) := by
  intro x y
  rw [applyMat_matScale, applyMat_matScale, applyMat_matScale]
  have hxy := hR x y
  funext k
  have hk := congrFun hxy k
  unfold EvoAlg.mul vecAdd vecScale at hk ⊢
  dsimp only at hk ⊢
  have hz0 : ∀ z : Fin n → K, (0 : K) * z k = 0 := fun _ => zero_mul _
  -- Simplify the 0 * (A.mul x y) term in both hk and goal
  have hL : finSum n (fun i => (t * applyMat Rmat x i) * (t * applyMat Rmat y i) * A.M k i) =
      t * (t * finSum n (fun i => applyMat Rmat x i * applyMat Rmat y i * A.M k i)) := by
    rw [← finSum_mul_left, ← finSum_mul_left]
    apply finSum_congr; intro i
    rw [mul_assoc t (applyMat Rmat x i), ← mul_assoc (applyMat Rmat x i) t (applyMat Rmat y i),
        mul_comm (applyMat Rmat x i) t, mul_assoc t (applyMat Rmat x i) (applyMat Rmat y i),
        mul_assoc t (t * (applyMat Rmat x i * applyMat Rmat y i)) (A.M k i),
        mul_assoc t (applyMat Rmat x i * applyMat Rmat y i) (A.M k i)]
  rw [hL, hk]
  -- Simplify RHS
  have hR_inner : (fun r => (finSum n fun i => t * applyMat Rmat x i * y i * A.M r i) +
      (finSum n fun i => x i * (t * applyMat Rmat y i) * A.M r i) +
      0 * finSum n fun i => x i * y i * A.M r i) =
      vecScale t (fun r => (finSum n fun i => applyMat Rmat x i * y i * A.M r i) +
        (finSum n fun i => x i * applyMat Rmat y i * A.M r i) +
        0 * finSum n fun i => x i * y i * A.M r i) := by
    funext r
    unfold vecScale
    dsimp only
    rw [zero_mul, add_zero, add_zero, left_distrib, ← finSum_mul_left, ← finSum_mul_left]
    congr 1
    · apply finSum_congr; intro i
      rw [mul_assoc t (applyMat Rmat x i) (y i), mul_assoc t (applyMat Rmat x i * y i) (A.M r i)]
    · apply finSum_congr; intro i
      rw [← mul_assoc (x i) t (applyMat Rmat y i), mul_comm (x i) t,
          mul_assoc t (x i) (applyMat Rmat y i), mul_assoc t (x i * applyMat Rmat y i) (A.M r i)]
  rw [hR_inner, applyMat_scale]
  rfl

end EvoAlgDefs

/-! ## Section 4: Exact Spectral Characterization of Rank-1 Weight-0 Rota-Baxter Operators -/

section Rank1Spectral

variable {K : Type} [Field K]

def dot {n : Nat} (phi x : Fin n → K) : K :=
  finSum n (fun i => phi i * x i)

def rank1Mat {n : Nat} (v phi : Fin n → K) : Fin n → Fin n → K :=
  fun k i => v k * phi i

theorem applyMat_rank1 {n : Nat} (v phi x : Fin n → K) :
    applyMat (rank1Mat v phi) x = vecScale (dot phi x) v := by
  funext k
  unfold applyMat rank1Mat vecScale dot
  rw [mul_comm (finSum n (fun i => phi i * x i)) (v k), ← finSum_mul_left]
  apply finSum_congr; intro i
  rw [mul_assoc]

theorem dot_add {n : Nat} (phi x y : Fin n → K) :
    dot phi (vecAdd x y) = dot phi x + dot phi y := by
  unfold dot vecAdd
  rw [← finSum_add]
  apply finSum_congr; intro i
  exact left_distrib _ _ _

theorem dot_scale {n : Nat} (phi : Fin n → K) (c : K) (x : Fin n → K) :
    dot phi (vecScale c x) = c * dot phi x := by
  unfold dot vecScale
  rw [← finSum_mul_left]
  apply finSum_congr; intro i
  rw [← mul_assoc, mul_comm (phi i) c, mul_assoc]

/-- In a perfect evolution algebra over ANY field, there are no nonzero square-zero elements. -/
theorem perfect_sq_ne_zero {n : Nat} {A : EvoAlg K n} (hP : IsPerfect A)
    {v : Fin n → K} (hv : v ≠ vecZero) : A.mul v v ≠ vecZero := by
  intro hsq
  rcases hP with ⟨Minv, _, hLeft⟩
  apply hv
  funext j
  have h0 : v j * v j = 0 := by
    have h1 : finSum n (fun k => Minv j k * A.mul v v k) = 0 := by
      rw [finSum_congr (f := fun k => Minv j k * A.mul v v k) (g := fun _ => (0 : K)) (fun k => by
        have hk : A.mul v v k = 0 := congrFun hsq k
        rw [hk, mul_zero])]
      exact finSum_zero n
    have h2 : finSum n (fun k => Minv j k * A.mul v v k) = v j * v j := by
      unfold EvoAlg.mul
      calc finSum n (fun k => Minv j k * finSum n (fun i => v i * v i * A.M k i))
          = finSum n (fun k => finSum n (fun i => Minv j k * (v i * v i * A.M k i))) := by
            apply finSum_congr; intro k; rw [← finSum_mul_left]
        _ = finSum n (fun i => finSum n (fun k => Minv j k * (v i * v i * A.M k i))) :=
            finSum_swap _
        _ = finSum n (fun i => matMul Minv A.M j i * (v i * v i)) := by
            apply finSum_congr; intro i
            unfold matMul
            rw [← finSum_mul_right]
            apply finSum_congr; intro k
            rw [mul_comm (v i * v i) (A.M k i), ← mul_assoc,
                mul_comm (Minv j k * A.M k i) (v i * v i), mul_comm (v i * v i)]
        _ = finSum n (fun i => matId j i * (v i * v i)) := by
            apply finSum_congr; intro i; rw [hLeft]
        _ = v j * v j := by
            rw [finSum_eq_single j]
            · unfold matId; simp only [ite_true]; exact one_mul _
            · intro i hi; unfold matId; simp only [Ne.symm hi, ite_false]; exact zero_mul _
    rw [← h2]
    exact h1
  exact eq_zero_of_mul_self_eq_zero h0

/-- Theorem 1: Exact spectral characterization of rank-1 weight-0 Rota-Baxter operators
    on any n-dimensional perfect evolution algebra over any field of char != 2. -/
theorem rank1_weight0_iff {n : Nat} {A : EvoAlg K n} (hP : IsPerfect A)
    (h2 : (2 : K) ≠ 0) {v phi : Fin n → K} (hv : v ≠ vecZero)
    (hphi : ∃ x0 : Fin n → K, dot phi x0 ≠ 0) :
    IsRotaBaxter A 0 (rank1Mat v phi) ↔
      ∃ c : K, c ≠ 0 ∧ A.mul v v = vecScale c v ∧
        ∀ x : Fin n → K, dot phi (A.mul v x) = div c 2 * dot phi x := by
  constructor
  · intro hRB
    rcases hphi with ⟨x0, hx0⟩
    have h00 := hRB x0 x0
    rw [applyMat_rank1, applyMat_rank1] at h00
    -- Simplify LHS = (dot phi x0)^2 • (v * v)
    rw [evoMul_scale_left, evoMul_comm, evoMul_scale_left, evoMul_comm] at h00
    -- Simplify RHS: the 0 * (x0 * x0) vanishes
    have h00' : vecScale (dot phi x0 * dot phi x0) (A.mul v v) =
        vecScale (dot phi x0 * (2 * dot phi (A.mul v x0))) v := by
      have hd : dot phi (vecAdd (vecAdd (A.mul (vecScale (dot phi x0) v) x0)
            (A.mul x0 (vecScale (dot phi x0) v))) (vecScale 0 (A.mul x0 x0))) =
          dot phi x0 * (2 * dot phi (A.mul v x0)) := by
        rw [dot_add, dot_add, dot_scale, zero_mul, add_zero,
            evoMul_scale_left, evoMul_comm A x0, evoMul_scale_left,
            dot_scale, ← left_distrib, two_mul]
      rw [hd] at h00
      funext k
      have hk := congrFun h00 k
      unfold vecScale at hk ⊢
      rw [← mul_assoc] at hk
      exact hk
    -- Divide by (dot phi x0)^2 ≠ 0 to get v * v = c • v
    let c := div (2 * dot phi (A.mul v x0)) (dot phi x0)
    have hvv : A.mul v v = vecScale c v := by
      funext k
      have hk := congrFun h00' k
      unfold vecScale at hk ⊢
      have hne : dot phi x0 * dot phi x0 ≠ 0 := mul_ne_zero hx0 hx0
      apply mul_left_cancel hne
      have hmul : dot phi x0 * (2 * dot phi (A.mul v x0)) =
          dot phi x0 * dot phi x0 * c := by
        show dot phi x0 * (2 * dot phi (A.mul v x0)) =
          dot phi x0 * dot phi x0 * div (2 * dot phi (A.mul v x0)) (dot phi x0)
        rw [mul_assoc, div_mul_cancel hx0]
      rw [hk, hmul, mul_assoc]
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply perfect_sq_ne_zero hP hv
      rw [hvv, hc0]
      funext k; unfold vecScale vecZero; exact zero_mul _
    refine ⟨c, hc_ne, hvv, ?_⟩
    -- Now prove ∀ x, dot phi (A.mul v x) = div c 2 * dot phi x
    intro x
    have hxy := hRB x x0
    rw [applyMat_rank1, applyMat_rank1, applyMat_rank1] at hxy
    have hd_xy : dot phi (vecAdd (vecAdd (A.mul (vecScale (dot phi x) v) x0)
          (A.mul x (vecScale (dot phi x0) v))) (vecScale 0 (A.mul x x0))) =
        dot phi x * dot phi (A.mul v x0) + dot phi x0 * dot phi (A.mul v x) := by
      rw [dot_add, dot_add, dot_scale, zero_mul, add_zero,
          evoMul_scale_left, evoMul_comm A x, evoMul_scale_left,
          dot_scale, dot_scale]
    rw [hd_xy, evoMul_scale_left, evoMul_comm, evoMul_scale_left, evoMul_comm, hvv] at hxy
    have hsc : ∀ k, (c * (dot phi x * dot phi x0)) * v k =
        (dot phi x * dot phi (A.mul v x0) + dot phi x0 * dot phi (A.mul v x)) * v k := by
      intro k
      have hk := congrFun hxy k
      unfold vecScale at hk
      rw [← mul_assoc (dot phi x) (dot phi x0),
          ← mul_assoc (dot phi x * dot phi x0) c (v k), mul_comm (dot phi x * dot phi x0) c] at hk
      exact hk
    -- Pick k0 with v k0 ≠ 0
    have hne_coeff : c * (dot phi x * dot phi x0) =
        dot phi x * dot phi (A.mul v x0) + dot phi x0 * dot phi (A.mul v x) := by
      -- Exists k0 with v k0 ≠ 0 (by contradiction using Classical)
      by_cases hex : ∃ k0 : Fin n, v k0 ≠ 0
      · rcases hex with ⟨k0, hk0⟩
        exact mul_right_cancel hk0 (hsc k0)
      · exfalso; apply hv; funext k
        by_cases hvk : v k = 0
        · exact hvk
        · exfalso; exact hex ⟨k, hvk⟩
    -- We know 2 * dot phi (A.mul v x0) = c * dot phi x0
    have hc0 : 2 * dot phi (A.mul v x0) = c * dot phi x0 := by
      show 2 * dot phi (A.mul v x0) = div (2 * dot phi (A.mul v x0)) (dot phi x0) * dot phi x0
      exact (mul_div_cancel hx0).symm
    -- Multiply hne_coeff by 2
    have h2eq : 2 * (c * (dot phi x * dot phi x0)) =
        2 * (dot phi x * dot phi (A.mul v x0) + dot phi x0 * dot phi (A.mul v x)) :=
      congrArg (fun z => (2 : K) * z) hne_coeff
    rw [left_distrib] at h2eq
    have hterm1 : 2 * (dot phi x * dot phi (A.mul v x0)) = c * (dot phi x * dot phi x0) := by
      rw [← mul_assoc, mul_comm 2 (dot phi x), mul_assoc, hc0,
          ← mul_assoc, mul_comm (dot phi x) c, mul_assoc]
    rw [hterm1] at h2eq
    -- 2*X = X + Y => X = Y
    have hX : c * (dot phi x * dot phi x0) = 2 * (dot phi x0 * dot phi (A.mul v x)) := by
      have htmp : c * (dot phi x * dot phi x0) + c * (dot phi x * dot phi x0) =
          c * (dot phi x * dot phi x0) + 2 * (dot phi x0 * dot phi (A.mul v x)) := by
        rw [← two_mul]; exact h2eq
      exact add_left_cancel htmp
    -- Cancel dot phi x0 and divide by 2
    apply mul_left_cancel h2
    rw [← mul_assoc 2 (div c 2), div_mul_cancel h2]
    apply mul_left_cancel hx0
    rw [← mul_assoc, mul_comm (dot phi x0) 2, mul_assoc, ← hX,
        ← mul_assoc c (dot phi x) (dot phi x0), mul_comm (c * dot phi x) (dot phi x0)]
  · rintro ⟨c, _, hvv, heig⟩ x y
    rw [applyMat_rank1, applyMat_rank1, applyMat_rank1]
    rw [evoMul_scale_left, evoMul_comm, evoMul_scale_left, evoMul_comm, hvv]
    have hd : dot phi (vecAdd (vecAdd (A.mul (vecScale (dot phi x) v) y)
          (A.mul x (vecScale (dot phi y) v))) (vecScale 0 (A.mul x y))) =
        c * (dot phi x * dot phi y) := by
      rw [dot_add, dot_add, dot_scale, zero_mul, add_zero,
          evoMul_scale_left, evoMul_comm A x, evoMul_scale_left,
          dot_scale, dot_scale, heig y, heig x]
      have ha1 : dot phi x * (div c 2 * dot phi y) = div c 2 * (dot phi x * dot phi y) := by
        rw [← mul_assoc, mul_comm (dot phi x) (div c 2), mul_assoc]
      have ha2 : dot phi y * (div c 2 * dot phi x) = div c 2 * (dot phi x * dot phi y) := by
        rw [← mul_assoc, mul_comm (dot phi y) (div c 2), mul_assoc, mul_comm (dot phi y) (dot phi x)]
      rw [ha1, ha2, ← two_mul, ← mul_assoc, div_mul_cancel h2]
    rw [hd]
    funext k
    unfold vecScale
    rw [← mul_assoc (dot phi x) (dot phi y),
        ← mul_assoc (dot phi x * dot phi y) c (v k), mul_comm (dot phi x * dot phi y) c]

/-- Every rank-1 weight-0 Rota-Baxter operator on a perfect evolution algebra has R^2 = 0. -/
theorem rank1_weight0_square_zero {n : Nat} {A : EvoAlg K n} (hP : IsPerfect A)
    (h2 : (2 : K) ≠ 0) {v phi : Fin n → K} (hv : v ≠ vecZero)
    (hphi : ∃ x0 : Fin n → K, dot phi x0 ≠ 0)
    (hRB : IsRotaBaxter A 0 (rank1Mat v phi)) :
    matMul (rank1Mat v phi) (rank1Mat v phi) = matZero := by
  rcases (rank1_weight0_iff hP h2 hv hphi).mp hRB with ⟨c, hc, hvv, heig⟩
  have hv0 : dot phi v = 0 := by
    have h1 := heig v
    rw [hvv, dot_scale] at h1
    -- c * dot phi v = div c 2 * dot phi v => 2*c*d = c*d => c*d = 0 => d = 0
    have h2eq : 2 * (c * dot phi v) = 2 * (div c 2 * dot phi v) := congrArg (fun z => (2 : K) * z) h1
    rw [← mul_assoc 2 (div c 2), div_mul_cancel h2, two_mul] at h2eq
    have hcd : c * dot phi v = 0 := by
      have htmp : c * dot phi v + c * dot phi v = c * dot phi v + 0 := by
        rw [add_zero]; exact h2eq
      exact add_left_cancel htmp
    rcases mul_eq_zero hcd with h1' | h2'
    · exact absurd h1' hc
    · exact h2'
  funext k j
  unfold matMul rank1Mat matZero
  have hfact : finSum n (fun i => v k * phi i * (v i * phi j)) =
      v k * phi j * dot phi v := by
    unfold dot
    rw [← finSum_mul_left]
    apply finSum_congr; intro i
    rw [mul_assoc (v k) (phi i), ← mul_assoc (phi i) (v i) (phi j),
        mul_comm (phi i * v i) (phi j), ← mul_assoc (v k) (phi j) (phi i * v i)]
  rw [hfact, hv0, mul_zero]

end Rank1Spectral

/-! ## Section 5: Sharp Weight-0 Rigidity for Permutation-Graph Perfect Evolution Algebras -/

section PermGraphRigidity

variable {K : Type} [Field K]

def permEvo {n : Nat} (σ : Fin n → Fin n) (c : Fin n → K) : EvoAlg K n :=
  ⟨fun k i => if k = σ i then c i else 0⟩

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | m + 1, x => f (iter f m x)

theorem permEvo_isPerfect {n : Nat} (σ σinv : Fin n → Fin n)
    (h1 : ∀ i, σ (σinv i) = i) (h2 : ∀ i, σinv (σ i) = i)
    (c : Fin n → K) (hc : ∀ i, c i ≠ 0) :
    IsPerfect (permEvo σ c) := by
  refine ⟨fun k j => if k = σinv j then Field.inv (c (σinv j)) else 0, ?_, ?_⟩
  · funext k j
    unfold matMul permEvo matId
    rw [finSum_eq_single (σinv j)]
    · simp only [ite_true]
      rw [h1 j]
      by_cases hkj : k = j
      · subst hkj; simp only [ite_true]; exact mul_inv_cancel (hc (σinv k))
      · simp only [hkj, ite_false]; exact zero_mul _
    · intro i hi; simp only [hi, ite_false]; exact mul_zero _
  · funext k j
    unfold matMul permEvo matId
    rw [finSum_eq_single (σ j)]
    · simp only [ite_true]
      rw [h2 j]
      by_cases hkj : k = j
      · subst hkj; simp only [ite_true]; exact inv_mul_cancel (hc k)
      · simp only [hkj, ite_false]; exact zero_mul _
    · intro i hi; simp only [hi, ite_false]; exact mul_zero _

/-- Key diagonal step for permutation-graph weight-0 Rota-Baxter operators:
    `r_{k, i}^2 * c_k = 2 * r_{i, i} * c_i * r_{σ k, σ i}`. -/
theorem permEvo_weight0_entry_eq {n : Nat} {σ σinv : Fin n → Fin n}
    (_h1 : ∀ i, σ (σinv i) = i) (h2 : ∀ i, σinv (σ i) = i)
    {c : Fin n → K} {Rmat : Fin n → Fin n → K}
    (hRB : IsRotaBaxter (permEvo σ c) 0 Rmat) (i k : Fin n) :
    Rmat k i * Rmat k i * c k = 2 * Rmat i i * c i * Rmat (σ k) (σ i) := by
  have hB := (isRotaBaxter_iff_basis (permEvo σ c) 0 Rmat).mp hRB i i (σ k)
  -- Simplify LHS: only m = k contributes because M (σ k) m = if σ k = σ m then c m else 0
  have hLHS : finSum n (fun m => Rmat m i * Rmat m i * (permEvo σ c).M (σ k) m) =
      Rmat k i * Rmat k i * c k := by
    rw [finSum_eq_single k]
    · unfold permEvo; simp only [ite_true]
    · intro m hm
      unfold permEvo
      have hne : σ k ≠ σ m := by
        intro heq
        apply hm
        have := congrArg σinv heq
        rw [h2 k, h2 m] at this
        exact this.symm
      simp only [hne, ite_false]; exact mul_zero _
  -- Simplify RHS: only r = σ i contributes
  have hRHS : finSum n (fun r => Rmat (σ k) r *
        (Rmat i i * (permEvo σ c).M r i + Rmat i i * (permEvo σ c).M r i +
          (if i = i then (0 : K) * (permEvo σ c).M r i else 0))) =
      2 * Rmat i i * c i * Rmat (σ k) (σ i) := by
    rw [finSum_eq_single (σ i)]
    · unfold permEvo; simp only [ite_true]
      rw [zero_mul, add_zero, ← two_mul, mul_comm (Rmat (σ k) (σ i)),
          ← mul_assoc (2 : K)]
    · intro r hr
      unfold permEvo; simp only [hr, ite_false, ite_true]
      rw [mul_zero, zero_mul, add_zero, add_zero, mul_zero]
  rw [hLHS, hRHS] at hB
  exact hB

/-- Iterating `r_{j,j} = 2 * r_{σ j, σ j}` around a cycle of length `L`. -/
theorem permEvo_diag_iter {n : Nat} {σ : Fin n → Fin n} {d : Fin n → K}
    (hstep : ∀ j, d j = 2 * d (σ j)) :
    ∀ (L : Nat) (j : Fin n), d j = pow (2 : K) L * d (iter σ L j) := by
  intro L
  induction L with
  | zero =>
    intro j; simp only [pow, iter]; exact (one_mul _).symm
  | succ L ih =>
    intro j
    rw [ih j, hstep (iter σ L j)]
    simp only [pow, iter]
    rw [← mul_assoc]

/-- Theorem 5: Sharp weight-0 rigidity for all permutation-graph perfect evolution algebras
    whenever `2^L ≠ 1` on every cycle of `σ` (in particular, all char 0 and char 2 fields,
    and all diagonal algebras `K^n` in EVERY characteristic). -/
theorem perm_graph_weight0_rigidity {n : Nat} {σ σinv : Fin n → Fin n}
    (h1 : ∀ i, σ (σinv i) = i) (h2 : ∀ i, σinv (σ i) = i)
    {c : Fin n → K} (hc : ∀ i, c i ≠ 0)
    (hcyc : ∀ i : Fin n, ∃ L : Nat, iter σ L i = i ∧ pow (2 : K) L ≠ 1)
    {Rmat : Fin n → Fin n → K} (hRB : IsRotaBaxter (permEvo σ c) 0 Rmat) :
    Rmat = matZero := by
  have hent := permEvo_weight0_entry_eq h1 h2 hRB
  -- Step 1: prove every diagonal entry Rmat i i = 0
  have hdiag : ∀ i : Fin n, Rmat i i = 0 := by
    intro i
    -- For any j, either Rmat j j = 0 or Rmat j j = 2 * Rmat (σ j) (σ j)
    have hstep_or : ∀ j : Fin n, Rmat j j = 0 ∨ Rmat j j = 2 * Rmat (σ j) (σ j) := by
      intro j
      have hj := hent j j
      -- R j j * R j j * c j = 2 * R j j * c j * R (σ j) (σ j)
      have hj' : Rmat j j * c j * (Rmat j j - 2 * Rmat (σ j) (σ j)) = 0 := by
        rw [sub_def, left_distrib, mul_neg]
        have hA : Rmat j j * c j * Rmat j j = Rmat j j * Rmat j j * c j := by
          rw [mul_assoc, mul_comm (c j) (Rmat j j), ← mul_assoc]
        have hB : Rmat j j * c j * (2 * Rmat (σ j) (σ j)) =
            2 * Rmat j j * c j * Rmat (σ j) (σ j) := by
          rw [← mul_assoc, mul_comm (Rmat j j * c j) 2, ← mul_assoc, mul_assoc 2]
        rw [hA, hB, hj, add_neg_cancel]
      rcases mul_eq_zero hj' with hL | hR
      · rcases mul_eq_zero hL with h0 | hc0
        · exact Or.inl h0
        · exact absurd hc0 (hc j)
      · exact Or.inr (eq_of_sub_eq_zero hR)
    -- If Rmat (σ^m i) (σ^m i) = 0 for some m, then Rmat i i = 0 by induction on m
    have hback : ∀ m : Nat, Rmat (iter σ m i) (iter σ m i) = 0 → Rmat i i = 0 := by
      intro m
      induction m with
      | zero => intro h; exact h
      | succ m ih =>
        intro hm
        apply ih
        rcases hstep_or (iter σ m i) with h0 | h2eq
        · exact h0
        · rw [h2eq]
          change 2 * Rmat (iter σ (m + 1) i) (iter σ (m + 1) i) = 0
          rw [hm, mul_zero]
    -- Now check whether every iterate along the cycle is nonzero
    rcases hcyc i with ⟨L, hLcyc, h2L⟩
    by_cases hall : ∀ m : Nat, Rmat (iter σ m i) (iter σ m i) ≠ 0
    · -- Then along the orbit of i, Rmat (iter σ m i) = 2 * Rmat (iter σ (m+1) i)
      have hpow : ∀ m : Nat, Rmat i i = pow (2 : K) m * Rmat (iter σ m i) (iter σ m i) := by
        intro m
        induction m with
        | zero => simp only [pow, iter]; exact (one_mul _).symm
        | succ m ih =>
          rcases hstep_or (iter σ m i) with h0 | h2eq
          · exact absurd h0 (hall m)
          · rw [ih, h2eq]
            simp only [pow, iter]
            rw [← mul_assoc]
      have hL := hpow L
      rw [hLcyc] at hL
      have hzero : (pow (2 : K) L - 1) * Rmat i i = 0 := by
        rw [sub_def, right_distrib, neg_one_mul, ← hL, add_neg_cancel]
      rcases mul_eq_zero hzero with h1' | h2'
      · exact absurd (eq_of_sub_eq_zero h1') h2L
      · exact h2'
    · -- Classical: some iterate is 0
      by_cases hi0 : Rmat i i = 0
      · exact hi0
      · exfalso
        apply hall
        intro m hm
        exact hi0 (hback m hm)
  -- Step 2: every entry Rmat k i = 0
  funext k i
  unfold matZero
  have hk := hent i k
  rw [hdiag i, mul_zero, zero_mul, zero_mul] at hk
  rcases mul_eq_zero hk with hsq | hc0
  · exact eq_zero_of_mul_self_eq_zero hsq
  · exact absurd hc0 (hc k)

/-- Corollary: Every diagonal perfect evolution algebra `K^n` (`e_i^2 = c_i e_i`, `c_i ≠ 0`)
    has ONLY the zero weight-0 Rota-Baxter operator, in EVERY characteristic (including char 2). -/
theorem diag_weight0_rigidity {n : Nat} {c : Fin n → K} (hc : ∀ i, c i ≠ 0)
    {Rmat : Fin n → Fin n → K} (hRB : IsRotaBaxter (permEvo id c) 0 Rmat) :
    Rmat = matZero := by
  apply perm_graph_weight0_rigidity (σ := id) (σinv := id) (fun _ => rfl) (fun _ => rfl) hc
  · intro i
    refine ⟨1, rfl, ?_⟩
    simp only [pow, one_mul]
    intro h21
    -- 2 = 1 => 1 + 1 = 1 + 0 => 1 = 0, contradiction
    have h10 : (1 : K) = 0 := by
      have htmp : (1 : K) + 1 = 1 + 0 := by
        rw [add_zero, ← ofNat_two]; exact h21
      exact add_left_cancel htmp
    exact zero_ne_one h10.symm
  · exact hRB

end PermGraphRigidity

/-! ### Sharpness witness for Theorem 5: 2-cycle over F_3 has nonzero weight-0 RB operator -/

section Char3Sharpness

inductive F3 : Type
  | z0 | z1 | z2
  deriving DecidableEq

def F3.add : F3 → F3 → F3
  | .z0, x => x
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

def F3.neg : F3 → F3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

def F3.mul : F3 → F3 → F3
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, x => x
  | x, .z1 => x
  | .z2, .z2 => .z1

def F3.inv : F3 → F3
  | .z0 => .z0
  | .z1 => .z1
  | .z2 => .z2

instance : Field F3 where
  zero := .z0
  one := .z1
  add := F3.add
  neg := F3.neg
  mul := F3.mul
  inv := F3.inv
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  neg_add_cancel := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_ne_one := by intro h; cases h
  mul_inv_cancel := by intro a ha; cases a; exact absurd rfl ha; rfl; rfl

def swap2 : Fin 2 → Fin 2
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩

def twoCycleF3 : EvoAlg F3 2 := permEvo swap2 (fun _ => F3.z1)

def diag12F3 : Fin 2 → Fin 2 → F3
  | ⟨0, _⟩, ⟨0, _⟩ => F3.z1
  | ⟨1, _⟩, ⟨1, _⟩ => F3.z2
  | _, _ => F3.z0

theorem char3_twoCycle_nonzero_rb0 :
    IsPerfect twoCycleF3 ∧ diag12F3 ≠ matZero ∧ IsRotaBaxter twoCycleF3 0 diag12F3 := by
  refine ⟨?_, ?_, ?_⟩
  · apply permEvo_isPerfect swap2 swap2
    · intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    · intro ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    · intro _ h; cases h
  · intro h
    have h00 := congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩
    cases h00
  · rw [isRotaBaxter_iff_basis]
    intro ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
    match i, hi, j, hj, k, hk with
    | 0, _, 0, _, 0, _ => rfl
    | 0, _, 0, _, 1, _ => rfl
    | 0, _, 1, _, 0, _ => rfl
    | 0, _, 1, _, 1, _ => rfl
    | 1, _, 0, _, 0, _ => rfl
    | 1, _, 0, _, 1, _ => rfl
    | 1, _, 1, _, 0, _ => rfl
    | 1, _, 1, _, 1, _ => rfl

end Char3Sharpness

/-! ## Section 6: Complete Classification for the Entire 2D Symmetric K_2^o Family -/

section Sym2DClassification

variable {K : Type} [Field K]

def fin0 : Fin 2 := ⟨0, by decide⟩
def fin1 : Fin 2 := ⟨1, by decide⟩

def mat2 (r00 r01 r10 r11 : K) : Fin 2 → Fin 2 → K
  | ⟨0, _⟩, ⟨0, _⟩ => r00
  | ⟨0, _⟩, ⟨1, _⟩ => r01
  | ⟨1, _⟩, ⟨0, _⟩ => r10
  | ⟨1, _⟩, ⟨1, _⟩ => r11

def vec2 (x0 x1 : K) : Fin 2 → K
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1

omit [Field K] in
theorem vec2_ext {x y : Fin 2 → K} (h0 : x fin0 = y fin0) (h1 : x fin1 = y fin1) : x = y := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1

omit [Field K] in
theorem mat2_ext {P Q : Fin 2 → Fin 2 → K}
    (h00 : P fin0 fin0 = Q fin0 fin0) (h01 : P fin0 fin1 = Q fin0 fin1)
    (h10 : P fin1 fin0 = Q fin1 fin0) (h11 : P fin1 fin1 = Q fin1 fin1) : P = Q := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  match i, hi, j, hj with
  | 0, _, 0, _ => exact h00
  | 0, _, 1, _ => exact h01
  | 1, _, 0, _ => exact h10
  | 1, _, 1, _ => exact h11

/-- 2D symmetric evolution algebra `A(a, b)` with structure matrix `[[a, b], [b, a]]`. -/
def symEvo (a b : K) : EvoAlg K 2 := ⟨mat2 a b b a⟩

theorem symEvo_isPerfect {a b : K} (hp : a + b ≠ 0) (hm : a - b ≠ 0) :
    IsPerfect (symEvo a b) := by
  have hdet : a * a - b * b ≠ 0 := by
    have hfac : (a - b) * (a + b) = a * a - b * b := by
      rw [sub_def, sub_def, right_distrib, left_distrib, left_distrib,
          neg_mul, mul_comm b a, add_assoc, ← add_assoc (a * b) (-(a * b)),
          add_neg_cancel, zero_add, neg_mul]
    rw [← hfac]
    exact mul_ne_zero hm hp
  let invD := Field.inv (a * a - b * b)
  refine ⟨mat2 (a * invD) ((-b) * invD) ((-b) * invD) (a * invD), ?_, ?_⟩
  · apply mat2_ext <;> unfold matMul symEvo matId <;> rw [finSum_two] <;> dsimp [mat2, fin0, fin1]
    · rw [← mul_assoc, ← mul_assoc, ← right_distrib, mul_neg, ← sub_def, mul_inv_cancel hdet]
    · rw [← mul_assoc, ← mul_assoc, ← right_distrib, mul_neg, mul_comm b a, add_comm, add_neg_cancel, zero_mul]
    · rw [← mul_assoc, ← mul_assoc, ← right_distrib, mul_neg, mul_comm a b, add_neg_cancel, zero_mul]
    · rw [← mul_assoc, ← mul_assoc, ← right_distrib, mul_neg, add_comm, ← sub_def, mul_inv_cancel hdet]
  · apply mat2_ext <;> unfold matMul symEvo matId <;> rw [finSum_two] <;> dsimp [mat2, fin0, fin1]
    · rw [mul_comm (a * invD) a, mul_comm ((-b) * invD) b,
          ← mul_assoc, ← mul_assoc, ← right_distrib, mul_neg, ← sub_def, mul_inv_cancel hdet]
    · rw [mul_comm (a * invD) b, mul_comm ((-b) * invD) a,
          ← mul_assoc, ← mul_assoc, ← right_distrib, mul_neg, mul_comm a b, add_neg_cancel, zero_mul]
    · rw [mul_comm ((-b) * invD) a, mul_comm (a * invD) b,
          ← mul_assoc, ← mul_assoc, ← right_distrib, mul_neg, mul_comm a b, add_comm, add_neg_cancel, zero_mul]
    · rw [mul_comm ((-b) * invD) b, mul_comm (a * invD) a,
          ← mul_assoc, ← mul_assoc, ← right_distrib, mul_neg, add_comm, ← sub_def, mul_inv_cancel hdet]

theorem symEvo_completeGraph {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    HasCompleteGraphWithLoops (symEvo a b) := by
  intro ⟨k, hk⟩ ⟨i, hi⟩
  match k, hk, i, hi with
  | 0, _, 0, _ => exact ha
  | 0, _, 1, _ => exact hb
  | 1, _, 0, _ => exact hb
  | 1, _, 1, _ => exact ha

/-- Eigenbasis `{U, W}` of `symEvo a b`: `U = (d, d)`, `W = (d, -d)` where `d = (a + b)^{-1}`. -/
def uVec (d : K) : Fin 2 → K := vec2 d d
def wVec (d : K) : Fin 2 → K := vec2 d (-d)

/-- Matrix in `{e_0, e_1}` corresponding to `R(U) = p U + q W`, `R(W) = r U + s W`. -/
def matFromUW (p q r s : K) : Fin 2 → Fin 2 → K :=
  mat2 (div (p + q + r + s) 2) (div (p + q - r - s) 2)
       (div (p - q + r - s) 2) (div (p - q - r + s) 2)

/-- Inverse coordinate map from `{e_0, e_1}` matrix `Rmat` to `(p, q, r, s)` in `{U, W}`. -/
def toP (Rmat : Fin 2 → Fin 2 → K) : K :=
  div (Rmat fin0 fin0 + Rmat fin0 fin1 + Rmat fin1 fin0 + Rmat fin1 fin1) 2
def toQ (Rmat : Fin 2 → Fin 2 → K) : K :=
  div (Rmat fin0 fin0 + Rmat fin0 fin1 - Rmat fin1 fin0 - Rmat fin1 fin1) 2
def toR (Rmat : Fin 2 → Fin 2 → K) : K :=
  div (Rmat fin0 fin0 - Rmat fin0 fin1 + Rmat fin1 fin0 - Rmat fin1 fin1) 2
def toS (Rmat : Fin 2 → Fin 2 → K) : K :=
  div (Rmat fin0 fin0 - Rmat fin0 fin1 - Rmat fin1 fin0 + Rmat fin1 fin1) 2

/-- Helper algebraic lemmas for `div _ 2`. -/
theorem div2_add (x y : K) : div x 2 + div y 2 = div (x + y) 2 := by
  unfold div; exact (right_distrib x y (Field.inv 2)).symm

theorem div2_sub (x y : K) : div x 2 - div y 2 = div (x - y) 2 := by
  unfold div; rw [sub_def, sub_def, ← neg_mul, ← right_distrib]

theorem div2_two_mul {h2 : (2 : K) ≠ 0} (x : K) : div (x + x) 2 = x := by
  unfold div
  rw [← two_mul, mul_comm (2 : K) x, mul_assoc, mul_inv_cancel h2, mul_one]

/-- Pairwise sum/diff cancellation helpers for `matFromUW`. -/
theorem uw_pair_sum (x y : K) : (x + y) + (x - y) = x + x := by
  rw [sub_def, add_assoc x y (x + (-y)), ← add_assoc y x (-y), add_comm y x,
      add_assoc x y (-y), add_neg_cancel, add_zero]

theorem uw_pair_diff (x y : K) : (x + y) - (x - y) = y + y := by
  rw [sub_def, sub_def, neg_add, neg_neg, add_assoc x y ((-x) + y),
      ← add_assoc y (-x) y, add_comm y (-x), add_assoc (-x) y y,
      ← add_assoc x (-x) (y + y), add_neg_cancel, zero_add]

theorem matFromUW_apply_U (h2 : (2 : K) ≠ 0) (p q r s d : K) :
    applyMat (matFromUW p q r s) (uVec d) =
    vecAdd (vecScale p (uVec d)) (vecScale q (wVec d)) := by
  apply vec2_ext <;> unfold applyMat matFromUW uVec wVec vecAdd vecScale <;> rw [finSum_two] <;> dsimp [mat2, vec2, fin0, fin1]
  · rw [← right_distrib, div2_add]
    have hsum : (p + q + r + s) + (p + q - r - s) = (p + q) + (p + q) := by
      rw [add_assoc (p + q) r s, sub_def (p + q - r) s, sub_def (p + q) r,
          add_assoc (p + q) (-r) (-s), ← neg_add r s, ← sub_def]
      exact uw_pair_sum (p + q) (r + s)
    rw [hsum, div2_two_mul (h2 := h2), right_distrib]
  · rw [← right_distrib, div2_add]
    have hsum : (p - q + r - s) + (p - q - r + s) = (p - q) + (p - q) := by
      rw [sub_def (p - q + r) s, add_assoc (p - q) r (-s),
          sub_def (p - q) r, add_assoc (p - q) (-r) s]
      have hneg : (-r) + s = -(r + (-s)) := by rw [neg_add, neg_neg]
      rw [hneg, ← sub_def]
      exact uw_pair_sum (p - q) (r + (-s))
    rw [hsum, div2_two_mul (h2 := h2), sub_def, right_distrib, mul_neg, neg_mul]

theorem matFromUW_apply_W (h2 : (2 : K) ≠ 0) (p q r s d : K) :
    applyMat (matFromUW p q r s) (wVec d) =
    vecAdd (vecScale r (uVec d)) (vecScale s (wVec d)) := by
  apply vec2_ext <;> unfold applyMat matFromUW uVec wVec vecAdd vecScale <;> rw [finSum_two] <;> dsimp [mat2, vec2, fin0, fin1]
  · rw [mul_neg, ← neg_mul, ← right_distrib, ← sub_def, div2_sub]
    have hdiff : (p + q + r + s) - (p + q - r - s) = (r + s) + (r + s) := by
      rw [add_assoc (p + q) r s, sub_def (p + q - r) s, sub_def (p + q) r,
          add_assoc (p + q) (-r) (-s), ← neg_add r s, ← sub_def]
      exact uw_pair_diff (p + q) (r + s)
    rw [hdiff, div2_two_mul (h2 := h2), right_distrib]
  · rw [mul_neg, ← neg_mul, ← right_distrib, ← sub_def, div2_sub]
    have hdiff : (p - q + r - s) - (p - q - r + s) = (r - s) + (r - s) := by
      rw [sub_def (p - q + r) s, add_assoc (p - q) r (-s),
          sub_def (p - q) r, add_assoc (p - q) (-r) s]
      have hneg : (-r) + s = -(r + (-s)) := by rw [neg_add, neg_neg]
      rw [hneg, ← sub_def (p - q) (r + (-s)), uw_pair_diff (p - q) (r + (-s)), ← sub_def]
    rw [hdiff, div2_two_mul (h2 := h2), sub_def, right_distrib, mul_neg, neg_mul]

theorem matFromUW_toUW (h2 : (2 : K) ≠ 0) (Rmat : Fin 2 → Fin 2 → K) :
    matFromUW (toP Rmat) (toQ Rmat) (toR Rmat) (toS Rmat) = Rmat := by
  let a := Rmat fin0 fin0
  let b := Rmat fin0 fin1
  let c := Rmat fin1 fin0
  let d := Rmat fin1 fin1
  have hpq : toP Rmat + toQ Rmat = a + b := by
    unfold toP toQ; dsimp only [a, b, c, d]
    rw [div2_add]
    have h : (a + b + c + d) + (a + b - c - d) = (a + b) + (a + b) := by
      rw [add_assoc (a + b) c d, sub_def (a + b - c) d, sub_def (a + b) c,
          add_assoc (a + b) (-c) (-d), ← neg_add c d, ← sub_def]
      exact uw_pair_sum (a + b) (c + d)
    rw [h, div2_two_mul (h2 := h2)]
  have hpmq : toP Rmat - toQ Rmat = c + d := by
    unfold toP toQ; dsimp only [a, b, c, d]
    rw [div2_sub]
    have h : (a + b + c + d) - (a + b - c - d) = (c + d) + (c + d) := by
      rw [add_assoc (a + b) c d, sub_def (a + b - c) d, sub_def (a + b) c,
          add_assoc (a + b) (-c) (-d), ← neg_add c d, ← sub_def]
      exact uw_pair_diff (a + b) (c + d)
    rw [h, div2_two_mul (h2 := h2)]
  have hrs : toR Rmat + toS Rmat = a - b := by
    unfold toR toS; dsimp only [a, b, c, d]
    rw [div2_add]
    have h : (a - b + c - d) + (a - b - c + d) = (a - b) + (a - b) := by
      rw [sub_def (a - b + c) d, add_assoc (a - b) c (-d),
          sub_def (a - b) c, add_assoc (a - b) (-c) d]
      have hneg : (-c) + d = -(c + (-d)) := by rw [neg_add, neg_neg]
      rw [hneg, ← sub_def]
      exact uw_pair_sum (a - b) (c + (-d))
    rw [h, div2_two_mul (h2 := h2)]
  have hrms : toR Rmat - toS Rmat = c - d := by
    unfold toR toS; dsimp only [a, b, c, d]
    rw [div2_sub]
    have h : (a - b + c - d) - (a - b - c + d) = (c - d) + (c - d) := by
      rw [sub_def (a - b + c) d, add_assoc (a - b) c (-d),
          sub_def (a - b) c, add_assoc (a - b) (-c) d]
      have hneg : (-c) + d = -(c + (-d)) := by rw [neg_add, neg_neg]
      rw [hneg, ← sub_def (a - b) (c + (-d)), uw_pair_diff (a - b) (c + (-d)), ← sub_def]
    rw [h, div2_two_mul (h2 := h2)]
  apply mat2_ext <;> unfold matFromUW <;> dsimp [mat2, fin0, fin1]
  · rw [add_assoc (toP Rmat + toQ Rmat), hpq, hrs, uw_pair_sum, div2_two_mul (h2 := h2)]; rfl
  · rw [sub_def (toP Rmat + toQ Rmat - toR Rmat), sub_def (toP Rmat + toQ Rmat),
        add_assoc (toP Rmat + toQ Rmat), ← neg_add, ← sub_def, hpq, hrs,
        uw_pair_diff, div2_two_mul (h2 := h2)]; rfl
  · rw [sub_def (toP Rmat - toQ Rmat + toR Rmat), add_assoc (toP Rmat - toQ Rmat),
        ← sub_def (toR Rmat) (toS Rmat), hpmq, hrms, uw_pair_sum, div2_two_mul (h2 := h2)]; rfl
  · rw [sub_def (toP Rmat - toQ Rmat) (toR Rmat), add_assoc (toP Rmat - toQ Rmat) (-toR Rmat) (toS Rmat)]
    have hneg : (-toR Rmat) + toS Rmat = -(toR Rmat - toS Rmat) := by
      rw [sub_def, neg_add, neg_neg]
    rw [hneg, ← sub_def, hpmq, hrms, uw_pair_diff, div2_two_mul (h2 := h2)]; rfl

/-- Multiplication table of `symEvo a b` in the `{U, W}` basis (`d = (a+b)^{-1}`, `γ = (a-b)*d`). -/
theorem symEvo_mul_UU {a b : K} (hp : a + b ≠ 0) :
    (symEvo a b).mul (uVec (Field.inv (a + b))) (uVec (Field.inv (a + b))) =
    uVec (Field.inv (a + b)) := by
  let d := Field.inv (a + b)
  apply vec2_ext <;> unfold EvoAlg.mul symEvo uVec <;> rw [finSum_two] <;> dsimp [mat2, vec2, fin0, fin1]
  · rw [← left_distrib, mul_assoc d d (a + b), mul_comm d (a + b), mul_inv_cancel hp, mul_one]
  · rw [← left_distrib, add_comm b a, mul_assoc d d (a + b), mul_comm d (a + b), mul_inv_cancel hp, mul_one]

theorem symEvo_mul_WW {a b : K} (hp : a + b ≠ 0) :
    (symEvo a b).mul (wVec (Field.inv (a + b))) (wVec (Field.inv (a + b))) =
    uVec (Field.inv (a + b)) := by
  let d := Field.inv (a + b)
  apply vec2_ext <;> unfold EvoAlg.mul symEvo uVec wVec <;> rw [finSum_two] <;> dsimp [mat2, vec2, fin0, fin1]
  · rw [neg_mul_neg, ← left_distrib, mul_assoc d d (a + b), mul_comm d (a + b), mul_inv_cancel hp, mul_one]
  · rw [neg_mul_neg, ← left_distrib, add_comm b a, mul_assoc d d (a + b), mul_comm d (a + b), mul_inv_cancel hp, mul_one]

theorem symEvo_mul_UW {a b : K} :
    (symEvo a b).mul (uVec (Field.inv (a + b))) (wVec (Field.inv (a + b))) =
    vecScale ((a - b) * Field.inv (a + b)) (wVec (Field.inv (a + b))) := by
  let d := Field.inv (a + b)
  apply vec2_ext <;> unfold EvoAlg.mul symEvo uVec wVec vecScale <;> rw [finSum_two] <;> dsimp [mat2, vec2, fin0, fin1]
  · rw [mul_neg, neg_mul, ← mul_neg (d * d) b, ← left_distrib, ← sub_def,
        mul_comm (d * d) (a - b), ← mul_assoc (a - b) d d]
  · rw [mul_neg, neg_mul, ← mul_neg (d * d) a, ← left_distrib,
        mul_neg, ← neg_mul, mul_comm (d * d) (b + -a), ← mul_assoc (b + -a) d d]
    congr 1
    rw [sub_def, ← neg_mul (a + -b) d, neg_add, neg_neg, add_comm]

/-- The exact 6-equation system in `{U, W}` coordinates for `R = matFromUW p q r s`. -/
structure UWEqs (γ lam p q r s : K) : Prop where
  e1U : p * p + q * q = (2 * p + lam) * p + 2 * γ * q * r
  e1W : 2 * γ * p * q = (2 * p + lam) * q + 2 * γ * q * s
  e2U : r * r + s * s = (2 * s + lam) * p + 2 * γ * (r * r)
  e2W : 2 * γ * r * s = (2 * s + lam) * q + 2 * γ * r * s
  e3U : p * r + q * s = (q + r) * p + γ * (p + s + lam) * r
  e3W : γ * (p * s + q * r) = (q + r) * q + γ * (p + s + lam) * s

/-- Extracting `U` and `W` components of a linear combination `α • U + β • W = α' • U + β' • W`. -/
theorem uw_comb_eq {d α β α' β' : K} (h2 : (2 : K) ≠ 0) (hd : d ≠ 0)
    (h : vecAdd (vecScale α (uVec d)) (vecScale β (wVec d)) =
         vecAdd (vecScale α' (uVec d)) (vecScale β' (wVec d))) :
    α = α' ∧ β = β' := by
  have h0 := congrFun h fin0
  have h1 := congrFun h fin1
  unfold vecAdd vecScale uVec wVec at h0 h1
  dsimp [vec2, fin0, fin1] at h0 h1
  rw [mul_neg, mul_neg] at h1
  -- (α + β)*d = (α' + β')*d and (α - β)*d = (α' - β')*d
  have hs : α + β = α' + β' := by
    apply mul_right_cancel hd
    rw [right_distrib, right_distrib]; exact h0
  have hd' : α - β = α' - β' := by
    apply mul_right_cancel hd
    rw [sub_def, sub_def, right_distrib, right_distrib, neg_mul, neg_mul]; exact h1
  constructor
  · apply mul_left_cancel h2
    rw [two_mul, two_mul, ← uw_pair_sum α β, ← uw_pair_sum α' β', hs, hd']
  · apply mul_left_cancel h2
    rw [two_mul, two_mul, ← uw_pair_diff α β, ← uw_pair_diff α' β', hs, hd']

/-- Equivalence between `IsRotaBaxter (symEvo a b) lam (matFromUW p q r s)` and `UWEqs γ lam p q r s`. -/
theorem symEvo_isRotaBaxter_iff_UWEqs {a b lam p q r s : K}
    (h2 : (2 : K) ≠ 0) (hp : a + b ≠ 0) :
    IsRotaBaxter (symEvo a b) lam (matFromUW p q r s) ↔
    UWEqs ((a - b) * Field.inv (a + b)) lam p q r s := by
  let A := symEvo a b
  let d := Field.inv (a + b)
  let γ := (a - b) * d
  let U := uVec d
  let W := wVec d
  let R := matFromUW p q r s
  have hd : d ≠ 0 := by
    intro hd0
    have h1 : (a + b) * d = 1 := mul_inv_cancel hp
    rw [hd0, mul_zero] at h1
    exact zero_ne_one h1
  have hUU : A.mul U U = U := symEvo_mul_UU hp
  have hWW : A.mul W W = U := symEvo_mul_WW hp
  have hUW : A.mul U W = vecScale γ W := symEvo_mul_UW
  have hWU : A.mul W U = vecScale γ W := by rw [evoMul_comm]; exact hUW
  have hRU : applyMat R U = vecAdd (vecScale p U) (vecScale q W) := matFromUW_apply_U h2 p q r s d
  have hRW : applyMat R W = vecAdd (vecScale r U) (vecScale s W) := matFromUW_apply_W h2 p q r s d
  -- Compute RB(U, U), RB(W, W), RB(U, W) explicitly as linear combinations of U and W
  have hlin_comb : ∀ c1 c2 : K,
      applyMat R (vecAdd (vecScale c1 U) (vecScale c2 W)) =
      vecAdd (vecScale (c1 * p + c2 * r) U) (vecScale (c1 * q + c2 * s) W) := by
    intro c1 c2
    rw [applyMat_add, applyMat_scale, applyMat_scale, hRU, hRW]
    funext k; unfold vecAdd vecScale
    rw [left_distrib, left_distrib, right_distrib, right_distrib,
        mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    -- Rearrange (a+b)+(c+d) = (a+c)+(b+d)
    rw [add_assoc (c1 * (p * U k)), ← add_assoc (c1 * (q * W k)) (c2 * (r * U k)),
        add_comm (c1 * (q * W k)) (c2 * (r * U k)),
        add_assoc (c2 * (r * U k)) (c1 * (q * W k)), ← add_assoc]
  have hmul_comb : ∀ x1 x2 y1 y2 : K,
      A.mul (vecAdd (vecScale x1 U) (vecScale x2 W)) (vecAdd (vecScale y1 U) (vecScale y2 W)) =
      vecAdd (vecScale (x1 * y1 + x2 * y2) U) (vecScale (γ * (x1 * y2 + x2 * y1)) W) := by
    intro x1 x2 y1 y2
    rw [evoMul_add_left, evoMul_comm A (vecScale x1 U), evoMul_add_left,
        evoMul_comm A (vecScale x2 W), evoMul_add_left]
    rw [evoMul_scale_left, evoMul_comm A U, evoMul_scale_left, hUU]
    rw [evoMul_scale_left, evoMul_comm A W, evoMul_scale_left, hUW]
    rw [evoMul_scale_left, evoMul_comm A U, evoMul_scale_left, hWU]
    rw [evoMul_scale_left, evoMul_comm A W, evoMul_scale_left, hWW]
    funext k; unfold vecAdd vecScale
    rw [right_distrib, left_distrib, right_distrib]
    -- Group U terms and W terms
    have hU1 : y1 * (x1 * U k) = x1 * y1 * U k := by rw [← mul_assoc, mul_comm y1 x1]
    have hU2 : y2 * (x2 * U k) = x2 * y2 * U k := by rw [← mul_assoc, mul_comm y2 x2]
    have hW1 : y2 * (x1 * (γ * W k)) = γ * (x1 * y2) * W k := by
      rw [← mul_assoc, mul_comm y2 x1, ← mul_assoc, mul_comm (x1 * y2) γ]
    have hW2 : y1 * (x2 * (γ * W k)) = γ * (x2 * y1) * W k := by
      rw [← mul_assoc, mul_comm y1 x2, ← mul_assoc, mul_comm (x2 * y1) γ]
    rw [hU1, hU2, hW1, hW2]
    -- (U1 + W1) + (W2 + U2) = (U1 + U2) + (W1 + W2)
    rw [add_comm (γ * (x2 * y1) * W k) (x2 * y2 * U k),
        add_assoc (x1 * y1 * U k), ← add_assoc (γ * (x1 * y2) * W k) (x2 * y2 * U k),
        add_comm (γ * (x1 * y2) * W k) (x2 * y2 * U k),
        add_assoc (x2 * y2 * U k), ← add_assoc]
  -- Evaluate the 3 basis-pair equations in {U, W}
  have hRB_UU : (A.mul (applyMat R U) (applyMat R U) =
      applyMat R (vecAdd (vecAdd (A.mul (applyMat R U) U) (A.mul U (applyMat R U)))
        (vecScale lam (A.mul U U)))) ↔
      (p * p + q * q = (2 * p + lam) * p + 2 * γ * q * r ∧
       2 * γ * p * q = (2 * p + lam) * q + 2 * γ * q * s) := by
    rw [hRU, hUU, hmul_comb p q p q]
    have hmid : vecAdd (vecAdd (A.mul (vecAdd (vecScale p U) (vecScale q W)) U)
          (A.mul U (vecAdd (vecScale p U) (vecScale q W)))) (vecScale lam U) =
        vecAdd (vecScale (2 * p + lam) U) (vecScale (2 * γ * q) W) := by
      rw [evoMul_add_left, evoMul_scale_left, evoMul_scale_left, hUU, hWU,
          evoMul_comm A U, evoMul_add_left, evoMul_scale_left, evoMul_scale_left, hUU, hWU]
      funext k; unfold vecAdd vecScale
      rw [right_distrib, two_mul, right_distrib, mul_assoc 2 γ q, two_mul, right_distrib]
      have hq : q * (γ * W k) = γ * q * W k := by rw [← mul_assoc, mul_comm q γ]
      rw [hq]
      rw [add_assoc (p * U k) (γ * q * W k) (p * U k + γ * q * W k),
          ← add_assoc (γ * q * W k) (p * U k) (γ * q * W k),
          add_comm (γ * q * W k) (p * U k),
          add_assoc (p * U k) (γ * q * W k) (γ * q * W k),
          ← add_assoc (p * U k) (p * U k),
          add_assoc (p * U k + p * U k) (γ * q * W k + γ * q * W k) (lam * U k),
          add_comm (γ * q * W k + γ * q * W k) (lam * U k),
          ← add_assoc (p * U k + p * U k) (lam * U k)]
    rw [hmid, hlin_comb]
    constructor
    · intro h
      have ⟨hU, hW⟩ := uw_comb_eq h2 hd h
      rw [mul_comm q p, ← two_mul (p * q), ← mul_assoc γ 2 (p * q), mul_comm γ 2,
          ← mul_assoc (2 * γ) p q] at hW
      exact ⟨hU, hW⟩
    · rintro ⟨hU, hW⟩
      rw [hU]
      have hW' : γ * (p * q + q * p) = (2 * p + lam) * q + 2 * γ * q * s := by
        rw [mul_comm q p, ← two_mul (p * q), ← mul_assoc γ 2 (p * q),
            mul_comm γ 2, ← mul_assoc (2 * γ) p q]
        exact hW
      rw [hW']
  have hRB_WW : (A.mul (applyMat R W) (applyMat R W) =
      applyMat R (vecAdd (vecAdd (A.mul (applyMat R W) W) (A.mul W (applyMat R W)))
        (vecScale lam (A.mul W W)))) ↔
      (r * r + s * s = (2 * s + lam) * p + 2 * γ * (r * r) ∧
       2 * γ * r * s = (2 * s + lam) * q + 2 * γ * r * s) := by
    rw [hRW, hWW, hmul_comb r s r s]
    have hmid : vecAdd (vecAdd (A.mul (vecAdd (vecScale r U) (vecScale s W)) W)
          (A.mul W (vecAdd (vecScale r U) (vecScale s W)))) (vecScale lam U) =
        vecAdd (vecScale (2 * s + lam) U) (vecScale (2 * γ * r) W) := by
      rw [evoMul_add_left, evoMul_scale_left, evoMul_scale_left, hUW, hWW,
          evoMul_comm A W, evoMul_add_left, evoMul_scale_left, evoMul_scale_left, hUW, hWW]
      funext k; unfold vecAdd vecScale
      rw [right_distrib, two_mul, right_distrib, mul_assoc 2 γ r, two_mul, right_distrib]
      have hr : r * (γ * W k) = γ * r * W k := by rw [← mul_assoc, mul_comm r γ]
      rw [hr]
      rw [add_comm (γ * r * W k) (s * U k),
          add_assoc (s * U k) (γ * r * W k) (s * U k + γ * r * W k),
          ← add_assoc (γ * r * W k) (s * U k) (γ * r * W k),
          add_comm (γ * r * W k) (s * U k),
          add_assoc (s * U k) (γ * r * W k) (γ * r * W k),
          ← add_assoc (s * U k) (s * U k),
          add_assoc (s * U k + s * U k) (γ * r * W k + γ * r * W k) (lam * U k),
          add_comm (γ * r * W k + γ * r * W k) (lam * U k),
          ← add_assoc (s * U k + s * U k) (lam * U k)]
    rw [hmid, hlin_comb]
    constructor
    · intro h
      have ⟨hU, hW⟩ := uw_comb_eq h2 hd h
      rw [mul_assoc (2 * γ) r r] at hU
      rw [mul_comm s r, ← two_mul (r * s), ← mul_assoc γ 2 (r * s), mul_comm γ 2,
          ← mul_assoc (2 * γ) r s] at hW
      exact ⟨hU, hW⟩
    · rintro ⟨hU, hW⟩
      rw [← mul_assoc (2 * γ) r r] at hU
      rw [hU]
      have hW' : γ * (r * s + s * r) = (2 * s + lam) * q + 2 * γ * r * s := by
        rw [mul_comm s r, ← two_mul (r * s), ← mul_assoc γ 2 (r * s),
            mul_comm γ 2, ← mul_assoc (2 * γ) r s]
        exact hW
      rw [hW']
  have hRB_UW : (A.mul (applyMat R U) (applyMat R W) =
      applyMat R (vecAdd (vecAdd (A.mul (applyMat R U) W) (A.mul U (applyMat R W)))
        (vecScale lam (A.mul U W)))) ↔
      (p * r + q * s = (q + r) * p + γ * (p + s + lam) * r ∧
       γ * (p * s + q * r) = (q + r) * q + γ * (p + s + lam) * s) := by
    rw [hRU, hRW, hUW, hmul_comb p q r s]
    have hmid : vecAdd (vecAdd (A.mul (vecAdd (vecScale p U) (vecScale q W)) W)
          (A.mul U (vecAdd (vecScale r U) (vecScale s W)))) (vecScale lam (vecScale γ W)) =
        vecAdd (vecScale (q + r) U) (vecScale (γ * (p + s + lam)) W) := by
      rw [evoMul_add_left, evoMul_scale_left, evoMul_scale_left, hUW, hWW,
          evoMul_comm A U, evoMul_add_left, evoMul_scale_left, evoMul_scale_left, hUU, hWU]
      funext k; unfold vecAdd vecScale
      rw [right_distrib, left_distrib, left_distrib, right_distrib, right_distrib]
      have hp' : p * (γ * W k) = γ * p * W k := by rw [← mul_assoc, mul_comm p γ]
      have hs' : s * (γ * W k) = γ * s * W k := by rw [← mul_assoc, mul_comm s γ]
      have hl' : lam * (γ * W k) = γ * lam * W k := by rw [← mul_assoc, mul_comm lam γ]
      rw [hp', hs', hl']
      -- ((γpW + qU) + (rU + γsW)) + γlamW = (qU + rU) + ((γpW + γsW) + γlamW)
      rw [add_comm (γ * p * W k) (q * U k),
          add_assoc (q * U k) (γ * p * W k) (r * U k + γ * s * W k),
          ← add_assoc (γ * p * W k) (r * U k) (γ * s * W k),
          add_comm (γ * p * W k) (r * U k),
          add_assoc (r * U k) (γ * p * W k) (γ * s * W k),
          ← add_assoc (q * U k) (r * U k),
          add_assoc (q * U k + r * U k)]
    rw [hmid, hlin_comb]
    constructor
    · intro h; exact uw_comb_eq h2 hd h
    · rintro ⟨hU, hW⟩; rw [hU, hW]
  -- Now prove the main equivalence!
  constructor
  · intro hRB
    have ⟨e1U, e1W⟩ := hRB_UU.mp (hRB U U)
    have ⟨e2U, e2W⟩ := hRB_WW.mp (hRB W W)
    have ⟨e3U, e3W⟩ := hRB_UW.mp (hRB U W)
    exact ⟨e1U, e1W, e2U, e2W, e3U, e3W⟩
  · intro hEq x y
    have hUU' := hRB_UU.mpr ⟨hEq.e1U, hEq.e1W⟩
    have hWW' := hRB_WW.mpr ⟨hEq.e2U, hEq.e2W⟩
    have hUW' := hRB_UW.mpr ⟨hEq.e3U, hEq.e3W⟩
    have hWU' : A.mul (applyMat R W) (applyMat R U) =
        applyMat R (vecAdd (vecAdd (A.mul (applyMat R W) U) (A.mul W (applyMat R U)))
          (vecScale lam (A.mul W U))) := by
      rw [evoMul_comm A (applyMat R W) (applyMat R U), hUW']
      congr 1
      rw [evoMul_comm A W U, evoMul_comm A (applyMat R W) U, evoMul_comm A W (applyMat R U)]
      funext k; unfold vecAdd
      rw [add_comm (A.mul (applyMat R U) W k) (A.mul U (applyMat R W) k)]
    -- Decompose x = x1•U + x2•W and y = y1•U + y2•W
    have hdecomp : ∀ z : Fin 2 → K,
        ∃ z1 z2 : K, z = vecAdd (vecScale z1 U) (vecScale z2 W) := by
      intro z
      refine ⟨div ((a + b) * (z fin0 + z fin1)) 2, div ((a + b) * (z fin0 - z fin1)) 2, ?_⟩
      apply vec2_ext <;> unfold vecAdd vecScale U W uVec wVec <;> dsimp [vec2, fin0, fin1]
      · rw [← right_distrib, div2_add, ← left_distrib, uw_pair_sum,
            left_distrib, div2_two_mul (h2 := h2),
            mul_comm (a + b), mul_assoc _ (a + b) d, mul_inv_cancel hp, mul_one]
      · rw [mul_neg, ← neg_mul, ← right_distrib, ← sub_def, div2_sub,
            sub_def ((a + b) * _), ← mul_neg (a + b), ← left_distrib,
            ← sub_def, uw_pair_diff, left_distrib, div2_two_mul (h2 := h2),
            mul_comm (a + b), mul_assoc _ (a + b) d, mul_inv_cancel hp, mul_one]
    rcases hdecomp x with ⟨x1, x2, rfl⟩
    rcases hdecomp y with ⟨y1, y2, rfl⟩
    -- Bilinearity of both sides in (x, y)
    have hbilin : ∀ (P : (Fin 2 → K) → (Fin 2 → K) → Prop),
        (∀ u1 u2 v, P u1 v → P u2 v → P (vecAdd u1 u2) v) →
        (∀ c u v, P u v → P (vecScale c u) v) →
        (∀ u v1 v2, P u v1 → P u v2 → P u (vecAdd v1 v2)) →
        (∀ c u v, P u v → P u (vecScale c v)) →
        P U U → P U W → P W U → P W W →
        P (vecAdd (vecScale x1 U) (vecScale x2 W)) (vecAdd (vecScale y1 U) (vecScale y2 W)) := by
      intro P hAL hSL hAR hSR h1 h2' h3 h4
      apply hAL
      · apply hSL; apply hAR
        · exact hSR _ _ _ h1
        · exact hSR _ _ _ h2'
      · apply hSL; apply hAR
        · exact hSR _ _ _ h3
        · exact hSR _ _ _ h4
    apply hbilin (fun u v => A.mul (applyMat R u) (applyMat R v) =
      applyMat R (vecAdd (vecAdd (A.mul (applyMat R u) v) (A.mul u (applyMat R v)))
        (vecScale lam (A.mul u v))))
    · intro u1 u2 v hu1 hu2
      rw [applyMat_add, evoMul_add_left, hu1, hu2, ← applyMat_add]
      congr 1
      rw [evoMul_add_left, evoMul_add_left, evoMul_add_left]
      funext k; unfold vecAdd vecScale; rw [left_distrib]
      let a1 := A.mul (applyMat R u1) v k
      let b1 := A.mul u1 (applyMat R v) k
      let c1 := lam * A.mul u1 v k
      let a2 := A.mul (applyMat R u2) v k
      let b2 := A.mul u2 (applyMat R v) k
      let c2 := lam * A.mul u2 v k
      show (a1 + b1 + c1) + (a2 + b2 + c2) = (a1 + a2) + (b1 + b2) + (c1 + c2)
      rw [add_assoc (a1 + b1) c1 (a2 + b2 + c2), ← add_assoc c1 (a2 + b2) c2,
          add_comm c1 (a2 + b2), add_assoc (a2 + b2) c1 c2, ← add_assoc (a1 + b1) (a2 + b2),
          add_assoc a1 b1 (a2 + b2), ← add_assoc b1 a2 b2, add_comm b1 a2,
          add_assoc a2 b1 b2, ← add_assoc a1 a2 (b1 + b2)]
    · intro c u v hu
      rw [applyMat_scale, evoMul_scale_left, hu, ← applyMat_scale]
      congr 1
      rw [evoMul_scale_left, evoMul_scale_left, evoMul_scale_left]
      funext k; unfold vecAdd vecScale
      rw [left_distrib, left_distrib, ← mul_assoc c lam, mul_comm c lam, mul_assoc lam c]
    · intro u v1 v2 hv1 hv2
      rw [applyMat_add, evoMul_comm A (applyMat R u), evoMul_add_left,
          evoMul_comm A (applyMat R v1), evoMul_comm A (applyMat R v2), hv1, hv2, ← applyMat_add]
      congr 1
      rw [evoMul_comm A (applyMat R u) (vecAdd v1 v2), evoMul_add_left,
          evoMul_comm A v1 (applyMat R u), evoMul_comm A v2 (applyMat R u),
          evoMul_comm A u (vecAdd (applyMat R v1) (applyMat R v2)), evoMul_add_left,
          evoMul_comm A (applyMat R v1) u, evoMul_comm A (applyMat R v2) u,
          evoMul_comm A u (vecAdd v1 v2), evoMul_add_left, evoMul_comm A v1 u, evoMul_comm A v2 u]
      funext k; unfold vecAdd vecScale; rw [left_distrib]
      let a1 := A.mul (applyMat R u) v1 k
      let b1 := A.mul u (applyMat R v1) k
      let c1 := lam * A.mul u v1 k
      let a2 := A.mul (applyMat R u) v2 k
      let b2 := A.mul u (applyMat R v2) k
      let c2 := lam * A.mul u v2 k
      show (a1 + b1 + c1) + (a2 + b2 + c2) = (a1 + a2) + (b1 + b2) + (c1 + c2)
      rw [add_assoc (a1 + b1) c1 (a2 + b2 + c2), ← add_assoc c1 (a2 + b2) c2,
          add_comm c1 (a2 + b2), add_assoc (a2 + b2) c1 c2, ← add_assoc (a1 + b1) (a2 + b2),
          add_assoc a1 b1 (a2 + b2), ← add_assoc b1 a2 b2, add_comm b1 a2,
          add_assoc a2 b1 b2, ← add_assoc a1 a2 (b1 + b2)]
    · intro c u v hv
      rw [applyMat_scale, evoMul_comm A (applyMat R u), evoMul_scale_left,
          evoMul_comm A (applyMat R v), hv, ← applyMat_scale]
      congr 1
      rw [evoMul_comm A (applyMat R u) (vecScale c v), evoMul_scale_left, evoMul_comm A v (applyMat R u),
          evoMul_comm A u (vecScale c (applyMat R v)), evoMul_scale_left, evoMul_comm A (applyMat R v) u,
          evoMul_comm A u (vecScale c v), evoMul_scale_left, evoMul_comm A v u]
      funext k; unfold vecAdd vecScale
      rw [left_distrib, left_distrib, ← mul_assoc c lam, mul_comm c lam, mul_assoc lam c]
    · exact hUU'
    · exact hUW'
    · exact hWU'
    · exact hWW'

/-! ### Complete Algebraic Solution of `UWEqs` for All `γ ∉ {0, 1, -1}` and All `lam : K` -/

/-- Helper: `(2*s + lam) * q = 0` from `e2W`. -/
theorem UWEqs.eq_2W_zero {γ lam p q r s : K} (h : UWEqs γ lam p q r s) :
    (2 * s + lam) * q = 0 := by
  have h1 : 0 + 2 * γ * r * s = (2 * s + lam) * q + 2 * γ * r * s := by
    rw [zero_add]; exact h.e2W
  exact (add_right_cancel h1).symm

/-- Case `q = 0` reduction of `UWEqs`. -/
theorem UWEqs.case_q_zero {γ lam p r s : K} (hγ0 : γ ≠ 0) (h : UWEqs γ lam p 0 r s) :
    (p = 0 ∨ p = -lam) ∧ (s = 0 ∨ s = -lam) ∧ (p + s + lam) * r = 0 ∧
    (2 * γ - 1) * (r * r) = s * s - (2 * s + lam) * p := by
  have hp : p = 0 ∨ p = -lam := by
    have h1 := h.e1U
    rw [mul_zero, add_zero, mul_zero, zero_mul, add_zero, right_distrib, two_mul, right_distrib] at h1
    -- p*p = (p*p + p*p) + lam*p => 0 = p*p + lam*p = p*(p + lam)
    have h2 : p * p + 0 = p * p + (p * p + lam * p) := by
      rw [add_zero, ← add_assoc]; exact h1
    have h3 : p * (p + lam) = 0 := by
      rw [left_distrib, mul_comm p lam]
      exact (add_left_cancel h2).symm
    rcases mul_eq_zero h3 with h0 | hl
    · exact Or.inl h0
    · exact Or.inr (neg_eq_of_add_eq_zero (by rw [add_comm]; exact hl)).symm
  have hs : s = 0 ∨ s = -lam := by
    have h1 := h.e3W
    rw [zero_mul, add_zero, mul_zero, zero_add, left_distrib, left_distrib, right_distrib, right_distrib] at h1
    have h2 : γ * (p * s) + 0 = γ * (p * s) + (γ * s * s + γ * lam * s) := by
      rw [mul_assoc γ p s] at h1
      rw [add_zero, ← add_assoc]; exact h1
    have h3 : γ * (s * (s + lam)) = 0 := by
      rw [left_distrib, left_distrib, ← mul_assoc γ s s, ← mul_assoc γ s lam, mul_comm (γ * s) lam,
          ← mul_assoc lam γ s, mul_comm lam γ]
      exact (add_left_cancel h2).symm
    rcases mul_eq_zero h3 with hγ | hsl
    · exact absurd hγ hγ0
    · rcases mul_eq_zero hsl with h0 | hl
      · exact Or.inl h0
      · exact Or.inr (neg_eq_of_add_eq_zero (by rw [add_comm]; exact hl)).symm
  have hr : (p + s + lam) * r = 0 := by
    have h1 := h.e3U
    rw [zero_mul, add_zero, zero_add, mul_comm r p] at h1
    have h2 : p * r + 0 = p * r + γ * (p + s + lam) * r := by
      rw [add_zero]; exact h1
    have h3 : γ * ((p + s + lam) * r) = 0 := by
      rw [← mul_assoc]; exact (add_left_cancel h2).symm
    rcases mul_eq_zero h3 with hγ | hpr
    · exact absurd hγ hγ0
    · exact hpr
  have h2u : (2 * γ - 1) * (r * r) = s * s - (2 * s + lam) * p := by
    have h1 := h.e2U
    apply eq_of_sub_eq_zero
    rw [sub_def, sub_def, sub_def, right_distrib, neg_one_mul, neg_add, neg_neg]
    have hsum : (2 * s + lam) * p + 2 * γ * (r * r) + (-(r * r) + -(s * s)) = 0 := by
      rw [← h1, ← neg_add (r * r) (s * s), add_neg_cancel]
    calc 2 * γ * (r * r) + -(r * r) + (-(s * s) + (2 * s + lam) * p)
        = (2 * s + lam) * p + 2 * γ * (r * r) + (-(r * r) + -(s * s)) := by
          rw [add_comm (-(s * s)) ((2 * s + lam) * p),
              ← add_assoc (2 * γ * (r * r) + -(r * r)) ((2 * s + lam) * p),
              add_comm (2 * γ * (r * r) + -(r * r)) ((2 * s + lam) * p),
              ← add_assoc ((2 * s + lam) * p) (2 * γ * (r * r)) (-(r * r)),
              add_assoc ((2 * s + lam) * p + 2 * γ * (r * r)) (-(r * r)) (-(s * s))]
      _ = 0 := hsum
  exact ⟨hp, hs, hr, h2u⟩

/-- Case `q ≠ 0` reduction of `UWEqs`. -/
theorem UWEqs.case_q_ne_zero {γ lam p q r s : K}
    (h2 : (2 : K) ≠ 0) (hγ1 : γ ≠ 1) (hγm1 : γ ≠ -1) (hq : q ≠ 0)
    (h : UWEqs γ lam p q r s) :
    p = -div lam 2 ∧ s = -div lam 2 ∧
    (2 * γ - 1) * (r * r) = div lam 2 * div lam 2 ∧
    q * r = div lam 2 * div lam 2 ∧
    q * q = (2 * γ - 1) * (div lam 2 * div lam 2) := by
  have h2s : 2 * s + lam = 0 := by
    rcases mul_eq_zero h.eq_2W_zero with h0 | hq0
    · exact h0
    · exact absurd hq0 hq
  have hs : s = -div lam 2 := by
    apply mul_left_cancel h2
    rw [mul_neg, div_mul_cancel h2]
    exact (neg_eq_of_add_eq_zero (by rw [add_comm]; exact h2s)).symm
  have hp : p = -div lam 2 := by
    have h1 := h.e1W
    have h1' : (2 * γ * p) * q = ((2 * p + lam) + 2 * γ * s) * q := by
      rw [right_distrib (2 * p + lam) (2 * γ * s) q,
          mul_assoc (2 * γ) s q, mul_comm s q, ← mul_assoc (2 * γ) q s]
      exact h1
    have hcancel := mul_right_cancel hq h1'
    have h2s_neg : 2 * s = -lam := (neg_eq_of_add_eq_zero (by rw [add_comm]; exact h2s)).symm
    have h2γs : 2 * γ * s = -(γ * lam) := by
      rw [mul_assoc 2 γ s, mul_comm γ s, ← mul_assoc 2 s γ, h2s_neg, neg_mul, mul_comm lam γ]
    rw [h2γs] at hcancel
    have hfac : (γ - 1) * (2 * p + lam) = 0 := by
      rw [sub_def, right_distrib, left_distrib, neg_one_mul, neg_add,
          ← mul_assoc γ 2 p, mul_comm γ 2, hcancel]
      rw [add_assoc (2 * p + lam) (-(γ * lam)) (γ * lam), neg_add_cancel, add_zero,
          ← neg_add (2 * p) lam, add_neg_cancel]
    rcases mul_eq_zero hfac with hγ1' | h2p
    · exact absurd (eq_of_sub_eq_zero hγ1') hγ1
    · apply mul_left_cancel h2
      rw [mul_neg, div_mul_cancel h2]
      exact (neg_eq_of_add_eq_zero (by rw [add_comm]; exact h2p)).symm
  have hrr : (2 * γ - 1) * (r * r) = div lam 2 * div lam 2 := by
    have h1 := h.e2U
    rw [h2s, zero_mul, zero_add] at h1
    have hss : s * s = div lam 2 * div lam 2 := by rw [hs, neg_mul_neg]
    rw [hss] at h1
    rw [sub_def, right_distrib, neg_one_mul]
    have h2' : 2 * γ * (r * r) + -(r * r) = div lam 2 * div lam 2 := by
      rw [← h1, add_comm (r * r), add_assoc, add_neg_cancel, add_zero]
    exact h2'
  have h1u : q * q = -(div lam 2 * div lam 2) + 2 * γ * q * r := by
    have h1 := h.e1U
    have h2pl : 2 * p + lam = 0 := by rw [hp, ← hs]; exact h2s
    rw [h2pl, zero_mul, zero_add] at h1
    have hpp : p * p = div lam 2 * div lam 2 := by rw [hp, neg_mul_neg]
    rw [hpp] at h1
    have h2' : (div lam 2 * div lam 2) + q * q + -(div lam 2 * div lam 2) =
        2 * γ * q * r + -(div lam 2 * div lam 2) := congrArg (fun z => z + -(div lam 2 * div lam 2)) h1
    rw [add_comm (div lam 2 * div lam 2) (q * q), add_assoc, add_neg_cancel, add_zero, add_comm] at h2'
    exact h2'
  have h3w : q * q = (γ - 1) * (q * r) + γ * (div lam 2 * div lam 2) := by
    have h1 := h.e3W
    have hpsl : p + s + lam = 0 := by rw [hp, ← hs, ← two_mul]; exact h2s
    rw [hpsl, mul_zero, zero_mul, add_zero, right_distrib, left_distrib] at h1
    have hps : p * s = div lam 2 * div lam 2 := by rw [hp, hs, neg_mul_neg]
    rw [hps] at h1
    have h2' : q * q + r * q + -(r * q) = γ * (div lam 2 * div lam 2) + γ * (q * r) + -(r * q) :=
      congrArg (fun z => z + -(r * q)) h1.symm
    rw [add_assoc (q * q), add_neg_cancel, add_zero] at h2'
    rw [h2', add_assoc, mul_comm r q, add_comm (γ * (div lam 2 * div lam 2)),
        sub_def, right_distrib, neg_one_mul]
  have hqr : q * r = div lam 2 * div lam 2 := by
    have heq : -(div lam 2 * div lam 2) + 2 * γ * q * r =
        (γ - 1) * (q * r) + γ * (div lam 2 * div lam 2) := h1u.symm.trans h3w
    have hfac : (γ + 1) * (q * r) = (γ + 1) * (div lam 2 * div lam 2) := by
      have hL : 2 * γ * q * r + -((γ - 1) * (q * r)) = (γ + 1) * (q * r) := by
        rw [mul_assoc (2 * γ) q r, sub_def, right_distrib, neg_one_mul, neg_add, neg_neg,
            mul_assoc 2 γ (q * r), two_mul (γ * (q * r)),
            add_assoc (γ * (q * r)) (γ * (q * r)), ← add_assoc (γ * (q * r)) (-(γ * (q * r))),
            add_neg_cancel, zero_add, right_distrib, one_mul]
      have hR : γ * (div lam 2 * div lam 2) + (div lam 2 * div lam 2) =
          (γ + 1) * (div lam 2 * div lam 2) := by
        rw [right_distrib, one_mul]
      rw [← hL, ← hR]
      have hadd := congrArg (fun z => z + (-((γ - 1) * (q * r)) + (div lam 2 * div lam 2))) heq
      let A := div lam 2 * div lam 2
      let B := 2 * γ * q * r
      let C := (γ - 1) * (q * r)
      let D := γ * (div lam 2 * div lam 2)
      have hLh : (-A + B) + (-C + A) = B + (-C) := by
        rw [add_comm (-A) B, add_assoc B (-A) (-C + A), add_comm (-C) A,
            ← add_assoc (-A) A (-C), neg_add_cancel, zero_add]
      have hRh : (C + D) + (-C + A) = D + A := by
        rw [add_assoc C D (-C + A), ← add_assoc D (-C) A, add_comm D (-C),
            add_assoc (-C) D A, ← add_assoc C (-C) (D + A), add_neg_cancel, zero_add]
      change (-A + B) + (-C + A) = (C + D) + (-C + A) at hadd
      rw [hLh, hRh] at hadd
      exact hadd
    have hγp1 : γ + 1 ≠ 0 := by
      intro h0
      apply hγm1
      exact (neg_eq_of_add_eq_zero (by rw [add_comm]; exact h0)).symm
    exact mul_left_cancel hγp1 hfac
  have hqq : q * q = (2 * γ - 1) * (div lam 2 * div lam 2) := by
    rw [h1u, mul_assoc (2 * γ) q r, hqr, sub_def, right_distrib, neg_one_mul, add_comm]
  exact ⟨hp, hs, hrr, hqr, hqq⟩

theorem symEvo_gamma_ne {a b : K} (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : a + b ≠ 0) (hm : a - b ≠ 0) :
    let γ := (a - b) * Field.inv (a + b)
    γ ≠ 0 ∧ γ ≠ 1 ∧ γ ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact mul_ne_zero hm (by
      intro h0; have := mul_inv_cancel hp; rw [h0, mul_zero] at this; exact zero_ne_one this)
  · intro h1
    have h2eq : (a - b) * Field.inv (a + b) * (a + b) = 1 * (a + b) := congrArg (fun z => z * (a + b)) h1
    rw [mul_assoc, inv_mul_cancel hp, mul_one, one_mul, sub_def] at h2eq
    have hbb : (-b) = b := add_left_cancel h2eq
    have h2b : 2 * b = 0 := by
      have h0 : (-b) + b = 0 := neg_add_cancel b
      rw [hbb, ← two_mul] at h0; exact h0
    rcases mul_eq_zero h2b with h20 | hb0; exact h2 h20; exact hb hb0
  · intro h1
    have h2eq : (a - b) * Field.inv (a + b) * (a + b) = (-1) * (a + b) := congrArg (fun z => z * (a + b)) h1
    rw [mul_assoc, inv_mul_cancel hp, mul_one, neg_one_mul, neg_add, sub_def] at h2eq
    have haa : a = -a := add_right_cancel h2eq
    have h2a : 2 * a = 0 := by
      have h0 : (-a) + a = 0 := neg_add_cancel a
      rw [← haa, ← two_mul] at h0; exact h0
    rcases mul_eq_zero h2a with h20 | ha0; exact h2 h20; exact ha ha0

theorem matFromUW_zero : matFromUW (0 : K) 0 0 0 = matZero := by
  apply mat2_ext <;> unfold matFromUW matZero <;> dsimp [mat2, fin0, fin1]
  · rw [zero_add, zero_add, zero_add]; exact zero_mul _
  · rw [zero_add, sub_zero, sub_zero]; exact zero_mul _
  · rw [sub_zero, add_zero, sub_zero]; exact zero_mul _
  · rw [sub_zero, sub_zero, add_zero]; exact zero_mul _

/-- Theorem 2A (Weight 0 complete classification for symmetric `K_2^o` family):
    For `symEvo a b` with `a, b, a+b, a-b ≠ 0` (`char K ≠ 2`):
    - if `2*γ = 1` (i.e. `a = 3*b`), `RB_0(symEvo a b)` is the exact 1D line `{ t • [[1,-1],[1,-1]] }`;
    - if `2*γ ≠ 1` (i.e. `a ≠ 3*b`), `RB_0(symEvo a b) = { 0 }`. -/
theorem symEvo_weight0_classification_line {a b : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hp : a + b ≠ 0) (hm : a - b ≠ 0)
    (hγhalf : 2 * ((a - b) * Field.inv (a + b)) = 1) (Rmat : Fin 2 → Fin 2 → K) :
    IsRotaBaxter (symEvo a b) 0 Rmat ↔
      ∃ t : K, Rmat = matScale t (mat2 1 (-1) 1 (-1)) := by
  have ⟨hγ0, hγ1, hγm1⟩ := symEvo_gamma_ne h2 ha hb hp hm
  constructor
  · intro hRB
    rw [← matFromUW_toUW h2 Rmat, symEvo_isRotaBaxter_iff_UWEqs h2 hp] at hRB
    by_cases hq : toQ Rmat = 0
    · rw [hq] at hRB
      have ⟨hp0, hs0, _, _⟩ := hRB.case_q_zero hγ0
      have hpz : toP Rmat = 0 := by rcases hp0 with h0 | h0; exact h0; rw [neg_zero] at h0; exact h0
      have hsz : toS Rmat = 0 := by rcases hs0 with h0 | h0; exact h0; rw [neg_zero] at h0; exact h0
      let r0 := toR Rmat
      refine ⟨div r0 2, ?_⟩
      have htmp : Rmat = matFromUW 0 0 r0 0 := by
        have h1 := (matFromUW_toUW h2 Rmat).symm
        rw [hpz, hq, hsz] at h1
        exact h1
      rw [htmp]
      apply mat2_ext <;> unfold matFromUW matScale <;> dsimp [mat2, fin0, fin1]
      · rw [zero_add, zero_add, add_zero, mul_one]
      · rw [zero_add, zero_sub, sub_zero, mul_neg, mul_one]; unfold div; rw [neg_mul]
      · rw [sub_zero, sub_zero, zero_add, mul_one]
      · rw [sub_zero, zero_sub, add_zero, mul_neg, mul_one]; unfold div; rw [neg_mul]
    · exfalso
      have ⟨_, _, _, _, hqq⟩ := hRB.case_q_ne_zero h2 hγ1 hγm1 hq
      have h0 : div (0 : K) 2 = 0 := zero_mul _
      rw [h0, mul_zero, mul_zero] at hqq
      exact hq (eq_zero_of_mul_self_eq_zero hqq)
  · rintro ⟨t, rfl⟩
    have hmat : matScale t (mat2 1 (-1) 1 (-1)) = matFromUW 0 0 (2 * t) 0 := by
      apply mat2_ext <;> unfold matFromUW matScale <;> dsimp [mat2, fin0, fin1]
      · rw [zero_add, zero_add, add_zero, mul_one, two_mul, div2_two_mul (h2 := h2)]
      · rw [zero_add, zero_sub, sub_zero, mul_neg, mul_one, two_mul, neg_add, div2_two_mul (h2 := h2)]
      · rw [sub_zero, sub_zero, zero_add, mul_one, two_mul, div2_two_mul (h2 := h2)]
      · rw [sub_zero, zero_sub, add_zero, mul_neg, mul_one, two_mul, neg_add, div2_two_mul (h2 := h2)]
    rw [hmat, symEvo_isRotaBaxter_iff_UWEqs h2 hp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [zero_mul, add_zero, mul_zero, mul_zero, zero_mul, add_zero]
    · rw [mul_zero, mul_zero, add_zero]
    · rw [zero_mul, add_zero, mul_zero, zero_add, hγhalf, one_mul]
    · rw [mul_zero, mul_zero, zero_add]
    · rw [zero_mul, zero_mul, add_zero, zero_add, zero_add, mul_zero, mul_zero, zero_mul, add_zero]
    · rw [zero_mul, zero_mul, add_zero, mul_zero, mul_zero, mul_zero, add_zero]

theorem symEvo_weight0_classification_trivial {a b : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hp : a + b ≠ 0) (hm : a - b ≠ 0)
    (hγne : 2 * ((a - b) * Field.inv (a + b)) ≠ 1) (Rmat : Fin 2 → Fin 2 → K) :
    IsRotaBaxter (symEvo a b) 0 Rmat ↔ Rmat = matZero := by
  have ⟨hγ0, hγ1, hγm1⟩ := symEvo_gamma_ne h2 ha hb hp hm
  constructor
  · intro hRB
    rw [← matFromUW_toUW h2 Rmat, symEvo_isRotaBaxter_iff_UWEqs h2 hp] at hRB
    by_cases hq : toQ Rmat = 0
    · rw [hq] at hRB
      have ⟨hp0, hs0, _, h2u⟩ := hRB.case_q_zero hγ0
      have hpz : toP Rmat = 0 := by rcases hp0 with h0 | h0; exact h0; rw [neg_zero] at h0; exact h0
      have hsz : toS Rmat = 0 := by rcases hs0 with h0 | h0; exact h0; rw [neg_zero] at h0; exact h0
      rw [hpz, hsz, zero_mul, mul_zero, sub_zero] at h2u
      have h2γ1 : 2 * ((a - b) * Field.inv (a + b)) - 1 ≠ 0 := fun h0 => hγne (eq_of_sub_eq_zero h0)
      have hrz : toR Rmat = 0 := by
        rcases mul_eq_zero h2u with h1 | h2'
        · exact absurd h1 h2γ1
        · exact eq_zero_of_mul_self_eq_zero h2'
      rw [← matFromUW_toUW h2 Rmat, hpz, hq, hrz, hsz]
      exact matFromUW_zero
    · exfalso
      have ⟨_, _, _, _, hqq⟩ := hRB.case_q_ne_zero h2 hγ1 hγm1 hq
      have h0 : div (0 : K) 2 = 0 := zero_mul _
      rw [h0, mul_zero, mul_zero] at hqq
      exact hq (eq_zero_of_mul_self_eq_zero hqq)
  · rintro rfl
    exact isRotaBaxter_zero _ _

/-- Theorem 2B (Nonzero weight `lam ≠ 0`, `2*γ = 1` case — e.g. `A(3, 1)`):
    Over ANY field of `char K ≠ 2`, `RB_lam(symEvo a b) = { 0, -lam • I }` (exact size 2)! -/
theorem symEvo_nonzero_weight_size2 {a b lam : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hp : a + b ≠ 0) (hm : a - b ≠ 0)
    (hγhalf : 2 * ((a - b) * Field.inv (a + b)) = 1) (hlam : lam ≠ 0)
    (Rmat : Fin 2 → Fin 2 → K) :
    IsRotaBaxter (symEvo a b) lam Rmat ↔
      Rmat = matZero ∨ Rmat = matScale (-lam) matId := by
  have ⟨hγ0, hγ1, hγm1⟩ := symEvo_gamma_ne h2 ha hb hp hm
  have h2γ_sub : 2 * ((a - b) * Field.inv (a + b)) - 1 = 0 := sub_eq_zero_of_eq hγhalf
  constructor
  · intro hRB
    rw [← matFromUW_toUW h2 Rmat, symEvo_isRotaBaxter_iff_UWEqs h2 hp] at hRB
    by_cases hq : toQ Rmat = 0
    · rw [hq] at hRB
      have ⟨hp0, hs0, hpr, h2u⟩ := hRB.case_q_zero hγ0
      rw [h2γ_sub, zero_mul] at h2u
      rcases hp0 with hpz | hpl <;> rcases hs0 with hsz | hsl
      · rw [hpz, hsz, zero_add, zero_add] at hpr
        rcases mul_eq_zero hpr with hl0 | hrz
        · exact absurd hl0 hlam
        · left
          rw [← matFromUW_toUW h2 Rmat, hpz, hq, hrz, hsz]
          exact matFromUW_zero
      · exfalso
        rw [hpz, hsl, mul_zero, sub_zero, neg_mul_neg] at h2u
        exact hlam (eq_zero_of_mul_self_eq_zero h2u.symm)
      · exfalso
        rw [hpl, hsz, mul_zero, mul_zero, zero_add, zero_sub, mul_neg, neg_neg] at h2u
        exact hlam (eq_zero_of_mul_self_eq_zero h2u.symm)
      · rw [hpl, hsl, add_assoc, neg_add_cancel, add_zero] at hpr
        rcases mul_eq_zero hpr with hl0 | hrz
        · exact absurd (neg_eq_zero_iff.mp hl0) hlam
        · right
          rw [← matFromUW_toUW h2 Rmat, hpl, hq, hrz, hsl]
          apply mat2_ext <;> unfold matFromUW matScale matId <;> dsimp [mat2, fin0, fin1]
          · rw [add_zero, add_zero, div2_two_mul (h2 := h2), mul_one]
          · rw [add_zero, sub_zero, sub_self, mul_zero]; exact zero_mul _
          · rw [sub_zero, add_zero, sub_self, mul_zero]; exact zero_mul _
          · rw [sub_zero, sub_zero, div2_two_mul (h2 := h2), mul_one]
    · exfalso
      have ⟨_, _, hrr, _, _⟩ := hRB.case_q_ne_zero h2 hγ1 hγm1 hq
      rw [h2γ_sub, zero_mul] at hrr
      have hdiv0 := eq_zero_of_mul_self_eq_zero hrr.symm
      have hl0 : lam = 0 := by
        have := congrArg (fun z => (2 : K) * z) hdiv0
        rw [div_mul_cancel h2, mul_zero] at this
        exact this
      exact hlam hl0
  · rintro (rfl | rfl)
    · exact isRotaBaxter_zero _ _
    · exact isRotaBaxter_neg_lam_id _ _

/-- The 8 explicit Rota-Baxter operators of weight `lam` on `symEvo a b` when `2*γ - 1 = c^2` (`c ≠ 0`). -/
def symRB8 (lam c : K) : Fin 8 → Fin 2 → Fin 2 → K
  | ⟨0, _⟩ => matZero
  | ⟨1, _⟩ => matScale (-lam) matId
  | ⟨2, _⟩ => matFromUW 0 0 (div lam c) (-lam)
  | ⟨3, _⟩ => matFromUW 0 0 (-div lam c) (-lam)
  | ⟨4, _⟩ => matFromUW (-lam) 0 (div lam c) 0
  | ⟨5, _⟩ => matFromUW (-lam) 0 (-div lam c) 0
  | ⟨6, _⟩ => matFromUW (-div lam 2) (div (c * lam) 2) (div lam (2 * c)) (-div lam 2)
  | ⟨7, _⟩ => matFromUW (-div lam 2) (-div (c * lam) 2) (-div lam (2 * c)) (-div lam 2)

/-- Helper: `matFromUW` is injective when `2 ≠ 0`. -/
theorem matFromUW_injective {h2 : (2 : K) ≠ 0} {p1 q1 r1 s1 p2 q2 r2 s2 : K}
    (h : matFromUW p1 q1 r1 s1 = matFromUW p2 q2 r2 s2) :
    p1 = p2 ∧ q1 = q2 ∧ r1 = r2 ∧ s1 = s2 := by
  have hU : applyMat (matFromUW p1 q1 r1 s1) (uVec 1) = applyMat (matFromUW p2 q2 r2 s2) (uVec 1) := by
    rw [h]
  have hW : applyMat (matFromUW p1 q1 r1 s1) (wVec 1) = applyMat (matFromUW p2 q2 r2 s2) (wVec 1) := by
    rw [h]
  rw [matFromUW_apply_U h2, matFromUW_apply_U h2] at hU
  rw [matFromUW_apply_W h2, matFromUW_apply_W h2] at hW
  have h10 : (1 : K) ≠ 0 := zero_ne_one.symm
  have ⟨hp, hq⟩ := uw_comb_eq h2 h10 hU
  have ⟨hr, hs⟩ := uw_comb_eq h2 h10 hW
  exact ⟨hp, hq, hr, hs⟩

/-- Theorem 2C (Nonzero weight `lam ≠ 0`, `2*γ - 1 = c^2` with `c ≠ 0` — e.g. `A(3, -2)` with `c = 3`):
    `RB_lam(symEvo a b)` consists of EXACTLY the 8 pairwise distinct operators `symRB8 lam c`! -/
theorem symEvo_nonzero_weight_size8 {a b lam c : K}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hp : a + b ≠ 0) (hm : a - b ≠ 0)
    (hc : c ≠ 0) (hlam : lam ≠ 0)
    (hsq : 2 * ((a - b) * Field.inv (a + b)) - 1 = c * c) :
    (∀ Rmat : Fin 2 → Fin 2 → K,
      IsRotaBaxter (symEvo a b) lam Rmat ↔ ∃ idx : Fin 8, Rmat = symRB8 lam c idx) ∧
    (∀ i j : Fin 8, symRB8 lam c i = symRB8 lam c j → i = j) := by
  have ⟨hγ0, hγ1, hγm1⟩ := symEvo_gamma_ne h2 ha hb hp hm
  let γ := (a - b) * Field.inv (a + b)
  have h2γ_eq : 2 * γ = c * c + 1 := by
    apply eq_of_sub_eq_zero
    rw [sub_def, neg_add, ← add_assoc, add_comm (2 * γ) (-(c * c)),
        add_assoc (-(c * c)), ← sub_def (2 * γ) 1, hsq, neg_add_cancel]
  have h2c : 2 * c ≠ 0 := mul_ne_zero h2 hc
  have hzero_uw : matZero (K := K) (n := 2) = matFromUW 0 0 0 0 := matFromUW_zero.symm
  have hnid_uw : matScale (-lam) (matId (K := K) (n := 2)) = matFromUW (-lam) 0 0 (-lam) := by
    apply mat2_ext <;> unfold matFromUW matScale matId <;> dsimp [mat2, fin0, fin1]
    · rw [add_zero, add_zero, div2_two_mul (h2 := h2), mul_one]
    · rw [add_zero, sub_zero, sub_self, mul_zero]; exact (zero_mul _).symm
    · rw [sub_zero, add_zero, sub_self, mul_zero]; exact (zero_mul _).symm
    · rw [sub_zero, sub_zero, div2_two_mul (h2 := h2), mul_one]
  -- Helper: check UWEqs for cases 2..7
  have hcheck_q0 : ∀ (p r s : K),
      (p = 0 ∧ s = -lam ∨ p = -lam ∧ s = 0) →
      (r = div lam c ∨ r = -div lam c) →
      UWEqs γ lam p 0 r s := by
    intro p r s hps hr
    have hrr : c * c * (r * r) = lam * lam := by
      rcases hr with rfl | rfl
      · rw [mul_assoc c c, ← mul_assoc c (div lam c), div_mul_cancel hc,
            ← mul_assoc c lam, mul_comm c lam, mul_assoc lam c, div_mul_cancel hc]
      · rw [neg_mul_neg, mul_assoc c c, ← mul_assoc c (div lam c), div_mul_cancel hc,
            ← mul_assoc c lam, mul_comm c lam, mul_assoc lam c, div_mul_cancel hc]
    have h2γrr : 2 * γ * (r * r) = lam * lam + r * r := by
      rw [h2γ_eq, right_distrib, one_mul, hrr]
    rcases hps with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [zero_mul, add_zero, mul_zero, mul_zero, zero_mul, add_zero]
      · rw [mul_zero, mul_zero, mul_zero, zero_mul, add_zero]
      · rw [mul_zero, zero_add, neg_mul_neg, h2γrr, add_comm]
      · rw [mul_zero, zero_add]
      · rw [zero_mul, zero_mul, add_zero, zero_add, mul_zero, zero_add, zero_add,
            neg_add_cancel, mul_zero, zero_mul]
      · rw [zero_mul, zero_mul, add_zero, mul_zero, mul_zero, zero_add,
            zero_add, neg_add_cancel, mul_zero, zero_mul]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [mul_zero, add_zero, mul_zero, zero_mul, add_zero,
            two_mul, add_assoc (-lam) (-lam) lam, neg_add_cancel, add_zero]
      · rw [mul_zero, mul_zero, mul_zero, add_zero]
      · rw [zero_mul, add_zero, mul_zero, zero_add, h2γrr,
            mul_neg, ← add_assoc, neg_add_cancel, zero_add]
      · rw [mul_zero, mul_zero, zero_add]
      · rw [zero_mul, add_zero, zero_add, mul_comm r (-lam),
            add_zero, neg_add_cancel, mul_zero, zero_mul, add_zero]
      · rw [mul_zero, zero_mul, add_zero, mul_zero, mul_zero, add_zero, mul_zero, add_zero]
  have hcheck_qne : ∀ (sgn : K), sgn * sgn = 1 →
      UWEqs γ lam (-div lam 2) (sgn * div (c * lam) 2) (sgn * div lam (2 * c)) (-div lam 2) := by
    intro sgn hsgn
    let p := -div lam 2
    let q := sgn * div (c * lam) 2
    let r := sgn * div lam (2 * c)
    have h2p : 2 * p + lam = 0 := by
      show 2 * (-div lam 2) + lam = 0
      rw [mul_neg, div_mul_cancel h2, neg_add_cancel]
    have hpp : p * p = div lam 2 * div lam 2 := neg_mul_neg _ _
    have h22_prod : ∀ x y : K, (2 * 2) * (x * y) = (2 * x) * (2 * y) := by
      intro x y
      rw [mul_assoc 2 2 (x * y), ← mul_assoc 2 x y, mul_comm 2 x,
          mul_assoc x 2 y, ← mul_assoc 2 x (2 * y), mul_comm 2 x]
    have h22c_prod : ∀ x y : K, (2 * (2 * c)) * (x * y) = (2 * x) * ((2 * c) * y) := by
      intro x y
      rw [mul_assoc 2 (2 * c) (x * y), ← mul_assoc (2 * c) x y, mul_comm (2 * c) x,
          mul_assoc x (2 * c) y, ← mul_assoc 2 x ((2 * c) * y)]
    have hsgn_prod : ∀ x y : K, (sgn * x) * (sgn * y) = (sgn * sgn) * (x * y) := by
      intro x y
      rw [mul_assoc sgn x (sgn * y), ← mul_assoc x sgn y, mul_comm x sgn,
          mul_assoc sgn x y, ← mul_assoc sgn sgn (x * y)]
    have hqr : q * r = div lam 2 * div lam 2 := by
      show (sgn * div (c * lam) 2) * (sgn * div lam (2 * c)) = div lam 2 * div lam 2
      rw [hsgn_prod, hsgn, one_mul]
      apply mul_left_cancel (mul_ne_zero h2 h2c)
      rw [h22c_prod, div_mul_cancel h2, div_mul_cancel h2c]
      have hR : (2 * (2 * c)) * (div lam 2 * div lam 2) = c * lam * lam := by
        have h1 : 2 * (2 * c) = c * (2 * 2) := by
          rw [mul_comm (2 : K) c, ← mul_assoc 2 c 2, mul_comm 2 c, mul_assoc c 2 2]
        rw [h1, mul_assoc c (2 * 2), h22_prod, div_mul_cancel h2, mul_assoc]
      exact hR.symm
    have hqq : q * q = c * c * (div lam 2 * div lam 2) := by
      show (sgn * div (c * lam) 2) * (sgn * div (c * lam) 2) = c * c * (div lam 2 * div lam 2)
      rw [hsgn_prod, hsgn, one_mul]
      apply mul_left_cancel (mul_ne_zero h2 h2)
      rw [h22_prod, div_mul_cancel h2,
          ← mul_assoc (2 * 2) (c * c), mul_comm (2 * 2) (c * c), mul_assoc (c * c) (2 * 2),
          h22_prod, div_mul_cancel h2]
      rw [mul_assoc c c (lam * lam), ← mul_assoc c lam lam, mul_comm c lam,
          mul_assoc lam c lam, ← mul_assoc c lam (c * lam), mul_comm c lam]
    have hrr : c * c * (r * r) = div lam 2 * div lam 2 := by
      show c * c * ((sgn * div lam (2 * c)) * (sgn * div lam (2 * c))) = div lam 2 * div lam 2
      rw [hsgn_prod, hsgn, one_mul]
      apply mul_left_cancel (mul_ne_zero h2 h2)
      have hR : (2 * 2) * (div lam 2 * div lam 2) = lam * lam := by
        rw [h22_prod, div_mul_cancel h2]
      rw [hR, ← mul_assoc (2 * 2) (c * c)]
      have h22cc : (2 * 2) * (c * c) = (2 * c) * (2 * c) := by
        rw [h22_prod]
      have h2c_prod : ∀ x y : K, ((2 * c) * (2 * c)) * (x * y) = ((2 * c) * x) * ((2 * c) * y) := by
        intro x y
        rw [mul_assoc (2 * c) (2 * c) (x * y), ← mul_assoc (2 * c) x y, mul_comm (2 * c) x,
            mul_assoc x (2 * c) y, ← mul_assoc (2 * c) x ((2 * c) * y), mul_comm (2 * c) x]
      rw [h22cc, h2c_prod, div_mul_cancel h2c]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- e1U: p*p + q*q = (2*p+lam)*p + 2*γ*q*r
      change p * p + q * q = (2 * p + lam) * p + 2 * γ * q * r
      rw [h2p, zero_mul, zero_add, mul_assoc (2 * γ) q r, hqr, h2γ_eq, right_distrib, one_mul, hpp, hqq, add_comm]
    · -- e1W: 2*γ*p*q = (2*p+lam)*q + 2*γ*q*p
      change 2 * γ * p * q = (2 * p + lam) * q + 2 * γ * q * p
      rw [h2p, zero_mul, zero_add, mul_assoc (2 * γ) p q, mul_comm p q, ← mul_assoc (2 * γ) q p]
    · -- e2U: r*r + p*p = (2*p+lam)*p + 2*γ*(r*r)
      change r * r + p * p = (2 * p + lam) * p + 2 * γ * (r * r)
      rw [h2p, zero_mul, zero_add, h2γ_eq, right_distrib, one_mul, hpp, hrr, add_comm]
    · -- e2W: 2*γ*r*p = (2*p+lam)*q + 2*γ*r*p
      change 2 * γ * r * p = (2 * p + lam) * q + 2 * γ * r * p
      rw [h2p, zero_mul, zero_add]
    · -- e3U: p*r + q*p = (q+r)*p + γ*(p+p+lam)*r
      change p * r + q * p = (q + r) * p + γ * (p + p + lam) * r
      rw [← two_mul p, h2p, mul_zero, zero_mul, add_zero, right_distrib, mul_comm p r, add_comm]
    · -- e3W: γ*(p*p + q*r) = (q+r)*q + γ*(p+p+lam)*p
      change γ * (p * p + q * r) = (q + r) * q + γ * (p + p + lam) * p
      rw [← two_mul p, h2p, mul_zero, zero_mul, add_zero,
          hpp, hqr, ← two_mul (div lam 2 * div lam 2), ← mul_assoc γ 2, mul_comm γ 2,
          h2γ_eq, right_distrib, one_mul, right_distrib, hqq, mul_comm r q, hqr]
  -- Now prove both parts of the theorem!
  constructor
  · intro Rmat
    constructor
    · intro hRB
      rw [← matFromUW_toUW h2 Rmat, symEvo_isRotaBaxter_iff_UWEqs h2 hp] at hRB
      by_cases hq : toQ Rmat = 0
      · rw [hq] at hRB
        have ⟨hp0, hs0, hpr, h2u⟩ := hRB.case_q_zero hγ0
        rw [hsq] at h2u
        rcases hp0 with hpz | hpl <;> rcases hs0 with hsz | hsl
        · -- (0, 0) -> idx 0
          rw [hpz, hsz, zero_add, zero_add] at hpr
          rcases mul_eq_zero hpr with hl0 | hrz
          · exact absurd hl0 hlam
          · refine ⟨⟨0, by decide⟩, ?_⟩
            rw [← matFromUW_toUW h2 Rmat, hpz, hq, hrz, hsz, ← hzero_uw]; rfl
        · -- (0, -lam) -> idx 2 or 3
          rw [hpz, hsl, mul_zero, sub_zero, neg_mul_neg] at h2u
          have hsq2 : (c * toR Rmat) * (c * toR Rmat) = lam * lam := by
            rw [mul_assoc c (toR Rmat), ← mul_assoc (toR Rmat) c, mul_comm (toR Rmat) c,
                mul_assoc c (toR Rmat), ← mul_assoc c c]; exact h2u
          rcases eq_or_eq_neg_of_sq_eq hsq2 with hpos | hneg
          · have hr : toR Rmat = div lam c := by
              apply mul_left_cancel hc; rw [div_mul_cancel hc]; exact hpos
            refine ⟨⟨2, by decide⟩, ?_⟩
            rw [← matFromUW_toUW h2 Rmat, hpz, hq, hr, hsl]; rfl
          · have hr : toR Rmat = -div lam c := by
              apply mul_left_cancel hc; rw [mul_neg, div_mul_cancel hc]; exact hneg
            refine ⟨⟨3, by decide⟩, ?_⟩
            rw [← matFromUW_toUW h2 Rmat, hpz, hq, hr, hsl]; rfl
        · -- (-lam, 0) -> idx 4 or 5
          rw [hpl, hsz, mul_zero, mul_zero, zero_add, zero_sub, mul_neg, neg_neg] at h2u
          have hsq2 : (c * toR Rmat) * (c * toR Rmat) = lam * lam := by
            rw [mul_assoc c (toR Rmat), ← mul_assoc (toR Rmat) c, mul_comm (toR Rmat) c,
                mul_assoc c (toR Rmat), ← mul_assoc c c]; exact h2u
          rcases eq_or_eq_neg_of_sq_eq hsq2 with hpos | hneg
          · have hr : toR Rmat = div lam c := by
              apply mul_left_cancel hc; rw [div_mul_cancel hc]; exact hpos
            refine ⟨⟨4, by decide⟩, ?_⟩
            rw [← matFromUW_toUW h2 Rmat, hpl, hq, hr, hsz]; rfl
          · have hr : toR Rmat = -div lam c := by
              apply mul_left_cancel hc; rw [mul_neg, div_mul_cancel hc]; exact hneg
            refine ⟨⟨5, by decide⟩, ?_⟩
            rw [← matFromUW_toUW h2 Rmat, hpl, hq, hr, hsz]; rfl
        · -- (-lam, -lam) -> idx 1
          rw [hpl, hsl, add_assoc, neg_add_cancel, add_zero] at hpr
          rcases mul_eq_zero hpr with hl0 | hrz
          · exact absurd (neg_eq_zero_iff.mp hl0) hlam
          · refine ⟨⟨1, by decide⟩, ?_⟩
            rw [← matFromUW_toUW h2 Rmat, hpl, hq, hrz, hsl, ← hnid_uw]; rfl
      · -- q ≠ 0 -> idx 6 or 7
        have ⟨hpv, hsv, hrr, hqr, _⟩ := hRB.case_q_ne_zero h2 hγ1 hγm1 hq
        rw [hsq] at hrr
        have hsq2 : (c * toR Rmat) * (c * toR Rmat) = div lam 2 * div lam 2 := by
          rw [mul_assoc c (toR Rmat), ← mul_assoc (toR Rmat) c, mul_comm (toR Rmat) c,
              mul_assoc c (toR Rmat), ← mul_assoc c c]; exact hrr
        rcases eq_or_eq_neg_of_sq_eq hsq2 with hpos | hneg
        · have hr : toR Rmat = div lam (2 * c) := by
            apply mul_left_cancel h2c
            rw [div_mul_cancel h2c, mul_assoc 2 c (toR Rmat), hpos, div_mul_cancel h2]
          have hqval : toQ Rmat = div (c * lam) 2 := by
            have hrne : toR Rmat ≠ 0 := by
              intro hr0; rw [hr0, mul_zero] at hpos
              have := congrArg (fun z => (2 : K) * z) hpos
              rw [mul_zero, div_mul_cancel h2] at this; exact hlam this.symm
            apply mul_right_cancel hrne
            rw [hqr, hr]
            apply mul_left_cancel (mul_ne_zero h2 h2c)
            have hL : (2 * (2 * c)) * (div lam 2 * div lam 2) = c * (lam * lam) := by
              rw [mul_comm (2 : K) c, ← mul_assoc 2 c 2, mul_comm 2 c, mul_assoc c 2 2,
                  mul_assoc c (2 * 2), mul_assoc 2 2, ← mul_assoc 2 (div lam 2),
                  mul_comm 2 (div lam 2), mul_assoc (div lam 2) 2, ← mul_assoc 2 (div lam 2),
                  div_mul_cancel h2]
            have hR : (2 * (2 * c)) * (div (c * lam) 2 * div lam (2 * c)) = c * (lam * lam) := by
              rw [mul_assoc 2 (2 * c), ← mul_assoc (2 * c) (div (c * lam) 2),
                  mul_comm (2 * c) (div (c * lam) 2), mul_assoc (div (c * lam) 2) (2 * c),
                  ← mul_assoc 2 (div (c * lam) 2), div_mul_cancel h2, div_mul_cancel h2c, mul_assoc]
            rw [hL, hR]
          refine ⟨⟨6, by decide⟩, ?_⟩
          rw [← matFromUW_toUW h2 Rmat, hpv, hqval, hr, hsv]; rfl
        · have hr : toR Rmat = -div lam (2 * c) := by
            apply mul_left_cancel h2c
            rw [mul_neg, div_mul_cancel h2c, mul_assoc 2 c (toR Rmat), hneg, mul_neg, div_mul_cancel h2]
          have hqval : toQ Rmat = -div (c * lam) 2 := by
            have hrne : toR Rmat ≠ 0 := by
              intro hr0; rw [hr0, mul_zero] at hneg
              have := congrArg (fun z => (2 : K) * z) hneg
              rw [mul_zero, mul_neg, div_mul_cancel h2] at this
              exact hlam (neg_eq_zero_iff.mp this.symm)
            apply mul_right_cancel hrne
            rw [hqr, hr, neg_mul_neg]
            apply mul_left_cancel (mul_ne_zero h2 h2c)
            have hL : (2 * (2 * c)) * (div lam 2 * div lam 2) = c * (lam * lam) := by
              rw [mul_comm (2 : K) c, ← mul_assoc 2 c 2, mul_comm 2 c, mul_assoc c 2 2,
                  mul_assoc c (2 * 2), mul_assoc 2 2, ← mul_assoc 2 (div lam 2),
                  mul_comm 2 (div lam 2), mul_assoc (div lam 2) 2, ← mul_assoc 2 (div lam 2),
                  div_mul_cancel h2]
            have hR : (2 * (2 * c)) * (div (c * lam) 2 * div lam (2 * c)) = c * (lam * lam) := by
              rw [mul_assoc 2 (2 * c), ← mul_assoc (2 * c) (div (c * lam) 2),
                  mul_comm (2 * c) (div (c * lam) 2), mul_assoc (div (c * lam) 2) (2 * c),
                  ← mul_assoc 2 (div (c * lam) 2), div_mul_cancel h2, div_mul_cancel h2c, mul_assoc]
            rw [hL, hR]
          refine ⟨⟨7, by decide⟩, ?_⟩
          rw [← matFromUW_toUW h2 Rmat, hpv, hqval, hr, hsv]; rfl
    · rintro ⟨⟨idx, hidx⟩, rfl⟩
      match idx, hidx with
      | 0, _ => exact isRotaBaxter_zero _ _
      | 1, _ => exact isRotaBaxter_neg_lam_id _ _
      | 2, _ => exact (symEvo_isRotaBaxter_iff_UWEqs h2 hp).mpr (hcheck_q0 0 (div lam c) (-lam) (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl))
      | 3, _ => exact (symEvo_isRotaBaxter_iff_UWEqs h2 hp).mpr (hcheck_q0 0 (-div lam c) (-lam) (Or.inl ⟨rfl, rfl⟩) (Or.inr rfl))
      | 4, _ => exact (symEvo_isRotaBaxter_iff_UWEqs h2 hp).mpr (hcheck_q0 (-lam) (div lam c) 0 (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl))
      | 5, _ => exact (symEvo_isRotaBaxter_iff_UWEqs h2 hp).mpr (hcheck_q0 (-lam) (-div lam c) 0 (Or.inr ⟨rfl, rfl⟩) (Or.inr rfl))
      | 6, _ =>
        have h1 := hcheck_qne 1 (one_mul 1)
        rw [one_mul, one_mul] at h1
        exact (symEvo_isRotaBaxter_iff_UWEqs h2 hp).mpr h1
      | 7, _ =>
        have h1 := hcheck_qne (-1) (by rw [neg_mul_neg, one_mul])
        rw [neg_one_mul, neg_one_mul] at h1
        exact (symEvo_isRotaBaxter_iff_UWEqs h2 hp).mpr h1
  · -- Pairwise distinctness of the 8 matrices via injectivity of `matFromUW`
    have hdiv_lam_c : div lam c ≠ 0 := by
      intro h0; have := congrArg (fun z => c * z) h0; rw [div_mul_cancel hc, mul_zero] at this; exact hlam this
    have hdiv_lam_2 : div lam 2 ≠ 0 := by
      intro h0; have := congrArg (fun z => (2 : K) * z) h0; rw [div_mul_cancel h2, mul_zero] at this; exact hlam this
    have hdiv_clam_2 : div (c * lam) 2 ≠ 0 := by
      intro h0; have := congrArg (fun z => (2 : K) * z) h0; rw [div_mul_cancel h2, mul_zero] at this
      exact mul_ne_zero hc hlam this
    have hne_neg : ∀ x : K, x ≠ 0 → x ≠ -x := by
      intro x hx heq
      have h2x : 2 * x = 0 := by
        have h1 : x + (-x) = 0 := add_neg_cancel x
        rw [← heq, ← two_mul] at h1; exact h1
      rcases mul_eq_zero h2x with h20 | hx0; exact h2 h20; exact hx hx0
    have hne_half : -div lam 2 ≠ 0 := neg_ne_zero hdiv_lam_2
    have hne_lam_half : -lam ≠ -div lam 2 := by
      intro heq
      have h1 : 2 * (-lam) = 2 * (-div lam 2) := congrArg (fun z => (2 : K) * z) heq
      rw [mul_neg, mul_neg, div_mul_cancel h2, two_mul, neg_add] at h1
      have h2' : (-lam) + (-lam) = (-lam) + 0 := by rw [add_zero]; exact h1
      exact hlam (neg_eq_zero_iff.mp (add_left_cancel h2'))
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hne_neg_lam : (-lam : K) ≠ 0 := neg_ne_zero hlam
    dsimp [symRB8] at heq
    match i, hi, j, hj with
    | 0, _, 0, _ => rfl
    | 1, _, 1, _ => rfl
    | 2, _, 2, _ => rfl
    | 3, _, 3, _ => rfl
    | 4, _, 4, _ => rfl
    | 5, _, 5, _ => rfl
    | 6, _, 6, _ => rfl
    | 7, _, 7, _ => rfl
    | 0, _, 1, _ => exfalso; rw [hzero_uw, hnid_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1.symm
    | 0, _, 2, _ => exfalso; rw [hzero_uw] at heq; exact hdiv_lam_c (matFromUW_injective (h2 := h2) heq).2.2.1.symm
    | 0, _, 3, _ => exfalso; rw [hzero_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).2.2.2.symm
    | 0, _, 4, _ => exfalso; rw [hzero_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1.symm
    | 0, _, 5, _ => exfalso; rw [hzero_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1.symm
    | 0, _, 6, _ => exfalso; rw [hzero_uw] at heq; exact hne_half (matFromUW_injective (h2 := h2) heq).1.symm
    | 0, _, 7, _ => exfalso; rw [hzero_uw] at heq; exact hne_half (matFromUW_injective (h2 := h2) heq).1.symm
    | 1, _, 0, _ => exfalso; rw [hzero_uw, hnid_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1
    | 1, _, 2, _ => exfalso; rw [hnid_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1
    | 1, _, 3, _ => exfalso; rw [hnid_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1
    | 1, _, 4, _ => exfalso; rw [hnid_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).2.2.2
    | 1, _, 5, _ => exfalso; rw [hnid_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).2.2.2
    | 1, _, 6, _ => exfalso; rw [hnid_uw] at heq; exact hne_lam_half (matFromUW_injective (h2 := h2) heq).1
    | 1, _, 7, _ => exfalso; rw [hnid_uw] at heq; exact hne_lam_half (matFromUW_injective (h2 := h2) heq).1
    | 2, _, 0, _ => exfalso; rw [hzero_uw] at heq; exact hdiv_lam_c (matFromUW_injective (h2 := h2) heq).2.2.1
    | 2, _, 1, _ => exfalso; rw [hnid_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1.symm
    | 2, _, 3, _ => exfalso; exact hne_neg _ hdiv_lam_c (matFromUW_injective (h2 := h2) heq).2.2.1
    | 2, _, 4, _ => exfalso; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1.symm
    | 2, _, 5, _ => exfalso; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1.symm
    | 2, _, 6, _ => exfalso; exact hne_half (matFromUW_injective (h2 := h2) heq).1.symm
    | 2, _, 7, _ => exfalso; exact hne_half (matFromUW_injective (h2 := h2) heq).1.symm
    | 3, _, 0, _ => exfalso; rw [hzero_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).2.2.2
    | 3, _, 1, _ => exfalso; rw [hnid_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1.symm
    | 3, _, 2, _ => exfalso; exact hne_neg _ hdiv_lam_c (matFromUW_injective (h2 := h2) heq).2.2.1.symm
    | 3, _, 4, _ => exfalso; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1.symm
    | 3, _, 5, _ => exfalso; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1.symm
    | 3, _, 6, _ => exfalso; exact hne_half (matFromUW_injective (h2 := h2) heq).1.symm
    | 3, _, 7, _ => exfalso; exact hne_half (matFromUW_injective (h2 := h2) heq).1.symm
    | 4, _, 0, _ => exfalso; rw [hzero_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1
    | 4, _, 1, _ => exfalso; rw [hnid_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).2.2.2.symm
    | 4, _, 2, _ => exfalso; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1
    | 4, _, 3, _ => exfalso; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1
    | 4, _, 5, _ => exfalso; exact hne_neg _ hdiv_lam_c (matFromUW_injective (h2 := h2) heq).2.2.1
    | 4, _, 6, _ => exfalso; exact hne_lam_half (matFromUW_injective (h2 := h2) heq).1
    | 4, _, 7, _ => exfalso; exact hne_lam_half (matFromUW_injective (h2 := h2) heq).1
    | 5, _, 0, _ => exfalso; rw [hzero_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1
    | 5, _, 1, _ => exfalso; rw [hnid_uw] at heq; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).2.2.2.symm
    | 5, _, 2, _ => exfalso; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1
    | 5, _, 3, _ => exfalso; exact hne_neg_lam (matFromUW_injective (h2 := h2) heq).1
    | 5, _, 4, _ => exfalso; exact hne_neg _ hdiv_lam_c (matFromUW_injective (h2 := h2) heq).2.2.1.symm
    | 5, _, 6, _ => exfalso; exact hne_lam_half (matFromUW_injective (h2 := h2) heq).1
    | 5, _, 7, _ => exfalso; exact hne_lam_half (matFromUW_injective (h2 := h2) heq).1
    | 6, _, 0, _ => exfalso; rw [hzero_uw] at heq; exact hne_half (matFromUW_injective (h2 := h2) heq).1
    | 6, _, 1, _ => exfalso; rw [hnid_uw] at heq; exact hne_lam_half (matFromUW_injective (h2 := h2) heq).1.symm
    | 6, _, 2, _ => exfalso; exact hne_half (matFromUW_injective (h2 := h2) heq).1
    | 6, _, 3, _ => exfalso; exact hne_half (matFromUW_injective (h2 := h2) heq).1
    | 6, _, 4, _ => exfalso; exact hne_lam_half (matFromUW_injective (h2 := h2) heq).1.symm
    | 6, _, 5, _ => exfalso; exact hne_lam_half (matFromUW_injective (h2 := h2) heq).1.symm
    | 6, _, 7, _ => exfalso; exact hne_neg _ hdiv_clam_2 (matFromUW_injective (h2 := h2) heq).2.1
    | 7, _, 0, _ => exfalso; rw [hzero_uw] at heq; exact hne_half (matFromUW_injective (h2 := h2) heq).1
    | 7, _, 1, _ => exfalso; rw [hnid_uw] at heq; exact hne_lam_half (matFromUW_injective (h2 := h2) heq).1.symm
    | 7, _, 2, _ => exfalso; exact hne_half (matFromUW_injective (h2 := h2) heq).1
    | 7, _, 3, _ => exfalso; exact hne_half (matFromUW_injective (h2 := h2) heq).1
    | 7, _, 4, _ => exfalso; exact hne_lam_half (matFromUW_injective (h2 := h2) heq).1.symm
    | 7, _, 5, _ => exfalso; exact hne_lam_half (matFromUW_injective (h2 := h2) heq).1.symm
    | 7, _, 6, _ => exfalso; exact hne_neg _ hdiv_clam_2 (matFromUW_injective (h2 := h2) heq).2.1.symm

end Sym2DClassification

/-! ## Section 7: Theorem 3 — Complete Negative Resolution of Graphical Classification for ALL Weights -/

section NonGraphicality

variable {K : Type} [Field K]

def A1 : EvoAlg K 2 := symEvo 3 1
def A2 : EvoAlg K 2 := symEvo 3 (-2)

/-- Arithmetic helpers for `3, 1, -2` in any field with `2 ≠ 0, 3 ≠ 0, 5 ≠ 0`. -/
theorem four_eq_two_mul_two : (3 : K) + 1 = 2 * 2 := by
  show ofNat 3 + ofNat 1 = ofNat 2 * ofNat 2
  rw [ofNat_three, ofNat_two, ofNat_one, right_distrib, one_mul, add_assoc]

theorem three_sub_one : (3 : K) - 1 = 2 := by
  rw [sub_def]
  show ofNat 3 + (-ofNat 1) = ofNat 2
  rw [ofNat_succ 2, ofNat_one, add_assoc, add_neg_cancel, add_zero]

theorem three_add_neg_two : (3 : K) + (-2) = 1 := by
  show ofNat 3 + (-ofNat 2) = 1
  rw [ofNat_three, ofNat_two, add_comm (1 + 1) 1, add_assoc 1 (1 + 1), add_neg_cancel, add_zero]

theorem three_sub_neg_two : (3 : K) - (-2) = 5 := by
  rw [sub_def, neg_neg]
  show ofNat 3 + ofNat 2 = ofNat 5
  rw [ofNat_succ 4, ofNat_succ 3, ofNat_two, add_assoc]

theorem ofNat_add (a b : Nat) : ofNat (K := K) (a + b) = ofNat a + ofNat b := by
  induction b with
  | zero => rw [Nat.add_zero, ofNat_zero, add_zero]
  | succ b ih => rw [Nat.add_succ, ofNat_succ, ofNat_succ, ih, add_assoc]

theorem ofNat_mul (a b : Nat) : ofNat (K := K) (a * b) = ofNat a * ofNat b := by
  induction b with
  | zero => rw [Nat.mul_zero, ofNat_zero, mul_zero]
  | succ b ih => rw [Nat.mul_succ, ofNat_add, ofNat_succ, ih, left_distrib, mul_one]

theorem two_mul_five_sub_one : (2 : K) * 5 - 1 = 3 * 3 := by
  rw [sub_def]
  show ofNat 2 * ofNat 5 + (-1) = ofNat 3 * ofNat 3
  rw [← ofNat_mul, ← ofNat_mul]
  change ofNat (K := K) (9 + 1) + (-1) = ofNat 9
  rw [ofNat_succ 9, add_assoc, add_neg_cancel, add_zero]

/-- Theorem 3: Complete Negative Resolution of Graphical Classification (Question 39 Part 1)
    for EVERY weight `lam : K` over ANY field `K` with `2 ≠ 0, 3 ≠ 0, 5 ≠ 0`.
    The two 2D perfect (absolutely simple) evolution algebras `A1 = symEvo 3 1` and
    `A2 = symEvo 3 (-2)` have the EXACT SAME complete directed graph `K_2^o`, yet:
    - at `lam = 0`: `RB_0(A1)` is a 1-dimensional line while `RB_0(A2) = {0}` (0-dimensional);
    - at `lam ≠ 0`: `|RB_lam(A1)| = 2` (only `0, -lam • I`) while `|RB_lam(A2)| = 8`. -/
theorem non_graphicality_all_weights
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) :
    IsPerfect (A1 (K := K)) ∧
    IsPerfect (A2 (K := K)) ∧
    HasCompleteGraphWithLoops (A1 (K := K)) ∧
    HasCompleteGraphWithLoops (A2 (K := K)) ∧
    HasSameGraph (A1 (K := K)) (A2 (K := K)) ∧
    (∀ Rmat, IsRotaBaxter (A1 (K := K)) 0 Rmat ↔ ∃ t : K, Rmat = matScale t (mat2 1 (-1) 1 (-1))) ∧
    (∀ Rmat, IsRotaBaxter (A2 (K := K)) 0 Rmat ↔ Rmat = matZero) ∧
    (∀ lam : K, lam ≠ 0 →
      (∀ Rmat, IsRotaBaxter (A1 (K := K)) lam Rmat ↔ Rmat = matZero ∨ Rmat = matScale (-lam) matId) ∧
      (∀ Rmat, IsRotaBaxter (A2 (K := K)) lam Rmat ↔ ∃ idx : Fin 8, Rmat = symRB8 lam 3 idx) ∧
      (∀ i j : Fin 8, symRB8 lam (3 : K) i = symRB8 lam 3 j → i = j)) := by
  have h1 : (1 : K) ≠ 0 := zero_ne_one.symm
  have hm2 : (-2 : K) ≠ 0 := neg_ne_zero h2
  have hp1 : (3 : K) + 1 ≠ 0 := by rw [four_eq_two_mul_two]; exact mul_ne_zero h2 h2
  have hm1 : (3 : K) - 1 ≠ 0 := by rw [three_sub_one]; exact h2
  have hp2 : (3 : K) + (-2) ≠ 0 := by rw [three_add_neg_two]; exact h1
  have hm2' : (3 : K) - (-2) ≠ 0 := by rw [three_sub_neg_two]; exact h5
  have hγ1_half : 2 * (((3 : K) - 1) * Field.inv (3 + 1)) = 1 := by
    rw [three_sub_one, four_eq_two_mul_two, ← mul_assoc]
    exact mul_inv_cancel (mul_ne_zero h2 h2)
  have hγ2_val : ((3 : K) - (-2)) * Field.inv (3 + (-2)) = 5 := by
    rw [three_sub_neg_two, three_add_neg_two]
    have hinv1 : Field.inv (1 : K) = 1 := by
      have := mul_inv_cancel h1; rw [one_mul] at this; exact this
    rw [hinv1, mul_one]
  have hγ2_sq : 2 * (((3 : K) - (-2)) * Field.inv (3 + (-2))) - 1 = 3 * 3 := by
    rw [hγ2_val]; exact two_mul_five_sub_one
  have hγ2_ne : 2 * (((3 : K) - (-2)) * Field.inv (3 + (-2))) ≠ 1 := by
    intro heq
    have h0 : (3 : K) * 3 = 0 := by rw [← hγ2_sq]; exact sub_eq_zero_of_eq heq
    exact h3 (eq_zero_of_mul_self_eq_zero h0)
  have hG1 : HasCompleteGraphWithLoops (A1 (K := K)) := symEvo_completeGraph h3 h1
  have hG2 : HasCompleteGraphWithLoops (A2 (K := K)) := symEvo_completeGraph h3 hm2
  refine ⟨symEvo_isPerfect hp1 hm1, symEvo_isPerfect hp2 hm2', hG1, hG2, ?_, ?_, ?_, ?_⟩
  · intro k i; exact ⟨fun _ => hG2 k i, fun _ => hG1 k i⟩
  · exact symEvo_weight0_classification_line h2 h3 h1 hp1 hm1 hγ1_half
  · exact symEvo_weight0_classification_trivial h2 h3 hm2 hp2 hm2' hγ2_ne
  · intro lam hlam
    have ⟨h8iff, h8inj⟩ := symEvo_nonzero_weight_size8 h2 h3 hm2 hp2 hm2' h3 hlam hγ2_sq
    exact ⟨symEvo_nonzero_weight_size2 h2 h3 h1 hp1 hm1 hγ1_half hlam, h8iff, h8inj⟩

end NonGraphicality

/-! ## Section 8: Theorem 4 — All-Dimension Lifting (`n ≥ 2`) for Weight 0 -/

section AllDimLift

variable {K : Type} [Field K]

/-- Direct sum `A ⊕ K^m` of a 2D evolution algebra `A` with `m` isolated loops `e_j^2 = e_j`. -/
def liftEvo (A : EvoAlg K 2) (m : Nat) : EvoAlg K (m + 2) :=
  ⟨fun k i =>
    if hk : k.val < 2 then
      if hi : i.val < 2 then A.M ⟨k.val, hk⟩ ⟨i.val, hi⟩ else 0
    else
      if k = i then 1 else 0⟩

theorem liftEvo_isPerfect {A : EvoAlg K 2} (hP : IsPerfect A) (m : Nat) :
    IsPerfect (liftEvo A m) := by
  rcases hP with ⟨Minv, hR, hL⟩
  let Linv : Fin (m + 2) → Fin (m + 2) → K := fun k i =>
    if hk : k.val < 2 then
      if hi : i.val < 2 then Minv ⟨k.val, hk⟩ ⟨i.val, hi⟩ else 0
    else
      if k = i then 1 else 0
  refine ⟨Linv, ?_, ?_⟩
  · funext k j
    unfold matMul liftEvo matId
    by_cases hk : k.val < 2
    · by_cases hj : j.val < 2
      · -- Both < 2: sum reduces to i = 0, 1
        have hsum : finSum (m + 2) (fun i =>
              (if hk' : k.val < 2 then if hi' : i.val < 2 then A.M ⟨k.val, hk'⟩ ⟨i.val, hi'⟩ else 0 else if k = i then 1 else 0) *
              Linv i j) =
            A.M ⟨k.val, hk⟩ fin0 * Minv fin0 ⟨j.val, hj⟩ +
            A.M ⟨k.val, hk⟩ fin1 * Minv fin1 ⟨j.val, hj⟩ := by
          -- Split finSum (m+2) into i = 0, i = 1, and i >= 2 (all 0)
          have hzero_ge2 : ∀ i : Fin (m + 2), ¬(i.val < 2) →
              (if hk' : k.val < 2 then if hi' : i.val < 2 then A.M ⟨k.val, hk'⟩ ⟨i.val, hi'⟩ else 0 else if k = i then 1 else 0) *
              Linv i j = 0 := by
            intro i hi; simp only [hk, hi, dite_true, dite_false]; exact zero_mul _
          -- Prove by induction on m that sum over Fin (m+2) of f with f i = 0 for i >= 2 is f 0 + f 1
          have hsplit : ∀ (d : Nat) (f : Fin (d + 2) → K),
              (∀ i : Fin (d + 2), ¬(i.val < 2) → f i = 0) →
              finSum (d + 2) f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
            intro d
            induction d with
            | zero =>
              intro f _; exact finSum_two f
            | succ d ih =>
              intro f hf
              change finSum (d + 2) (fun i => f i.castSucc) + f (Fin.last (d + 2)) =
                f ⟨0, by omega⟩ + f ⟨1, by omega⟩
              have hlast : f (Fin.last (d + 2)) = 0 := hf (Fin.last (d + 2)) (by simp [Fin.last])
              rw [hlast, add_zero]
              exact ih (fun i => f i.castSucc) (fun i hi => hf i.castSucc hi)
          rw [hsplit m _ hzero_ge2]
          simp only [hk, hj, dite_true, Linv, Nat.zero_lt_two, Nat.one_lt_two]; rfl
        rw [hsum]
        have hR' := congrFun (congrFun hR ⟨k.val, hk⟩) ⟨j.val, hj⟩
        unfold matMul matId at hR'
        rw [finSum_two] at hR'
        change A.M ⟨k.val, hk⟩ ⟨0, by decide⟩ * Minv ⟨0, by decide⟩ ⟨j.val, hj⟩ +
          A.M ⟨k.val, hk⟩ ⟨1, by decide⟩ * Minv ⟨1, by decide⟩ ⟨j.val, hj⟩ = _
        rw [hR']
        by_cases hkj : k = j
        · subst hkj; simp only [ite_true]
        · have hne : (⟨k.val, hk⟩ : Fin 2) ≠ ⟨j.val, hj⟩ := fun heq =>
            hkj (Fin.ext (by have := congrArg Fin.val heq; exact this))
          simp only [hkj, hne, ite_false]
      · -- k < 2, j >= 2: every term is 0
        have hkj : k ≠ j := fun heq => hj (heq ▸ hk)
        simp only [hkj, ite_false]
        rw [finSum_congr (f := fun i =>
              (if hk' : k.val < 2 then if hi' : i.val < 2 then A.M ⟨k.val, hk'⟩ ⟨i.val, hi'⟩ else 0 else if k = i then 1 else 0) *
              Linv i j) (g := fun _ => (0 : K)) (fun i => by
          by_cases hi : i.val < 2
          · simp only [hk, hi, hj, Linv, dite_true, dite_false]; exact mul_zero _
          · simp only [hk, hi, dite_true, dite_false]; exact zero_mul _)]
        exact finSum_zero _
    · -- k >= 2: only i = k contributes
      rw [finSum_eq_single k]
      · simp only [hk, dite_false, ite_true, Linv, one_mul]
      · intro i hi
        have hki : k ≠ i := Ne.symm hi
        simp only [hk, hki, dite_false, ite_false]; exact zero_mul _
  · funext k j
    unfold matMul liftEvo matId
    by_cases hk : k.val < 2
    · by_cases hj : j.val < 2
      · have hzero_ge2 : ∀ i : Fin (m + 2), ¬(i.val < 2) →
            Linv k i * (if hi' : i.val < 2 then if hj' : j.val < 2 then A.M ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ else 0 else if i = j then 1 else 0) = 0 := by
          intro i hi; simp only [hk, hi, Linv, dite_true, dite_false]; exact zero_mul _
        have hsplit : ∀ (d : Nat) (f : Fin (d + 2) → K),
            (∀ i : Fin (d + 2), ¬(i.val < 2) → f i = 0) →
            finSum (d + 2) f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
          intro d
          induction d with
          | zero => intro f _; exact finSum_two f
          | succ d ih =>
            intro f hf
            change finSum (d + 2) (fun i => f i.castSucc) + f (Fin.last (d + 2)) =
              f ⟨0, by omega⟩ + f ⟨1, by omega⟩
            have hlast : f (Fin.last (d + 2)) = 0 := hf (Fin.last (d + 2)) (by simp [Fin.last])
            rw [hlast, add_zero]
            exact ih (fun i => f i.castSucc) (fun i hi => hf i.castSucc hi)
        rw [hsplit m _ hzero_ge2]
        simp only [hk, hj, dite_true, Linv, Nat.zero_lt_two, Nat.one_lt_two]
        have hL' := congrFun (congrFun hL ⟨k.val, hk⟩) ⟨j.val, hj⟩
        unfold matMul matId at hL'
        rw [finSum_two] at hL'
        change Minv ⟨k.val, hk⟩ ⟨0, by decide⟩ * A.M ⟨0, by decide⟩ ⟨j.val, hj⟩ +
          Minv ⟨k.val, hk⟩ ⟨1, by decide⟩ * A.M ⟨1, by decide⟩ ⟨j.val, hj⟩ = _
        rw [hL']
        by_cases hkj : k = j
        · subst hkj; simp only [ite_true]
        · have hne : (⟨k.val, hk⟩ : Fin 2) ≠ ⟨j.val, hj⟩ := fun heq =>
            hkj (Fin.ext (by have := congrArg Fin.val heq; exact this))
          simp only [hkj, hne, ite_false]
      · have hkj : k ≠ j := fun heq => hj (heq ▸ hk)
        simp only [hkj, ite_false]
        rw [finSum_congr (f := fun i =>
              Linv k i * (if hi' : i.val < 2 then if hj' : j.val < 2 then A.M ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ else 0 else if i = j then 1 else 0))
            (g := fun _ => (0 : K)) (fun i => by
          by_cases hi : i.val < 2
          · simp only [hk, hi, hj, Linv, dite_true, dite_false]; exact mul_zero _
          · simp only [hk, hi, Linv, dite_true, dite_false]; exact zero_mul _)]
        exact finSum_zero _
    · rw [finSum_eq_single k]
      · simp only [hk, dite_false, ite_true, Linv, one_mul]
      · intro i hi
        have hki : k ≠ i := Ne.symm hi
        simp only [hk, hki, Linv, dite_false, ite_false]; exact zero_mul _

theorem liftEvo_hasSameGraph {A B : EvoAlg K 2} (hG : HasSameGraph A B) (m : Nat) :
    HasSameGraph (liftEvo A m) (liftEvo B m) := by
  intro k i
  unfold liftEvo
  by_cases hk : k.val < 2
  · by_cases hi : i.val < 2
    · simp only [hk, hi, dite_true]; exact hG ⟨k.val, hk⟩ ⟨i.val, hi⟩
    · simp only [hk, hi, dite_true, dite_false]
  · simp only [hk, dite_false]

/-- Embedding a 2x2 matrix into `(m+2)x(m+2)` as the top-left block. -/
def liftMat (R : Fin 2 → Fin 2 → K) (m : Nat) : Fin (m + 2) → Fin (m + 2) → K :=
  fun k i => if hk : k.val < 2 then if hi : i.val < 2 then R ⟨k.val, hk⟩ ⟨i.val, hi⟩ else 0 else 0

theorem finSum_split_ge2 {d : Nat} (f : Fin (d + 2) → K)
    (hf : ∀ i : Fin (d + 2), ¬(i.val < 2) → f i = 0) :
    finSum (d + 2) f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  induction d with
  | zero => exact finSum_two f
  | succ d ih =>
    change finSum (d + 2) (fun i => f i.castSucc) + f (Fin.last (d + 2)) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩
    have hlast : f (Fin.last (d + 2)) = 0 := hf (Fin.last (d + 2)) (by simp [Fin.last])
    rw [hlast, add_zero]
    exact ih (fun i => f i.castSucc) (fun i hi => hf i.castSucc hi)

theorem liftMat_isRotaBaxter_weight0 {A : EvoAlg K 2} {R : Fin 2 → Fin 2 → K}
    (hRB : IsRotaBaxter A 0 R) (m : Nat) :
    IsRotaBaxter (liftEvo A m) 0 (liftMat R m) := by
  rw [isRotaBaxter_iff_basis] at hRB ⊢
  intro i j k
  by_cases hk : k.val < 2
  · by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · -- All three < 2: reduce both sums to Fin 2
        rw [finSum_split_ge2 (f := fun idx => liftMat R m idx i * liftMat R m idx j * (liftEvo A m).M k idx)]
        · rw [finSum_split_ge2 (f := fun r => liftMat R m k r *
                (liftMat R m j i * (liftEvo A m).M r j + liftMat R m i j * (liftEvo A m).M r i +
                  if i = j then 0 * (liftEvo A m).M r i else 0))]
          · have hB := hRB ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
            rw [finSum_two, finSum_two] at hB
            simp only [liftMat, liftEvo, hk, hi, hj, dite_true, Nat.zero_lt_two, Nat.one_lt_two,
              zero_mul, ite_self] at hB ⊢
            exact hB
          · intro r hr; simp only [liftMat, hk, hr, dite_true, dite_false]; exact zero_mul _
        · intro idx hidx; simp only [liftMat, hidx, dite_false]; rw [zero_mul, zero_mul]
      · -- j >= 2: both sides are 0
        rw [finSum_congr (f := fun idx => liftMat R m idx i * liftMat R m idx j * (liftEvo A m).M k idx)
              (g := fun _ => (0 : K)) (fun idx => by
          simp only [liftMat, hj, dite_false]; split <;> rw [mul_zero, zero_mul])]
        rw [finSum_zero]
        symm
        rw [finSum_congr (f := fun r => liftMat R m k r *
              (liftMat R m j i * (liftEvo A m).M r j + liftMat R m i j * (liftEvo A m).M r i +
                if i = j then 0 * (liftEvo A m).M r i else 0)) (g := fun _ => (0 : K)) (fun r => by
          have hij : i ≠ j := fun heq => hj (heq ▸ hi)
          simp only [liftMat, hj, hij, dite_false, ite_false]
          have h1 : (if hi' : i.val < 2 then (0 : K) else 0) = 0 := by split <;> rfl
          rw [h1, zero_mul, zero_mul, add_zero, add_zero, mul_zero])]
        exact finSum_zero _
    · -- i >= 2: both sides are 0
      rw [finSum_congr (f := fun idx => liftMat R m idx i * liftMat R m idx j * (liftEvo A m).M k idx)
            (g := fun _ => (0 : K)) (fun idx => by
        simp only [liftMat, hi, dite_false]; split <;> rw [zero_mul, zero_mul])]
      rw [finSum_zero]
      symm
      rw [finSum_congr (f := fun r => liftMat R m k r *
            (liftMat R m j i * (liftEvo A m).M r j + liftMat R m i j * (liftEvo A m).M r i +
              if i = j then 0 * (liftEvo A m).M r i else 0)) (g := fun _ => (0 : K)) (fun r => by
        simp only [liftMat, hi, dite_false]
        have h1 : (if hj' : j.val < 2 then (0 : K) else 0) = 0 := by split <;> rfl
        have h2' : (if i = j then (0 : K) * (liftEvo A m).M r i else 0) = 0 := by
          split; exact zero_mul _; rfl
        rw [h1, h2', zero_mul, zero_mul, add_zero, add_zero, mul_zero])]
      exact finSum_zero _
  · -- k >= 2: both sides are 0 because M k idx = 0 for idx < 2 and liftMat idx i = 0 for idx >= 2
    rw [finSum_congr (f := fun idx => liftMat R m idx i * liftMat R m idx j * (liftEvo A m).M k idx)
          (g := fun _ => (0 : K)) (fun idx => by
      by_cases hidx : idx.val < 2
      · have hne : k ≠ idx := fun heq => hk (heq ▸ hidx)
        simp only [liftEvo, hk, hne, dite_false, ite_false]; exact mul_zero _
      · simp only [liftMat, hidx, dite_false]; rw [zero_mul, zero_mul])]
    rw [finSum_zero]
    symm
    rw [finSum_congr (f := fun r => liftMat R m k r *
          (liftMat R m j i * (liftEvo A m).M r j + liftMat R m i j * (liftEvo A m).M r i +
            if i = j then 0 * (liftEvo A m).M r i else 0)) (g := fun _ => (0 : K)) (fun r => by
      simp only [liftMat, hk, dite_false]; exact zero_mul _)]
    exact finSum_zero _

/-- If `A` is a 2D perfect evolution algebra with `RB_0(A) = {0}`, then `RB_0(A ⊕ K^m) = {0}`
    for EVERY `m : Nat`! -/
theorem liftEvo_weight0_rigidity {A : EvoAlg K 2} (hP : IsPerfect A)
    (hTriv : ∀ R : Fin 2 → Fin 2 → K, IsRotaBaxter A 0 R → R = matZero) (m : Nat)
    (Rmat : Fin (m + 2) → Fin (m + 2) → K)
    (hRB : IsRotaBaxter (liftEvo A m) 0 Rmat) :
    Rmat = matZero := by
  have hB := (isRotaBaxter_iff_basis (liftEvo A m) 0 Rmat).mp hRB
  -- Step 1: For any j >= 2 and k >= 2, Rmat k j = 0
  have hge2_ge2 : ∀ j k : Fin (m + 2), ¬(j.val < 2) → ¬(k.val < 2) → Rmat k j = 0 := by
    intro j k hj hk
    -- From hB j j k: LHS = Rmat k j * Rmat k j, RHS = 2 * Rmat j j * Rmat k j
    have hEq := hB j j k
    have hL : finSum (m + 2) (fun idx => Rmat idx j * Rmat idx j * (liftEvo A m).M k idx) =
        Rmat k j * Rmat k j := by
      rw [finSum_eq_single k]
      · simp only [liftEvo, hk, dite_false, ite_true]; exact mul_one _
      · intro idx hidx
        have hne : k ≠ idx := Ne.symm hidx
        simp only [liftEvo, hk, hne, dite_false, ite_false]; exact mul_zero _
    have hR : finSum (m + 2) (fun r => Rmat k r *
          (Rmat j j * (liftEvo A m).M r j + Rmat j j * (liftEvo A m).M r j +
            if j = j then 0 * (liftEvo A m).M r j else 0)) =
        Rmat k j * (Rmat j j + Rmat j j) := by
      rw [finSum_eq_single j]
      · simp only [liftEvo, hj, dite_false, ite_true, mul_one, add_zero]
      · intro r hr
        by_cases hr2 : r.val < 2
        · simp only [liftEvo, hr2, hj, dite_true, dite_false, ite_true, mul_zero, add_zero]
        · simp only [liftEvo, hr2, hr, dite_false, ite_false, ite_true, mul_zero, add_zero]
    rw [hL, hR] at hEq
    -- First show Rmat j j = 0 by taking k = j
    have hjj : Rmat j j = 0 := by
      have hEj := hB j j j
      have hLj : finSum (m + 2) (fun idx => Rmat idx j * Rmat idx j * (liftEvo A m).M j idx) =
          Rmat j j * Rmat j j := by
        rw [finSum_eq_single j]
        · simp only [liftEvo, hj, dite_false, ite_true]; exact mul_one _
        · intro idx hidx
          have hne : j ≠ idx := Ne.symm hidx
          simp only [liftEvo, hj, hne, dite_false, ite_false]; exact mul_zero _
      have hRj : finSum (m + 2) (fun r => Rmat j r *
            (Rmat j j * (liftEvo A m).M r j + Rmat j j * (liftEvo A m).M r j +
              if j = j then 0 * (liftEvo A m).M r j else 0)) =
          Rmat j j * (Rmat j j + Rmat j j) := by
        rw [finSum_eq_single j]
        · simp only [liftEvo, hj, dite_false, ite_true, mul_one, add_zero]
        · intro r hr
          by_cases hr2 : r.val < 2
          · simp only [liftEvo, hr2, hj, dite_true, dite_false, ite_true, mul_zero, add_zero]
          · simp only [liftEvo, hr2, hr, dite_false, ite_false, ite_true, mul_zero, add_zero]
      rw [hLj, hRj, left_distrib] at hEj
      have htmp : Rmat j j * Rmat j j + 0 = Rmat j j * Rmat j j + Rmat j j * Rmat j j := by
        rw [add_zero]; exact hEj
      exact eq_zero_of_mul_self_eq_zero (add_left_cancel htmp).symm
    rw [hjj, add_zero, mul_zero] at hEq
    exact eq_zero_of_mul_self_eq_zero hEq
  -- Step 2: For any j >= 2 and k < 2, Rmat k j = 0 (using perfection of A!)
  have hlt2_ge2 : ∀ j k : Fin (m + 2), ¬(j.val < 2) → k.val < 2 → Rmat k j = 0 := by
    intro j k hj hk
    -- From hB j j r for r < 2: LHS = sum_{idx < 2} Rmat idx j^2 * A.M r idx, RHS = 0 (since Rmat j j = 0)
    have hmul0 : A.mul (fun idx => Rmat ⟨idx.val, by omega⟩ j) (fun idx => Rmat ⟨idx.val, by omega⟩ j) = vecZero := by
      funext r
      have hEr := hB j j ⟨r.val, by omega⟩
      have hL : finSum (m + 2) (fun idx => Rmat idx j * Rmat idx j * (liftEvo A m).M ⟨r.val, by omega⟩ idx) =
          A.mul (fun idx => Rmat ⟨idx.val, by omega⟩ j) (fun idx => Rmat ⟨idx.val, by omega⟩ j) r := by
        rw [finSum_split_ge2]
        · unfold EvoAlg.mul; rw [finSum_two]
          simp only [liftEvo, r.isLt, Nat.zero_lt_two, Nat.one_lt_two, dite_true]
        · intro idx hidx; simp only [liftEvo, r.isLt, hidx, dite_true, dite_false]; exact mul_zero _
      have hR : finSum (m + 2) (fun s => Rmat ⟨r.val, by omega⟩ s *
            (Rmat j j * (liftEvo A m).M s j + Rmat j j * (liftEvo A m).M s j +
              if j = j then 0 * (liftEvo A m).M s j else 0)) = 0 := by
        have hjj : Rmat j j = 0 := hge2_ge2 j j hj hj
        rw [finSum_congr (f := fun s => Rmat ⟨r.val, by omega⟩ s *
              (Rmat j j * (liftEvo A m).M s j + Rmat j j * (liftEvo A m).M s j +
                if j = j then 0 * (liftEvo A m).M s j else 0)) (g := fun _ => (0 : K)) (fun s => by
          rw [hjj, zero_mul, add_zero]; simp only [ite_true]; rw [add_zero, mul_zero])]
        exact finSum_zero _
      rw [hL, hR] at hEr
      exact hEr
    have hv0 : (fun idx : Fin 2 => Rmat ⟨idx.val, by omega⟩ j) = vecZero := by
      by_cases hne : (fun idx : Fin 2 => Rmat ⟨idx.val, by omega⟩ j) = vecZero
      · exact hne
      · exact absurd hmul0 (perfect_sq_ne_zero hP hne)
    exact congrFun hv0 ⟨k.val, hk⟩
  -- Step 3: Top-left 2x2 block satisfies IsRotaBaxter A 0, hence is 0!
  let Rtop : Fin 2 → Fin 2 → K := fun k i => Rmat ⟨k.val, by omega⟩ ⟨i.val, by omega⟩
  have htop_RB : IsRotaBaxter A 0 Rtop := by
    rw [isRotaBaxter_iff_basis]
    intro i j k
    have hE := hB ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
    have hL : finSum (m + 2) (fun idx =>
          Rmat idx ⟨i.val, by omega⟩ * Rmat idx ⟨j.val, by omega⟩ * (liftEvo A m).M ⟨k.val, by omega⟩ idx) =
        finSum 2 (fun idx => Rtop idx i * Rtop idx j * A.M k idx) := by
      rw [finSum_split_ge2]
      · rw [finSum_two]
        simp only [liftEvo, k.isLt, Nat.zero_lt_two, Nat.one_lt_two, dite_true, Rtop]
      · intro idx hidx; simp only [liftEvo, k.isLt, hidx, dite_true, dite_false]; exact mul_zero _
    have hR : finSum (m + 2) (fun r => Rmat ⟨k.val, by omega⟩ r *
          (Rmat ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ * (liftEvo A m).M r ⟨j.val, by omega⟩ +
           Rmat ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ * (liftEvo A m).M r ⟨i.val, by omega⟩ +
           if (⟨i.val, by omega⟩ : Fin (m + 2)) = ⟨j.val, by omega⟩ then
             0 * (liftEvo A m).M r ⟨i.val, by omega⟩ else 0)) =
        finSum 2 (fun r => Rtop k r *
          (Rtop j i * A.M r j + Rtop i j * A.M r i + if i = j then 0 * A.M r i else 0)) := by
      rw [finSum_split_ge2]
      · rw [finSum_two]
        simp only [liftEvo, i.isLt, j.isLt, Nat.zero_lt_two, Nat.one_lt_two, dite_true, Rtop, zero_mul, ite_self]
      · intro r hr
        have hne1 : r ≠ ⟨j.val, by omega⟩ := fun heq => hr (heq ▸ j.isLt)
        have hne2 : r ≠ ⟨i.val, by omega⟩ := fun heq => hr (heq ▸ i.isLt)
        simp only [liftEvo, hr, hne1, hne2, dite_false, ite_false]
        have hite0 : (if (⟨i.val, by omega⟩ : Fin (m + 2)) = ⟨j.val, by omega⟩ then (0 : K) * 0 else 0) = 0 := by
          split; exact zero_mul _; rfl
        rw [hite0, mul_zero, mul_zero, add_zero, add_zero, mul_zero]
    rw [hL, hR] at hE
    exact hE
  have htop0 : Rtop = matZero := hTriv Rtop htop_RB
  -- Step 4: For any i < 2 and k >= 2, Rmat k i = 0 (from hB i i k since Rmat i i = 0)
  have hge2_lt2 : ∀ i k : Fin (m + 2), i.val < 2 → ¬(k.val < 2) → Rmat k i = 0 := by
    intro i k hi hk
    have hE := hB i i k
    have hL : finSum (m + 2) (fun idx => Rmat idx i * Rmat idx i * (liftEvo A m).M k idx) =
        Rmat k i * Rmat k i := by
      rw [finSum_eq_single k]
      · simp only [liftEvo, hk, dite_false, ite_true]; exact mul_one _
      · intro idx hidx
        have hne : k ≠ idx := Ne.symm hidx
        simp only [liftEvo, hk, hne, dite_false, ite_false]; exact mul_zero _
    have hii : Rmat i i = 0 := congrFun (congrFun htop0 ⟨i.val, hi⟩) ⟨i.val, hi⟩
    have hR : finSum (m + 2) (fun r => Rmat k r *
          (Rmat i i * (liftEvo A m).M r i + Rmat i i * (liftEvo A m).M r i +
            if i = i then 0 * (liftEvo A m).M r i else 0)) = 0 := by
      rw [finSum_congr (f := fun r => Rmat k r *
            (Rmat i i * (liftEvo A m).M r i + Rmat i i * (liftEvo A m).M r i +
              if i = i then 0 * (liftEvo A m).M r i else 0)) (g := fun _ => (0 : K)) (fun r => by
        rw [hii, zero_mul, add_zero]; simp only [ite_true]; rw [add_zero, mul_zero])]
      exact finSum_zero _
    rw [hL, hR] at hE
    exact eq_zero_of_mul_self_eq_zero hE
  -- Combine all 4 quadrants!
  funext k i
  unfold matZero
  by_cases hk : k.val < 2
  · by_cases hi : i.val < 2
    · exact congrFun (congrFun htop0 ⟨k.val, hk⟩) ⟨i.val, hi⟩
    · exact hlt2_ge2 i k hi hk
  · by_cases hi : i.val < 2
    · exact hge2_lt2 i k hi hk
    · exact hge2_ge2 i k hi hk

/-- Theorem 4: All-Dimension Lifting (`n = m + 2 ≥ 2`):
    In EVERY dimension `n ≥ 2` over ANY field `K` with `2 ≠ 0, 3 ≠ 0, 5 ≠ 0`,
    there exist two `n`-dimensional perfect evolution algebras `A1^(n), A2^(n)` with
    the EXACT SAME directed graph such that `RB_0(A1^(n))` contains a 1-dimensional line
    of nonzero operators, while `RB_0(A2^(n)) = {0}`! -/
theorem non_graphicality_weight0_all_dim
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (m : Nat) :
    let B1 := liftEvo (A1 (K := K)) m
    let B2 := liftEvo (A2 (K := K)) m
    IsPerfect B1 ∧ IsPerfect B2 ∧ HasSameGraph B1 B2 ∧
    (∃ R0 : Fin (m + 2) → Fin (m + 2) → K, R0 ≠ matZero ∧
      ∀ t : K, IsRotaBaxter B1 0 (matScale t R0)) ∧
    (∀ R : Fin (m + 2) → Fin (m + 2) → K, IsRotaBaxter B2 0 R → R = matZero) := by
  have ⟨hP1, hP2, _, _, hG, hRB1, hRB2, _⟩ := non_graphicality_all_weights h2 h3 h5
  refine ⟨liftEvo_isPerfect hP1 m, liftEvo_isPerfect hP2 m, liftEvo_hasSameGraph hG m, ?_, ?_⟩
  · refine ⟨liftMat (mat2 1 (-1) 1 (-1)) m, ?_, ?_⟩
    · intro h0
      have h00 := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [liftMat, Nat.zero_lt_two, dite_true, mat2, matZero] at h00
      exact zero_ne_one h00.symm
    · intro t
      have h1 : IsRotaBaxter (A1 (K := K)) 0 (mat2 1 (-1) 1 (-1)) := by
        rw [hRB1]
        refine ⟨1, ?_⟩
        apply mat2_ext <;> unfold matScale <;> dsimp [mat2, fin0, fin1] <;> exact (one_mul _).symm
      exact isRotaBaxter_weight0_scale _ _ t (liftMat_isRotaBaxter_weight0 h1 m)
  · intro R hRB
    exact liftEvo_weight0_rigidity hP2 (fun R' h' => (hRB2 R').mp h') m R hRB

end AllDimLift

end EvolutionRotaBaxter

#print axioms EvolutionRotaBaxter.rank1_weight0_iff
#print axioms EvolutionRotaBaxter.rank1_weight0_square_zero
#print axioms EvolutionRotaBaxter.perm_graph_weight0_rigidity
#print axioms EvolutionRotaBaxter.diag_weight0_rigidity
#print axioms EvolutionRotaBaxter.char3_twoCycle_nonzero_rb0
#print axioms EvolutionRotaBaxter.symEvo_weight0_classification_line
#print axioms EvolutionRotaBaxter.symEvo_weight0_classification_trivial
#print axioms EvolutionRotaBaxter.symEvo_nonzero_weight_size2
#print axioms EvolutionRotaBaxter.symEvo_nonzero_weight_size8
#print axioms EvolutionRotaBaxter.non_graphicality_all_weights
#print axioms EvolutionRotaBaxter.non_graphicality_weight0_all_dim


/-
  Hereditary Evolution Algebras (arXiv:2610.22248, Question 12 / q:hered)
  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

universe u

namespace HereditaryEvolution

/-! ## Section 1: Minimal Field & Finite-Sum Infrastructure -/

class Field (K : Type u) where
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
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

instance [Field K] : Zero K := ⟨Field.zero⟩
instance [Field K] : One K := ⟨Field.one⟩
instance [Field K] : Add K := ⟨Field.add⟩
instance [Field K] : Neg K := ⟨Field.neg⟩
instance [Field K] : Mul K := ⟨Field.mul⟩
instance [Field K] : Sub K := ⟨fun a b => a + (-b)⟩

namespace F

variable {K : Type u} [Field K]

theorem add_assoc (a b c : K) : (a + b) + c = a + (b + c) := Field.add_assoc a b c
theorem add_comm (a b : K) : a + b = b + a := Field.add_comm a b
@[simp] theorem zero_add (a : K) : (0 : K) + a = a := Field.zero_add a
@[simp] theorem add_zero (a : K) : a + (0 : K) = a := by rw [add_comm, zero_add]
@[simp] theorem add_left_neg (a : K) : (-a) + a = (0 : K) := Field.add_left_neg a
@[simp] theorem add_right_neg (a : K) : a + (-a) = (0 : K) := by rw [add_comm, add_left_neg]
theorem mul_assoc (a b c : K) : (a * b) * c = a * (b * c) := Field.mul_assoc a b c
theorem mul_comm (a b : K) : a * b = b * a := Field.mul_comm a b
@[simp] theorem one_mul (a : K) : (1 : K) * a = a := Field.one_mul a
@[simp] theorem mul_one (a : K) : a * (1 : K) = a := by rw [mul_comm, one_mul]
theorem left_distrib (a b c : K) : a * (b + c) = a * b + a * c := Field.left_distrib a b c
theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem one_ne_zero : (1 : K) ≠ (0 : K) := Field.one_ne_zero
theorem mul_inv_cancel {a : K} (ha : a ≠ 0) : a * Field.inv a = 1 := Field.mul_inv_cancel a ha
theorem inv_mul_cancel {a : K} (ha : a ≠ 0) : Field.inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => (-a) + x) h
  simpa only [← add_assoc, add_left_neg, zero_add] using h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel (a := c)
  rw [add_comm c a, add_comm c b, h]

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

@[simp] theorem neg_zero : -(0 : K) = 0 := neg_eq_of_add_eq_zero (add_zero 0)

@[simp] theorem neg_neg (a : K) : -(-a) = a := neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc, add_right_neg, add_zero, add_right_neg]

theorem sub_eq_add_neg (a b : K) : a - b = a + (-b) := rfl

@[simp] theorem sub_self (a : K) : a - a = 0 := add_right_neg a

theorem eq_of_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by
  have h1 : a + (-b) + b = 0 + b := congrArg (· + b) h
  rw [add_assoc, add_left_neg, add_zero, zero_add] at h1
  exact h1

theorem sub_eq_zero_of_eq {a b : K} (h : a = b) : a - b = 0 := by
  rw [h]; exact sub_self b

@[simp] theorem mul_zero (a : K) : a * (0 : K) = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← left_distrib, add_zero, add_zero]

@[simp] theorem zero_mul (a : K) : (0 : K) * a = 0 := by rw [mul_comm, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← right_distrib, add_right_neg, zero_mul]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_one_mul (a : K) : (-(1 : K)) * a = -a := by
  rw [neg_mul, one_mul]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := congrArg (Field.inv a * ·) h
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  cases mul_eq_zero h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

theorem inv_ne_zero {a : K} (ha : a ≠ 0) : Field.inv a ≠ 0 := by
  intro h
  have h1 := mul_inv_cancel ha
  rw [h, mul_zero] at h1
  exact one_ne_zero h1.symm

theorem neg_ne_zero {a : K} (ha : a ≠ 0) : -a ≠ 0 := by
  intro h
  have h1 := congrArg (-·) h
  rw [neg_neg, neg_zero] at h1
  exact ha h1

theorem add_left_comm (a b c : K) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem add_right_comm (a b c : K) : (a + b) + c = (a + c) + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem mul_left_comm (a b c : K) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem add_sub_add (a b c d : K) : (a + b) - (c + d) = (a - c) + (b - d) := by
  simp only [sub_eq_add_neg, neg_add]
  rw [add_assoc, ← add_assoc b (-c) (-d), add_comm b (-c), add_assoc, ← add_assoc]

@[simp] theorem sub_zero (a : K) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

end F

/-! ### Finite Sums over `Fin n` -/

section FinSum

variable {K : Type u} [Field K]

def finSum : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

theorem finSum_zero_n (f : Fin 0 → K) : finSum f = 0 := rfl

theorem finSum_succ {n : Nat} (f : Fin (n + 1) → K) :
    finSum f = finSum (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_const_zero {n : Nat} : finSum (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih, F.add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp only [finSum_zero_n, F.add_zero]
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [F.add_assoc, F.add_left_comm (finSum (fun i => g i.castSucc)), ← F.add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → K) :
    finSum (fun i => -(f i)) = -(finSum f) := by
  induction n with
  | zero => simp only [finSum_zero_n, F.neg_zero]
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc), F.neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  simp only [F.sub_eq_add_neg]
  rw [finSum_add, finSum_neg]

theorem finSum_smul {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp only [finSum_zero_n, F.mul_zero]
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc), F.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp only [finSum_zero_n, F.zero_mul]
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc), F.right_distrib]

theorem finSum_eq_zero_of_all_zero {n : Nat} {f : Fin n → K} (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  rw [finSum_congr h, finSum_const_zero]

theorem finSum_single {n : Nat} (k : Fin n) (f : Fin n → K)
    (h : ∀ i, i ≠ k → f i = 0) : finSum f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum_succ]
    by_cases hk : k = Fin.last n
    · subst hk
      have h0 : finSum (fun i : Fin n => f i.castSucc) = 0 := by
        apply finSum_eq_zero_of_all_zero
        intro i
        apply h
        intro heq
        have hlt := i.isLt
        have hval : i.val = n := congrArg Fin.val heq
        omega
      rw [h0, F.zero_add]
    · have hklt : k.val < n := by
        have h1 := k.isLt
        have h2 : k.val ≠ n := fun hv => hk (Fin.ext hv)
        omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hk_eq : k'.castSucc = k := Fin.ext rfl
      have hlast : f (Fin.last n) = 0 := h (Fin.last n) (fun heq => hk heq.symm)
      rw [hlast, F.add_zero]
      have hsub := ih k' (fun i => f i.castSucc) (fun i hi => by
        apply h
        intro heq
        apply hi
        exact Fin.ext (by simpa [k'] using congrArg Fin.val heq))
      rw [hsub, hk_eq]

theorem finSum_ite_eq {n : Nat} (k : Fin n) (a : K) :
    finSum (fun i : Fin n => if i = k then a else 0) = a := by
  rw [finSum_single k]
  · simp
  · intro i hi; simp [hi]

theorem finSum_ite_eq' {n : Nat} (k : Fin n) (a : K) :
    finSum (fun i : Fin n => if k = i then a else 0) = a := by
  rw [finSum_single k]
  · simp
  · intro i hi; simp [Ne.symm hi]

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum_zero_n]
    symm
    exact finSum_const_zero
  | succ m ih =>
    simp only [finSum_succ]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_two (f : Fin 2 → K) : finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  simp only [finSum_succ, finSum_zero_n, F.zero_add]
  rfl

theorem finSum_three (f : Fin 3 → K) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  simp only [finSum_succ, finSum_zero_n, F.zero_add]
  rfl

theorem finSum_four (f : Fin 4 → K) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  simp only [finSum_succ, finSum_zero_n, F.zero_add]
  rfl

end FinSum

/-! ## Section 2: Vectors, Evolution Algebras, Subalgebras, Ideals, Natural Bases -/

abbrev Vec (K : Type u) (n : Nat) := Fin n → K
abbrev StructMat (K : Type u) (n : Nat) := Fin n → Fin n → K

section VectorOps

variable {K : Type u} [Field K] {n : Nat}

def vZero : Vec K n := fun _ => 0
def vAdd (x y : Vec K n) : Vec K n := fun j => x j + y j
def vNeg (x : Vec K n) : Vec K n := fun j => -(x j)
def vSub (x y : Vec K n) : Vec K n := fun j => x j - y j
def vSmul (c : K) (x : Vec K n) : Vec K n := fun j => c * x j
def stdBasis (i : Fin n) : Vec K n := fun j => if j = i then 1 else 0

def linComb {k : Nat} (c : Fin k → K) (v : Fin k → Vec K n) : Vec K n :=
  fun j => finSum (fun i => c i * v i j)

theorem vAdd_zero (x : Vec K n) : vAdd x vZero = x := by
  funext j; exact F.add_zero (x j)

theorem vZero_add (x : Vec K n) : vAdd vZero x = x := by
  funext j; exact F.zero_add (x j)

theorem vAdd_comm (x y : Vec K n) : vAdd x y = vAdd y x := by
  funext j; exact F.add_comm (x j) (y j)

theorem vAdd_assoc (x y z : Vec K n) : vAdd (vAdd x y) z = vAdd x (vAdd y z) := by
  funext j; exact F.add_assoc (x j) (y j) (z j)

theorem vSmul_one (x : Vec K n) : vSmul (1 : K) x = x := by
  funext j; exact F.one_mul (x j)

theorem vSmul_zero (x : Vec K n) : vSmul (0 : K) x = vZero := by
  funext j; exact F.zero_mul (x j)

theorem vSmul_vZero (c : K) : vSmul c (vZero : Vec K n) = vZero := by
  funext j; exact F.mul_zero c

theorem vNeg_eq_smul (x : Vec K n) : vNeg x = vSmul (-(1 : K)) x := by
  funext j; exact (F.neg_one_mul (x j)).symm

theorem vSub_eq_add_neg (x y : Vec K n) : vSub x y = vAdd x (vNeg y) := rfl

theorem linComb_zero {k : Nat} (v : Fin k → Vec K n) :
    linComb (fun _ => (0 : K)) v = vZero := by
  funext j
  simp only [linComb, vZero]
  apply finSum_eq_zero_of_all_zero
  intro i; exact F.zero_mul _

theorem linComb_single {k : Nat} (a : Fin k) (v : Fin k → Vec K n) :
    linComb (fun i => if i = a then (1 : K) else 0) v = v a := by
  funext j
  simp only [linComb]
  rw [finSum_single a]
  · simp [F.one_mul]
  · intro i hi; simp [hi, F.zero_mul]

theorem linComb_succ {k : Nat} (c : Fin (k + 1) → K) (v : Fin (k + 1) → Vec K n) :
    linComb c v = vAdd (linComb (fun i => c i.castSucc) (fun i => v i.castSucc))
                       (vSmul (c (Fin.last k)) (v (Fin.last k))) := by
  funext j; rfl

theorem linComb_add {k : Nat} (c d : Fin k → K) (v : Fin k → Vec K n) :
    linComb (fun i => c i + d i) v = vAdd (linComb c v) (linComb d v) := by
  funext j
  simp only [linComb, vAdd]
  rw [← finSum_add]
  apply finSum_congr
  intro i; exact F.right_distrib (c i) (d i) (v i j)

theorem linComb_smul {k : Nat} (s : K) (c : Fin k → K) (v : Fin k → Vec K n) :
    linComb (fun i => s * c i) v = vSmul s (linComb c v) := by
  funext j
  simp only [linComb, vSmul]
  rw [← finSum_smul]
  apply finSum_congr
  intro i; exact F.mul_assoc s (c i) (v i j)

theorem linComb_stdBasis (x : Vec K n) : linComb x (stdBasis (K := K)) = x := by
  funext j
  simp only [linComb, stdBasis]
  rw [finSum_single j]
  · simp [F.mul_one]
  · intro i hi; simp [Ne.symm hi, F.mul_zero]

/-! ### Evolution Algebra Multiplication -/

def evolMul (M : StructMat K n) (x y : Vec K n) : Vec K n :=
  fun j => finSum (fun i => (x i * y i) * M i j)

theorem evolMul_comm (M : StructMat K n) (x y : Vec K n) :
    evolMul M x y = evolMul M y x := by
  funext j
  simp only [evolMul]
  apply finSum_congr
  intro i; rw [F.mul_comm (x i) (y i)]

theorem evolMul_zero_left (M : StructMat K n) (y : Vec K n) :
    evolMul M vZero y = vZero := by
  funext j
  simp only [evolMul, vZero]
  apply finSum_eq_zero_of_all_zero
  intro i; rw [F.zero_mul, F.zero_mul]

theorem evolMul_zero_right (M : StructMat K n) (x : Vec K n) :
    evolMul M x vZero = vZero := by
  rw [evolMul_comm, evolMul_zero_left]

theorem evolMul_add_left (M : StructMat K n) (x y z : Vec K n) :
    evolMul M (vAdd x y) z = vAdd (evolMul M x z) (evolMul M y z) := by
  funext j
  simp only [evolMul, vAdd]
  rw [← finSum_add]
  apply finSum_congr
  intro i
  rw [F.right_distrib, F.right_distrib]

theorem evolMul_add_right (M : StructMat K n) (x y z : Vec K n) :
    evolMul M x (vAdd y z) = vAdd (evolMul M x y) (evolMul M x z) := by
  rw [evolMul_comm, evolMul_add_left, evolMul_comm M y x, evolMul_comm M z x]

theorem evolMul_smul_left (M : StructMat K n) (c : K) (x y : Vec K n) :
    evolMul M (vSmul c x) y = vSmul c (evolMul M x y) := by
  funext j
  simp only [evolMul, vSmul]
  rw [← finSum_smul]
  apply finSum_congr
  intro i
  rw [F.mul_assoc c (x i) (y i), F.mul_assoc c (x i * y i) (M i j)]

theorem evolMul_smul_right (M : StructMat K n) (c : K) (x y : Vec K n) :
    evolMul M x (vSmul c y) = vSmul c (evolMul M x y) := by
  rw [evolMul_comm, evolMul_smul_left, evolMul_comm]

theorem evolMul_stdBasis_ne (M : StructMat K n) {i j : Fin n} (h : i ≠ j) :
    evolMul M (stdBasis i) (stdBasis j) = vZero := by
  funext r
  simp only [evolMul, stdBasis, vZero]
  apply finSum_eq_zero_of_all_zero
  intro t
  by_cases ht : t = i
  · subst ht
    simp [h, F.mul_zero, F.zero_mul]
  · simp [ht, F.zero_mul]

theorem evolMul_stdBasis_self (M : StructMat K n) (i : Fin n) :
    evolMul M (stdBasis i) (stdBasis i) = M i := by
  funext r
  simp only [evolMul, stdBasis]
  rw [finSum_single i]
  · simp [F.one_mul]
  · intro t ht; simp [ht, F.zero_mul]

/-! ### Subspaces, Subalgebras, Ideals, and Natural Bases -/

structure Subspace (K : Type u) [Field K] (n : Nat) where
  mem : Vec K n → Prop
  zero_mem : mem vZero
  add_mem : ∀ {x y}, mem x → mem y → mem (vAdd x y)
  smul_mem : ∀ (c : K) {x}, mem x → mem (vSmul c x)

theorem Subspace.neg_mem (S : Subspace K n) {x : Vec K n} (hx : S.mem x) :
    S.mem (vNeg x) := by
  rw [vNeg_eq_smul]; exact S.smul_mem (-(1 : K)) hx

theorem Subspace.sub_mem (S : Subspace K n) {x y : Vec K n} (hx : S.mem x) (hy : S.mem y) :
    S.mem (vSub x y) := S.add_mem hx (S.neg_mem hy)

theorem Subspace.linComb_mem (S : Subspace K n) {k : Nat} (c : Fin k → K)
    (v : Fin k → Vec K n) (hv : ∀ i, S.mem (v i)) : S.mem (linComb c v) := by
  induction k with
  | zero =>
    have : linComb c v = vZero := by funext j; rfl
    rw [this]; exact S.zero_mem
  | succ k ih =>
    rw [linComb_succ]
    exact S.add_mem (ih _ _ (fun i => hv i.castSucc)) (S.smul_mem _ (hv (Fin.last k)))

structure Subalgebra (M : StructMat K n) extends Subspace K n where
  mul_mem : ∀ {x y}, mem x → mem y → mem (evolMul M x y)

structure Ideal (M : StructMat K n) extends Subspace K n where
  ideal_mem : ∀ {x} (y : Vec K n), mem x → mem (evolMul M x y)

def Ideal.toSubalgebra {M : StructMat K n} (I : Ideal M) : Subalgebra M where
  toSubspace := I.toSubspace
  mul_mem hx _ := I.ideal_mem _ hx

def IsLinIndep {k : Nat} (v : Fin k → Vec K n) : Prop :=
  ∀ c : Fin k → K, linComb c v = vZero → ∀ i, c i = 0

def IsSpanning (S : Subspace K n) {k : Nat} (v : Fin k → Vec K n) : Prop :=
  (∀ i, S.mem (v i)) ∧ (∀ x, S.mem x → ∃ c : Fin k → K, x = linComb c v)

def IsNaturalBasis (M : StructMat K n) (S : Subspace K n) (k : Nat) (b : Fin k → Vec K n) : Prop :=
  IsSpanning S b ∧ IsLinIndep b ∧ (∀ i j : Fin k, i ≠ j → evolMul M (b i) (b j) = vZero)

def IsEvolutionSubspace (M : StructMat K n) (S : Subspace K n) : Prop :=
  ∃ (k : Nat) (b : Fin k → Vec K n), IsNaturalBasis M S k b

def IsHereditary (M : StructMat K n) : Prop :=
  ∀ S : Subalgebra M, IsEvolutionSubspace M S.toSubspace

def IsIdealHereditary (M : StructMat K n) : Prop :=
  ∀ I : Ideal M, IsEvolutionSubspace M I.toSubspace

theorem idealHereditary_of_hereditary (M : StructMat K n) (h : IsHereditary M) :
    IsIdealHereditary M :=
  fun I => h I.toSubalgebra

def IsPerfect (M : StructMat K n) : Prop :=
  ∃ Minv : StructMat K n,
    (∀ i j, finSum (fun r => M i r * Minv r j) = if i = j then 1 else 0) ∧
    (∀ i j, finSum (fun r => Minv i r * M r j) = if i = j then 1 else 0)

def SameGraph (M₁ M₂ : StructMat K n) : Prop :=
  ∀ i j : Fin n, M₁ i j ≠ 0 ↔ M₂ i j ≠ 0

def directSum {n₁ n₂ : Nat} (M₁ : StructMat K n₁) (M₂ : StructMat K n₂) :
    StructMat K (n₁ + n₂) :=
  fun i j =>
    if hi : i.val < n₁ then
      if hj : j.val < n₁ then M₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < n₁ then 0
      else M₂ ⟨i.val - n₁, by omega⟩ ⟨j.val - n₁, by omega⟩

def tensorProd {n₁ n₂ : Nat} (hn₂ : 0 < n₂) (M₁ : StructMat K n₁) (M₂ : StructMat K n₂) :
    StructMat K (n₁ * n₂) :=
  fun i j =>
    let i₁ : Fin n₁ := ⟨i.val / n₂, Nat.div_lt_of_lt_mul (Nat.mul_comm n₁ n₂ ▸ i.isLt)⟩
    let i₂ : Fin n₂ := ⟨i.val % n₂, Nat.mod_lt _ hn₂⟩
    let j₁ : Fin n₁ := ⟨j.val / n₂, Nat.div_lt_of_lt_mul (Nat.mul_comm n₁ n₂ ▸ j.isLt)⟩
    let j₂ : Fin n₂ := ⟨j.val % n₂, Nat.mod_lt _ hn₂⟩
    M₁ i₁ j₁ * M₂ i₂ j₂

/-- The derived ideal E^2 = span{e_i^2 : i in Fin n}. -/
def squareIdeal (M : StructMat K n) : Ideal M where
  mem x := ∃ c : Fin n → K, x = fun j => finSum (fun i => c i * M i j)
  zero_mem := ⟨fun _ => 0, by
    funext j; simp only [vZero]; symm
    apply finSum_eq_zero_of_all_zero; intro i; exact F.zero_mul _⟩
  add_mem := by
    rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    refine ⟨fun i => cx i + cy i, ?_⟩
    funext j; simp only [vAdd]
    rw [← finSum_add]
    apply finSum_congr; intro i; exact (F.right_distrib _ _ _).symm
  smul_mem := by
    rintro s x ⟨cx, rfl⟩
    refine ⟨fun i => s * cx i, ?_⟩
    funext j; simp only [vSmul]
    rw [← finSum_smul]
    apply finSum_congr; intro i; exact (F.mul_assoc _ _ _).symm
  ideal_mem := by
    intro x y _
    exact ⟨fun i => x i * y i, rfl⟩

end VectorOps

/-! ## Section 3: Linear Algebra Core (Linear Dependence & RREF Basis) -/

section LinearAlgebra

variable {K : Type u} [Field K] {n : Nat}

/-- Linear Dependence Lemma: any k+1 vectors in the span of k generators are linearly dependent. -/
theorem linDep_of_more_than_generators :
    ∀ {k : Nat} (g : Fin k → Vec K n) (u : Fin (k + 1) → Vec K n),
      (∀ i : Fin (k + 1), ∃ a : Fin k → K, u i = linComb a g) →
      ∃ c : Fin (k + 1) → K, (∃ i₀, c i₀ ≠ 0) ∧ linComb c u = vZero := by
  intro k
  induction k with
  | zero =>
    intro g u hu
    refine ⟨fun _ => 1, ⟨⟨0, by omega⟩, F.one_ne_zero⟩, ?_⟩
    rcases hu ⟨0, by omega⟩ with ⟨a, ha⟩
    funext j
    simp only [linComb, finSum_succ, finSum_zero_n, F.zero_add, vZero]
    have h0 : u ⟨0, by omega⟩ j = 0 := by rw [ha]; rfl
    change (1 : K) * u ⟨0, by omega⟩ j = 0
    rw [h0, F.mul_zero]
  | succ k ih =>
    intro g u hu
    -- Extract coefficients a_i for each u_i = linComb (a i) g
    have hA : ∀ i : Fin (k + 2), ∃ a : Fin (k + 1) → K, u i = linComb a g := hu
    let a : Fin (k + 2) → Fin (k + 1) → K := fun i => Classical.choose (hA i)
    have ha : ∀ i, u i = linComb (a i) g := fun i => Classical.choose_spec (hA i)
    let g' : Fin k → Vec K n := fun r => g r.castSucc
    let lastIdx : Fin (k + 1) := Fin.last k
    -- Case split on whether all last coefficients a i lastIdx are zero
    by_cases hall : ∀ i : Fin (k + 2), a i lastIdx = 0
    · -- First k+1 vectors lie in span(g')
      let u' : Fin (k + 1) → Vec K n := fun i => u i.castSucc
      have hu' : ∀ i : Fin (k + 1), ∃ b : Fin k → K, u' i = linComb b g' := by
        intro i
        refine ⟨fun r => a i.castSucc r.castSucc, ?_⟩
        dsimp only [u', g']
        rw [ha i.castSucc, linComb_succ]
        have hz : a i.castSucc lastIdx = 0 := hall i.castSucc
        rw [hz, vSmul_zero, vAdd_zero]
      rcases ih g' u' hu' with ⟨c', ⟨i₀, hi₀⟩, hc'⟩
      refine ⟨fun i => if h : i.val < k + 1 then c' ⟨i.val, h⟩ else 0, ?_, ?_⟩
      · refine ⟨i₀.castSucc, ?_⟩
        simp [i₀.isLt, hi₀]
      · funext j
        rw [linComb_succ]
        simp only [vAdd, vSmul, vZero]
        have hlast : (if h : (Fin.last (k + 1)).val < k + 1 then c' ⟨_, h⟩ else 0) = 0 := by
          simp [Fin.last]
        rw [hlast, F.zero_mul, F.add_zero]
        have hsum : linComb (fun i : Fin (k + 1) =>
            if h : i.castSucc.val < k + 1 then c' ⟨i.castSucc.val, h⟩ else 0)
            (fun i => u i.castSucc) j = linComb c' u' j := by
          simp only [linComb, u']
          apply finSum_congr
          intro i
          simp [i.isLt]
        rw [hsum, hc']
        rfl
    · -- Some pivot p has a p lastIdx ≠ 0
      have hex : ∃ p : Fin (k + 2), a p lastIdx ≠ 0 :=
        Classical.byContradiction fun hnone =>
          hall fun i => Classical.byContradiction fun hne => hnone ⟨i, hne⟩
      rcases hex with ⟨p, hp⟩
      -- Map Fin (k+1) into Fin (k+2) skipping p
      let skip : Fin (k + 1) → Fin (k + 2) := fun i =>
        if h : i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
      have hskip_ne : ∀ i : Fin (k + 1), skip i ≠ p := by
        intro i heq
        dsimp only [skip] at heq
        split at heq
        · rename_i h; have hv := congrArg Fin.val heq; simp at hv; omega
        · rename_i h; have hv := congrArg Fin.val heq; simp at hv; omega
      -- Eliminated vectors w i = u (skip i) - (a (skip i) lastIdx * inv (a p lastIdx)) * u p
      let lam : Fin (k + 1) → K := fun i => a (skip i) lastIdx * Field.inv (a p lastIdx)
      let w : Fin (k + 1) → Vec K n := fun i => vSub (u (skip i)) (vSmul (lam i) (u p))
      have hw : ∀ i : Fin (k + 1), ∃ b : Fin k → K, w i = linComb b g' := by
        intro i
        refine ⟨fun r => a (skip i) r.castSucc - lam i * a p r.castSucc, ?_⟩
        funext j
        simp only [w, vSub, vSmul, g']
        rw [ha (skip i), ha p, linComb_succ, linComb_succ]
        simp only [vAdd, vSmul, linComb]
        have hcancel : a (skip i) lastIdx * g lastIdx j -
            lam i * (a p lastIdx * g lastIdx j) = 0 := by
          dsimp only [lam]
          rw [← F.mul_assoc, F.mul_assoc (a (skip i) lastIdx), F.inv_mul_cancel hp, F.mul_one]
          exact F.sub_self _
        -- Rearrange (S1 + t1) - lam * (S2 + t2) = (S1 - lam * S2) + (t1 - lam * t2)
        rw [F.left_distrib, F.add_sub_add, hcancel, F.add_zero]
        rw [← finSum_smul, ← finSum_sub]
        apply finSum_congr
        intro r
        rw [F.sub_mul]
        dsimp only [lam]
        simp only [F.mul_assoc]
      rcases ih g' w hw with ⟨c', ⟨i₀, hi₀⟩, hc'⟩
      -- Helper: split finSum over Fin (m+1) into skip p and p
      have hsplit : ∀ (m : Nat) (q : Fin (m + 1)) (f : Fin (m + 1) → K),
          finSum f = finSum (fun i : Fin m =>
            f (if h : i.val < q.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)) + f q := by
        intro m
        induction m with
        | zero =>
          intro q f
          have hq : q = Fin.last 0 := Fin.ext (by omega)
          subst hq
          simp only [finSum_succ, finSum_zero_n]
        | succ m ihm =>
          intro q f
          by_cases hql : q = Fin.last (m + 1)
          · subst hql
            rw [finSum_succ f]
            congr 1
            apply finSum_congr
            intro i
            simp
            rfl
          · have hqlt : q.val < m + 1 := by
              have h1 := q.isLt
              have h2 : q.val ≠ m + 1 := fun hv => hql (Fin.ext hv)
              omega
            let q' : Fin (m + 1) := ⟨q.val, hqlt⟩
            rw [finSum_succ f, ihm q' (fun i => f i.castSucc), F.add_right_comm]
            congr 1
            rw [finSum_succ]
            have hlast : ¬ (Fin.last m).val < q.val := by simp [Fin.last]; omega
            simp only [hlast, ↓reduceDIte]
            have hfl : (⟨(Fin.last m).val + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
              Fin.ext (by simp [Fin.last])
            rw [hfl]
            congr 1
            apply finSum_congr
            intro i
            by_cases hi : i.val < q.val
            · simp [hi, q']
            · simp [hi, q']
      -- Assemble c : Fin (k+2) → K
      let c : Fin (k + 2) → K := fun q =>
        if hlt : q.val < p.val then c' ⟨q.val, by omega⟩
        else if q = p then -(finSum (fun i => c' i * lam i))
        else c' ⟨q.val - 1, by omega⟩
      have hc_skip : ∀ i : Fin (k + 1), c (skip i) = c' i := by
        intro i
        dsimp only [c, skip]
        by_cases hi : i.val < p.val
        · simp [hi]
        · have hne : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) ≠ p := by
            intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
          have hnlt : ¬ (i.val + 1 < p.val) := by omega
          simp [hi, hnlt, hne]
      have hc_p : c p = -(finSum (fun i => c' i * lam i)) := by
        dsimp only [c]
        have hnlt : ¬ p.val < p.val := by omega
        simp [hnlt]
      refine ⟨c, ⟨skip i₀, by rw [hc_skip]; exact hi₀⟩, ?_⟩
      funext j
      simp only [linComb, vZero]
      rw [hsplit (k + 1) p (fun q => c q * u q j)]
      have h1 : finSum (fun i : Fin (k + 1) => c (skip i) * u (skip i) j) =
          finSum (fun i : Fin (k + 1) => c' i * u (skip i) j) := by
        apply finSum_congr; intro i; rw [hc_skip i]
      rw [h1, hc_p, F.neg_mul, ← finSum_mul_right, ← F.sub_eq_add_neg, ← finSum_sub]
      have h2 : finSum (fun i : Fin (k + 1) => c' i * u (skip i) j - c' i * lam i * u p j) =
          linComb c' w j := by
        simp only [linComb, w, vSub, vSmul]
        apply finSum_congr
        intro i
        rw [F.mul_sub, F.mul_assoc]
      rw [h2, hc']
      rfl

/-- Corollary: if k vectors are linearly independent and lie in the span of m generators, then k ≤ m. -/
theorem card_le_of_linIndep_in_span {k m : Nat}
    (g : Fin m → Vec K n) (u : Fin k → Vec K n)
    (hspan : ∀ i : Fin k, ∃ a : Fin m → K, u i = linComb a g)
    (hindep : IsLinIndep u) : k ≤ m := by
  refine Classical.byContradiction fun hgt => ?_
  have hlt : m + 1 ≤ k := by omega
  let u' : Fin (m + 1) → Vec K n := fun i => u ⟨i.val, by omega⟩
  have hu' : ∀ i : Fin (m + 1), ∃ a : Fin m → K, u' i = linComb a g :=
    fun i => hspan ⟨i.val, by omega⟩
  rcases linDep_of_more_than_generators g u' hu' with ⟨c, ⟨i₀, hi₀⟩, hc⟩
  let C : Fin k → K := fun q => if h : q.val < m + 1 then c ⟨q.val, h⟩ else 0
  have hC : linComb C u = vZero := by
    funext j
    simp only [linComb, vZero]
    have hsplit_le : ∀ (t : Nat) (ht : m + 1 ≤ t) (f : Fin t → K),
        (∀ q : Fin t, m + 1 ≤ q.val → f q = 0) →
        finSum f = finSum (fun i : Fin (m + 1) => f ⟨i.val, by omega⟩) := by
      intro t
      induction t with
      | zero => intro ht; omega
      | succ t iht =>
        intro ht f hf
        by_cases heq : m + 1 = t + 1
        · have hmt : m = t := by omega
          subst hmt
          apply finSum_congr; intro i; rfl
        · have ht' : m + 1 ≤ t := by omega
          rw [finSum_succ f]
          have hlast : f (Fin.last t) = 0 := hf (Fin.last t) (by simp [Fin.last]; omega)
          rw [hlast, F.add_zero]
          exact iht ht' (fun i => f i.castSucc) (fun q hq => hf q.castSucc hq)
    rw [hsplit_le k hlt (fun q => C q * u q j) (fun q hq => by
      have hn : ¬ q.val < m + 1 := by omega
      simp only [C, hn, ↓reduceDIte, F.zero_mul])]
    have h3 : finSum (fun i : Fin (m + 1) => C ⟨i.val, by omega⟩ * u ⟨i.val, by omega⟩ j) =
        linComb c u' j := by
      simp only [linComb, u', C]
      apply finSum_congr; intro i; simp [i.isLt]
    rw [h3, hc]; rfl
  have hzero := hindep C hC ⟨i₀.val, by omega⟩
  dsimp only [C] at hzero
  simp [i₀.isLt] at hzero
  exact hi₀ hzero

/-- RREF Basis Theorem: every subspace S of K^n has an RREF basis of size k ≤ n. -/
theorem exists_rref_basis (S : Subspace K n) :
    ∃ (k : Nat) (_hk : k ≤ n) (p : Fin k → Fin n) (v : Fin k → Vec K n),
      IsSpanning S v ∧ (∀ i j : Fin k, v i (p j) = if i = j then 1 else 0) := by
  have hstep : ∀ (m : Nat), m ≤ n →
      ∃ (k : Nat) (_hk : k ≤ m) (p : Fin k → Fin n) (v : Fin k → Vec K n),
        (∀ i : Fin k, S.mem (v i)) ∧
        (∀ i : Fin k, (p i).val < m) ∧
        (∀ i : Fin k, ∀ r : Fin n, (p i).val < r.val → v i r = 0) ∧
        (∀ i j : Fin k, v i (p j) = if i = j then 1 else 0) ∧
        (∀ x : Vec K n, S.mem x → (∀ r : Fin n, m ≤ r.val → x r = 0) →
          ∃ c : Fin k → K, x = linComb c v) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨0, Nat.le_refl 0, Fin.elim0, Fin.elim0,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      intro x _ hx
      refine ⟨Fin.elim0, ?_⟩
      funext r
      exact hx r (Nat.zero_le r.val)
    | succ m ih =>
      intro hmn
      rcases ih (by omega) with ⟨k, hk, p, v, hv_mem, hp_lt, hv_above, hv_piv, hspan⟩
      let mFin : Fin n := ⟨m, hmn⟩
      by_cases hex : ∃ x : Vec K n, S.mem x ∧ (∀ r : Fin n, m + 1 ≤ r.val → x r = 0) ∧ x mFin ≠ 0
      · rcases hex with ⟨x, hx_mem, hx_above, hxm⟩
        let x' : Vec K n := vSmul (Field.inv (x mFin)) x
        have hx'_mem : S.mem x' := S.smul_mem _ hx_mem
        have hx'_m : x' mFin = 1 := F.inv_mul_cancel hxm
        have hx'_above : ∀ r : Fin n, m + 1 ≤ r.val → x' r = 0 := by
          intro r hr; simp only [x', vSmul]; rw [hx_above r hr, F.mul_zero]
        let w : Vec K n := vSub x' (linComb (fun a => x' (p a)) v)
        have hw_mem : S.mem w := S.sub_mem hx'_mem (S.linComb_mem _ _ hv_mem)
        have hw_above : ∀ r : Fin n, m < r.val → w r = 0 := by
          intro r hr
          simp only [w, vSub, linComb]
          rw [hx'_above r (by omega)]
          have hsum0 : finSum (fun a => x' (p a) * v a r) = 0 := by
            apply finSum_eq_zero_of_all_zero
            intro a
            have hpa : (p a).val < r.val := by have := hp_lt a; omega
            rw [hv_above a r hpa, F.mul_zero]
          rw [hsum0, F.sub_self]
        have hw_m : w mFin = 1 := by
          simp only [w, vSub, linComb, hx'_m]
          have hsum0 : finSum (fun a => x' (p a) * v a mFin) = 0 := by
            apply finSum_eq_zero_of_all_zero
            intro a
            have hpa : (p a).val < mFin.val := hp_lt a
            rw [hv_above a mFin hpa, F.mul_zero]
          rw [hsum0, F.sub_zero]
        have hw_piv : ∀ b : Fin k, w (p b) = 0 := by
          intro b
          simp only [w, vSub, linComb]
          have hsum : finSum (fun a => x' (p a) * v a (p b)) = x' (p b) := by
            rw [finSum_single b]
            · rw [hv_piv b b]; simp [F.mul_one]
            · intro a ha; rw [hv_piv a b]; simp [ha, F.mul_zero]
          rw [hsum, F.sub_self]
        let p' : Fin (k + 1) → Fin n := fun i =>
          if h : i.val < k then p ⟨i.val, h⟩ else mFin
        let v' : Fin (k + 1) → Vec K n := fun i =>
          if h : i.val < k then v ⟨i.val, h⟩ else w
        refine ⟨k + 1, by omega, p', v', ?_, ?_, ?_, ?_, ?_⟩
        · intro i; dsimp only [v']; split
          · exact hv_mem _
          · exact hw_mem
        · intro i; dsimp only [p']; split
          · rename_i h; have := hp_lt ⟨i.val, h⟩; omega
          · exact Nat.lt_succ_self m
        · intro i r hr; dsimp only [p', v'] at hr ⊢; split
          · rename_i h; simp only [h, ↓reduceDIte] at hr; exact hv_above _ r hr
          · rename_i h; simp only [h, ↓reduceDIte] at hr; exact hw_above r hr
        · intro i j
          dsimp only [p', v']
          by_cases hi : i.val < k <;> by_cases hj : j.val < k
          · simp only [hi, hj, ↓reduceDIte]
            rw [hv_piv]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : (⟨i.val, hi⟩ : Fin k) ≠ ⟨j.val, hj⟩ :=
                fun heq => hij (Fin.ext (by simpa using congrArg Fin.val heq))
              simp [hij, hne]
          · simp only [hi, hj, ↓reduceDIte]
            have hne : i ≠ j := fun heq => hj (heq ▸ hi)
            simp only [hne, ↓reduceIte]
            exact hv_above ⟨i.val, hi⟩ mFin (hp_lt ⟨i.val, hi⟩)
          · simp only [hi, hj, ↓reduceDIte]
            have hne : i ≠ j := fun heq => hi (heq ▸ hj)
            simp only [hne, ↓reduceIte]
            exact hw_piv ⟨j.val, hj⟩
          · simp only [hi, hj, ↓reduceDIte]
            have heq : i = j := Fin.ext (by omega)
            simp only [heq, ↓reduceIte]
            exact hw_m
        · intro y hy_mem hy_above
          let y' : Vec K n := vSub y (vSmul (y mFin) w)
          have hy'_mem : S.mem y' := S.sub_mem hy_mem (S.smul_mem _ hw_mem)
          have hy'_above : ∀ r : Fin n, m ≤ r.val → y' r = 0 := by
            intro r hr
            simp only [y', vSub, vSmul]
            by_cases hrm : r.val = m
            · have hreq : r = mFin := Fin.ext hrm
              subst hreq
              rw [hw_m, F.mul_one, F.sub_self]
            · have hrgt : m < r.val := by omega
              rw [hy_above r (by omega), hw_above r hrgt, F.mul_zero, F.sub_self]
          rcases hspan y' hy'_mem hy'_above with ⟨c, hc⟩
          let c' : Fin (k + 1) → K := fun i =>
            if h : i.val < k then c ⟨i.val, h⟩ else y mFin
          refine ⟨c', ?_⟩
          funext r
          rw [linComb_succ]
          simp only [vAdd, vSmul]
          have hc'_last : c' (Fin.last k) = y mFin := by
            dsimp only [c']; simp [Fin.last]
          have hv'_last : v' (Fin.last k) = w := by
            dsimp only [v']; simp [Fin.last]
          have hinit : linComb (fun i : Fin k => c' i.castSucc) (fun i => v' i.castSucc) r =
              linComb c v r := by
            simp only [linComb, c', v']
            apply finSum_congr; intro i; simp [i.isLt]
          rw [hc'_last, hv'_last, hinit, ← hc]
          simp only [y', vSub, vSmul, F.sub_eq_add_neg, F.add_assoc, F.add_left_neg, F.add_zero]
      · refine ⟨k, by omega, p, v, hv_mem, fun i => by have := hp_lt i; omega, hv_above, hv_piv, ?_⟩
        intro y hy_mem hy_above
        apply hspan y hy_mem
        intro r hr
        by_cases hrm : r.val = m
        · have hreq : r = mFin := Fin.ext hrm
          subst hreq
          exact Classical.byContradiction fun hne => hex ⟨y, hy_mem, hy_above, hne⟩
        · exact hy_above r (by omega)
  rcases hstep n (Nat.le_refl n) with ⟨k, hk, p, v, hv_mem, _, _, hv_piv, hspan⟩
  refine ⟨k, hk, p, v, ⟨hv_mem, fun x hx => hspan x hx (fun r hr => by omega)⟩, hv_piv⟩

/-- RREF vectors with v i (p j) = δ_{ij} are linearly independent. -/
theorem linIndep_of_pivots {k : Nat} (p : Fin k → Fin n) (v : Fin k → Vec K n)
    (hpiv : ∀ i j : Fin k, v i (p j) = if i = j then 1 else 0) : IsLinIndep v := by
  intro c hc j
  have h0 : linComb c v (p j) = 0 := congrFun hc (p j)
  simp only [linComb] at h0
  rw [finSum_single j] at h0
  · rw [hpiv j j] at h0; simp only [↓reduceIte, F.mul_one] at h0; exact h0
  · intro i hi; rw [hpiv i j]; simp [hi, F.mul_zero]

/-- If a subspace S of K^n has n linearly independent elements, then S = K^n. -/
theorem mem_all_of_linIndep_n (S : Subspace K n) (v : Fin n → Vec K n)
    (hv_mem : ∀ i, S.mem (v i)) (hindep : IsLinIndep v) : ∀ x : Vec K n, S.mem x := by
  intro x
  have hst : ∀ u : Vec K n, ∃ a : Fin n → K, u = linComb a stdBasis :=
    fun u => ⟨u, (linComb_stdBasis u).symm⟩
  let u : Fin (n + 1) → Vec K n := fun t =>
    if h : t.val < n then v ⟨t.val, h⟩ else x
  rcases linDep_of_more_than_generators (stdBasis (K := K) (n := n)) u (fun t => hst (u t)) with
    ⟨c, ⟨i₀, hi₀⟩, hc⟩
  have hlast_ne : c (Fin.last n) ≠ 0 := by
    intro hzero
    have hdep : linComb (fun t : Fin n => c t.castSucc) v = vZero := by
      funext r
      have hr := congrFun hc r
      rw [linComb_succ] at hr
      simp only [vAdd, vSmul, hzero, F.zero_mul, F.add_zero] at hr
      rw [← hr]
      simp only [linComb, u]
      apply finSum_congr; intro t; simp [t.isLt]
    have hall0 := hindep _ hdep
    by_cases hi0 : i₀.val < n
    · exact hi₀ (hall0 ⟨i₀.val, hi0⟩)
    · have : i₀ = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      subst this; exact hi₀ hzero
  have hx_eq : x = vSmul (-(Field.inv (c (Fin.last n))))
      (linComb (fun t : Fin n => c t.castSucc) v) := by
    funext r
    have hr := congrFun hc r
    rw [linComb_succ] at hr
    simp only [vAdd, vSmul, vZero] at hr
    have hu_last : u (Fin.last n) = x := by dsimp only [u]; simp [Fin.last]
    rw [hu_last] at hr
    have hinit : linComb (fun t : Fin n => c t.castSucc) (fun t => u t.castSucc) r =
        linComb (fun t : Fin n => c t.castSucc) v r := by
      simp only [linComb, u]
      apply finSum_congr; intro t; simp [t.isLt]
    rw [hinit] at hr
    have hneg : c (Fin.last n) * x r = -(linComb (fun t : Fin n => c t.castSucc) v r) := by
      symm; exact F.neg_eq_of_add_eq_zero hr
    have hmul := congrArg (Field.inv (c (Fin.last n)) * ·) hneg
    rw [← F.mul_assoc, F.inv_mul_cancel hlast_ne, F.one_mul, F.mul_neg, ← F.neg_mul] at hmul
    exact hmul
  rw [hx_eq]
  exact S.smul_mem _ (S.linComb_mem _ _ hv_mem)

/-- Theorem 2: Every evolution algebra of dimension ≤ 2 is hereditary (over every field K). -/
theorem hereditary_dim_le_two {n : Nat} (hn : n ≤ 2) (M : StructMat K n) : IsHereditary M := by
  intro S
  rcases exists_rref_basis S.toSubspace with ⟨k, hk, p, v, hspan, hpiv⟩
  have hindep := linIndep_of_pivots p v hpiv
  by_cases hk1 : k ≤ 1
  · refine ⟨k, v, hspan, hindep, ?_⟩
    intro i j hij
    omega
  · have hkn : k = n := by omega
    subst hkn
    refine ⟨k, stdBasis, ⟨fun i => mem_all_of_linIndep_n S.toSubspace v hspan.1 hindep (stdBasis i),
      fun x _ => ⟨x, (linComb_stdBasis x).symm⟩⟩, ?_, fun i j hij => evolMul_stdBasis_ne M hij⟩
    intro c hc i
    have := congrFun hc i
    rw [linComb_stdBasis] at this
    exact this

end LinearAlgebra

/-! ## Section 4: Theorem 1 — Ladra–Pérez-Rodríguez (Perfect Implies Hereditary) -/

section PerfectHereditary

variable {K : Type u} [Field K] {n : Nat}

/-- Coordinatewise (Hadamard) product of two vectors in K^n. -/
def hadamard (x y : Vec K n) : Vec K n := fun i => x i * y i

/-- Matrix-vector multiplication on the right: (v · M)_j = ∑_i v_i M_{i,j}. -/
def matMulVec (v : Vec K n) (M : StructMat K n) : Vec K n :=
  fun j => finSum (fun i => v i * M i j)

theorem evolMul_eq_matMulVec_hadamard (M : StructMat K n) (x y : Vec K n) :
    evolMul M x y = matMulVec (hadamard x y) M := rfl

theorem matMulVec_matMulVec_inv (M Minv : StructMat K n)
    (hinv : ∀ i j, finSum (fun r => M i r * Minv r j) = if i = j then 1 else 0)
    (u : Vec K n) :
    matMulVec (matMulVec u M) Minv = u := by
  funext j
  simp only [matMulVec]
  have h1 : finSum (fun r => finSum (fun i => u i * M i r) * Minv r j) =
      finSum (fun r => finSum (fun i => u i * (M i r * Minv r j))) := by
    apply finSum_congr; intro r
    rw [← finSum_mul_right]
    apply finSum_congr; intro i; exact F.mul_assoc _ _ _
  rw [h1, finSum_swap]
  have h2 : finSum (fun i => finSum (fun r => u i * (M i r * Minv r j))) =
      finSum (fun i => u i * (if i = j then 1 else 0)) := by
    apply finSum_congr; intro i
    rw [finSum_smul, hinv i j]
  rw [h2, finSum_single j]
  · simp [F.mul_one]
  · intro i hi; simp [hi, F.mul_zero]

theorem matMulVec_linComb {k : Nat} (c : Fin k → K) (v : Fin k → Vec K n) (M : StructMat K n) :
    matMulVec (linComb c v) M = linComb c (fun a => matMulVec (v a) M) := by
  funext j
  simp only [matMulVec, linComb]
  have h1 : finSum (fun r => finSum (fun a => c a * v a r) * M r j) =
      finSum (fun r => finSum (fun a => c a * (v a r * M r j))) := by
    apply finSum_congr; intro r
    rw [← finSum_mul_right]
    apply finSum_congr; intro a; exact F.mul_assoc _ _ _
  rw [h1, finSum_swap]
  apply finSum_congr; intro a
  rw [finSum_smul]

/-- Theorem 1 (Ladra–Pérez-Rodríguez): Every perfect evolution algebra over any field K is hereditary. -/
theorem hereditary_of_perfect (M : StructMat K n) (hP : IsPerfect M) : IsHereditary M := by
  rcases hP with ⟨Minv, hMMinv, _⟩
  intro S
  rcases exists_rref_basis S.toSubspace with ⟨k, _, p, v, hspan, hpiv⟩
  have hindep := linIndep_of_pivots p v hpiv
  refine ⟨k, v, hspan, hindep, ?_⟩
  intro i j hij
  let g : Fin k → Vec K n := fun a => matMulVec (v a) Minv
  have hInSpan : ∀ x y : Vec K n, S.mem x → S.mem y →
      ∃ c : Fin k → K, hadamard x y = linComb c g := by
    intro x y hx hy
    have hxy : S.mem (evolMul M x y) := S.mul_mem hx hy
    rcases hspan.2 (evolMul M x y) hxy with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hinv := congrArg (fun z => matMulVec z Minv) hc
    rw [evolMul_eq_matMulVec_hadamard, matMulVec_matMulVec_inv M Minv hMMinv, matMulVec_linComb] at hinv
    exact hinv
  let u : Fin (k + 1) → Vec K n := fun t =>
    if h : t.val < k then hadamard (v ⟨t.val, h⟩) (v ⟨t.val, h⟩)
    else hadamard (v i) (v j)
  have hu_span : ∀ t : Fin (k + 1), ∃ c : Fin k → K, u t = linComb c g := by
    intro t; dsimp only [u]; split
    · exact hInSpan _ _ (hspan.1 _) (hspan.1 _)
    · exact hInSpan _ _ (hspan.1 i) (hspan.1 j)
  rcases linDep_of_more_than_generators g u hu_span with ⟨c, ⟨t₀, ht₀⟩, hc⟩
  have hc_lt : ∀ b : Fin k, c b.castSucc = 0 := by
    intro b
    have h0 := congrFun hc (p b)
    rw [linComb_succ] at h0
    simp only [vAdd, vSmul, vZero] at h0
    have hlast0 : u (Fin.last k) (p b) = 0 := by
      have hnl : ¬ (Fin.last k).val < k := by simp [Fin.last]
      simp only [u, hnl, ↓reduceDIte, hadamard]
      rw [hpiv i b, hpiv j b]
      by_cases hib : i = b
      · subst hib; simp [Ne.symm hij, F.mul_zero]
      · simp [hib, F.zero_mul]
    rw [hlast0, F.mul_zero, F.add_zero] at h0
    simp only [linComb] at h0
    rw [finSum_single b] at h0
    · have hlt : b.castSucc.val < k := b.isLt
      simp only [u, hlt, ↓reduceDIte, hadamard] at h0
      have hbeq : (⟨b.castSucc.val, hlt⟩ : Fin k) = b := Fin.ext rfl
      rw [hbeq, hpiv b b] at h0
      simp only [↓reduceIte, F.mul_one] at h0
      exact h0
    · intro a hab
      have hlt : a.castSucc.val < k := a.isLt
      simp only [u, hlt, ↓reduceDIte, hadamard]
      have haeq : (⟨a.castSucc.val, hlt⟩ : Fin k) = a := Fin.ext rfl
      rw [haeq, hpiv a b]
      simp [hab, F.mul_zero]
  have hclast_ne : c (Fin.last k) ≠ 0 := by
    intro hzero
    by_cases hlt : t₀.val < k
    · exact ht₀ (hc_lt ⟨t₀.val, hlt⟩)
    · have : t₀ = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      subst this; exact ht₀ hzero
  have hhad0 : hadamard (v i) (v j) = vZero := by
    funext r
    have h0 := congrFun hc r
    rw [linComb_succ] at h0
    simp only [vAdd, vSmul, vZero] at h0
    have hinit0 : linComb (fun a : Fin k => c a.castSucc) (fun a => u a.castSucc) r = 0 := by
      simp only [linComb]
      apply finSum_eq_zero_of_all_zero
      intro a; rw [hc_lt a, F.zero_mul]
    rw [hinit0, F.zero_add] at h0
    have hnl : ¬ (Fin.last k).val < k := by simp [Fin.last]
    simp only [u, hnl, ↓reduceDIte] at h0
    cases F.mul_eq_zero h0 with
    | inl h1 => exact absurd h1 hclast_ne
    | inr h2 => exact h2
  rw [evolMul_eq_matMulVec_hadamard, hhad0]
  funext r
  simp only [matMulVec, vZero]
  apply finSum_eq_zero_of_all_zero
  intro a; exact F.zero_mul _

end PerfectHereditary

/-! ## Section 5: Non-Evolution Obstruction Lemmas ($U_2$ and $S_3$) -/

section Obstructions

variable {K : Type u} [Field K] {n : Nat}

def tuple2 {α : Type u} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

def tuple3 {α : Type u} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

def tuple4 {α : Type u} (a b c d : α) : Fin 4 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

theorem linComb_tuple2 (a b : K) (v w : Vec K n) :
    linComb (tuple2 a b) (tuple2 v w) = vAdd (vSmul a v) (vSmul b w) := by
  funext r; simp only [linComb, finSum_two, tuple2, vAdd, vSmul]

theorem linComb_tuple3 (a b c : K) (u v w : Vec K n) :
    linComb (tuple3 a b c) (tuple3 u v w) = vAdd (vAdd (vSmul a u) (vSmul b v)) (vSmul c w) := by
  funext r; simp only [linComb, finSum_three, tuple3, vAdd, vSmul]

/-- Helper: two linearly independent spanning sets of the same subspace have the same cardinality. -/
theorem basis_card_eq {S : Subspace K n} {k m : Nat}
    {u : Fin k → Vec K n} {v : Fin m → Vec K n}
    (hu_span : IsSpanning S u) (hu_indep : IsLinIndep u)
    (hv_span : IsSpanning S v) (hv_indep : IsLinIndep v) : k = m := by
  have h1 : k ≤ m := card_le_of_linIndep_in_span v u (fun i => hv_span.2 _ (hu_span.1 i)) hu_indep
  have h2 : m ≤ k := card_le_of_linIndep_in_span u v (fun i => hu_span.2 _ (hv_span.1 i)) hv_indep
  omega

/-- Obstruction Lemma U2: Any 2D subspace spanned by linearly independent v, w with
    v^2 = 0, v*w = v, w^2 = w has NO natural basis over ANY field K. -/
theorem not_evol_U2 (M : StructMat K n) (S : Subspace K n) (v w : Vec K n)
    (hspan : IsSpanning S (tuple2 v w))
    (hindep : IsLinIndep (tuple2 v w))
    (hvv : evolMul M v v = vZero)
    (hvw : evolMul M v w = v)
    (hww : evolMul M w w = w) :
    ¬ IsEvolutionSubspace M S := by
  rintro ⟨k, b, hb_span, hb_indep, hb_orth⟩
  have hk2 : k = 2 := basis_card_eq hb_span hb_indep hspan hindep
  subst hk2
  let i0 : Fin 2 := ⟨0, by omega⟩
  let i1 : Fin 2 := ⟨1, by omega⟩
  rcases hspan.2 (b i0) (hb_span.1 i0) with ⟨c0, hc0⟩
  rcases hspan.2 (b i1) (hb_span.1 i1) with ⟨c1, hc1⟩
  let a0 := c0 i0; let d0 := c0 i1
  let a1 := c1 i0; let d1 := c1 i1
  have hb0 : b i0 = vAdd (vSmul a0 v) (vSmul d0 w) := by
    rw [hc0]; funext r; simp only [linComb, finSum_two, tuple2, vAdd, vSmul]; rfl
  have hb1 : b i1 = vAdd (vSmul a1 v) (vSmul d1 w) := by
    rw [hc1]; funext r; simp only [linComb, finSum_two, tuple2, vAdd, vSmul]; rfl
  have hprod : evolMul M (b i0) (b i1) = vZero := hb_orth i0 i1 (by decide)
  have hexpand : evolMul M (b i0) (b i1) =
      linComb (tuple2 (a0 * d1 + d0 * a1) (d0 * d1)) (tuple2 v w) := by
    rw [hb0, hb1, linComb_tuple2]
    rw [evolMul_add_left, evolMul_add_right, evolMul_add_right]
    rw [evolMul_smul_left, evolMul_smul_right, hvv, vSmul_vZero, vSmul_vZero]
    rw [evolMul_smul_left, evolMul_smul_right, hvw]
    rw [evolMul_smul_left, evolMul_smul_right, evolMul_comm M w v, hvw]
    rw [evolMul_smul_left, evolMul_smul_right, hww]
    funext r
    simp only [vAdd, vSmul, vZero]
    rw [F.zero_add, ← F.add_assoc, ← F.mul_assoc, ← F.mul_assoc, ← F.mul_assoc, ← F.right_distrib]
  rw [hexpand] at hprod
  have hcoeff := hindep _ hprod
  have h1 : a0 * d1 + d0 * a1 = 0 := hcoeff i0
  have h2 : d0 * d1 = 0 := hcoeff i1
  have hd_both_zero : d0 = 0 ∧ d1 = 0 := by
    cases F.mul_eq_zero h2 with
    | inl hd0 =>
      rw [hd0, F.zero_mul, F.add_zero] at h1
      cases F.mul_eq_zero h1 with
      | inl ha0 =>
        exfalso
        have hb0_zero : b i0 = vZero := by
          rw [hb0, ha0, hd0, vSmul_zero, vSmul_zero, vAdd_zero]
        have hdep : linComb (fun t : Fin 2 => if t = i0 then (1 : K) else 0) b = vZero := by
          rw [linComb_single i0 b, hb0_zero]
        exact F.one_ne_zero (by simpa using hb_indep _ hdep i0)
      | inr hd1 => exact ⟨hd0, hd1⟩
    | inr hd1 =>
      rw [hd1, F.mul_zero, F.zero_add] at h1
      cases F.mul_eq_zero h1 with
      | inl hd0 => exact ⟨hd0, hd1⟩
      | inr ha1 =>
        exfalso
        have hb1_zero : b i1 = vZero := by
          rw [hb1, ha1, hd1, vSmul_zero, vSmul_zero, vAdd_zero]
        have hdep : linComb (fun t : Fin 2 => if t = i1 then (1 : K) else 0) b = vZero := by
          rw [linComb_single i1 b, hb1_zero]
        exact F.one_ne_zero (by simpa using hb_indep _ hdep i1)
  have hw_mem : S.mem w := hspan.1 i1
  rcases hb_span.2 w hw_mem with ⟨e, he⟩
  have hrel : linComb (tuple2 (e i0 * a0 + e i1 * a1) (-(1 : K))) (tuple2 v w) = vZero := by
    rw [linComb_tuple2]
    funext r
    have hr := congrFun he r
    simp only [linComb, finSum_two] at hr
    change w r = e i0 * b i0 r + e i1 * b i1 r at hr
    rw [hb0, hb1, hd_both_zero.1, hd_both_zero.2] at hr
    simp only [vAdd, vSmul, F.zero_mul, F.add_zero] at hr
    simp only [vAdd, vSmul, vZero]
    rw [F.neg_one_mul, ← F.add_right_neg (w r), hr, F.right_distrib, F.mul_assoc, F.mul_assoc]
  exact F.neg_ne_zero F.one_ne_zero (hindep _ hrel i1)

/-- Obstruction Lemma S3: Any 3D subspace spanned by linearly independent u, v, w with
    u^2 = v^2 = u*v = 0, w^2 = u + v, and either (u*w = u, v*w = v) or (u*w = v, v*w = u),
    has NO natural basis over ANY field K. -/
theorem not_evol_S3 (M : StructMat K n) (S : Subspace K n) (u v w : Vec K n)
    (swap : Bool)
    (hspan : IsSpanning S (tuple3 u v w))
    (hindep : IsLinIndep (tuple3 u v w))
    (huu : evolMul M u u = vZero)
    (hvv : evolMul M v v = vZero)
    (huv : evolMul M u v = vZero)
    (huw : evolMul M u w = if swap then v else u)
    (hvw : evolMul M v w = if swap then u else v)
    (hww : evolMul M w w = vAdd u v) :
    ¬ IsEvolutionSubspace M S := by
  rintro ⟨k, b, hb_span, hb_indep, hb_orth⟩
  have hk3 : k = 3 := basis_card_eq hb_span hb_indep hspan hindep
  subst hk3
  let f0 : Fin 3 := ⟨0, by omega⟩
  let f1 : Fin 3 := ⟨1, by omega⟩
  let f2 : Fin 3 := ⟨2, by omega⟩
  have hcoords : ∀ i : Fin 3, ∃ c : Fin 3 → K, b i = linComb c (tuple3 u v w) :=
    fun i => hspan.2 (b i) (hb_span.1 i)
  let α : Fin 3 → K := fun i => Classical.choose (hcoords i) f0
  let β : Fin 3 → K := fun i => Classical.choose (hcoords i) f1
  let γ : Fin 3 → K := fun i => Classical.choose (hcoords i) f2
  have hb_eq : ∀ i : Fin 3,
      b i = vAdd (vAdd (vSmul (α i) u) (vSmul (β i) v)) (vSmul (γ i) w) := by
    intro i
    have hci := Classical.choose_spec (hcoords i)
    rw [hci]; funext r; simp only [linComb, finSum_three, tuple3, vAdd, vSmul]; rfl
  have heqs : ∀ i j : Fin 3, i ≠ j →
      (α i * γ j + γ i * α j + γ i * γ j = 0) ∧
      (β i * γ j + γ i * β j + γ i * γ j = 0) := by
    intro i j hij
    have hprod : evolMul M (b i) (b j) = vZero := hb_orth i j hij
    have hexp : evolMul M (b i) (b j) =
        vAdd (vAdd (vSmul (α i * γ j + γ i * α j) (evolMul M u w))
                   (vSmul (β i * γ j + γ i * β j) (evolMul M v w)))
             (vSmul (γ i * γ j) (vAdd u v)) := by
      rw [hb_eq i, hb_eq j]
      simp only [evolMul_add_left, evolMul_add_right, evolMul_smul_left, evolMul_smul_right,
        huu, hvv, huv, evolMul_comm M v u, evolMul_comm M w u, evolMul_comm M w v, hww,
        vSmul_vZero, vAdd_zero, vZero_add]
      funext r
      simp only [vAdd, vSmul, F.left_distrib, F.right_distrib, F.mul_assoc]
      -- LHS: α_j*(γ_i*uw) + β_j*(γ_i*vw) + (γ_j*(α_i*uw) + γ_j*(β_i*vw) + γ_j*(γ_i*(u+v)))
      -- RHS: (α_i*(γ_j*uw) + γ_i*(α_j*uw)) + (β_i*(γ_j*vw) + γ_i*(β_j*vw)) + γ_i*(γ_j*(u+v))
      have h1 : α j * (γ i * evolMul M u w r) = γ i * (α j * evolMul M u w r) := F.mul_left_comm _ _ _
      have h2 : β j * (γ i * evolMul M v w r) = γ i * (β j * evolMul M v w r) := F.mul_left_comm _ _ _
      have h3 : γ j * (α i * evolMul M u w r) = α i * (γ j * evolMul M u w r) := F.mul_left_comm _ _ _
      have h4 : γ j * (β i * evolMul M v w r) = β i * (γ j * evolMul M v w r) := F.mul_left_comm _ _ _
      have h5a : γ j * (γ i * u r) = γ i * (γ j * u r) := F.mul_left_comm _ _ _
      have h5b : γ j * (γ i * v r) = γ i * (γ j * v r) := F.mul_left_comm _ _ _
      rw [h1, h2, h3, h4, h5a, h5b]
      have hrearr : ∀ A1 A2 B1 B2 C : K,
          (A2 + B2) + (A1 + B1 + C) = (A1 + A2) + (B1 + B2) + C := by
        intro A1 A2 B1 B2 C
        rw [← F.add_assoc (A2 + B2) (A1 + B1) C]
        congr 1
        rw [F.add_comm A2 B2, F.add_assoc B2 A2 (A1 + B1), F.add_left_comm A2 A1 B1,
          ← F.add_assoc A1 A2 B1, F.add_comm B2, F.add_assoc (A1 + A2) B1 B2]
      exact hrearr _ _ _ _ _
    rw [hexp, huw, hvw] at hprod
    have hrearr4 : ∀ A B C D : K, (A + C) + (B + D) = (A + B) + (C + D) := by
      intro A B C D
      rw [F.add_assoc A C, F.add_left_comm C B D, ← F.add_assoc A B]
    cases swap
    · have hlin : linComb (tuple3 (α i * γ j + γ i * α j + γ i * γ j)
                                  (β i * γ j + γ i * β j + γ i * γ j) 0) (tuple3 u v w) = vZero := by
        rw [linComb_tuple3, ← hprod]
        funext r
        simp only [Bool.false_eq_true, ↓reduceIte, vAdd, vSmul, F.zero_mul, F.add_zero,
          F.left_distrib, F.right_distrib]
        exact hrearr4 _ _ _ _
      have hc := hindep _ hlin
      exact ⟨hc f0, hc f1⟩
    · have hlin : linComb (tuple3 (β i * γ j + γ i * β j + γ i * γ j)
                                  (α i * γ j + γ i * α j + γ i * γ j) 0) (tuple3 u v w) = vZero := by
        rw [linComb_tuple3, ← hprod]
        funext r
        simp only [↓reduceIte, vAdd, vSmul, F.zero_mul, F.add_zero, F.left_distrib, F.right_distrib]
        rw [hrearr4, F.add_comm (α i * γ j * v r + γ i * α j * v r)]
      have hc := hindep _ hlin
      exact ⟨hc f1, hc f0⟩
  by_cases hall0 : ∀ i : Fin 3, γ i = 0
  · have hw_mem : S.mem w := hspan.1 f2
    rcases hb_span.2 w hw_mem with ⟨e, he⟩
    have hrel : linComb (tuple3 (e f0 * α f0 + e f1 * α f1 + e f2 * α f2)
                                (e f0 * β f0 + e f1 * β f1 + e f2 * β f2)
                                (-(1 : K))) (tuple3 u v w) = vZero := by
      rw [linComb_tuple3]
      funext r
      have hr := congrFun he r
      simp only [linComb, finSum_three] at hr
      change w r = e f0 * b f0 r + e f1 * b f1 r + e f2 * b f2 r at hr
      rw [hb_eq f0, hb_eq f1, hb_eq f2, hall0 f0, hall0 f1, hall0 f2] at hr
      simp only [vAdd, vSmul, F.zero_mul, F.add_zero, F.left_distrib] at hr
      simp only [vAdd, vSmul, vZero]
      rw [F.neg_one_mul, ← F.add_right_neg (w r), hr]
      simp only [F.right_distrib, F.mul_assoc]
      have hrearr6 : ∀ a1 b1 a2 b2 a3 b3 : K,
          a1 + a2 + a3 + (b1 + b2 + b3) = (a1 + b1) + (a2 + b2) + (a3 + b3) := by
        intro a1 b1 a2 b2 a3 b3
        have h4 : ∀ x y z w : K, (x + z) + (y + w) = (x + y) + (z + w) := fun x y z w => by
          rw [F.add_assoc x z, F.add_left_comm z y w, ← F.add_assoc x y]
        rw [h4 (a1 + a2) (b1 + b2) a3 b3, h4 a1 b1 a2 b2]
      rw [hrearr6]
    exact F.neg_ne_zero F.one_ne_zero (hindep _ hrel f2)
  · have hex_ne : ∃ j : Fin 3, γ j ≠ 0 :=
      Classical.byContradiction fun hnone =>
        hall0 fun i => Classical.byContradiction fun hne => hnone ⟨i, hne⟩
    rcases hex_ne with ⟨j₀, hj₀⟩
    have hall_ne : ∀ i : Fin 3, γ i ≠ 0 := by
      intro i hi0
      have hij : i ≠ j₀ := fun heq => hj₀ (heq ▸ hi0)
      rcases heqs i j₀ hij with ⟨ha, hb_e⟩
      rw [hi0, F.zero_mul, F.zero_mul, F.add_zero, F.add_zero] at ha hb_e
      have hai : α i = 0 := by
        cases F.mul_eq_zero ha with
        | inl h => exact h
        | inr h => exact absurd h hj₀
      have hbi : β i = 0 := by
        cases F.mul_eq_zero hb_e with
        | inl h => exact h
        | inr h => exact absurd h hj₀
      have hbi0 : b i = vZero := by
        rw [hb_eq i, hai, hbi, hi0, vSmul_zero, vSmul_zero, vSmul_zero, vAdd_zero, vAdd_zero]
      have hdep : linComb (fun t : Fin 3 => if t = i then (1 : K) else 0) b = vZero := by
        rw [linComb_single i b, hbi0]
      exact F.one_ne_zero (by simpa using hb_indep _ hdep i)
    let tα : Fin 3 → K := fun i => α i * Field.inv (γ i)
    let tβ : Fin 3 → K := fun i => β i * Field.inv (γ i)
    have ht_eqs : ∀ i j : Fin 3, i ≠ j → tα i + tα j + 1 = 0 ∧ tβ i + tβ j + 1 = 0 := by
      intro i j hij
      rcases heqs i j hij with ⟨ha, hb_e⟩
      have hmul_ab : ∀ x y : K, x * γ j + γ i * y + γ i * γ j = 0 →
          x * Field.inv (γ i) + y * Field.inv (γ j) + 1 = 0 := by
        intro x y hxy
        have h1 := congrArg (· * (Field.inv (γ i) * Field.inv (γ j))) hxy
        rw [F.zero_mul, F.right_distrib, F.right_distrib] at h1
        have t1 : x * γ j * (Field.inv (γ i) * Field.inv (γ j)) = x * Field.inv (γ i) := by
          rw [F.mul_assoc x (γ j), F.mul_left_comm (γ j), F.mul_inv_cancel (hall_ne j), F.mul_one]
        have t2 : γ i * y * (Field.inv (γ i) * Field.inv (γ j)) = y * Field.inv (γ j) := by
          rw [F.mul_comm (γ i) y, F.mul_assoc y (γ i), ← F.mul_assoc (γ i),
            F.mul_inv_cancel (hall_ne i), F.one_mul]
        have t3 : γ i * γ j * (Field.inv (γ i) * Field.inv (γ j)) = 1 := by
          rw [F.mul_assoc (γ i), F.mul_left_comm (γ j), F.mul_inv_cancel (hall_ne j),
            F.mul_one, F.mul_inv_cancel (hall_ne i)]
        rw [t1, t2, t3] at h1
        exact h1
      exact ⟨hmul_ab (α i) (α j) ha, hmul_ab (β i) (β j) hb_e⟩
    have h02 := ht_eqs f0 f2 (by decide)
    have h12 := ht_eqs f1 f2 (by decide)
    have hta01 : tα f0 = tα f1 := by
      apply F.add_right_cancel (c := tα f2 + 1)
      rw [← F.add_assoc, ← F.add_assoc, h02.1, h12.1]
    have htb01 : tβ f0 = tβ f1 := by
      apply F.add_right_cancel (c := tβ f2 + 1)
      rw [← F.add_assoc, ← F.add_assoc, h02.2, h12.2]
    have hcancel_inv : ∀ x y : K, y ≠ 0 → y * (x * Field.inv y) = x := by
      intro x y hy
      rw [F.mul_comm x, ← F.mul_assoc, F.mul_inv_cancel hy, F.one_mul]
    have hα_rel : γ f1 * α f0 - γ f0 * α f1 = 0 := by
      have h1 := congrArg (fun x => γ f0 * (γ f1 * x)) hta01
      dsimp only [tα] at h1
      rw [F.mul_left_comm (γ f0) (γ f1), hcancel_inv _ _ (hall_ne f0),
        hcancel_inv _ _ (hall_ne f1)] at h1
      exact F.sub_eq_zero_of_eq h1
    have hβ_rel : γ f1 * β f0 - γ f0 * β f1 = 0 := by
      have h1 := congrArg (fun x => γ f0 * (γ f1 * x)) htb01
      dsimp only [tβ] at h1
      rw [F.mul_left_comm (γ f0) (γ f1), hcancel_inv _ _ (hall_ne f0),
        hcancel_inv _ _ (hall_ne f1)] at h1
      exact F.sub_eq_zero_of_eq h1
    have hdep : linComb (tuple3 (γ f1) (-(γ f0)) 0) b = vZero := by
      funext r
      simp only [linComb, finSum_three, tuple3, vZero, F.zero_mul, F.add_zero]
      change γ f1 * b f0 r + -(γ f0) * b f1 r = 0
      rw [hb_eq f0, hb_eq f1]
      simp only [vAdd, vSmul, F.left_distrib, F.neg_mul]
      rw [← F.mul_assoc (γ f1) (α f0), ← F.mul_assoc (γ f0) (α f1),
        ← F.mul_assoc (γ f1) (β f0), ← F.mul_assoc (γ f0) (β f1),
        ← F.mul_assoc (γ f1) (γ f0), ← F.mul_assoc (γ f0) (γ f1)]
      have hcomb : ∀ x1 y1 z1 x2 y2 z2 : K,
          (x1 + y1 + z1) + (-(x2) + -(y2) + -(z2)) = (x1 - x2) + (y1 - y2) + (z1 - z2) := by
        intro x1 y1 z1 x2 y2 z2
        simp only [F.sub_eq_add_neg]
        rw [F.add_assoc (x1 + y1) z1, F.add_left_comm z1 (-x2 + -y2), ← F.add_assoc (x1 + y1),
          F.add_assoc x1 y1, F.add_left_comm y1 (-x2), ← F.add_assoc x1]
      rw [hcomb, ← F.sub_mul, ← F.sub_mul, ← F.sub_mul, hα_rel, hβ_rel,
        F.mul_comm (γ f1) (γ f0), F.sub_self, F.zero_mul, F.zero_mul, F.zero_mul,
        F.add_zero, F.add_zero]
    exact hall_ne f1 (hb_indep _ hdep f0)

end Obstructions

/-! ## Section 6: Counterexamples & Sharp Structural Resolutions (Direct Sums, Tensor Products, Graphs, Ideals) -/

section Counterexamples

variable {K : Type u} [Field K]

/-- The 2D nilpotent evolution algebra A2: e0^2 = e0 + e1, e1^2 = -(e0 + e1). -/
def matA2 : StructMat K 2
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => -(1 : K)
  | ⟨1, _⟩, ⟨1, _⟩ => -(1 : K)

/-- The 2D simple (perfect) cyclic evolution algebra C2: f0^2 = f1, f1^2 = f0. -/
def matC2 : StructMat K 2
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0

theorem hereditary_A2 : IsHereditary (matA2 (K := K)) :=
  hereditary_dim_le_two (Nat.le_refl 2) matA2

theorem idealHereditary_A2 : IsIdealHereditary (matA2 (K := K)) :=
  idealHereditary_of_hereditary matA2 hereditary_A2

theorem hereditary_C2 : IsHereditary (matC2 (K := K)) :=
  hereditary_dim_le_two (Nat.le_refl 2) matC2

theorem idealHereditary_C2 : IsIdealHereditary (matC2 (K := K)) :=
  idealHereditary_of_hereditary matC2 hereditary_C2

/-! ### Theorem 3: Direct sums do NOT preserve heredity or ideal-heredity (over EVERY field K) -/

/-- The 3D ideal S = span{e0+e1, e2+e3, e0+e2} in A2 ⊕ A2. -/
def idealDirectSum : Ideal (directSum (matA2 (K := K)) (matA2 (K := K))) where
  mem x := x ⟨0, by omega⟩ - x ⟨1, by omega⟩ = x ⟨2, by omega⟩ - x ⟨3, by omega⟩
  zero_mem := by simp only [vZero, F.sub_self]
  add_mem := by
    intro x y hx hy
    simp only [vAdd]
    rw [F.add_sub_add, F.add_sub_add, hx, hy]
  smul_mem := by
    intro c x hx
    simp only [vSmul]
    rw [← F.mul_sub, ← F.mul_sub, hx]
  ideal_mem := by
    intro x y _
    -- In A2 ⊕ A2, (x*y)_0 = (x*y)_1 and (x*y)_2 = (x*y)_3!
    have h01 : evolMul (directSum matA2 matA2) x y ⟨0, by omega⟩ =
        evolMul (directSum matA2 matA2) x y ⟨1, by omega⟩ := by
      simp only [evolMul, finSum_four, directSum, matA2]; rfl
    have h23 : evolMul (directSum matA2 matA2) x y ⟨2, by omega⟩ =
        evolMul (directSum matA2 matA2) x y ⟨3, by omega⟩ := by
      simp only [evolMul, finSum_four, directSum, matA2]; rfl
    rw [h01, h23, F.sub_self, F.sub_self]

theorem directSum_not_idealHereditary :
    ¬ IsIdealHereditary (directSum (matA2 (K := K)) (matA2 (K := K))) := by
  intro hIH
  let M := directSum (matA2 (K := K)) (matA2 (K := K))
  let u : Vec K 4 := tuple4 1 1 0 0
  let v : Vec K 4 := tuple4 0 0 1 1
  let w : Vec K 4 := tuple4 1 0 1 0
  have hspan : IsSpanning (idealDirectSum (K := K)).toSubspace (tuple3 u v w) := by
    constructor
    · intro i; match i with
      | ⟨0, _⟩ => simp [tuple3, u, tuple4, idealDirectSum]
      | ⟨1, _⟩ => simp [tuple3, v, tuple4, idealDirectSum]
      | ⟨2, _⟩ => simp [tuple3, w, tuple4, idealDirectSum]
    · intro x hx
      refine ⟨tuple3 (x ⟨1, by omega⟩) (x ⟨3, by omega⟩) (x ⟨0, by omega⟩ - x ⟨1, by omega⟩), ?_⟩
      rw [linComb_tuple3]
      funext r
      match r with
      | ⟨0, _⟩ =>
        simp only [vAdd, vSmul, u, v, w, tuple4, F.mul_one, F.mul_zero, F.add_zero]
        rw [F.sub_eq_add_neg, F.add_comm (x ⟨0, by omega⟩), ← F.add_assoc, F.add_right_neg, F.zero_add]
      | ⟨1, _⟩ =>
        simp only [vAdd, vSmul, u, v, w, tuple4, F.mul_one, F.mul_zero, F.add_zero]
      | ⟨2, _⟩ =>
        simp only [vAdd, vSmul, u, v, w, tuple4, F.mul_one, F.mul_zero, F.zero_add]
        rw [hx, F.sub_eq_add_neg, F.add_comm (x ⟨2, by omega⟩), ← F.add_assoc, F.add_right_neg, F.zero_add]
      | ⟨3, _⟩ =>
        simp only [vAdd, vSmul, u, v, w, tuple4, F.mul_one, F.mul_zero, F.zero_add, F.add_zero]
  have hindep : IsLinIndep (tuple3 u v w) := by
    intro c hc i
    have h1 := congrFun hc ⟨1, by omega⟩
    have h3 := congrFun hc ⟨3, by omega⟩
    have h0 := congrFun hc ⟨0, by omega⟩
    simp only [linComb, finSum_three, tuple3, u, v, w, tuple4, vZero,
      F.mul_one, F.mul_zero, F.add_zero, F.zero_add] at h1 h3 h0
    rw [h1, F.zero_add] at h0
    match i with
    | ⟨0, _⟩ => exact h1
    | ⟨1, _⟩ => exact h3
    | ⟨2, _⟩ => exact h0
  have h3val : (3 : Fin (2 + 2)).val = 3 := rfl
  have huu : evolMul M u u = vZero := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, M, directSum, matA2, u, tuple4, vZero, h3val]
  have hvv : evolMul M v v = vZero := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, M, directSum, matA2, v, tuple4, vZero, h3val]
  have huv : evolMul M u v = vZero := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, M, directSum, matA2, u, v, tuple4, vZero]
  have huw : evolMul M u w = u := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, M, directSum, matA2, u, w, tuple4, h3val]
  have hvw : evolMul M v w = v := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, M, directSum, matA2, v, w, tuple4, h3val]
  have hww : evolMul M w w = vAdd u v := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, M, directSum, matA2, u, v, w, tuple4, vAdd, h3val]
  exact not_evol_S3 M idealDirectSum.toSubspace u v w false hspan hindep huu hvv huv huw hvw hww
    (hIH idealDirectSum)

theorem directSum_not_hereditary :
    ¬ IsHereditary (directSum (matA2 (K := K)) (matA2 (K := K))) :=
  fun hH => directSum_not_idealHereditary (idealHereditary_of_hereditary _ hH)

/-- Moreover, (A2 ⊕ A2)^2 IS an evolution algebra (a 2D zero algebra), even though A2 ⊕ A2 is not ideal-hereditary. -/
theorem square_evol_not_idealHereditary_dim4 :
    IsEvolutionSubspace (directSum (matA2 (K := K)) (matA2 (K := K)))
      (squareIdeal (directSum (matA2 (K := K)) (matA2 (K := K)))).toSubspace ∧
    ¬ IsIdealHereditary (directSum (matA2 (K := K)) (matA2 (K := K))) := by
  refine ⟨?_, directSum_not_idealHereditary⟩
  let M := directSum (matA2 (K := K)) (matA2 (K := K))
  let u : Vec K 4 := tuple4 1 1 0 0
  let v : Vec K 4 := tuple4 0 0 1 1
  refine ⟨2, tuple2 u v, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i; match i with
    | ⟨0, _⟩ =>
      refine ⟨tuple4 1 0 0 0, ?_⟩
      funext r; match r with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
        simp [finSum_four, directSum, matA2, tuple2, u, tuple4]
    | ⟨1, _⟩ =>
      refine ⟨tuple4 0 0 1 0, ?_⟩
      funext r; match r with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
        simp [finSum_four, directSum, matA2, tuple2, v, tuple4]
  · rintro x ⟨c, rfl⟩
    refine ⟨tuple2 (c ⟨0, by omega⟩ - c ⟨1, by omega⟩) (c ⟨2, by omega⟩ - c ⟨3, by omega⟩), ?_⟩
    rw [linComb_tuple2]
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [finSum_four, directSum, matA2, vAdd, vSmul, u, v, tuple4,
        F.mul_neg, F.sub_eq_add_neg]
  · intro c hc i
    have h0 := congrFun hc ⟨0, by omega⟩
    have h2 := congrFun hc ⟨2, by omega⟩
    simp only [linComb, finSum_two, tuple2, u, v, tuple4, vZero,
      F.mul_one, F.mul_zero, F.add_zero, F.zero_add] at h0 h2
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h2
  · intro i j hij
    have huv : evolMul M u v = vZero := by
      funext r; match r with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
        simp [evolMul, finSum_four, M, directSum, matA2, u, v, tuple4, vZero]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
    | ⟨0, _⟩, ⟨1, _⟩ => exact huv
    | ⟨1, _⟩, ⟨0, _⟩ => rw [evolMul_comm]; exact huv
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij

/-! ### Theorem 4: Tensor products do NOT preserve heredity or ideal-heredity (even with indecomposable/simple factors!) -/

/-- In A2 ⊗ C2 (basis order: 0=(e0,f0), 1=(e0,f1), 2=(e1,f0), 3=(e1,f1)):
    e0⊗f0 ^2 = e0⊗f1 + e1⊗f1 (indices 1,3),
    e0⊗f1 ^2 = e0⊗f0 + e1⊗f0 (indices 0,2),
    e1⊗f0 ^2 = -(e0⊗f1 + e1⊗f1),
    e1⊗f1 ^2 = -(e0⊗f0 + e1⊗f0).
    The 3D ideal S = span{u = e0⊗f0 + e1⊗f0, v = e0⊗f1 + e1⊗f1, w = e0⊗f0 + e0⊗f1}
    is characterized by x_0 - x_2 = x_1 - x_3. -/
def idealTensorProd : Ideal (tensorProd (by omega : 0 < 2) (matA2 (K := K)) (matC2 (K := K))) where
  mem x := x ⟨0, by omega⟩ - x ⟨2, by omega⟩ = x ⟨1, by omega⟩ - x ⟨3, by omega⟩
  zero_mem := by simp only [vZero, F.sub_self]
  add_mem := by
    intro x y hx hy
    simp only [vAdd]
    rw [F.add_sub_add, F.add_sub_add, hx, hy]
  smul_mem := by
    intro c x hx
    simp only [vSmul]
    rw [← F.mul_sub, ← F.mul_sub, hx]
  ideal_mem := by
    intro x y _
    have h02 : evolMul (tensorProd (by omega : 0 < 2) matA2 matC2) x y ⟨0, by omega⟩ =
        evolMul (tensorProd (by omega : 0 < 2) matA2 matC2) x y ⟨2, by omega⟩ := by
      simp only [evolMul, finSum_four, tensorProd, matA2, matC2]; rfl
    have h13 : evolMul (tensorProd (by omega : 0 < 2) matA2 matC2) x y ⟨1, by omega⟩ =
        evolMul (tensorProd (by omega : 0 < 2) matA2 matC2) x y ⟨3, by omega⟩ := by
      simp only [evolMul, finSum_four, tensorProd, matA2, matC2]; rfl
    rw [h02, h13, F.sub_self, F.sub_self]

theorem tensorProd_not_idealHereditary :
    ¬ IsIdealHereditary (tensorProd (by omega : 0 < 2) (matA2 (K := K)) (matC2 (K := K))) := by
  intro hIH
  let M := tensorProd (by omega : 0 < 2) (matA2 (K := K)) (matC2 (K := K))
  let u : Vec K 4 := tuple4 1 0 1 0
  let v : Vec K 4 := tuple4 0 1 0 1
  let w : Vec K 4 := tuple4 1 1 0 0
  have hspan : IsSpanning (idealTensorProd (K := K)).toSubspace (tuple3 u v w) := by
    constructor
    · intro i; match i with
      | ⟨0, _⟩ => simp only [tuple3, u, tuple4, idealTensorProd, F.sub_self]
      | ⟨1, _⟩ => simp only [tuple3, v, tuple4, idealTensorProd, F.sub_self]
      | ⟨2, _⟩ => simp only [tuple3, w, tuple4, idealTensorProd, F.sub_zero]
    · intro x hx
      refine ⟨tuple3 (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨0, by omega⟩ - x ⟨2, by omega⟩), ?_⟩
      rw [linComb_tuple3]
      funext r; match r with
      | ⟨0, _⟩ =>
        simp only [vAdd, vSmul, u, v, w, tuple4, F.mul_one, F.mul_zero, F.add_zero]
        rw [F.sub_eq_add_neg, F.add_comm (x ⟨0, by omega⟩), ← F.add_assoc, F.add_right_neg, F.zero_add]
      | ⟨1, _⟩ =>
        simp only [vAdd, vSmul, u, v, w, tuple4, F.mul_one, F.mul_zero, F.zero_add]
        rw [hx, F.sub_eq_add_neg, F.add_comm (x ⟨1, by omega⟩), ← F.add_assoc, F.add_right_neg, F.zero_add]
      | ⟨2, _⟩ =>
        simp only [vAdd, vSmul, u, v, w, tuple4, F.mul_one, F.mul_zero, F.add_zero]
      | ⟨3, _⟩ =>
        simp only [vAdd, vSmul, u, v, w, tuple4, F.mul_one, F.mul_zero, F.zero_add, F.add_zero]
  have hindep : IsLinIndep (tuple3 u v w) := by
    intro c hc i
    have h2 := congrFun hc ⟨2, by omega⟩
    have h3 := congrFun hc ⟨3, by omega⟩
    have h0 := congrFun hc ⟨0, by omega⟩
    simp only [linComb, finSum_three, tuple3, u, v, w, tuple4, vZero,
      F.mul_one, F.mul_zero, F.add_zero, F.zero_add] at h2 h3 h0
    rw [h2, F.zero_add] at h0
    match i with
    | ⟨0, _⟩ => exact h2
    | ⟨1, _⟩ => exact h3
    | ⟨2, _⟩ => exact h0
  have h3val : (3 : Fin (2 * 2)).val = 3 := rfl
  have huu : evolMul M u u = vZero := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, M, tensorProd, matA2, matC2, u, tuple4, vZero, h3val]
  have hvv : evolMul M v v = vZero := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, M, tensorProd, matA2, matC2, v, tuple4, vZero]
  have huv : evolMul M u v = vZero := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, M, tensorProd, matA2, matC2, u, v, tuple4, vZero]
  have huw : evolMul M u w = v := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, M, tensorProd, matA2, matC2, u, v, w, tuple4, h3val]
  have hvw : evolMul M v w = u := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, M, tensorProd, matA2, matC2, u, v, w, tuple4]
  have hww : evolMul M w w = vAdd u v := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, M, tensorProd, matA2, matC2, u, v, w, tuple4, vAdd, h3val]
  exact not_evol_S3 M idealTensorProd.toSubspace u v w true hspan hindep huu hvv huv huw hvw hww
    (hIH idealTensorProd)

theorem tensorProd_not_hereditary :
    ¬ IsHereditary (tensorProd (by omega : 0 < 2) (matA2 (K := K)) (matC2 (K := K))) :=
  fun hH => tensorProd_not_idealHereditary (idealHereditary_of_hereditary _ hH)

/-! ### Theorem 5: Sharp Graph-Detection Dichotomy (|K| ≥ 3 vs |K| = 2) -/

/-- 3D non-hereditary algebra E3: e0^2 = e0 + e1, e1^2 = -(e0 + e1), e2^2 = -e1 + e2. -/
def matE3 : StructMat K 3
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => -(1 : K)
  | ⟨1, _⟩, ⟨1, _⟩ => -(1 : K)
  | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => -(1 : K)
  | ⟨2, _⟩, ⟨2, _⟩ => 1

/-- 3D perfect algebra E3'(α): e0^2 = e0 + e1, e1^2 = e0 + α e1, e2^2 = -e1 + e2. -/
def matE3' (α : K) : StructMat K 3
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => α
  | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => -(1 : K)
  | ⟨2, _⟩, ⟨2, _⟩ => 1

/-- E3 and E3'(α) have the exact same digraph whenever α ≠ 0. -/
theorem sameGraph_E3_E3' {α : K} (hα0 : α ≠ 0) : SameGraph (matE3 (K := K)) (matE3' α) := by
  intro i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨2, _⟩ =>
    exact Iff.rfl
  | ⟨1, _⟩, ⟨0, _⟩ =>
    exact ⟨fun _ => F.one_ne_zero, fun _ => F.neg_ne_zero F.one_ne_zero⟩
  | ⟨1, _⟩, ⟨1, _⟩ =>
    exact ⟨fun _ => hα0, fun _ => F.neg_ne_zero F.one_ne_zero⟩

/-- E3'(α) is perfect whenever α ≠ 1 (explicit inverse matrix). -/
theorem perfect_E3' {α : K} (hα1 : α ≠ 1) : IsPerfect (matE3' α) := by
  have hd : α - 1 ≠ 0 := fun h => hα1 (F.eq_of_sub_eq_zero h)
  let d := Field.inv (α - 1)
  let Minv : StructMat K 3
    | ⟨0, _⟩, ⟨0, _⟩ => α * d
    | ⟨0, _⟩, ⟨1, _⟩ => -d
    | ⟨0, _⟩, ⟨2, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => -d
    | ⟨1, _⟩, ⟨1, _⟩ => d
    | ⟨1, _⟩, ⟨2, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ => -d
    | ⟨2, _⟩, ⟨1, _⟩ => d
    | ⟨2, _⟩, ⟨2, _⟩ => 1
  have h1 : α * d + (-d) = 1 := by
    calc α * d + (-d) = α * d - 1 * d := by rw [F.one_mul]; rfl
    _ = (α - 1) * d := (F.sub_mul α 1 d).symm
    _ = 1 := F.mul_inv_cancel hd
  have h2 : (-d) + α * d = 1 := by rw [F.add_comm]; exact h1
  refine ⟨Minv, ?_, ?_⟩
  · intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      simp only [finSum_three, matE3', Minv, ↓reduceIte, F.one_mul, F.zero_mul, F.add_zero]
      exact h1
    | ⟨0, _⟩, ⟨1, _⟩ =>
      simp only [finSum_three, matE3', Minv, F.one_mul, F.zero_mul, F.add_zero, F.add_left_neg]
      rfl
    | ⟨0, _⟩, ⟨2, _⟩ =>
      simp only [finSum_three, matE3', Minv, F.mul_zero, F.zero_mul, F.add_zero]
      rfl
    | ⟨1, _⟩, ⟨0, _⟩ =>
      simp only [finSum_three, matE3', Minv, F.one_mul, F.zero_mul, F.mul_neg, F.add_right_neg]
      rfl
    | ⟨1, _⟩, ⟨1, _⟩ =>
      simp only [finSum_three, matE3', Minv, ↓reduceIte, F.one_mul, F.zero_mul, F.add_zero]
      exact h2
    | ⟨1, _⟩, ⟨2, _⟩ =>
      simp only [finSum_three, matE3', Minv, F.mul_zero, F.zero_mul, F.add_zero]
      rfl
    | ⟨2, _⟩, ⟨0, _⟩ =>
      simp only [finSum_three, matE3', Minv, F.zero_mul, F.zero_add, F.one_mul, F.neg_one_mul,
        F.neg_neg, F.add_right_neg]
      rfl
    | ⟨2, _⟩, ⟨1, _⟩ =>
      simp only [finSum_three, matE3', Minv, F.zero_mul, F.zero_add, F.one_mul, F.neg_one_mul,
        F.add_left_neg]
      rfl
    | ⟨2, _⟩, ⟨2, _⟩ =>
      simp only [finSum_three, matE3', Minv, ↓reduceIte, F.mul_zero, F.zero_add, F.one_mul]
  · intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      simp only [finSum_three, matE3', Minv, ↓reduceIte, F.mul_one, F.zero_mul, F.add_zero]
      exact h1
    | ⟨0, _⟩, ⟨1, _⟩ =>
      simp only [finSum_three, matE3', Minv, F.mul_one, F.zero_mul, F.add_zero, F.neg_mul,
        F.mul_comm d α, F.add_right_neg]
      rfl
    | ⟨0, _⟩, ⟨2, _⟩ =>
      simp only [finSum_three, matE3', Minv, F.mul_zero, F.zero_mul, F.add_zero]
      rfl
    | ⟨1, _⟩, ⟨0, _⟩ =>
      simp only [finSum_three, matE3', Minv, F.mul_one, F.zero_mul, F.add_zero, F.add_left_neg]
      rfl
    | ⟨1, _⟩, ⟨1, _⟩ =>
      simp only [finSum_three, matE3', Minv, ↓reduceIte, F.mul_one, F.zero_mul, F.add_zero,
        F.mul_comm d α]
      exact h2
    | ⟨1, _⟩, ⟨2, _⟩ =>
      simp only [finSum_three, matE3', Minv, F.mul_zero, F.zero_mul, F.add_zero]
      rfl
    | ⟨2, _⟩, ⟨0, _⟩ =>
      simp only [finSum_three, matE3', Minv, F.mul_one, F.mul_zero, F.add_zero, F.add_left_neg]
      rfl
    | ⟨2, _⟩, ⟨1, _⟩ =>
      simp only [finSum_three, matE3', Minv, F.mul_one, F.one_mul, F.mul_comm d α]
      rw [h2, F.add_right_neg]; rfl
    | ⟨2, _⟩, ⟨2, _⟩ =>
      simp only [finSum_three, matE3', Minv, ↓reduceIte, F.mul_zero, F.zero_add, F.one_mul]

/-- The 2D ideal I = E3^2 = span{e0+e1, e0+e2} in E3 is isomorphic to U2. -/
def idealE3 : Ideal (matE3 (K := K)) where
  mem x := x ⟨0, by omega⟩ = x ⟨1, by omega⟩ + x ⟨2, by omega⟩
  zero_mem := by simp only [vZero, F.add_zero]
  add_mem := by
    intro x y hx hy
    simp only [vAdd]
    rw [hx, hy, F.add_assoc, F.add_left_comm (x ⟨2, by omega⟩), ← F.add_assoc]
  smul_mem := by
    intro c x hx
    simp only [vSmul]
    rw [hx, F.left_distrib]
  ideal_mem := by
    intro x y _
    simp [evolMul, finSum_three, matE3, F.mul_neg]
    rw [F.add_assoc, F.add_left_neg, F.add_zero]

theorem not_idealHereditary_E3 : ¬ IsIdealHereditary (matE3 (K := K)) := by
  intro hIH
  let v : Vec K 3 := tuple3 1 1 0
  let w : Vec K 3 := tuple3 1 0 1
  have hspan : IsSpanning (idealE3 (K := K)).toSubspace (tuple2 v w) := by
    constructor
    · intro i; match i with
      | ⟨0, _⟩ => simp only [tuple2, v, tuple3, idealE3, F.add_zero]
      | ⟨1, _⟩ => simp only [tuple2, w, tuple3, idealE3, F.zero_add]
    · intro x hx
      refine ⟨tuple2 (x ⟨1, by omega⟩) (x ⟨2, by omega⟩), ?_⟩
      rw [linComb_tuple2]
      funext r; match r with
      | ⟨0, _⟩ => simp [vAdd, vSmul, v, w, tuple3]; exact hx
      | ⟨1, _⟩ => simp only [vAdd, vSmul, v, w, tuple3, F.mul_one, F.mul_zero, F.add_zero]
      | ⟨2, _⟩ => simp only [vAdd, vSmul, v, w, tuple3, F.mul_one, F.mul_zero, F.zero_add]
  have hindep : IsLinIndep (tuple2 v w) := by
    intro c hc i
    have h1 := congrFun hc ⟨1, by omega⟩
    have h2 := congrFun hc ⟨2, by omega⟩
    simp only [linComb, finSum_two, tuple2, v, w, tuple3, vZero,
      F.mul_one, F.mul_zero, F.add_zero, F.zero_add] at h1 h2
    match i with
    | ⟨0, _⟩ => exact h1
    | ⟨1, _⟩ => exact h2
  have hvv : evolMul matE3 v v = vZero := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ =>
      simp only [evolMul, finSum_three, matE3, v, tuple3, vZero,
        F.one_mul, F.mul_one, F.zero_mul, F.add_zero, F.add_right_neg]
    | ⟨2, _⟩ =>
      simp only [evolMul, finSum_three, matE3, v, tuple3, vZero,
        F.zero_mul, F.mul_zero, F.add_zero]
  have hvw : evolMul matE3 v w = v := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      simp [evolMul, finSum_three, matE3, v, w, tuple3]
  have hww : evolMul matE3 w w = w := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      simp [evolMul, finSum_three, matE3, w, tuple3]
  exact not_evol_U2 matE3 idealE3.toSubspace v w hspan hindep hvv hvw hww (hIH idealE3)

/-- Theorem 5a: Over EVERY field K with |K| ≥ 3, neither heredity nor ideal-heredity is detected by the graph
    (minimal witness in dimension 3). -/
theorem not_graph_detected_of_card_ge_three (h3 : ∃ α : K, α ≠ 0 ∧ α ≠ 1) :
    ∃ (M₁ M₂ : StructMat K 3), SameGraph M₁ M₂ ∧
      IsHereditary M₁ ∧ IsIdealHereditary M₁ ∧
      ¬ IsHereditary M₂ ∧ ¬ IsIdealHereditary M₂ := by
  rcases h3 with ⟨α, hα0, hα1⟩
  have hH1 : IsHereditary (matE3' α) := hereditary_of_perfect (matE3' α) (perfect_E3' hα1)
  refine ⟨matE3' α, matE3, fun i j => (sameGraph_E3_E3' hα0 i j).symm,
    hH1, idealHereditary_of_hereditary _ hH1,
    fun h => not_idealHereditary_E3 (idealHereditary_of_hereditary _ h),
    not_idealHereditary_E3⟩

/-- Theorem 5b: Over F_2 (|K| = 2), the graph uniquely determines the structure matrix, hence trivially detects heredity. -/
theorem graph_detected_of_card_eq_two {n : Nat} (h2 : ∀ x : K, x = 0 ∨ x = 1)
    (M₁ M₂ : StructMat K n) (hG : SameGraph M₁ M₂) : M₁ = M₂ := by
  funext i j
  cases h2 (M₁ i j) with
  | inl h10 =>
    rw [h10]
    symm
    cases h2 (M₂ i j) with
    | inl h20 => exact h20
    | inr h21 =>
      exfalso
      have := (hG i j).mpr (by rw [h21]; exact F.one_ne_zero)
      exact this h10
  | inr h11 =>
    rw [h11]
    symm
    cases h2 (M₂ i j) with
    | inl h20 =>
      exfalso
      have := (hG i j).mp (by rw [h11]; exact F.one_ne_zero)
      exact this h20
    | inr h21 => exact h21

/-! ### Theorem 6: Ideal-hereditary is STRICTLY weaker than hereditary (dimension 4, over EVERY field K) -/

/-- The 4D algebra E4: e0^2 = e0 + e1, e1^2 = -(e0 + e1), e2^2 = e2 + e3, e3^2 = -e1. -/
def matE4 : StructMat K 4
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨0, _⟩, ⟨3, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => -(1 : K)
  | ⟨1, _⟩, ⟨1, _⟩ => -(1 : K)
  | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨3, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨3, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 0
  | ⟨3, _⟩, ⟨1, _⟩ => -(1 : K)
  | ⟨3, _⟩, ⟨2, _⟩ => 0
  | ⟨3, _⟩, ⟨3, _⟩ => 0

/-- Helper: E4 is ideal-hereditary (complete explicit classification of all ideals of E4). -/
theorem idealHereditary_E4 : IsIdealHereditary (matE4 (K := K)) := by
  intro I
  let e0 : Vec K 4 := stdBasis ⟨0, by omega⟩
  let e1 : Vec K 4 := stdBasis ⟨1, by omega⟩
  let e2 : Vec K 4 := stdBasis ⟨2, by omega⟩
  let e3 : Vec K 4 := stdBasis ⟨3, by omega⟩
  -- Key ideal closure helpers
  have hmul_e2 : ∀ x : Vec K 4, evolMul matE4 x e2 = vSmul (x ⟨2, by omega⟩) (vAdd e2 e3) := by
    intro x; funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, matE4, e2, e3, stdBasis, vSmul, vAdd]
  have hmul_e3 : ∀ x : Vec K 4, evolMul matE4 x e3 = vSmul (-(x ⟨3, by omega⟩)) e1 := by
    intro x; funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, matE4, e1, e3, stdBasis, vSmul, F.mul_neg]
  have he1_sq : evolMul matE4 e1 e1 = vNeg (vAdd e0 e1) := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, matE4, e0, e1, stdBasis, vNeg, vAdd]
  -- Helper: if e1 ∈ I then e0 ∈ I
  have he0_of_e1 : I.mem e1 → I.mem e0 := by
    intro he1
    have hsq : I.mem (vNeg (vAdd e0 e1)) := by rw [← he1_sq]; exact I.ideal_mem e1 he1
    have hsum : I.mem (vAdd e0 e1) := by
      have := I.neg_mem hsq
      have heq : vNeg (vNeg (vAdd e0 e1)) = vAdd e0 e1 := by
        funext r; simp only [vNeg, F.neg_neg]
      rw [heq] at this; exact this
    have heq0 : e0 = vSub (vAdd e0 e1) e1 := by
      funext r; simp only [vSub, vAdd, F.sub_eq_add_neg, F.add_assoc, F.add_right_neg, F.add_zero]
    rw [heq0]; exact I.sub_mem hsum he1
  -- Case split 1: does I contain a vector with nonzero coordinate 2?
  by_cases hc2 : ∃ x : Vec K 4, I.mem x ∧ x ⟨2, by omega⟩ ≠ 0
  · rcases hc2 with ⟨x, hx, hx2⟩
    have he23 : I.mem (vAdd e2 e3) := by
      have h1 : I.mem (vSmul (x ⟨2, by omega⟩) (vAdd e2 e3)) := by
        rw [← hmul_e2 x]; exact I.ideal_mem e2 hx
      have h2 := I.smul_mem (Field.inv (x ⟨2, by omega⟩)) h1
      have heq : vSmul (Field.inv (x ⟨2, by omega⟩)) (vSmul (x ⟨2, by omega⟩) (vAdd e2 e3)) = vAdd e2 e3 := by
        funext r; simp only [vSmul, ← F.mul_assoc, F.inv_mul_cancel hx2, F.one_mul]
      rw [heq] at h2; exact h2
    have he1 : I.mem e1 := by
      have h1 : I.mem (vSmul (-(1 : K)) e1) := by
        have hv : (vAdd e2 e3) ⟨3, by omega⟩ = 1 := by
          simp [vAdd, e2, e3, stdBasis]
        have := I.ideal_mem e3 he23
        rw [hmul_e3, hv] at this; exact this
      have h2 := I.neg_mem h1
      have heq : vNeg (vSmul (-(1 : K)) e1) = e1 := by
        funext r; simp [vNeg, vSmul, F.neg_one_mul]
      rw [heq] at h2; exact h2
    have he0 : I.mem e0 := he0_of_e1 he1
    -- Subcase 1a: ∀ y ∈ I, y 2 = y 3 => I = span{e0, e1, e2 + e3}
    by_cases heq23 : ∀ y : Vec K 4, I.mem y → y ⟨2, by omega⟩ = y ⟨3, by omega⟩
    · refine ⟨3, tuple3 e0 e1 (vAdd e2 e3), ⟨?_, ?_⟩, ?_, ?_⟩
      · intro i; match i with
        | ⟨0, _⟩ => exact he0
        | ⟨1, _⟩ => exact he1
        | ⟨2, _⟩ => exact he23
      · intro y hy
        refine ⟨tuple3 (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) (y ⟨2, by omega⟩), ?_⟩
        rw [linComb_tuple3]
        funext r; match r with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [vAdd, vSmul, e0, e1, e2, e3, stdBasis]
        | ⟨3, _⟩ => simp [vAdd, vSmul, e0, e1, e2, e3, stdBasis]; exact (heq23 y hy).symm
      · intro c hc i
        have h0 := congrFun hc ⟨0, by omega⟩
        have h1 := congrFun hc ⟨1, by omega⟩
        have h2 := congrFun hc ⟨2, by omega⟩
        simp [linComb, finSum_three, tuple3, e0, e1, e2, e3, stdBasis, vAdd, vZero] at h0 h1 h2
        match i with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact h1
        | ⟨2, _⟩ => exact h2
      · intro i j hij
        have he01 : evolMul matE4 e0 e1 = vZero := evolMul_stdBasis_ne matE4 (by decide)
        have he023 : evolMul matE4 e0 (vAdd e2 e3) = vZero := by
          rw [evolMul_add_right, evolMul_stdBasis_ne matE4 (by decide),
            evolMul_stdBasis_ne matE4 (by decide), vAdd_zero]
        have he123 : evolMul matE4 e1 (vAdd e2 e3) = vZero := by
          rw [evolMul_add_right, evolMul_stdBasis_ne matE4 (by decide),
            evolMul_stdBasis_ne matE4 (by decide), vAdd_zero]
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij
        | ⟨0, _⟩, ⟨1, _⟩ => exact he01
        | ⟨1, _⟩, ⟨0, _⟩ => rw [evolMul_comm]; exact he01
        | ⟨0, _⟩, ⟨2, _⟩ => exact he023
        | ⟨2, _⟩, ⟨0, _⟩ => rw [evolMul_comm]; exact he023
        | ⟨1, _⟩, ⟨2, _⟩ => exact he123
        | ⟨2, _⟩, ⟨1, _⟩ => rw [evolMul_comm]; exact he123
    · -- Subcase 1b: ∃ y ∈ I with y 2 ≠ y 3 => I = E4 (stdBasis is natural basis!)
      have hex_ne : ∃ y : Vec K 4, I.mem y ∧ y ⟨2, by omega⟩ ≠ y ⟨3, by omega⟩ :=
        Classical.byContradiction fun hnone =>
          heq23 fun y hy => Classical.byContradiction fun hne => hnone ⟨y, hy, hne⟩
      rcases hex_ne with ⟨y, hy, hy23⟩
      have hdiff_ne : y ⟨3, by omega⟩ - y ⟨2, by omega⟩ ≠ 0 :=
        fun h => hy23 (F.eq_of_sub_eq_zero h).symm
      have he3 : I.mem e3 := by
        let z := vSub y (vAdd (vAdd (vSmul (y ⟨0, by omega⟩) e0) (vSmul (y ⟨1, by omega⟩) e1))
          (vSmul (y ⟨2, by omega⟩) (vAdd e2 e3)))
        have hz_mem : I.mem z :=
          I.sub_mem hy (I.add_mem (I.add_mem (I.smul_mem _ he0) (I.smul_mem _ he1)) (I.smul_mem _ he23))
        have hz_eq : z = vSmul (y ⟨3, by omega⟩ - y ⟨2, by omega⟩) e3 := by
          funext r; match r with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
            simp [z, vSub, vAdd, vSmul, e0, e1, e2, e3, stdBasis]
        rw [hz_eq] at hz_mem
        have h2 := I.smul_mem (Field.inv (y ⟨3, by omega⟩ - y ⟨2, by omega⟩)) hz_mem
        have heq : vSmul (Field.inv (y ⟨3, by omega⟩ - y ⟨2, by omega⟩))
            (vSmul (y ⟨3, by omega⟩ - y ⟨2, by omega⟩) e3) = e3 := by
          funext r; simp only [vSmul, ← F.mul_assoc, F.inv_mul_cancel hdiff_ne, F.one_mul]
        rw [heq] at h2; exact h2
      have he2 : I.mem e2 := by
        have heq : e2 = vSub (vAdd e2 e3) e3 := by
          funext r; simp only [vSub, vAdd, F.sub_eq_add_neg, F.add_assoc, F.add_right_neg, F.add_zero]
        rw [heq]; exact I.sub_mem he23 he3
      refine ⟨4, stdBasis, ⟨?_, fun z _ => ⟨z, (linComb_stdBasis z).symm⟩⟩, ?_,
        fun i j hij => evolMul_stdBasis_ne matE4 hij⟩
      · intro i; match i with
        | ⟨0, _⟩ => exact he0
        | ⟨1, _⟩ => exact he1
        | ⟨2, _⟩ => exact he2
        | ⟨3, _⟩ => exact he3
      · intro c hc i; have := congrFun hc i; rw [linComb_stdBasis] at this; exact this
  · -- Case 2: ∀ x ∈ I, x 2 = 0
    have hall2 : ∀ x : Vec K 4, I.mem x → x ⟨2, by omega⟩ = 0 :=
      fun x hx => Classical.byContradiction fun hne => hc2 ⟨x, hx, hne⟩
    -- Subcase 2a: ∃ x ∈ I with x 3 ≠ 0 => I = span{e0, e1, e3}
    by_cases hc3 : ∃ x : Vec K 4, I.mem x ∧ x ⟨3, by omega⟩ ≠ 0
    · rcases hc3 with ⟨x, hx, hx3⟩
      have he1 : I.mem e1 := by
        have h1 : I.mem (vSmul (-(x ⟨3, by omega⟩)) e1) := by
          rw [← hmul_e3 x]; exact I.ideal_mem e3 hx
        have h2 := I.smul_mem (Field.inv (-(x ⟨3, by omega⟩))) h1
        have heq : vSmul (Field.inv (-(x ⟨3, by omega⟩))) (vSmul (-(x ⟨3, by omega⟩)) e1) = e1 := by
          funext r; simp only [vSmul, ← F.mul_assoc, F.inv_mul_cancel (F.neg_ne_zero hx3), F.one_mul]
        rw [heq] at h2; exact h2
      have he0 : I.mem e0 := he0_of_e1 he1
      have he3 : I.mem e3 := by
        let z := vSub x (vAdd (vSmul (x ⟨0, by omega⟩) e0) (vSmul (x ⟨1, by omega⟩) e1))
        have hz_mem : I.mem z := I.sub_mem hx (I.add_mem (I.smul_mem _ he0) (I.smul_mem _ he1))
        have hz_eq : z = vSmul (x ⟨3, by omega⟩) e3 := by
          funext r; match r with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ =>
            simp [z, vSub, vAdd, vSmul, e0, e1, e3, stdBasis]
          | ⟨2, _⟩ =>
            simp [z, vSub, vAdd, vSmul, e0, e1, e3, stdBasis]; exact hall2 x hx
        rw [hz_eq] at hz_mem
        have h2 := I.smul_mem (Field.inv (x ⟨3, by omega⟩)) hz_mem
        have heq : vSmul (Field.inv (x ⟨3, by omega⟩)) (vSmul (x ⟨3, by omega⟩) e3) = e3 := by
          funext r; simp only [vSmul, ← F.mul_assoc, F.inv_mul_cancel hx3, F.one_mul]
        rw [heq] at h2; exact h2
      refine ⟨3, tuple3 e0 e1 e3, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro i; match i with
        | ⟨0, _⟩ => exact he0
        | ⟨1, _⟩ => exact he1
        | ⟨2, _⟩ => exact he3
      · intro y hy
        refine ⟨tuple3 (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) (y ⟨3, by omega⟩), ?_⟩
        rw [linComb_tuple3]
        funext r; match r with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ => simp [vAdd, vSmul, e0, e1, e3, stdBasis]
        | ⟨2, _⟩ => simp [vAdd, vSmul, e0, e1, e3, stdBasis]; exact hall2 y hy
      · intro c hc i
        have h0 := congrFun hc ⟨0, by omega⟩
        have h1 := congrFun hc ⟨1, by omega⟩
        have h3 := congrFun hc ⟨3, by omega⟩
        simp [linComb, finSum_three, tuple3, e0, e1, e3, stdBasis, vZero] at h0 h1 h3
        match i with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact h1
        | ⟨2, _⟩ => exact h3
      · intro i j hij
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij
        | ⟨0, _⟩, ⟨1, _⟩ => exact evolMul_stdBasis_ne matE4 (by decide)
        | ⟨1, _⟩, ⟨0, _⟩ => exact evolMul_stdBasis_ne matE4 (by decide)
        | ⟨0, _⟩, ⟨2, _⟩ => exact evolMul_stdBasis_ne matE4 (by decide)
        | ⟨2, _⟩, ⟨0, _⟩ => exact evolMul_stdBasis_ne matE4 (by decide)
        | ⟨1, _⟩, ⟨2, _⟩ => exact evolMul_stdBasis_ne matE4 (by decide)
        | ⟨2, _⟩, ⟨1, _⟩ => exact evolMul_stdBasis_ne matE4 (by decide)
    · -- Subcase 2b: I ⊆ span{e0, e1} (dim ≤ 2!)
      have hall3 : ∀ x : Vec K 4, I.mem x → x ⟨3, by omega⟩ = 0 :=
        fun x hx => Classical.byContradiction fun hne => hc3 ⟨x, hx, hne⟩
      rcases exists_rref_basis I.toSubspace with ⟨k, _, p, v, hspan, hpiv⟩
      have hindep := linIndep_of_pivots p v hpiv
      have hk2 : k ≤ 2 := by
        apply card_le_of_linIndep_in_span (tuple2 e0 e1) v _ hindep
        intro i
        refine ⟨tuple2 (v i ⟨0, by omega⟩) (v i ⟨1, by omega⟩), ?_⟩
        rw [linComb_tuple2]
        funext r; match r with
        | ⟨0, _⟩ | ⟨1, _⟩ => simp [vAdd, vSmul, e0, e1, stdBasis]
        | ⟨2, _⟩ => simp [vAdd, vSmul, e0, e1, stdBasis]; exact hall2 _ (hspan.1 i)
        | ⟨3, _⟩ => simp [vAdd, vSmul, e0, e1, stdBasis]; exact hall3 _ (hspan.1 i)
      by_cases hk1 : k ≤ 1
      · refine ⟨k, v, hspan, hindep, fun i j hij => by omega⟩
      · -- k = 2 => I = span{e0, e1}!
        have hkeq : k = 2 := by omega
        subst hkeq
        -- Show e0, e1 ∈ I by linDep on v0, v1, x in span{e0, e1}
        have hin_I : ∀ x : Vec K 4, x ⟨2, by omega⟩ = 0 → x ⟨3, by omega⟩ = 0 → I.mem x := by
          intro x hx2 hx3
          let u3 : Fin 3 → Vec K 4 := tuple3 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) x
          have hu3 : ∀ t : Fin 3, ∃ a : Fin 2 → K, u3 t = linComb a (tuple2 e0 e1) := by
            intro t
            refine ⟨tuple2 (u3 t ⟨0, by omega⟩) (u3 t ⟨1, by omega⟩), ?_⟩
            rw [linComb_tuple2]
            funext r; match r with
            | ⟨0, _⟩ | ⟨1, _⟩ => simp [vAdd, vSmul, e0, e1, stdBasis]
            | ⟨2, _⟩ =>
              simp [vAdd, vSmul, e0, e1, stdBasis]
              match t with
              | ⟨0, _⟩ => simpa [u3, tuple3] using hall2 _ (hspan.1 ⟨0, by omega⟩)
              | ⟨1, _⟩ => simpa [u3, tuple3] using hall2 _ (hspan.1 ⟨1, by omega⟩)
              | ⟨2, _⟩ => simpa [u3, tuple3] using hx2
            | ⟨3, _⟩ =>
              simp [vAdd, vSmul, e0, e1, stdBasis]
              match t with
              | ⟨0, _⟩ => simpa [u3, tuple3] using hall3 _ (hspan.1 ⟨0, by omega⟩)
              | ⟨1, _⟩ => simpa [u3, tuple3] using hall3 _ (hspan.1 ⟨1, by omega⟩)
              | ⟨2, _⟩ => simpa [u3, tuple3] using hx3
          rcases linDep_of_more_than_generators (tuple2 e0 e1) u3 hu3 with ⟨c, ⟨t₀, ht₀⟩, hc⟩
          have hc2_ne : c ⟨2, by omega⟩ ≠ 0 := by
            intro hc2z
            have hdep : linComb (tuple2 (c ⟨0, by omega⟩) (c ⟨1, by omega⟩)) v = vZero := by
              funext r
              have hr := congrFun hc r
              simp only [linComb, finSum_three, finSum_two, u3, tuple3, tuple2, hc2z,
                F.zero_mul, F.add_zero] at hr ⊢
              exact hr
            have hall0 := hindep _ hdep
            match t₀ with
            | ⟨0, _⟩ => exact ht₀ (hall0 ⟨0, by omega⟩)
            | ⟨1, _⟩ => exact ht₀ (hall0 ⟨1, by omega⟩)
            | ⟨2, _⟩ => exact ht₀ hc2z
          have hx_eq : x = vSmul (-(Field.inv (c ⟨2, by omega⟩)))
              (linComb (tuple2 (c ⟨0, by omega⟩) (c ⟨1, by omega⟩)) v) := by
            funext r
            have hr := congrFun hc r
            simp only [linComb, finSum_three, u3, tuple3, vZero] at hr
            have hneg : c ⟨2, by omega⟩ * x r =
                -(c ⟨0, by omega⟩ * v ⟨0, by omega⟩ r + c ⟨1, by omega⟩ * v ⟨1, by omega⟩ r) := by
              symm; exact F.neg_eq_of_add_eq_zero hr
            have hmul := congrArg (Field.inv (c ⟨2, by omega⟩) * ·) hneg
            rw [← F.mul_assoc, F.inv_mul_cancel hc2_ne, F.one_mul, F.mul_neg, ← F.neg_mul] at hmul
            simp only [vSmul, linComb, finSum_two, tuple2]
            exact hmul
          rw [hx_eq]
          exact I.smul_mem _ (I.linComb_mem _ _ hspan.1)
        refine ⟨2, tuple2 e0 e1, ⟨?_, ?_⟩, ?_, ?_⟩
        · intro i; match i with
          | ⟨0, _⟩ => exact hin_I e0 rfl rfl
          | ⟨1, _⟩ => exact hin_I e1 rfl rfl
        · intro y hy
          refine ⟨tuple2 (y ⟨0, by omega⟩) (y ⟨1, by omega⟩), ?_⟩
          rw [linComb_tuple2]
          funext r; match r with
          | ⟨0, _⟩ | ⟨1, _⟩ => simp [vAdd, vSmul, e0, e1, stdBasis]
          | ⟨2, _⟩ => simp [vAdd, vSmul, e0, e1, stdBasis]; exact hall2 y hy
          | ⟨3, _⟩ => simp [vAdd, vSmul, e0, e1, stdBasis]; exact hall3 y hy
        · intro c hc i
          have h0 := congrFun hc ⟨0, by omega⟩
          have h1 := congrFun hc ⟨1, by omega⟩
          simp [linComb, finSum_two, tuple2, e0, e1, stdBasis, vZero] at h0 h1
          match i with
          | ⟨0, _⟩ => exact h0
          | ⟨1, _⟩ => exact h1
        · intro i j hij
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
          | ⟨0, _⟩, ⟨1, _⟩ => exact evolMul_stdBasis_ne matE4 (by decide)
          | ⟨1, _⟩, ⟨0, _⟩ => exact evolMul_stdBasis_ne matE4 (by decide)

/-- The 2D non-ideal subalgebra S = span{e0 + e1, e0 + e2 + e3} ≅ U2 inside E4. -/
def subalgE4 : Subalgebra (matE4 (K := K)) where
  mem x := x ⟨2, by omega⟩ = x ⟨3, by omega⟩ ∧
           x ⟨0, by omega⟩ = x ⟨1, by omega⟩ + x ⟨2, by omega⟩
  zero_mem := ⟨rfl, by simp only [vZero, F.add_zero]⟩
  add_mem := by
    rintro x y ⟨hx23, hx0⟩ ⟨hy23, hy0⟩
    refine ⟨by simp only [vAdd, hx23, hy23], ?_⟩
    simp only [vAdd, hx0, hy0]
    rw [F.add_assoc, F.add_left_comm (x ⟨2, by omega⟩), ← F.add_assoc]
  smul_mem := by
    rintro c x ⟨hx23, hx0⟩
    exact ⟨by simp only [vSmul, hx23], by simp only [vSmul, hx0, F.left_distrib]⟩
  mul_mem := by
    rintro x y ⟨hx23, _⟩ ⟨hy23, _⟩
    constructor
    · simp only [evolMul, finSum_four, matE4, F.mul_one, F.mul_zero, F.zero_add, F.add_zero]
    · simp [evolMul, finSum_four, matE4, F.mul_neg]
      have hx23' : x 2 = x 3 := hx23
      have hy23' : y 2 = y 3 := hy23
      rw [hx23', hy23', F.add_assoc, F.add_left_neg, F.add_zero]

/-- Theorem 6: Over EVERY field K, E4 is ideal-hereditary but NOT hereditary. -/
theorem idealHereditary_not_hereditary_dim4 :
    IsIdealHereditary (matE4 (K := K)) ∧ ¬ IsHereditary (matE4 (K := K)) := by
  refine ⟨idealHereditary_E4, ?_⟩
  intro hH
  let v : Vec K 4 := tuple4 1 1 0 0
  let w : Vec K 4 := tuple4 1 0 1 1
  have hspan : IsSpanning (subalgE4 (K := K)).toSubspace (tuple2 v w) := by
    constructor
    · intro i; match i with
      | ⟨0, _⟩ => exact ⟨rfl, by simp only [tuple2, v, tuple4, F.add_zero]⟩
      | ⟨1, _⟩ => exact ⟨rfl, by simp only [tuple2, w, tuple4, F.zero_add]⟩
    · rintro x ⟨hx23, hx0⟩
      refine ⟨tuple2 (x ⟨1, by omega⟩) (x ⟨2, by omega⟩), ?_⟩
      rw [linComb_tuple2]
      funext r; match r with
      | ⟨0, _⟩ => simp only [vAdd, vSmul, v, w, tuple4, F.mul_one, hx0]
      | ⟨1, _⟩ => simp only [vAdd, vSmul, v, w, tuple4, F.mul_one, F.mul_zero, F.add_zero]
      | ⟨2, _⟩ => simp only [vAdd, vSmul, v, w, tuple4, F.mul_one, F.mul_zero, F.zero_add]
      | ⟨3, _⟩ => simp only [vAdd, vSmul, v, w, tuple4, F.mul_one, F.mul_zero, F.zero_add, hx23]
  have hindep : IsLinIndep (tuple2 v w) := by
    intro c hc i
    have h1 := congrFun hc ⟨1, by omega⟩
    have h2 := congrFun hc ⟨2, by omega⟩
    simp only [linComb, finSum_two, tuple2, v, w, tuple4, vZero,
      F.mul_one, F.mul_zero, F.add_zero, F.zero_add] at h1 h2
    match i with
    | ⟨0, _⟩ => exact h1
    | ⟨1, _⟩ => exact h2
  have hvv : evolMul matE4 v v = vZero := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ =>
      simp only [evolMul, finSum_four, matE4, v, tuple4, vZero,
        F.one_mul, F.mul_one, F.zero_mul, F.add_zero, F.add_right_neg]
    | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [evolMul, finSum_four, matE4, v, tuple4, vZero,
        F.zero_mul, F.mul_zero, F.add_zero]
  have hvw : evolMul matE4 v w = v := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, matE4, v, w, tuple4]
  have hww : evolMul matE4 w w = w := by
    funext r; match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp [evolMul, finSum_four, matE4, w, tuple4]
  exact not_evol_U2 matE4 subalgE4.toSubspace v w hspan hindep hvv hvw hww (hH subalgE4)

end Counterexamples

/-! ## Section 7: Complete Characterization in Dimension 3 (char K ≠ 2) -/

section Dim3Characterization

variable {K : Type u} [Field K]

/-- Left-invertibility of an n × n matrix implies right-invertibility (and hence IsPerfect). -/
theorem isPerfect_of_linIndep_rows {n : Nat} (M : StructMat K n) (hindep : IsLinIndep M) :
    IsPerfect M := by
  -- Helper: any matrix A with linearly independent rows has a left inverse L with L * A = I
  have hleft : ∀ A : StructMat K n, IsLinIndep A →
      ∃ L : StructMat K n, ∀ i j, finSum (fun r => L i r * A r j) = if i = j then 1 else 0 := by
    intro A hA
    have hall := mem_all_of_linIndep_n (squareIdeal A).toSubspace A
      (fun i => ⟨fun r => if r = i then 1 else 0, by
        funext j; rw [finSum_single i]
        · simp
        · intro r hr; simp [hr]⟩) hA
    have hrow : ∀ i : Fin n, ∃ c : Fin n → K, stdBasis i = fun j => finSum (fun r => c r * A r j) :=
      fun i => hall (stdBasis i)
    refine ⟨fun i => Classical.choose (hrow i), ?_⟩
    intro i j
    have h := congrFun (Classical.choose_spec (hrow i)) j
    simp only [stdBasis] at h
    rw [← h]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rcases hleft M hindep with ⟨Minv, hMinvM⟩
  -- Show Minv also has linearly independent rows: if c · Minv = 0 then c = c · (Minv · M) = 0
  have hMinv_indep : IsLinIndep Minv := by
    intro c hc i
    have h1 : matMulVec (matMulVec c Minv) M = c := matMulVec_matMulVec_inv Minv M hMinvM c
    have h2 : matMulVec c Minv = vZero := hc
    rw [h2] at h1
    have h3 : matMulVec (vZero : Vec K n) M = vZero := by
      funext j; simp only [matMulVec, vZero]
      apply finSum_eq_zero_of_all_zero; intro r; exact F.zero_mul _
    rw [h3] at h1
    exact (congrFun h1 i).symm
  rcases hleft Minv hMinv_indep with ⟨L, hLMinv⟩
  -- Show L = M via L = L · (Minv · M) = (L · Minv) · M = M
  have hLM : L = M := by
    funext i j
    have h1 : finSum (fun r => finSum (fun t => L i t * Minv t r) * M r j) = M i j := by
      have ha : finSum (fun r => finSum (fun t => L i t * Minv t r) * M r j) =
          finSum (fun r => (if i = r then (1 : K) else 0) * M r j) := by
        apply finSum_congr; intro r; rw [hLMinv i r]
      rw [ha, finSum_single i]
      · simp
      · intro r hr; simp [Ne.symm hr]
    have h2 : finSum (fun r => finSum (fun t => L i t * Minv t r) * M r j) = L i j := by
      have ha : finSum (fun r => finSum (fun t => L i t * Minv t r) * M r j) =
          finSum (fun r => finSum (fun t => L i t * (Minv t r * M r j))) := by
        apply finSum_congr; intro r
        rw [← finSum_mul_right]
        apply finSum_congr; intro t; exact F.mul_assoc _ _ _
      rw [ha, finSum_swap]
      have hb : finSum (fun t => finSum (fun r => L i t * (Minv t r * M r j))) =
          finSum (fun t => L i t * (if t = j then (1 : K) else 0)) := by
        apply finSum_congr; intro t; rw [finSum_smul, hMinvM t j]
      rw [hb, finSum_single j]
      · simp
      · intro t ht; simp [ht]
    rw [← h2, h1]
  subst hLM
  exact ⟨Minv, hLMinv, hMinvM⟩

/-- Helper: Any 2D subalgebra S = span{v0, v1} with dim(S^2) ≤ 1 is an evolution algebra (char K ≠ 2). -/
theorem evol_of_dim2_square_le_one {n : Nat} (M : StructMat K n) (S : Subspace K n)
    (h2 : (1 : K) + 1 ≠ 0) (v0 v1 u : Vec K n) (a b c : K)
    (hspan : IsSpanning S (tuple2 v0 v1))
    (hindep : IsLinIndep (tuple2 v0 v1))
    (h00 : evolMul M v0 v0 = vSmul a u)
    (h01 : evolMul M v0 v1 = vSmul b u)
    (h11 : evolMul M v1 v1 = vSmul c u) :
    IsEvolutionSubspace M S := by
  by_cases hb : b = 0
  · -- {v0, v1} is already a natural basis!
    refine ⟨2, tuple2 v0 v1, hspan, hindep, ?_⟩
    intro i j hij
    have h01z : evolMul M v0 v1 = vZero := by rw [h01, hb, vSmul_zero]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
    | ⟨0, _⟩, ⟨1, _⟩ => exact h01z
    | ⟨1, _⟩, ⟨0, _⟩ => rw [evolMul_comm]; exact h01z
  · by_cases ha : a ≠ 0
    · -- Basis {v0, b*v0 - a*v1}
      let f0 := v0
      let f1 := vSub (vSmul b v0) (vSmul a v1)
      have hf01 : evolMul M f0 f1 = vZero := by
        dsimp only [f0, f1, vSub_eq_add_neg]
        rw [vNeg_eq_smul, evolMul_add_right, evolMul_smul_right, evolMul_smul_right,
          evolMul_smul_right, h00, h01]
        funext r
        simp only [vAdd, vSmul, vZero, F.neg_one_mul]
        rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm b a, F.add_right_neg]
      refine ⟨2, tuple2 f0 f1, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro i; match i with
        | ⟨0, _⟩ => exact hspan.1 ⟨0, by omega⟩
        | ⟨1, _⟩ =>
          exact S.sub_mem (S.smul_mem b (hspan.1 ⟨0, by omega⟩))
            (S.smul_mem a (hspan.1 ⟨1, by omega⟩))
      · intro x hx
        rcases hspan.2 x hx with ⟨d, rfl⟩
        let d0 := d ⟨0, by omega⟩
        let d1 := d ⟨1, by omega⟩
        let ia := Field.inv a
        refine ⟨tuple2 (d0 + b * (ia * d1)) (-(ia * d1)), ?_⟩
        rw [linComb_tuple2]
        funext r
        simp only [linComb, finSum_two, tuple2, f0, f1, vAdd, vSub, vSmul, F.sub_eq_add_neg]
        have hcancel : ia * d1 * (a * v1 r) = d1 * v1 r := by
          rw [← F.mul_assoc, F.mul_comm (ia * d1) a, ← F.mul_assoc, F.mul_inv_cancel ha, F.one_mul]
        have hterm : ia * d1 * (b * v0 r) = b * (ia * d1) * v0 r := by
          rw [← F.mul_assoc, F.mul_comm (ia * d1) b]
        rw [F.right_distrib, F.left_distrib, F.neg_mul, F.neg_mul, F.mul_neg, F.neg_neg,
          hterm, hcancel, F.add_assoc (d0 * v0 r), ← F.add_assoc (b * (ia * d1) * v0 r),
          F.add_right_neg, F.zero_add]
      · intro d hd i
        have hrel : linComb (tuple2 (d ⟨0, by omega⟩ + d ⟨1, by omega⟩ * b)
            (-(d ⟨1, by omega⟩ * a))) (tuple2 v0 v1) = vZero := by
          rw [linComb_tuple2, ← hd]
          funext r
          simp only [linComb, finSum_two, tuple2, f0, f1, vAdd, vSub, vSmul, F.sub_eq_add_neg]
          rw [F.left_distrib, F.right_distrib, F.mul_neg, F.neg_mul, F.mul_assoc, F.mul_assoc,
            F.add_assoc]
        have h0 : d ⟨0, by omega⟩ + d ⟨1, by omega⟩ * b = 0 := hindep _ hrel ⟨0, by omega⟩
        have h1 : -(d ⟨1, by omega⟩ * a) = 0 := hindep _ hrel ⟨1, by omega⟩
        have hd1 : d ⟨1, by omega⟩ = 0 := by
          have h1' : d ⟨1, by omega⟩ * a = 0 := by
            have := congrArg (-·) h1; simp at this; exact this
          cases F.mul_eq_zero h1' with
          | inl h => exact h
          | inr h => exact absurd h ha
        rw [hd1, F.zero_mul, F.add_zero] at h0
        match i with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact hd1
      · intro i j hij
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
        | ⟨0, _⟩, ⟨1, _⟩ => exact hf01
        | ⟨1, _⟩, ⟨0, _⟩ => rw [evolMul_comm]; exact hf01
    · have ha0 : a = 0 := Classical.byContradiction ha
      by_cases hc : c ≠ 0
      · -- Basis {v1, b*v1 - c*v0}
        let f0 := v1
        let f1 := vSub (vSmul b v1) (vSmul c v0)
        have hf01 : evolMul M f0 f1 = vZero := by
          dsimp only [f0, f1, vSub_eq_add_neg]
          rw [vNeg_eq_smul, evolMul_add_right, evolMul_smul_right, evolMul_smul_right,
            evolMul_smul_right, h11, evolMul_comm M v1 v0, h01]
          funext r
          simp only [vAdd, vSmul, vZero, F.neg_one_mul]
          rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm b c, F.add_right_neg]
        refine ⟨2, tuple2 f0 f1, ⟨?_, ?_⟩, ?_, ?_⟩
        · intro i; match i with
          | ⟨0, _⟩ => exact hspan.1 ⟨1, by omega⟩
          | ⟨1, _⟩ =>
            exact S.sub_mem (S.smul_mem b (hspan.1 ⟨1, by omega⟩))
              (S.smul_mem c (hspan.1 ⟨0, by omega⟩))
        · intro x hx
          rcases hspan.2 x hx with ⟨d, rfl⟩
          let d0 := d ⟨0, by omega⟩
          let d1 := d ⟨1, by omega⟩
          let ic := Field.inv c
          refine ⟨tuple2 (d1 + b * (ic * d0)) (-(ic * d0)), ?_⟩
          rw [linComb_tuple2]
          funext r
          simp only [linComb, finSum_two, tuple2, f0, f1, vAdd, vSub, vSmul, F.sub_eq_add_neg]
          have hcancel : ic * d0 * (c * v0 r) = d0 * v0 r := by
            rw [← F.mul_assoc, F.mul_comm (ic * d0) c, ← F.mul_assoc, F.mul_inv_cancel hc, F.one_mul]
          have hterm : ic * d0 * (b * v1 r) = b * (ic * d0) * v1 r := by
            rw [← F.mul_assoc, F.mul_comm (ic * d0) b]
          rw [F.right_distrib, F.left_distrib, F.neg_mul, F.neg_mul, F.mul_neg, F.neg_neg,
            hterm, hcancel, F.add_assoc (d1 * v1 r), ← F.add_assoc (b * (ic * d0) * v1 r),
            F.add_right_neg, F.zero_add, F.add_comm]
        · intro d hd i
          have hrel : linComb (tuple2 (-(d ⟨1, by omega⟩ * c))
              (d ⟨0, by omega⟩ + d ⟨1, by omega⟩ * b)) (tuple2 v0 v1) = vZero := by
            rw [linComb_tuple2, ← hd]
            funext r
            simp only [linComb, finSum_two, tuple2, f0, f1, vAdd, vSub, vSmul, F.sub_eq_add_neg]
            rw [F.left_distrib, F.right_distrib, F.mul_neg, F.neg_mul, F.mul_assoc, F.mul_assoc,
              F.add_comm (-(d ⟨1, by omega⟩ * (c * v0 r))), F.add_assoc]
          have h0 : -(d ⟨1, by omega⟩ * c) = 0 := hindep _ hrel ⟨0, by omega⟩
          have h1 : d ⟨0, by omega⟩ + d ⟨1, by omega⟩ * b = 0 := hindep _ hrel ⟨1, by omega⟩
          have hd1 : d ⟨1, by omega⟩ = 0 := by
            have h0' : d ⟨1, by omega⟩ * c = 0 := by
              have := congrArg (-·) h0; simp at this; exact this
            cases F.mul_eq_zero h0' with
            | inl h => exact h
            | inr h => exact absurd h hc
          rw [hd1, F.zero_mul, F.add_zero] at h1
          match i with
          | ⟨0, _⟩ => exact h1
          | ⟨1, _⟩ => exact hd1
        · intro i j hij
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
          | ⟨0, _⟩, ⟨1, _⟩ => exact hf01
          | ⟨1, _⟩, ⟨0, _⟩ => rw [evolMul_comm]; exact hf01
      · -- a = 0, c = 0: basis {v0 + v1, v0 - v1}, using char K ≠ 2!
        have hc0 : c = 0 := Classical.byContradiction hc
        let f0 := vAdd v0 v1
        let f1 := vSub v0 v1
        have hf01 : evolMul M f0 f1 = vZero := by
          dsimp only [f0, f1, vSub_eq_add_neg]
          rw [vNeg_eq_smul, evolMul_add_left, evolMul_add_right, evolMul_add_right,
            evolMul_smul_right, evolMul_smul_right, h00, h11, ha0, hc0, vSmul_zero,
            vSmul_vZero, vZero_add, vAdd_zero, evolMul_comm M v1 v0]
          funext r
          simp only [vAdd, vSmul, vZero, F.neg_one_mul, F.add_left_neg]
        let inv2 := Field.inv ((1 : K) + 1)
        have h2inv : ((1 : K) + 1) * inv2 = 1 := F.mul_inv_cancel h2
        refine ⟨2, tuple2 f0 f1, ⟨?_, ?_⟩, ?_, ?_⟩
        · intro i; match i with
          | ⟨0, _⟩ => exact S.add_mem (hspan.1 ⟨0, by omega⟩) (hspan.1 ⟨1, by omega⟩)
          | ⟨1, _⟩ => exact S.sub_mem (hspan.1 ⟨0, by omega⟩) (hspan.1 ⟨1, by omega⟩)
        · intro x hx
          rcases hspan.2 x hx with ⟨d, rfl⟩
          let d0 := d ⟨0, by omega⟩
          let d1 := d ⟨1, by omega⟩
          refine ⟨tuple2 (inv2 * (d0 + d1)) (inv2 * (d0 - d1)), ?_⟩
          rw [linComb_tuple2]
          funext r
          simp only [linComb, finSum_two, tuple2, f0, f1, vAdd, vSub, vSmul]
          have hsum : inv2 * (d0 + d1) + inv2 * (d0 - d1) = d0 := by
            rw [← F.left_distrib, F.sub_eq_add_neg, F.add_assoc d0 d1,
              F.add_left_comm d1 d0 (-d1), ← F.add_assoc d0 d0,
              F.add_right_neg, F.add_zero]
            have hdd : d0 + d0 = ((1 : K) + 1) * d0 := by rw [F.right_distrib, F.one_mul]
            rw [hdd, ← F.mul_assoc, F.mul_comm inv2, h2inv, F.one_mul]
          have hdiff : inv2 * (d0 + d1) - inv2 * (d0 - d1) = d1 := by
            rw [← F.mul_sub, F.sub_eq_add_neg, F.sub_eq_add_neg, F.neg_add, F.neg_neg]
            rw [F.add_assoc d0 d1, F.add_left_comm d1 (-d0) d1, ← F.add_assoc d0 (-d0),
              F.add_right_neg, F.zero_add]
            have hdd : d1 + d1 = ((1 : K) + 1) * d1 := by rw [F.right_distrib, F.one_mul]
            rw [hdd, ← F.mul_assoc, F.mul_comm inv2, h2inv, F.one_mul]
          rw [F.left_distrib, F.mul_sub, F.sub_eq_add_neg, F.add_assoc,
            F.add_left_comm (inv2 * (d0 + d1) * v1 r) (inv2 * (d0 - d1) * v0 r),
            ← F.add_assoc (inv2 * (d0 + d1) * v0 r), ← F.right_distrib, hsum,
            ← F.sub_eq_add_neg, ← F.sub_mul, hdiff]
        · intro d hd i
          have hrel : linComb (tuple2 (d ⟨0, by omega⟩ + d ⟨1, by omega⟩)
              (d ⟨0, by omega⟩ - d ⟨1, by omega⟩)) (tuple2 v0 v1) = vZero := by
            rw [linComb_tuple2, ← hd]
            funext r
            simp only [linComb, finSum_two, tuple2, f0, f1, vAdd, vSub, vSmul]
            rw [F.left_distrib, F.mul_sub, F.right_distrib, F.sub_mul, F.sub_eq_add_neg,
              F.sub_eq_add_neg, F.add_assoc (d ⟨0, by omega⟩ * v0 r),
              F.add_assoc (d ⟨0, by omega⟩ * v0 r),
              F.add_left_comm (d ⟨1, by omega⟩ * v0 r) (d ⟨0, by omega⟩ * v1 r)]
          have h0 : d ⟨0, by omega⟩ + d ⟨1, by omega⟩ = 0 := hindep _ hrel ⟨0, by omega⟩
          have h1 : d ⟨0, by omega⟩ - d ⟨1, by omega⟩ = 0 := hindep _ hrel ⟨1, by omega⟩
          have hsum0 : ((1 : K) + 1) * d ⟨0, by omega⟩ = 0 := by
            rw [F.right_distrib, F.one_mul]
            calc d ⟨0, by omega⟩ + d ⟨0, by omega⟩
                = (d ⟨0, by omega⟩ + d ⟨1, by omega⟩) + (d ⟨0, by omega⟩ - d ⟨1, by omega⟩) := by
                  rw [F.sub_eq_add_neg, F.add_assoc (d ⟨0, by omega⟩) (d ⟨1, by omega⟩),
                    F.add_left_comm (d ⟨1, by omega⟩) (d ⟨0, by omega⟩),
                    ← F.add_assoc (d ⟨0, by omega⟩) (d ⟨0, by omega⟩),
                    F.add_right_neg, F.add_zero]
              _ = 0 + 0 := by rw [h0, h1]
              _ = 0 := F.add_zero 0
          have hd0 : d ⟨0, by omega⟩ = 0 := by
            cases F.mul_eq_zero hsum0 with
            | inl h => exact absurd h h2
            | inr h => exact h
          rw [hd0, F.zero_add] at h0
          match i with
          | ⟨0, _⟩ => exact hd0
          | ⟨1, _⟩ => exact h0
        · intro i j hij
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
          | ⟨0, _⟩, ⟨1, _⟩ => exact hf01
          | ⟨1, _⟩, ⟨0, _⟩ => rw [evolMul_comm]; exact hf01

/-- Theorem 7 (Complete Characterization in Dimension 3):
    Over any field K with char K ≠ 2, for any 3-dimensional evolution algebra E,
    the following are equivalent:
    (1) E is hereditary (every subalgebra is an evolution algebra);
    (2) E is ideal-hereditary (every ideal is an evolution algebra);
    (3) E^2 is an evolution algebra. -/
theorem dim3_hereditary_iff_idealHereditary_iff_square_evol
    (h2 : (1 : K) + 1 ≠ 0) (M : StructMat K 3) :
    (IsHereditary M ↔ IsIdealHereditary M) ∧
    (IsIdealHereditary M ↔ IsEvolutionSubspace M (squareIdeal M).toSubspace) := by
  have h12 : IsHereditary M → IsIdealHereditary M := idealHereditary_of_hereditary M
  have h23 : IsIdealHereditary M → IsEvolutionSubspace M (squareIdeal M).toSubspace :=
    fun hIH => hIH (squareIdeal M)
  have h31 : IsEvolutionSubspace M (squareIdeal M).toSubspace → IsHereditary M := by
    intro hsq S
    rcases exists_rref_basis S.toSubspace with ⟨k, hk, p, v, hspan, hpiv⟩
    have hindep := linIndep_of_pivots p v hpiv
    by_cases hk1 : k ≤ 1
    · exact ⟨k, v, hspan, hindep, fun i j hij => by omega⟩
    · by_cases hk3 : k = 3
      · subst hk3
        refine ⟨3, stdBasis, ⟨fun i => mem_all_of_linIndep_n S.toSubspace v hspan.1 hindep (stdBasis i),
          fun x _ => ⟨x, (linComb_stdBasis x).symm⟩⟩, ?_, fun i j hij => evolMul_stdBasis_ne M hij⟩
        intro c hc i; have := congrFun hc i; rw [linComb_stdBasis] at this; exact this
      · -- k = 2
        have hk2 : k = 2 := by omega
        subst hk2
        let v0 := v ⟨0, by omega⟩
        let v1 := v ⟨1, by omega⟩
        have hv_eq : v = tuple2 v0 v1 := by
          funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        rw [hv_eq] at hspan hindep
        -- Check whether v0^2, v0*v1, v1^2 are all scalar multiples of some single vector u
        by_cases hcol : ∃ (u : Vec K 3) (a b c : K),
            evolMul M v0 v0 = vSmul a u ∧ evolMul M v0 v1 = vSmul b u ∧ evolMul M v1 v1 = vSmul c u
        · rcases hcol with ⟨u, a, b, c, h00, h01, h11⟩
          exact evol_of_dim2_square_le_one M S.toSubspace h2 v0 v1 u a b c hspan hindep h00 h01 h11
        · -- Otherwise, S^2 has dimension 2, so S ⊆ E^2!
          -- First find two linearly independent elements x, y ∈ {v0^2, v0*v1, v1^2}
          have hex_indep : ∃ x y : Vec K 3, S.mem x ∧ S.mem y ∧
              (squareIdeal M).mem x ∧ (squareIdeal M).mem y ∧ IsLinIndep (tuple2 x y) := by
            let p00 := evolMul M v0 v0
            let p01 := evolMul M v0 v1
            let p11 := evolMul M v1 v1
            have hp00_S : S.mem p00 := S.mul_mem (hspan.1 ⟨0, by omega⟩) (hspan.1 ⟨0, by omega⟩)
            have hp01_S : S.mem p01 := S.mul_mem (hspan.1 ⟨0, by omega⟩) (hspan.1 ⟨1, by omega⟩)
            have hp11_S : S.mem p11 := S.mul_mem (hspan.1 ⟨1, by omega⟩) (hspan.1 ⟨1, by omega⟩)
            have hp00_E : (squareIdeal M).mem p00 := ⟨fun i => v0 i * v0 i, rfl⟩
            have hp01_E : (squareIdeal M).mem p01 := ⟨fun i => v0 i * v1 i, rfl⟩
            have hp11_E : (squareIdeal M).mem p11 := ⟨fun i => v1 i * v1 i, rfl⟩
            -- Helper: if u ≠ 0 and w is not a scalar multiple of u, then (u, w) is linearly independent
            have hind_of_not_mult : ∀ u w : Vec K 3, u ≠ vZero →
                (¬ ∃ t : K, w = vSmul t u) → IsLinIndep (tuple2 u w) := by
              intro u w hu hnm c hc i
              have hc' : vAdd (vSmul (c ⟨0, by omega⟩) u) (vSmul (c ⟨1, by omega⟩) w) = vZero := by
                rw [← hc]; funext r; simp only [linComb, finSum_two, tuple2, vAdd, vSmul]
              have hc1 : c ⟨1, by omega⟩ = 0 := Classical.byContradiction fun h1ne => by
                apply hnm
                refine ⟨-(Field.inv (c ⟨1, by omega⟩) * c ⟨0, by omega⟩), ?_⟩
                funext r
                have hr := congrFun hc' r
                simp only [vAdd, vSmul, vZero] at hr
                have hneg : c ⟨1, by omega⟩ * w r = -(c ⟨0, by omega⟩ * u r) := by
                  symm; exact F.neg_eq_of_add_eq_zero hr
                have hmul := congrArg (Field.inv (c ⟨1, by omega⟩) * ·) hneg
                rw [← F.mul_assoc, F.inv_mul_cancel h1ne, F.one_mul, F.mul_neg,
                  ← F.mul_assoc, ← F.neg_mul] at hmul
                exact hmul
              rw [hc1, vSmul_zero, vAdd_zero] at hc'
              have hc0 : c ⟨0, by omega⟩ = 0 := Classical.byContradiction fun h0ne => by
                apply hu
                funext r
                have hr := congrFun hc' r
                simp only [vSmul, vZero] at hr
                cases F.mul_eq_zero hr with
                | inl h => exact absurd h h0ne
                | inr h => exact h
              match i with
              | ⟨0, _⟩ => exact hc0
              | ⟨1, _⟩ => exact hc1
            by_cases hz00 : p00 = vZero
            · by_cases hz01 : p01 = vZero
              · exfalso
                exact hcol ⟨p11, 0, 0, 1,
                  by show p00 = vSmul 0 p11; rw [hz00, vSmul_zero],
                  by show p01 = vSmul 0 p11; rw [hz01, vSmul_zero],
                  (vSmul_one p11).symm⟩
              · by_cases hm : ∃ t : K, p11 = vSmul t p01
                · rcases hm with ⟨t, ht⟩
                  exfalso
                  exact hcol ⟨p01, 0, 1, t,
                    by show p00 = vSmul 0 p01; rw [hz00, vSmul_zero],
                    (vSmul_one p01).symm, ht⟩
                · exact ⟨p01, p11, hp01_S, hp11_S, hp01_E, hp11_E, hind_of_not_mult p01 p11 hz01 hm⟩
            · by_cases hm01 : ∃ t : K, p01 = vSmul t p00
              · rcases hm01 with ⟨t01, ht01⟩
                by_cases hm11 : ∃ t : K, p11 = vSmul t p00
                · rcases hm11 with ⟨t11, ht11⟩
                  exfalso
                  exact hcol ⟨p00, 1, t01, t11, (vSmul_one p00).symm, ht01, ht11⟩
                · exact ⟨p00, p11, hp00_S, hp11_S, hp00_E, hp11_E, hind_of_not_mult p00 p11 hz00 hm11⟩
              · exact ⟨p00, p01, hp00_S, hp01_S, hp00_E, hp01_E, hind_of_not_mult p00 p01 hz00 hm01⟩
          rcases hex_indep with ⟨x, y, hxS, hyS, hxE, hyE, hxy_indep⟩
          -- Show S ⊆ E^2: any z ∈ S lies in span{x, y} ⊆ E^2
          have hS_sub_E2 : ∀ z : Vec K 3, S.mem z → (squareIdeal M).mem z := by
            intro z hz
            let u3 : Fin 3 → Vec K 3 := tuple3 x y z
            have hu3 : ∀ t : Fin 3, ∃ a : Fin 2 → K, u3 t = linComb a (tuple2 v0 v1) := by
              intro t; match t with
              | ⟨0, _⟩ => exact hspan.2 x hxS
              | ⟨1, _⟩ => exact hspan.2 y hyS
              | ⟨2, _⟩ => exact hspan.2 z hz
            rcases linDep_of_more_than_generators (tuple2 v0 v1) u3 hu3 with ⟨c, ⟨t₀, ht₀⟩, hc⟩
            have hc2_ne : c ⟨2, by omega⟩ ≠ 0 := by
              intro hc2z
              have hdep : linComb (tuple2 (c ⟨0, by omega⟩) (c ⟨1, by omega⟩)) (tuple2 x y) = vZero := by
                funext r; have hr := congrFun hc r
                simp only [linComb, finSum_three, finSum_two, u3, tuple3, tuple2, hc2z,
                  F.zero_mul, F.add_zero] at hr ⊢
                exact hr
              have hall0 := hxy_indep _ hdep
              match t₀ with
              | ⟨0, _⟩ => exact ht₀ (hall0 ⟨0, by omega⟩)
              | ⟨1, _⟩ => exact ht₀ (hall0 ⟨1, by omega⟩)
              | ⟨2, _⟩ => exact ht₀ hc2z
            have hz_eq : z = vSmul (-(Field.inv (c ⟨2, by omega⟩)))
                (linComb (tuple2 (c ⟨0, by omega⟩) (c ⟨1, by omega⟩)) (tuple2 x y)) := by
              funext r; have hr := congrFun hc r
              simp only [linComb, finSum_three, u3, tuple3, vZero] at hr
              have hneg : c ⟨2, by omega⟩ * z r =
                  -(c ⟨0, by omega⟩ * x r + c ⟨1, by omega⟩ * y r) := by
                symm; exact F.neg_eq_of_add_eq_zero hr
              have hmul := congrArg (Field.inv (c ⟨2, by omega⟩) * ·) hneg
              rw [← F.mul_assoc, F.inv_mul_cancel hc2_ne, F.one_mul, F.mul_neg, ← F.neg_mul] at hmul
              simp only [vSmul, linComb, finSum_two, tuple2]
              exact hmul
            rw [hz_eq]
            exact (squareIdeal M).toSubspace.smul_mem _
              ((squareIdeal M).toSubspace.linComb_mem _ _ (fun i => match i with
                | ⟨0, _⟩ => hxE | ⟨1, _⟩ => hyE))
          -- Now split on whether the 3 rows of M are linearly independent
          by_cases hM_indep : IsLinIndep M
          · -- M is perfect => S is an evolution algebra by Theorem 1!
            exact hereditary_of_perfect M (isPerfect_of_linIndep_rows M hM_indep) S
          · -- M has linearly dependent rows => E^2 is spanned by 2 rows, so E^2 ⊆ S, hence S = E^2!
            have hex_dep : ∃ c : Fin 3 → K, (∃ i₀ : Fin 3, c i₀ ≠ 0) ∧ linComb c M = vZero := by
              refine Classical.byContradiction fun hnone => hM_indep fun c hc i => ?_
              exact Classical.byContradiction fun hne => hnone ⟨c, ⟨i, hne⟩, hc⟩
            rcases hex_dep with ⟨c, ⟨i₀, hi₀⟩, hcM⟩
            -- Pick the other two row indices j1, j2 ≠ i₀
            let j1 : Fin 3 := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
            let j2 : Fin 3 := if i₀.val = 2 then ⟨1, by omega⟩ else ⟨2, by omega⟩
            have hsplit3_gen : ∀ (q : Fin 3) (f : Fin 3 → K),
                finSum f = f q + (f (if q.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩) +
                                  f (if q.val = 2 then ⟨1, by omega⟩ else ⟨2, by omega⟩)) := by
              intro q f
              simp only [finSum_three]
              match q with
              | ⟨0, _⟩ => simp [F.add_assoc]
              | ⟨1, _⟩ => simp [F.add_assoc]; exact F.add_left_comm _ _ _
              | ⟨2, _⟩ => simp [F.add_comm]
            have hsplit3 : ∀ f : Fin 3 → K, finSum f = f i₀ + (f j1 + f j2) := hsplit3_gen i₀
            have hE2_span2 : ∀ w : Vec K 3, (squareIdeal M).mem w →
                ∃ a : Fin 2 → K, w = linComb a (tuple2 (M j1) (M j2)) := by
              rintro w ⟨d, rfl⟩
              have hMi0 : M i₀ = vSmul (-(Field.inv (c i₀)))
                  (vAdd (vSmul (c j1) (M j1)) (vSmul (c j2) (M j2))) := by
                funext r
                have hr := congrFun hcM r
                simp only [linComb, vZero] at hr
                rw [hsplit3] at hr
                have hneg : c i₀ * M i₀ r = -(c j1 * M j1 r + c j2 * M j2 r) := by
                  symm; exact F.neg_eq_of_add_eq_zero (by rw [F.add_comm]; exact hr)
                have hmul := congrArg (Field.inv (c i₀) * ·) hneg
                rw [← F.mul_assoc, F.inv_mul_cancel hi₀, F.one_mul, F.mul_neg, ← F.neg_mul] at hmul
                simp only [vSmul, vAdd]; exact hmul
              let s := -(Field.inv (c i₀))
              refine ⟨tuple2 (d j1 + d i₀ * (s * c j1)) (d j2 + d i₀ * (s * c j2)), ?_⟩
              rw [linComb_tuple2]
              funext r
              rw [hsplit3 (fun i => d i * M i r), hMi0]
              simp only [vAdd, vSmul, F.left_distrib, F.right_distrib, F.mul_assoc]
              rw [F.add_comm (d j1 * M j1 r), F.add_comm (d j2 * M j2 r)]
              rw [F.add_assoc (d i₀ * (s * (c j1 * M j1 r))),
                F.add_left_comm (d i₀ * (s * (c j2 * M j2 r))) (d j1 * M j1 r),
                ← F.add_assoc (d i₀ * (s * (c j1 * M j1 r))),
                F.add_comm (d i₀ * (s * (c j1 * M j1 r))) (d j1 * M j1 r),
                F.add_comm (d i₀ * (s * (c j2 * M j2 r))) (d j2 * M j2 r),
                F.add_assoc]
            -- Now show E^2 ⊆ S: any w ∈ E^2 gives 3 vectors (v0, v1, w) in span(M j1, M j2)
            have hE2_sub_S : ∀ w : Vec K 3, (squareIdeal M).mem w → S.mem w := by
              intro w hw
              let u3 : Fin 3 → Vec K 3 := tuple3 v0 v1 w
              have hu3 : ∀ t : Fin 3, ∃ a : Fin 2 → K, u3 t = linComb a (tuple2 (M j1) (M j2)) := by
                intro t; match t with
                | ⟨0, _⟩ => exact hE2_span2 v0 (hS_sub_E2 v0 (hspan.1 ⟨0, by omega⟩))
                | ⟨1, _⟩ => exact hE2_span2 v1 (hS_sub_E2 v1 (hspan.1 ⟨1, by omega⟩))
                | ⟨2, _⟩ => exact hE2_span2 w hw
              rcases linDep_of_more_than_generators (tuple2 (M j1) (M j2)) u3 hu3 with ⟨e, ⟨t₀, ht₀⟩, he⟩
              have he2_ne : e ⟨2, by omega⟩ ≠ 0 := by
                intro he2z
                have hdep : linComb (tuple2 (e ⟨0, by omega⟩) (e ⟨1, by omega⟩)) (tuple2 v0 v1) = vZero := by
                  funext r; have hr := congrFun he r
                  simp only [linComb, finSum_three, finSum_two, u3, tuple3, tuple2, he2z,
                    F.zero_mul, F.add_zero] at hr ⊢
                  exact hr
                have hall0 := hindep _ hdep
                match t₀ with
                | ⟨0, _⟩ => exact ht₀ (hall0 ⟨0, by omega⟩)
                | ⟨1, _⟩ => exact ht₀ (hall0 ⟨1, by omega⟩)
                | ⟨2, _⟩ => exact ht₀ he2z
              have hw_eq : w = vSmul (-(Field.inv (e ⟨2, by omega⟩)))
                  (linComb (tuple2 (e ⟨0, by omega⟩) (e ⟨1, by omega⟩)) (tuple2 v0 v1)) := by
                funext r; have hr := congrFun he r
                simp only [linComb, finSum_three, u3, tuple3, vZero] at hr
                have hneg : e ⟨2, by omega⟩ * w r =
                    -(e ⟨0, by omega⟩ * v0 r + e ⟨1, by omega⟩ * v1 r) := by
                  symm; exact F.neg_eq_of_add_eq_zero hr
                have hmul := congrArg (Field.inv (e ⟨2, by omega⟩) * ·) hneg
                rw [← F.mul_assoc, F.inv_mul_cancel he2_ne, F.one_mul, F.mul_neg, ← F.neg_mul] at hmul
                simp only [vSmul, linComb, finSum_two, tuple2]
                exact hmul
              rw [hw_eq]
              exact S.smul_mem _ (S.linComb_mem _ _ hspan.1)
            -- Therefore S and E^2 have the exact same elements, so E^2's natural basis is S's natural basis!
            rcases hsq with ⟨m, b, hb_span, hb_indep, hb_orth⟩
            exact ⟨m, b, ⟨fun i => hE2_sub_S (b i) (hb_span.1 i),
              fun z hz => hb_span.2 z (hS_sub_E2 z hz)⟩, hb_indep, hb_orth⟩
  exact ⟨⟨h12, fun hIH => h31 (h23 hIH)⟩, ⟨h23, fun hsq => h12 (h31 hsq)⟩⟩

end Dim3Characterization

end HereditaryEvolution

/-! ## Section 8: Axiom Verification -/

#print axioms HereditaryEvolution.hereditary_of_perfect
#print axioms HereditaryEvolution.hereditary_dim_le_two
#print axioms HereditaryEvolution.directSum_not_idealHereditary
#print axioms HereditaryEvolution.directSum_not_hereditary
#print axioms HereditaryEvolution.tensorProd_not_idealHereditary
#print axioms HereditaryEvolution.tensorProd_not_hereditary
#print axioms HereditaryEvolution.not_graph_detected_of_card_ge_three
#print axioms HereditaryEvolution.graph_detected_of_card_eq_two
#print axioms HereditaryEvolution.idealHereditary_not_hereditary_dim4
#print axioms HereditaryEvolution.square_evol_not_idealHereditary_dim4
#print axioms HereditaryEvolution.dim3_hereditary_iff_idealHereditary_iff_square_evol


/-!
# Resolution of Question 9 of Yong Zhang (2010)

Yong Zhang, *Solved and unsolved problems in generalized notions of amenability
for Banach algebras*, Banach Center Publications 91 (2010), 441--454, Question 9 (p. 449):

  Theorem 3.9: Let A be a boundedly approximately contractible Banach algebra.
  If J is a closed ideal of A of codimension 1, then J has a bounded approximate identity.

  Question 9: Does Theorem 3.9 still hold if J is a finite codimensional ideal of A?

Answer: YES. Every closed two-sided ideal J of finite codimension in a boundedly
approximately contractible Banach algebra A has a bounded approximate identity.

This file is a self-contained pure Lean 4 (v4.36.0, Init-only) formalization of the
algebraic, matrix-theoretic, derivation-theoretic, and norm-analytic pillars of the proof.
-/

namespace Form21555Question9

/-! ## Section 1: Commutative Rings and Finite Sums -/

class CRing (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_zero : ∀ a : K, add a zero = a
  add_comm : ∀ a b : K, add a b = add b a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  mul_one : ∀ a : K, mul a one = a
  mul_comm : ∀ a b : K, mul a b = mul b a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : K, mul (add a b) c = add (mul a c) (mul b c)

namespace CRing

variable {K : Type} [CRing K]

def sub (a b : K) : K := add a (neg b)

theorem add_right_neg (a : K) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  have h : add (mul a b) (mul (neg a) b) = add (mul a b) (neg (mul a b)) := by
    rw [← right_distrib, add_right_neg, zero_mul, add_right_neg]
  exact add_left_cancel h

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem add_right_comm (a b c : K) : add (add a b) c = add (add a c) b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem mul_left_comm (a b c : K) : mul a (mul b c) = mul b (mul a c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

def natCast : Nat → K
  | 0 => zero
  | n + 1 => add (natCast n) one

def pow (a : K) : Nat → K
  | 0 => one
  | n + 1 => mul (pow a n) a

theorem pow_zero (a : K) : pow a 0 = one := rfl

theorem pow_succ (a : K) (n : Nat) : pow a (n + 1) = mul (pow a n) a := rfl

theorem pow_add (a : K) (m n : Nat) : pow a (m + n) = mul (pow a m) (pow a n) := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, pow_succ, ih, pow_succ, mul_assoc]

theorem pow_mul (a : K) (m n : Nat) : pow a (m * n) = pow (pow a m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, ih, pow_succ]

theorem one_pow (n : Nat) : pow (one : K) n = one := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, mul_one]

/-- Finite sum over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → K) → K
  | 0, _ => zero
  | n + 1, f => add (finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                    (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (zero : K)) = zero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [finSum, ih, add_zero]

theorem finSum_const (n : Nat) (c : K) :
    finSum (fun _ : Fin n => c) = mul (natCast n) c := by
  induction n with
  | zero => simp only [finSum, natCast, zero_mul]
  | succ m ih =>
    simp only [finSum, natCast]
    rw [ih, right_distrib, one_mul]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => add (f i) (g i)) = add (finSum f) (finSum g) := by
  induction n with
  | zero => simp only [finSum, add_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    rw [add_assoc, ← add_assoc (finSum (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        add_comm (finSum (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        add_assoc, ← add_assoc]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => mul c (f i)) = mul c (finSum f) := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => mul (f i) c) = mul (finSum f) c := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← right_distrib]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ k ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

/-- Kronecker delta on `Fin n`. -/
def kron {n : Nat} (i j : Fin n) : K :=
  if i = j then one else zero

theorem finSum_ite_eq {n : Nat} (i₀ : Fin n) (f : Fin n → K) :
    finSum (fun i => if i = i₀ then f i else zero) = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ m ih =>
    simp only [finSum]
    by_cases hlast : i₀.val = m
    · have hi0 : i₀ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      subst hi0
      have hprev : finSum (fun i : Fin m =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩
          then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else zero) = zero := by
        rw [finSum_congr (g := fun _ => zero)]
        · exact finSum_zero m
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
            intro heq
            have : i.val = m := congrArg Fin.val heq
            exact Nat.ne_of_lt i.isLt this
          simp [hne]
      rw [hprev, zero_add]
      simp
    · have hlt : i₀.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i₀.isLt) hlast
      let j₀ : Fin m := ⟨i₀.val, hlt⟩
      have hne_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ i₀ := by
        intro heq
        exact hlast (congrArg Fin.val heq).symm
      have hprev : finSum (fun i : Fin m =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = i₀
          then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else zero) =
          finSum (fun i : Fin m =>
          if i = j₀ then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else zero) := by
        apply finSum_congr
        intro i
        have hiff : ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = i₀) ↔ (i = j₀) := by
          constructor
          · intro heq; exact Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) heq)
          · intro heq; exact Fin.ext (congrArg (fun x : Fin m => x.val) heq)
        by_cases h : i = j₀
        · have h' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = i₀ := hiff.mpr h
          simp only [h', ↓reduceIte]
          simp only [h, ↓reduceIte]
        · have h' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ i₀ := fun heq => h (hiff.mp heq)
          simp only [h', h, ↓reduceIte]
      rw [hprev, ih j₀]
      simp [hne_last, add_zero]
      rfl

theorem finSum_ite_eq' {n : Nat} (i₀ : Fin n) (f : Fin n → K) :
    finSum (fun i => if i₀ = i then f i else zero) = f i₀ := by
  have h : finSum (fun i => if i₀ = i then f i else zero) =
           finSum (fun i => if i = i₀ then f i else zero) := by
    apply finSum_congr
    intro i
    by_cases heq : i = i₀
    · subst heq; simp
    · have heq' : i₀ ≠ i := fun h => heq h.symm
      simp [heq, heq']
  rw [h]
  exact finSum_ite_eq i₀ f

theorem finSum_kron_mul {n : Nat} (i₀ : Fin n) (f : Fin n → K) :
    finSum (fun i => mul (kron i i₀) (f i)) = f i₀ := by
  have h : finSum (fun i => mul (kron i i₀) (f i)) =
           finSum (fun i => if i = i₀ then f i else zero) := by
    apply finSum_congr
    intro i
    unfold kron
    by_cases heq : i = i₀
    · simp [heq, one_mul]
    · simp [heq, zero_mul]
  rw [h]
  exact finSum_ite_eq i₀ f

theorem finSum_mul_kron {n : Nat} (i₀ : Fin n) (f : Fin n → K) :
    finSum (fun i => mul (f i) (kron i₀ i)) = f i₀ := by
  have h : finSum (fun i => mul (f i) (kron i₀ i)) =
           finSum (fun i => if i₀ = i then f i else zero) := by
    apply finSum_congr
    intro i
    unfold kron
    by_cases heq : i₀ = i
    · simp [heq, mul_one]
    · simp [heq, mul_zero]
  rw [h]
  exact finSum_ite_eq' i₀ f

/-- Reindexing `finSum` along a bijection `e : Fin n → Fin n`. -/
theorem finSum_bijection {n : Nat} (e e_inv : Fin n → Fin n)
    (hl : ∀ i, e_inv (e i) = i) (hr : ∀ i, e (e_inv i) = i)
    (f : Fin n → K) :
    finSum (fun i => f (e i)) = finSum f := by
  have h1 : finSum (fun i => f (e i)) =
      finSum (fun i => finSum (fun j => if e i = j then f j else zero)) := by
    apply finSum_congr
    intro i
    symm
    exact finSum_ite_eq' (e i) f
  rw [h1, finSum_comm]
  apply finSum_congr
  intro j
  have h2 : finSum (fun i => if e i = j then f j else zero) =
      finSum (fun i => if i = e_inv j then f j else zero) := by
    apply finSum_congr
    intro i
    have hiff : (e i = j) ↔ (i = e_inv j) := by
      constructor
      · intro h; rw [← hl i, h]
      · intro h; rw [h, hr j]
    by_cases h : i = e_inv j
    · have h' : e i = j := hiff.mpr h
      simp only [h', ↓reduceIte]
      simp only [h, ↓reduceIte]
    · have h' : e i ≠ j := fun heq => h (hiff.mp heq)
      simp only [h', h, ↓reduceIte]
  rw [h2]
  exact finSum_ite_eq (e_inv j) (fun _ => f j)

end CRing

/-! ## Section 2: Matrix Algebra `M_n(K)` and Matrix-Unit Reconstruction -/

abbrev Mat (K : Type) (n : Nat) := Fin n → Fin n → K

namespace Mat

open CRing

variable {K : Type} [CRing K]

def matAdd {n : Nat} (A B : Mat K n) : Mat K n :=
  fun i j => add (A i j) (B i j)

def matSmul {n : Nat} (c : K) (A : Mat K n) : Mat K n :=
  fun i j => mul c (A i j)

def matMul {n : Nat} (A B : Mat K n) : Mat K n :=
  fun i j => finSum (fun k => mul (A i k) (B k j))

def matId (n : Nat) : Mat K n :=
  fun i j => kron i j

def matUnit {n : Nat} (p q : Fin n) : Mat K n :=
  fun i j => if i = p ∧ j = q then one else zero

def matTrace {n : Nat} (A : Mat K n) : K :=
  finSum (fun i => A i i)

def matTranspose {n : Nat} (A : Mat K n) : Mat K n :=
  fun i j => A j i

theorem matMul_assoc {n : Nat} (A B C : Mat K n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have h1 : finSum (fun k => mul (finSum (fun r => mul (A i r) (B r k))) (C k j)) =
      finSum (fun k => finSum (fun r => mul (mul (A i r) (B r k)) (C k j))) := by
    apply finSum_congr
    intro k
    rw [← finSum_mul_right]
  have h2 : finSum (fun r => mul (A i r) (finSum (fun k => mul (B r k) (C k j)))) =
      finSum (fun r => finSum (fun k => mul (A i r) (mul (B r k) (C k j)))) := by
    apply finSum_congr
    intro r
    rw [← finSum_mul_left]
  rw [h1, h2, finSum_comm]
  apply finSum_congr
  intro r
  apply finSum_congr
  intro k
  exact mul_assoc (A i r) (B r k) (C k j)

theorem matMul_id_left {n : Nat} (A : Mat K n) : matMul (matId n) A = A := by
  funext i j
  simp only [matMul, matId]
  have h : finSum (fun k => mul (kron i k) (A k j)) =
           finSum (fun k => if i = k then A k j else zero) := by
    apply finSum_congr
    intro k
    unfold kron
    by_cases heq : i = k
    · simp [heq, one_mul]
    · simp [heq, zero_mul]
  rw [h]
  exact finSum_ite_eq' i (fun k => A k j)

theorem matMul_id_right {n : Nat} (A : Mat K n) : matMul A (matId n) = A := by
  funext i j
  simp only [matMul, matId]
  have h : finSum (fun k => mul (A i k) (kron k j)) =
           finSum (fun k => if k = j then A i k else zero) := by
    apply finSum_congr
    intro k
    unfold kron
    by_cases heq : k = j
    · simp [heq, mul_one]
    · simp [heq, mul_zero]
  rw [h]
  exact finSum_ite_eq j (fun k => A i k)

theorem matMul_unit_left {n : Nat} (p q : Fin n) (A : Mat K n) :
    matMul (matUnit p q) A = fun i j => if i = p then A q j else zero := by
  funext i j
  simp only [matMul, matUnit]
  by_cases hi : i = p
  · subst hi
    have h : finSum (fun k => mul (if i = i ∧ k = q then one else zero) (A k j)) =
             finSum (fun k => if k = q then A k j else zero) := by
      apply finSum_congr
      intro k
      by_cases hk : k = q
      · simp [hk, one_mul]
      · simp [hk, zero_mul]
    rw [h, finSum_ite_eq q (fun k => A k j)]
    simp
  · simp only [hi, false_and, ↓reduceIte, zero_mul]
    exact finSum_zero n

theorem matMul_unit_right {n : Nat} (A : Mat K n) (p q : Fin n) :
    matMul A (matUnit p q) = fun i j => if j = q then A i p else zero := by
  funext i j
  simp only [matMul, matUnit]
  by_cases hj : j = q
  · subst hj
    have h : finSum (fun k => mul (A i k) (if k = p ∧ j = j then one else zero)) =
             finSum (fun k => if k = p then A i k else zero) := by
      apply finSum_congr
      intro k
      by_cases hk : k = p
      · simp [hk, mul_one]
      · simp [hk, mul_zero]
    rw [h, finSum_ite_eq p (fun k => A i k)]
    simp
  · simp only [hj, and_false, ↓reduceIte, mul_zero]
    exact finSum_zero n

theorem matTrace_mul_unit {n : Nat} (A : Mat K n) (p q : Fin n) :
    matTrace (matMul A (matUnit p q)) = A q p := by
  simp only [matTrace, matMul_unit_right]
  exact finSum_ite_eq q (fun i => A i p)

theorem matTrace_mul_comm {n : Nat} (A B : Mat K n) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  simp only [matTrace, matMul]
  rw [finSum_comm]
  apply finSum_congr
  intro i
  apply finSum_congr
  intro j
  exact mul_comm (A j i) (B i j)

/-- Simplicity of `M_n(K)`: for any matrix `A` with an invertible entry `A p₀ q₀ = μ`,
    the explicit matrix-unit combination `∑_k (μ⁻¹ E_{k, p₀}) A E_{q₀, k}` equals `I_n`. -/
theorem matrix_unit_reconstruction {n : Nat} (A : Mat K n) (p₀ q₀ : Fin n) (μ_inv : K)
    (hinv : mul μ_inv (A p₀ q₀) = one) :
    ∀ i j : Fin n,
      finSum (fun k =>
        matMul (matSmul μ_inv (matUnit k p₀)) (matMul A (matUnit q₀ k)) i j) =
      matId n i j := by
  intro i j
  have hterm : ∀ k : Fin n,
      matMul (matSmul μ_inv (matUnit k p₀)) (matMul A (matUnit q₀ k)) i j =
      if i = k ∧ j = k then one else zero := by
    intro k
    have hsm : matMul (matSmul μ_inv (matUnit k p₀)) (matMul A (matUnit q₀ k)) i j =
        mul μ_inv (matMul (matUnit k p₀) (matMul A (matUnit q₀ k)) i j) := by
      simp only [matMul, matSmul]
      rw [← finSum_mul_left]
      apply finSum_congr
      intro r
      exact mul_assoc μ_inv (matUnit k p₀ i r) (matMul A (matUnit q₀ k) r j)
    rw [hsm, matMul_unit_left, matMul_unit_right]
    by_cases hi : i = k
    · by_cases hj : j = k
      · simp [hi, hj, hinv]
      · simp [hi, hj, mul_zero]
    · simp [hi, mul_zero]
  rw [finSum_congr hterm]
  by_cases hij : i = j
  · subst hij
    have h1 : finSum (fun k : Fin n => if i = k ∧ i = k then (one : K) else zero) =
              finSum (fun k : Fin n => if i = k then (one : K) else zero) := by
      apply finSum_congr; intro k; simp
    rw [h1, finSum_ite_eq' i (fun _ => one)]
    simp [matId, kron]
  · have h1 : finSum (fun k : Fin n => if i = k ∧ j = k then (one : K) else zero) =
              finSum (fun _ : Fin n => (zero : K)) := by
      apply finSum_congr
      intro k
      have hne : ¬ (i = k ∧ j = k) := by
        intro ⟨h1, h2⟩; exact hij (h1.trans h2.symm)
      simp [hne]
    rw [h1, finSum_zero]
    simp [matId, kron, hij]

end Mat

/-! ## Section 3: Complete Characterization of Central Tensors in `M_n(K) ⊗ M_n(K)` -/

/-- Elements of `M_n(K) ⊗ M_n(K)` represented in the matrix-unit basis `E_{a,b} ⊗ E_{c,d}`. -/
abbrev MatTensor (K : Type) (n : Nat) := Fin n → Fin n → Fin n → Fin n → K

namespace MatTensor

open CRing Mat

variable {K : Type} [CRing K]

/-- Left `M_n(K)`-action: `(X · u)(a, b, c, d) = ∑_r X_{a, r} u(r, b, c, d)`. -/
def leftAct {n : Nat} (X : Mat K n) (u : MatTensor K n) : MatTensor K n :=
  fun a b c d => finSum (fun r => mul (X a r) (u r b c d))

/-- Right `M_n(K)`-action: `(u · X)(a, b, c, d) = ∑_r u(a, b, c, r) X_{r, d}`. -/
def rightAct {n : Nat} (u : MatTensor K n) (X : Mat K n) : MatTensor K n :=
  fun a b c d => finSum (fun r => mul (u a b c r) (X r d))

/-- Multiplication map `π : M_n(K) ⊗ M_n(K) → M_n(K)`, `π(E_{a,b} ⊗ E_{c,d}) = δ_{b,c} E_{a,d}`. -/
def multMap {n : Nat} (u : MatTensor K n) : Mat K n :=
  fun a d => finSum (fun b => u a b b d)

/-- Inner conjugation `Inn_{U, V}(x ⊗ y) = (x U) ⊗ (V y)`. -/
def innConj {n : Nat} (U V : Mat K n) (u : MatTensor K n) : MatTensor K n :=
  fun a b c d =>
    finSum (fun j => finSum (fun k => mul (mul (u a j k d) (U j b)) (V c k)))

/-- Canonical central tensor `u_v = ∑_{j, k, p} v_{j, k} E_{p, j} ⊗ E_{k, p}`. -/
def centralTensor {n : Nat} (v : Mat K n) : MatTensor K n :=
  fun a b c d => if a = d then v b c else zero

/-- Every `u_v` is central: `X · u_v = u_v · X` for all `X ∈ M_n(K)`. -/
theorem centralTensor_is_central {n : Nat} (v X : Mat K n) :
    leftAct X (centralTensor v) = rightAct (centralTensor v) X := by
  funext a b c d
  simp only [leftAct, rightAct, centralTensor]
  have hL : finSum (fun r => mul (X a r) (if r = d then v b c else zero)) =
            finSum (fun r => if r = d then mul (X a r) (v b c) else zero) := by
    apply finSum_congr
    intro r
    by_cases hr : r = d
    · simp [hr]
    · simp [hr, mul_zero]
  have hR : finSum (fun r => mul (if a = r then v b c else zero) (X r d)) =
            finSum (fun r => if a = r then mul (v b c) (X r d) else zero) := by
    apply finSum_congr
    intro r
    by_cases hr : a = r
    · simp [hr]
    · simp [hr, zero_mul]
  rw [hL, hR, finSum_ite_eq d (fun r => mul (X a r) (v b c)),
      finSum_ite_eq' a (fun r => mul (v b c) (X r d))]
  exact mul_comm (X a d) (v b c)

/-- Converse: every central tensor `u ∈ M_n(K) ⊗ M_n(K)` (with `n ≥ 1`) is of the form `u_v`. -/
theorem central_implies_centralTensor {n : Nat} (hn : 0 < n) (u : MatTensor K n)
    (hcent : ∀ p q : Fin n, leftAct (matUnit p q) u = rightAct u (matUnit p q)) :
    ∃ v : Mat K n, u = centralTensor v := by
  let z0 : Fin n := ⟨0, hn⟩
  refine ⟨fun b c => u z0 b c z0, ?_⟩
  funext a b c d
  simp only [centralTensor]
  have hEntry : ∀ p q i j k l : Fin n,
      (if i = p then u q j k l else zero) = (if l = q then u i j k p else zero) := by
    intro p q i j k l
    have heq := congrFun (congrFun (congrFun (congrFun (hcent p q) i) j) k) l
    simp only [leftAct, rightAct, matUnit] at heq
    have hL : finSum (fun r => mul (if i = p ∧ r = q then one else zero) (u r j k l)) =
              if i = p then u q j k l else zero := by
      by_cases hi : i = p
      · subst hi
        have h' : finSum (fun r => mul (if i = i ∧ r = q then one else zero) (u r j k l)) =
                  finSum (fun r => if r = q then u r j k l else zero) := by
          apply finSum_congr; intro r
          by_cases hr : r = q
          · simp [hr, one_mul]
          · simp [hr, zero_mul]
        rw [h', finSum_ite_eq q (fun r => u r j k l)]
        simp
      · simp only [hi, false_and, ↓reduceIte, zero_mul, finSum_zero]
    have hR : finSum (fun r => mul (u i j k r) (if r = p ∧ l = q then one else zero)) =
              if l = q then u i j k p else zero := by
      by_cases hl : l = q
      · subst hl
        have h' : finSum (fun r => mul (u i j k r) (if r = p ∧ l = l then one else zero)) =
                  finSum (fun r => if r = p then u i j k r else zero) := by
          apply finSum_congr; intro r
          by_cases hr : r = p
          · simp [hr, mul_one]
          · simp [hr, mul_zero]
        rw [h', finSum_ite_eq p (fun r => u i j k r)]
        simp
      · simp only [hl, and_false, ↓reduceIte, mul_zero, finSum_zero]
    rw [hL, hR] at heq
    exact heq
  by_cases had : a = d
  · subst had
    have h := hEntry z0 a z0 b c a
    simp at h ⊢
    exact h
  · have h := hEntry a a a b c d
    have hda : d ≠ a := fun h' => had h'.symm
    simp [hda, had] at h ⊢
    exact h

/-- `π(u_v) = tr(v) · I_n`. -/
theorem multMap_centralTensor {n : Nat} (v : Mat K n) :
    multMap (centralTensor v) = matSmul (matTrace v) (matId n) := by
  funext a d
  simp only [multMap, centralTensor, matSmul, matTrace, matId, kron]
  by_cases had : a = d
  · simp [had, mul_one]
  · simp [had, mul_zero, finSum_zero]

/-- Inner conjugation on central tensors: `Inn_{U, V}(u_v) = u_{U^T v V^T}`. -/
theorem innConj_centralTensor {n : Nat} (U V v : Mat K n) :
    innConj U V (centralTensor v) =
    centralTensor (matMul (matTranspose U) (matMul v (matTranspose V))) := by
  funext a b c d
  simp only [innConj, centralTensor, matMul, matTranspose]
  by_cases had : a = d
  · subst had
    simp only [↓reduceIte]
    have hR : finSum (fun j => mul (U j b) (finSum (fun k => mul (v j k) (V c k)))) =
              finSum (fun j => finSum (fun k => mul (mul (v j k) (U j b)) (V c k))) := by
      apply finSum_congr
      intro j
      rw [← finSum_mul_left]
      apply finSum_congr
      intro k
      rw [mul_left_comm, mul_assoc]
    rw [hR]
  · simp only [had, ↓reduceIte, zero_mul]
    have h1 : finSum (fun _ : Fin n => finSum (fun _ : Fin n => (zero : K))) = zero := by
      rw [finSum_congr (fun _ => finSum_zero n)]
      exact finSum_zero n
    exact h1

/-- Trace-evaluation identity (Step 4 of Question 9):
    For any `v, A, y, z ∈ M_n(K)`,
    `∑_{p, j, k} v_{j, k} tr(A y E_{p, j} z) E_{k, p} = v^T z A y`. -/
theorem trace_eval_centralTensor {n : Nat} (v A y z : Mat K n) :
    ∀ k p : Fin n,
      finSum (fun j => mul (v j k) (matTrace (matMul (matMul A y) (matMul (matUnit p j) z)))) =
      matMul (matTranspose v) (matMul z (matMul A y)) k p := by
  intro k p
  have htr : ∀ j : Fin n,
      matTrace (matMul (matMul A y) (matMul (matUnit p j) z)) =
      matMul z (matMul A y) j p := by
    intro j
    rw [← matMul_assoc, matTrace_mul_comm, ← matMul_assoc, matTrace_mul_unit]
  simp only [matMul, matTranspose]
  apply finSum_congr
  intro j
  have h := htr j
  simp only [matMul] at h
  rw [h]

end MatTensor

/-! ## Section 4: Heisenberg-Weyl Averaging Theorem (All `n ≥ 1`) -/

/-- A primitive `n`-th root of unity in a commutative ring `K`:
    `ω^n = 1` and `∑_{b=0}^{n-1} ω^{b k} = 0` for all `1 ≤ k < n`. -/
structure PrimRootOfUnity (K : Type) [CRing K] (n : Nat) where
  ω : K
  hn : 0 < n
  pow_n : CRing.pow ω n = CRing.one
  geom_sum_zero : ∀ k : Nat, 0 < k → k < n →
    CRing.finSum (fun b : Fin n => CRing.pow ω (b.val * k)) = CRing.zero

namespace HeisenbergWeyl

open CRing Mat MatTensor

variable {K : Type} [CRing K]

theorem pow_mod {n : Nat} (r : PrimRootOfUnity K n) (m : Nat) :
    pow r.ω (m % n) = pow r.ω m := by
  have hdiv : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
  conv => rhs; rw [hdiv]
  rw [pow_add, pow_mul, r.pow_n, one_pow, one_mul]

/-- Cyclic shift power `S^a`: `(S^a)_{i, j} = 1` iff `(j + a) % n = i`. -/
def shiftPow (n : Nat) (a : Fin n) : Mat K n :=
  fun i j => if (j.val + a.val) % n = i.val then one else zero

/-- Inverse cyclic shift power `S^{-a}`: `(S^{-a})_{i, j} = 1` iff `(i + a) % n = j`. -/
def shiftInvPow (n : Nat) (a : Fin n) : Mat K n :=
  fun i j => if (i.val + a.val) % n = j.val then one else zero

/-- Diagonal phase power `D^b`: `(D^b)_{i, j} = δ_{i, j} ω^{b · i}`. -/
def diagPow {n : Nat} (r : PrimRootOfUnity K n) (b : Fin n) : Mat K n :=
  fun i j => if i = j then pow r.ω (b.val * i.val) else zero

/-- Inverse diagonal phase power `D^{-b}`: `(D^{-b})_{i, j} = δ_{i, j} ω^{b · (n - i)}`. -/
def diagInvPow {n : Nat} (r : PrimRootOfUnity K n) (b : Fin n) : Mat K n :=
  fun i j => if i = j then pow r.ω (b.val * (n - i.val)) else zero

/-- Heisenberg-Weyl unitary `U_{a, b} = S^a D^b`. -/
def hwMat {n : Nat} (r : PrimRootOfUnity K n) (a b : Fin n) : Mat K n :=
  matMul (shiftPow n a) (diagPow r b)

/-- Inverse Heisenberg-Weyl unitary `U_{a, b}^{-1} = D^{-b} S^{-a}`. -/
def hwInvMat {n : Nat} (r : PrimRootOfUnity K n) (a b : Fin n) : Mat K n :=
  matMul (diagInvPow r b) (shiftInvPow n a)

theorem diagPow_mul_inv {n : Nat} (r : PrimRootOfUnity K n) (b : Fin n) :
    matMul (diagPow r b) (diagInvPow r b) = matId n := by
  funext i j
  simp only [matMul, diagPow, diagInvPow, matId, kron]
  have h1 : finSum (fun k => mul (if i = k then pow r.ω (b.val * i.val) else zero)
                                 (if k = j then pow r.ω (b.val * (n - k.val)) else zero)) =
            finSum (fun k => if i = k then mul (pow r.ω (b.val * i.val))
                                               (if k = j then pow r.ω (b.val * (n - k.val)) else zero)
                             else zero) := by
    apply finSum_congr; intro k
    by_cases hk : i = k
    · simp [hk]
    · simp [hk, zero_mul]
  rw [h1, finSum_ite_eq' i]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt i.isLt),
        Nat.mul_comm, pow_mul, r.pow_n, one_pow]
  · simp [hij, mul_zero]

theorem diagInvPow_mul {n : Nat} (r : PrimRootOfUnity K n) (b : Fin n) :
    matMul (diagInvPow r b) (diagPow r b) = matId n := by
  funext i j
  simp only [matMul, diagPow, diagInvPow, matId, kron]
  have h1 : finSum (fun k => mul (if i = k then pow r.ω (b.val * (n - i.val)) else zero)
                                 (if k = j then pow r.ω (b.val * k.val) else zero)) =
            finSum (fun k => if i = k then mul (pow r.ω (b.val * (n - i.val)))
                                               (if k = j then pow r.ω (b.val * k.val) else zero)
                             else zero) := by
    apply finSum_congr; intro k
    by_cases hk : i = k
    · simp [hk]
    · simp [hk, zero_mul]
  rw [h1, finSum_ite_eq' i]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt i.isLt),
        Nat.mul_comm, pow_mul, r.pow_n, one_pow]
  · simp [hij, mul_zero]

/-- Helper: cyclic addition mod `n` on `Fin n`. -/
def finAdd {n : Nat} (hn : 0 < n) (x y : Fin n) : Fin n :=
  ⟨(x.val + y.val) % n, Nat.mod_lt _ hn⟩

/-- Helper: cyclic subtraction mod `n` on `Fin n`. -/
def finSub {n : Nat} (hn : 0 < n) (x y : Fin n) : Fin n :=
  ⟨(x.val + (n - y.val)) % n, Nat.mod_lt _ hn⟩

theorem finAdd_finSub {n : Nat} (hn : 0 < n) (x y : Fin n) :
    finAdd hn (finSub hn x y) y = x := by
  apply Fin.ext
  simp only [finAdd, finSub]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt y.isLt),
      Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

theorem finSub_finAdd {n : Nat} (hn : 0 < n) (x y : Fin n) :
    finSub hn (finAdd hn x y) y = x := by
  apply Fin.ext
  simp only [finAdd, finSub]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt y.isLt),
      Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

theorem shiftPow_mul_inv {n : Nat} (hn : 0 < n) (a : Fin n) :
    matMul (shiftPow (K := K) n a) (shiftInvPow (K := K) n a) = matId n := by
  funext i j
  simp only [matMul, shiftPow, shiftInvPow, matId, kron]
  have h1 : finSum (fun k : Fin n => mul (if (k.val + a.val) % n = i.val then (one : K) else zero)
                                         (if (k.val + a.val) % n = j.val then one else zero)) =
            finSum (fun k : Fin n => if k = finSub hn i a then
                                       (if (k.val + a.val) % n = j.val then (one : K) else zero)
                                     else zero) := by
    apply finSum_congr; intro k
    have hiff : ((k.val + a.val) % n = i.val) ↔ (k = finSub hn i a) := by
      constructor
      · intro h
        have h' : finAdd hn k a = i := Fin.ext h
        rw [← finSub_finAdd hn k a, h']
      · intro h
        rw [h]
        exact congrArg Fin.val (finAdd_finSub hn i a)
    by_cases hk : k = finSub hn i a
    · have hk' := hiff.mpr hk
      simp only [hk', ↓reduceIte, one_mul]
      simp only [hk, ↓reduceIte]
    · have hk' : (k.val + a.val) % n ≠ i.val := fun h => hk (hiff.mp h)
      simp only [hk', hk, ↓reduceIte, zero_mul]
  rw [h1, finSum_ite_eq (finSub hn i a)]
  have hval : ((finSub hn i a).val + a.val) % n = i.val :=
    congrArg Fin.val (finAdd_finSub hn i a)
  rw [hval]
  by_cases hij : i = j
  · simp [hij]
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hne]

theorem shiftInvPow_mul {n : Nat} (hn : 0 < n) (a : Fin n) :
    matMul (shiftInvPow (K := K) n a) (shiftPow (K := K) n a) = matId n := by
  funext i j
  simp only [matMul, shiftPow, shiftInvPow, matId, kron]
  have h1 : finSum (fun k : Fin n => mul (if (i.val + a.val) % n = k.val then (one : K) else zero)
                                         (if (j.val + a.val) % n = k.val then one else zero)) =
            finSum (fun k : Fin n => if k = finAdd hn i a then
                                       (if (j.val + a.val) % n = k.val then (one : K) else zero)
                                     else zero) := by
    apply finSum_congr; intro k
    have hiff : ((i.val + a.val) % n = k.val) ↔ (k = finAdd hn i a) := by
      constructor
      · intro h; exact Fin.ext h.symm
      · intro h; exact (congrArg Fin.val h).symm
    by_cases hk : k = finAdd hn i a
    · have hk' := hiff.mpr hk
      simp only [hk', hk, ↓reduceIte, one_mul]
    · have hk' : (i.val + a.val) % n ≠ k.val := fun h => hk (hiff.mp h)
      simp only [hk', hk, ↓reduceIte, zero_mul]
  rw [h1, finSum_ite_eq (finAdd hn i a)]
  have hiff : ((j.val + a.val) % n = (finAdd hn i a).val) ↔ (i = j) := by
    constructor
    · intro h
      have h' : finAdd hn j a = finAdd hn i a := Fin.ext h
      have h'' := congrArg (fun x => finSub hn x a) h'
      rw [finSub_finAdd, finSub_finAdd] at h''
      exact h''.symm
    · intro h; subst h; rfl
  by_cases hij : i = j
  · have hij' := hiff.mpr hij
    simp only [hij', hij, ↓reduceIte]
  · have hne : (j.val + a.val) % n ≠ (finAdd hn i a).val := fun h => hij (hiff.mp h)
    simp only [hne, hij, ↓reduceIte]

/-- `U_{a, b} U_{a, b}^{-1} = I_n`. -/
theorem hwMat_mul_inv {n : Nat} (r : PrimRootOfUnity K n) (a b : Fin n) :
    matMul (hwMat r a b) (hwInvMat r a b) = matId n := by
  unfold hwMat hwInvMat
  rw [matMul_assoc, ← matMul_assoc (diagPow r b), diagPow_mul_inv, matMul_id_left,
      shiftPow_mul_inv r.hn]

/-- `U_{a, b}^{-1} U_{a, b} = I_n`. -/
theorem hwInvMat_mul {n : Nat} (r : PrimRootOfUnity K n) (a b : Fin n) :
    matMul (hwInvMat r a b) (hwMat r a b) = matId n := by
  unfold hwMat hwInvMat
  rw [matMul_assoc, ← matMul_assoc (shiftInvPow n a), shiftInvPow_mul r.hn, matMul_id_left,
      diagInvPow_mul]

/-- Step 1 of Heisenberg-Weyl averaging: averaging `D^b X D^{-b}` over `b ∈ Fin n`
    kills all off-diagonal entries and multiplies diagonal entries by `n`. -/
theorem diag_average {n : Nat} (r : PrimRootOfUnity K n) (X : Mat K n) :
    ∀ i j : Fin n,
      finSum (fun b : Fin n => matMul (matMul (diagPow r b) X) (diagInvPow r b) i j) =
      if i = j then mul (natCast n) (X i i) else zero := by
  intro i j
  have hterm : ∀ b : Fin n,
      matMul (matMul (diagPow r b) X) (diagInvPow r b) i j =
      mul (pow r.ω (b.val * ((i.val + (n - j.val)) % n))) (X i j) := by
    intro b
    simp only [matMul, diagPow, diagInvPow]
    have hL : ∀ k : Fin n,
        finSum (fun t => mul (if i = t then pow r.ω (b.val * i.val) else zero) (X t k)) =
        mul (pow r.ω (b.val * i.val)) (X i k) := by
      intro k
      have h' : finSum (fun t => mul (if i = t then pow r.ω (b.val * i.val) else zero) (X t k)) =
                finSum (fun t => if i = t then mul (pow r.ω (b.val * i.val)) (X t k) else zero) := by
        apply finSum_congr; intro t
        by_cases ht : i = t
        · simp [ht]
        · simp [ht, zero_mul]
      rw [h', finSum_ite_eq' i]
    rw [finSum_congr (fun k => congrArg (fun x => mul x _) (hL k))]
    have hR : finSum (fun k => mul (mul (pow r.ω (b.val * i.val)) (X i k))
                                   (if k = j then pow r.ω (b.val * (n - k.val)) else zero)) =
              finSum (fun k => if k = j then
                                 mul (mul (pow r.ω (b.val * i.val)) (X i k))
                                     (pow r.ω (b.val * (n - k.val)))
                               else zero) := by
      apply finSum_congr; intro k
      by_cases hk : k = j
      · simp [hk]
      · simp [hk, mul_zero]
    rw [hR, finSum_ite_eq j]
    rw [mul_comm (pow r.ω (b.val * i.val)) (X i j), mul_assoc, ← pow_add,
        mul_comm (X i j), ← Nat.mul_add]
    have hmod : pow r.ω (b.val * (i.val + (n - j.val))) =
                pow r.ω (b.val * ((i.val + (n - j.val)) % n)) := by
      rw [← pow_mod r (b.val * (i.val + (n - j.val))),
          ← pow_mod r (b.val * ((i.val + (n - j.val)) % n)),
          Nat.mul_mod_mod]
    rw [hmod]
  rw [finSum_congr hterm, finSum_mul_right]
  by_cases hij : i = j
  · subst hij
    have hmod : (i.val + (n - i.val)) % n = 0 := by
      rw [Nat.add_sub_of_le (Nat.le_of_lt i.isLt), Nat.mod_self]
    rw [hmod]
    have h1 : finSum (fun b : Fin n => pow r.ω (b.val * 0)) = natCast n := by
      have h' : finSum (fun b : Fin n => pow r.ω (b.val * 0)) =
                finSum (fun _ : Fin n => (one : K)) := by
        apply finSum_congr; intro b; simp [pow_zero]
      rw [h', finSum_const, mul_one]
    rw [h1]
    simp
  · let k := (i.val + (n - j.val)) % n
    have hk_lt : k < n := Nat.mod_lt _ r.hn
    have hk_pos : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro hk0
      have h1 : finSub r.hn i j = ⟨0, r.hn⟩ := Fin.ext hk0
      have h2 := congrArg (fun x => finAdd r.hn x j) h1
      rw [finAdd_finSub] at h2
      have h3 : finAdd r.hn ⟨0, r.hn⟩ j = j := by
        apply Fin.ext; simp [finAdd, Nat.mod_eq_of_lt j.isLt]
      rw [h3] at h2
      exact hij h2
    rw [r.geom_sum_zero k hk_pos hk_lt, zero_mul]
    simp [hij]

/-- Step 2 of Heisenberg-Weyl averaging: averaging `S^a (diag d) S^{-a}` over `a ∈ Fin n`
    replaces every diagonal entry by `∑_k d_k`. -/
theorem shift_average_diag {n : Nat} (hn : 0 < n) (d : Fin n → K) :
    ∀ i j : Fin n,
      finSum (fun a : Fin n =>
        matMul (matMul (shiftPow n a) (fun p q => if p = q then d p else zero))
               (shiftInvPow n a) i j) =
      if i = j then finSum d else zero := by
  intro i j
  have hterm : ∀ a : Fin n,
      matMul (matMul (shiftPow n a) (fun p q => if p = q then d p else zero))
             (shiftInvPow n a) i j =
      if i = j then d (finSub hn i a) else zero := by
    intro a
    simp only [matMul, shiftPow, shiftInvPow]
    have hL : ∀ k : Fin n,
        finSum (fun t => mul (if (t.val + a.val) % n = i.val then one else zero)
                             (if t = k then d t else zero)) =
        if (k.val + a.val) % n = i.val then d k else zero := by
      intro k
      have h' : finSum (fun t => mul (if (t.val + a.val) % n = i.val then one else zero)
                                     (if t = k then d t else zero)) =
                finSum (fun t => if t = k then
                                   mul (if (t.val + a.val) % n = i.val then one else zero) (d t)
                                 else zero) := by
        apply finSum_congr; intro t
        by_cases ht : t = k
        · simp [ht]
        · simp [ht, mul_zero]
      rw [h', finSum_ite_eq k]
      by_cases h : (k.val + a.val) % n = i.val
      · simp [h, one_mul]
      · simp [h, zero_mul]
    rw [finSum_congr (fun k => congrArg (fun x => mul x _) (hL k))]
    have hR : finSum (fun k => mul (if (k.val + a.val) % n = i.val then d k else zero)
                                   (if (k.val + a.val) % n = j.val then one else zero)) =
              finSum (fun k => if k = finSub hn i a then
                                 mul (d k) (if (k.val + a.val) % n = j.val then one else zero)
                               else zero) := by
      apply finSum_congr; intro k
      have hiff : ((k.val + a.val) % n = i.val) ↔ (k = finSub hn i a) := by
        constructor
        · intro h
          have h' : finAdd hn k a = i := Fin.ext h
          rw [← finSub_finAdd hn k a, h']
        · intro h; rw [h]; exact congrArg Fin.val (finAdd_finSub hn i a)
      by_cases hk : k = finSub hn i a
      · have hk' := hiff.mpr hk
        simp only [hk', ↓reduceIte]
        simp only [hk, ↓reduceIte]
      · have hk' : (k.val + a.val) % n ≠ i.val := fun h => hk (hiff.mp h)
        simp only [hk', hk, ↓reduceIte, zero_mul]
    rw [hR, finSum_ite_eq (finSub hn i a)]
    have hval : ((finSub hn i a).val + a.val) % n = i.val :=
      congrArg Fin.val (finAdd_finSub hn i a)
    rw [hval]
    by_cases hij : i = j
    · simp [hij, mul_one]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hne, mul_zero]
  rw [finSum_congr hterm]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    exact finSum_bijection (fun a => finSub hn j a) (fun k => finSub hn j k)
      (fun a => by
        apply Fin.ext; simp only [finSub]
        have h1 : (j.val + (n - a.val)) % n < n := Nat.mod_lt _ hn
        have h2 : (j.val + (n - (j.val + (n - a.val)) % n)) % n = a.val := by
          have hmod : ((j.val + (n - a.val)) % n + (n - (j.val + (n - a.val)) % n)) = n :=
            Nat.add_sub_of_le (Nat.le_of_lt h1)
          have hadd : (j.val + (n - (j.val + (n - a.val)) % n)) % n =
                      ((j.val + (n - (j.val + (n - a.val)) % n)) + 0) % n := by simp
          have hstep : ((j.val + (n - (j.val + (n - a.val)) % n)) + (j.val + (n - a.val))) % n =
                       (j.val + (j.val + (n - a.val)) + (n - (j.val + (n - a.val)) % n)) % n := by
            congr 1; omega
          -- Cleaner: use `finAdd` cancellation
          have hEq : finAdd hn (finSub hn j (finSub hn j a)) (finSub hn j a) = j :=
            finAdd_finSub hn j (finSub hn j a)
          have hEq2 : finAdd hn a (finSub hn j a) = j := by
            apply Fin.ext; simp only [finAdd, finSub]
            rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm a.val j.val, Nat.add_assoc,
                Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          have hEq3 : finAdd hn (finSub hn j (finSub hn j a)) (finSub hn j a) =
                      finAdd hn a (finSub hn j a) := hEq.trans hEq2.symm
          have hEq4 := congrArg (fun x => finSub hn x (finSub hn j a)) hEq3
          rw [finSub_finAdd, finSub_finAdd] at hEq4
          exact congrArg Fin.val hEq4
        exact h2)
      (fun k => by
        have hEq : finAdd hn (finSub hn j (finSub hn j k)) (finSub hn j k) = j :=
          finAdd_finSub hn j (finSub hn j k)
        have hEq2 : finAdd hn k (finSub hn j k) = j := by
          apply Fin.ext; simp only [finAdd, finSub]
          rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm k.val j.val, Nat.add_assoc,
              Nat.add_sub_of_le (Nat.le_of_lt k.isLt), Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have hEq3 := congrArg (fun x => finSub hn x (finSub hn j k)) (hEq.trans hEq2.symm)
        rw [finSub_finAdd, finSub_finAdd] at hEq3
        exact hEq3)
      d
  · simp [hij, finSum_zero]

/-- **Main Heisenberg-Weyl Averaging Theorem (all `n ≥ 1`)**:
    `∑_{a, b} U_{a, b} X U_{a, b}^{-1} = n · tr(X) · I_n` for every `X ∈ M_n(K)`. -/
theorem heisenberg_weyl_average {n : Nat} (r : PrimRootOfUnity K n) (X : Mat K n) :
    ∀ i j : Fin n,
      finSum (fun a : Fin n =>
        finSum (fun b : Fin n =>
          matMul (matMul (hwMat r a b) X) (hwInvMat r a b) i j)) =
      matSmul (mul (natCast n) (matTrace X)) (matId n) i j := by
  intro i j
  have hinner : ∀ a : Fin n,
      finSum (fun b : Fin n =>
        matMul (matMul (hwMat r a b) X) (hwInvMat r a b) i j) =
      matMul (matMul (shiftPow n a) (fun p q => if p = q then mul (natCast n) (X p p) else zero))
             (shiftInvPow n a) i j := by
    intro a
    have hassoc : ∀ b : Fin n,
        matMul (matMul (hwMat r a b) X) (hwInvMat r a b) i j =
        matMul (matMul (shiftPow n a) (matMul (matMul (diagPow r b) X) (diagInvPow r b)))
               (shiftInvPow n a) i j := by
      intro b
      unfold hwMat hwInvMat
      rw [matMul_assoc (shiftPow n a), matMul_assoc (shiftPow n a),
          ← matMul_assoc (matMul (diagPow r b) X), ← matMul_assoc (shiftPow n a)]
    rw [finSum_congr hassoc]
    simp only [matMul]
    -- Pull `finSum` over `b` inside the matrix multiplications by `shiftPow n a` and `shiftInvPow n a`
    rw [finSum_comm]
    have h1 : ∀ k : Fin n,
        finSum (fun b => mul (finSum (fun t => mul (shiftPow n a i t)
                                                   (matMul (matMul (diagPow r b) X) (diagInvPow r b) t k)))
                             (shiftInvPow n a k j)) =
        mul (finSum (fun t => mul (shiftPow n a i t)
                                  (if t = k then mul (natCast n) (X t t) else zero)))
            (shiftInvPow n a k j) := by
      intro k
      rw [finSum_mul_right]
      congr 1
      rw [finSum_comm]
      apply finSum_congr
      intro t
      rw [finSum_mul_left, diag_average r X t k]
    exact finSum_congr h1
  rw [finSum_congr hinner, shift_average_diag r.hn (fun p => mul (natCast n) (X p p)) i j]
  simp only [matSmul, matId, kron, matTrace]
  rw [finSum_mul_left]
  by_cases hij : i = j
  · simp [hij, mul_one]
  · simp [hij, mul_zero]

/-- Transpose version: `∑_{a, b} U_{a, b}^T v (U_{a, b}^{-1})^T = n · tr(v) · I_n`. -/
theorem heisenberg_weyl_average_transpose {n : Nat} (r : PrimRootOfUnity K n) (v : Mat K n) :
    ∀ i j : Fin n,
      finSum (fun a : Fin n =>
        finSum (fun b : Fin n =>
          matMul (matMul (matTranspose (hwMat r a b)) v) (matTranspose (hwInvMat r a b)) i j)) =
      matSmul (mul (natCast n) (matTrace v)) (matId n) i j := by
  intro i j
  -- Note `(U^T v (U⁻¹)^T)_{i, j} = ((U⁻¹ v^T U)^T)_{i, j} = (U⁻¹ v^T U)_{j, i}`
  -- Equivalently, `U^T v (U⁻¹)^T = (U⁻¹ v^T U)^T`, wait: `(A B C)^T = C^T B^T A^T`!
  -- Here `A = U^T`, `B = v`, `C = (U⁻¹)^T`, so `(U^T v (U⁻¹)^T)_{i, j} = (U⁻¹ v^T U)_{j, i}`!
  -- Wait: we have `U X U⁻¹`, not `U⁻¹ X U`! Let's check `(U⁻¹)^T`:
  -- `((hwMat r a b)^T v (hwInvMat r a b)^T)_{i, j}`:
  -- Actually `(U_{a, b}^T)` is `D^b S^{-a}` and `(U_{a, b}^{-1})^T` is `S^a D^{-b}`!
  -- Even simpler: `(A B C)^T = C^T B^T A^T` applied to `A = hwInvMat`, `B = v^T`, `C = hwMat`:
  -- No, `A = hwMat`, `B = v^T`, `C = hwInvMat` gives `(hwMat v^T hwInvMat)^T = hwInvMat^T v hwMat^T`!
  -- So instead, we average `Inn_{hwInvMat, hwMat}(u_v) = u_{hwInvMat^T v hwMat^T}`!
  -- Let's prove BOTH: here we directly use `(hwInvMat^T v hwMat^T)_{i, j} = (hwMat v^T hwInvMat)_{j, i}`!
  have htr : ∀ A B : Mat K n, matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
    intro A B; funext p q; simp only [matTranspose, matMul]
    apply finSum_congr; intro k; exact mul_comm (A q k) (B k p)
  have htr_id : matTrace (matTranspose v) = matTrace v := rfl
  -- Direct calculation for `U^T v (U⁻¹)^T`: `shiftPow^T = shiftInvPow`, `diagPow^T = diagPow`!
  have hst : ∀ a : Fin n, matTranspose (shiftPow (K := K) n a) = shiftInvPow (K := K) n a := by
    intro a; funext p q; rfl
  have hsit : ∀ a : Fin n, matTranspose (shiftInvPow (K := K) n a) = shiftPow (K := K) n a := by
    intro a; funext p q; rfl
  have hdt : ∀ b : Fin n, matTranspose (diagPow r b) = diagPow r b := by
    intro b; funext p q; simp only [matTranspose, diagPow]
    by_cases h : p = q
    · subst h; simp
    · have h' : q ≠ p := fun heq => h heq.symm
      simp [h, h']
  have hdit : ∀ b : Fin n, matTranspose (diagInvPow r b) = diagInvPow r b := by
    intro b; funext p q; simp only [matTranspose, diagInvPow]
    by_cases h : p = q
    · subst h; simp
    · have h' : q ≠ p := fun heq => h heq.symm
      simp [h, h']
  -- `(hwMat r a b)^T = D^b S^{-a}` and `(hwInvMat r a b)^T = S^a D^{-b}`!
  -- So `U_{a,b}^T v (U_{a,b}^{-1})^T = D^b (S^{-a} v S^a) D^{-b}`!
  have hstep : ∀ a b : Fin n,
      matMul (matMul (matTranspose (hwMat r a b)) v) (matTranspose (hwInvMat r a b)) i j =
      matMul (matMul (diagPow r b) (matMul (matMul (shiftInvPow n a) v) (shiftPow n a)))
             (diagInvPow r b) i j := by
    intro a b
    unfold hwMat hwInvMat
    rw [htr, htr, hst, hsit, hdt, hdit]
    rw [matMul_assoc (diagPow r b), matMul_assoc (diagPow r b),
        ← matMul_assoc (matMul (shiftInvPow n a) v), ← matMul_assoc (diagPow r b)]
  rw [finSum_congr (fun a => finSum_congr (hstep a))]
  rw [finSum_comm]
  have hdiag : ∀ a : Fin n,
      finSum (fun b : Fin n =>
        matMul (matMul (diagPow r b) (matMul (matMul (shiftInvPow n a) v) (shiftPow n a)))
               (diagInvPow r b) i j) =
      if i = j then mul (natCast n) (matMul (matMul (shiftInvPow n a) v) (shiftPow n a) i i)
      else zero := by
    intro a
    exact diag_average r (matMul (matMul (shiftInvPow n a) v) (shiftPow n a)) i j
  rw [finSum_comm, finSum_congr hdiag]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, matSmul, matId, kron, mul_one]
    rw [finSum_mul_left]
    congr 1
    -- `∑_a (S^{-a} v S^a)_{i, i} = ∑_a v_{(i + a) % n, (i + a) % n} = tr(v)`
    have hdiag_a : ∀ a : Fin n,
        matMul (matMul (shiftInvPow n a) v) (shiftPow n a) i i =
        v (finAdd r.hn i a) (finAdd r.hn i a) := by
      intro a
      simp only [matMul, shiftInvPow, shiftPow]
      have hL : ∀ k : Fin n,
          finSum (fun t => mul (if (i.val + a.val) % n = t.val then one else zero) (v t k)) =
          v (finAdd r.hn i a) k := by
        intro k
        have h' : finSum (fun t => mul (if (i.val + a.val) % n = t.val then one else zero) (v t k)) =
                  finSum (fun t => if t = finAdd r.hn i a then v t k else zero) := by
          apply finSum_congr; intro t
          have hiff : ((i.val + a.val) % n = t.val) ↔ (t = finAdd r.hn i a) := by
            constructor
            · intro h; exact Fin.ext h.symm
            · intro h; exact (congrArg Fin.val h).symm
          by_cases ht : t = finAdd r.hn i a
          · simp [ht, hiff.mpr ht, one_mul]
          · have ht' : (i.val + a.val) % n ≠ t.val := fun h => ht (hiff.mp h)
            simp [ht, ht', zero_mul]
        rw [h', finSum_ite_eq (finAdd r.hn i a)]
      rw [finSum_congr (fun k => congrArg (fun x => mul x _) (hL k))]
      have hR : finSum (fun k => mul (v (finAdd r.hn i a) k)
                                     (if (i.val + a.val) % n = k.val then one else zero)) =
                finSum (fun k => if k = finAdd r.hn i a then v (finAdd r.hn i a) k else zero) := by
        apply finSum_congr; intro k
        have hiff : ((i.val + a.val) % n = k.val) ↔ (k = finAdd r.hn i a) := by
          constructor
          · intro h; exact Fin.ext h.symm
          · intro h; exact (congrArg Fin.val h).symm
        by_cases hk : k = finAdd r.hn i a
        · simp [hk, hiff.mpr hk, mul_one]
        · have hk' : (i.val + a.val) % n ≠ k.val := fun h => hk (hiff.mp h)
          simp [hk, hk', mul_zero]
      rw [hR, finSum_ite_eq (finAdd r.hn i a)]
    rw [finSum_congr hdiag_a]
    exact finSum_bijection (fun a => finAdd r.hn i a) (fun k => finSub r.hn k i)
      (fun a => by
        have hcomm : finAdd r.hn i a = finAdd r.hn a i := by
          apply Fin.ext; simp [finAdd, Nat.add_comm]
        rw [hcomm, finSub_finAdd])
      (fun k => by
        have hcomm : finAdd r.hn i (finSub r.hn k i) = finAdd r.hn (finSub r.hn k i) i := by
          apply Fin.ext; simp [finAdd, Nat.add_comm]
        rw [hcomm, finAdd_finSub])
      (fun k => v k k)
  · simp [hij, finSum_zero, matSmul, matId, kron, mul_zero]

/-- Averaging `Inn_{U_{a, b}, U_{a, b}^{-1}}(u_v)` over all `a, b ∈ Fin n` produces
    `n · tr(v) · u_{I_n}` (a scalar multiple of the canonical diagonal of `M_n(K)`). -/
theorem heisenberg_weyl_average_centralTensor {n : Nat} (r : PrimRootOfUnity K n) (v : Mat K n) :
    ∀ p q s t : Fin n,
      finSum (fun a : Fin n =>
        finSum (fun b : Fin n =>
          innConj (hwMat r a b) (hwInvMat r a b) (centralTensor v) p q s t)) =
      centralTensor (matSmul (mul (natCast n) (matTrace v)) (matId n)) p q s t := by
  intro p q s t
  have h1 : ∀ a b : Fin n,
      innConj (hwMat r a b) (hwInvMat r a b) (centralTensor v) p q s t =
      centralTensor (matMul (matMul (matTranspose (hwMat r a b)) v)
                            (matTranspose (hwInvMat r a b))) p q s t := by
    intro a b
    rw [innConj_centralTensor, ← matMul_assoc]
  rw [finSum_congr (fun a => finSum_congr (h1 a))]
  simp only [centralTensor]
  by_cases hpt : p = t
  · simp only [hpt, ↓reduceIte]
    exact heisenberg_weyl_average_transpose r v q s
  · simp only [hpt, ↓reduceIte, finSum_zero]

end HeisenbergWeyl

/-! ## Section 5: Ordered Fields, Normed Algebras, and Bounded Approximate Identities -/

/-- Standard Archimedean ordered field for norm inequalities. -/
class OrdField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_comm : ∀ a b : R, add a b = add b a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  mul_comm : ∀ a b : R, mul a b = mul b a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : R, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : R}, le a b → le b a → a = b
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ (le a b ∧ ¬ le b a)
  le_total : ∀ a b : R, le a b ∨ le b a
  add_le_add_left : ∀ {a b : R}, le a b → ∀ c : R, le (add c a) (add c b)
  mul_nonneg : ∀ {a b : R}, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ {a b : R}, lt zero a → lt zero b → lt zero (mul a b)
  archimedean : ∀ x : R, ∃ n : Nat, lt x (Nat.rec zero (fun _ acc => add acc one) n)

namespace OrdField

variable {R : Type} [OrdField R]

def sub (a b : R) : R := add a (neg b)
def two : R := add one one

theorem lt_of_lt_of_le {a b c : R} (hab : lt a b) (hbc : le b c) : lt a c := by
  rw [lt_iff_le_not_le] at hab ⊢
  exact ⟨le_trans hab.1 hbc, fun hca => hab.2 (le_trans hbc hca)⟩

theorem lt_of_le_of_lt {a b c : R} (hab : le a b) (hbc : lt b c) : lt a c := by
  rw [lt_iff_le_not_le] at hbc ⊢
  exact ⟨le_trans hab hbc.1, fun hca => hbc.2 (le_trans hca hab)⟩

theorem le_of_lt {a b : R} (h : lt a b) : le a b :=
  ((lt_iff_le_not_le a b).mp h).1

theorem ne_of_gt {a b : R} (h : lt b a) : a ≠ b := by
  intro heq; subst heq
  exact ((lt_iff_le_not_le a a).mp h).2 (le_refl a)

theorem add_le_add {a b c d : R} (h1 : le a b) (h2 : le c d) :
    le (add a c) (add b d) := by
  have h1' : le (add a c) (add b c) := by
    rw [add_comm a c, add_comm b c]
    exact add_le_add_left h1 c
  exact le_trans h1' (add_le_add_left h2 b)

theorem add_lt_add_of_lt_of_le {a b c d : R} (h1 : lt a b) (h2 : le c d) :
    lt (add a c) (add b d) := by
  rw [lt_iff_le_not_le] at h1 ⊢
  refine ⟨add_le_add h1.1 h2, fun hle => h1.2 ?_⟩
  have h3 := add_le_add hle (add_le_add_left h2 (neg d))
  have h4 : le (add (add b d) (neg d)) (add (add a c) (neg d)) := by
    rw [add_comm (add b d), add_comm (add a c)]
    exact add_le_add_left hle (neg d)
  rw [add_assoc, add_comm d (neg d), add_left_neg, add_zero] at h4
  have h5 : le (add (add a c) (neg d)) a := by
    have hc : le (add c (neg d)) zero := by
      have := add_le_add_left h2 (neg d)
      rw [add_comm (neg d) c, add_left_neg] at this
      exact this
    have := add_le_add_left hc a
    rw [add_zero, ← add_assoc] at this
    exact this
  exact le_trans h4 h5

theorem add_pos {a b : R} (ha : lt zero a) (hb : lt zero b) : lt zero (add a b) := by
  have h := add_lt_add_of_lt_of_le ha (le_of_lt hb)
  rw [zero_add] at h
  exact h

theorem zero_lt_two : lt (zero : R) two :=
  add_pos zero_lt_one zero_lt_one

theorem inv_pos {a : R} (ha : lt zero a) : lt zero (inv a) := by
  cases le_total zero (inv a) with
  | inl hle =>
    rw [lt_iff_le_not_le]
    refine ⟨hle, fun hle' => ?_⟩
    have h0 : inv a = zero := le_antisymm hle' hle
    have h1 : mul a (inv a) = one := mul_inv_cancel a (ne_of_gt ha)
    rw [h0] at h1
    have hm0 : mul a zero = zero := by
      have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
        rw [← left_distrib, add_zero, add_zero]
      have h' := congrArg (add (neg (mul a zero))) h
      rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h'
      exact h'
    rw [hm0] at h1
    exact ne_of_gt zero_lt_one h1.symm
  | inr hle =>
    exfalso
    have hneg : le zero (neg (inv a)) := by
      have := add_le_add_left hle (neg (inv a))
      rw [add_left_neg, add_zero] at this
      exact this
    have hp : le zero (mul a (neg (inv a))) := mul_nonneg (le_of_lt ha) hneg
    have hmul_neg : mul a (neg (inv a)) = neg (mul a (inv a)) := by
      have h : add (mul a (inv a)) (mul a (neg (inv a))) =
               add (mul a (inv a)) (neg (mul a (inv a))) := by
        rw [← left_distrib, add_comm (inv a), add_left_neg]
        have hm0 : mul a zero = zero := by
          have hh : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
            rw [← left_distrib, add_zero, add_zero]
          have hh' := congrArg (add (neg (mul a zero))) hh
          rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at hh'
          exact hh'
        rw [hm0, add_comm (mul a (inv a)), add_left_neg]
      have h' := congrArg (add (neg (mul a (inv a)))) h
      rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h'
      exact h'
    rw [hmul_neg, mul_inv_cancel a (ne_of_gt ha)] at hp
    have h10 : le (one : R) zero := by
      have := add_le_add_left hp (one : R)
      rw [add_zero, add_comm (one : R) (neg one), add_left_neg] at this
      exact this
    exact ((lt_iff_le_not_le zero one).mp zero_lt_one).2 h10

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : le a b) (hc : le zero c) :
    le (mul c a) (mul c b) := by
  have hba : le zero (add b (neg a)) := by
    have := add_le_add_left h (neg a)
    rw [add_left_neg, add_comm (neg a) b] at this
    exact this
  have hm := mul_nonneg hc hba
  rw [left_distrib] at hm
  have hca : mul c (neg a) = neg (mul c a) := by
    have hh : add (mul c a) (mul c (neg a)) = add (mul c a) (neg (mul c a)) := by
      rw [← left_distrib, add_comm a (neg a), add_left_neg]
      have hm0 : mul c zero = zero := by
        have h0 : add (mul c zero) (mul c zero) = add (mul c zero) zero := by
          rw [← left_distrib, add_zero, add_zero]
        have h0' := congrArg (add (neg (mul c zero))) h0
        rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h0'
        exact h0'
      rw [hm0, add_comm (mul c a), add_left_neg]
    have hh' := congrArg (add (neg (mul c a))) hh
    rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at hh'
    exact hh'
  rw [hca] at hm
  have hfin := add_le_add_left hm (mul c a)
  rw [add_zero, add_comm (mul c b), ← add_assoc, add_comm (mul c a) (neg (mul c a)),
      add_left_neg, zero_add] at hfin
  exact hfin

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : le a b) (hc : le zero c) :
    le (mul a c) (mul b c) := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem half_pos {ε : R} (hε : lt zero ε) :
    lt zero (mul ε (inv two)) ∧ add (mul ε (inv two)) (mul ε (inv two)) = ε := by
  refine ⟨mul_pos hε (inv_pos zero_lt_two), ?_⟩
  rw [← left_distrib]
  have h1 : add (inv (two : R)) (inv two) = mul two (inv two) := by
    unfold two
    rw [mul_comm, left_distrib, mul_one]
  rw [h1, mul_inv_cancel two (ne_of_gt zero_lt_two), mul_one]

/-- If `a ≤ b + ε` for every `ε > 0`, then `a ≤ b`. -/
theorem le_of_forall_pos_le_add {a b : R}
    (h : ∀ ε : R, lt zero ε → le a (add b ε)) : le a b := by
  cases le_total a b with
  | inl hle => exact hle
  | inr hba =>
    by_cases heq : a = b
    · rw [heq]; exact le_refl b
    · exfalso
      have hlt : lt b a := by
        rw [lt_iff_le_not_le]
        exact ⟨hba, fun hab => heq (le_antisymm hab hba)⟩
      have hd : lt zero (add a (neg b)) := by
        have := add_lt_add_of_lt_of_le hlt (le_refl (neg b))
        rw [add_comm b (neg b), add_left_neg] at this
        exact this
      obtain ⟨hpos, hsum⟩ := half_pos hd
      have hle := h (mul (add a (neg b)) (inv two)) hpos
      have hcontra : lt (add b (mul (add a (neg b)) (inv two))) a := by
        have h1 := add_lt_add_of_lt_of_le hpos (le_refl (add b (mul (add a (neg b)) (inv two))))
        rw [zero_add, add_comm (mul (add a (neg b)) (inv two)), add_assoc, hsum,
            add_comm a (neg b), ← add_assoc, add_comm b (neg b), add_left_neg, zero_add] at h1
        rw [add_comm (neg b) a] at h1
        exact h1
      exact ((lt_iff_le_not_le _ _).mp hcontra).2 hle

end OrdField

/-- A normed algebra over an ordered field `R` (standard axioms). -/
class NormedAlg (R : outParam Type) [OrdField R] (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  norm : A → R
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  zero_add : ∀ a : A, add zero a = a
  add_zero : ∀ a : A, add a zero = a
  add_comm : ∀ a b : A, add a b = add b a
  add_left_neg : ∀ a : A, add (neg a) a = zero
  mul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c : A, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : A, mul (add a b) c = add (mul a c) (mul b c)
  norm_nonneg : ∀ a : A, OrdField.le OrdField.zero (norm a)
  norm_zero : norm zero = OrdField.zero
  norm_neg : ∀ a : A, norm (neg a) = norm a
  norm_add_le : ∀ a b : A, OrdField.le (norm (add a b)) (OrdField.add (norm a) (norm b))
  norm_mul_le : ∀ a b : A, OrdField.le (norm (mul a b)) (OrdField.mul (norm a) (norm b))

namespace NormedAlg

open OrdField

variable {R A : Type} [OrdField R] [NormedAlg R A]

def sub (a b : A) : A := add a (neg b)

theorem add_right_neg (a : A) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem add_left_cancel {a b c : A} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem neg_mul (a b : A) : mul (neg a) b = neg (mul a b) := by
  have h : add (mul a b) (mul (neg a) b) = add (mul a b) (neg (mul a b)) := by
    rw [← right_distrib, add_right_neg]
    have hz : mul zero b = zero := by
      have hh : add (mul zero b) (mul zero b) = add (mul zero b) zero := by
        rw [← right_distrib, add_zero, add_zero]
      exact add_left_cancel hh
    rw [hz, add_right_neg]
  exact add_left_cancel h

theorem mul_neg (a b : A) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = add (mul a b) (neg (mul a b)) := by
    rw [← left_distrib, add_right_neg]
    have hz : mul a zero = zero := by
      have hh : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
        rw [← left_distrib, add_zero, add_zero]
      exact add_left_cancel hh
    rw [hz, add_right_neg]
  exact add_left_cancel h

theorem sub_self (a : A) : sub a a = zero := add_right_neg a

theorem norm_sub_le (a b c : A) :
    OrdField.le (norm (sub a c)) (OrdField.add (norm (sub a b)) (norm (sub b c))) := by
  have h : sub a c = add (sub a b) (sub b c) := by
    unfold sub
    rw [add_assoc, ← add_assoc (neg b) b (neg c), add_left_neg, zero_add]
  rw [h]
  exact norm_add_le (sub a b) (sub b c)

theorem norm_sub_comm (a b : A) : norm (sub a b) = norm (sub b a) := by
  have h : neg (sub a b) = sub b a := by
    unfold sub
    have hh : add (add a (neg b)) (add b (neg a)) = zero := by
      rw [add_assoc, ← add_assoc (neg b) b (neg a), add_left_neg, zero_add, add_right_neg]
    have hh' : add (add a (neg b)) (neg (add a (neg b))) =
               add (add a (neg b)) (add b (neg a)) := by
      rw [add_right_neg, hh]
    exact add_left_cancel hh'
  rw [← norm_neg (sub a b), h]

theorem norm_le_add_norm_sub (a b : A) :
    OrdField.le (norm a) (OrdField.add (norm b) (norm (sub a b))) := by
  have h : a = add b (sub a b) := by
    unfold sub
    rw [add_comm a (neg b), ← add_assoc, add_right_neg, zero_add]
  conv => lhs; rw [h]
  exact norm_add_le b (sub a b)

/-- A directed set `(I, ≤)`. -/
structure DirectedSet (I : Type) where
  le : I → I → Prop
  nonempty : Nonempty I
  directed : ∀ i j : I, ∃ k : I, le i k ∧ le j k

/-- Product of two directed sets. -/
def prodDirected {I J : Type} (dI : DirectedSet I) (dJ : DirectedSet J) :
    DirectedSet (I × J) where
  le p q := dI.le p.1 q.1 ∧ dJ.le p.2 q.2
  nonempty := by
    obtain ⟨i⟩ := dI.nonempty
    obtain ⟨j⟩ := dJ.nonempty
    exact ⟨(i, j)⟩
  directed p q := by
    obtain ⟨i, hi1, hi2⟩ := dI.directed p.1 q.1
    obtain ⟨j, hj1, hj2⟩ := dJ.directed p.2 q.2
    exact ⟨(i, j), ⟨hi1, hj1⟩, ⟨hi2, hj2⟩⟩

/-- Net convergence `x_i → x` in a normed algebra. -/
def NetLim {I : Type} (dI : DirectedSet I) (x : I → A) (lim : A) : Prop :=
  ∀ ε : R, OrdField.lt OrdField.zero ε →
    ∃ i₀ : I, ∀ i : I, dI.le i₀ i → OrdField.lt (norm (sub (x i) lim)) ε

/-- A two-sided ideal `J` in `A`. -/
structure TwoSidedIdeal (R : Type) [OrdField R] (A : Type) [NormedAlg R A] where
  mem : A → Prop
  zero_mem : mem zero
  add_mem : ∀ {a b : A}, mem a → mem b → mem (add a b)
  neg_mem : ∀ {a : A}, mem a → mem (neg a)
  mul_left_mem : ∀ (a : A) {x : A}, mem x → mem (mul a x)
  mul_right_mem : ∀ {x : A} (a : A), mem x → mem (mul x a)

/-- Intersection of two two-sided ideals. -/
def interIdeal (I₁ I₂ : TwoSidedIdeal R A) : TwoSidedIdeal R A where
  mem a := I₁.mem a ∧ I₂.mem a
  zero_mem := ⟨I₁.zero_mem, I₂.zero_mem⟩
  add_mem h1 h2 := ⟨I₁.add_mem h1.1 h2.1, I₂.add_mem h1.2 h2.2⟩
  neg_mem h := ⟨I₁.neg_mem h.1, I₂.neg_mem h.2⟩
  mul_left_mem a {_} h := ⟨I₁.mul_left_mem a h.1, I₂.mul_left_mem a h.2⟩
  mul_right_mem {_} a h := ⟨I₁.mul_right_mem a h.1, I₂.mul_right_mem a h.2⟩

/-- Bounded left approximate identity for an ideal `J`. -/
structure HasBoundedLeftAI (J : TwoSidedIdeal R A) where
  I : Type
  dir : DirectedSet I
  net : I → A
  mem_net : ∀ i : I, J.mem (net i)
  bound : R
  bound_nonneg : OrdField.le OrdField.zero bound
  norm_le : ∀ i : I, OrdField.le (norm (net i)) bound
  left_lim : ∀ a : A, J.mem a → NetLim dir (fun i => mul (net i) a) a

/-- Bounded right approximate identity for an ideal `J`. -/
structure HasBoundedRightAI (J : TwoSidedIdeal R A) where
  I : Type
  dir : DirectedSet I
  net : I → A
  mem_net : ∀ i : I, J.mem (net i)
  bound : R
  bound_nonneg : OrdField.le OrdField.zero bound
  norm_le : ∀ i : I, OrdField.le (norm (net i)) bound
  right_lim : ∀ a : A, J.mem a → NetLim dir (fun i => mul a (net i)) a

/-- Bounded two-sided approximate identity for an ideal `J`. -/
structure HasBAI (J : TwoSidedIdeal R A) where
  I : Type
  dir : DirectedSet I
  net : I → A
  mem_net : ∀ i : I, J.mem (net i)
  bound : R
  bound_nonneg : OrdField.le OrdField.zero bound
  norm_le : ∀ i : I, OrdField.le (norm (net i)) bound
  left_lim : ∀ a : A, J.mem a → NetLim dir (fun i => mul (net i) a) a
  right_lim : ∀ a : A, J.mem a → NetLim dir (fun i => mul a (net i)) a

/-- **Two-sided BAI from bounded left and right AIs**:
    `w_{α, β} = e_α + f_β - e_α f_β` is a bounded two-sided approximate identity
    with bound `C_R + C_L + C_R C_L`. -/
def bai_from_left_and_right (J : TwoSidedIdeal R A)
    (hL : HasBoundedLeftAI J) (hR : HasBoundedRightAI J) : HasBAI J := by
  let B := OrdField.add (OrdField.add hR.bound hL.bound) (OrdField.mul hR.bound hL.bound)
  refine
    { I := hR.I × hL.I
      dir := prodDirected hR.dir hL.dir
      net := fun p => sub (add (hR.net p.1) (hL.net p.2)) (mul (hR.net p.1) (hL.net p.2))
      mem_net := fun p =>
        J.add_mem (J.add_mem (hR.mem_net p.1) (hL.mem_net p.2))
                  (J.neg_mem (J.mul_left_mem (hR.net p.1) (hL.mem_net p.2)))
      bound := B
      bound_nonneg := by
        have h := OrdField.add_le_add
          (OrdField.add_le_add hR.bound_nonneg hL.bound_nonneg)
          (OrdField.mul_nonneg hR.bound_nonneg hL.bound_nonneg)
        rw [OrdField.add_zero, OrdField.add_zero] at h
        exact h
      norm_le := fun p => by
        unfold sub
        have h1 := norm_add_le (add (hR.net p.1) (hL.net p.2))
                               (neg (mul (hR.net p.1) (hL.net p.2)))
        rw [norm_neg] at h1
        have h2 := OrdField.add_le_add (norm_add_le (hR.net p.1) (hL.net p.2))
                                       (norm_mul_le (hR.net p.1) (hL.net p.2))
        have h3 := OrdField.add_le_add
          (OrdField.add_le_add (hR.norm_le p.1) (hL.norm_le p.2))
          (OrdField.le_trans
            (OrdField.mul_le_mul_of_nonneg_right (hR.norm_le p.1) (norm_nonneg (hL.net p.2)))
            (OrdField.mul_le_mul_of_nonneg_left (hL.norm_le p.2) hR.bound_nonneg))
        exact OrdField.le_trans h1 (OrdField.le_trans h2 h3)
      left_lim := fun a ha ε hε => by
        let M := OrdField.add OrdField.one hR.bound
        have hM_pos : OrdField.lt OrdField.zero M := by
          have h := OrdField.add_lt_add_of_lt_of_le OrdField.zero_lt_one hR.bound_nonneg
          rw [OrdField.add_zero] at h
          exact h
        let δ := OrdField.mul ε (OrdField.inv M)
        have hδ : OrdField.lt OrdField.zero δ := OrdField.mul_pos hε (OrdField.inv_pos hM_pos)
        obtain ⟨β₀, hβ₀⟩ := hL.left_lim a ha δ hδ
        obtain ⟨α₀⟩ := hR.dir.nonempty
        refine ⟨(α₀, β₀), fun p hp => ?_⟩
        -- `w a - a = (f_β a - a) - e_α (f_β a - a)`
        have hid : sub (mul (sub (add (hR.net p.1) (hL.net p.2)) (mul (hR.net p.1) (hL.net p.2))) a) a =
                   sub (sub (mul (hL.net p.2) a) a) (mul (hR.net p.1) (sub (mul (hL.net p.2) a) a)) := by
          unfold sub
          rw [right_distrib, right_distrib, neg_mul, mul_assoc, left_distrib, mul_neg]
          have hneg_add : ∀ x y : A, neg (add x y) = add (neg x) (neg y) := by
            intro x y
            have hh : add (add x y) (neg (add x y)) = add (add x y) (add (neg x) (neg y)) := by
              rw [add_right_neg, add_assoc, ← add_assoc y (neg x) (neg y),
                  add_comm y (neg x), add_assoc, add_right_neg, add_zero, add_right_neg]
            exact add_left_cancel hh
          have hneg_neg : ∀ x : A, neg (neg x) = x := by
            intro x
            have hh : add (neg x) (neg (neg x)) = add (neg x) x := by
              rw [add_right_neg, add_left_neg]
            exact add_left_cancel hh
          rw [hneg_add, hneg_neg]
          rw [add_comm (mul (hR.net p.1) a) (mul (hL.net p.2) a)]
          rw [add_assoc (mul (hL.net p.2) a), add_assoc (mul (hL.net p.2) a),
              add_assoc (mul (hL.net p.2) a)]
          congr 1
          rw [add_comm (neg a), add_comm (mul (hR.net p.1) a)]
        rw [hid]
        have h1 : OrdField.le (norm (sub (sub (mul (hL.net p.2) a) a)
                                         (mul (hR.net p.1) (sub (mul (hL.net p.2) a) a))))
                              (OrdField.mul M (norm (sub (mul (hL.net p.2) a) a))) := by
          unfold sub
          have ha1 := norm_add_le (add (mul (hL.net p.2) a) (neg a))
                                  (neg (mul (hR.net p.1) (add (mul (hL.net p.2) a) (neg a))))
          rw [norm_neg] at ha1
          have ha2 := OrdField.add_le_add (OrdField.le_refl (norm (add (mul (hL.net p.2) a) (neg a))))
                        (OrdField.le_trans (norm_mul_le (hR.net p.1) (add (mul (hL.net p.2) a) (neg a)))
                          (OrdField.mul_le_mul_of_nonneg_right (hR.norm_le p.1)
                            (norm_nonneg (add (mul (hL.net p.2) a) (neg a)))))
          have ha3 : OrdField.add (norm (add (mul (hL.net p.2) a) (neg a)))
                       (OrdField.mul hR.bound (norm (add (mul (hL.net p.2) a) (neg a)))) =
                     OrdField.mul M (norm (add (mul (hL.net p.2) a) (neg a))) := by
            unfold M
            rw [OrdField.mul_comm (OrdField.add OrdField.one hR.bound),
                OrdField.left_distrib, OrdField.mul_one, OrdField.mul_comm hR.bound]
          rw [← ha3]
          exact OrdField.le_trans ha1 ha2
        have h2 : OrdField.lt (norm (sub (mul (hL.net p.2) a) a)) δ := hβ₀ p.2 hp.2
        have h3 : OrdField.lt (OrdField.mul M (norm (sub (mul (hL.net p.2) a) a)))
                              (OrdField.mul M δ) := by
          have hd : OrdField.lt OrdField.zero (OrdField.add δ (OrdField.neg (norm (sub (mul (hL.net p.2) a) a)))) := by
            have := OrdField.add_lt_add_of_lt_of_le h2 (OrdField.le_refl (OrdField.neg (norm (sub (mul (hL.net p.2) a) a))))
            rw [OrdField.add_comm _ (OrdField.neg _), OrdField.add_left_neg] at this
            exact this
          have hmp := OrdField.mul_pos hM_pos hd
          rw [OrdField.left_distrib] at hmp
          have hmn : OrdField.mul M (OrdField.neg (norm (sub (mul (hL.net p.2) a) a))) =
                     OrdField.neg (OrdField.mul M (norm (sub (mul (hL.net p.2) a) a))) := by
            have hh : OrdField.add (OrdField.mul M (norm (sub (mul (hL.net p.2) a) a)))
                                   (OrdField.mul M (OrdField.neg (norm (sub (mul (hL.net p.2) a) a)))) =
                      OrdField.add (OrdField.mul M (norm (sub (mul (hL.net p.2) a) a)))
                                   (OrdField.neg (OrdField.mul M (norm (sub (mul (hL.net p.2) a) a)))) := by
              rw [← OrdField.left_distrib, OrdField.add_comm _ (OrdField.neg _), OrdField.add_left_neg]
              have hm0 : OrdField.mul M OrdField.zero = OrdField.zero := by
                have h0 : OrdField.add (OrdField.mul M OrdField.zero) (OrdField.mul M OrdField.zero) =
                          OrdField.add (OrdField.mul M OrdField.zero) OrdField.zero := by
                  rw [← OrdField.left_distrib, OrdField.add_zero, OrdField.add_zero]
                have h0' := congrArg (OrdField.add (OrdField.neg (OrdField.mul M OrdField.zero))) h0
                rw [← OrdField.add_assoc, ← OrdField.add_assoc, OrdField.add_left_neg,
                    OrdField.zero_add, OrdField.zero_add] at h0'
                exact h0'
              rw [hm0, OrdField.add_comm _ (OrdField.neg _), OrdField.add_left_neg]
            have hh' := congrArg (OrdField.add (OrdField.neg (OrdField.mul M (norm (sub (mul (hL.net p.2) a) a))))) hh
            rw [← OrdField.add_assoc, ← OrdField.add_assoc, OrdField.add_left_neg,
                OrdField.zero_add, OrdField.zero_add] at hh'
            exact hh'
          rw [hmn] at hmp
          have hfin := OrdField.add_lt_add_of_lt_of_le hmp (OrdField.le_refl (OrdField.mul M (norm (sub (mul (hL.net p.2) a) a))))
          rw [OrdField.zero_add, OrdField.add_assoc, OrdField.add_left_neg, OrdField.add_zero] at hfin
          exact hfin
        have hMδ : OrdField.mul M δ = ε := by
          unfold δ
          rw [OrdField.mul_comm ε, ← OrdField.mul_assoc,
              OrdField.mul_inv_cancel M (OrdField.ne_of_gt hM_pos), OrdField.one_mul]
        rw [hMδ] at h3
        exact OrdField.lt_of_le_of_lt h1 h3
      right_lim := fun a ha ε hε => by
        let M := OrdField.add OrdField.one hL.bound
        have hM_pos : OrdField.lt OrdField.zero M := by
          have h := OrdField.add_lt_add_of_lt_of_le OrdField.zero_lt_one hL.bound_nonneg
          rw [OrdField.add_zero] at h
          exact h
        let δ := OrdField.mul ε (OrdField.inv M)
        have hδ : OrdField.lt OrdField.zero δ := OrdField.mul_pos hε (OrdField.inv_pos hM_pos)
        obtain ⟨α₀, hα₀⟩ := hR.right_lim a ha δ hδ
        obtain ⟨β₀⟩ := hL.dir.nonempty
        refine ⟨(α₀, β₀), fun p hp => ?_⟩
        -- `a w - a = (a e_α - a) - (a e_α - a) f_β`
        have hid : sub (mul a (sub (add (hR.net p.1) (hL.net p.2)) (mul (hR.net p.1) (hL.net p.2)))) a =
                   sub (sub (mul a (hR.net p.1)) a) (mul (sub (mul a (hR.net p.1)) a) (hL.net p.2)) := by
          unfold sub
          rw [left_distrib, left_distrib, mul_neg, ← mul_assoc, right_distrib, neg_mul]
          have hneg_add : ∀ x y : A, neg (add x y) = add (neg x) (neg y) := by
            intro x y
            have hh : add (add x y) (neg (add x y)) = add (add x y) (add (neg x) (neg y)) := by
              rw [add_right_neg, add_assoc, ← add_assoc y (neg x) (neg y),
                  add_comm y (neg x), add_assoc, add_right_neg, add_zero, add_right_neg]
            exact add_left_cancel hh
          have hneg_neg : ∀ x : A, neg (neg x) = x := by
            intro x
            have hh : add (neg x) (neg (neg x)) = add (neg x) x := by
              rw [add_right_neg, add_left_neg]
            exact add_left_cancel hh
          rw [hneg_add, hneg_neg]
          rw [add_assoc (mul a (hR.net p.1)), add_assoc (mul a (hR.net p.1)),
              add_assoc (mul a (hR.net p.1))]
          congr 1
          rw [add_comm (neg a), add_comm (mul a (hL.net p.2))]
        rw [hid]
        have h1 : OrdField.le (norm (sub (sub (mul a (hR.net p.1)) a)
                                         (mul (sub (mul a (hR.net p.1)) a) (hL.net p.2))))
                              (OrdField.mul M (norm (sub (mul a (hR.net p.1)) a))) := by
          unfold sub
          have ha1 := norm_add_le (add (mul a (hR.net p.1)) (neg a))
                                  (neg (mul (add (mul a (hR.net p.1)) (neg a)) (hL.net p.2)))
          rw [norm_neg] at ha1
          have ha2 := OrdField.add_le_add (OrdField.le_refl (norm (add (mul a (hR.net p.1)) (neg a))))
                        (OrdField.le_trans (norm_mul_le (add (mul a (hR.net p.1)) (neg a)) (hL.net p.2))
                          (OrdField.mul_le_mul_of_nonneg_left (hL.norm_le p.2)
                            (norm_nonneg (add (mul a (hR.net p.1)) (neg a)))))
          have ha3 : OrdField.add (norm (add (mul a (hR.net p.1)) (neg a)))
                       (OrdField.mul (norm (add (mul a (hR.net p.1)) (neg a))) hL.bound) =
                     OrdField.mul M (norm (add (mul a (hR.net p.1)) (neg a))) := by
            unfold M
            rw [OrdField.mul_comm (OrdField.add OrdField.one hL.bound),
                OrdField.left_distrib, OrdField.mul_one]
          rw [← ha3]
          exact OrdField.le_trans ha1 ha2
        have h2 : OrdField.lt (norm (sub (mul a (hR.net p.1)) a)) δ := hα₀ p.1 hp.1
        have h3 : OrdField.lt (OrdField.mul M (norm (sub (mul a (hR.net p.1)) a)))
                              (OrdField.mul M δ) := by
          have hd : OrdField.lt OrdField.zero (OrdField.add δ (OrdField.neg (norm (sub (mul a (hR.net p.1)) a)))) := by
            have := OrdField.add_lt_add_of_lt_of_le h2 (OrdField.le_refl (OrdField.neg (norm (sub (mul a (hR.net p.1)) a))))
            rw [OrdField.add_comm _ (OrdField.neg _), OrdField.add_left_neg] at this
            exact this
          have hmp := OrdField.mul_pos hM_pos hd
          rw [OrdField.left_distrib] at hmp
          have hmn : OrdField.mul M (OrdField.neg (norm (sub (mul a (hR.net p.1)) a))) =
                     OrdField.neg (OrdField.mul M (norm (sub (mul a (hR.net p.1)) a))) := by
            have hh : OrdField.add (OrdField.mul M (norm (sub (mul a (hR.net p.1)) a)))
                                   (OrdField.mul M (OrdField.neg (norm (sub (mul a (hR.net p.1)) a)))) =
                      OrdField.add (OrdField.mul M (norm (sub (mul a (hR.net p.1)) a)))
                                   (OrdField.neg (OrdField.mul M (norm (sub (mul a (hR.net p.1)) a)))) := by
              rw [← OrdField.left_distrib, OrdField.add_comm _ (OrdField.neg _), OrdField.add_left_neg]
              have hm0 : OrdField.mul M OrdField.zero = OrdField.zero := by
                have h0 : OrdField.add (OrdField.mul M OrdField.zero) (OrdField.mul M OrdField.zero) =
                          OrdField.add (OrdField.mul M OrdField.zero) OrdField.zero := by
                  rw [← OrdField.left_distrib, OrdField.add_zero, OrdField.add_zero]
                have h0' := congrArg (OrdField.add (OrdField.neg (OrdField.mul M OrdField.zero))) h0
                rw [← OrdField.add_assoc, ← OrdField.add_assoc, OrdField.add_left_neg,
                    OrdField.zero_add, OrdField.zero_add] at h0'
                exact h0'
              rw [hm0, OrdField.add_comm _ (OrdField.neg _), OrdField.add_left_neg]
            have hh' := congrArg (OrdField.add (OrdField.neg (OrdField.mul M (norm (sub (mul a (hR.net p.1)) a))))) hh
            rw [← OrdField.add_assoc, ← OrdField.add_assoc, OrdField.add_left_neg,
                OrdField.zero_add, OrdField.zero_add] at hh'
            exact hh'
          rw [hmn] at hmp
          have hfin := OrdField.add_lt_add_of_lt_of_le hmp (OrdField.le_refl (OrdField.mul M (norm (sub (mul a (hR.net p.1)) a))))
          rw [OrdField.zero_add, OrdField.add_assoc, OrdField.add_left_neg, OrdField.add_zero] at hfin
          exact hfin
        have hMδ : OrdField.mul M δ = ε := by
          unfold δ
          rw [OrdField.mul_comm ε, ← OrdField.mul_assoc,
              OrdField.mul_inv_cancel M (OrdField.ne_of_gt hM_pos), OrdField.one_mul]
        rw [hMδ] at h3
        exact OrdField.lt_of_le_of_lt h1 h3 }

/-- **BAI of Intersection of Two Ideals**:
    If `I₁` and `I₂` have BAIs `(e_α)` and `(f_β)`, then `(e_α f_β)` is a BAI for `I₁ ∩ I₂`.
    This also establishes the unitization reduction (`J = A ∩ J#`). -/
def bai_of_intersection (I₁ I₂ : TwoSidedIdeal R A)
    (h1 : HasBAI I₁) (h2 : HasBAI I₂) : HasBAI (interIdeal I₁ I₂) := by
  refine
    { I := h1.I × h2.I
      dir := prodDirected h1.dir h2.dir
      net := fun p => mul (h1.net p.1) (h2.net p.2)
      mem_net := fun p => by
        change I₁.mem (mul (h1.net p.1) (h2.net p.2)) ∧ I₂.mem (mul (h1.net p.1) (h2.net p.2))
        exact ⟨I₁.mul_right_mem (h2.net p.2) (h1.mem_net p.1),
               I₂.mul_left_mem (h1.net p.1) (h2.mem_net p.2)⟩
      bound := OrdField.mul h1.bound h2.bound
      bound_nonneg := OrdField.mul_nonneg h1.bound_nonneg h2.bound_nonneg
      norm_le := fun p =>
        OrdField.le_trans (norm_mul_le (h1.net p.1) (h2.net p.2))
          (OrdField.le_trans
            (OrdField.mul_le_mul_of_nonneg_right (h1.norm_le p.1) (norm_nonneg (h2.net p.2)))
            (OrdField.mul_le_mul_of_nonneg_left (h2.norm_le p.2) h1.bound_nonneg))
      left_lim := fun a ha ε hε => by
        have ha' : I₁.mem a ∧ I₂.mem a := ha
        obtain ⟨hε2, hsum⟩ := OrdField.half_pos hε
        let M := OrdField.add OrdField.one h1.bound
        have hM_pos : OrdField.lt OrdField.zero M := by
          have h := OrdField.add_lt_add_of_lt_of_le OrdField.zero_lt_one h1.bound_nonneg
          rw [OrdField.add_zero] at h
          exact h
        let δ := OrdField.mul (OrdField.mul ε (OrdField.inv OrdField.two)) (OrdField.inv M)
        have hδ : OrdField.lt OrdField.zero δ := OrdField.mul_pos hε2 (OrdField.inv_pos hM_pos)
        obtain ⟨α₀, hα₀⟩ := h1.left_lim a ha'.1 _ hε2
        obtain ⟨β₀, hβ₀⟩ := h2.left_lim a ha'.2 δ hδ
        refine ⟨(α₀, β₀), fun p hp => ?_⟩
        -- `(e f) a - a = e (f a - a) + (e a - a)`
        have hid : sub (mul (mul (h1.net p.1) (h2.net p.2)) a) a =
                   add (mul (h1.net p.1) (sub (mul (h2.net p.2) a) a))
                       (sub (mul (h1.net p.1) a) a) := by
          unfold sub
          rw [mul_assoc, left_distrib, mul_neg, add_assoc,
              ← add_assoc (neg (mul (h1.net p.1) a)) (mul (h1.net p.1) a) (neg a),
              add_left_neg, zero_add]
        rw [hid]
        have ht := norm_add_le (mul (h1.net p.1) (sub (mul (h2.net p.2) a) a))
                               (sub (mul (h1.net p.1) a) a)
        have hb1 : OrdField.le (norm (mul (h1.net p.1) (sub (mul (h2.net p.2) a) a)))
                               (OrdField.mul M (norm (sub (mul (h2.net p.2) a) a))) := by
          have hm := OrdField.le_trans (norm_mul_le (h1.net p.1) (sub (mul (h2.net p.2) a) a))
                       (OrdField.mul_le_mul_of_nonneg_right (h1.norm_le p.1)
                         (norm_nonneg (sub (mul (h2.net p.2) a) a)))
          have hleM : OrdField.le h1.bound M := by
            unfold M
            have := OrdField.add_le_add_left (OrdField.le_of_lt OrdField.zero_lt_one) h1.bound
            rw [OrdField.add_zero, OrdField.add_comm] at this
            exact this
          exact OrdField.le_trans hm (OrdField.mul_le_mul_of_nonneg_right hleM
                  (norm_nonneg (sub (mul (h2.net p.2) a) a)))
        have hlt1 : OrdField.lt (norm (mul (h1.net p.1) (sub (mul (h2.net p.2) a) a)))
                                (OrdField.mul ε (OrdField.inv OrdField.two)) := by
          have h2lt := hβ₀ p.2 hp.2
          have hd : OrdField.lt OrdField.zero
              (OrdField.add δ (OrdField.neg (norm (sub (mul (h2.net p.2) a) a)))) := by
            have := OrdField.add_lt_add_of_lt_of_le h2lt
                      (OrdField.le_refl (OrdField.neg (norm (sub (mul (h2.net p.2) a) a))))
            rw [OrdField.add_comm _ (OrdField.neg _), OrdField.add_left_neg] at this
            exact this
          have hmp := OrdField.mul_pos hM_pos hd
          rw [OrdField.left_distrib] at hmp
          have hmn : OrdField.mul M (OrdField.neg (norm (sub (mul (h2.net p.2) a) a))) =
                     OrdField.neg (OrdField.mul M (norm (sub (mul (h2.net p.2) a) a))) := by
            have hh : OrdField.add (OrdField.mul M (norm (sub (mul (h2.net p.2) a) a)))
                                   (OrdField.mul M (OrdField.neg (norm (sub (mul (h2.net p.2) a) a)))) =
                      OrdField.add (OrdField.mul M (norm (sub (mul (h2.net p.2) a) a)))
                                   (OrdField.neg (OrdField.mul M (norm (sub (mul (h2.net p.2) a) a)))) := by
              rw [← OrdField.left_distrib, OrdField.add_comm _ (OrdField.neg _), OrdField.add_left_neg]
              have hm0 : OrdField.mul M OrdField.zero = OrdField.zero := by
                have h0 : OrdField.add (OrdField.mul M OrdField.zero) (OrdField.mul M OrdField.zero) =
                          OrdField.add (OrdField.mul M OrdField.zero) OrdField.zero := by
                  rw [← OrdField.left_distrib, OrdField.add_zero, OrdField.add_zero]
                have h0' := congrArg (OrdField.add (OrdField.neg (OrdField.mul M OrdField.zero))) h0
                rw [← OrdField.add_assoc, ← OrdField.add_assoc, OrdField.add_left_neg,
                    OrdField.zero_add, OrdField.zero_add] at h0'
                exact h0'
              rw [hm0, OrdField.add_comm _ (OrdField.neg _), OrdField.add_left_neg]
            have hh' := congrArg (OrdField.add (OrdField.neg (OrdField.mul M (norm (sub (mul (h2.net p.2) a) a))))) hh
            rw [← OrdField.add_assoc, ← OrdField.add_assoc, OrdField.add_left_neg,
                OrdField.zero_add, OrdField.zero_add] at hh'
            exact hh'
          rw [hmn] at hmp
          have hfin := OrdField.add_lt_add_of_lt_of_le hmp
                         (OrdField.le_refl (OrdField.mul M (norm (sub (mul (h2.net p.2) a) a))))
          rw [OrdField.zero_add, OrdField.add_assoc, OrdField.add_left_neg, OrdField.add_zero] at hfin
          have hMδ : OrdField.mul M δ = OrdField.mul ε (OrdField.inv OrdField.two) := by
            unfold δ
            rw [OrdField.mul_comm _ (OrdField.inv M), ← OrdField.mul_assoc,
                OrdField.mul_inv_cancel M (OrdField.ne_of_gt hM_pos), OrdField.one_mul]
          rw [hMδ] at hfin
          exact OrdField.lt_of_le_of_lt hb1 hfin
        have hlt2 := hα₀ p.1 hp.1
        have htot := OrdField.add_lt_add_of_lt_of_le hlt1 (OrdField.le_of_lt hlt2)
        rw [hsum] at htot
        exact OrdField.lt_of_le_of_lt ht htot
      right_lim := fun a ha ε hε => by
        have ha' : I₁.mem a ∧ I₂.mem a := ha
        obtain ⟨hε2, hsum⟩ := OrdField.half_pos hε
        let M := OrdField.add OrdField.one h2.bound
        have hM_pos : OrdField.lt OrdField.zero M := by
          have h := OrdField.add_lt_add_of_lt_of_le OrdField.zero_lt_one h2.bound_nonneg
          rw [OrdField.add_zero] at h
          exact h
        let δ := OrdField.mul (OrdField.mul ε (OrdField.inv OrdField.two)) (OrdField.inv M)
        have hδ : OrdField.lt OrdField.zero δ := OrdField.mul_pos hε2 (OrdField.inv_pos hM_pos)
        obtain ⟨α₀, hα₀⟩ := h1.right_lim a ha'.1 δ hδ
        obtain ⟨β₀, hβ₀⟩ := h2.right_lim a ha'.2 _ hε2
        refine ⟨(α₀, β₀), fun p hp => ?_⟩
        -- `a (e f) - a = (a e - a) f + (a f - a)`
        have hid : sub (mul a (mul (h1.net p.1) (h2.net p.2))) a =
                   add (mul (sub (mul a (h1.net p.1)) a) (h2.net p.2))
                       (sub (mul a (h2.net p.2)) a) := by
          unfold sub
          rw [← mul_assoc, right_distrib, neg_mul, add_assoc,
              ← add_assoc (neg (mul a (h2.net p.2))) (mul a (h2.net p.2)) (neg a),
              add_left_neg, zero_add]
        rw [hid]
        have ht := norm_add_le (mul (sub (mul a (h1.net p.1)) a) (h2.net p.2))
                               (sub (mul a (h2.net p.2)) a)
        have hb1 : OrdField.le (norm (mul (sub (mul a (h1.net p.1)) a) (h2.net p.2)))
                               (OrdField.mul M (norm (sub (mul a (h1.net p.1)) a))) := by
          have hm := OrdField.le_trans (norm_mul_le (sub (mul a (h1.net p.1)) a) (h2.net p.2))
                       (OrdField.mul_le_mul_of_nonneg_left (h2.norm_le p.2)
                         (norm_nonneg (sub (mul a (h1.net p.1)) a)))
          rw [OrdField.mul_comm] at hm
          have hleM : OrdField.le h2.bound M := by
            unfold M
            have := OrdField.add_le_add_left (OrdField.le_of_lt OrdField.zero_lt_one) h2.bound
            rw [OrdField.add_zero, OrdField.add_comm] at this
            exact this
          exact OrdField.le_trans hm (OrdField.mul_le_mul_of_nonneg_right hleM
                  (norm_nonneg (sub (mul a (h1.net p.1)) a)))
        have hlt1 : OrdField.lt (norm (mul (sub (mul a (h1.net p.1)) a) (h2.net p.2)))
                                (OrdField.mul ε (OrdField.inv OrdField.two)) := by
          have h1lt := hα₀ p.1 hp.1
          have hd : OrdField.lt OrdField.zero
              (OrdField.add δ (OrdField.neg (norm (sub (mul a (h1.net p.1)) a)))) := by
            have := OrdField.add_lt_add_of_lt_of_le h1lt
                      (OrdField.le_refl (OrdField.neg (norm (sub (mul a (h1.net p.1)) a))))
            rw [OrdField.add_comm _ (OrdField.neg _), OrdField.add_left_neg] at this
            exact this
          have hmp := OrdField.mul_pos hM_pos hd
          rw [OrdField.left_distrib] at hmp
          have hmn : OrdField.mul M (OrdField.neg (norm (sub (mul a (h1.net p.1)) a))) =
                     OrdField.neg (OrdField.mul M (norm (sub (mul a (h1.net p.1)) a))) := by
            have hh : OrdField.add (OrdField.mul M (norm (sub (mul a (h1.net p.1)) a)))
                                   (OrdField.mul M (OrdField.neg (norm (sub (mul a (h1.net p.1)) a)))) =
                      OrdField.add (OrdField.mul M (norm (sub (mul a (h1.net p.1)) a)))
                                   (OrdField.neg (OrdField.mul M (norm (sub (mul a (h1.net p.1)) a)))) := by
              rw [← OrdField.left_distrib, OrdField.add_comm _ (OrdField.neg _), OrdField.add_left_neg]
              have hm0 : OrdField.mul M OrdField.zero = OrdField.zero := by
                have h0 : OrdField.add (OrdField.mul M OrdField.zero) (OrdField.mul M OrdField.zero) =
                          OrdField.add (OrdField.mul M OrdField.zero) OrdField.zero := by
                  rw [← OrdField.left_distrib, OrdField.add_zero, OrdField.add_zero]
                have h0' := congrArg (OrdField.add (OrdField.neg (OrdField.mul M OrdField.zero))) h0
                rw [← OrdField.add_assoc, ← OrdField.add_assoc, OrdField.add_left_neg,
                    OrdField.zero_add, OrdField.zero_add] at h0'
                exact h0'
              rw [hm0, OrdField.add_comm _ (OrdField.neg _), OrdField.add_left_neg]
            have hh' := congrArg (OrdField.add (OrdField.neg (OrdField.mul M (norm (sub (mul a (h1.net p.1)) a))))) hh
            rw [← OrdField.add_assoc, ← OrdField.add_assoc, OrdField.add_left_neg,
                OrdField.zero_add, OrdField.zero_add] at hh'
            exact hh'
          rw [hmn] at hmp
          have hfin := OrdField.add_lt_add_of_lt_of_le hmp
                         (OrdField.le_refl (OrdField.mul M (norm (sub (mul a (h1.net p.1)) a))))
          rw [OrdField.zero_add, OrdField.add_assoc, OrdField.add_left_neg, OrdField.add_zero] at hfin
          have hMδ : OrdField.mul M δ = OrdField.mul ε (OrdField.inv OrdField.two) := by
            unfold δ
            rw [OrdField.mul_comm _ (OrdField.inv M), ← OrdField.mul_assoc,
                OrdField.mul_inv_cancel M (OrdField.ne_of_gt hM_pos), OrdField.one_mul]
          rw [hMδ] at hfin
          exact OrdField.lt_of_le_of_lt hb1 hfin
        have hlt2 := hβ₀ p.2 hp.2
        have htot := OrdField.add_lt_add_of_lt_of_le hlt1 (OrdField.le_of_lt hlt2)
        rw [hsum] at htot
        exact OrdField.lt_of_le_of_lt ht htot }

/-- **BAI of Finite Intersection of Ideals** (by induction on `m ≥ 1`). -/
def finiteInterIdeal : {m : Nat} → (Fin (m + 1) → TwoSidedIdeal R A) → TwoSidedIdeal R A
  | 0, Is => Is ⟨0, Nat.lt_succ_self 0⟩
  | m + 1, Is =>
    interIdeal (finiteInterIdeal (fun k : Fin (m + 1) => Is ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
               (Is ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)

def bai_of_finite_intersection :
    ∀ {m : Nat} (Is : Fin (m + 1) → TwoSidedIdeal R A),
      (∀ k : Fin (m + 1), HasBAI (Is k)) → HasBAI (finiteInterIdeal Is)
  | 0, _, h => h ⟨0, Nat.lt_succ_self 0⟩
  | m + 1, Is, h =>
    bai_of_intersection _ _
      (bai_of_finite_intersection (fun k : Fin (m + 1) => Is ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (fun k => h ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
      (h ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)

/-- **Right bound from left bound**:
    If `(f_β)` is a bounded left approximate identity for `J` (bound `C_L`) and
    `(e_α)` is right multiplier-bounded on `J` (constant `K`), then `‖e_α‖ ≤ K · C_L` for all `α`. -/
theorem right_bound_from_left_bound {I_L I_R : Type} (J : TwoSidedIdeal R A)
    (dL : DirectedSet I_L) (f : I_L → A) (e : I_R → A)
    (hf_mem : ∀ β, J.mem (f β)) (he_mem : ∀ α, J.mem (e α))
    (C_L K : R) (hK : OrdField.le OrdField.zero K)
    (hf_bd : ∀ β, OrdField.le (norm (f β)) C_L)
    (hf_lim : ∀ a : A, J.mem a → NetLim dL (fun β => mul (f β) a) a)
    (he_mb : ∀ a : A, J.mem a → ∀ α, OrdField.le (norm (mul a (e α))) (OrdField.mul K (norm a))) :
    ∀ α : I_R, OrdField.le (norm (e α)) (OrdField.mul K C_L) := by
  intro α
  apply OrdField.le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨β₀, hβ₀⟩ := hf_lim (e α) (he_mem α) ε hε
  obtain ⟨β, hβ, _⟩ := dL.directed β₀ β₀
  have h1 := norm_le_add_norm_sub (e α) (mul (f β) (e α))
  rw [norm_sub_comm (e α) (mul (f β) (e α))] at h1
  have h2 := OrdField.le_trans (he_mb (f β) (hf_mem β) α)
               (OrdField.mul_le_mul_of_nonneg_left (hf_bd β) hK)
  have h3 := OrdField.le_of_lt (hβ₀ β hβ)
  exact OrdField.le_trans h1 (OrdField.add_le_add h2 h3)

/-- **Core Unboundedness-Contradiction Principle (Step 4 of Question 9)**:
    If `(f_β)` is left multiplier-bounded on `J` (constant `K`), `(e_α)` is a right approximate
    identity for `J`, and unboundedness of `(f_β)` implies a uniform bound `‖e_α‖ ≤ R₀` for all `α`,
    then `(f_β)` MUST be norm-bounded (and hence both `(f_β)` and `(e_α)` are norm-bounded). -/
theorem bounded_of_unbounded_implies_right_bound {I_L I_R : Type} (J : TwoSidedIdeal R A)
    (dR : DirectedSet I_R) (f : I_L → A) (e : I_R → A)
    (hf_mem : ∀ β, J.mem (f β)) (he_mem : ∀ α, J.mem (e α))
    (K : R) (hK : OrdField.le OrdField.zero K)
    (hf_mb : ∀ β, ∀ a : A, J.mem a → OrdField.le (norm (mul (f β) a)) (OrdField.mul K (norm a)))
    (he_lim : ∀ a : A, J.mem a → NetLim dR (fun α => mul a (e α)) a)
    (hstep4 : (∀ M : R, ∃ β : I_L, OrdField.lt M (norm (f β))) →
              ∃ R₀ : R, ∀ α : I_R, OrdField.le (norm (e α)) R₀) :
    ∃ C_L : R, OrdField.le OrdField.zero C_L ∧ ∀ β : I_L, OrdField.le (norm (f β)) C_L := by
  by_cases hbd : ∃ C : R, ∀ β : I_L, OrdField.le (norm (f β)) C
  · obtain ⟨C, hC⟩ := hbd
    cases OrdField.le_total OrdField.zero C with
    | inl h0C => exact ⟨C, h0C, hC⟩
    | inr hC0 => exact ⟨OrdField.zero, OrdField.le_refl _, fun β => OrdField.le_trans (hC β) hC0⟩
  · exfalso
    have hunb : ∀ M : R, ∃ β : I_L, OrdField.lt M (norm (f β)) := by
      intro M
      by_cases hex : ∃ β : I_L, OrdField.lt M (norm (f β))
      · exact hex
      · exfalso
        apply hbd
        refine ⟨M, fun β => ?_⟩
        cases OrdField.le_total (norm (f β)) M with
        | inl hle => exact hle
        | inr hge =>
          by_cases heq : norm (f β) = M
          · rw [heq]; exact OrdField.le_refl M
          · exfalso; apply hex; refine ⟨β, ?_⟩
            rw [OrdField.lt_iff_le_not_le]
            exact ⟨hge, fun hle => heq (OrdField.le_antisymm hle hge)⟩
    obtain ⟨R₀, hR₀⟩ := hstep4 hunb
    -- From `‖e_α‖ ≤ R₀` for all `α` and `f_β e_α → f_β`, deduce `‖f_β‖ ≤ K R₀` for all `β`
    have hf_le : ∀ β : I_L, OrdField.le (norm (f β)) (OrdField.mul K R₀) := by
      intro β
      apply OrdField.le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨α₀, hα₀⟩ := he_lim (f β) (hf_mem β) ε hε
      obtain ⟨α, hα, _⟩ := dR.directed α₀ α₀
      have h1 := norm_le_add_norm_sub (f β) (mul (f β) (e α))
      rw [norm_sub_comm (f β) (mul (f β) (e α))] at h1
      have h2 := OrdField.le_trans (hf_mb β (e α) (he_mem α))
                   (OrdField.mul_le_mul_of_nonneg_left (hR₀ α) hK)
      have h3 := OrdField.le_of_lt (hα₀ α hα)
      exact OrdField.le_trans h1 (OrdField.add_le_add h2 h3)
    obtain ⟨β, hβ⟩ := hunb (OrdField.mul K R₀)
    exact ((OrdField.lt_iff_le_not_le _ _).mp hβ).2 (hf_le β)

/-! ## Section 6: Step 3 Derivation Construction and Multiplier-Bounded Approximate Identity -/

/-- Exact algebraic derivation identity (Step 3 of Question 9):
    For a unital normed algebra `A`, surjective homomorphism `q : A → B` with kernel `J`,
    linear section `s : B → A` with `q(s(b)) = b` and `s(1_B) = 1_A`, and projection
    `P(x) = x - s(q(x))` onto `J`, the map `D(a)(b) = -P(a s(b))` satisfies the
    derivation identity `D(ac)(b) = a D(c)(b) + D(a)(q(c) b)` for all `a, c ∈ A, b ∈ B`. -/
theorem projection_derivation_identity
    {B : Type} [NormedAlg R B]
    (q : A → B) (s : B → A)
    (hq_add : ∀ x y, q (add x y) = add (q x) (q y))
    (hq_neg : ∀ x, q (neg x) = neg (q x))
    (hq_mul : ∀ x y, q (mul x y) = mul (q x) (q y))
    (hs_add : ∀ x y, s (add x y) = add (s x) (s y))
    (hqs : ∀ b, q (s b) = b) :
    let P : A → A := fun x => sub x (s (q x))
    let D : A → B → A := fun a b => neg (P (mul a (s b)))
    ∀ a c : A, ∀ b : B,
      D (mul a c) b = add (mul a (D c b)) (D a (mul (q c) b)) := by
  intro P D a c b
  have hP_add : ∀ x y, P (add x y) = add (P x) (P y) := by
    intro x y
    change sub (add x y) (s (q (add x y))) = add (sub x (s (q x))) (sub y (s (q y)))
    unfold sub
    rw [hq_add, hs_add]
    have hneg_add : ∀ u v : A, neg (add u v) = add (neg u) (neg v) := by
      intro u v
      have hh : add (add u v) (neg (add u v)) = add (add u v) (add (neg u) (neg v)) := by
        rw [add_right_neg, add_assoc, ← add_assoc v (neg u) (neg v),
            add_comm v (neg u), add_assoc, add_right_neg, add_zero, add_right_neg]
      exact add_left_cancel hh
    rw [hneg_add, add_assoc, add_assoc, ← add_assoc y (neg (s (q x))) (neg (s (q y))),
        add_comm y (neg (s (q x))), add_assoc]
  have hP_ideal : ∀ x : A, q x = zero → P x = x := by
    intro x hx
    change sub x (s (q x)) = x
    unfold sub
    rw [hx]
    have hs0 : s zero = zero := by
      have hh : add (s zero) (s zero) = add (s zero) zero := by
        rw [← hs_add, add_zero, add_zero]
      exact add_left_cancel hh
    have hneg0 : neg (zero : A) = zero := by
      have hh : add (zero : A) (neg zero) = add zero zero := by
        rw [add_right_neg, add_zero]
      exact add_left_cancel hh
    rw [hs0, hneg0, add_zero]
  have hdiff_ker : q (sub (mul c (s b)) (s (mul (q c) b))) = zero := by
    unfold sub
    rw [hq_add, hq_neg, hq_mul, hqs, hqs, add_right_neg]
  have ha_diff_ker : q (mul a (sub (mul c (s b)) (s (mul (q c) b)))) = zero := by
    rw [hq_mul, hdiff_ker]
    have hz : mul (q a) (zero : B) = zero := by
      have hh : add (mul (q a) (zero : B)) (mul (q a) zero) = add (mul (q a) zero) zero := by
        rw [← left_distrib, add_zero, add_zero]
      exact add_left_cancel hh
    exact hz
  -- `a (c s(b)) = a (c s(b) - s(q(c) b)) + a s(q(c) b)`
  have hsplit : mul (mul a c) (s b) =
      add (mul a (sub (mul c (s b)) (s (mul (q c) b)))) (mul a (s (mul (q c) b))) := by
    unfold sub
    rw [mul_assoc, left_distrib, mul_neg, add_assoc, add_left_neg, add_zero]
  change neg (P (mul (mul a c) (s b))) =
         add (mul a (neg (P (mul c (s b))))) (neg (P (mul a (s (mul (q c) b)))))
  rw [hsplit, hP_add, hP_ideal _ ha_diff_ker]
  have hneg_add : ∀ u v : A, neg (add u v) = add (neg u) (neg v) := by
    intro u v
    have hh : add (add u v) (neg (add u v)) = add (add u v) (add (neg u) (neg v)) := by
      rw [add_right_neg, add_assoc, ← add_assoc v (neg u) (neg v),
          add_comm v (neg u), add_assoc, add_right_neg, add_zero, add_right_neg]
    exact add_left_cancel hh
  rw [hneg_add, mul_neg]
  have hPcb : P (mul c (s b)) = sub (mul c (s b)) (s (mul (q c) b)) := by
    change sub (mul c (s b)) (s (q (mul c (s b)))) = _
    rw [hq_mul, hqs]
  rw [hPcb]

/-- **Multiplier-Bounded Right AI from Bounded Approximate Contractibility (Step 3)**:
    If the derivation `D(a)(b) = -P(a s(b))` is boundedly approximately inner via a net
    `(T_α)` with `‖(a · T_α - T_α · a)(1_B)‖ ≤ M ‖a‖` and `(a · T_α - T_α · a)(1_B) → D(a)(1_B)`,
    then `e_α := -T_α(1_B)` is a multiplier-bounded right approximate identity for `J = ker(q)`. -/
theorem right_mbai_from_derivation
    {B I : Type} [NormedAlg R B]
    (one_A : A) (one_B : B)
    (hmul_one_A : ∀ a : A, mul a one_A = a)
    (q : A → B) (s : B → A)
    (hs_zero : s zero = zero)
    (hs_one : s one_B = one_A)
    (hq_zero_mul : ∀ b : B, mul (zero : B) b = zero)
    (dI : DirectedSet I)
    (T : I → B → A)
    (hT_zero : ∀ α : I, T α zero = zero)
    (M : R)
    (hbd : ∀ α : I, ∀ a : A,
      OrdField.le (norm (sub (mul a (T α one_B)) (T α (mul (q a) one_B))))
                  (OrdField.mul M (norm a)))
    (hlim : ∀ a : A, q a = zero →
      NetLim dI (fun α => sub (mul a (T α one_B)) (T α (mul (q a) one_B)))
                (neg (sub (mul a (s one_B)) (s (q (mul a (s one_B))))))) :
    let e : I → A := fun α => neg (T α one_B)
    (∀ α : I, ∀ a : A, q a = zero → OrdField.le (norm (mul a (e α))) (OrdField.mul M (norm a))) ∧
    (∀ a : A, q a = zero → NetLim dI (fun α => mul a (e α)) a) := by
  intro e
  have hneg0 : neg (zero : A) = zero := by
    have hh : add (zero : A) (neg zero) = add zero zero := by rw [add_right_neg, add_zero]
    exact add_left_cancel hh
  have hsub_zero : ∀ x : A, sub x zero = x := by
    intro x; unfold sub; rw [hneg0, add_zero]
  constructor
  · intro α a ha
    have h := hbd α a
    rw [ha, hq_zero_mul, hT_zero, hsub_zero] at h
    change OrdField.le (norm (mul a (neg (T α one_B)))) (OrdField.mul M (norm a))
    rw [mul_neg, norm_neg]
    exact h
  · intro a ha ε hε
    obtain ⟨α₀, hα₀⟩ := hlim a ha ε hε
    refine ⟨α₀, fun α hα => ?_⟩
    have h := hα₀ α hα
    dsimp only at h
    rw [ha, hq_zero_mul, hT_zero, hsub_zero, hs_one, hmul_one_A, ha, hs_zero, hsub_zero] at h
    -- `h : norm (sub (mul a (T α one_B)) (neg a)) < ε`
    -- Need: `norm (sub (mul a (neg (T α one_B))) a) < ε`
    have heq : sub (mul a (neg (T α one_B))) a = neg (sub (mul a (T α one_B)) (neg a)) := by
      unfold sub
      rw [mul_neg]
      have hneg_add : ∀ u v : A, neg (add u v) = add (neg u) (neg v) := by
        intro u v
        have hh : add (add u v) (neg (add u v)) = add (add u v) (add (neg u) (neg v)) := by
          rw [add_right_neg, add_assoc, ← add_assoc v (neg u) (neg v),
              add_comm v (neg u), add_assoc, add_right_neg, add_zero, add_right_neg]
        exact add_left_cancel hh
      have hneg_neg : ∀ x : A, neg (neg x) = x := by
        intro x
        have hh : add (neg x) (neg (neg x)) = add (neg x) x := by
          rw [add_right_neg, add_left_neg]
        exact add_left_cancel hh
      rw [hneg_add, hneg_neg]
    change OrdField.lt (norm (sub (mul a (neg (T α one_B))) a)) ε
    rw [heq, norm_neg]
    exact h

end NormedAlg

end Form21555Question9

#print axioms Form21555Question9.Mat.matrix_unit_reconstruction
#print axioms Form21555Question9.MatTensor.centralTensor_is_central
#print axioms Form21555Question9.MatTensor.central_implies_centralTensor
#print axioms Form21555Question9.MatTensor.multMap_centralTensor
#print axioms Form21555Question9.MatTensor.innConj_centralTensor
#print axioms Form21555Question9.MatTensor.trace_eval_centralTensor
#print axioms Form21555Question9.HeisenbergWeyl.hwMat_mul_inv
#print axioms Form21555Question9.HeisenbergWeyl.hwInvMat_mul
#print axioms Form21555Question9.HeisenbergWeyl.heisenberg_weyl_average
#print axioms Form21555Question9.HeisenbergWeyl.heisenberg_weyl_average_transpose
#print axioms Form21555Question9.HeisenbergWeyl.heisenberg_weyl_average_centralTensor
#print axioms Form21555Question9.NormedAlg.bai_from_left_and_right
#print axioms Form21555Question9.NormedAlg.bai_of_intersection
#print axioms Form21555Question9.NormedAlg.bai_of_finite_intersection
#print axioms Form21555Question9.NormedAlg.right_bound_from_left_bound
#print axioms Form21555Question9.NormedAlg.bounded_of_unbounded_implies_right_bound
#print axioms Form21555Question9.NormedAlg.projection_derivation_identity
#print axioms Form21555Question9.NormedAlg.right_mbai_from_derivation

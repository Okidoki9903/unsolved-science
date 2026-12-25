/-
  Question 17 (q:radicals) of Kaygorodov, Martín González, and Viruel,
  "Evolution algebras: a survey of results and a list of open problems" (arXiv:2610.22248).

  Complete, characteristic-free (char != 2, and char != 2, 3 for the reductive radical
  among non-perfect algebras) formal resolution of the combinatorial detectability
  classification for finite-dimensional evolution algebras:
    - Single natural basis detectable: zero annihilator, non-trivial absorption radical,
      von Neumann regularity, unitality.
    - Family-of-all-graphs detectable (but not single-basis detectable): splitting off
      the annihilator (plus dimension-2 semiprimeness/primeness contrast).
    - Neither single-basis nor family-of-all-graphs detectable: perfection (regularity),
      semiprimeness, primeness, non-trivial Baer/prime radical, non-trivial solvable
      radical, non-trivial nilpotent radical, and non-trivial reductive radical.

  Standalone pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

namespace EvoQ17

/-! ## Section 1: Abstract Field Interface -/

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
instance [Field K] : Sub K := ⟨fun a b => Field.add a (Field.neg b)⟩

def finv [Field K] (a : K) : K := Field.inv a

section FieldLemmas
variable {K : Type u} [Field K]

theorem add_assoc (a b c : K) : (a + b) + c = a + (b + c) := Field.add_assoc a b c
theorem add_comm (a b : K) : a + b = b + a := Field.add_comm a b
theorem zero_add (a : K) : 0 + a = a := Field.zero_add a
theorem add_zero (a : K) : a + 0 = a := by rw [add_comm, zero_add]
theorem add_left_neg (a : K) : (-a) + a = 0 := Field.add_left_neg a
theorem add_right_neg (a : K) : a + (-a) = 0 := by rw [add_comm, add_left_neg]
theorem sub_eq_add_neg (a b : K) : a - b = a + (-b) := rfl
theorem sub_self (a : K) : a - a = 0 := add_right_neg a

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel (a := c)
  rw [add_comm c a, add_comm c b]
  exact h

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : -(0 : K) = 0 := neg_eq_of_add_eq_zero (zero_add 0)
theorem neg_neg (a : K) : -(-a) = a := neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
      add_right_neg, add_zero, add_right_neg]

theorem eq_of_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by
  apply add_right_cancel (c := -b)
  rw [← sub_eq_add_neg, h, add_right_neg]

theorem sub_eq_zero_iff (a b : K) : a - b = 0 ↔ a = b :=
  ⟨eq_of_sub_eq_zero, fun h => by rw [h, sub_self]⟩

theorem mul_assoc (a b c : K) : (a * b) * c = a * (b * c) := Field.mul_assoc a b c
theorem mul_comm (a b : K) : a * b = b * a := Field.mul_comm a b
theorem one_mul (a : K) : 1 * a = a := Field.one_mul a
theorem mul_one (a : K) : a * 1 = a := by rw [mul_comm, one_mul]
theorem left_distrib (a b c : K) : a * (b + c) = a * b + a * c := Field.left_distrib a b c
theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem one_ne_zero : (1 : K) ≠ 0 := Field.one_ne_zero
theorem mul_inv_cancel {a : K} (h : a ≠ 0) : a * finv a = 1 := Field.mul_inv_cancel a h
theorem inv_mul_cancel {a : K} (h : a ≠ 0) : finv a * a = 1 := by rw [mul_comm, mul_inv_cancel h]

theorem mul_zero (a : K) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← left_distrib, add_zero, add_zero]

theorem zero_mul (a : K) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_one_mul (a : K) : (-1 : K) * a = -a := by
  rw [neg_mul, one_mul]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_eq_zero_iff {a b : K} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 : finv a * (a * b) = finv a * 0 := congrArg (fun x => finv a * x) h
      rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
      exact h1
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul b
    · exact mul_zero a

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero_iff.mp h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem mul_left_cancel {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero_iff.mp h1 with rfl | hbc
  · exact absurd rfl ha
  · exact eq_of_sub_eq_zero hbc

theorem mul_right_cancel {a b c : K} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  apply mul_left_cancel hc
  rw [mul_comm c a, mul_comm c b]
  exact h

theorem sq_eq_sq_iff {a b : K} : a * a = b * b ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    have h1 : (a - b) * (a + b) = 0 := by
      rw [sub_mul, left_distrib, left_distrib, mul_comm b a]
      rw [sub_eq_add_neg, neg_add, ← add_assoc, add_assoc (a * a) (a * b) (-(a * b)),
          add_right_neg, add_zero, ← sub_eq_add_neg, h, sub_self]
    rcases mul_eq_zero_iff.mp h1 with h2 | h2
    · exact Or.inl (eq_of_sub_eq_zero h2)
    · right
      have h3 : -b = a := neg_eq_of_add_eq_zero (by rw [add_comm b a]; exact h2)
      exact h3.symm
  · intro h
    rcases h with rfl | rfl
    · rfl
    · rw [neg_mul_neg]

theorem inv_ne_zero {a : K} (ha : a ≠ 0) : finv a ≠ 0 := by
  intro h
  have h1 := mul_inv_cancel ha
  rw [h, mul_zero] at h1
  exact one_ne_zero h1.symm

def two {K : Type u} [Field K] : K := (1 : K) + 1
def three {K : Type u} [Field K] : K := two + 1

theorem neg_ne_zero_of_ne_zero {a : K} (ha : a ≠ 0) : -a ≠ 0 := by
  intro h
  apply ha
  have h1 := congrArg (fun x => -x) h
  rw [neg_neg, neg_zero] at h1
  exact h1

theorem eq_zero_of_eq_neg {a : K} (h2 : (two : K) ≠ 0) (h : a = -a) : a = 0 := by
  have h1 : two * a = 0 := by
    unfold two
    rw [right_distrib, one_mul]
    conv => lhs; rhs; rw [h]
    exact add_right_neg a
  rcases mul_eq_zero_iff.mp h1 with h2' | ha
  · exact absurd h2' h2
  · exact ha

end FieldLemmas

/-! ## Section 2: Finite Sums, Vectors, Matrices, and Evolution Algebras -/

section FinSum
variable {K : Type u} [Field K]

def sumFinAux : (m : Nat) → (Nat → K) → K
  | 0, _ => 0
  | m + 1, f => sumFinAux m f + f m

def sumFin (n : Nat) (f : Fin n → K) : K :=
  sumFinAux n (fun k => if h : k < n then f ⟨k, h⟩ else 0)

theorem sumFinAux_congr (m : Nat) {f g : Nat → K} (h : ∀ k < m, f k = g k) :
    sumFinAux m f = sumFinAux m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinAux]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem sumFin_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  unfold sumFin
  apply sumFinAux_congr
  intro k hk
  simp only [hk, dite_true, h]

theorem sumFinAux_zero (m : Nat) : sumFinAux m (fun _ => (0 : K)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumFinAux, ih, add_zero]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (0 : K)) = 0 := by
  unfold sumFin
  rw [sumFinAux_congr n (g := fun _ => 0) (fun k hk => by simp [hk])]
  exact sumFinAux_zero n

theorem sumFinAux_add (m : Nat) (f g : Nat → K) :
    sumFinAux m (fun k => f k + g k) = sumFinAux m f + sumFinAux m g := by
  induction m with
  | zero => simp only [sumFinAux, add_zero]
  | succ m ih =>
    simp only [sumFinAux, ih]
    rw [add_assoc, ← add_assoc (sumFinAux m g) (f m) (g m), add_comm (sumFinAux m g) (f m),
        add_assoc (f m) (sumFinAux m g) (g m), ← add_assoc]

theorem sumFin_add {n : Nat} (f g : Fin n → K) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  unfold sumFin
  rw [← sumFinAux_add]
  apply sumFinAux_congr
  intro k hk
  simp [hk]

theorem sumFinAux_mul_left (m : Nat) (c : K) (f : Nat → K) :
    sumFinAux m (fun k => c * f k) = c * sumFinAux m f := by
  induction m with
  | zero => simp only [sumFinAux, mul_zero]
  | succ m ih => simp only [sumFinAux, ih, left_distrib]

theorem sumFin_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  unfold sumFin
  rw [← sumFinAux_mul_left]
  apply sumFinAux_congr
  intro k hk
  simp [hk]

theorem sumFin_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  rw [mul_comm, ← sumFin_mul_left]
  exact sumFin_congr (fun i => mul_comm (f i) c)

theorem sumFinAux_single (m : Nat) (j : Nat) (hj : j < m) (f : Nat → K)
    (h0 : ∀ k < m, k ≠ j → f k = 0) :
    sumFinAux m f = f j := by
  induction m with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    simp only [sumFinAux]
    by_cases hjm : j = m
    · subst hjm
      have hz : sumFinAux j f = 0 := by
        rw [sumFinAux_congr j (g := fun _ => 0)
            (fun k hk => h0 k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk))]
        exact sumFinAux_zero j
      rw [hz, zero_add]
    · have hj' : j < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm
      have hfm : f m = 0 := h0 m (Nat.lt_succ_self m) (fun h => hjm h.symm)
      rw [hfm, add_zero]
      exact ih hj' (fun k hk hkj => h0 k (Nat.lt_succ_of_lt hk) hkj)

theorem sumFin_single {n : Nat} (j : Fin n) (f : Fin n → K)
    (h0 : ∀ i : Fin n, i ≠ j → f i = 0) :
    sumFin n f = f j := by
  unfold sumFin
  rw [sumFinAux_single n j.val j.isLt]
  · simp [j.isLt]
  · intro k hk hkj
    simp only [hk, dite_true]
    exact h0 ⟨k, hk⟩ (fun h => hkj (congrArg Fin.val h))

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → K) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  unfold sumFin
  have hgen : ∀ a (g : Nat → Fin n → K),
      sumFinAux a (fun k => sumFinAux n (fun l => if h : l < n then g k ⟨l, h⟩ else 0)) =
      sumFinAux n (fun l => sumFinAux a (fun k => if h : l < n then g k ⟨l, h⟩ else 0)) := by
    intro a g
    induction a with
    | zero =>
      simp only [sumFinAux]
      symm
      rw [sumFinAux_congr n (g := fun _ => 0) (fun _ _ => rfl)]
      exact sumFinAux_zero n
    | succ a ih =>
      simp only [sumFinAux, ih, ← sumFinAux_add]
  have h1 := hgen m (fun k j => if hk : k < m then f ⟨k, hk⟩ j else 0)
  rw [sumFinAux_congr m (g := fun k => sumFinAux n (fun l => if h : l < n then
        (if hk : k < m then f ⟨k, hk⟩ ⟨l, h⟩ else 0) else 0)) (fun k hk => by simp only [hk, dite_true])]
  rw [h1]
  apply sumFinAux_congr
  intro l hl
  simp only [hl, dite_true]

theorem sumFin_2 (f : Fin 2 → K) :
    sumFin 2 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  simp only [sumFin, sumFinAux, zero_add, dite_true, Nat.zero_lt_succ, Nat.lt_succ_self]

theorem sumFin_4 (f : Fin 4 → K) :
    sumFin 4 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  have h0 : (0 : Nat) < 4 := by omega
  have h1 : (1 : Nat) < 4 := by omega
  have h2 : (2 : Nat) < 4 := by omega
  have h3 : (3 : Nat) < 4 := by omega
  simp only [sumFin, sumFinAux, zero_add, h0, h1, h2, h3, dite_true]

theorem sumFin_5 (f : Fin 5 → K) :
    sumFin 5 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
                 f ⟨3, by omega⟩ + f ⟨4, by omega⟩ := by
  have h0 : (0 : Nat) < 5 := by omega
  have h1 : (1 : Nat) < 5 := by omega
  have h2 : (2 : Nat) < 5 := by omega
  have h3 : (3 : Nat) < 5 := by omega
  have h4 : (4 : Nat) < 5 := by omega
  simp only [sumFin, sumFinAux, zero_add, h0, h1, h2, h3, h4, dite_true]

end FinSum

/-! ## Section 3: Evolution Algebras, Natural Bases, Graphs, Ideals, and Radicals -/

section EvoDefs
variable {K : Type u} [Field K]

def vecZero (n : Nat) : Fin n → K := fun _ => 0
def vecAdd {n : Nat} (x y : Fin n → K) : Fin n → K := fun i => x i + y i
def vecSub {n : Nat} (x y : Fin n → K) : Fin n → K := fun i => x i - y i
def vecSmul {n : Nat} (c : K) (x : Fin n → K) : Fin n → K := fun i => c * x i
def stdBasis {n : Nat} (j : Fin n) : Fin n → K := fun i => if i = j then 1 else 0

def matMul {n : Nat} (A B : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun i j => sumFin n (fun k => A i k * B k j)

def matVec {n : Nat} (A : Fin n → Fin n → K) (x : Fin n → K) : Fin n → K :=
  fun i => sumFin n (fun j => A i j * x j)

def matId (n : Nat) : Fin n → Fin n → K := fun i j => if i = j then 1 else 0
def col {n : Nat} (P : Fin n → Fin n → K) (k : Fin n) : Fin n → K := fun i => P i k

/-- Multiplication in the finite-dimensional evolution algebra with structure matrix `Ω`
    (column `j` of `Ω` gives `e_j² = ∑_i Ω i j • e_i`). -/
def evoMul {n : Nat} (Ω : Fin n → Fin n → K) (x y : Fin n → K) : Fin n → K :=
  fun i => sumFin n (fun j => x j * y j * Ω i j)

theorem evoMul_comm {n : Nat} (Ω : Fin n → Fin n → K) (x y : Fin n → K) :
    evoMul Ω x y = evoMul Ω y x := by
  funext i
  unfold evoMul
  exact sumFin_congr (fun j => by rw [mul_comm (x j) (y j)])

theorem evoMul_zero_left {n : Nat} (Ω : Fin n → Fin n → K) (y : Fin n → K) :
    evoMul Ω (vecZero n) y = vecZero n := by
  funext i
  unfold evoMul vecZero
  rw [sumFin_congr (g := fun _ => 0) (fun j => by rw [zero_mul, zero_mul])]
  exact sumFin_zero n

theorem evoMul_zero_right {n : Nat} (Ω : Fin n → Fin n → K) (x : Fin n → K) :
    evoMul Ω x (vecZero n) = vecZero n := by
  rw [evoMul_comm, evoMul_zero_left]

theorem evoMul_add_left {n : Nat} (Ω : Fin n → Fin n → K) (x y z : Fin n → K) :
    evoMul Ω (vecAdd x y) z = vecAdd (evoMul Ω x z) (evoMul Ω y z) := by
  funext i
  unfold evoMul vecAdd
  rw [← sumFin_add]
  exact sumFin_congr (fun j => by rw [right_distrib, right_distrib])

theorem evoMul_smul_left {n : Nat} (Ω : Fin n → Fin n → K) (c : K) (x y : Fin n → K) :
    evoMul Ω (vecSmul c x) y = vecSmul c (evoMul Ω x y) := by
  funext i
  unfold evoMul vecSmul
  rw [← sumFin_mul_left]
  exact sumFin_congr (fun j => by rw [mul_assoc c (x j) (y j), mul_assoc c (x j * y j) (Ω i j)])

theorem evoMul_stdBasis_right {n : Nat} (Ω : Fin n → Fin n → K) (x : Fin n → K) (j : Fin n) :
    evoMul Ω x (stdBasis j) = fun i => x j * Ω i j := by
  funext i
  unfold evoMul stdBasis
  rw [sumFin_single j]
  · simp only [ite_true, mul_one]
  · intro k hk
    simp only [hk, ite_false, mul_zero, zero_mul]

/-- A natural basis of `(K^n, evoMul Ω)` is given by an invertible matrix `P` (with inverse `Q`)
    whose columns `f_k = col P k` satisfy `f_k * f_l = 0` for all `k ≠ l`. -/
def IsNaturalBasis {n : Nat} (Ω P Q : Fin n → Fin n → K) : Prop :=
  matMul P Q = matId n ∧
  matMul Q P = matId n ∧
  ∀ k l : Fin n, k ≠ l → evoMul Ω (col P k) (col P l) = vecZero n

/-- Structure matrix in the natural basis `(P, Q)`: column `k` is `Q * (f_k²)`. -/
def basisStructMat {n : Nat} (Ω P Q : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun i k => matVec Q (evoMul Ω (col P k) (col P k)) i

/-- Directed graph `Γ(A, B')` associated with the natural basis `(P, Q)`:
    there is an edge `k → i` iff `e'_i` appears with non-zero coefficient in `(e'_k)²`. -/
def graphOf {n : Nat} (Ω P Q : Fin n → Fin n → K) : Fin n → Fin n → Prop :=
  fun k i => basisStructMat Ω P Q i k ≠ 0

/-- Graph isomorphism between two directed graphs on `Fin n`. -/
def GraphIso {n : Nat} (G₁ G₂ : Fin n → Fin n → Prop) : Prop :=
  ∃ σ τ : Fin n → Fin n,
    (∀ i, τ (σ i) = i) ∧ (∀ i, σ (τ i) = i) ∧
    (∀ u v, G₁ u v ↔ G₂ (σ u) (σ v))

theorem graphIso_refl {n : Nat} (G : Fin n → Fin n → Prop) : GraphIso G G :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

theorem graphIso_symm {n : Nat} {G₁ G₂ : Fin n → Fin n → Prop} (h : GraphIso G₁ G₂) :
    GraphIso G₂ G₁ := by
  rcases h with ⟨σ, τ, hτσ, hστ, hiff⟩
  refine ⟨τ, σ, hστ, hτσ, fun u v => ?_⟩
  have h1 := hiff (τ u) (τ v)
  rw [hστ u, hστ v] at h1
  exact h1.symm

theorem graphIso_trans {n : Nat} {G₁ G₂ G₃ : Fin n → Fin n → Prop}
    (h1 : GraphIso G₁ G₂) (h2 : GraphIso G₂ G₃) : GraphIso G₁ G₃ := by
  rcases h1 with ⟨σ₁, τ₁, hτ₁σ₁, hσ₁τ₁, hiff₁⟩
  rcases h2 with ⟨σ₂, τ₂, hτ₂σ₂, hσ₂τ₂, hiff₂⟩
  refine ⟨fun i => σ₂ (σ₁ i), fun i => τ₁ (τ₂ i), ?_, ?_, ?_⟩
  · intro i; dsimp only; rw [hτ₂σ₂, hτ₁σ₁]
  · intro i; dsimp only; rw [hσ₁τ₁, hσ₂τ₂]
  · intro u v; exact (hiff₁ u v).trans (hiff₂ (σ₁ u) (σ₁ v))

/-- `G` lies in the family of all graphs `𝒢(A)` of the evolution algebra `Ω`. -/
def InGraphFamily {n : Nat} (Ω : Fin n → Fin n → K) (G : Fin n → Fin n → Prop) : Prop :=
  ∃ P Q, IsNaturalBasis Ω P Q ∧ GraphIso (graphOf Ω P Q) G

/-- Two evolution algebras have the exact same family of all graphs. -/
def SameGraphFamily {n : Nat} (Ω₁ Ω₂ : Fin n → Fin n → K) : Prop :=
  ∀ G : Fin n → Fin n → Prop, InGraphFamily Ω₁ G ↔ InGraphFamily Ω₂ G

theorem stdBasis_isNaturalBasis {n : Nat} (Ω : Fin n → Fin n → K) :
    IsNaturalBasis Ω (matId n) (matId n) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i j
    unfold matMul matId
    rw [sumFin_single i]
    · simp only [ite_true, one_mul]
    · intro k hk; simp only [Ne.symm hk, ite_false, zero_mul]
  · funext i j
    unfold matMul matId
    rw [sumFin_single i]
    · simp only [ite_true, one_mul]
    · intro k hk; simp only [Ne.symm hk, ite_false, zero_mul]
  · intro k l hkl
    funext i
    unfold evoMul col matId vecZero
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero n
    · intro j
      by_cases hjk : j = k
      · subst hjk
        simp only [ite_true, hkl, ite_false, mul_zero, zero_mul]
      · simp only [hjk, ite_false, zero_mul]

theorem graphOf_stdBasis {n : Nat} (Ω : Fin n → Fin n → K) (k i : Fin n) :
    graphOf Ω (matId n) (matId n) k i ↔ Ω i k ≠ 0 := by
  unfold graphOf basisStructMat matVec evoMul col matId
  have h1 : sumFin n (fun j => (if i = j then (1 : K) else 0) *
      sumFin n (fun m => (if m = k then 1 else 0) * (if m = k then 1 else 0) * Ω j m)) = Ω i k := by
    rw [sumFin_single i]
    · simp only [ite_true, one_mul]
      rw [sumFin_single k]
      · simp only [ite_true, one_mul]
      · intro m hm; simp only [hm, ite_false, zero_mul]
    · intro j hj; simp only [Ne.symm hj, ite_false, zero_mul]
  rw [h1]

/-- Ideals, annihilator, perfection, von Neumann regularity, semiprimeness, primeness, radicals. -/
def IsIdeal {n : Nat} (Ω : Fin n → Fin n → K) (I : (Fin n → K) → Prop) : Prop :=
  I (vecZero n) ∧
  (∀ x y, I x → I y → I (vecAdd x y)) ∧
  (∀ c x, I x → I (vecSmul c x)) ∧
  (∀ x y, I x → I (evoMul Ω x y))

def IsProperIdeal {n : Nat} (Ω : Fin n → Fin n → K) (I : (Fin n → K) → Prop) : Prop :=
  IsIdeal Ω I ∧ ∃ x, ¬ I x

def IsMaximalIdeal {n : Nat} (Ω : Fin n → Fin n → K) (M : (Fin n → K) → Prop) : Prop :=
  IsProperIdeal Ω M ∧
  ∀ I, IsIdeal Ω I → (∀ x, M x → I x) → (∀ x, I x → M x) ∨ (∀ x, I x)

def IsModularIdeal {n : Nat} (Ω : Fin n → Fin n → K) (M : (Fin n → K) → Prop) : Prop :=
  IsIdeal Ω M ∧ ∃ u, ∀ x, M (vecSub x (evoMul Ω x u))

def IsAnnihilator {n : Nat} (Ω : Fin n → Fin n → K) (x : Fin n → K) : Prop :=
  ∀ y, evoMul Ω x y = vecZero n

def HasZeroAnnihilator {n : Nat} (Ω : Fin n → Fin n → K) : Prop :=
  ∀ x, IsAnnihilator Ω x → x = vecZero n

def HasAbsorptionProp {n : Nat} (Ω : Fin n → Fin n → K) (I : (Fin n → K) → Prop) : Prop :=
  IsIdeal Ω I ∧ ∀ x, (∀ y, I (evoMul Ω x y)) → I x

def InAbsorptionRadical {n : Nat} (Ω : Fin n → Fin n → K) (x : Fin n → K) : Prop :=
  ∀ I, HasAbsorptionProp Ω I → I x

def IsPerfect {n : Nat} (Ω : Fin n → Fin n → K) : Prop :=
  ∀ v : Fin n → K, ∃ c : Fin n → K, ∀ i, v i = sumFin n (fun j => c j * Ω i j)

def IsVonNeumannRegular {n : Nat} (Ω : Fin n → Fin n → K) : Prop :=
  ∀ x : Fin n → K, ∃ y : Fin n → K, evoMul Ω (evoMul Ω x y) x = x

def HasUnit {n : Nat} (Ω : Fin n → Fin n → K) : Prop :=
  ∃ u : Fin n → K, ∀ x : Fin n → K, evoMul Ω x u = x

def IsSemiprime {n : Nat} (Ω : Fin n → Fin n → K) : Prop :=
  ∀ I, IsIdeal Ω I → (∀ x y, I x → I y → evoMul Ω x y = vecZero n) →
    (∀ x, I x → x = vecZero n)

def IsPrime {n : Nat} (Ω : Fin n → Fin n → K) : Prop :=
  ∀ I J, IsIdeal Ω I → IsIdeal Ω J → (∀ x y, I x → J y → evoMul Ω x y = vecZero n) →
    (∀ x, I x → x = vecZero n) ∨ (∀ y, J y → y = vecZero n)

def IsPrimeIdeal {n : Nat} (Ω : Fin n → Fin n → K) (P : (Fin n → K) → Prop) : Prop :=
  IsProperIdeal Ω P ∧
  ∀ I J, IsIdeal Ω I → IsIdeal Ω J →
    (∀ x y, I x → J y → P (evoMul Ω x y)) →
    (∀ x, I x → P x) ∨ (∀ y, J y → P y)

def InPrimeRadical {n : Nat} (Ω : Fin n → Fin n → K) (x : Fin n → K) : Prop :=
  ∀ P, IsPrimeIdeal Ω P → P x

def InReductiveRadical {n : Nat} (Ω : Fin n → Fin n → K) (x : Fin n → K) : Prop :=
  ∀ M, IsMaximalIdeal Ω M → M x

def InJacobsonRadical {n : Nat} (Ω : Fin n → Fin n → K) (x : Fin n → K) : Prop :=
  ∀ M, IsMaximalIdeal Ω M → IsModularIdeal Ω M → M x

def IsSolvable2 {n : Nat} (Ω : Fin n → Fin n → K) : Prop :=
  ∀ x₁ x₂ y₁ y₂, evoMul Ω (evoMul Ω x₁ x₂) (evoMul Ω y₁ y₂) = vecZero n

def HasNoNonZeroSolvableIdeal {n : Nat} (Ω : Fin n → Fin n → K) : Prop :=
  ∀ I, IsIdeal Ω I → (∃ x, I x ∧ x ≠ vecZero n) →
    ∃ v, I v ∧ v ≠ vecZero n ∧ evoMul Ω v v = v

end EvoDefs

/-! ## Section 4: Part I — Single-Natural-Basis Detectable Properties -/

section SingleBasisDetectable
variable {K : Type u} [Field K]

theorem matVec_matMul {n : Nat} (A B : Fin n → Fin n → K) (x : Fin n → K) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  funext i
  unfold matVec matMul
  have h1 : (sumFin n fun j => (sumFin n fun k => A i k * B k j) * x j) =
      sumFin n (fun j => sumFin n (fun k => A i k * B k j * x j)) :=
    sumFin_congr (fun j => (sumFin_mul_right (fun k => A i k * B k j) (x j)).symm)
  rw [h1, sumFin_comm]
  exact sumFin_congr (fun k => by
    rw [← sumFin_mul_left]
    exact sumFin_congr (fun j => mul_assoc (A i k) (B k j) (x j)))

theorem matVec_id {n : Nat} (x : Fin n → K) : matVec (matId n) x = x := by
  funext i
  unfold matVec matId
  rw [sumFin_single i]
  · simp only [ite_true, one_mul]
  · intro j hj; simp only [Ne.symm hj, ite_false, zero_mul]

theorem matVec_zero {n : Nat} (A : Fin n → Fin n → K) : matVec A (vecZero n) = vecZero n := by
  funext i
  unfold matVec vecZero
  rw [sumFin_congr (g := fun _ => 0) (fun j => mul_zero (A i j))]
  exact sumFin_zero n

theorem matVec_eq_zero_iff {n : Nat} {P Q : Fin n → Fin n → K}
    (hPQ : matMul P Q = matId n) (x : Fin n → K) :
    matVec Q x = vecZero n ↔ x = vecZero n := by
  constructor
  · intro h
    have h1 := congrArg (matVec P) h
    rw [← matVec_matMul, hPQ, matVec_id, matVec_zero] at h1
    exact h1
  · intro h; rw [h, matVec_zero]

/-- In any natural basis `(P, Q)`, `evoMul Ω (P * a) (P * b) = ∑_k a_k b_k (f_k²)`. -/
theorem evoMul_in_basis {n : Nat} {Ω P Q : Fin n → Fin n → K}
    (hNB : IsNaturalBasis Ω P Q) (a b : Fin n → K) :
    evoMul Ω (matVec P a) (matVec P b) =
    fun i => sumFin n (fun k => a k * b k * evoMul Ω (col P k) (col P k) i) := by
  rcases hNB with ⟨_, _, horth⟩
  funext i
  unfold evoMul matVec
  have h1 : ∀ j, (sumFin n (fun k => P j k * a k)) * (sumFin n (fun l => P j l * b l)) * Ω i j =
      sumFin n (fun k => sumFin n (fun l => a k * b l * (P j k * P j l * Ω i j))) := by
    intro j
    rw [← sumFin_mul_right, ← sumFin_mul_right]
    apply sumFin_congr
    intro k
    rw [mul_assoc (P j k * a k) (sumFin n fun l => P j l * b l) (Ω i j)]
    rw [← sumFin_mul_right (fun l => P j l * b l) (Ω i j)]
    rw [← sumFin_mul_left (P j k * a k)]
    apply sumFin_congr
    intro l
    rw [mul_comm (P j k) (a k), mul_assoc (a k) (P j k), mul_comm (P j l) (b l)]
    rw [mul_assoc (b l) (P j l) (Ω i j), ← mul_assoc (P j k) (b l) (P j l * Ω i j)]
    rw [mul_comm (P j k) (b l), mul_assoc (b l) (P j k) (P j l * Ω i j)]
    rw [← mul_assoc (a k) (b l), ← mul_assoc (P j k) (P j l) (Ω i j)]
  rw [sumFin_congr h1, sumFin_comm]
  apply sumFin_congr
  intro k
  rw [sumFin_comm]
  rw [sumFin_single k]
  · rw [← sumFin_mul_left]
    exact sumFin_congr (fun j => rfl)
  · intro l hlk
    have hz : evoMul Ω (col P k) (col P l) i = 0 := congrFun (horth k l (Ne.symm hlk)) i
    unfold evoMul col at hz
    rw [sumFin_mul_left, hz, mul_zero]

/-- Single-basis characterization of zero annihilator:
    `Ann(A) = 0` iff the graph of ANY natural basis has no sinks. -/
theorem zeroAnnihilator_iff_noSinks {n : Nat} (Ω P Q : Fin n → Fin n → K)
    (hNB : IsNaturalBasis Ω P Q) :
    HasZeroAnnihilator Ω ↔ ∀ k : Fin n, ∃ i : Fin n, graphOf Ω P Q k i := by
  rcases hNB with ⟨hPQ, hQP, horth⟩
  have hNB' : IsNaturalBasis Ω P Q := ⟨hPQ, hQP, horth⟩
  constructor
  · intro hAnn k
    apply Classical.byContradiction
    intro h
    have hz : matVec Q (evoMul Ω (col P k) (col P k)) = vecZero n := by
      funext i
      apply Classical.byContradiction
      intro hne
      exact h ⟨i, hne⟩
    have hfk2 : evoMul Ω (col P k) (col P k) = vecZero n :=
      (matVec_eq_zero_iff hPQ _).mp hz
    have hfkAnn : IsAnnihilator Ω (col P k) := by
      intro y
      have hy : y = matVec P (matVec Q y) := by rw [← matVec_matMul, hPQ, matVec_id]
      have hfk : col P k = matVec P (stdBasis k) := by
        funext i
        unfold col matVec stdBasis
        rw [sumFin_single k]
        · simp only [ite_true, mul_one]
        · intro j hj; simp only [hj, ite_false, mul_zero]
      rw [hy, hfk, evoMul_in_basis hNB']
      funext i
      rw [sumFin_single k]
      · simp only [stdBasis, ite_true, one_mul, hfk2, vecZero, mul_zero]
      · intro j hj; simp only [stdBasis, hj, ite_false, zero_mul]
    have hfk0 : col P k = vecZero n := hAnn (col P k) hfkAnn
    have h1 : (matMul Q P) k k = 0 := by
      unfold matMul
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero n
      · intro j
        have hj0 : P j k = 0 := congrFun hfk0 j
        rw [hj0, mul_zero]
    rw [hQP] at h1
    simp only [matId, ite_true] at h1
    exact one_ne_zero h1
  · intro hNoSink x hAnnX
    have hx : x = matVec P (matVec Q x) := by rw [← matVec_matMul, hPQ, matVec_id]
    let a := matVec Q x
    have ha0 : a = vecZero n := by
      funext k
      have hxk : evoMul Ω x (col P k) = vecZero n := hAnnX (col P k)
      have hfk : col P k = matVec P (stdBasis k) := by
        funext i
        unfold col matVec stdBasis
        rw [sumFin_single k]
        · simp only [ite_true, mul_one]
        · intro j hj; simp only [hj, ite_false, mul_zero]
      rw [hx, hfk, evoMul_in_basis hNB'] at hxk
      have hxk' : vecSmul (a k) (evoMul Ω (col P k) (col P k)) = vecZero n := by
        funext i
        have hi := congrFun hxk i
        rw [sumFin_single k] at hi
        · simp only [stdBasis, ite_true, mul_one] at hi
          exact hi
        · intro j hj; simp only [stdBasis, hj, ite_false, mul_zero, zero_mul]
      rcases hNoSink k with ⟨i, hi⟩
      unfold graphOf basisStructMat at hi
      have hQ : matVec Q (vecSmul (a k) (evoMul Ω (col P k) (col P k))) = vecZero n := by
        rw [hxk', matVec_zero]
      have hQi := congrFun hQ i
      unfold matVec vecSmul vecZero at hQi
      have hpull : sumFin n (fun j => Q i j * (a k * evoMul Ω (col P k) (col P k) j)) =
          a k * sumFin n (fun j => Q i j * evoMul Ω (col P k) (col P k) j) := by
        rw [← sumFin_mul_left]
        exact sumFin_congr (fun j => by rw [← mul_assoc, mul_comm (Q i j) (a k), mul_assoc])
      rw [hpull] at hQi
      rcases mul_eq_zero_iff.mp hQi with hak | hfk0
      · exact hak
      · exact absurd hfk0 hi
    rw [hx]
    change matVec P a = vecZero n
    rw [ha0, matVec_zero]

/-- Single-basis characterization of the absorption radical:
    `rad_abs(A) = 0` iff `Ann(A) = 0` iff the graph of ANY natural basis has no sinks. -/
theorem absorptionRadical_trivial_iff_noSinks {n : Nat} (Ω P Q : Fin n → Fin n → K)
    (hNB : IsNaturalBasis Ω P Q) :
    (∀ x, InAbsorptionRadical Ω x → x = vecZero n) ↔
    ∀ k : Fin n, ∃ i : Fin n, graphOf Ω P Q k i := by
  rw [← zeroAnnihilator_iff_noSinks Ω P Q hNB]
  constructor
  · intro hRad x hAnn
    apply hRad x
    intro I hAbs
    apply hAbs.2
    intro y
    rw [hAnn y]
    exact hAbs.1.1
  · intro hAnn x hIn
    apply hIn (fun v => v = vecZero n)
    refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · intro a b ha hb; rw [ha, hb]; funext i; exact add_zero 0
    · intro c a ha; rw [ha]; funext i; exact mul_zero c
    · intro a b ha; rw [ha, evoMul_zero_left]
    · intro v hv; exact hAnn v hv

/-- Single-basis characterization of von Neumann regularity:
    `A` is von Neumann regular iff the graph of ANY natural basis consists
    exclusively of isolated loops (`k → i ↔ i = k`). -/
theorem vonNeumannRegular_iff_isolatedLoops {n : Nat} (Ω P Q : Fin n → Fin n → K)
    (hNB : IsNaturalBasis Ω P Q) :
    IsVonNeumannRegular Ω ↔ ∀ k i : Fin n, graphOf Ω P Q k i ↔ i = k := by
  rcases hNB with ⟨hPQ, hQP, horth⟩
  have hNB' : IsNaturalBasis Ω P Q := ⟨hPQ, hQP, horth⟩
  constructor
  · intro hVNR k
    rcases hVNR (col P k) with ⟨y, hy⟩
    have hy' : y = matVec P (matVec Q y) := by rw [← matVec_matMul, hPQ, matVec_id]
    have hfk : col P k = matVec P (stdBasis k) := by
      funext i; unfold col matVec stdBasis
      rw [sumFin_single k]; · simp only [ite_true, mul_one]
      · intro j hj; simp only [hj, ite_false, mul_zero]
    let c := matVec Q y k
    have hxy : evoMul Ω (col P k) y = vecSmul c (evoMul Ω (col P k) (col P k)) := by
      conv => lhs; rw [hy', hfk]
      rw [evoMul_in_basis hNB']
      funext i
      rw [sumFin_single k]
      · simp only [stdBasis, ite_true, one_mul, vecSmul, c]
      · intro j hj; simp only [stdBasis, hj, ite_false, zero_mul]
    rw [hxy, evoMul_smul_left] at hy
    let lam := basisStructMat Ω P Q k k
    have hfk2 : evoMul Ω (col P k) (col P k) = matVec P (matVec Q (evoMul Ω (col P k) (col P k))) := by
      rw [← matVec_matMul, hPQ, matVec_id]
    have hfk3 : evoMul Ω (evoMul Ω (col P k) (col P k)) (col P k) =
        vecSmul lam (evoMul Ω (col P k) (col P k)) := by
      conv => lhs; rw [hfk2]; rhs; rw [hfk]
      rw [evoMul_in_basis hNB']
      funext i
      rw [sumFin_single k]
      · simp only [stdBasis, ite_true, mul_one, vecSmul, lam, basisStructMat]
      · intro j hj; simp only [stdBasis, hj, ite_false, mul_zero, zero_mul]
    rw [hfk3] at hy
    have hQ := congrArg (matVec Q) hy
    have hQfk : matVec Q (col P k) = stdBasis k := by
      funext i
      exact congrFun (congrFun hQP i) k
    rw [hQfk] at hQ
    intro i
    have hQi := congrFun hQ i
    unfold matVec vecSmul stdBasis at hQi
    have hpull : sumFin n (fun j => Q i j * (c * (lam * evoMul Ω (col P k) (col P k) j))) =
        (c * lam) * basisStructMat Ω P Q i k := by
      unfold basisStructMat matVec
      rw [← sumFin_mul_left]
      exact sumFin_congr (fun j => by
        rw [← mul_assoc, ← mul_assoc, mul_comm (Q i j) c, mul_assoc c (Q i j) lam,
            mul_comm (Q i j) lam, ← mul_assoc c lam, mul_assoc (c * lam)])
    rw [hpull] at hQi
    have hcl_ne : c * lam ≠ 0 := by
      intro h0
      have hQk := congrFun hQ k
      unfold matVec vecSmul stdBasis at hQk
      have hpullk : sumFin n (fun j => Q k j * (c * (lam * evoMul Ω (col P k) (col P k) j))) =
          (c * lam) * basisStructMat Ω P Q k k := by
        unfold basisStructMat matVec
        rw [← sumFin_mul_left]
        exact sumFin_congr (fun j => by
          rw [← mul_assoc, ← mul_assoc, mul_comm (Q k j) c, mul_assoc c (Q k j) lam,
              mul_comm (Q k j) lam, ← mul_assoc c lam, mul_assoc (c * lam)])
      rw [hpullk, h0, zero_mul] at hQk
      simp only [ite_true] at hQk
      exact one_ne_zero hQk.symm
    unfold graphOf
    constructor
    · intro hne
      apply Classical.byContradiction
      intro hik
      simp only [hik, ite_false] at hQi
      rcases mul_eq_zero_iff.mp hQi with h0 | h0
      · exact hcl_ne h0
      · exact hne h0
    · intro hik
      subst hik
      simp only [ite_true] at hQi
      intro h0
      rw [h0, mul_zero] at hQi
      exact one_ne_zero hQi.symm
  · intro hLoops x
    let a := matVec Q x
    let b' : Fin n → K := fun k =>
      @ite K (a k = 0) (Classical.propDecidable _) 0
        (finv (a k * (basisStructMat Ω P Q k k * basisStructMat Ω P Q k k)))
    refine ⟨matVec P b', ?_⟩
    have hx : x = matVec P a := by rw [← matVec_matMul, hPQ, matVec_id]
    have hfk2_eq : ∀ k, evoMul Ω (col P k) (col P k) =
        vecSmul (basisStructMat Ω P Q k k) (col P k) := by
      intro k
      have h1 : evoMul Ω (col P k) (col P k) = matVec P (matVec Q (evoMul Ω (col P k) (col P k))) := by
        rw [← matVec_matMul, hPQ, matVec_id]
      rw [h1]
      funext i
      unfold matVec vecSmul col
      rw [sumFin_single k]
      · exact mul_comm (P i k) (basisStructMat Ω P Q k k)
      · intro j hj
        have h0 : basisStructMat Ω P Q j k = 0 := by
          apply Classical.byContradiction
          intro hne
          exact hj ((hLoops k j).mp hne)
        change P i j * basisStructMat Ω P Q j k = 0
        rw [h0, mul_zero]
    have hxy : evoMul Ω x (matVec P b') =
        matVec P (fun k => a k * b' k * basisStructMat Ω P Q k k) := by
      conv => lhs; rw [hx]
      rw [evoMul_in_basis hNB']
      funext i
      unfold matVec
      exact sumFin_congr (fun k => by
        rw [hfk2_eq k]
        unfold vecSmul col
        rw [mul_comm (P i k), ← mul_assoc])
    rw [hxy]
    conv => lhs; rhs; rw [hx]
    rw [evoMul_in_basis hNB']
    conv => rhs; rw [hx]
    funext i
    unfold matVec
    apply sumFin_congr
    intro k
    rw [hfk2_eq k]
    unfold vecSmul col
    rw [mul_comm (P i k), ← mul_assoc]
    congr 1
    by_cases hak : a k = 0
    · simp only [b', hak, ite_true, zero_mul, mul_zero]
    · have hlam : basisStructMat Ω P Q k k ≠ 0 := (hLoops k k).mpr rfl
      have hden : a k * (basisStructMat Ω P Q k k * basisStructMat Ω P Q k k) ≠ 0 :=
        mul_ne_zero hak (mul_ne_zero hlam hlam)
      simp only [b', hak, ite_false]
      have hrearr :
          a k * finv (a k * (basisStructMat Ω P Q k k * basisStructMat Ω P Q k k)) *
            basisStructMat Ω P Q k k * a k * basisStructMat Ω P Q k k =
          (a k * (basisStructMat Ω P Q k k * basisStructMat Ω P Q k k)) *
            finv (a k * (basisStructMat Ω P Q k k * basisStructMat Ω P Q k k)) * a k := by
        rw [mul_assoc (a k) (finv _) (basisStructMat Ω P Q k k)]
        rw [mul_comm (finv _) (basisStructMat Ω P Q k k)]
        rw [← mul_assoc (a k) (basisStructMat Ω P Q k k) (finv _)]
        rw [mul_assoc (a k * basisStructMat Ω P Q k k) (finv _) (a k)]
        rw [mul_comm (finv _) (a k)]
        rw [← mul_assoc (a k * basisStructMat Ω P Q k k) (a k) (finv _)]
        rw [mul_assoc (a k * basisStructMat Ω P Q k k * a k) (finv _) (basisStructMat Ω P Q k k)]
        rw [mul_comm (finv _) (basisStructMat Ω P Q k k)]
        rw [← mul_assoc (a k * basisStructMat Ω P Q k k * a k) (basisStructMat Ω P Q k k) (finv _)]
        rw [mul_comm (a k * basisStructMat Ω P Q k k) (a k)]
        rw [mul_assoc (a k) (a k * basisStructMat Ω P Q k k) (basisStructMat Ω P Q k k)]
        rw [mul_assoc (a k) (basisStructMat Ω P Q k k) (basisStructMat Ω P Q k k)]
        rw [mul_comm (a k) (a k * (basisStructMat Ω P Q k k * basisStructMat Ω P Q k k))]
        rw [mul_assoc (a k * (basisStructMat Ω P Q k k * basisStructMat Ω P Q k k)) (a k) (finv _)]
        rw [mul_comm (a k) (finv _)]
        rw [← mul_assoc]
      rw [hrearr, mul_inv_cancel hden, one_mul]

/-- Every von Neumann regular evolution algebra is perfect (so no non-perfect
    evolution algebra is von Neumann regular). -/
theorem vonNeumannRegular_implies_perfect {n : Nat} (Ω : Fin n → Fin n → K)
    (hVNR : IsVonNeumannRegular Ω) : IsPerfect Ω := by
  have hLoops := (vonNeumannRegular_iff_isolatedLoops Ω (matId n) (matId n)
    (stdBasis_isNaturalBasis Ω)).mp hVNR
  intro v
  refine ⟨fun j => v j * finv (Ω j j), fun i => ?_⟩
  rw [sumFin_single i]
  · have hne : Ω i i ≠ 0 := (graphOf_stdBasis Ω i i).mp ((hLoops i i).mpr rfl)
    rw [mul_assoc, inv_mul_cancel hne, mul_one]
  · intro j hj
    have h0 : Ω i j = 0 := by
      apply Classical.byContradiction
      intro hne
      exact hj ((hLoops j i).mp ((graphOf_stdBasis Ω j i).mpr hne)).symm
    rw [h0, mul_zero]

/-- Single-basis characterization of unitality:
    `A` has a unit element iff the graph of ANY natural basis consists of isolated loops. -/
theorem hasUnit_iff_isolatedLoops {n : Nat} (Ω P Q : Fin n → Fin n → K)
    (hNB : IsNaturalBasis Ω P Q) :
    HasUnit Ω ↔ ∀ k i : Fin n, graphOf Ω P Q k i ↔ i = k := by
  rw [← vonNeumannRegular_iff_isolatedLoops Ω P Q hNB]
  constructor
  · rintro ⟨u, hu⟩
    rw [vonNeumannRegular_iff_isolatedLoops Ω P Q hNB]
    rcases hNB with ⟨hPQ, hQP, horth⟩
    have hNB' : IsNaturalBasis Ω P Q := ⟨hPQ, hQP, horth⟩
    let a := matVec Q u
    have hu_eq : u = matVec P a := by rw [← matVec_matMul, hPQ, matVec_id]
    intro k i
    have hfk : col P k = matVec P (stdBasis k) := by
      funext j; unfold col matVec stdBasis
      rw [sumFin_single k]; · simp only [ite_true, mul_one]
      · intro m hm; simp only [hm, ite_false, mul_zero]
    have h1 := hu (col P k)
    rw [hfk, hu_eq, evoMul_in_basis hNB'] at h1
    have h2 : vecSmul (a k) (evoMul Ω (col P k) (col P k)) = col P k := by
      funext j
      have hj := congrFun h1 j
      rw [sumFin_single k] at hj
      · simp only [stdBasis, ite_true, one_mul] at hj
        rw [← hfk] at hj
        exact hj
      · intro m hm; simp only [stdBasis, hm, ite_false, zero_mul]
    have hQ := congrArg (matVec Q) h2
    have hQfk : matVec Q (col P k) = stdBasis k := funext (fun j => congrFun (congrFun hQP j) k)
    rw [hQfk] at hQ
    have hQi := congrFun hQ i
    unfold matVec vecSmul stdBasis at hQi
    have hpull : sumFin n (fun j => Q i j * (a k * evoMul Ω (col P k) (col P k) j)) =
        a k * basisStructMat Ω P Q i k := by
      unfold basisStructMat matVec
      rw [← sumFin_mul_left]
      exact sumFin_congr (fun j => by rw [← mul_assoc, mul_comm (Q i j) (a k), mul_assoc])
    rw [hpull] at hQi
    have hak_ne : a k ≠ 0 := by
      intro h0
      have hQk := congrFun hQ k
      unfold matVec vecSmul stdBasis at hQk
      have hpullk : sumFin n (fun j => Q k j * (a k * evoMul Ω (col P k) (col P k) j)) =
          a k * basisStructMat Ω P Q k k := by
        unfold basisStructMat matVec
        rw [← sumFin_mul_left]
        exact sumFin_congr (fun j => by rw [← mul_assoc, mul_comm (Q k j) (a k), mul_assoc])
      rw [hpullk, h0, zero_mul] at hQk
      simp only [ite_true] at hQk
      exact one_ne_zero hQk.symm
    unfold graphOf
    constructor
    · intro hne
      apply Classical.byContradiction
      intro hik
      simp only [hik, ite_false] at hQi
      rcases mul_eq_zero_iff.mp hQi with h0 | h0
      · exact hak_ne h0
      · exact hne h0
    · intro hik
      subst hik
      simp only [ite_true] at hQi
      intro h0
      rw [h0, mul_zero] at hQi
      exact one_ne_zero hQi.symm
  · intro hVNR
    have hLoops := (vonNeumannRegular_iff_isolatedLoops Ω (matId n) (matId n)
      (stdBasis_isNaturalBasis Ω)).mp hVNR
    refine ⟨fun j => finv (Ω j j), fun x => ?_⟩
    funext i
    unfold evoMul
    rw [sumFin_single i]
    · have hne : Ω i i ≠ 0 := (graphOf_stdBasis Ω i i).mp ((hLoops i i).mpr rfl)
      rw [mul_assoc, inv_mul_cancel hne, mul_one]
    · intro j hj
      have h0 : Ω i j = 0 := by
        apply Classical.byContradiction
        intro hne
        exact hj ((hLoops j i).mp ((graphOf_stdBasis Ω j i).mpr hne)).symm
      rw [h0, mul_zero]

end SingleBasisDetectable

/-! ## Section 5: Part II — The 4D Triple (A₁, A₂, A₃) Separating Perfection,
    Semiprimeness, Primeness, and Prime/Solvable/Nilpotent Radicals -/

section Counterexample4D
variable {K : Type u} [Field K]

def f4_0 : Fin 4 := ⟨0, by omega⟩
def f4_1 : Fin 4 := ⟨1, by omega⟩
def f4_2 : Fin 4 := ⟨2, by omega⟩
def f4_3 : Fin 4 := ⟨3, by omega⟩

theorem fin4_cases (i : Fin 4) : i = f4_0 ∨ i = f4_1 ∨ i = f4_2 ∨ i = f4_3 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))

def K4Loop : Fin 4 → Fin 4 → Prop := fun _ _ => True

/-- Vector `u₁ = (1, 1, 1, 1)` and `w₁ = (1, 1, -1, -1)` for `A₁`. -/
def u1Vec : Fin 4 → K := fun _ => 1
def w1Vec : Fin 4 → K := fun i => if i.val < 2 then 1 else -1

/-- Vector `u₂ = (1, 1, 1, 1)` and `w₂ = (1, -1, 1, -1)` for `A₂`. -/
def u2Vec : Fin 4 → K := fun _ => 1
def w2Vec : Fin 4 → K := fun i => if i.val % 2 = 0 then 1 else -1

/-- Structure matrix of `A₁`: `e₀² = u₁, e₁² = -u₁, e₂² = w₁, e₃² = -w₁`. -/
def Ω_A1 : Fin 4 → Fin 4 → K := fun i j =>
  match j.val with
  | 0 => u1Vec i
  | 1 => -u1Vec i
  | 2 => w1Vec i
  | _ => -w1Vec i

/-- Structure matrix of `A₂`: `e₀² = u₂, e₁² = -u₂, e₂² = w₂, e₃² = -w₂`. -/
def Ω_A2 : Fin 4 → Fin 4 → K := fun i j =>
  match j.val with
  | 0 => u2Vec i
  | 1 => -u2Vec i
  | 2 => w2Vec i
  | _ => -w2Vec i

/-- Structure matrix of `A₃` (perfect, simple): `1` everywhere except `-1` on `(1,1),(2,2),(3,3)`. -/
def Ω_A3 : Fin 4 → Fin 4 → K := fun i j =>
  if i = j ∧ i.val ≠ 0 then -1 else 1

theorem evoMul_A1_formula (x y : Fin 4 → K) (i : Fin 4) :
    evoMul (Ω_A1 (K := K)) x y i =
    (x f4_0 * y f4_0 - x f4_1 * y f4_1) * u1Vec i +
    (x f4_2 * y f4_2 - x f4_3 * y f4_3) * w1Vec i := by
  unfold evoMul
  rw [sumFin_4]
  change x f4_0 * y f4_0 * u1Vec i + x f4_1 * y f4_1 * (-u1Vec i) +
         x f4_2 * y f4_2 * w1Vec i + x f4_3 * y f4_3 * (-w1Vec i) = _
  rw [mul_neg, mul_neg, add_assoc (x f4_0 * y f4_0 * u1Vec i + -(x f4_1 * y f4_1 * u1Vec i)),
      ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_mul, ← sub_mul]

theorem evoMul_A2_formula (x y : Fin 4 → K) (i : Fin 4) :
    evoMul (Ω_A2 (K := K)) x y i =
    (x f4_0 * y f4_0 - x f4_1 * y f4_1) * u2Vec i +
    (x f4_2 * y f4_2 - x f4_3 * y f4_3) * w2Vec i := by
  unfold evoMul
  rw [sumFin_4]
  change x f4_0 * y f4_0 * u2Vec i + x f4_1 * y f4_1 * (-u2Vec i) +
         x f4_2 * y f4_2 * w2Vec i + x f4_3 * y f4_3 * (-w2Vec i) = _
  rw [mul_neg, mul_neg, add_assoc (x f4_0 * y f4_0 * u2Vec i + -(x f4_1 * y f4_1 * u2Vec i)),
      ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_mul, ← sub_mul]

theorem linIndep_u1_w1 (h2 : (two : K) ≠ 0) {α β : K}
    (h : ∀ i : Fin 4, α * u1Vec i + β * w1Vec i = 0) : α = 0 ∧ β = 0 := by
  have h0 : α + β = 0 := by
    have := h f4_0
    change α * 1 + β * 1 = 0 at this
    rw [mul_one, mul_one] at this
    exact this
  have h2' : α + (-β) = 0 := by
    have := h f4_2
    change α * 1 + β * (-1) = 0 at this
    rw [mul_one, mul_neg, mul_one] at this
    exact this
  have hα : two * α = 0 := by
    unfold two
    rw [right_distrib, one_mul]
    have hsum : (α + β) + (α + (-β)) = 0 := by rw [h0, h2', add_zero]
    rw [add_assoc, ← add_assoc β α (-β), add_comm β α, add_assoc α β (-β),
        add_right_neg, add_zero] at hsum
    exact hsum
  rcases mul_eq_zero_iff.mp hα with h2z | hα0
  · exact absurd h2z h2
  · rw [hα0, zero_add] at h0
    exact ⟨hα0, h0⟩

theorem linIndep_u2_w2 (h2 : (two : K) ≠ 0) {α β : K}
    (h : ∀ i : Fin 4, α * u2Vec i + β * w2Vec i = 0) : α = 0 ∧ β = 0 := by
  have h0 : α + β = 0 := by
    have := h f4_0
    change α * 1 + β * 1 = 0 at this
    rw [mul_one, mul_one] at this
    exact this
  have h1 : α + (-β) = 0 := by
    have := h f4_1
    change α * 1 + β * (-1) = 0 at this
    rw [mul_one, mul_neg, mul_one] at this
    exact this
  have hα : two * α = 0 := by
    unfold two
    rw [right_distrib, one_mul]
    have hsum : (α + β) + (α + (-β)) = 0 := by rw [h0, h1, add_zero]
    rw [add_assoc, ← add_assoc β α (-β), add_comm β α, add_assoc α β (-β),
        add_right_neg, add_zero] at hsum
    exact hsum
  rcases mul_eq_zero_iff.mp hα with h2z | hα0
  · exact absurd h2z h2
  · rw [hα0, zero_add] at h0
    exact ⟨hα0, h0⟩

/-- Key 2×4 orthogonality lemma: two linearly independent rows `a, b : Fin 4 → K`
    satisfying `a k * a l = b k * b l` for all `k ≠ l` have no non-zero isotropic column
    and at most 2 non-zero columns. -/
theorem orthog_2x4_no_iso {a b : Fin 4 → K}
    (hIndep : ∀ α β : K, (∀ k, α * a k + β * b k = 0) → α = 0 ∧ β = 0)
    (hOrth : ∀ k l : Fin 4, k ≠ l → a k * a l = b k * b l)
    (k : Fin 4) (hsq : a k * a k = b k * b k) : a k = 0 ∧ b k = 0 := by
  rcases sq_eq_sq_iff.mp hsq with heq | hneg
  · by_cases hak : a k = 0
    · exact ⟨hak, by rw [← heq, hak]⟩
    · exfalso
      have hall : ∀ l : Fin 4, (1 : K) * a l + (-1 : K) * b l = 0 := by
        intro l
        rw [one_mul, neg_one_mul]
        by_cases hkl : k = l
        · subst hkl; rw [heq, add_right_neg]
        · have h1 := hOrth k l hkl
          rw [heq] at h1
          have hbk : b k ≠ 0 := by rw [← heq]; exact hak
          have hal : a l = b l := mul_left_cancel hbk h1
          rw [hal, add_right_neg]
      have h0 := (hIndep 1 (-1) hall).1
      exact one_ne_zero h0
  · by_cases hak : a k = 0
    · have hbk : b k = 0 := by
        have h1 := congrArg (fun x => -x) hneg
        rw [hak, neg_zero, neg_neg] at h1
        exact h1.symm
      exact ⟨hak, hbk⟩
    · exfalso
      have hall : ∀ l : Fin 4, (1 : K) * a l + (1 : K) * b l = 0 := by
        intro l
        rw [one_mul, one_mul]
        by_cases hkl : k = l
        · subst hkl; rw [hneg, add_left_neg]
        · have h1 := hOrth k l hkl
          rw [hneg, neg_mul] at h1
          have hbk : b k ≠ 0 := by
            intro h0; rw [h0, neg_zero] at hneg; exact hak hneg
          have h2 : b k * (-a l) = b k * b l := by rw [mul_neg]; exact h1
          have hal : -a l = b l := mul_left_cancel hbk h2
          rw [← hal, add_right_neg]
      have h0 := (hIndep 1 1 hall).1
      exact one_ne_zero h0

theorem orthog_2x4_at_most_two {a b : Fin 4 → K}
    (hIndep : ∀ α β : K, (∀ k, α * a k + β * b k = 0) → α = 0 ∧ β = 0)
    (hOrth : ∀ k l : Fin 4, k ≠ l → a k * a l = b k * b l)
    {k₁ k₂ k₃ : Fin 4} (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) :
    (a k₁ = 0 ∧ b k₁ = 0) ∨ (a k₂ = 0 ∧ b k₂ = 0) ∨ (a k₃ = 0 ∧ b k₃ = 0) := by
  by_cases ha1 : a k₁ = 0
  · by_cases hb1 : b k₁ = 0
    · exact Or.inl ⟨ha1, hb1⟩
    · have hb2 : b k₂ = 0 := by
        have h := hOrth k₁ k₂ h12
        rw [ha1, zero_mul] at h
        rcases mul_eq_zero_iff.mp h.symm with h0 | h0
        · exact absurd h0 hb1
        · exact h0
      have hb3 : b k₃ = 0 := by
        have h := hOrth k₁ k₃ h13
        rw [ha1, zero_mul] at h
        rcases mul_eq_zero_iff.mp h.symm with h0 | h0
        · exact absurd h0 hb1
        · exact h0
      have ha23 : a k₂ * a k₃ = 0 := by
        rw [hOrth k₂ k₃ h23, hb2, zero_mul]
      rcases mul_eq_zero_iff.mp ha23 with ha2 | ha3
      · exact Or.inr (Or.inl ⟨ha2, hb2⟩)
      · exact Or.inr (Or.inr ⟨ha3, hb3⟩)
  · by_cases hb1 : b k₁ = 0
    · have ha2 : a k₂ = 0 := by
        have h := hOrth k₁ k₂ h12
        rw [hb1, zero_mul] at h
        rcases mul_eq_zero_iff.mp h with h0 | h0
        · exact absurd h0 ha1
        · exact h0
      have ha3 : a k₃ = 0 := by
        have h := hOrth k₁ k₃ h13
        rw [hb1, zero_mul] at h
        rcases mul_eq_zero_iff.mp h with h0 | h0
        · exact absurd h0 ha1
        · exact h0
      have hb23 : b k₂ * b k₃ = 0 := by
        rw [← hOrth k₂ k₃ h23, ha2, zero_mul]
      rcases mul_eq_zero_iff.mp hb23 with hb2 | hb3
      · exact Or.inr (Or.inl ⟨ha2, hb2⟩)
      · exact Or.inr (Or.inr ⟨ha3, hb3⟩)
    · by_cases ha2 : a k₂ = 0
      · have hb2 : b k₂ = 0 := by
          have h := hOrth k₁ k₂ h12
          rw [ha2, mul_zero] at h
          rcases mul_eq_zero_iff.mp h.symm with h0 | h0
          · exact absurd h0 hb1
          · exact h0
        exact Or.inr (Or.inl ⟨ha2, hb2⟩)
      · by_cases ha3 : a k₃ = 0
        · have hb3 : b k₃ = 0 := by
            have h := hOrth k₁ k₃ h13
            rw [ha3, mul_zero] at h
            rcases mul_eq_zero_iff.mp h.symm with h0 | h0
            · exact absurd h0 hb1
            · exact h0
          exact Or.inr (Or.inr ⟨ha3, hb3⟩)
        · -- All of a k₁, b k₁, a k₂, a k₃ are non-zero: derive a k₁² = b k₁²!
          exfalso
          have hprod : (a k₁ * a k₁) * (a k₂ * a k₃) = (b k₁ * b k₁) * (b k₂ * b k₃) := by
            have h1 := hOrth k₁ k₂ h12
            have h2 := hOrth k₁ k₃ h13
            have h12' : (a k₁ * a k₂) * (a k₁ * a k₃) = (b k₁ * b k₂) * (b k₁ * b k₃) := by
              rw [h1, h2]
            have hl : (a k₁ * a k₂) * (a k₁ * a k₃) = (a k₁ * a k₁) * (a k₂ * a k₃) := by
              rw [mul_assoc (a k₁) (a k₂) (a k₁ * a k₃), ← mul_assoc (a k₂) (a k₁) (a k₃),
                  mul_comm (a k₂) (a k₁), mul_assoc (a k₁) (a k₂) (a k₃), ← mul_assoc]
            have hr : (b k₁ * b k₂) * (b k₁ * b k₃) = (b k₁ * b k₁) * (b k₂ * b k₃) := by
              rw [mul_assoc (b k₁) (b k₂) (b k₁ * b k₃), ← mul_assoc (b k₂) (b k₁) (b k₃),
                  mul_comm (b k₂) (b k₁), mul_assoc (b k₁) (b k₂) (b k₃), ← mul_assoc]
            rw [← hl, ← hr]
            exact h12'
          rw [← hOrth k₂ k₃ h23] at hprod
          have hsq : a k₁ * a k₁ = b k₁ * b k₁ :=
            mul_right_cancel (mul_ne_zero ha2 ha3) hprod
          exact ha1 (orthog_2x4_no_iso hIndep hOrth k₁ hsq).1

theorem rows_linIndep_of_matMul_eq_id {n : Nat} {P Q : Fin n → Fin n → K}
    (hPQ : matMul P Q = matId n) (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂) :
    ∀ α β : K, (∀ k : Fin n, α * P r₁ k + β * P r₂ k = 0) → α = 0 ∧ β = 0 := by
  intro α β hall
  have hsum : ∀ j : Fin n, α * (matMul P Q) r₁ j + β * (matMul P Q) r₂ j = 0 := by
    intro j
    unfold matMul
    rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero n
    · intro k
      rw [← mul_assoc, ← mul_assoc, ← right_distrib, hall k, zero_mul]
  have h1 := hsum r₁
  rw [hPQ] at h1
  simp only [matId, ite_true, Ne.symm hne, ite_false, mul_one, mul_zero, add_zero] at h1
  have h2 := hsum r₂
  rw [hPQ] at h2
  simp only [matId, ite_true, hne, ite_false, mul_one, mul_zero, zero_add] at h2
  exact ⟨h1, h2⟩

theorem col_nonzero_of_matMul_eq_id {n : Nat} {P Q : Fin n → Fin n → K}
    (hQP : matMul Q P = matId n) (k : Fin n) : ∃ r : Fin n, P r k ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have h1 : (matMul Q P) k k = 0 := by
    unfold matMul
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero n
    · intro r
      have hr : P r k = 0 := by
        apply Classical.byContradiction
        intro hne; exact h ⟨r, hne⟩
      rw [hr, mul_zero]
  rw [hQP] at h1
  simp only [matId, ite_true] at h1
  exact one_ne_zero h1

/-- Common block-diagonalization lemma for any invertible `4×4` matrix `(P, Q)`
    whose columns are simultaneously orthogonal for `x₀² - x₁²` and `x₂² - x₃²`. -/
theorem block_orthog_4x4 {P Q : Fin 4 → Fin 4 → K}
    (hPQ : matMul P Q = matId 4) (hQP : matMul Q P = matId 4)
    (hO1 : ∀ k l : Fin 4, k ≠ l → P f4_0 k * P f4_0 l = P f4_1 k * P f4_1 l)
    (hO2 : ∀ k l : Fin 4, k ≠ l → P f4_2 k * P f4_2 l = P f4_3 k * P f4_3 l) :
    (∀ k : Fin 4,
      ((P f4_0 k * P f4_0 k ≠ P f4_1 k * P f4_1 k) ∧ P f4_2 k = 0 ∧ P f4_3 k = 0) ∨
      ((P f4_2 k * P f4_2 k ≠ P f4_3 k * P f4_3 k) ∧ P f4_0 k = 0 ∧ P f4_1 k = 0)) ∧
    (∀ i : Fin 4,
      ((Q i f4_0 + Q i f4_1 ≠ 0 ∧ Q i f4_0 - Q i f4_1 ≠ 0) ∧ Q i f4_2 = 0 ∧ Q i f4_3 = 0) ∨
      ((Q i f4_2 + Q i f4_3 ≠ 0 ∧ Q i f4_2 - Q i f4_3 ≠ 0) ∧ Q i f4_0 = 0 ∧ Q i f4_1 = 0)) := by
  have hInd1 := rows_linIndep_of_matMul_eq_id hPQ f4_0 f4_1 (by decide)
  have hInd2 := rows_linIndep_of_matMul_eq_id hPQ f4_2 f4_3 (by decide)
  -- Each column k is either zero in rows {0,1} or zero in rows {2,3}.
  have hpart : ∀ k : Fin 4, (P f4_0 k = 0 ∧ P f4_1 k = 0) ∨ (P f4_2 k = 0 ∧ P f4_3 k = 0) := by
    intro k
    -- Suppose neither block is zero in column k. Then the remaining 3 columns must have
    -- at most 1 non-zero in block 1 and at most 1 non-zero in block 2, so at least one of
    -- those 3 columns is completely zero, contradicting col_nonzero_of_matMul_eq_id!
    apply Classical.byContradiction
    intro hne
    have hnz1 : ¬ (P f4_0 k = 0 ∧ P f4_1 k = 0) := fun h => hne (Or.inl h)
    have hnz2 : ¬ (P f4_2 k = 0 ∧ P f4_3 k = 0) := fun h => hne (Or.inr h)
    -- Pick the 3 other indices a, b, c ≠ k
    have h3 : ∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ k ∧ b ≠ k ∧ c ≠ k := by
      rcases fin4_cases k with rfl | rfl | rfl | rfl
      · exact ⟨f4_1, f4_2, f4_3, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨f4_0, f4_2, f4_3, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨f4_0, f4_1, f4_3, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨f4_0, f4_1, f4_2, by decide, by decide, by decide, by decide, by decide, by decide⟩
    rcases h3 with ⟨a, b, c, hab, hac, hbc, hak, hbk, hck⟩
    have hcol : ∀ x : Fin 4, ¬ (P f4_0 x = 0 ∧ P f4_1 x = 0 ∧ P f4_2 x = 0 ∧ P f4_3 x = 0) := by
      intro x hx
      rcases col_nonzero_of_matMul_eq_id hQP x with ⟨r, hr⟩
      rcases fin4_cases r with rfl | rfl | rfl | rfl
      · exact hr hx.1
      · exact hr hx.2.1
      · exact hr hx.2.2.1
      · exact hr hx.2.2.2
    -- Apply at_most_two to {k, a, b}, {k, a, c}, {k, b, c} for both blocks:
    -- At most 1 of {a, b, c} is non-zero in block 1, and at most 1 of {a, b, c} is non-zero in block 2.
    have hab1 := orthog_2x4_at_most_two hInd1 hO1 (Ne.symm hak) (Ne.symm hbk) hab
    have hac1 := orthog_2x4_at_most_two hInd1 hO1 (Ne.symm hak) (Ne.symm hck) hac
    have hbc1 := orthog_2x4_at_most_two hInd1 hO1 (Ne.symm hbk) (Ne.symm hck) hbc
    have hab2 := orthog_2x4_at_most_two hInd2 hO2 (Ne.symm hak) (Ne.symm hbk) hab
    have hac2 := orthog_2x4_at_most_two hInd2 hO2 (Ne.symm hak) (Ne.symm hck) hac
    have hbc2 := orthog_2x4_at_most_two hInd2 hO2 (Ne.symm hbk) (Ne.symm hck) hbc
    rcases hab1 with hk1 | ha1 | hb1
    · exact hnz1 hk1
    · rcases hbc1 with hk1 | hb1 | hc1
      · exact hnz1 hk1
      · -- a and b are zero in block 1, so both must be non-zero in block 2 -> contradicts hab2!
        rcases hab2 with hk2 | ha2 | hb2
        · exact hnz2 hk2
        · exact hcol a ⟨ha1.1, ha1.2, ha2.1, ha2.2⟩
        · exact hcol b ⟨hb1.1, hb1.2, hb2.1, hb2.2⟩
      · -- a and c are zero in block 1 -> contradicts hac2!
        rcases hac2 with hk2 | ha2 | hc2
        · exact hnz2 hk2
        · exact hcol a ⟨ha1.1, ha1.2, ha2.1, ha2.2⟩
        · exact hcol c ⟨hc1.1, hc1.2, hc2.1, hc2.2⟩
    · rcases hac1 with hk1 | ha1 | hc1
      · exact hnz1 hk1
      · rcases hab2 with hk2 | ha2 | hb2
        · exact hnz2 hk2
        · exact hcol a ⟨ha1.1, ha1.2, ha2.1, ha2.2⟩
        · exact hcol b ⟨hb1.1, hb1.2, hb2.1, hb2.2⟩
      · rcases hbc2 with hk2 | hb2 | hc2
        · exact hnz2 hk2
        · exact hcol b ⟨hb1.1, hb1.2, hb2.1, hb2.2⟩
        · exact hcol c ⟨hc1.1, hc1.2, hc2.1, hc2.2⟩
  have hP : ∀ k : Fin 4,
      ((P f4_0 k * P f4_0 k ≠ P f4_1 k * P f4_1 k) ∧ P f4_2 k = 0 ∧ P f4_3 k = 0) ∨
      ((P f4_2 k * P f4_2 k ≠ P f4_3 k * P f4_3 k) ∧ P f4_0 k = 0 ∧ P f4_1 k = 0) := by
    intro k
    rcases hpart k with ⟨h0, h1⟩ | ⟨h2, h3⟩
    · right
      refine ⟨?_, h0, h1⟩
      intro hsq
      have hz := orthog_2x4_no_iso hInd2 hO2 k hsq
      rcases col_nonzero_of_matMul_eq_id hQP k with ⟨r, hr⟩
      rcases fin4_cases r with rfl | rfl | rfl | rfl
      · exact hr h0
      · exact hr h1
      · exact hr hz.1
      · exact hr hz.2
    · left
      refine ⟨?_, h2, h3⟩
      intro hsq
      have hz := orthog_2x4_no_iso hInd1 hO1 k hsq
      rcases col_nonzero_of_matMul_eq_id hQP k with ⟨r, hr⟩
      rcases fin4_cases r with rfl | rfl | rfl | rfl
      · exact hr hz.1
      · exact hr hz.2
      · exact hr h2
      · exact hr h3
  refine ⟨hP, ?_⟩
  -- Now prove the property for each row i of Q!
  -- First show: if column i of P is in block 1 (P 2 i = P 3 i = 0), then Q i 2 = Q i 3 = 0,
  -- and there exists another column l ≠ i in block 1, from which Q i 0 ± Q i 1 ≠ 0!
  intro i
  rcases hP i with ⟨hsqi, h2i, h3i⟩ | ⟨hsqi, h0i, h1i⟩
  · -- Block 1: prove Q i 2 = 0 ∧ Q i 3 = 0.
    -- There are 2 columns in block 2 (since rows 2, 3 are linearly independent and block-1 cols have 0 there).
    -- In fact, for EVERY k in block 2 (P 0 k = P 1 k = 0), (Q * P) i k = 0 gives Q i 2 * P 2 k + Q i 3 * P 3 k = 0!
    -- Wait: for EVERY k (both block 1 and block 2!), let's check Q i 2 * P 2 k + Q i 3 * P 3 k:
    --   if k is in block 1: P 2 k = P 3 k = 0, so Q i 2 * P 2 k + Q i 3 * P 3 k = 0!
    --   if k is in block 2: k ≠ i (since i is in block 1), and P 0 k = P 1 k = 0,
    --     so 0 = (Q * P) i k = Q i 2 * P 2 k + Q i 3 * P 3 k!
    -- Thus Q i 2 * P 2 k + Q i 3 * P 3 k = 0 for ALL k : Fin 4!
    -- By hInd2, Q i 2 = 0 ∧ Q i 3 = 0!!
    have hQi23 : Q i f4_2 = 0 ∧ Q i f4_3 = 0 := by
      apply hInd2 (Q i f4_2) (Q i f4_3)
      intro k
      rcases hP k with ⟨_, h2k, h3k⟩ | ⟨_, h0k, h1k⟩
      · rw [h2k, h3k, mul_zero, mul_zero, add_zero]
      · have hik : i ≠ k := by
          intro heq; subst heq; rw [h0k, h1k] at hsqi; exact hsqi rfl
        have hqp := congrFun (congrFun hQP i) k
        unfold matMul matId at hqp
        simp only [hik, ite_false] at hqp
        rw [sumFin_4] at hqp
        change Q i f4_0 * P f4_0 k + Q i f4_1 * P f4_1 k +
               Q i f4_2 * P f4_2 k + Q i f4_3 * P f4_3 k = 0 at hqp
        rw [h0k, h1k, mul_zero, mul_zero, add_zero, zero_add] at hqp
        exact hqp
    left
    refine ⟨⟨?_, ?_⟩, hQi23.1, hQi23.2⟩
    · -- Prove Q i 0 + Q i 1 ≠ 0: pick another column l ≠ i in block 1!
      -- Why does such l exist? If all l ≠ i were in block 2, then P 0 l = P 1 l = 0 for all l ≠ i,
      -- so rows 0 and 1 are supported only at column i, contradicting hInd1!
      intro hsum0
      have hQi_nz : Q i f4_0 ≠ 0 ∨ Q i f4_1 ≠ 0 := by
        have hqp := congrFun (congrFun hQP i) i
        unfold matMul matId at hqp
        simp only [ite_true] at hqp
        rw [sumFin_4] at hqp
        change Q i f4_0 * P f4_0 i + Q i f4_1 * P f4_1 i +
               Q i f4_2 * P f4_2 i + Q i f4_3 * P f4_3 i = 1 at hqp
        rw [hQi23.1, hQi23.2, zero_mul, zero_mul, add_zero, add_zero] at hqp
        by_cases h0 : Q i f4_0 = 0
        · right; intro h1; rw [h0, h1, zero_mul, zero_mul, add_zero] at hqp; exact one_ne_zero hqp.symm
        · exact Or.inl h0
      have hQi1_ne : Q i f4_1 ≠ 0 := by
        intro h1
        rw [h1, add_zero] at hsum0
        rcases hQi_nz with h0 | h1'
        · exact h0 hsum0
        · exact h1' h1
      have hQi0_eq : Q i f4_0 = -Q i f4_1 := (neg_eq_of_add_eq_zero (by rw [add_comm]; exact hsum0)).symm
      -- For every l ≠ i in block 1, (Q * P) i l = 0 gives P 0 l = P 1 l, contradicting hP l!
      -- So ALL l ≠ i must be in block 2 (P 0 l = P 1 l = 0)!
      have hall01 : ∀ l : Fin 4, l ≠ i → P f4_0 l = 0 ∧ P f4_1 l = 0 := by
        intro l hli
        rcases hP l with ⟨hsql, _, _⟩ | ⟨_, h0l, h1l⟩
        · exfalso
          have hqp := congrFun (congrFun hQP i) l
          unfold matMul matId at hqp
          simp only [Ne.symm hli, ite_false] at hqp
          rw [sumFin_4] at hqp
          change Q i f4_0 * P f4_0 l + Q i f4_1 * P f4_1 l +
                 Q i f4_2 * P f4_2 l + Q i f4_3 * P f4_3 l = 0 at hqp
          rw [hQi23.1, hQi23.2, zero_mul, zero_mul, add_zero, add_zero, hQi0_eq, neg_mul] at hqp
          have h2 : Q i f4_1 * P f4_0 l = Q i f4_1 * P f4_1 l := by
            have h3 := neg_eq_of_add_eq_zero hqp
            rw [neg_neg] at h3
            exact h3
          have heq : P f4_0 l = P f4_1 l := mul_left_cancel hQi1_ne h2
          rw [heq] at hsql; exact hsql rfl
        · exact ⟨h0l, h1l⟩
      -- Now rows 0 and 1 are supported only at i, so (P 1 i) * row0 + (-P 0 i) * row1 = 0!
      have hdep := hInd1 (P f4_1 i) (-P f4_0 i) (fun l => by
        by_cases hli : l = i
        · subst hli; rw [mul_comm (P f4_1 l) (P f4_0 l), neg_mul, add_right_neg]
        · have ⟨h0l, h1l⟩ := hall01 l hli
          rw [h0l, h1l, mul_zero, mul_zero, add_zero])
      rw [hdep.1] at hsqi
      have h0i' : P f4_0 i = 0 := by
        have h1 := congrArg (fun x => -x) hdep.2
        rw [neg_neg, neg_zero] at h1; exact h1
      rw [h0i'] at hsqi; exact hsqi rfl
    · -- Identically prove Q i 0 - Q i 1 ≠ 0!
      intro hsub0
      have hQi0_eq : Q i f4_0 = Q i f4_1 := eq_of_sub_eq_zero hsub0
      have hQi1_ne : Q i f4_1 ≠ 0 := by
        intro h1
        rw [h1] at hQi0_eq
        have hqp := congrFun (congrFun hQP i) i
        unfold matMul matId at hqp
        simp only [ite_true] at hqp
        rw [sumFin_4] at hqp
        change Q i f4_0 * P f4_0 i + Q i f4_1 * P f4_1 i +
               Q i f4_2 * P f4_2 i + Q i f4_3 * P f4_3 i = 1 at hqp
        rw [hQi0_eq, h1, hQi23.1, hQi23.2, zero_mul, zero_mul, zero_mul, zero_mul,
            add_zero, add_zero, add_zero] at hqp
        exact one_ne_zero hqp.symm
      have hall01 : ∀ l : Fin 4, l ≠ i → P f4_0 l = 0 ∧ P f4_1 l = 0 := by
        intro l hli
        rcases hP l with ⟨hsql, _, _⟩ | ⟨_, h0l, h1l⟩
        · exfalso
          have hqp := congrFun (congrFun hQP i) l
          unfold matMul matId at hqp
          simp only [Ne.symm hli, ite_false] at hqp
          rw [sumFin_4] at hqp
          change Q i f4_0 * P f4_0 l + Q i f4_1 * P f4_1 l +
                 Q i f4_2 * P f4_2 l + Q i f4_3 * P f4_3 l = 0 at hqp
          rw [hQi23.1, hQi23.2, zero_mul, zero_mul, add_zero, add_zero, hQi0_eq, ← left_distrib] at hqp
          rcases mul_eq_zero_iff.mp hqp with h0 | hsum
          · exact hQi1_ne h0
          · have heq : P f4_0 l = -P f4_1 l := (neg_eq_of_add_eq_zero (by rw [add_comm]; exact hsum)).symm
            rw [heq, neg_mul_neg] at hsql; exact hsql rfl
        · exact ⟨h0l, h1l⟩
      have hdep := hInd1 (P f4_1 i) (-P f4_0 i) (fun l => by
        by_cases hli : l = i
        · subst hli; rw [mul_comm (P f4_1 l) (P f4_0 l), neg_mul, add_right_neg]
        · have ⟨h0l, h1l⟩ := hall01 l hli
          rw [h0l, h1l, mul_zero, mul_zero, add_zero])
      rw [hdep.1] at hsqi
      have h0i' : P f4_0 i = 0 := by
        have h1 := congrArg (fun x => -x) hdep.2
        rw [neg_neg, neg_zero] at h1; exact h1
      rw [h0i'] at hsqi; exact hsqi rfl
  · -- Block 2: completely symmetric!
    have hQi01 : Q i f4_0 = 0 ∧ Q i f4_1 = 0 := by
      apply hInd1 (Q i f4_0) (Q i f4_1)
      intro k
      rcases hP k with ⟨_, h2k, h3k⟩ | ⟨_, h0k, h1k⟩
      · have hik : i ≠ k := by
          intro heq; subst heq; rw [h2k, h3k] at hsqi; exact hsqi rfl
        have hqp := congrFun (congrFun hQP i) k
        unfold matMul matId at hqp
        simp only [hik, ite_false] at hqp
        rw [sumFin_4] at hqp
        change Q i f4_0 * P f4_0 k + Q i f4_1 * P f4_1 k +
               Q i f4_2 * P f4_2 k + Q i f4_3 * P f4_3 k = 0 at hqp
        rw [h2k, h3k, mul_zero, mul_zero, add_zero, add_zero] at hqp
        exact hqp
      · rw [h0k, h1k, mul_zero, mul_zero, add_zero]
    right
    refine ⟨⟨?_, ?_⟩, hQi01.1, hQi01.2⟩
    · intro hsum0
      have hQi3_ne : Q i f4_3 ≠ 0 := by
        intro h3
        rw [h3, add_zero] at hsum0
        have hqp := congrFun (congrFun hQP i) i
        unfold matMul matId at hqp
        simp only [ite_true] at hqp
        rw [sumFin_4] at hqp
        change Q i f4_0 * P f4_0 i + Q i f4_1 * P f4_1 i +
               Q i f4_2 * P f4_2 i + Q i f4_3 * P f4_3 i = 1 at hqp
        rw [hQi01.1, hQi01.2, hsum0, h3, zero_mul, zero_mul, zero_mul, zero_mul,
            add_zero, add_zero, add_zero] at hqp
        exact one_ne_zero hqp.symm
      have hQi2_eq : Q i f4_2 = -Q i f4_3 := (neg_eq_of_add_eq_zero (by rw [add_comm]; exact hsum0)).symm
      have hall23 : ∀ l : Fin 4, l ≠ i → P f4_2 l = 0 ∧ P f4_3 l = 0 := by
        intro l hli
        rcases hP l with ⟨_, h2l, h3l⟩ | ⟨hsql, _, _⟩
        · exact ⟨h2l, h3l⟩
        · exfalso
          have hqp := congrFun (congrFun hQP i) l
          unfold matMul matId at hqp
          simp only [Ne.symm hli, ite_false] at hqp
          rw [sumFin_4] at hqp
          change Q i f4_0 * P f4_0 l + Q i f4_1 * P f4_1 l +
                 Q i f4_2 * P f4_2 l + Q i f4_3 * P f4_3 l = 0 at hqp
          rw [hQi01.1, hQi01.2, zero_mul, zero_mul, add_zero, zero_add, hQi2_eq, neg_mul] at hqp
          have h2 : Q i f4_3 * P f4_2 l = Q i f4_3 * P f4_3 l := by
            have h3 := neg_eq_of_add_eq_zero hqp
            rw [neg_neg] at h3; exact h3
          have heq : P f4_2 l = P f4_3 l := mul_left_cancel hQi3_ne h2
          rw [heq] at hsql; exact hsql rfl
      have hdep := hInd2 (P f4_3 i) (-P f4_2 i) (fun l => by
        by_cases hli : l = i
        · subst hli; rw [mul_comm (P f4_3 l) (P f4_2 l), neg_mul, add_right_neg]
        · have ⟨h2l, h3l⟩ := hall23 l hli
          rw [h2l, h3l, mul_zero, mul_zero, add_zero])
      rw [hdep.1] at hsqi
      have h2i' : P f4_2 i = 0 := by
        have h1 := congrArg (fun x => -x) hdep.2
        rw [neg_neg, neg_zero] at h1; exact h1
      rw [h2i'] at hsqi; exact hsqi rfl
    · intro hsub0
      have hQi2_eq : Q i f4_2 = Q i f4_3 := eq_of_sub_eq_zero hsub0
      have hQi3_ne : Q i f4_3 ≠ 0 := by
        intro h3
        rw [h3] at hQi2_eq
        have hqp := congrFun (congrFun hQP i) i
        unfold matMul matId at hqp
        simp only [ite_true] at hqp
        rw [sumFin_4] at hqp
        change Q i f4_0 * P f4_0 i + Q i f4_1 * P f4_1 i +
               Q i f4_2 * P f4_2 i + Q i f4_3 * P f4_3 i = 1 at hqp
        rw [hQi01.1, hQi01.2, hQi2_eq, h3, zero_mul, zero_mul, zero_mul, zero_mul,
            add_zero, add_zero, add_zero] at hqp
        exact one_ne_zero hqp.symm
      have hall23 : ∀ l : Fin 4, l ≠ i → P f4_2 l = 0 ∧ P f4_3 l = 0 := by
        intro l hli
        rcases hP l with ⟨_, h2l, h3l⟩ | ⟨hsql, _, _⟩
        · exact ⟨h2l, h3l⟩
        · exfalso
          have hqp := congrFun (congrFun hQP i) l
          unfold matMul matId at hqp
          simp only [Ne.symm hli, ite_false] at hqp
          rw [sumFin_4] at hqp
          change Q i f4_0 * P f4_0 l + Q i f4_1 * P f4_1 l +
                 Q i f4_2 * P f4_2 l + Q i f4_3 * P f4_3 l = 0 at hqp
          rw [hQi01.1, hQi01.2, zero_mul, zero_mul, add_zero, zero_add, hQi2_eq, ← left_distrib] at hqp
          rcases mul_eq_zero_iff.mp hqp with h0 | hsum
          · exact hQi3_ne h0
          · have heq : P f4_2 l = -P f4_3 l := (neg_eq_of_add_eq_zero (by rw [add_comm]; exact hsum)).symm
            rw [heq, neg_mul_neg] at hsql; exact hsql rfl
      have hdep := hInd2 (P f4_3 i) (-P f4_2 i) (fun l => by
        by_cases hli : l = i
        · subst hli; rw [mul_comm (P f4_3 l) (P f4_2 l), neg_mul, add_right_neg]
        · have ⟨h2l, h3l⟩ := hall23 l hli
          rw [h2l, h3l, mul_zero, mul_zero, add_zero])
      rw [hdep.1] at hsqi
      have h2i' : P f4_2 i = 0 := by
        have h1 := congrArg (fun x => -x) hdep.2
        rw [neg_neg, neg_zero] at h1; exact h1
      rw [h2i'] at hsqi; exact hsqi rfl

/-- Every natural basis of `A₁` has associated graph `K₄°`. -/
theorem graphOf_A1_all_edges (h2 : (two : K) ≠ 0) {P Q : Fin 4 → Fin 4 → K}
    (hNB : IsNaturalBasis (Ω_A1 (K := K)) P Q) (k i : Fin 4) :
    graphOf (Ω_A1 (K := K)) P Q k i := by
  rcases hNB with ⟨hPQ, hQP, horth⟩
  have hO : ∀ a b : Fin 4, a ≠ b →
      P f4_0 a * P f4_0 b = P f4_1 a * P f4_1 b ∧
      P f4_2 a * P f4_2 b = P f4_3 a * P f4_3 b := by
    intro a b hab
    have h0 := horth a b hab
    have hl := linIndep_u1_w1 h2 (fun r => by
      have hr := congrFun h0 r
      rw [evoMul_A1_formula] at hr
      exact hr)
    exact ⟨eq_of_sub_eq_zero hl.1, eq_of_sub_eq_zero hl.2⟩
  have ⟨hP, hQ⟩ := block_orthog_4x4 hPQ hQP (fun a b h => (hO a b h).1) (fun a b h => (hO a b h).2)
  unfold graphOf basisStructMat matVec
  rw [sumFin_4]
  have hfk2 : ∀ r, evoMul (Ω_A1 (K := K)) (col P k) (col P k) r =
      (P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k) * u1Vec r +
      (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) * w1Vec r :=
    fun r => evoMul_A1_formula (col P k) (col P k) r
  change Q i f4_0 * evoMul Ω_A1 (col P k) (col P k) f4_0 +
         Q i f4_1 * evoMul Ω_A1 (col P k) (col P k) f4_1 +
         Q i f4_2 * evoMul Ω_A1 (col P k) (col P k) f4_2 +
         Q i f4_3 * evoMul Ω_A1 (col P k) (col P k) f4_3 ≠ 0
  rw [hfk2 f4_0, hfk2 f4_1, hfk2 f4_2, hfk2 f4_3]
  rcases hP k with ⟨hsqk, h2k, h3k⟩ | ⟨hsqk, h0k, h1k⟩
  · have hd : P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k ≠ 0 := fun h => hsqk (eq_of_sub_eq_zero h)
    have hz : ∀ r, (P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k) * u1Vec r +
                   (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) * w1Vec r =
                   (P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k) := by
      intro r; rw [h2k, h3k, zero_mul, sub_self, zero_mul, add_zero]; exact mul_one _
    rw [hz f4_0, hz f4_1, hz f4_2, hz f4_3]
    rcases hQ i with ⟨⟨hsum, _⟩, hQi2, hQi3⟩ | ⟨⟨hsum, _⟩, hQi0, hQi1⟩
    · rw [hQi2, hQi3, zero_mul, add_zero, add_zero, ← right_distrib]
      exact mul_ne_zero hsum hd
    · rw [hQi0, hQi1, zero_mul, add_zero, zero_add, ← right_distrib]
      exact mul_ne_zero hsum hd
  · have hd : P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k ≠ 0 := fun h => hsqk (eq_of_sub_eq_zero h)
    have hz0 : (P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k) * u1Vec f4_0 +
               (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) * w1Vec f4_0 =
               (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) := by
      rw [h0k, h1k, zero_mul, sub_self, zero_mul, zero_add]; exact mul_one _
    have hz1 : (P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k) * u1Vec f4_1 +
               (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) * w1Vec f4_1 =
               (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) := by
      rw [h0k, h1k, zero_mul, sub_self, zero_mul, zero_add]; exact mul_one _
    have hz2 : (P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k) * u1Vec f4_2 +
               (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) * w1Vec f4_2 =
               -(P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) := by
      rw [h0k, h1k, zero_mul, sub_self, zero_mul, zero_add]
      change _ * (-1) = _; rw [mul_neg, mul_one]
    have hz3 : (P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k) * u1Vec f4_3 +
               (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) * w1Vec f4_3 =
               -(P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) := by
      rw [h0k, h1k, zero_mul, sub_self, zero_mul, zero_add]
      change _ * (-1) = _; rw [mul_neg, mul_one]
    rw [hz0, hz1, hz2, hz3]
    rcases hQ i with ⟨⟨hsum, _⟩, hQi2, hQi3⟩ | ⟨⟨hsum, _⟩, hQi0, hQi1⟩
    · rw [hQi2, hQi3, zero_mul, add_zero, add_zero, ← right_distrib]
      exact mul_ne_zero hsum hd
    · rw [hQi0, hQi1, zero_mul, add_zero, zero_add, mul_neg, mul_neg,
          ← neg_add, ← right_distrib]
      exact neg_ne_zero_of_ne_zero (mul_ne_zero hsum hd)

/-- Every natural basis of `A₂` has associated graph `K₄°`. -/
theorem graphOf_A2_all_edges (h2 : (two : K) ≠ 0) {P Q : Fin 4 → Fin 4 → K}
    (hNB : IsNaturalBasis (Ω_A2 (K := K)) P Q) (k i : Fin 4) :
    graphOf (Ω_A2 (K := K)) P Q k i := by
  rcases hNB with ⟨hPQ, hQP, horth⟩
  have hO : ∀ a b : Fin 4, a ≠ b →
      P f4_0 a * P f4_0 b = P f4_1 a * P f4_1 b ∧
      P f4_2 a * P f4_2 b = P f4_3 a * P f4_3 b := by
    intro a b hab
    have h0 := horth a b hab
    have hl := linIndep_u2_w2 h2 (fun r => by
      have hr := congrFun h0 r
      rw [evoMul_A2_formula] at hr
      exact hr)
    exact ⟨eq_of_sub_eq_zero hl.1, eq_of_sub_eq_zero hl.2⟩
  have ⟨hP, hQ⟩ := block_orthog_4x4 hPQ hQP (fun a b h => (hO a b h).1) (fun a b h => (hO a b h).2)
  unfold graphOf basisStructMat matVec
  rw [sumFin_4]
  have hfk2 : ∀ r, evoMul (Ω_A2 (K := K)) (col P k) (col P k) r =
      (P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k) * u2Vec r +
      (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) * w2Vec r :=
    fun r => evoMul_A2_formula (col P k) (col P k) r
  change Q i f4_0 * evoMul Ω_A2 (col P k) (col P k) f4_0 +
         Q i f4_1 * evoMul Ω_A2 (col P k) (col P k) f4_1 +
         Q i f4_2 * evoMul Ω_A2 (col P k) (col P k) f4_2 +
         Q i f4_3 * evoMul Ω_A2 (col P k) (col P k) f4_3 ≠ 0
  rw [hfk2 f4_0, hfk2 f4_1, hfk2 f4_2, hfk2 f4_3]
  rcases hP k with ⟨hsqk, h2k, h3k⟩ | ⟨hsqk, h0k, h1k⟩
  · have hd : P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k ≠ 0 := fun h => hsqk (eq_of_sub_eq_zero h)
    have hz : ∀ r, (P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k) * u2Vec r +
                   (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) * w2Vec r =
                   (P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k) := by
      intro r; rw [h2k, h3k, zero_mul, sub_self, zero_mul, add_zero]; exact mul_one _
    rw [hz f4_0, hz f4_1, hz f4_2, hz f4_3]
    rcases hQ i with ⟨⟨hsum, _⟩, hQi2, hQi3⟩ | ⟨⟨hsum, _⟩, hQi0, hQi1⟩
    · rw [hQi2, hQi3, zero_mul, add_zero, add_zero, ← right_distrib]
      exact mul_ne_zero hsum hd
    · rw [hQi0, hQi1, zero_mul, add_zero, zero_add, ← right_distrib]
      exact mul_ne_zero hsum hd
  · have hd : P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k ≠ 0 := fun h => hsqk (eq_of_sub_eq_zero h)
    have hz0 : (P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k) * u2Vec f4_0 +
               (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) * w2Vec f4_0 =
               (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) := by
      rw [h0k, h1k, zero_mul, sub_self, zero_mul, zero_add]; exact mul_one _
    have hz1 : (P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k) * u2Vec f4_1 +
               (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) * w2Vec f4_1 =
               -(P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) := by
      rw [h0k, h1k, zero_mul, sub_self, zero_mul, zero_add]
      change _ * (-1) = _; rw [mul_neg, mul_one]
    have hz2 : (P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k) * u2Vec f4_2 +
               (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) * w2Vec f4_2 =
               (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) := by
      rw [h0k, h1k, zero_mul, sub_self, zero_mul, zero_add]; exact mul_one _
    have hz3 : (P f4_0 k * P f4_0 k - P f4_1 k * P f4_1 k) * u2Vec f4_3 +
               (P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) * w2Vec f4_3 =
               -(P f4_2 k * P f4_2 k - P f4_3 k * P f4_3 k) := by
      rw [h0k, h1k, zero_mul, sub_self, zero_mul, zero_add]
      change _ * (-1) = _; rw [mul_neg, mul_one]
    rw [hz0, hz1, hz2, hz3]
    rcases hQ i with ⟨⟨_, hsub⟩, hQi2, hQi3⟩ | ⟨⟨_, hsub⟩, hQi0, hQi1⟩
    · rw [hQi2, hQi3, zero_mul, zero_mul, add_zero, add_zero, mul_neg, ← sub_eq_add_neg, ← sub_mul]
      exact mul_ne_zero hsub hd
    · rw [hQi0, hQi1, zero_mul, zero_mul, add_zero, zero_add, mul_neg, ← sub_eq_add_neg, ← sub_mul]
      exact mul_ne_zero hsub hd

/-- Invertibility of `Ω_A3`: if `∑_j c_j Ω_A3 i j = 0` for all `i`, then `c = 0`. -/
theorem Ω_A3_ker_trivial (h2 : (two : K) ≠ 0) {c : Fin 4 → K}
    (h : ∀ i : Fin 4, sumFin 4 (fun j => c j * Ω_A3 i j) = 0) : ∀ j : Fin 4, c j = 0 := by
  have h0 : c f4_0 + c f4_1 + c f4_2 + c f4_3 = 0 := by
    have := h f4_0; rw [sumFin_4] at this
    change c f4_0 * 1 + c f4_1 * 1 + c f4_2 * 1 + c f4_3 * 1 = 0 at this
    simp only [mul_one] at this; exact this
  have h1 : c f4_0 + (-c f4_1) + c f4_2 + c f4_3 = 0 := by
    have := h f4_1; rw [sumFin_4] at this
    change c f4_0 * 1 + c f4_1 * (-1) + c f4_2 * 1 + c f4_3 * 1 = 0 at this
    simp only [mul_one, mul_neg] at this; exact this
  have h2' : c f4_0 + c f4_1 + (-c f4_2) + c f4_3 = 0 := by
    have := h f4_2; rw [sumFin_4] at this
    change c f4_0 * 1 + c f4_1 * 1 + c f4_2 * (-1) + c f4_3 * 1 = 0 at this
    simp only [mul_one, mul_neg] at this; exact this
  have h3 : c f4_0 + c f4_1 + c f4_2 + (-c f4_3) = 0 := by
    have := h f4_3; rw [sumFin_4] at this
    change c f4_0 * 1 + c f4_1 * 1 + c f4_2 * 1 + c f4_3 * (-1) = 0 at this
    simp only [mul_one, mul_neg] at this; exact this
  have hc3 : c f4_3 = 0 := by
    have heq : c f4_3 = -c f4_3 := add_left_cancel (a := c f4_0 + c f4_1 + c f4_2) (by rw [h0, h3])
    exact eq_zero_of_eq_neg h2 heq
  have hc2 : c f4_2 = 0 := by
    rw [hc3, add_zero] at h0 h2'
    have heq : c f4_2 = -c f4_2 := add_left_cancel (a := c f4_0 + c f4_1) (by rw [h0, h2'])
    exact eq_zero_of_eq_neg h2 heq
  have hc1 : c f4_1 = 0 := by
    rw [hc3, hc2, add_zero, add_zero] at h0 h1
    have heq : c f4_1 = -c f4_1 := add_left_cancel (a := c f4_0) (by rw [h0, h1])
    exact eq_zero_of_eq_neg h2 heq
  have hc0 : c f4_0 = 0 := by
    rw [hc3, hc2, hc1, add_zero, add_zero, add_zero] at h0; exact h0
  intro j
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

/-- Every natural basis of `A₃` is monomial, hence has associated graph `K₄°`. -/
theorem graphOf_A3_all_edges (h2 : (two : K) ≠ 0) {P Q : Fin 4 → Fin 4 → K}
    (hNB : IsNaturalBasis (Ω_A3 (K := K)) P Q) (k i : Fin 4) :
    graphOf (Ω_A3 (K := K)) P Q k i := by
  rcases hNB with ⟨hPQ, hQP, horth⟩
  have hmono : ∀ r a b : Fin 4, a ≠ b → P r a * P r b = 0 := by
    intro r a b hab
    exact Ω_A3_ker_trivial h2 (fun i => congrFun (horth a b hab) i) r
  -- Each column k has a unique non-zero row, and each row r has a unique non-zero column.
  have hcol_uniq : ∀ k, ∃ r, P r k ≠ 0 ∧ ∀ r', r' ≠ r → P r' k = 0 := by
    intro k'
    rcases col_nonzero_of_matMul_eq_id hQP k' with ⟨r, hr⟩
    refine ⟨r, hr, fun r' hr' => ?_⟩
    -- If P r' k' ≠ 0 too, then for all l ≠ k', P r l = 0 and P r' l = 0, contradicting row independence!
    apply Classical.byContradiction
    intro hr'ne
    have hInd := rows_linIndep_of_matMul_eq_id hPQ r r' (Ne.symm hr')
    have hdep := hInd (P r' k') (-P r k') (fun l => by
      by_cases hlk : l = k'
      · subst hlk; rw [mul_comm (P r' l) (P r l), neg_mul, add_right_neg]
      · have hrl : P r l = 0 := by
          rcases mul_eq_zero_iff.mp (hmono r k' l (Ne.symm hlk)) with h0 | h0
          · exact absurd h0 hr
          · exact h0
        have hr'l : P r' l = 0 := by
          rcases mul_eq_zero_iff.mp (hmono r' k' l (Ne.symm hlk)) with h0 | h0
          · exact absurd h0 hr'ne
          · exact h0
        rw [hrl, hr'l, mul_zero, mul_zero, add_zero])
    exact hr'ne hdep.1
  rcases hcol_uniq k with ⟨rk, hrk_ne, hrk_zero⟩
  rcases hcol_uniq i with ⟨ri, hri_ne, hri_zero⟩
  -- For row i of Q: Q i r = 0 for all r ≠ ri, and Q i ri * P ri i = 1 (so Q i ri ≠ 0).
  have hQi_zero : ∀ r, r ≠ ri → Q i r = 0 := by
    intro r hr
    -- Find the column l where row r of P is non-zero (must exist since P Q = I)
    have hex : ∃ l, P r l ≠ 0 := by
      apply Classical.byContradiction
      intro hno
      have h1 : (matMul P Q) r r = 0 := by
        unfold matMul
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero 4
        · intro l
          have h0 : P r l = 0 := Classical.byContradiction (fun hne => hno ⟨l, hne⟩)
          rw [h0, zero_mul]
      rw [hPQ] at h1; simp only [matId, ite_true] at h1; exact one_ne_zero h1
    rcases hex with ⟨l, hrl_ne⟩
    have hli : l ≠ i := by
      intro heq; subst heq; exact hrl_ne (hri_zero r hr)
    rcases hcol_uniq l with ⟨rl, hrl_ne', hrl_zero⟩
    have hreq : r = rl := Classical.byContradiction (fun h => hrl_ne (hrl_zero r h))
    subst hreq
    have hqp := congrFun (congrFun hQP i) l
    unfold matMul matId at hqp
    simp only [Ne.symm hli, ite_false] at hqp
    rw [sumFin_single r] at hqp
    · rcases mul_eq_zero_iff.mp hqp with h0 | h0
      · exact h0
      · exact absurd h0 hrl_ne
    · intro r' hr'; rw [hrl_zero r' hr', mul_zero]
  have hQiri_ne : Q i ri ≠ 0 := by
    have hqp := congrFun (congrFun hQP i) i
    unfold matMul matId at hqp
    simp only [ite_true] at hqp
    rw [sumFin_single ri] at hqp
    · intro h0; rw [h0, zero_mul] at hqp; exact one_ne_zero hqp.symm
    · intro r' hr'; rw [hri_zero r' hr', mul_zero]
  -- Now evaluate basisStructMat Ω_A3 P Q i k = Q i ri * (P rk k * P rk k * Ω_A3 ri rk) ≠ 0!
  unfold graphOf basisStructMat matVec
  rw [sumFin_single ri]
  · unfold evoMul col
    rw [sumFin_single rk]
    · have hΩ_ne : (Ω_A3 (K := K)) ri rk ≠ 0 := by
        unfold Ω_A3
        split
        · exact neg_ne_zero_of_ne_zero one_ne_zero
        · exact one_ne_zero
      exact mul_ne_zero hQiri_ne (mul_ne_zero (mul_ne_zero hrk_ne hrk_ne) hΩ_ne)
    · intro j hj; rw [hrk_zero j hj, zero_mul, zero_mul]
  · intro r hr; rw [hQi_zero r hr, zero_mul]

/-- The families of all graphs of `A₁`, `A₂`, and `A₃` are all equal to `{[K₄°]}`. -/
theorem inGraphFamily_A1_iff (h2 : (two : K) ≠ 0) (G : Fin 4 → Fin 4 → Prop) :
    InGraphFamily (Ω_A1 (K := K)) G ↔ GraphIso K4Loop G := by
  constructor
  · rintro ⟨P, Q, hNB, hiso⟩
    have heq : graphOf (Ω_A1 (K := K)) P Q = K4Loop := by
      funext k i; exact propext ⟨fun _ => trivial, fun _ => graphOf_A1_all_edges h2 hNB k i⟩
    rw [heq] at hiso; exact hiso
  · intro hiso
    refine ⟨matId 4, matId 4, stdBasis_isNaturalBasis _, ?_⟩
    have heq : graphOf (Ω_A1 (K := K)) (matId 4) (matId 4) = K4Loop := by
      funext k i
      exact propext ⟨fun _ => trivial, fun _ => graphOf_A1_all_edges h2 (stdBasis_isNaturalBasis _) k i⟩
    rw [heq]; exact hiso

theorem inGraphFamily_A2_iff (h2 : (two : K) ≠ 0) (G : Fin 4 → Fin 4 → Prop) :
    InGraphFamily (Ω_A2 (K := K)) G ↔ GraphIso K4Loop G := by
  constructor
  · rintro ⟨P, Q, hNB, hiso⟩
    have heq : graphOf (Ω_A2 (K := K)) P Q = K4Loop := by
      funext k i; exact propext ⟨fun _ => trivial, fun _ => graphOf_A2_all_edges h2 hNB k i⟩
    rw [heq] at hiso; exact hiso
  · intro hiso
    refine ⟨matId 4, matId 4, stdBasis_isNaturalBasis _, ?_⟩
    have heq : graphOf (Ω_A2 (K := K)) (matId 4) (matId 4) = K4Loop := by
      funext k i
      exact propext ⟨fun _ => trivial, fun _ => graphOf_A2_all_edges h2 (stdBasis_isNaturalBasis _) k i⟩
    rw [heq]; exact hiso

theorem inGraphFamily_A3_iff (h2 : (two : K) ≠ 0) (G : Fin 4 → Fin 4 → Prop) :
    InGraphFamily (Ω_A3 (K := K)) G ↔ GraphIso K4Loop G := by
  constructor
  · rintro ⟨P, Q, hNB, hiso⟩
    have heq : graphOf (Ω_A3 (K := K)) P Q = K4Loop := by
      funext k i; exact propext ⟨fun _ => trivial, fun _ => graphOf_A3_all_edges h2 hNB k i⟩
    rw [heq] at hiso; exact hiso
  · intro hiso
    refine ⟨matId 4, matId 4, stdBasis_isNaturalBasis _, ?_⟩
    have heq : graphOf (Ω_A3 (K := K)) (matId 4) (matId 4) = K4Loop := by
      funext k i
      exact propext ⟨fun _ => trivial, fun _ => graphOf_A3_all_edges h2 (stdBasis_isNaturalBasis _) k i⟩
    rw [heq]; exact hiso

theorem sameGraphFamily_A1_A2 (h2 : (two : K) ≠ 0) :
    SameGraphFamily (Ω_A1 (K := K)) (Ω_A2 (K := K)) :=
  fun G => (inGraphFamily_A1_iff h2 G).trans (inGraphFamily_A2_iff h2 G).symm

theorem sameGraphFamily_A1_A3 (h2 : (two : K) ≠ 0) :
    SameGraphFamily (Ω_A1 (K := K)) (Ω_A3 (K := K)) :=
  fun G => (inGraphFamily_A1_iff h2 G).trans (inGraphFamily_A3_iff h2 G).symm

theorem sameGraphFamily_A2_A3 (h2 : (two : K) ≠ 0) :
    SameGraphFamily (Ω_A2 (K := K)) (Ω_A3 (K := K)) :=
  fun G => (inGraphFamily_A2_iff h2 G).trans (inGraphFamily_A3_iff h2 G).symm

/-! ### Algebraic properties of `A₁`, `A₂`, `A₃` -/

theorem not_isPerfect_A1 : ¬ IsPerfect (Ω_A1 (K := K)) := by
  intro hP
  rcases hP (stdBasis f4_0) with ⟨c, hc⟩
  have h0 := hc f4_0
  have h1 := hc f4_1
  have heq : sumFin 4 (fun j => c j * Ω_A1 f4_0 j) = sumFin 4 (fun j => c j * Ω_A1 f4_1 j) :=
    sumFin_congr (fun j => by
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rfl)
  rw [heq, ← h1] at h0
  exact one_ne_zero h0

theorem not_isPerfect_A2 : ¬ IsPerfect (Ω_A2 (K := K)) := by
  intro hP
  rcases hP (stdBasis f4_0) with ⟨c, hc⟩
  have h0 := hc f4_0
  have h2 := hc f4_2
  have heq : sumFin 4 (fun j => c j * Ω_A2 f4_0 j) = sumFin 4 (fun j => c j * Ω_A2 f4_2 j) :=
    sumFin_congr (fun j => by
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rfl)
  rw [heq, ← h2] at h0
  exact one_ne_zero h0

theorem isPerfect_A3 (h2 : (two : K) ≠ 0) : IsPerfect (Ω_A3 (K := K)) := by
  intro v
  let h := finv (two : K)
  have h2h : two * h = 1 := mul_inv_cancel h2
  let c : Fin 4 → K := fun j =>
    match j.val with
    | 0 => h * (-(v f4_0) + v f4_1 + v f4_2 + v f4_3)
    | 1 => h * (v f4_0 - v f4_1)
    | 2 => h * (v f4_0 - v f4_2)
    | _ => h * (v f4_0 - v f4_3)
  refine ⟨c, fun i => ?_⟩
  rw [sumFin_4]
  have hsum2 : ∀ a : K, a + a = two * a := fun a => by unfold two; rw [right_distrib, one_mul]
  have hcancel : ∀ a : K, h * (two * a) = a := fun a => by
    rw [← mul_assoc, mul_comm h two, h2h, one_mul]
  have hc0 : c f4_0 = h * (-(v f4_0) + v f4_1 + v f4_2 + v f4_3) := rfl
  have hc1 : c f4_1 = h * (v f4_0 - v f4_1) := rfl
  have hc2 : c f4_2 = h * (v f4_0 - v f4_2) := rfl
  have hc3 : c f4_3 = h * (v f4_0 - v f4_3) := rfl
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · change v f4_0 = c f4_0 * 1 + c f4_1 * 1 + c f4_2 * 1 + c f4_3 * 1
    rw [mul_one, mul_one, mul_one, mul_one, hc0, hc1, hc2, hc3]
    rw [← left_distrib, ← left_distrib, ← left_distrib]
    have hinner :
        -v f4_0 + v f4_1 + v f4_2 + v f4_3 + (v f4_0 - v f4_1) + (v f4_0 - v f4_2) + (v f4_0 - v f4_3) =
        two * v f4_0 := by
      have h1 : (-v f4_0 + v f4_1 + v f4_2 + v f4_3) + (v f4_0 - v f4_3) = v f4_1 + v f4_2 := by
        rw [sub_eq_add_neg, add_assoc (-v f4_0 + v f4_1 + v f4_2) (v f4_3) (v f4_0 + -v f4_3),
            ← add_assoc (v f4_3) (v f4_0) (-v f4_3), add_comm (v f4_3) (v f4_0),
            add_assoc (v f4_0) (v f4_3) (-v f4_3), add_right_neg, add_zero]
        rw [add_assoc (-v f4_0) (v f4_1) (v f4_2), add_assoc (-v f4_0) (v f4_1 + v f4_2) (v f4_0),
            add_comm (v f4_1 + v f4_2) (v f4_0), ← add_assoc (-v f4_0) (v f4_0), add_left_neg, zero_add]
      rw [add_assoc (-v f4_0 + v f4_1 + v f4_2 + v f4_3) (v f4_0 - v f4_1) (v f4_0 - v f4_2)]
      rw [add_assoc (-v f4_0 + v f4_1 + v f4_2 + v f4_3) ((v f4_0 - v f4_1) + (v f4_0 - v f4_2)) (v f4_0 - v f4_3)]
      rw [add_comm ((v f4_0 - v f4_1) + (v f4_0 - v f4_2)) (v f4_0 - v f4_3)]
      rw [← add_assoc (-v f4_0 + v f4_1 + v f4_2 + v f4_3) (v f4_0 - v f4_3)]
      rw [h1, sub_eq_add_neg, sub_eq_add_neg]
      rw [← add_assoc (v f4_1 + v f4_2) (v f4_0 + -v f4_1) (v f4_0 + -v f4_2)]
      rw [add_assoc (v f4_1) (v f4_2) (v f4_0 + -v f4_1),
          add_comm (v f4_2) (v f4_0 + -v f4_1), ← add_assoc (v f4_1) (v f4_0 + -v f4_1) (v f4_2)]
      rw [← add_assoc (v f4_1) (v f4_0) (-v f4_1), add_comm (v f4_1) (v f4_0),
          add_assoc (v f4_0) (v f4_1) (-v f4_1), add_right_neg, add_zero]
      rw [add_assoc (v f4_0) (v f4_2) (v f4_0 + -v f4_2),
          ← add_assoc (v f4_2) (v f4_0) (-v f4_2), add_comm (v f4_2) (v f4_0),
          add_assoc (v f4_0) (v f4_2) (-v f4_2), add_right_neg, add_zero, hsum2]
    rw [hinner, hcancel]
  · change v f4_1 = c f4_0 * 1 + c f4_1 * (-1) + c f4_2 * 1 + c f4_3 * 1
    rw [mul_one, mul_neg, mul_one, mul_one, mul_one, hc0, hc1, hc2, hc3]
    have hneg : -(h * (v f4_0 - v f4_1)) = h * (v f4_1 - v f4_0) := by
      rw [← mul_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
    rw [hneg, ← left_distrib, ← left_distrib, ← left_distrib]
    have hinner :
        -v f4_0 + v f4_1 + v f4_2 + v f4_3 + (v f4_1 - v f4_0) + (v f4_0 - v f4_2) + (v f4_0 - v f4_3) =
        two * v f4_1 := by
      have h1 : (-v f4_0 + v f4_1 + v f4_2 + v f4_3) + (v f4_0 - v f4_3) = v f4_1 + v f4_2 := by
        rw [sub_eq_add_neg, add_assoc (-v f4_0 + v f4_1 + v f4_2) (v f4_3) (v f4_0 + -v f4_3),
            ← add_assoc (v f4_3) (v f4_0) (-v f4_3), add_comm (v f4_3) (v f4_0),
            add_assoc (v f4_0) (v f4_3) (-v f4_3), add_right_neg, add_zero]
        rw [add_assoc (-v f4_0) (v f4_1) (v f4_2), add_assoc (-v f4_0) (v f4_1 + v f4_2) (v f4_0),
            add_comm (v f4_1 + v f4_2) (v f4_0), ← add_assoc (-v f4_0) (v f4_0), add_left_neg, zero_add]
      rw [add_assoc (-v f4_0 + v f4_1 + v f4_2 + v f4_3) (v f4_1 - v f4_0) (v f4_0 - v f4_2)]
      rw [add_assoc (-v f4_0 + v f4_1 + v f4_2 + v f4_3) ((v f4_1 - v f4_0) + (v f4_0 - v f4_2)) (v f4_0 - v f4_3)]
      rw [add_comm ((v f4_1 - v f4_0) + (v f4_0 - v f4_2)) (v f4_0 - v f4_3)]
      rw [← add_assoc (-v f4_0 + v f4_1 + v f4_2 + v f4_3) (v f4_0 - v f4_3)]
      rw [h1, sub_eq_add_neg, sub_eq_add_neg]
      rw [add_assoc (v f4_1) (-v f4_0) (v f4_0 + -v f4_2),
          ← add_assoc (-v f4_0) (v f4_0) (-v f4_2), add_left_neg, zero_add]
      rw [add_assoc (v f4_1) (v f4_2) (v f4_1 + -v f4_2),
          ← add_assoc (v f4_2) (v f4_1) (-v f4_2), add_comm (v f4_2) (v f4_1),
          add_assoc (v f4_1) (v f4_2) (-v f4_2), add_right_neg, add_zero, hsum2]
    rw [hinner, hcancel]
  · change v f4_2 = c f4_0 * 1 + c f4_1 * 1 + c f4_2 * (-1) + c f4_3 * 1
    rw [mul_one, mul_one, mul_neg, mul_one, mul_one, hc0, hc1, hc2, hc3]
    have hneg : -(h * (v f4_0 - v f4_2)) = h * (v f4_2 - v f4_0) := by
      rw [← mul_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
    rw [hneg, ← left_distrib, ← left_distrib, ← left_distrib]
    have hinner :
        -v f4_0 + v f4_1 + v f4_2 + v f4_3 + (v f4_0 - v f4_1) + (v f4_2 - v f4_0) + (v f4_0 - v f4_3) =
        two * v f4_2 := by
      have h1 : (-v f4_0 + v f4_1 + v f4_2 + v f4_3) + (v f4_0 - v f4_3) = v f4_1 + v f4_2 := by
        rw [sub_eq_add_neg, add_assoc (-v f4_0 + v f4_1 + v f4_2) (v f4_3) (v f4_0 + -v f4_3),
            ← add_assoc (v f4_3) (v f4_0) (-v f4_3), add_comm (v f4_3) (v f4_0),
            add_assoc (v f4_0) (v f4_3) (-v f4_3), add_right_neg, add_zero]
        rw [add_assoc (-v f4_0) (v f4_1) (v f4_2), add_assoc (-v f4_0) (v f4_1 + v f4_2) (v f4_0),
            add_comm (v f4_1 + v f4_2) (v f4_0), ← add_assoc (-v f4_0) (v f4_0), add_left_neg, zero_add]
      rw [add_assoc (-v f4_0 + v f4_1 + v f4_2 + v f4_3) (v f4_0 - v f4_1) (v f4_2 - v f4_0)]
      rw [add_assoc (-v f4_0 + v f4_1 + v f4_2 + v f4_3) ((v f4_0 - v f4_1) + (v f4_2 - v f4_0)) (v f4_0 - v f4_3)]
      rw [add_comm ((v f4_0 - v f4_1) + (v f4_2 - v f4_0)) (v f4_0 - v f4_3)]
      rw [← add_assoc (-v f4_0 + v f4_1 + v f4_2 + v f4_3) (v f4_0 - v f4_3)]
      rw [h1, sub_eq_add_neg, sub_eq_add_neg]
      rw [add_comm (v f4_0) (-v f4_1), add_assoc (-v f4_1) (v f4_0) (v f4_2 + -v f4_0),
          ← add_assoc (v f4_0) (v f4_2) (-v f4_0), add_comm (v f4_0) (v f4_2),
          add_assoc (v f4_2) (v f4_0) (-v f4_0), add_right_neg, add_zero]
      rw [add_comm (v f4_1) (v f4_2), add_assoc (v f4_2) (v f4_1) (-v f4_1 + v f4_2),
          ← add_assoc (v f4_1) (-v f4_1) (v f4_2), add_right_neg, zero_add, hsum2]
    rw [hinner, hcancel]
  · change v f4_3 = c f4_0 * 1 + c f4_1 * 1 + c f4_2 * 1 + c f4_3 * (-1)
    rw [mul_one, mul_one, mul_one, mul_neg, mul_one, hc0, hc1, hc2, hc3]
    have hneg : -(h * (v f4_0 - v f4_3)) = h * (v f4_3 - v f4_0) := by
      rw [← mul_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
    rw [hneg, ← left_distrib, ← left_distrib, ← left_distrib]
    have hinner :
        -v f4_0 + v f4_1 + v f4_2 + v f4_3 + (v f4_0 - v f4_1) + (v f4_0 - v f4_2) + (v f4_3 - v f4_0) =
        two * v f4_3 := by
      have h1 : (-v f4_0 + v f4_1 + v f4_2 + v f4_3) + (v f4_0 - v f4_1) = v f4_2 + v f4_3 := by
        rw [sub_eq_add_neg, add_assoc (-v f4_0) (v f4_1) (v f4_2),
            add_assoc (-v f4_0) (v f4_1 + v f4_2) (v f4_3),
            add_assoc (-v f4_0) ((v f4_1 + v f4_2) + v f4_3) (v f4_0 + -v f4_1),
            ← add_assoc ((v f4_1 + v f4_2) + v f4_3) (v f4_0) (-v f4_1),
            add_comm ((v f4_1 + v f4_2) + v f4_3) (v f4_0),
            add_assoc (v f4_0) ((v f4_1 + v f4_2) + v f4_3) (-v f4_1),
            ← add_assoc (-v f4_0) (v f4_0), add_left_neg, zero_add]
        rw [add_assoc (v f4_1) (v f4_2) (v f4_3), add_comm (v f4_1) (v f4_2 + v f4_3),
            add_assoc (v f4_2 + v f4_3) (v f4_1) (-v f4_1), add_right_neg, add_zero]
      rw [h1, add_assoc (v f4_2 + v f4_3) (v f4_0 - v f4_2) (v f4_3 - v f4_0)]
      rw [sub_eq_add_neg, sub_eq_add_neg]
      rw [add_comm (v f4_0) (-v f4_2), add_assoc (-v f4_2) (v f4_0) (v f4_3 + -v f4_0),
          ← add_assoc (v f4_0) (v f4_3) (-v f4_0), add_comm (v f4_0) (v f4_3),
          add_assoc (v f4_3) (v f4_0) (-v f4_0), add_right_neg, add_zero]
      rw [add_comm (v f4_2) (v f4_3), add_assoc (v f4_3) (v f4_2) (-v f4_2 + v f4_3),
          ← add_assoc (v f4_2) (-v f4_2) (v f4_3), add_right_neg, zero_add, hsum2]
    rw [hinner, hcancel]

/-- In `A₁`, the square `A₁² = { v | v 0 = v 1 ∧ v 2 = v 3 }` is a non-zero square-zero ideal. -/
def sqIdealA1 : (Fin 4 → K) → Prop := fun v => v f4_0 = v f4_1 ∧ v f4_2 = v f4_3

theorem sqIdealA1_isIdeal : IsIdeal (Ω_A1 (K := K)) sqIdealA1 := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x y hx hy; exact ⟨by unfold vecAdd; rw [hx.1, hy.1], by unfold vecAdd; rw [hx.2, hy.2]⟩
  · intro c x hx; exact ⟨by unfold vecSmul; rw [hx.1], by unfold vecSmul; rw [hx.2]⟩
  · intro x y _
    constructor
    · rw [evoMul_A1_formula, evoMul_A1_formula]; rfl
    · rw [evoMul_A1_formula, evoMul_A1_formula]; rfl

theorem sqIdealA1_mul_zero {x y : Fin 4 → K} (hx : sqIdealA1 x) (hy : sqIdealA1 y) :
    evoMul (Ω_A1 (K := K)) x y = vecZero 4 := by
  funext i
  rw [evoMul_A1_formula, hx.1, hy.1, hx.2, hy.2, sub_self, sub_self, zero_mul, zero_mul, add_zero]
  rfl

theorem isSolvable2_A1 : IsSolvable2 (Ω_A1 (K := K)) := by
  intro x₁ x₂ y₁ y₂
  apply sqIdealA1_mul_zero
  · exact ⟨by rw [evoMul_A1_formula, evoMul_A1_formula]; rfl,
           by rw [evoMul_A1_formula, evoMul_A1_formula]; rfl⟩
  · exact ⟨by rw [evoMul_A1_formula, evoMul_A1_formula]; rfl,
           by rw [evoMul_A1_formula, evoMul_A1_formula]; rfl⟩

theorem not_isSemiprime_A1 : ¬ IsSemiprime (Ω_A1 (K := K)) := by
  intro hSP
  have hu0 : u1Vec (K := K) = vecZero 4 :=
    hSP sqIdealA1 sqIdealA1_isIdeal (fun _ _ hx hy => sqIdealA1_mul_zero hx hy) u1Vec ⟨rfl, rfl⟩
  exact one_ne_zero (congrFun hu0 f4_0)

theorem not_isPrime_A1 : ¬ IsPrime (Ω_A1 (K := K)) := by
  intro hP
  have h := hP sqIdealA1 sqIdealA1 sqIdealA1_isIdeal sqIdealA1_isIdeal
    (fun _ _ hx hy => sqIdealA1_mul_zero hx hy)
  rcases h with h0 | h0
  · exact one_ne_zero (congrFun (h0 u1Vec ⟨rfl, rfl⟩) f4_0)
  · exact one_ne_zero (congrFun (h0 u1Vec ⟨rfl, rfl⟩) f4_0)

theorem primeRadical_nontrivial_A1 : ∃ x : Fin 4 → K, x ≠ vecZero 4 ∧ InPrimeRadical (Ω_A1 (K := K)) x := by
  refine ⟨u1Vec, fun h => one_ne_zero (congrFun h f4_0), fun P hP => ?_⟩
  have h := hP.2 sqIdealA1 sqIdealA1 sqIdealA1_isIdeal sqIdealA1_isIdeal
    (fun x y hx hy => by rw [sqIdealA1_mul_zero hx hy]; exact hP.1.1.1)
  rcases h with hsub | hsub
  · exact hsub u1Vec ⟨rfl, rfl⟩
  · exact hsub u1Vec ⟨rfl, rfl⟩

/-- In `A₂`, every non-zero ideal contains both `u₂` and `w₂`. -/
theorem nonzero_ideal_A2_contains_u2_w2 {I : (Fin 4 → K) → Prop}
    (hI : IsIdeal (Ω_A2 (K := K)) I) {x : Fin 4 → K} (hx : I x) (hne : x ≠ vecZero 4) :
    I u2Vec ∧ I w2Vec := by
  have hex : ∃ j : Fin 4, x j ≠ 0 := by
    apply Classical.byContradiction
    intro h
    apply hne
    funext j
    exact Classical.byContradiction (fun hj => h ⟨j, hj⟩)
  have hu_from_w : I w2Vec → I u2Vec := fun hw => by
    have h1 := hI.2.2.2 w2Vec (stdBasis f4_0) hw
    have heq : evoMul (Ω_A2 (K := K)) w2Vec (stdBasis f4_0) = u2Vec := by
      funext i; rw [evoMul_stdBasis_right]; exact one_mul (u2Vec i)
    rw [heq] at h1; exact h1
  have hw_from_u : I u2Vec → I w2Vec := fun hu => by
    have h1 := hI.2.2.2 u2Vec (stdBasis f4_2) hu
    have heq : evoMul (Ω_A2 (K := K)) u2Vec (stdBasis f4_2) = w2Vec := by
      funext i; rw [evoMul_stdBasis_right]; exact one_mul (w2Vec i)
    rw [heq] at h1; exact h1
  rcases hex with ⟨j, hxj⟩
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · have h1 := hI.2.2.1 (finv (x f4_0)) _ (hI.2.2.2 x (stdBasis f4_0) hx)
    have heq : vecSmul (finv (x f4_0)) (evoMul (Ω_A2 (K := K)) x (stdBasis f4_0)) = u2Vec := by
      funext i; unfold vecSmul; rw [evoMul_stdBasis_right]
      change finv (x f4_0) * (x f4_0 * u2Vec i) = u2Vec i
      rw [← mul_assoc, inv_mul_cancel hxj, one_mul]
    rw [heq] at h1; exact ⟨h1, hw_from_u h1⟩
  · have h1 := hI.2.2.1 (-(finv (x f4_1))) _ (hI.2.2.2 x (stdBasis f4_1) hx)
    have heq : vecSmul (-(finv (x f4_1))) (evoMul (Ω_A2 (K := K)) x (stdBasis f4_1)) = u2Vec := by
      funext i; unfold vecSmul; rw [evoMul_stdBasis_right]
      change -(finv (x f4_1)) * (x f4_1 * (-u2Vec i)) = u2Vec i
      rw [mul_neg, neg_mul_neg, ← mul_assoc, inv_mul_cancel hxj, one_mul]
    rw [heq] at h1; exact ⟨h1, hw_from_u h1⟩
  · have h1 := hI.2.2.1 (finv (x f4_2)) _ (hI.2.2.2 x (stdBasis f4_2) hx)
    have heq : vecSmul (finv (x f4_2)) (evoMul (Ω_A2 (K := K)) x (stdBasis f4_2)) = w2Vec := by
      funext i; unfold vecSmul; rw [evoMul_stdBasis_right]
      change finv (x f4_2) * (x f4_2 * w2Vec i) = w2Vec i
      rw [← mul_assoc, inv_mul_cancel hxj, one_mul]
    rw [heq] at h1; exact ⟨hu_from_w h1, h1⟩
  · have h1 := hI.2.2.1 (-(finv (x f4_3))) _ (hI.2.2.2 x (stdBasis f4_3) hx)
    have heq : vecSmul (-(finv (x f4_3))) (evoMul (Ω_A2 (K := K)) x (stdBasis f4_3)) = w2Vec := by
      funext i; unfold vecSmul; rw [evoMul_stdBasis_right]
      change -(finv (x f4_3)) * (x f4_3 * (-w2Vec i)) = w2Vec i
      rw [mul_neg, neg_mul_neg, ← mul_assoc, inv_mul_cancel hxj, one_mul]
    rw [heq] at h1; exact ⟨hu_from_w h1, h1⟩

theorem isPrime_A2 (h2 : (two : K) ≠ 0) : IsPrime (Ω_A2 (K := K)) := by
  intro I J hI hJ hIJ
  by_cases hI0 : ∀ x, I x → x = vecZero 4
  · exact Or.inl hI0
  · right
    intro y hy
    apply Classical.byContradiction
    intro hyne
    have hx : ∃ x, I x ∧ x ≠ vecZero 4 := by
      apply Classical.byContradiction
      intro hno
      apply hI0
      intro x hx
      exact Classical.byContradiction (fun hne => hno ⟨x, hx, hne⟩)
    rcases hx with ⟨x, hIx, hxne⟩
    have hu : I u2Vec := (nonzero_ideal_A2_contains_u2_w2 hI hIx hxne).1
    have hw : J w2Vec := (nonzero_ideal_A2_contains_u2_w2 hJ hy hyne).2
    have hmul0 := congrFun (hIJ u2Vec w2Vec hu hw) f4_0
    rw [evoMul_A2_formula] at hmul0
    change (1 * 1 - 1 * (-1)) * 1 + (1 * 1 - 1 * (-1)) * 1 = 0 at hmul0
    simp only [mul_one, mul_neg, sub_eq_add_neg, neg_neg] at hmul0
    have h4 : (two : K) * two = 0 := by
      unfold two
      rw [left_distrib, mul_one]
      exact hmul0
    rcases mul_eq_zero_iff.mp h4 with h | h <;> exact h2 h

theorem isSemiprime_A2 (h2 : (two : K) ≠ 0) : IsSemiprime (Ω_A2 (K := K)) := by
  intro I hI hII
  rcases isPrime_A2 h2 I I hI hI hII with h | h <;> exact h

theorem primeRadical_trivial_A2 (h2 : (two : K) ≠ 0) :
    ∀ x : Fin 4 → K, InPrimeRadical (Ω_A2 (K := K)) x → x = vecZero 4 := by
  intro x hIn
  apply hIn (fun v => v = vecZero 4)
  refine ⟨⟨⟨rfl, ?_, ?_, ?_⟩, u2Vec, fun h => one_ne_zero (congrFun h f4_0)⟩, ?_⟩
  · intro a b ha hb; rw [ha, hb]; funext i; exact add_zero 0
  · intro c a ha; rw [ha]; funext i; exact mul_zero c
  · intro a b ha; rw [ha, evoMul_zero_left]
  · intro I J hI hJ hIJ; exact isPrime_A2 h2 I J hI hJ hIJ

/-- Every non-zero ideal of `A₂` contains the non-zero idempotent `v = (2⁻¹, 0, 2⁻¹, 0)`,
    so `A₂` has no non-zero solvable ideal of any index. -/
theorem no_nonzero_solvable_ideal_A2 (h2 : (two : K) ≠ 0) :
    HasNoNonZeroSolvableIdeal (Ω_A2 (K := K)) := by
  intro I hI ⟨x, hx, hxne⟩
  have ⟨hu, hw⟩ := nonzero_ideal_A2_contains_u2_w2 hI hx hxne
  let h := finv (two : K)
  let hh := h * h
  let v := vecSmul hh (vecAdd u2Vec w2Vec)
  have hvI : I v := hI.2.2.1 hh _ (hI.2.1 u2Vec w2Vec hu hw)
  have hv_val : v = fun i : Fin 4 => if i.val % 2 = 0 then h else 0 := by
    funext i
    unfold v vecSmul vecAdd u2Vec w2Vec
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · change (h * h) * (1 + 1) = h
      change (h * h) * two = h
      rw [mul_assoc, mul_comm h two, mul_inv_cancel h2, mul_one]
    · change (h * h) * (1 + -1) = 0
      rw [add_right_neg, mul_zero]
    · change (h * h) * (1 + 1) = h
      change (h * h) * two = h
      rw [mul_assoc, mul_comm h two, mul_inv_cancel h2, mul_one]
    · change (h * h) * (1 + -1) = 0
      rw [add_right_neg, mul_zero]
  refine ⟨v, hvI, ?_, ?_⟩
  · intro hv0
    have h0 := congrFun hv0 f4_0
    rw [hv_val] at h0
    exact inv_ne_zero h2 h0
  · funext i
    rw [evoMul_A2_formula, hv_val]
    change (h * h - 0 * 0) * u2Vec i + (h * h - 0 * 0) * w2Vec i =
           if i.val % 2 = 0 then h else 0
    rw [zero_mul, sub_eq_add_neg, neg_zero, add_zero]
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · change (h * h) * 1 + (h * h) * 1 = h
      rw [← left_distrib (h * h) 1 1]
      change (h * h) * two = h
      rw [mul_assoc, mul_comm h two, mul_inv_cancel h2, mul_one]
    · change (h * h) * 1 + (h * h) * (-1) = 0
      rw [mul_one, mul_neg, mul_one, add_right_neg]
    · change (h * h) * 1 + (h * h) * 1 = h
      rw [← left_distrib (h * h) 1 1]
      change (h * h) * two = h
      rw [mul_assoc, mul_comm h two, mul_inv_cancel h2, mul_one]
    · change (h * h) * 1 + (h * h) * (-1) = 0
      rw [mul_one, mul_neg, mul_one, add_right_neg]

end Counterexample4D

/-! ## Section 6: Part III — The 5D Non-Perfect Pair (B₁, B₂) Separating
    the Reductive Radical 𝔐(A) Strictly Among Non-Perfect Evolution Algebras -/

section Counterexample5D
variable {K : Type u} [Field K]

def f5_0 : Fin 5 := ⟨0, by omega⟩
def f5_1 : Fin 5 := ⟨1, by omega⟩
def f5_2 : Fin 5 := ⟨2, by omega⟩
def f5_3 : Fin 5 := ⟨3, by omega⟩
def f5_4 : Fin 5 := ⟨4, by omega⟩

theorem fin5_cases (i : Fin 5) :
    i = f5_0 ∨ i = f5_1 ∨ i = f5_2 ∨ i = f5_3 ∨ i = f5_4 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Canonical 5-vertex graph: `K₄°` on `{0, 1, 2, 3}`, sink `4`, and edges `j → 4` for `j < k`. -/
def K4PlusSinkEdges (k : Nat) : Fin 5 → Fin 5 → Prop :=
  fun u v => (u.val < 4 ∧ v.val < 4) ∨ (u.val < k ∧ v.val = 4)

/-- Structure matrix of `B₁ = A₃ ⊕ K e₅` (5D non-perfect, `𝔐(B₁) = 0`). -/
def Ω_B1 : Fin 5 → Fin 5 → K := fun i j =>
  if i.val < 4 ∧ j.val < 4 then
    if i = j ∧ i.val ≠ 0 then -1 else 1
  else 0

/-- Structure matrix of `B₂ = C₂ ⊕ K e₅` (5D non-perfect, `𝔐(B₂) ≠ 0`),
    where `C₂` has `e₀²=(1,1,1,1), e₁²=(1,-1,1,1), e₂²=2e₀²+e₁²=(3,1,3,3), e₃²=(1,1,-1,1)`. -/
def Ω_B2 : Fin 5 → Fin 5 → K := fun i j =>
  if i.val < 4 then
    match j.val with
    | 0 => 1
    | 1 => if i.val = 1 then -1 else 1
    | 2 => if i.val = 1 then 1 else three
    | 3 => if i.val = 2 then -1 else 1
    | _ => 0
  else 0

theorem not_isPerfect_B1 : ¬ IsPerfect (Ω_B1 (K := K)) := by
  intro hP
  rcases hP (stdBasis f5_4) with ⟨c, hc⟩
  have h4 := hc f5_4
  have hz : sumFin 5 (fun j => c j * Ω_B1 f5_4 j) = 0 := by
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero 5
    · intro j; change c j * 0 = 0; exact mul_zero _
  rw [hz] at h4
  exact one_ne_zero h4

theorem not_isPerfect_B2 : ¬ IsPerfect (Ω_B2 (K := K)) := by
  intro hP
  rcases hP (stdBasis f5_4) with ⟨c, hc⟩
  have h4 := hc f5_4
  have hz : sumFin 5 (fun j => c j * Ω_B2 f5_4 j) = 0 := by
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero 5
    · intro j; change c j * 0 = 0; exact mul_zero _
  rw [hz] at h4
  exact one_ne_zero h4

/-- Helper: any 4-element Boolean predicate `S : Fin 4 → Prop` can be sorted by a bijection
    on `Fin 4` to `{j | j.val < k}` for some `k : Fin 5`. -/
theorem sort_pred_fin4 (S : Fin 4 → Prop) :
    ∃ (k : Fin 5) (σ τ : Fin 4 → Fin 4),
      (∀ i, τ (σ i) = i) ∧ (∀ i, σ (τ i) = i) ∧
      (∀ i, S i ↔ (σ i).val < k.val) := by
  let mkPerm : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 := fun a b c d i =>
    match i.val with | 0 => a | 1 => b | 2 => c | _ => d
  by_cases h0 : S f4_0 <;> by_cases h1 : S f4_1 <;> by_cases h2 : S f4_2 <;> by_cases h3 : S f4_3
  · refine ⟨f5_4, id, id, fun _ => rfl, fun _ => rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      exact ⟨fun _ => by decide, fun _ => by assumption⟩
  · refine ⟨f5_3, id, id, fun _ => rfl, fun _ => rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => by decide, fun _ => h0⟩
    · exact ⟨fun _ => by decide, fun _ => h1⟩
    · exact ⟨fun _ => by decide, fun _ => h2⟩
    · exact ⟨fun h => absurd h h3, fun h => absurd h (by decide)⟩
  · let σ := mkPerm f4_0 f4_1 f4_3 f4_2
    refine ⟨f5_3, σ, σ, fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl,
      fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => by decide, fun _ => h0⟩
    · exact ⟨fun _ => by decide, fun _ => h1⟩
    · exact ⟨fun h => absurd h h2, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => h3⟩
  · refine ⟨f5_2, id, id, fun _ => rfl, fun _ => rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => by decide, fun _ => h0⟩
    · exact ⟨fun _ => by decide, fun _ => h1⟩
    · exact ⟨fun h => absurd h h2, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h h3, fun h => absurd h (by decide)⟩
  · let σ := mkPerm f4_0 f4_3 f4_2 f4_1
    refine ⟨f5_3, σ, σ, fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl,
      fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => by decide, fun _ => h0⟩
    · exact ⟨fun h => absurd h h1, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => h2⟩
    · exact ⟨fun _ => by decide, fun _ => h3⟩
  · let σ := mkPerm f4_0 f4_2 f4_1 f4_3
    refine ⟨f5_2, σ, σ, fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl,
      fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => by decide, fun _ => h0⟩
    · exact ⟨fun h => absurd h h1, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => h2⟩
    · exact ⟨fun h => absurd h h3, fun h => absurd h (by decide)⟩
  · let σ := mkPerm f4_0 f4_3 f4_2 f4_1
    refine ⟨f5_2, σ, σ, fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl,
      fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => by decide, fun _ => h0⟩
    · exact ⟨fun h => absurd h h1, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h h2, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => h3⟩
  · refine ⟨f5_1, id, id, fun _ => rfl, fun _ => rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => by decide, fun _ => h0⟩
    · exact ⟨fun h => absurd h h1, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h h2, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h h3, fun h => absurd h (by decide)⟩
  · let σ := mkPerm f4_3 f4_1 f4_2 f4_0
    refine ⟨f5_3, σ, σ, fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl,
      fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h h0, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => h1⟩
    · exact ⟨fun _ => by decide, fun _ => h2⟩
    · exact ⟨fun _ => by decide, fun _ => h3⟩
  · let σ := mkPerm f4_2 f4_1 f4_0 f4_3
    refine ⟨f5_2, σ, σ, fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl,
      fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h h0, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => h1⟩
    · exact ⟨fun _ => by decide, fun _ => h2⟩
    · exact ⟨fun h => absurd h h3, fun h => absurd h (by decide)⟩
  · let σ := mkPerm f4_3 f4_1 f4_2 f4_0
    refine ⟨f5_2, σ, σ, fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl,
      fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h h0, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => h1⟩
    · exact ⟨fun h => absurd h h2, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => h3⟩
  · let σ := mkPerm f4_1 f4_0 f4_2 f4_3
    refine ⟨f5_1, σ, σ, fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl,
      fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h h0, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => h1⟩
    · exact ⟨fun h => absurd h h2, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h h3, fun h => absurd h (by decide)⟩
  · let σ := mkPerm f4_2 f4_3 f4_0 f4_1
    refine ⟨f5_2, σ, σ, fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl,
      fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h h0, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h h1, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => h2⟩
    · exact ⟨fun _ => by decide, fun _ => h3⟩
  · let σ := mkPerm f4_2 f4_1 f4_0 f4_3
    refine ⟨f5_1, σ, σ, fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl,
      fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h h0, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h h1, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => h2⟩
    · exact ⟨fun h => absurd h h3, fun h => absurd h (by decide)⟩
  · let σ := mkPerm f4_3 f4_1 f4_2 f4_0
    refine ⟨f5_1, σ, σ, fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl,
      fun i => by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h h0, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h h1, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h h2, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => h3⟩
  · refine ⟨f5_0, id, id, fun _ => rfl, fun _ => rfl, fun i => ?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h h0, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h h1, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h h2, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h h3, fun h => absurd h (by decide)⟩

/-- Common 5D classification lemma: if `Ω` is non-zero on the top-left `4×4` block and zero on
    row 4 and col 4, and `(P, Q)` is a natural basis whose top 4 rows each have at most one
    non-zero entry, then `graphOf Ω P Q` is isomorphic to `K4PlusSinkEdges k` for some `k < 5`. -/
theorem graphOf_5D_monomial_top4 {Ω P Q : Fin 5 → Fin 5 → K}
    (hΩ_top : ∀ i j : Fin 5, i.val < 4 → j.val < 4 → Ω i j ≠ 0)
    (_hΩ_r4 : ∀ j : Fin 5, Ω f5_4 j = 0)
    (hΩ_c4 : ∀ i : Fin 5, Ω i f5_4 = 0)
    (hPQ : matMul P Q = matId 5) (hQP : matMul Q P = matId 5)
    (hmono : ∀ r : Fin 5, r.val < 4 → ∀ a b : Fin 5, a ≠ b → P r a * P r b = 0) :
    ∃ k : Fin 5, GraphIso (K4PlusSinkEdges k.val) (graphOf Ω P Q) := by
  -- Every row r < 4 has a unique column π(r) with P r (π r) ≠ 0.
  have hrow_ex : ∀ r : Fin 5, ∃ c : Fin 5, P r c ≠ 0 := by
    intro r
    apply Classical.byContradiction
    intro hno
    have h1 : (matMul P Q) r r = 0 := by
      unfold matMul
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero 5
      · intro c
        have h0 : P r c = 0 := Classical.byContradiction (fun hne => hno ⟨c, hne⟩)
        rw [h0, zero_mul]
    rw [hPQ] at h1; simp only [matId, ite_true] at h1; exact one_ne_zero h1
  let π0 : Fin 5 := Classical.choose (hrow_ex f5_0)
  let π1 : Fin 5 := Classical.choose (hrow_ex f5_1)
  let π2 : Fin 5 := Classical.choose (hrow_ex f5_2)
  let π3 : Fin 5 := Classical.choose (hrow_ex f5_3)
  have hπ0 : P f5_0 π0 ≠ 0 := Classical.choose_spec (hrow_ex f5_0)
  have hπ1 : P f5_1 π1 ≠ 0 := Classical.choose_spec (hrow_ex f5_1)
  have hπ2 : P f5_2 π2 ≠ 0 := Classical.choose_spec (hrow_ex f5_2)
  have hπ3 : P f5_3 π3 ≠ 0 := Classical.choose_spec (hrow_ex f5_3)
  let π : Fin 4 → Fin 5 := fun r =>
    match r.val with | 0 => π0 | 1 => π1 | 2 => π2 | _ => π3
  let emb : Fin 4 → Fin 5 := fun r => ⟨r.val, by omega⟩
  have hπ_ne : ∀ r : Fin 4, P (emb r) (π r) ≠ 0 := by
    intro r; rcases fin4_cases r with rfl | rfl | rfl | rfl
    · exact hπ0
    · exact hπ1
    · exact hπ2
    · exact hπ3
  have hπ_zero : ∀ (r : Fin 4) (c : Fin 5), c ≠ π r → P (emb r) c = 0 := by
    intro r c hc
    rcases mul_eq_zero_iff.mp (hmono (emb r) r.isLt (π r) c (Ne.symm hc)) with h0 | h0
    · exact absurd h0 (hπ_ne r)
    · exact h0
  -- π is injective (otherwise two distinct rows r1, r2 < 4 are both supported only at π r1, contradicting row indep!)
  have hπ_inj : ∀ r₁ r₂ : Fin 4, π r₁ = π r₂ → r₁ = r₂ := by
    intro r₁ r₂ heq
    apply Classical.byContradiction
    intro hne
    have hne5 : emb r₁ ≠ emb r₂ := fun h => hne (Fin.ext (congrArg (fun x : Fin 5 => x.val) h))
    have hInd := rows_linIndep_of_matMul_eq_id hPQ (emb r₁) (emb r₂) hne5
    have hdep := hInd (P (emb r₂) (π r₁)) (-P (emb r₁) (π r₁)) (fun c => by
      by_cases hc : c = π r₁
      · rw [hc, mul_comm (P (emb r₂) (π r₁)) (P (emb r₁) (π r₁)), neg_mul, add_right_neg]
      · have h1 := hπ_zero r₁ c hc
        have h2 := hπ_zero r₂ c (by rw [← heq]; exact hc)
        rw [h1, h2, mul_zero, mul_zero, add_zero])
    rw [heq] at hdep
    exact hπ_ne r₂ hdep.1
  -- There exists a unique column c4 ∉ {π 0, π 1, π 2, π 3} (by pigeonhole on Fin 5 vs 4 elements).
  have hc4_ex : ∃ c4 : Fin 5, ∀ r : Fin 4, c4 ≠ π r := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ c : Fin 5, ∃ r : Fin 4, c = π r := by
      intro c
      apply Classical.byContradiction
      intro h
      exact hno ⟨c, fun r hr => h ⟨r, hr⟩⟩
    -- 5 elements of Fin 5 map injectively into Fin 4 via inverse of π: contradiction!
    let f : Fin 5 → Fin 4 := fun c => Classical.choose (hall c)
    have hf : ∀ c : Fin 5, π (f c) = c := fun c => (Classical.choose_spec (hall c)).symm
    have hfinj : ∀ a b : Fin 5, f a = f b → a = b := fun a b h => by rw [← hf a, ← hf b, h]
    -- Pigeonhole: two of f 0, f 1, f 2, f 3, f 4 must be equal!
    have hpig : ∀ g : Fin 5 → Fin 4, ∃ a b : Fin 5, a ≠ b ∧ g a = g b := by
      intro g
      rcases fin4_cases (g f5_0) with h0 | h0 | h0 | h0 <;>
      rcases fin4_cases (g f5_1) with h1 | h1 | h1 | h1 <;>
      rcases fin4_cases (g f5_2) with h2 | h2 | h2 | h2 <;>
      rcases fin4_cases (g f5_3) with h3 | h3 | h3 | h3 <;>
      rcases fin4_cases (g f5_4) with h4 | h4 | h4 | h4
      all_goals
        first
        | exact ⟨f5_0, f5_1, by decide, h0.trans h1.symm⟩
        | exact ⟨f5_0, f5_2, by decide, h0.trans h2.symm⟩
        | exact ⟨f5_0, f5_3, by decide, h0.trans h3.symm⟩
        | exact ⟨f5_0, f5_4, by decide, h0.trans h4.symm⟩
        | exact ⟨f5_1, f5_2, by decide, h1.trans h2.symm⟩
        | exact ⟨f5_1, f5_3, by decide, h1.trans h3.symm⟩
        | exact ⟨f5_1, f5_4, by decide, h1.trans h4.symm⟩
        | exact ⟨f5_2, f5_3, by decide, h2.trans h3.symm⟩
        | exact ⟨f5_2, f5_4, by decide, h2.trans h4.symm⟩
        | exact ⟨f5_3, f5_4, by decide, h3.trans h4.symm⟩
    rcases hpig f with ⟨a, b, hab, hfab⟩
    exact hab (hfinj a b hfab)
  rcases hc4_ex with ⟨c4, hc4⟩
  -- Column c4 has 0 in rows 0..3 and P 4 c4 ≠ 0!
  have hc4_top0 : ∀ r : Fin 4, P (emb r) c4 = 0 := fun r => hπ_zero r c4 (hc4 r)
  have hc4_b4 : P f5_4 c4 ≠ 0 := by
    rcases col_nonzero_of_matMul_eq_id hQP c4 with ⟨r, hr⟩
    rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl
    · exact absurd (hc4_top0 f4_0) hr
    · exact absurd (hc4_top0 f4_1) hr
    · exact absurd (hc4_top0 f4_2) hr
    · exact absurd (hc4_top0 f4_3) hr
    · exact hr
  -- For every r : Fin 4, Q (π r) f5_4 = 0, Q (π r) (emb r') = 0 (r' ≠ r), and Q (π r) (emb r) ≠ 0!
  have hQ_r4 : ∀ r : Fin 4, Q (π r) f5_4 = 0 := by
    intro r
    have hqp := congrFun (congrFun hQP (π r)) c4
    unfold matMul matId at hqp
    simp only [Ne.symm (hc4 r), ite_false] at hqp
    rw [sumFin_single f5_4] at hqp
    · rcases mul_eq_zero_iff.mp hqp with h0 | h0
      · exact h0
      · exact absurd h0 hc4_b4
    · intro j hj
      have hjlt : j.val < 4 := by
        have := j.isLt; have : j.val ≠ 4 := fun h => hj (Fin.ext h); omega
      have h0 : P j c4 = 0 := hc4_top0 ⟨j.val, hjlt⟩
      rw [h0, mul_zero]
  have hQ_off : ∀ r r' : Fin 4, r' ≠ r → Q (π r) (emb r') = 0 := by
    intro r r' hne
    have hqp := congrFun (congrFun hQP (π r)) (π r')
    unfold matMul matId at hqp
    have hπne : π r ≠ π r' := fun h => hne (hπ_inj r r' h).symm
    simp only [hπne, ite_false] at hqp
    rw [sumFin_single (emb r')] at hqp
    · rcases mul_eq_zero_iff.mp hqp with h0 | h0
      · exact h0
      · exact absurd h0 (hπ_ne r')
    · intro j hj
      by_cases hj4 : j = f5_4
      · subst hj4; rw [hQ_r4 r, zero_mul]
      · have hjlt : j.val < 4 := by
          have := j.isLt; have : j.val ≠ 4 := fun h => hj4 (Fin.ext h); omega
        have hne' : (⟨j.val, hjlt⟩ : Fin 4) ≠ r' := fun h => hj (Fin.ext (congrArg (fun x : Fin 4 => x.val) h))
        have h0 : P j (π r') = 0 := hπ_zero ⟨j.val, hjlt⟩ (π r') (fun h => hne' (hπ_inj _ _ h.symm))
        rw [h0, mul_zero]
  have hQ_diag : ∀ r : Fin 4, Q (π r) (emb r) ≠ 0 := by
    intro r
    have hqp := congrFun (congrFun hQP (π r)) (π r)
    unfold matMul matId at hqp
    simp only [ite_true] at hqp
    rw [sumFin_single (emb r)] at hqp
    · intro h0; rw [h0, zero_mul] at hqp; exact one_ne_zero hqp.symm
    · intro j hj
      by_cases hj4 : j = f5_4
      · subst hj4; rw [hQ_r4 r, zero_mul]
      · have hjlt : j.val < 4 := by
          have := j.isLt; have : j.val ≠ 4 := fun h => hj4 (Fin.ext h); omega
        have hne' : (⟨j.val, hjlt⟩ : Fin 4) ≠ r := fun h => hj (Fin.ext (congrArg (fun x : Fin 4 => x.val) h))
        have h0 : P j (π r) = 0 := hπ_zero ⟨j.val, hjlt⟩ (π r) (fun h => hne' (hπ_inj _ _ h.symm))
        rw [h0, mul_zero]
  -- Evaluate graphOf Ω P Q on (π j, π i) -> True, and on (c4, i) -> False!
  have hedge_top : ∀ j i : Fin 4, graphOf Ω P Q (π j) (π i) := by
    intro j i
    unfold graphOf basisStructMat matVec
    rw [sumFin_single (emb i)]
    · unfold evoMul col
      rw [sumFin_single (emb j)]
      · exact mul_ne_zero (hQ_diag i)
          (mul_ne_zero (mul_ne_zero (hπ_ne j) (hπ_ne j)) (hΩ_top (emb i) (emb j) i.isLt j.isLt))
      · intro m hm
        by_cases hm4 : m = f5_4
        · subst hm4; rw [hΩ_c4 (emb i), mul_zero]
        · have hmlt : m.val < 4 := by
            have := m.isLt; have : m.val ≠ 4 := fun h => hm4 (Fin.ext h); omega
          have hne' : (⟨m.val, hmlt⟩ : Fin 4) ≠ j := fun h => hm (Fin.ext (congrArg (fun x : Fin 4 => x.val) h))
          have h0 : P m (π j) = 0 := hπ_zero ⟨m.val, hmlt⟩ (π j) (fun h => hne' (hπ_inj _ _ h.symm))
          rw [h0, zero_mul, zero_mul]
    · intro m hm
      by_cases hm4 : m = f5_4
      · subst hm4; rw [hQ_r4 i, zero_mul]
      · have hmlt : m.val < 4 := by
          have := m.isLt; have : m.val ≠ 4 := fun h => hm4 (Fin.ext h); omega
        have hne' : (⟨m.val, hmlt⟩ : Fin 4) ≠ i := fun h => hm (Fin.ext (congrArg (fun x : Fin 4 => x.val) h))
        have h0 : Q (π i) m = 0 := hQ_off i ⟨m.val, hmlt⟩ hne'
        rw [h0, zero_mul]
  have hsink : ∀ i : Fin 5, ¬ graphOf Ω P Q c4 i := by
    intro i h
    apply h
    unfold basisStructMat matVec evoMul col
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero 5
    · intro m
      rw [sumFin_congr (g := fun _ => 0)]
      · rw [sumFin_zero 5, mul_zero]
      · intro r
        by_cases hr4 : r = f5_4
        · subst hr4; rw [hΩ_c4 m, mul_zero]
        · have hrlt : r.val < 4 := by
            have := r.isLt; have : r.val ≠ 4 := fun h => hr4 (Fin.ext h); omega
          have h0 : P r c4 = 0 := hc4_top0 ⟨r.val, hrlt⟩
          rw [h0, zero_mul, zero_mul]
  -- Sort the predicate `S r := graphOf Ω P Q (π r) c4` on Fin 4!
  rcases sort_pred_fin4 (fun r : Fin 4 => graphOf Ω P Q (π r) c4) with ⟨k, σ4, τ4, hτσ4, hστ4, hS⟩
  -- Build bijection ρ : Fin 5 → Fin 5 sending j < 4 to π (τ4 j), and 4 to c4!
  let ρ : Fin 5 → Fin 5 := fun u =>
    if h : u.val < 4 then π (τ4 ⟨u.val, h⟩) else c4
  -- Inverse of ρ:
  have hsurj : ∀ v : Fin 5, ∃ u : Fin 5, ρ u = v := by
    intro v
    by_cases hv : v = c4
    · refine ⟨f5_4, ?_⟩
      subst hv
      change (if h : (4 : Nat) < 4 then _ else v) = v
      have h4 : ¬ ((4 : Nat) < 4) := by decide
      simp only [h4, dite_false]
    · -- v ≠ c4, so v = π r for some r : Fin 4
      have hex : ∃ r : Fin 4, π r = v := by
        apply Classical.byContradiction
        intro hno
        let skip : Fin 5 → Fin 4 := fun x =>
          if h1 : x.val < v.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩
        have hskip_inj : ∀ x y : Fin 5, x ≠ v → y ≠ v → skip x = skip y → x = y := by
          intro x y hx hy hxy
          have hval : (skip x).val = (skip y).val := congrArg Fin.val hxy
          have hx' : x.val ≠ v.val := fun h => hx (Fin.ext h)
          have hy' : y.val ≠ v.val := fun h => hy (Fin.ext h)
          by_cases h1 : x.val < v.val <;> by_cases h2 : y.val < v.val
          · have : x.val = y.val := by simpa [skip, h1, h2] using hval
            exact Fin.ext this
          · have : x.val = y.val - 1 := by simpa [skip, h1, h2] using hval
            exact Fin.ext (by omega)
          · have : x.val - 1 = y.val := by simpa [skip, h1, h2] using hval
            exact Fin.ext (by omega)
          · have : x.val - 1 = y.val - 1 := by simpa [skip, h1, h2] using hval
            exact Fin.ext (by omega)
        let elem : Fin 5 → Fin 5 := fun j => if h : j.val < 4 then π ⟨j.val, h⟩ else c4
        have helem_ne : ∀ j : Fin 5, elem j ≠ v := by
          intro j
          unfold elem
          split
          · intro heq; exact hno ⟨⟨j.val, _⟩, heq⟩
          · exact fun h => hv h.symm
        have helem_inj : ∀ a b : Fin 5, elem a = elem b → a = b := by
          intro a b hab
          unfold elem at hab
          split at hab <;> split at hab
          · have h1 := hπ_inj _ _ hab
            exact Fin.ext (congrArg (fun x : Fin 4 => x.val) h1)
          · exact absurd hab.symm (hc4 _)
          · exact absurd hab (hc4 _)
          · exact Fin.ext (by omega)
        let g : Fin 5 → Fin 4 := fun j => skip (elem j)
        have hpig : ∃ a b : Fin 5, a ≠ b ∧ g a = g b := by
          rcases fin4_cases (g f5_0) with h0 | h0 | h0 | h0 <;>
          rcases fin4_cases (g f5_1) with h1 | h1 | h1 | h1 <;>
          rcases fin4_cases (g f5_2) with h2 | h2 | h2 | h2 <;>
          rcases fin4_cases (g f5_3) with h3 | h3 | h3 | h3 <;>
          rcases fin4_cases (g f5_4) with h4 | h4 | h4 | h4
          all_goals
            first
            | exact ⟨f5_0, f5_1, by decide, h0.trans h1.symm⟩
            | exact ⟨f5_0, f5_2, by decide, h0.trans h2.symm⟩
            | exact ⟨f5_0, f5_3, by decide, h0.trans h3.symm⟩
            | exact ⟨f5_0, f5_4, by decide, h0.trans h4.symm⟩
            | exact ⟨f5_1, f5_2, by decide, h1.trans h2.symm⟩
            | exact ⟨f5_1, f5_3, by decide, h1.trans h3.symm⟩
            | exact ⟨f5_1, f5_4, by decide, h1.trans h4.symm⟩
            | exact ⟨f5_2, f5_3, by decide, h2.trans h3.symm⟩
            | exact ⟨f5_2, f5_4, by decide, h2.trans h4.symm⟩
            | exact ⟨f5_3, f5_4, by decide, h3.trans h4.symm⟩
        rcases hpig with ⟨a, b, hab, hgab⟩
        exact hab (helem_inj a b (hskip_inj _ _ (helem_ne a) (helem_ne b) hgab))
      rcases hex with ⟨r, hr⟩
      refine ⟨emb (σ4 r), ?_⟩
      simp only [ρ, emb, (σ4 r).isLt, dite_true, hτσ4, hr]
  have hρ_inj : ∀ a b : Fin 5, ρ a = ρ b → a = b := by
    intro a b hab
    unfold ρ at hab
    split at hab <;> split at hab
    · have h1 := hπ_inj _ _ hab
      have h2 : (⟨a.val, ‹_›⟩ : Fin 4) = ⟨b.val, ‹_›⟩ := by
        rw [← hστ4 ⟨a.val, ‹_›⟩, ← hστ4 ⟨b.val, ‹_›⟩, h1]
      exact Fin.ext (congrArg (fun x : Fin 4 => x.val) h2)
    · exact absurd hab.symm (hc4 _)
    · exact absurd hab (hc4 _)
    · exact Fin.ext (by omega)
  let ρ_inv : Fin 5 → Fin 5 := fun v => Classical.choose (hsurj v)
  refine ⟨k, ρ, ρ_inv, ?_, ?_, ?_⟩
  · intro u; exact hρ_inj _ _ (Classical.choose_spec (hsurj (ρ u)))
  · intro v; exact Classical.choose_spec (hsurj v)
  · intro u v
    unfold K4PlusSinkEdges ρ
    by_cases hu : u.val < 4
    · by_cases hv : v.val < 4
      · simp only [hu, hv, dite_true, and_self, true_or, true_iff]
        exact hedge_top (τ4 ⟨u.val, hu⟩) (τ4 ⟨v.val, hv⟩)
      · have hv4 : v.val = 4 := by omega
        have h4lt : ¬ ((4 : Nat) < 4) := by decide
        simp only [hu, dite_true, hv4, h4lt, dite_false, and_false, false_or, and_true]
        have hiff := hS (τ4 ⟨u.val, hu⟩)
        rw [hστ4 ⟨u.val, hu⟩] at hiff
        exact hiff.symm
    · have hu4 : u.val = 4 := by omega
      have hnot : ¬ (u.val < k.val) := by omega
      simp only [hu, dite_false, false_and, hnot, or_self, false_iff]
      exact hsink _

/-- Shift natural basis `(shiftP μ, shiftQ μ)` for `B₁` and `B₂`:
    `f_j = e_j + μ_j e₄` (`j < 4`), `f₄ = e₄`. -/
def shiftP (μ : Fin 4 → K) : Fin 5 → Fin 5 → K := fun i j =>
  if i = j then 1
  else if i = f5_4 then (if h : j.val < 4 then μ ⟨j.val, h⟩ else 0)
  else 0

def shiftQ (μ : Fin 4 → K) : Fin 5 → Fin 5 → K := fun i j =>
  if i = j then 1
  else if i = f5_4 then (if h : j.val < 4 then -(μ ⟨j.val, h⟩) else 0)
  else 0

theorem shift_matMul_eq_id (μ ν : Fin 4 → K) (hμν : ∀ r, μ r + ν r = 0) :
    matMul (shiftP μ) (shiftP ν) = matId 5 := by
  funext i j
  unfold matMul matId shiftP
  by_cases hi4 : i = f5_4
  · subst hi4
    by_cases hj4 : j = f5_4
    · subst hj4
      simp only [ite_true]
      rw [sumFin_single f5_4]
      · simp only [ite_true, one_mul]
      · intro k hk
        simp only [hk, ite_false, mul_zero]
    · simp only [Ne.symm hj4, ite_false]
      have hjlt : j.val < 4 := by
        have := j.isLt
        have : j.val ≠ 4 := fun h => hj4 (Fin.ext h)
        omega
      -- Only k = j and k = f5_4 contribute!
      have hsum : sumFin 5 (fun k =>
          (if f5_4 = k then (1 : K) else if f5_4 = f5_4 then if h : k.val < 4 then μ ⟨k.val, h⟩ else 0 else 0) *
          (if k = j then 1 else if k = f5_4 then if h : j.val < 4 then ν ⟨j.val, h⟩ else 0 else 0)) =
          μ ⟨j.val, hjlt⟩ + ν ⟨j.val, hjlt⟩ := by
        rw [sumFin_5]
        rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
        · change μ f4_0 * 1 + μ f4_1 * 0 + μ f4_2 * 0 + μ f4_3 * 0 + 1 * ν f4_0 = μ f4_0 + ν f4_0
          rw [mul_one, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, one_mul]
        · change μ f4_0 * 0 + μ f4_1 * 1 + μ f4_2 * 0 + μ f4_3 * 0 + 1 * ν f4_1 = μ f4_1 + ν f4_1
          rw [mul_zero, mul_one, zero_add, mul_zero, mul_zero, add_zero, add_zero, one_mul]
        · change μ f4_0 * 0 + μ f4_1 * 0 + μ f4_2 * 1 + μ f4_3 * 0 + 1 * ν f4_2 = μ f4_2 + ν f4_2
          rw [mul_zero, mul_zero, add_zero, mul_one, zero_add, mul_zero, add_zero, one_mul]
        · change μ f4_0 * 0 + μ f4_1 * 0 + μ f4_2 * 0 + μ f4_3 * 1 + 1 * ν f4_3 = μ f4_3 + ν f4_3
          rw [mul_zero, mul_zero, add_zero, mul_zero, add_zero, mul_one, zero_add, one_mul]
        · exact absurd rfl hj4
      exact (hsum.trans (hμν ⟨j.val, hjlt⟩))
  · rw [sumFin_single i]
    · simp only [ite_true, hi4, ite_false, one_mul]
    · intro k hk; simp only [Ne.symm hk, hi4, ite_false, zero_mul]

theorem shift_isNaturalBasis {Ω : Fin 5 → Fin 5 → K} (hΩ_c4 : ∀ i, Ω i f5_4 = 0)
    (μ : Fin 4 → K) : IsNaturalBasis Ω (shiftP μ) (shiftQ μ) := by
  have hQ_eq : shiftQ μ = shiftP (fun r => -(μ r)) := rfl
  have hPQ : matMul (shiftP μ) (shiftQ μ) = matId 5 := by
    rw [hQ_eq]; exact shift_matMul_eq_id μ (fun r => -(μ r)) (fun r => add_right_neg (μ r))
  have hQP : matMul (shiftQ μ) (shiftP μ) = matId 5 := by
    rw [hQ_eq]; exact shift_matMul_eq_id (fun r => -(μ r)) μ (fun r => add_left_neg (μ r))
  refine ⟨hPQ, hQP, fun k l hkl => ?_⟩
  funext i
  unfold evoMul col shiftP vecZero
  rw [sumFin_congr (g := fun _ => 0)]
  · exact sumFin_zero 5
  · intro r
    by_cases hr4 : r = f5_4
    · subst hr4; rw [hΩ_c4 i, mul_zero]
    · by_cases hrk : r = k
      · subst hrk
        simp only [ite_true, hkl, hr4, ite_false, mul_zero, zero_mul]
      · simp only [hrk, hr4, ite_false, zero_mul]

/-- Evaluate `basisStructMat` in the shift basis `(shiftP μ, shiftQ μ)`. -/
theorem shift_basisStructMat {Ω : Fin 5 → Fin 5 → K}
    (hΩ_r4 : ∀ j, Ω f5_4 j = 0) (hΩ_c4 : ∀ i, Ω i f5_4 = 0)
    (μ : Fin 4 → K) (i j : Fin 5) :
    basisStructMat Ω (shiftP μ) (shiftQ μ) i j =
    if j = f5_4 then 0
    else if i = f5_4 then
      -(μ f4_0 * Ω f5_0 j + μ f4_1 * Ω f5_1 j + μ f4_2 * Ω f5_2 j + μ f4_3 * Ω f5_3 j)
    else Ω i j := by
  unfold basisStructMat matVec evoMul col shiftP shiftQ
  have hcol : ∀ r : Fin 5,
      sumFin 5 (fun m => (if m = j then (1 : K) else if m = f5_4 then
          if h : j.val < 4 then μ ⟨j.val, h⟩ else 0 else 0) *
        (if m = j then 1 else if m = f5_4 then
          if h : j.val < 4 then μ ⟨j.val, h⟩ else 0 else 0) * Ω r m) =
      if j = f5_4 then 0 else Ω r j := by
    intro r
    by_cases hj4 : j = f5_4
    · subst hj4
      simp only [ite_true]
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero 5
      · intro m
        by_cases hm4 : m = f5_4
        · subst hm4; rw [hΩ_c4 r, mul_zero]
        · simp only [hm4, ite_false, zero_mul]
    · simp only [hj4, ite_false]
      rw [sumFin_single j]
      · simp only [ite_true, one_mul]
      · intro m hm
        by_cases hm4 : m = f5_4
        · subst hm4; rw [hΩ_c4 r, mul_zero]
        · simp only [hm, hm4, ite_false, zero_mul]
  rw [sumFin_congr (fun r => by rw [hcol r])]
  by_cases hj4 : j = f5_4
  · simp only [hj4, ite_true]
    rw [sumFin_congr (g := fun _ => 0) (fun r => mul_zero _)]
    exact sumFin_zero 5
  · simp only [hj4, ite_false]
    by_cases hi4 : i = f5_4
    · subst hi4
      simp only [ite_true]
      rw [sumFin_5]
      change (-μ f4_0) * Ω f5_0 j + (-μ f4_1) * Ω f5_1 j + (-μ f4_2) * Ω f5_2 j +
             (-μ f4_3) * Ω f5_3 j + 1 * Ω f5_4 j = _
      rw [hΩ_r4 j, mul_zero, add_zero, neg_mul, neg_mul, neg_mul, neg_mul,
          ← neg_add, ← neg_add, ← neg_add]
    · simp only [hi4, ite_false]
      rw [sumFin_single i]
      · simp only [ite_true, one_mul]
      · intro r hr
        simp only [Ne.symm hr, ite_false, zero_mul]

theorem Ω_B1_r4 (j : Fin 5) : (Ω_B1 (K := K)) f5_4 j = 0 := by
  unfold Ω_B1
  have h : ¬ ((f5_4.val < 4) ∧ (j.val < 4)) := by intro ⟨h1, _⟩; exact absurd h1 (by decide)
  simp only [h, ite_false]

theorem Ω_B1_c4 (i : Fin 5) : (Ω_B1 (K := K)) i f5_4 = 0 := by
  unfold Ω_B1
  have h : ¬ ((i.val < 4) ∧ (f5_4.val < 4)) := by intro ⟨_, h2⟩; exact absurd h2 (by decide)
  simp only [h, ite_false]

/-- Clean helper: if `Ω` is non-zero on the top-left `4×4` block and zero on row 4 and col 4,
    and `σ` is an involution on `Fin 5` fixing `f5_4`, then `graphOf Ω (shiftP μ) (shiftQ μ)` is
    isomorphic to `K4PlusSinkEdges k` whenever the 4th-row shift entries are non-zero iff `(σ j).val < k`. -/
theorem shift_graph_iso_K4PlusSinkEdges {Ω : Fin 5 → Fin 5 → K}
    (hΩ_top : ∀ i j : Fin 5, i.val < 4 → j.val < 4 → Ω i j ≠ 0)
    (hΩ_r4 : ∀ j, Ω f5_4 j = 0) (hΩ_c4 : ∀ i, Ω i f5_4 = 0)
    (μ : Fin 4 → K) (k : Nat) (hk : k ≤ 4)
    (σ : Fin 5 → Fin 5) (hσ2 : ∀ u, σ (σ u) = u) (hσ4 : σ f5_4 = f5_4)
    (hcol : ∀ j : Fin 4,
      (-(μ f4_0 * Ω f5_0 ⟨j.val, by omega⟩ + μ f4_1 * Ω f5_1 ⟨j.val, by omega⟩ +
         μ f4_2 * Ω f5_2 ⟨j.val, by omega⟩ + μ f4_3 * Ω f5_3 ⟨j.val, by omega⟩) ≠ 0) ↔
      (σ ⟨j.val, by omega⟩).val < k) :
    GraphIso (graphOf Ω (shiftP μ) (shiftQ μ)) (K4PlusSinkEdges k) := by
  refine ⟨σ, σ, hσ2, hσ2, fun u v => ?_⟩
  have hσ_lt4 : ∀ x : Fin 5, x.val < 4 → (σ x).val < 4 := by
    intro x hx
    have hne : σ x ≠ f5_4 := by
      intro heq
      have h1 := congrArg σ heq
      rw [hσ2, hσ4] at h1
      have : x.val = 4 := congrArg Fin.val h1
      omega
    have := (σ x).isLt
    have : (σ x).val ≠ 4 := fun h => hne (Fin.ext h)
    omega
  unfold graphOf K4PlusSinkEdges
  rw [shift_basisStructMat hΩ_r4 hΩ_c4]
  by_cases hu4 : u = f5_4
  · subst hu4
    simp only [ite_true, hσ4]
    exact ⟨fun h => absurd rfl h, fun h => by
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [f5_4] at h1 <;> omega⟩
  · have hult : u.val < 4 := by
      have := u.isLt; have : u.val ≠ 4 := fun h => hu4 (Fin.ext h); omega
    have hσult : (σ u).val < 4 := hσ_lt4 u hult
    simp only [hu4, ite_false]
    by_cases hv4 : v = f5_4
    · subst hv4
      simp only [ite_true, hσ4]
      constructor
      · intro hne
        exact Or.inr ⟨(hcol ⟨u.val, hult⟩).mp hne, rfl⟩
      · intro h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · simp only [f5_4] at h2; omega
        · exact (hcol ⟨u.val, hult⟩).mpr h1
    · have hvlt : v.val < 4 := by
        have := v.isLt; have : v.val ≠ 4 := fun h => hv4 (Fin.ext h); omega
      have hσvlt : (σ v).val < 4 := hσ_lt4 v hvlt
      simp only [hv4, ite_false]
      exact ⟨fun _ => Or.inl ⟨hσult, hσvlt⟩, fun _ => hΩ_top v u hvlt hult⟩

/-- Characterization of `𝒢(B₁)`: exact 5-element family `{K4PlusSinkEdges k | k < 5}`. -/
theorem inGraphFamily_B1_iff (h2 : (two : K) ≠ 0) (G : Fin 5 → Fin 5 → Prop) :
    InGraphFamily (Ω_B1 (K := K)) G ↔ ∃ k : Fin 5, GraphIso (K4PlusSinkEdges k.val) G := by
  have hΩ_top : ∀ i j : Fin 5, i.val < 4 → j.val < 4 → (Ω_B1 (K := K)) i j ≠ 0 := by
    intro i j hi hj
    unfold Ω_B1; simp only [hi, hj, and_self, ite_true]
    split; · exact neg_ne_zero_of_ne_zero one_ne_zero
    · exact one_ne_zero
  constructor
  · rintro ⟨P, Q, ⟨hPQ, hQP, horth⟩, hiso⟩
    have hmono : ∀ r : Fin 5, r.val < 4 → ∀ a b : Fin 5, a ≠ b → P r a * P r b = 0 := by
      intro r hr a b hab
      have hker := Ω_A3_ker_trivial h2 (c := fun j : Fin 4 => P ⟨j.val, by omega⟩ a * P ⟨j.val, by omega⟩ b)
        (fun i => by
          have hi := congrFun (horth a b hab) ⟨i.val, by omega⟩
          unfold evoMul col vecZero at hi
          rw [sumFin_5] at hi
          rw [sumFin_4]
          have h40 : (Ω_B1 (K := K)) ⟨i.val, by omega⟩ ⟨4, by omega⟩ = 0 := Ω_B1_c4 _
          rw [h40, mul_zero, add_zero] at hi
          have hΩeq : ∀ j : Fin 4, (Ω_B1 (K := K)) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = Ω_A3 i j := by
            intro j
            rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
            rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rfl
          rw [hΩeq ⟨0, by omega⟩, hΩeq ⟨1, by omega⟩, hΩeq ⟨2, by omega⟩, hΩeq ⟨3, by omega⟩] at hi
          exact hi)
      exact hker ⟨r.val, hr⟩
    rcases graphOf_5D_monomial_top4 hΩ_top Ω_B1_r4 Ω_B1_c4 hPQ hQP hmono with ⟨k, hk⟩
    exact ⟨k, graphIso_trans hk hiso⟩
  · rintro ⟨k, hk⟩
    have hex : InGraphFamily (Ω_B1 (K := K)) (K4PlusSinkEdges k.val) := by
      rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
      · -- k = 0: μ = (0, 0, 0, 0)
        refine ⟨shiftP (fun _ => 0), shiftQ (fun _ => 0), shift_isNaturalBasis Ω_B1_c4 _,
          shift_graph_iso_K4PlusSinkEdges hΩ_top Ω_B1_r4 Ω_B1_c4 _ 0 (by decide) id (fun _ => rfl) rfl ?_⟩
        intro j
        rw [zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero, neg_zero]
        exact ⟨fun h => absurd rfl h, fun h => by omega⟩
      · -- k = 1: μ = (-1, 1, 1, 1) -> col 0 = -2, cols 1,2,3 = 0
        let μ : Fin 4 → K := fun i => if i = f4_0 then -1 else 1
        refine ⟨shiftP μ, shiftQ μ, shift_isNaturalBasis Ω_B1_c4 μ,
          shift_graph_iso_K4PlusSinkEdges hΩ_top Ω_B1_r4 Ω_B1_c4 μ 1 (by decide) id (fun _ => rfl) rfl ?_⟩
        intro j
        rcases fin4_cases j with rfl | rfl | rfl | rfl
        · change -((-1 : K) * 1 + 1 * 1 + 1 * 1 + 1 * 1) ≠ 0 ↔ _
          rw [mul_one, mul_one, add_left_neg, zero_add]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero h2⟩
        · change -((-1 : K) * 1 + 1 * (-1) + 1 * 1 + 1 * 1) ≠ 0 ↔ _
          rw [mul_one, mul_neg, mul_one, add_assoc (-1) (-1) 1,
              add_left_neg, add_zero, add_left_neg, neg_zero]
          exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
        · change -((-1 : K) * 1 + 1 * 1 + 1 * (-1) + 1 * 1) ≠ 0 ↔ _
          rw [mul_one, mul_one, mul_neg, mul_one, add_left_neg, zero_add, add_left_neg, neg_zero]
          exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
        · change -((-1 : K) * 1 + 1 * 1 + 1 * 1 + 1 * (-1)) ≠ 0 ↔ _
          rw [mul_one, mul_one, mul_neg, mul_one, add_left_neg, zero_add, add_right_neg, neg_zero]
          exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
      · -- k = 2: μ = (0, 0, 1, 1) -> cols 0,1 = -2, cols 2,3 = 0
        let μ : Fin 4 → K := fun i => if i.val < 2 then 0 else 1
        refine ⟨shiftP μ, shiftQ μ, shift_isNaturalBasis Ω_B1_c4 μ,
          shift_graph_iso_K4PlusSinkEdges hΩ_top Ω_B1_r4 Ω_B1_c4 μ 2 (by decide) id (fun _ => rfl) rfl ?_⟩
        intro j
        rcases fin4_cases j with rfl | rfl | rfl | rfl
        · change -((0 : K) * 1 + 0 * 1 + 1 * 1 + 1 * 1) ≠ 0 ↔ _
          rw [zero_mul, add_zero, zero_add, mul_one]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero h2⟩
        · change -((0 : K) * 1 + 0 * (-1) + 1 * 1 + 1 * 1) ≠ 0 ↔ _
          rw [zero_mul, zero_mul, add_zero, zero_add, mul_one]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero h2⟩
        · change -((0 : K) * 1 + 0 * 1 + 1 * (-1) + 1 * 1) ≠ 0 ↔ _
          rw [zero_mul, add_zero, zero_add, mul_neg, mul_one, add_left_neg, neg_zero]
          exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
        · change -((0 : K) * 1 + 0 * 1 + 1 * 1 + 1 * (-1)) ≠ 0 ↔ _
          rw [zero_mul, add_zero, zero_add, mul_one, mul_neg, mul_one, add_right_neg, neg_zero]
          exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
      · -- k = 3: μ = (0, 1, 1, two) -> col 0 = -(2+2), col 1 = -2, col 2 = -2, col 3 = 0
        let μ : Fin 4 → K := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 1 | _ => two
        refine ⟨shiftP μ, shiftQ μ, shift_isNaturalBasis Ω_B1_c4 μ,
          shift_graph_iso_K4PlusSinkEdges hΩ_top Ω_B1_r4 Ω_B1_c4 μ 3 (by decide) id (fun _ => rfl) rfl ?_⟩
        intro j
        rcases fin4_cases j with rfl | rfl | rfl | rfl
        · change -((0 : K) * 1 + 1 * 1 + 1 * 1 + two * 1) ≠ 0 ↔ _
          rw [zero_mul, zero_add, mul_one, mul_one]
          have h4ne : (two : K) + two ≠ 0 := by
            have : (two : K) + two = two * two := by unfold two; rw [left_distrib, mul_one]
            rw [this]; exact mul_ne_zero h2 h2
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero h4ne⟩
        · change -((0 : K) * 1 + 1 * (-1) + 1 * 1 + two * 1) ≠ 0 ↔ _
          rw [zero_mul, zero_add, mul_neg, mul_one, mul_one, add_left_neg, zero_add]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero h2⟩
        · change -((0 : K) * 1 + 1 * 1 + 1 * (-1) + two * 1) ≠ 0 ↔ _
          rw [zero_mul, zero_add, mul_neg, mul_one, mul_one, add_right_neg, zero_add]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero h2⟩
        · change -((0 : K) * 1 + 1 * 1 + 1 * 1 + two * (-1)) ≠ 0 ↔ _
          rw [zero_mul, zero_add, mul_one, mul_neg, mul_one]
          change -(two + -two) ≠ 0 ↔ _
          rw [add_right_neg, neg_zero]
          exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
      · -- k = 4: μ = (1, 0, 0, 0) -> cols 0,1,2,3 = -1
        let μ : Fin 4 → K := fun i => if i = f4_0 then 1 else 0
        refine ⟨shiftP μ, shiftQ μ, shift_isNaturalBasis Ω_B1_c4 μ,
          shift_graph_iso_K4PlusSinkEdges hΩ_top Ω_B1_r4 Ω_B1_c4 μ 4 (by decide) id (fun _ => rfl) rfl ?_⟩
        intro j
        rcases fin4_cases j with rfl | rfl | rfl | rfl
        · change -((1 : K) * 1 + 0 * 1 + 0 * 1 + 0 * 1) ≠ 0 ↔ _
          rw [mul_one, zero_mul, add_zero, add_zero, add_zero]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero one_ne_zero⟩
        · change -((1 : K) * 1 + 0 * (-1) + 0 * 1 + 0 * 1) ≠ 0 ↔ _
          rw [mul_one, zero_mul, zero_mul, add_zero, add_zero, add_zero]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero one_ne_zero⟩
        · change -((1 : K) * 1 + 0 * 1 + 0 * (-1) + 0 * 1) ≠ 0 ↔ _
          rw [mul_one, zero_mul, zero_mul, add_zero, add_zero, add_zero]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero one_ne_zero⟩
        · change -((1 : K) * 1 + 0 * 1 + 0 * 1 + 0 * (-1)) ≠ 0 ↔ _
          rw [mul_one, zero_mul, zero_mul, add_zero, add_zero, add_zero]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero one_ne_zero⟩
    rcases hex with ⟨P, Q, hNB, hiso⟩
    exact ⟨P, Q, hNB, graphIso_trans hiso hk⟩

/-- Kernel of the top-left `4×4` block of `Ω_B2`: `c₃ = 0, c₀ = -2c₂, c₁ = -c₂`. -/
theorem Ω_B2_ker (h2 : (two : K) ≠ 0) {c : Fin 4 → K}
    (h : ∀ i : Fin 4, sumFin 4 (fun j => c j * Ω_B2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0) :
    c f4_3 = 0 ∧ c f4_0 + two * c f4_2 = 0 ∧ c f4_1 + c f4_2 = 0 := by
  have h0 : c f4_0 + c f4_1 + c f4_2 * three + c f4_3 = 0 := by
    have := h f4_0; rw [sumFin_4] at this
    change c f4_0 * 1 + c f4_1 * 1 + c f4_2 * three + c f4_3 * 1 = 0 at this
    simp only [mul_one] at this; exact this
  have h1 : c f4_0 + (-c f4_1) + c f4_2 + c f4_3 = 0 := by
    have := h f4_1; rw [sumFin_4] at this
    change c f4_0 * 1 + c f4_1 * (-1) + c f4_2 * 1 + c f4_3 * 1 = 0 at this
    simp only [mul_one, mul_neg] at this; exact this
  have h2' : c f4_0 + c f4_1 + c f4_2 * three + (-c f4_3) = 0 := by
    have := h f4_2; rw [sumFin_4] at this
    change c f4_0 * 1 + c f4_1 * 1 + c f4_2 * three + c f4_3 * (-1) = 0 at this
    simp only [mul_one, mul_neg] at this; exact this
  have hc3 : c f4_3 = 0 := by
    have heq : c f4_3 = -c f4_3 := add_left_cancel (a := c f4_0 + c f4_1 + c f4_2 * three) (by rw [h0, h2'])
    exact eq_zero_of_eq_neg h2 heq
  rw [hc3, add_zero] at h0 h1
  -- Subtract h1 from h0: 2*c1 + 2*c2 = 0 => c1 + c2 = 0!
  have hdiff : two * (c f4_1 + c f4_2) = 0 := by
    have hsub : (c f4_0 + c f4_1 + c f4_2 * three) - (c f4_0 + (-c f4_1) + c f4_2) = 0 := by
      rw [h0, h1, sub_self]
    have h3 : c f4_2 * three = c f4_2 * two + c f4_2 := by
      unfold three; rw [left_distrib, mul_one]
    rw [h3, sub_eq_add_neg, neg_add, neg_add, neg_neg] at hsub
    have hsimp :
        c f4_0 + c f4_1 + (c f4_2 * two + c f4_2) + (-c f4_0 + c f4_1 + -c f4_2) =
        two * (c f4_1 + c f4_2) := by
      -- Rearrange to (c1 + c1) + (c2 * two) = two * (c1 + c2)
      have ha : c f4_0 + c f4_1 + (c f4_2 * two + c f4_2) + (-c f4_0 + c f4_1 + -c f4_2) =
                (c f4_1 + c f4_1) + c f4_2 * two := by
        rw [add_assoc (c f4_0) (c f4_1) (c f4_2 * two + c f4_2),
            add_assoc (c f4_0) (c f4_1 + (c f4_2 * two + c f4_2)) (-c f4_0 + c f4_1 + -c f4_2),
            add_assoc (-c f4_0) (c f4_1) (-c f4_2),
            ← add_assoc (c f4_1 + (c f4_2 * two + c f4_2)) (-c f4_0) (c f4_1 + -c f4_2),
            add_comm (c f4_1 + (c f4_2 * two + c f4_2)) (-c f4_0),
            add_assoc (-c f4_0) (c f4_1 + (c f4_2 * two + c f4_2)) (c f4_1 + -c f4_2),
            ← add_assoc (c f4_0) (-c f4_0), add_right_neg, zero_add]
        rw [add_assoc (c f4_1) (c f4_2 * two + c f4_2) (c f4_1 + -c f4_2),
            ← add_assoc (c f4_2 * two + c f4_2) (c f4_1) (-c f4_2),
            add_comm (c f4_2 * two + c f4_2) (c f4_1),
            add_assoc (c f4_1) (c f4_2 * two + c f4_2) (-c f4_2),
            add_assoc (c f4_2 * two) (c f4_2) (-c f4_2), add_right_neg, add_zero,
            ← add_assoc (c f4_1) (c f4_1) (c f4_2 * two)]
      rw [ha, left_distrib, mul_comm (c f4_2) two]
      unfold two; rw [right_distrib, right_distrib, one_mul, one_mul]
    rw [hsimp] at hsub
    exact hsub
  have hc12 : c f4_1 + c f4_2 = 0 := by
    rcases mul_eq_zero_iff.mp hdiff with h2z | hc
    · exact absurd h2z h2
    · exact hc
  -- Now from h1: c0 + (-c1) + c2 = 0, and -c1 = c2, so c0 + 2*c2 = 0!
  have hnc1 : -c f4_1 = c f4_2 := neg_eq_of_add_eq_zero hc12
  rw [hnc1, add_assoc] at h1
  have hc02 : c f4_0 + two * c f4_2 = 0 := by
    have : two * c f4_2 = c f4_2 + c f4_2 := by unfold two; rw [right_distrib, one_mul]
    rw [this]; exact h1
  exact ⟨hc3, hc02, hc12⟩

/-- Characterization of `𝒢(B₂)`: exact same 5-element family `{K4PlusSinkEdges k | k < 5}`! -/
theorem inGraphFamily_B2_iff (h2 : (two : K) ≠ 0) (h3 : (three : K) ≠ 0)
    (G : Fin 5 → Fin 5 → Prop) :
    InGraphFamily (Ω_B2 (K := K)) G ↔ ∃ k : Fin 5, GraphIso (K4PlusSinkEdges k.val) G := by
  constructor
  · rintro ⟨P, Q, ⟨hPQ, hQP, horth⟩, hiso⟩
    have hrel : ∀ a b : Fin 5, a ≠ b →
        P f5_3 a * P f5_3 b = 0 ∧
        P f5_0 a * P f5_0 b + two * (P f5_2 a * P f5_2 b) = 0 ∧
        P f5_1 a * P f5_1 b + P f5_2 a * P f5_2 b = 0 := by
      intro a b hab
      exact Ω_B2_ker h2 (c := fun j : Fin 4 => P ⟨j.val, by omega⟩ a * P ⟨j.val, by omega⟩ b)
        (fun i => by
          have hi := congrFun (horth a b hab) ⟨i.val, by omega⟩
          unfold evoMul col vecZero at hi
          rw [sumFin_5] at hi
          rw [sumFin_4]
          have h40 : (Ω_B2 (K := K)) ⟨i.val, by omega⟩ ⟨4, by omega⟩ = 0 := by
            unfold Ω_B2; simp only [i.isLt, ite_true]
          rw [h40, mul_zero, add_zero] at hi
          exact hi)
    -- Prove P f5_2 a * P f5_2 b = 0 for all a ≠ b (by the 3-column ratio contradiction!).
    have hrow2 : ∀ a b : Fin 5, a ≠ b → P f5_2 a * P f5_2 b = 0 := by
      intro k1 k2 h12
      apply Classical.byContradiction
      intro hk12
      have hk1_2 : P f5_2 k1 ≠ 0 := fun h => hk12 (by rw [h, zero_mul])
      have hk2_2 : P f5_2 k2 ≠ 0 := fun h => hk12 (by rw [h, mul_zero])
      have h12_1 : P f5_1 k1 * P f5_1 k2 ≠ 0 := by
        intro h0
        have h := (hrel k1 k2 h12).2.2
        rw [h0, zero_add] at h
        exact hk12 h
      have hk1_1 : P f5_1 k1 ≠ 0 := fun h => h12_1 (by rw [h, zero_mul])
      have h12_0 : P f5_0 k1 * P f5_0 k2 ≠ 0 := by
        intro h0
        have h := (hrel k1 k2 h12).2.1
        rw [h0, zero_add] at h
        exact mul_ne_zero h2 hk12 h
      have hk1_0 : P f5_0 k1 ≠ 0 := fun h => h12_0 (by rw [h, zero_mul])
      -- Any column m ∉ {k1, k2} with P 2 m = 0 has P 0 m = 0 and P 1 m = 0!
      have hzero_col : ∀ m : Fin 5, P f5_2 m = 0 → P f5_0 m = 0 ∧ P f5_1 m = 0 := by
        intro m hm2
        have hm1 : m ≠ k1 := fun h => hk1_2 (by rw [← h]; exact hm2)
        have h0 := (hrel k1 m (Ne.symm hm1)).2.1
        rw [hm2, mul_zero, mul_zero, add_zero] at h0
        have h1 := (hrel k1 m (Ne.symm hm1)).2.2
        rw [hm2, mul_zero, add_zero] at h1
        exact ⟨(mul_eq_zero_iff.mp h0).resolve_left hk1_0, (mul_eq_zero_iff.mp h1).resolve_left hk1_1⟩
      -- There must be a THIRD column k3 ∉ {k1, k2} with P 2 k3 ≠ 0 (otherwise rows 0, 1, 2
      -- are supported only on {k1, k2}, impossible since rows 0, 1, 2 are linearly independent!).
      have hk3_ex : ∃ k3 : Fin 5, k3 ≠ k1 ∧ k3 ≠ k2 ∧ P f5_2 k3 ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        have hsup : ∀ m : Fin 5, m ≠ k1 → m ≠ k2 → P f5_0 m = 0 ∧ P f5_1 m = 0 ∧ P f5_2 m = 0 := by
          intro m hm1 hm2
          have hm : P f5_2 m = 0 := Classical.byContradiction (fun hne => hno ⟨m, hm1, hm2, hne⟩)
          exact ⟨(hzero_col m hm).1, (hzero_col m hm).2, hm⟩
        -- Rows 0, 1, 2 are supported only on {k1, k2}, so they are linearly dependent!
        let α := P f5_1 k1 * P f5_2 k2 - P f5_1 k2 * P f5_2 k1
        let β := P f5_2 k1 * P f5_0 k2 - P f5_2 k2 * P f5_0 k1
        let γ := P f5_0 k1 * P f5_1 k2 - P f5_0 k2 * P f5_1 k1
        -- Wait: we only need (α, β, γ) ≠ (0, 0, 0) OR even simpler:
        -- Look at 2D subspace spanned by (P 1 k1, P 1 k2) and (P 2 k1, P 2 k2):
        -- If P 1 k1 * P 2 k2 = P 1 k2 * P 2 k1, then row 1 and row 2 are proportional on ALL 5 columns!
        by_cases hdet : P f5_1 k1 * P f5_2 k2 = P f5_1 k2 * P f5_2 k1
        · have hInd12 := rows_linIndep_of_matMul_eq_id hPQ f5_1 f5_2 (by decide)
          have hdep := hInd12 (P f5_2 k1) (-P f5_1 k1) (fun m => by
            by_cases hm1 : m = k1
            · subst hm1; rw [mul_comm (P f5_2 m) (P f5_1 m), neg_mul, add_right_neg]
            · by_cases hm2 : m = k2
              · subst hm2
                rw [neg_mul, mul_comm (P f5_2 k1) (P f5_1 m), ← hdet,
                    mul_comm (P f5_1 k1) (P f5_2 m), add_right_neg]
              · have ⟨_, h1m, h2m⟩ := hsup m hm1 hm2
                rw [h1m, h2m, mul_zero, mul_zero, add_zero])
          exact hk1_2 hdep.1
        · -- Otherwise (P 1 k1, P 1 k2) and (P 2 k1, P 2 k2) span K², so row 0 is a linear combination of rows 1 and 2!
          have hd_ne : P f5_1 k1 * P f5_2 k2 - P f5_1 k2 * P f5_2 k1 ≠ 0 :=
            fun h => hdet (eq_of_sub_eq_zero h)
          have hcomb : ∀ m : Fin 5, α * P f5_0 m + β * P f5_1 m + γ * P f5_2 m = 0 := by
            intro m
            by_cases hm1 : m = k1
            · subst hm1
              -- α * x0 + β * x1 + γ * x2 = 0 by Cramer/determinant identity!
              unfold α β γ
              rw [sub_mul, sub_mul, sub_mul]
              -- (b1*c2)*a1 - (b2*c1)*a1 + (c1*a2)*b1 - (c2*a1)*b1 + (a1*b2)*c1 - (a2*b1)*c1 = 0
              have e1 : P f5_1 m * P f5_2 k2 * P f5_0 m = P f5_2 k2 * P f5_0 m * P f5_1 m := by
                rw [mul_assoc, mul_comm (P f5_1 m), mul_assoc]
              have e2 : P f5_1 k2 * P f5_2 m * P f5_0 m = P f5_0 m * P f5_1 k2 * P f5_2 m := by
                rw [mul_comm (P f5_1 k2 * P f5_2 m) (P f5_0 m), ← mul_assoc]
              have e3 : P f5_2 m * P f5_0 k2 * P f5_1 m = P f5_0 k2 * P f5_1 m * P f5_2 m := by
                rw [mul_assoc, mul_comm (P f5_2 m), mul_assoc]
              rw [e1, e2, e3]
              let X := P f5_2 k2 * P f5_0 m * P f5_1 m
              let Y := P f5_0 m * P f5_1 k2 * P f5_2 m
              let Z := P f5_0 k2 * P f5_1 m * P f5_2 m
              change (X - Y) + (Z - X) + (Y - Z) = 0
              rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
              rw [add_assoc X (-Y) (Z + -X), add_comm (-Y) (Z + -X),
                  ← add_assoc X (Z + -X) (-Y), add_comm Z (-X), ← add_assoc X (-X) Z,
                  add_right_neg, zero_add]
              rw [add_assoc Z (-Y) (Y + -Z), ← add_assoc (-Y) Y (-Z), add_left_neg, zero_add,
                  add_right_neg]
            · by_cases hm2 : m = k2
              · subst hm2
                unfold α β γ
                rw [sub_mul, sub_mul, sub_mul]
                have c1 : P f5_1 k1 * P f5_2 m * P f5_0 m = P f5_0 m * P f5_1 k1 * P f5_2 m := by
                  rw [mul_comm (P f5_1 k1 * P f5_2 m) (P f5_0 m), ← mul_assoc]
                have c2 : P f5_1 m * P f5_2 k1 * P f5_0 m = P f5_2 k1 * P f5_0 m * P f5_1 m := by
                  rw [mul_assoc, mul_comm (P f5_1 m), mul_assoc]
                have c3 : P f5_2 m * P f5_0 k1 * P f5_1 m = P f5_0 k1 * P f5_1 m * P f5_2 m := by
                  rw [mul_assoc, mul_comm (P f5_2 m), mul_assoc]
                rw [c1, c2, c3]
                let X := P f5_0 m * P f5_1 k1 * P f5_2 m
                let Y := P f5_2 k1 * P f5_0 m * P f5_1 m
                let Z := P f5_0 k1 * P f5_1 m * P f5_2 m
                change (X - Y) + (Y - Z) + (Z - X) = 0
                rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
                rw [add_assoc X (-Y) (Y + -Z), ← add_assoc (-Y) Y (-Z), add_left_neg, zero_add]
                rw [add_assoc X (-Z) (Z + -X), ← add_assoc (-Z) Z (-X), add_left_neg, zero_add,
                    add_right_neg]
              · have ⟨h0m, h1m, h2m⟩ := hsup m hm1 hm2
                rw [h0m, h1m, h2m, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
          -- Multiply hcomb on the right by Q _ f5_0 to get α = 0, contradicting hd_ne!
          have hα0 : α = 0 := by
            have hsum : α * (matMul P Q) f5_0 f5_0 + β * (matMul P Q) f5_1 f5_0 +
                        γ * (matMul P Q) f5_2 f5_0 = 0 := by
              unfold matMul
              rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
              rw [sumFin_congr (g := fun _ => 0)]
              · exact sumFin_zero 5
              · intro m
                rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← right_distrib, ← right_distrib,
                    hcomb m, zero_mul]
            rw [hPQ] at hsum
            change α * 1 + β * 0 + γ * 0 = 0 at hsum
            rw [mul_one, mul_zero, mul_zero, add_zero, add_zero] at hsum
            exact hsum
          exact hd_ne hα0
      rcases hk3_ex with ⟨k3, h31, h32, hk3_2⟩
      -- Now on {k1, k2, k3}, all P 2 are non-zero, and P 1 a * P 1 b = -(P 2 a * P 2 b)!
      -- Set r := P 1 k1 * (P 2 k1)⁻¹. Show P 1 m = r * P 2 m for ALL m : Fin 5!
      let r := P f5_1 k1 * finv (P f5_2 k1)
      have hr_k1 : P f5_1 k1 = r * P f5_2 k1 := by
        unfold r; rw [mul_assoc, inv_mul_cancel hk1_2, mul_one]
      -- From (k1, k2) and (k1, k3) and (k2, k3), show r² = -1!
      have h12' : r * P f5_1 k2 = -P f5_2 k2 := by
        have h := (hrel k1 k2 h12).2.2
        rw [hr_k1, mul_assoc] at h
        have h' : P f5_2 k1 * (r * P f5_1 k2 + P f5_2 k2) = 0 := by
          rw [left_distrib, mul_comm (P f5_2 k1) (r * P f5_1 k2), mul_assoc r (P f5_1 k2) (P f5_2 k1),
              mul_comm (P f5_1 k2) (P f5_2 k1)]
          exact h
        rcases mul_eq_zero_iff.mp h' with h0 | hsum
        · exact absurd h0 hk1_2
        · exact (neg_eq_of_add_eq_zero (by rw [add_comm]; exact hsum)).symm
      have h13' : r * P f5_1 k3 = -P f5_2 k3 := by
        have h := (hrel k1 k3 (Ne.symm h31)).2.2
        rw [hr_k1, mul_assoc] at h
        have h' : P f5_2 k1 * (r * P f5_1 k3 + P f5_2 k3) = 0 := by
          rw [left_distrib, mul_comm (P f5_2 k1) (r * P f5_1 k3), mul_assoc r (P f5_1 k3) (P f5_2 k1),
              mul_comm (P f5_1 k3) (P f5_2 k1)]
          exact h
        rcases mul_eq_zero_iff.mp h' with h0 | hsum
        · exact absurd h0 hk1_2
        · exact (neg_eq_of_add_eq_zero (by rw [add_comm]; exact hsum)).symm
      have hr_ne : r ≠ 0 := mul_ne_zero hk1_1 (inv_ne_zero hk1_2)
      -- Multiply h12' and h13': r² * (P 1 k2 * P 1 k3) = P 2 k2 * P 2 k3.
      -- Since P 1 k2 * P 1 k3 = -(P 2 k2 * P 2 k3), we get -r² = 1, i.e., r² = -1!
      have hr_sq : r * r = -1 := by
        have hmul : (r * P f5_1 k2) * (r * P f5_1 k3) = (-P f5_2 k2) * (-P f5_2 k3) := by
          rw [h12', h13']
        rw [neg_mul_neg] at hmul
        have hl : (r * P f5_1 k2) * (r * P f5_1 k3) = (r * r) * (P f5_1 k2 * P f5_1 k3) := by
          rw [mul_assoc r (P f5_1 k2) (r * P f5_1 k3), ← mul_assoc (P f5_1 k2) r (P f5_1 k3),
              mul_comm (P f5_1 k2) r, mul_assoc r (P f5_1 k2) (P f5_1 k3), ← mul_assoc]
        rw [hl] at hmul
        have h23 := (hrel k2 k3 (Ne.symm h32)).2.2
        have h23_eq : P f5_1 k2 * P f5_1 k3 = -(P f5_2 k2 * P f5_2 k3) :=
          (neg_eq_of_add_eq_zero (by rw [add_comm]; exact h23)).symm
        rw [h23_eq, mul_neg] at hmul
        have h23_ne : P f5_2 k2 * P f5_2 k3 ≠ 0 := mul_ne_zero hk2_2 hk3_2
        have hneg : -(r * r) = 1 := by
          apply mul_right_cancel h23_ne
          rw [neg_mul, one_mul]; exact hmul
        have := congrArg (fun x => -x) hneg
        rw [neg_neg] at this; exact this
      -- Now for EVERY m : Fin 5, P 1 m = r * P 2 m!
      have hall : ∀ m : Fin 5, (1 : K) * P f5_1 m + (-r) * P f5_2 m = 0 := by
        intro m
        rw [one_mul, neg_mul]
        by_cases hm1 : m = k1
        · subst hm1; rw [hr_k1, add_right_neg]
        · have h := (hrel k1 m (Ne.symm hm1)).2.2
          rw [hr_k1, mul_assoc] at h
          have h' : P f5_2 k1 * (r * P f5_1 m + P f5_2 m) = 0 := by
            rw [left_distrib, mul_comm (P f5_2 k1) (r * P f5_1 m), mul_assoc r (P f5_1 m) (P f5_2 k1),
                mul_comm (P f5_1 m) (P f5_2 k1)]
            exact h
          have hm_eq : r * P f5_1 m = -P f5_2 m := by
            rcases mul_eq_zero_iff.mp h' with h0 | hsum
            · exact absurd h0 hk1_2
            · exact (neg_eq_of_add_eq_zero (by rw [add_comm]; exact hsum)).symm
          have h1m : P f5_1 m = r * P f5_2 m := by
            have := congrArg (fun x => r * x) hm_eq
            rw [← mul_assoc, hr_sq, neg_one_mul, mul_neg] at this
            have := congrArg (fun x => -x) this
            rw [neg_neg, neg_neg] at this; exact this
          rw [h1m, add_right_neg]
      have hInd := rows_linIndep_of_matMul_eq_id hPQ f5_1 f5_2 (by decide)
      exact one_ne_zero (hInd 1 (-r) hall).1
    -- From hrow2 and hrel, ALL 4 top rows are monomial!
    have hmono : ∀ r : Fin 5, r.val < 4 → ∀ a b : Fin 5, a ≠ b → P r a * P r b = 0 := by
      intro r hr a b hab
      have ⟨hr3, hr0, hr1⟩ := hrel a b hab
      have hr2 := hrow2 a b hab
      rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl
      · rw [hr2, mul_zero, add_zero] at hr0; exact hr0
      · rw [hr2, add_zero] at hr1; exact hr1
      · exact hr2
      · exact hr3
      · exact absurd hr (by decide)
    have hΩ_top : ∀ i j : Fin 5, i.val < 4 → j.val < 4 → (Ω_B2 (K := K)) i j ≠ 0 := by
      intro i j hi hj
      rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact absurd hi (by decide)
        | exact absurd hj (by decide)
        | exact one_ne_zero
        | exact neg_ne_zero_of_ne_zero one_ne_zero
        | exact h3
    rcases graphOf_5D_monomial_top4 hΩ_top (fun _ => rfl)
        (fun i => by unfold Ω_B2; split <;> rfl) hPQ hQP hmono with ⟨k, hk⟩
    exact ⟨k, graphIso_trans hk hiso⟩
  · rintro ⟨k, hk⟩
    have hΩ_top : ∀ i j : Fin 5, i.val < 4 → j.val < 4 → (Ω_B2 (K := K)) i j ≠ 0 := by
      intro i j hi hj
      rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact absurd hi (by decide)
        | exact absurd hj (by decide)
        | exact one_ne_zero
        | exact neg_ne_zero_of_ne_zero one_ne_zero
        | exact h3
    have hΩ_c4 : ∀ i : Fin 5, (Ω_B2 (K := K)) i f5_4 = 0 := fun i => by
      unfold Ω_B2; split <;> rfl
    -- Produce explicit μ for each k ∈ {0, 1, 2, 3, 4} + optional swap on {0,1,2,3}
    -- to show InGraphFamily Ω_B2 (K4PlusSinkEdges k.val), then compose with hk!
    have hex : InGraphFamily (Ω_B2 (K := K)) (K4PlusSinkEdges k.val) := by
      rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
      · -- k = 0: μ = (0, 0, 0, 0)
        refine ⟨shiftP (fun _ => 0), shiftQ (fun _ => 0), shift_isNaturalBasis hΩ_c4 _,
          shift_graph_iso_K4PlusSinkEdges hΩ_top (fun _ => rfl) hΩ_c4 _ 0 (by decide) id (fun _ => rfl) rfl ?_⟩
        intro j
        rw [zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero, neg_zero]
        exact ⟨fun h => absurd rfl h, fun h => by omega⟩
      · -- k = 1: μ = (0, 0, 1, -1) -> only col 3 is non-zero (+2)! Swap 0 and 3!
        let μ : Fin 4 → K := fun i => match i.val with | 2 => 1 | 3 => -1 | _ => 0
        let σ : Fin 5 → Fin 5 := fun u => match u.val with | 0 => f5_3 | 3 => f5_0 | _ => u
        refine ⟨shiftP μ, shiftQ μ, shift_isNaturalBasis hΩ_c4 μ,
          shift_graph_iso_K4PlusSinkEdges hΩ_top (fun _ => rfl) hΩ_c4 μ 1 (by decide) σ
            (fun u => by rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl <;> rfl) rfl ?_⟩
        intro j
        rcases fin4_cases j with rfl | rfl | rfl | rfl
        · change -((0 : K) * 1 + 0 * 1 + 1 * 1 + (-1) * 1) ≠ 0 ↔ _
          rw [zero_mul, add_zero, zero_add, mul_one, mul_one, add_right_neg, neg_zero]
          exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
        · change -((0 : K) * 1 + 0 * (-1) + 1 * 1 + (-1) * 1) ≠ 0 ↔ _
          rw [zero_mul, zero_mul, add_zero, zero_add, mul_one, mul_one, add_right_neg, neg_zero]
          exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
        · change -((0 : K) * three + 0 * 1 + 1 * three + (-1) * three) ≠ 0 ↔ _
          rw [zero_mul, zero_mul, add_zero, zero_add, one_mul, neg_one_mul, add_right_neg, neg_zero]
          exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
        · change -((0 : K) * 1 + 0 * 1 + 1 * (-1) + (-1) * 1) ≠ 0 ↔ _
          rw [zero_mul, add_zero, zero_add, mul_neg, mul_one, mul_one, ← neg_add, neg_neg]
          exact ⟨fun _ => by decide, fun _ => h2⟩
      · -- k = 2: μ = (1, 1, 0, -two) -> col 0 = 0, col 1 = +2, col 2 = +2, col 3 = 0! Swap 0 and 2!
        let μ : Fin 4 → K := fun i => match i.val with | 0 => 1 | 1 => 1 | 2 => 0 | _ => -two
        let σ : Fin 5 → Fin 5 := fun u => match u.val with | 0 => f5_2 | 2 => f5_0 | _ => u
        refine ⟨shiftP μ, shiftQ μ, shift_isNaturalBasis hΩ_c4 μ,
          shift_graph_iso_K4PlusSinkEdges hΩ_top (fun _ => rfl) hΩ_c4 μ 2 (by decide) σ
            (fun u => by rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl <;> rfl) rfl ?_⟩
        intro j
        rcases fin4_cases j with rfl | rfl | rfl | rfl
        · change -((1 : K) * 1 + 1 * 1 + 0 * 1 + (-two) * 1) ≠ 0 ↔ _
          rw [mul_one, zero_mul, add_zero, mul_one]
          change -(two + -two) ≠ 0 ↔ _
          rw [add_right_neg, neg_zero]
          exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
        · change -((1 : K) * 1 + 1 * (-1) + 0 * 1 + (-two) * 1) ≠ 0 ↔ _
          rw [mul_one, mul_neg, mul_one, add_right_neg, zero_mul, add_zero, zero_add, mul_one, neg_neg]
          exact ⟨fun _ => by decide, fun _ => h2⟩
        · change -((1 : K) * three + 1 * 1 + 0 * three + (-two) * three) ≠ 0 ↔ _
          rw [one_mul, mul_one, zero_mul, add_zero, neg_mul]
          have hval : (three : K) + 1 + -(two * three) = -two := by
            have h23 : (two : K) * three = three + three := by unfold two; rw [right_distrib, one_mul]
            rw [h23, neg_add, ← add_assoc, add_comm (three + 1) (-three),
                ← add_assoc (-three) three 1, add_left_neg, zero_add]
            unfold three; rw [neg_add, add_comm (-two) (-1), ← add_assoc 1 (-1) (-two),
              add_right_neg, zero_add]
          rw [hval, neg_neg]
          exact ⟨fun _ => by decide, fun _ => h2⟩
        · change -((1 : K) * 1 + 1 * 1 + 0 * (-1) + (-two) * 1) ≠ 0 ↔ _
          rw [mul_one, zero_mul, add_zero, mul_one]
          change -(two + -two) ≠ 0 ↔ _
          rw [add_right_neg, neg_zero]
          exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
      · -- k = 3: μ = (1, 0, 1, 0) -> col 0 = -2, col 1 = -2, col 2 = -2*3, col 3 = 0!
        let μ : Fin 4 → K := fun i => match i.val with | 0 => 1 | 2 => 1 | _ => 0
        refine ⟨shiftP μ, shiftQ μ, shift_isNaturalBasis hΩ_c4 μ,
          shift_graph_iso_K4PlusSinkEdges hΩ_top (fun _ => rfl) hΩ_c4 μ 3 (by decide) id (fun _ => rfl) rfl ?_⟩
        intro j
        rcases fin4_cases j with rfl | rfl | rfl | rfl
        · change -((1 : K) * 1 + 0 * 1 + 1 * 1 + 0 * 1) ≠ 0 ↔ _
          rw [mul_one, zero_mul, add_zero, add_zero]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero h2⟩
        · change -((1 : K) * 1 + 0 * (-1) + 1 * 1 + 0 * 1) ≠ 0 ↔ _
          rw [mul_one, zero_mul, add_zero, zero_mul, add_zero]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero h2⟩
        · change -((1 : K) * three + 0 * 1 + 1 * three + 0 * three) ≠ 0 ↔ _
          rw [one_mul, zero_mul, add_zero, zero_mul, add_zero]
          have h6 : (three : K) + three ≠ 0 := by
            have : (three : K) + three = two * three := by unfold two; rw [right_distrib, one_mul]
            rw [this]; exact mul_ne_zero h2 h3
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero h6⟩
        · change -((1 : K) * 1 + 0 * 1 + 1 * (-1) + 0 * 1) ≠ 0 ↔ _
          rw [mul_one, zero_mul, add_zero, mul_neg, mul_one, add_zero, add_right_neg, neg_zero]
          exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩
      · -- k = 4: μ = (1, 0, 0, 0) -> cols 0,1,3 = -1, col 2 = -3!
        let μ : Fin 4 → K := fun i => if i = f4_0 then 1 else 0
        refine ⟨shiftP μ, shiftQ μ, shift_isNaturalBasis hΩ_c4 μ,
          shift_graph_iso_K4PlusSinkEdges hΩ_top (fun _ => rfl) hΩ_c4 μ 4 (by decide) id (fun _ => rfl) rfl ?_⟩
        intro j
        rcases fin4_cases j with rfl | rfl | rfl | rfl
        · change -((1 : K) * 1 + 0 * 1 + 0 * 1 + 0 * 1) ≠ 0 ↔ _
          rw [mul_one, zero_mul, add_zero, add_zero, add_zero]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero one_ne_zero⟩
        · change -((1 : K) * 1 + 0 * (-1) + 0 * 1 + 0 * 1) ≠ 0 ↔ _
          rw [mul_one, zero_mul, zero_mul, add_zero, add_zero, add_zero]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero one_ne_zero⟩
        · change -((1 : K) * three + 0 * 1 + 0 * three + 0 * three) ≠ 0 ↔ _
          rw [one_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero h3⟩
        · change -((1 : K) * 1 + 0 * 1 + 0 * (-1) + 0 * 1) ≠ 0 ↔ _
          rw [mul_one, zero_mul, zero_mul, add_zero, add_zero, add_zero]
          exact ⟨fun _ => by decide, fun _ => neg_ne_zero_of_ne_zero one_ne_zero⟩
    rcases hex with ⟨P, Q, hNB, hiso⟩
    exact ⟨P, Q, hNB, graphIso_trans hiso hk⟩

theorem sameGraphFamily_B1_B2 (h2 : (two : K) ≠ 0) (h3 : (three : K) ≠ 0) :
    SameGraphFamily (Ω_B1 (K := K)) (Ω_B2 (K := K)) :=
  fun G => (inGraphFamily_B1_iff h2 G).trans (inGraphFamily_B2_iff h2 h3 G).symm

/-! ### Reductive radical separation: `𝔐(B₁) = 0` vs `𝔐(B₂) ≠ 0` -/

theorem reductiveRadical_trivial_B1 (h2 : (two : K) ≠ 0) :
    ∀ x : Fin 5 → K, InReductiveRadical (Ω_B1 (K := K)) x → x = vecZero 5 := by
  -- Maximal ideal M₁ = { x | x 4 = 0 } (codimension 1)
  let M1 : (Fin 5 → K) → Prop := fun x => x f5_4 = 0
  have hM1 : IsMaximalIdeal (Ω_B1 (K := K)) M1 := by
    refine ⟨⟨⟨rfl, ?_, ?_, ?_⟩, stdBasis f5_4, fun h => one_ne_zero h⟩, ?_⟩
    · intro a b ha hb; unfold M1 vecAdd; rw [ha, hb, add_zero]
    · intro c a ha; unfold M1 vecSmul; rw [ha, mul_zero]
    · intro a b _; unfold M1 evoMul
      rw [sumFin_congr (g := fun _ => 0) (fun j => by change a j * b j * 0 = 0; exact mul_zero _)]
      exact sumFin_zero 5
    · intro I hI hsub
      by_cases hall : ∀ x, I x → M1 x
      · exact Or.inl hall
      · right
        have hex : ∃ y, I y ∧ y f5_4 ≠ 0 := by
          apply Classical.byContradiction
          intro hno; apply hall; intro x hx
          exact Classical.byContradiction (fun hne => hno ⟨x, hx, hne⟩)
        rcases hex with ⟨y, hIy, hy4⟩
        intro x
        let c := x f5_4 * finv (y f5_4)
        let z := vecAdd x (vecSmul (-c) y)
        have hzM1 : M1 z := by
          unfold M1 z vecAdd vecSmul
          rw [neg_mul, mul_assoc (x f5_4) (finv (y f5_4)) (y f5_4), inv_mul_cancel hy4, mul_one,
              add_right_neg]
        have hx_eq : x = vecAdd z (vecSmul c y) := by
          funext i; unfold z vecAdd vecSmul
          rw [add_assoc, neg_mul, add_left_neg, add_zero]
        rw [hx_eq]
        exact hI.2.1 z (vecSmul c y) (hsub z hzM1) (hI.2.2.1 c y hIy)
  -- Maximal ideal M₂ = { x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 } (since B₁/M₂ ≅ A₃ is simple!)
  let M2 : (Fin 5 → K) → Prop := fun x =>
    x f5_0 = 0 ∧ x f5_1 = 0 ∧ x f5_2 = 0 ∧ x f5_3 = 0
  have hM2 : IsMaximalIdeal (Ω_B1 (K := K)) M2 := by
    refine ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩, stdBasis f5_0, fun h => one_ne_zero h.1⟩, ?_⟩
    · intro a b ha hb
      exact ⟨by unfold vecAdd; rw [ha.1, hb.1, add_zero],
             by unfold vecAdd; rw [ha.2.1, hb.2.1, add_zero],
             by unfold vecAdd; rw [ha.2.2.1, hb.2.2.1, add_zero],
             by unfold vecAdd; rw [ha.2.2.2, hb.2.2.2, add_zero]⟩
    · intro c a ha
      exact ⟨by unfold vecSmul; rw [ha.1, mul_zero],
             by unfold vecSmul; rw [ha.2.1, mul_zero],
             by unfold vecSmul; rw [ha.2.2.1, mul_zero],
             by unfold vecSmul; rw [ha.2.2.2, mul_zero]⟩
    · intro a b ha
      have hzero : evoMul (Ω_B1 (K := K)) a b = vecZero 5 := by
        funext i; unfold evoMul vecZero; rw [sumFin_5]
        have h4 : (Ω_B1 (K := K)) i f5_4 = 0 := Ω_B1_c4 i
        change a f5_0 * b f5_0 * Ω_B1 i f5_0 + a f5_1 * b f5_1 * Ω_B1 i f5_1 +
               a f5_2 * b f5_2 * Ω_B1 i f5_2 + a f5_3 * b f5_3 * Ω_B1 i f5_3 +
               a f5_4 * b f5_4 * Ω_B1 i f5_4 = 0
        rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, h4, zero_mul, zero_mul, zero_mul, zero_mul,
            zero_mul, zero_mul, zero_mul, zero_mul, mul_zero,
            add_zero, add_zero, add_zero, add_zero]
      rw [hzero]; exact ⟨rfl, rfl, rfl, rfl⟩
    · intro I hI hsub
      by_cases hall : ∀ x, I x → M2 x
      · exact Or.inl hall
      · right
        have hex : ∃ y, I y ∧ (y f5_0 ≠ 0 ∨ y f5_1 ≠ 0 ∨ y f5_2 ≠ 0 ∨ y f5_3 ≠ 0) := by
          apply Classical.byContradiction
          intro hno; apply hall; intro x hx
          refine ⟨Classical.byContradiction (fun h => hno ⟨x, hx, Or.inl h⟩),
                  Classical.byContradiction (fun h => hno ⟨x, hx, Or.inr (Or.inl h)⟩),
                  Classical.byContradiction (fun h => hno ⟨x, hx, Or.inr (Or.inr (Or.inl h))⟩),
                  Classical.byContradiction (fun h => hno ⟨x, hx, Or.inr (Or.inr (Or.inr h))⟩)⟩
        rcases hex with ⟨y, hIy, hy⟩
        -- Helper: if some z ∈ I has z j ≠ 0 (j < 4), then col Ω_B1 j ∈ I!
        have hcol_in : ∀ (z : Fin 5 → K) (j : Fin 5), I z → z j ≠ 0 → I (col (Ω_B1 (K := K)) j) := by
          intro z j hIz hzj
          have h1 := hI.2.2.1 (finv (z j)) _ (hI.2.2.2 z (stdBasis j) hIz)
          have heq : vecSmul (finv (z j)) (evoMul (Ω_B1 (K := K)) z (stdBasis j)) = col Ω_B1 j := by
            funext i; unfold vecSmul col; rw [evoMul_stdBasis_right, ← mul_assoc, inv_mul_cancel hzj, one_mul]
          rw [heq] at h1; exact h1
        have hcol_nz : ∀ (j r : Fin 5), j.val < 4 → r.val < 4 → col (Ω_B1 (K := K)) j r ≠ 0 := by
          intro j r hj hr; unfold col Ω_B1; simp only [hr, hj, and_self, ite_true]
          split; · exact neg_ne_zero_of_ne_zero one_ne_zero
          · exact one_ne_zero
        have hall_cols : I (col (Ω_B1 (K := K)) f5_0) ∧ I (col (Ω_B1 (K := K)) f5_1) ∧
                         I (col (Ω_B1 (K := K)) f5_2) ∧ I (col (Ω_B1 (K := K)) f5_3) := by
          have hex_j : ∃ j : Fin 5, j.val < 4 ∧ I (col (Ω_B1 (K := K)) j) := by
            rcases hy with h0 | h1 | h2 | h3
            · exact ⟨f5_0, by decide, hcol_in y f5_0 hIy h0⟩
            · exact ⟨f5_1, by decide, hcol_in y f5_1 hIy h1⟩
            · exact ⟨f5_2, by decide, hcol_in y f5_2 hIy h2⟩
            · exact ⟨f5_3, by decide, hcol_in y f5_3 hIy h3⟩
          rcases hex_j with ⟨j, hj, hIj⟩
          exact ⟨hcol_in _ f5_0 hIj (hcol_nz j f5_0 hj (by decide)),
                 hcol_in _ f5_1 hIj (hcol_nz j f5_1 hj (by decide)),
                 hcol_in _ f5_2 hIj (hcol_nz j f5_2 hj (by decide)),
                 hcol_in _ f5_3 hIj (hcol_nz j f5_3 hj (by decide))⟩
        -- Since A₃ is perfect, every vector x with x 4 = 0 is a linear combination of the 4 columns, hence in I!
        intro x
        rcases isPerfect_A3 h2 (fun i : Fin 4 => x ⟨i.val, by omega⟩) with ⟨c, hc⟩
        let xtop := vecAdd (vecAdd (vecAdd (vecSmul (c f4_0) (col (Ω_B1 (K := K)) f5_0))
                                           (vecSmul (c f4_1) (col (Ω_B1 (K := K)) f5_1)))
                                   (vecSmul (c f4_2) (col (Ω_B1 (K := K)) f5_2)))
                           (vecSmul (c f4_3) (col (Ω_B1 (K := K)) f5_3))
        have hxtopI : I xtop :=
          hI.2.1 _ _ (hI.2.1 _ _ (hI.2.1 _ _ (hI.2.2.1 _ _ hall_cols.1) (hI.2.2.1 _ _ hall_cols.2.1))
            (hI.2.2.1 _ _ hall_cols.2.2.1)) (hI.2.2.1 _ _ hall_cols.2.2.2)
        have hx_eq : x = vecAdd xtop (vecSmul (x f5_4) (stdBasis f5_4)) := by
          funext i
          rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
          · have h0 := hc f4_0; rw [sumFin_4] at h0
            change x f5_0 = (c f4_0 * Ω_A3 f4_0 f4_0 + c f4_1 * Ω_A3 f4_0 f4_1 +
                             c f4_2 * Ω_A3 f4_0 f4_2 + c f4_3 * Ω_A3 f4_0 f4_3) + x f5_4 * 0
            rw [mul_zero, add_zero]; exact h0
          · have h1 := hc f4_1; rw [sumFin_4] at h1
            change x f5_1 = (c f4_0 * Ω_A3 f4_1 f4_0 + c f4_1 * Ω_A3 f4_1 f4_1 +
                             c f4_2 * Ω_A3 f4_1 f4_2 + c f4_3 * Ω_A3 f4_1 f4_3) + x f5_4 * 0
            rw [mul_zero, add_zero]; exact h1
          · have h2' := hc f4_2; rw [sumFin_4] at h2'
            change x f5_2 = (c f4_0 * Ω_A3 f4_2 f4_0 + c f4_1 * Ω_A3 f4_2 f4_1 +
                             c f4_2 * Ω_A3 f4_2 f4_2 + c f4_3 * Ω_A3 f4_2 f4_3) + x f5_4 * 0
            rw [mul_zero, add_zero]; exact h2'
          · have h3 := hc f4_3; rw [sumFin_4] at h3
            change x f5_3 = (c f4_0 * Ω_A3 f4_3 f4_0 + c f4_1 * Ω_A3 f4_3 f4_1 +
                             c f4_2 * Ω_A3 f4_3 f4_2 + c f4_3 * Ω_A3 f4_3 f4_3) + x f5_4 * 0
            rw [mul_zero, add_zero]; exact h3
          · unfold xtop vecAdd vecSmul col stdBasis
            change x f5_4 = (c f4_0 * 0 + c f4_1 * 0 + c f4_2 * 0 + c f4_3 * 0) + x f5_4 * 1
            rw [mul_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, zero_add, mul_one]
        rw [hx_eq]
        exact hI.2.1 xtop _ hxtopI (hI.2.2.1 (x f5_4) _ (hsub (stdBasis f5_4) ⟨rfl, rfl, rfl, rfl⟩))
  -- Now any x ∈ 𝔐(B₁) lies in M₁ ∩ M₂ = {0}!
  intro x hx
  have hx1 : M1 x := hx M1 hM1
  have hx2 : M2 x := hx M2 hM2
  funext i
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · exact hx2.1
  · exact hx2.2.1
  · exact hx2.2.2.1
  · exact hx2.2.2.2
  · exact hx1

theorem reductiveRadical_nontrivial_B2 (h3 : (three : K) ≠ 0) :
    ∃ x : Fin 5 → K, x ≠ vecZero 5 ∧ InReductiveRadical (Ω_B2 (K := K)) x := by
  -- Witness: col Ω_B2 f5_0 = (1, 1, 1, 1, 0) lies in EVERY maximal ideal of B₂!
  refine ⟨col (Ω_B2 (K := K)) f5_0, fun h => one_ne_zero (congrFun h f5_0), fun M hM => ?_⟩
  -- Every maximal ideal M of B₂ must contain some y with (y 0, y 1, y 2, y 3) ≠ 0.
  -- Otherwise M ⊆ K e₅ ⊊ { v | v 0 = v 3 } (which is a proper ideal containing B₂² + K e₅!), contradicting maximality!
  have hex : ∃ y, M y ∧ (y f5_0 ≠ 0 ∨ y f5_1 ≠ 0 ∨ y f5_2 ≠ 0 ∨ y f5_3 ≠ 0) := by
    apply Classical.byContradiction
    intro hno
    -- Proper ideal J := { v | v 0 = v 3 } strictly contains M (since M ⊆ K e₅ ⊆ J and col Ω_B2 f5_0 ∈ J \ M)
    let J : (Fin 5 → K) → Prop := fun v => v f5_0 = v f5_3
    have hJ : IsIdeal (Ω_B2 (K := K)) J := by
      refine ⟨rfl, fun a b ha hb => by unfold J vecAdd; rw [ha, hb],
              fun c a ha => by unfold J vecSmul; rw [ha],
              fun a b _ => ?_⟩
      unfold J evoMul
      exact sumFin_congr (fun j => by
        rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> rfl)
    have hMJ : ∀ v, M v → J v := by
      intro v hv
      have h0 : v f5_0 = 0 := Classical.byContradiction (fun h => hno ⟨v, hv, Or.inl h⟩)
      have h3' : v f5_3 = 0 := Classical.byContradiction (fun h => hno ⟨v, hv, Or.inr (Or.inr (Or.inr h))⟩)
      unfold J; rw [h0, h3']
    rcases hM.2 J hJ hMJ with hJM | hJall
    · have h0in : M (col (Ω_B2 (K := K)) f5_0) := hJM (col (Ω_B2 (K := K)) f5_0) rfl
      exact hno ⟨col (Ω_B2 (K := K)) f5_0, h0in, Or.inl one_ne_zero⟩
    · exact one_ne_zero (hJall (stdBasis f5_0))
  rcases hex with ⟨y, hMy, hy⟩
  have hcol_in : ∀ (z : Fin 5 → K) (j : Fin 5), M z → z j ≠ 0 → M (col (Ω_B2 (K := K)) j) := by
    intro z j hMz hzj
    have h1 := hM.1.1.2.2.1 (finv (z j)) _ (hM.1.1.2.2.2 z (stdBasis j) hMz)
    have heq : vecSmul (finv (z j)) (evoMul (Ω_B2 (K := K)) z (stdBasis j)) = col Ω_B2 j := by
      funext i; unfold vecSmul col; rw [evoMul_stdBasis_right, ← mul_assoc, inv_mul_cancel hzj, one_mul]
    rw [heq] at h1; exact h1
  rcases hy with h0 | h1 | h2 | h3'
  · exact hcol_in y f5_0 hMy h0
  · exact hcol_in (col Ω_B2 f5_1) f5_0 (hcol_in y f5_1 hMy h1) one_ne_zero
  · exact hcol_in (col Ω_B2 f5_2) f5_0 (hcol_in y f5_2 hMy h2) h3
  · exact hcol_in (col Ω_B2 f5_3) f5_0 (hcol_in y f5_3 hMy h3') one_ne_zero

end Counterexample5D

/-! ## Section 7: Complete Master Summary Theorem for Question 17 (q:radicals) -/

section MasterTheorem
variable {K : Type u} [Field K]

/-- Complete resolution of Question 17 (`q:radicals`, arXiv:2610.22248):
    1. Single-natural-basis detectable properties (for all `n` and all fields `K`):
       zero annihilator, triviality of the absorption radical, von Neumann regularity, unitality.
    2. Neither single-basis nor family-of-all-graphs detectable (for all fields `K` with `char ≠ 2`):
       perfection (regularity), semiprimeness, primeness, triviality of the prime/Baer radical,
       solvability / existence of non-zero solvable ideals, and existence of non-zero nilpotent ideals.
    3. Strictly among non-perfect evolution algebras (for all fields `K` with `char ≠ 2, 3`):
       triviality of the reductive radical `𝔐(A)` is also detectable from neither a single basis
       nor the family of all graphs. -/
theorem question17_complete_resolution (h2 : (two : K) ≠ 0) (h3 : (three : K) ≠ 0) :
    -- (1) Single-basis detectable properties (universal over all n, Ω, and natural bases):
    (∀ (n : Nat) (Ω P Q : Fin n → Fin n → K), IsNaturalBasis Ω P Q →
      (HasZeroAnnihilator Ω ↔ ∀ k, ∃ i, graphOf Ω P Q k i) ∧
      ((∀ x, InAbsorptionRadical Ω x → x = vecZero n) ↔ ∀ k, ∃ i, graphOf Ω P Q k i) ∧
      (IsVonNeumannRegular Ω ↔ ∀ k i, graphOf Ω P Q k i ↔ i = k) ∧
      (HasUnit Ω ↔ ∀ k i, graphOf Ω P Q k i ↔ i = k)) ∧
    -- (2) Neither-detectable properties via the 4D triple (A₁, A₂, A₃):
    (SameGraphFamily (Ω_A1 (K := K)) (Ω_A2 (K := K)) ∧
     SameGraphFamily (Ω_A1 (K := K)) (Ω_A3 (K := K)) ∧
     (¬ IsPerfect (Ω_A1 (K := K)) ∧ ¬ IsPerfect (Ω_A2 (K := K)) ∧ IsPerfect (Ω_A3 (K := K))) ∧
     (¬ IsSemiprime (Ω_A1 (K := K)) ∧ IsSemiprime (Ω_A2 (K := K))) ∧
     (¬ IsPrime (Ω_A1 (K := K)) ∧ IsPrime (Ω_A2 (K := K))) ∧
     ((∃ x, x ≠ vecZero 4 ∧ InPrimeRadical (Ω_A1 (K := K)) x) ∧
      (∀ x, InPrimeRadical (Ω_A2 (K := K)) x → x = vecZero 4)) ∧
     (IsSolvable2 (Ω_A1 (K := K)) ∧ HasNoNonZeroSolvableIdeal (Ω_A2 (K := K)))) ∧
    -- (3) Reductive radical neither-detectable strictly among non-perfect algebras via (B₁, B₂):
    (SameGraphFamily (Ω_B1 (K := K)) (Ω_B2 (K := K)) ∧
     ¬ IsPerfect (Ω_B1 (K := K)) ∧ ¬ IsPerfect (Ω_B2 (K := K)) ∧
     (∀ x, InReductiveRadical (Ω_B1 (K := K)) x → x = vecZero 5) ∧
     (∃ x, x ≠ vecZero 5 ∧ InReductiveRadical (Ω_B2 (K := K)) x)) := by
  refine ⟨fun n Ω P Q hNB => ⟨zeroAnnihilator_iff_noSinks Ω P Q hNB,
            absorptionRadical_trivial_iff_noSinks Ω P Q hNB,
            vonNeumannRegular_iff_isolatedLoops Ω P Q hNB,
            hasUnit_iff_isolatedLoops Ω P Q hNB⟩,
          ⟨sameGraphFamily_A1_A2 h2, sameGraphFamily_A1_A3 h2,
           ⟨not_isPerfect_A1, not_isPerfect_A2, isPerfect_A3 h2⟩,
           ⟨not_isSemiprime_A1, isSemiprime_A2 h2⟩,
           ⟨not_isPrime_A1, isPrime_A2 h2⟩,
           ⟨primeRadical_nontrivial_A1, primeRadical_trivial_A2 h2⟩,
           ⟨isSolvable2_A1, no_nonzero_solvable_ideal_A2 h2⟩⟩,
          ⟨sameGraphFamily_B1_B2 h2 h3, not_isPerfect_B1, not_isPerfect_B2,
           reductiveRadical_trivial_B1 h2, reductiveRadical_nontrivial_B2 h3⟩⟩

end MasterTheorem

end EvoQ17

#print axioms EvoQ17.question17_complete_resolution


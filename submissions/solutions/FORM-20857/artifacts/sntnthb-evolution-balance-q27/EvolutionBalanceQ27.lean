/-!
# Negative Resolution of the Balance Invariance Question (Question 27) for Degenerate Evolution Algebras

Reference: I. Kaygorodov, C. Martin Gonzalez, and A. Viruel,
"Evolution algebras: a survey of results and a list of open problems",
arXiv:2610.22248 (October 2026), Question 27 (`q:invariants`):

> "Is the balance independent of the natural basis for arbitrary (possibly degenerate)
> evolution algebras?"

We prove that the answer is **NO** over every field `K` (of arbitrary characteristic):
1. `q27_counterexample_dim3_finite_balance`: A 3-dimensional weakly connected degenerate
   evolution `K`-algebra with natural bases `B₁, B₂` whose attached graphs have balances
   `2` and `1` respectively.
2. `q27_counterexample_dim3_indecomposable_nilpotent`: A 3-dimensional indecomposable
   nilpotent (hence degenerate) evolution `K`-algebra with natural bases `B₁, B₂` whose
   attached graphs have balances `0` and `1` respectively.
3. `q27_counterexample_infinite_family_indecomposable`: For every `k ≥ 2`, a
   `(k + 2)`-dimensional indecomposable degenerate evolution `K`-algebra with natural
   bases `B₁, B₂` whose attached graphs have balances `k` and `1` respectively.
4. `q27_dim1_degenerate_invariant` and `q27_dim2_degenerate_invariant`: Sharpness of
   dimension `3` — for every 1-dimensional and every 2-dimensional degenerate evolution
   `K`-algebra, the balance is strictly independent of the choice of natural basis.

All definitions and proofs are standalone pure Lean 4 (`v4.36.0`, `Init`-only).
-/

namespace EvolutionBalanceQ27

/-! ## 1. Field Axioms and Basic Algebra -/

class Field (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

section FieldLemmas

variable {K : Type u} [Field K]

theorem add_zero (a : K) : Field.add a Field.zero = a := by
  rw [Field.add_comm, Field.zero_add]

theorem neg_add_cancel (a : K) : Field.add (Field.neg a) a = Field.zero := by
  rw [Field.add_comm, Field.add_neg_cancel]

theorem add_left_cancel {a b c : K} (h : Field.add a b = Field.add a c) : b = c := by
  have h1 := congrArg (Field.add (Field.neg a)) h
  rw [← Field.add_assoc, ← Field.add_assoc, neg_add_cancel, Field.zero_add, Field.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : Field.add a c = Field.add b c) : a = b := by
  rw [Field.add_comm a c, Field.add_comm b c] at h
  exact add_left_cancel h

theorem mul_one (a : K) : Field.mul a Field.one = a := by
  rw [Field.mul_comm, Field.one_mul]

theorem right_distrib (a b c : K) :
    Field.mul (Field.add a b) c = Field.add (Field.mul a c) (Field.mul b c) := by
  rw [Field.mul_comm, Field.left_distrib, Field.mul_comm c a, Field.mul_comm c b]

theorem mul_zero (a : K) : Field.mul a Field.zero = Field.zero := by
  have h : Field.add (Field.mul a Field.zero) (Field.mul a Field.zero) =
           Field.add (Field.mul a Field.zero) Field.zero := by
    rw [← Field.left_distrib, Field.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : Field.mul Field.zero a = Field.zero := by
  rw [Field.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : Field.add a b = Field.zero) : b = Field.neg a := by
  apply add_left_cancel (a := a)
  rw [h, Field.add_neg_cancel]

theorem neg_zero : Field.neg (Field.zero : K) = Field.zero := by
  symm
  exact neg_eq_of_add_eq_zero (Field.zero_add Field.zero)

theorem neg_neg (a : K) : Field.neg (Field.neg a) = a := by
  symm
  exact neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem mul_neg (a b : K) : Field.mul a (Field.neg b) = Field.neg (Field.mul a b) := by
  apply neg_eq_of_add_eq_zero
  rw [← Field.left_distrib, Field.add_neg_cancel, mul_zero]

theorem neg_mul (a b : K) : Field.mul (Field.neg a) b = Field.neg (Field.mul a b) := by
  rw [Field.mul_comm, mul_neg, Field.mul_comm]

theorem one_ne_zero : (Field.one : K) ≠ Field.zero :=
  fun h => Field.zero_ne_one h.symm

theorem neg_one_ne_zero : Field.neg (Field.one : K) ≠ Field.zero := by
  intro h
  have h1 : (Field.one : K) = Field.zero := by
    have := congrArg Field.neg h
    rw [neg_neg, neg_zero] at this
    exact this
  exact one_ne_zero h1

theorem inv_mul_cancel {a : K} (ha : a ≠ Field.zero) : Field.mul (Field.inv a) a = Field.one := by
  rw [Field.mul_comm, Field.mul_inv_cancel a ha]

theorem mul_eq_zero_iff {a b : K} : Field.mul a b = Field.zero ↔ a = Field.zero ∨ b = Field.zero := by
  constructor
  · intro h
    by_cases ha : a = Field.zero
    · exact Or.inl ha
    · right
      have h1 := congrArg (Field.mul (Field.inv a)) h
      rw [← Field.mul_assoc, inv_mul_cancel ha, Field.one_mul, mul_zero] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => rw [ha, zero_mul]
    | inr hb => rw [hb, mul_zero]

theorem mul_ne_zero {a b : K} (ha : a ≠ Field.zero) (hb : b ≠ Field.zero) :
    Field.mul a b ≠ Field.zero := by
  intro h
  cases (mul_eq_zero_iff.mp h) with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

end FieldLemmas

/-- Finite field F_2 as a sanity check that `Field` is inhabited. -/
instance : Field Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg_cancel := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

/-! ## 2. Finite Helpers, Sums, Vectors, Matrices, and Evolution Algebras -/

private theorem forall_fin2 {P : Fin 2 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) : ∀ i : Fin 2, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | _ + 2 => omega

private theorem forall_fin3 {P : Fin 3 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) : ∀ i : Fin 3, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

def sumFin {K : Type u} [Field K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => Field.zero
  | n + 1, f => Field.add (sumFin n (fun i => f i.castSucc)) (f (Fin.last n))

section SumFinLemmas

variable {K : Type u} [Field K]

theorem sumFin_one (f : Fin 1 → K) : sumFin 1 f = f ⟨0, by omega⟩ := by
  simp only [sumFin, Field.zero_add]
  rfl

theorem sumFin_two (f : Fin 2 → K) :
    sumFin 2 f = Field.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
  simp only [sumFin, Field.zero_add]
  rfl

theorem sumFin_three (f : Fin 3 → K) :
    sumFin 3 f = Field.add (Field.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩) := by
  simp only [sumFin, Field.zero_add]
  rfl

theorem sumFin_zero (n : Nat) (f : Fin n → K) (hf : ∀ i, f i = Field.zero) :
    sumFin n f = Field.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m), Field.zero_add]

theorem sumFin_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem sumFin_add (n : Nat) (f g : Fin n → K) :
    sumFin n (fun i => Field.add (f i) (g i)) = Field.add (sumFin n f) (sumFin n g) := by
  induction n with
  | zero =>
    simp only [sumFin]
    rw [Field.zero_add]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Field.add_assoc, ← Field.add_assoc (sumFin m (fun i => g i.castSucc)),
        Field.add_comm (sumFin m (fun i => g i.castSucc)) (f (Fin.last m)),
        Field.add_assoc, Field.add_assoc]

theorem sumFin_single {n : Nat} (j : Fin n) (f : Fin n → K) (hf : ∀ i, i ≠ j → f i = Field.zero) :
    sumFin n f = f j := by
  induction n with
  | zero => exact j.elim0
  | succ m ih =>
    simp only [sumFin]
    by_cases hj : j = Fin.last m
    · subst hj
      have h0 : sumFin m (fun i => f i.castSucc) = Field.zero := by
        apply sumFin_zero
        intro i
        apply hf i.castSucc
        intro heq
        have hlt := i.isLt
        have : i.val = m := congrArg Fin.val heq
        omega
      rw [h0, Field.zero_add]
    · have hlt : j.val < m := by
        have h1 := j.isLt
        have h2 : j.val ≠ m := fun hv => hj (Fin.ext hv)
        omega
      let j' : Fin m := ⟨j.val, hlt⟩
      have hj' : j'.castSucc = j := Fin.ext rfl
      have hlast : f (Fin.last m) = Field.zero := hf (Fin.last m) (Ne.symm hj)
      rw [hlast, add_zero]
      have hrec := ih j' (fun i => f i.castSucc) (fun i hi => by
        apply hf i.castSucc
        intro heq
        apply hi
        have hv : i.castSucc.val = j.val := congrArg Fin.val heq
        exact Fin.ext hv)
      rw [hrec, hj']

theorem sumFin_pair {n : Nat} (j₁ j₂ : Fin n) (hne : j₁ ≠ j₂) (f : Fin n → K)
    (hf : ∀ i, i ≠ j₁ → i ≠ j₂ → f i = Field.zero) :
    sumFin n f = Field.add (f j₁) (f j₂) := by
  let f₁ : Fin n → K := fun i => if i = j₁ then f j₁ else Field.zero
  let f₂ : Fin n → K := fun i => if i = j₂ then f j₂ else Field.zero
  have hsplit : ∀ i, f i = Field.add (f₁ i) (f₂ i) := by
    intro i
    by_cases h1 : i = j₁
    · subst h1
      simp only [f₁, f₂, ↓reduceIte, hne, add_zero]
    · by_cases h2 : i = j₂
      · subst h2
        simp only [f₁, f₂, h1, ↓reduceIte, Field.zero_add]
      · simp only [f₁, f₂, h1, h2, ↓reduceIte, Field.zero_add]
        exact hf i h1 h2
  rw [sumFin_congr hsplit, sumFin_add]
  have s1 : sumFin n f₁ = f j₁ := by
    rw [sumFin_single j₁ f₁ (fun i hi => by simp only [f₁, hi, ↓reduceIte])]
    simp only [f₁, ↓reduceIte]
  have s2 : sumFin n f₂ = f j₂ := by
    rw [sumFin_single j₂ f₂ (fun i hi => by simp only [f₂, hi, ↓reduceIte])]
    simp only [f₂, ↓reduceIte]
  rw [s1, s2]

end SumFinLemmas

abbrev Vec (K : Type u) (n : Nat) := Fin n → K
abbrev Mat (K : Type u) (n : Nat) := Fin n → Fin n → K

def vecZero {K : Type u} [Field K] {n : Nat} : Vec K n := fun _ => Field.zero

def vecAdd {K : Type u} [Field K] {n : Nat} (x y : Vec K n) : Vec K n :=
  fun i => Field.add (x i) (y i)

def vecSmul {K : Type u} [Field K] {n : Nat} (c : K) (x : Vec K n) : Vec K n :=
  fun i => Field.mul c (x i)

def stdBasis {K : Type u} [Field K] {n : Nat} (i : Fin n) : Vec K n :=
  fun j => if j = i then Field.one else Field.zero

def idMat {K : Type u} [Field K] {n : Nat} : Mat K n :=
  fun i j => if i = j then Field.one else Field.zero

def matMul {K : Type u} [Field K] {n : Nat} (A B : Mat K n) : Mat K n :=
  fun i j => sumFin n (fun r => Field.mul (A i r) (B r j))

/-- Evolution algebra multiplication on `K^n` defined by structure matrix `M`:
    `e_i * e_j = 0` for `i ≠ j` and `e_i^2 = ∑_k M_{i,k} e_k`. -/
def evoMul {K : Type u} [Field K] {n : Nat} (M : Mat K n) (x y : Vec K n) : Vec K n :=
  fun k => sumFin n (fun i => Field.mul (Field.mul (x i) (y i)) (M i k))

/-- Invertibility of a change-of-basis matrix `P` with explicit inverse `Pinv`. -/
def IsInvertible {K : Type u} [Field K] {n : Nat} (P Pinv : Mat K n) : Prop :=
  matMul P Pinv = idMat ∧ matMul Pinv P = idMat

/-- A matrix `P` (whose rows are the new basis vectors `f_i = ∑_r P_{i,r} e_r`)
    defines a natural basis of the evolution algebra `(K^n, evoMul M)` with
    new structure matrix `M'` when:
    1. `P` is invertible (with inverse `Pinv`),
    2. `f_i * f_j = 0` for all `i ≠ j`, and
    3. `f_i^2 = ∑_j M'_{i,j} f_j` for all `i`. -/
structure NaturalBasisChange {K : Type u} [Field K] {n : Nat} (M : Mat K n) where
  P : Mat K n
  Pinv : Mat K n
  M' : Mat K n
  inv : IsInvertible P Pinv
  ortho : ∀ i j : Fin n, i ≠ j → evoMul M (P i) (P j) = vecZero
  sq_eq : ∀ i s : Fin n,
    evoMul M (P i) (P i) s = sumFin n (fun j => Field.mul (M' i j) (P j s))

/-- The standard basis `P = I` is always a natural basis with structure matrix `M`. -/
def stdNaturalBasis {K : Type u} [Field K] {n : Nat} (M : Mat K n) : NaturalBasisChange M where
  P := idMat
  Pinv := idMat
  M' := M
  inv := by
    constructor <;> funext i j <;> simp only [matMul, idMat]
    · rw [sumFin_single i _ (fun r hr => by
            have hne : i ≠ r := Ne.symm hr
            simp only [hne, ↓reduceIte, zero_mul])]
      simp only [↓reduceIte, Field.one_mul]
    · rw [sumFin_single i _ (fun r hr => by
            have hne : i ≠ r := Ne.symm hr
            simp only [hne, ↓reduceIte, zero_mul])]
      simp only [↓reduceIte, Field.one_mul]
  ortho := by
    intro i j hij
    funext k
    simp only [evoMul, idMat, vecZero]
    apply sumFin_zero
    intro r
    by_cases hri : i = r
    · subst hri
      have hne : j ≠ i := Ne.symm hij
      simp only [↓reduceIte, hne, mul_zero, zero_mul]
    · simp only [hri, ↓reduceIte, zero_mul]
  sq_eq := by
    intro i s
    simp only [evoMul, idMat]
    rw [sumFin_single i _ (fun r hr => by
          have hne : i ≠ r := Ne.symm hr
          simp only [hne, ↓reduceIte, zero_mul])]
    rw [sumFin_single s _ (fun j hj => by
          simp only [hj, ↓reduceIte, mul_zero])]
    simp only [↓reduceIte, Field.one_mul, mul_one]

/-- An evolution algebra is degenerate if some natural basis vector squares to zero. -/
def IsDegenerate {K : Type u} [Field K] {n : Nat} (M : Mat K n) : Prop :=
  ∃ i : Fin n, ∀ j : Fin n, M i j = Field.zero

/-- Ideal of the evolution algebra `(K^n, evoMul M)`. -/
structure IsIdeal {K : Type u} [Field K] {n : Nat} (M : Mat K n) (I : Vec K n → Prop) : Prop where
  zero_mem : I vecZero
  add_mem : ∀ x y, I x → I y → I (vecAdd x y)
  smul_mem : ∀ c x, I x → I (vecSmul c x)
  mul_mem : ∀ x y, I x → I (evoMul M x y)

/-- Direct sum decomposition `K^n = I ⊕ J`. -/
structure IsDirectSum {K : Type u} [Field K] {n : Nat} (I J : Vec K n → Prop) : Prop where
  span : ∀ x : Vec K n, ∃ u v : Vec K n, I u ∧ J v ∧ x = vecAdd u v
  disjoint : ∀ x : Vec K n, I x → J x → x = vecZero

/-- An evolution algebra is indecomposable if it has no nontrivial direct-sum
    decomposition into two ideals. -/
def IsIndecomposable {K : Type u} [Field K] {n : Nat} (M : Mat K n) : Prop :=
  ∀ I J : Vec K n → Prop,
    IsIdeal M I → IsIdeal M J → IsDirectSum I J →
    (∀ x, I x → x = vecZero) ∨ (∀ x, J x → x = vecZero)

/-! ## 3. Attached Directed Graph and Balance -/

/-- Attached directed graph `Γ(A, B)`: edge `i → j` iff `M_{i,j} ≠ 0`. -/
def graphOf {K : Type u} [Field K] {n : Nat} (M : Mat K n) : Fin n → Fin n → Prop :=
  fun i j => M i j ≠ Field.zero

/-- A single undirected step along a directed edge: `+1` forward, `-1` backward. -/
inductive Step {n : Nat} (E : Fin n → Fin n → Prop) : Fin n → Fin n → Int → Prop where
  | fwd {u v : Fin n} : E u v → Step E u v 1
  | bwd {u v : Fin n} : E v u → Step E u v (-1)

/-- An undirected walk in `E` with accumulated signed balance `w : Int`. -/
inductive Walk {n : Nat} (E : Fin n → Fin n → Prop) : Fin n → Fin n → Int → Prop where
  | nil (u : Fin n) : Walk E u u 0
  | cons {u v t : Fin n} {d w : Int} : Step E u v d → Walk E v t w → Walk E u t (d + w)

/-- `b : Nat` occurs as the balance `|w|` of a closed undirected walk in `E`. -/
def ClosedWalkBal {n : Nat} (E : Fin n → Fin n → Prop) (b : Nat) : Prop :=
  ∃ (u : Fin n) (w : Int), Walk E u u w ∧ w.natAbs = b

/-- `b : Nat` is the balance of the directed graph `E` (i.e., the greatest common divisor
    of the balances of all closed undirected walks / cycles in `E`, with `gcd ∅ = 0`). -/
def HasBalance {n : Nat} (E : Fin n → Fin n → Prop) (b : Nat) : Prop :=
  (∀ c : Nat, ClosedWalkBal E c → b ∣ c) ∧
  (∀ d : Nat, (∀ c : Nat, ClosedWalkBal E c → d ∣ c) → d ∣ b)

theorem nat_dvd_antisymm {a b : Nat} (h1 : a ∣ b) (h2 : b ∣ a) : a = b := by
  rcases h1 with ⟨k, rfl⟩
  rcases h2 with ⟨m, hm⟩
  by_cases ha : a = 0
  · subst ha; simp
  · have hkm : k * m = 1 := by
      have h3 : a * (k * m) = a * 1 := by
        rw [← Nat.mul_assoc, Nat.mul_one]
        exact hm.symm
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) h3
    have hk : k = 1 := Nat.eq_one_of_mul_eq_one_right hkm
    rw [hk, Nat.mul_one]

/-- The balance of a directed graph is uniquely determined. -/
theorem hasBalance_unique {n : Nat} {E : Fin n → Fin n → Prop} {b₁ b₂ : Nat}
    (h₁ : HasBalance E b₁) (h₂ : HasBalance E b₂) : b₁ = b₂ :=
  nat_dvd_antisymm (h₂.2 b₁ h₁.1) (h₁.2 b₂ h₂.1)

/-- Weak connectivity of a directed graph. -/
def IsWeaklyConnected {n : Nat} (E : Fin n → Fin n → Prop) : Prop :=
  ∀ u v : Fin n, ∃ w : Int, Walk E u v w

/-! ### Grading Lemmas for Balance Lower Bounds -/

theorem walk_mod_grading {n : Nat} {E : Fin n → Fin n → Prop} (k : Nat) (ℓ : Fin n → Int)
    (hℓ : ∀ u v, E u v → (ℓ v - ℓ u - 1) % (k : Int) = 0)
    {u v : Fin n} {w : Int} (hw : Walk E u v w) :
    (ℓ v - ℓ u - w) % (k : Int) = 0 := by
  induction hw with
  | nil u =>
    have h0 : ℓ u - ℓ u - 0 = 0 := by omega
    rw [h0]
    exact Int.zero_emod (k : Int)
  | @cons a b c d w hs _ ih =>
    have hstep : (ℓ b - ℓ a - d) % (k : Int) = 0 := by
      cases hs with
      | fwd h => exact hℓ a b h
      | bwd h =>
        have hba := hℓ b a h
        have hneg : ℓ b - ℓ a - (-1) = -(ℓ a - ℓ b - 1) := by omega
        rw [hneg]
        obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hba
        apply Int.emod_eq_zero_of_dvd
        exact ⟨-q, by rw [hq, Int.mul_neg]⟩
    have hsum : ℓ c - ℓ a - (d + w) = (ℓ b - ℓ a - d) + (ℓ c - ℓ b - w) := by omega
    rw [hsum]
    obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hstep
    obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero ih
    apply Int.emod_eq_zero_of_dvd
    exact ⟨q1 + q2, by rw [hq1, hq2, Int.mul_add]⟩

theorem closedWalk_dvd_of_mod_grading {n : Nat} {E : Fin n → Fin n → Prop} (k : Nat) (ℓ : Fin n → Int)
    (hℓ : ∀ u v, E u v → (ℓ v - ℓ u - 1) % (k : Int) = 0)
    {c : Nat} (hc : ClosedWalkBal E c) : k ∣ c := by
  rcases hc with ⟨u, w, hw, rfl⟩
  have hmod := walk_mod_grading k ℓ hℓ hw
  have hneg : ℓ u - ℓ u - w = -w := by omega
  rw [hneg] at hmod
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
  have hwdvd : (k : Int) ∣ w := ⟨-q, by rw [Int.mul_neg]; omega⟩
  exact Int.ofNat_dvd_left.mp hwdvd

theorem walk_int_grading {n : Nat} {E : Fin n → Fin n → Prop} (ℓ : Fin n → Int)
    (hℓ : ∀ u v, E u v → ℓ v - ℓ u = 1)
    {u v : Fin n} {w : Int} (hw : Walk E u v w) :
    ℓ v - ℓ u = w := by
  induction hw with
  | nil u => omega
  | @cons a b c d w hs _ ih =>
    cases hs with
    | fwd h => have := hℓ a b h; omega
    | bwd h => have := hℓ b a h; omega

theorem hasBalance_zero_of_int_grading {n : Nat} {E : Fin n → Fin n → Prop} (ℓ : Fin n → Int)
    (hℓ : ∀ u v, E u v → ℓ v - ℓ u = 1) : HasBalance E 0 := by
  constructor
  · intro c hc
    rcases hc with ⟨u, w, hw, rfl⟩
    have := walk_int_grading ℓ hℓ hw
    have hw0 : w = 0 := by omega
    subst hw0
    exact Nat.dvd_refl 0
  · intro d _
    exact Nat.dvd_zero d

theorem hasBalance_one_of_walk {n : Nat} {E : Fin n → Fin n → Prop}
    (h : ClosedWalkBal E 1) : HasBalance E 1 := by
  constructor
  · intro c _; exact Nat.one_dvd c
  · intro d hd; exact hd 1 h

theorem closedWalkBal_one_of_triangle {n : Nat} {E : Fin n → Fin n → Prop}
    {u v t : Fin n} (huv : E u v) (hvt : E v t) (hut : E u t) :
    ClosedWalkBal E 1 := by
  refine ⟨u, 1 + (1 + (-1 + 0)), ?_, by decide⟩
  exact Walk.cons (Step.fwd huv)
    (Walk.cons (Step.fwd hvt)
      (Walk.cons (Step.bwd hut) (Walk.nil u)))

theorem closedWalkBal_one_of_loop {n : Nat} {E : Fin n → Fin n → Prop}
    {u : Fin n} (huu : E u u) : ClosedWalkBal E 1 := by
  refine ⟨u, 1 + 0, Walk.cons (Step.fwd huu) (Walk.nil u), by decide⟩

/-! ## 4. Theorem 1: 3-Dimensional Weakly Connected Counterexample (Balance 2 vs 1) -/

section CounterexampleDim3Finite

variable {K : Type u} [Field K]

/-- Structure matrix of `A₁` in natural basis `B₁`:
    `e₀² = e₁ + e₂`, `e₁² = e₀`, `e₂² = 0`. -/
def matA1 : Mat K 3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => Field.one
  | 0, 2 => Field.one
  | 1, 0 => Field.one
  | _, _ => Field.zero

/-- Change-of-basis matrix `P` for `B₂`: `f₀ = e₀ + e₂`, `f₁ = e₁`, `f₂ = e₂`. -/
def matP1 : Mat K 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Field.one
  | 0, 2 => Field.one
  | 1, 1 => Field.one
  | 2, 2 => Field.one
  | _, _ => Field.zero

/-- Inverse change-of-basis matrix `P⁻¹`: `e₀ = f₀ - f₂`, `e₁ = f₁`, `e₂ = f₂`. -/
def matP1Inv : Mat K 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Field.one
  | 0, 2 => Field.neg Field.one
  | 1, 1 => Field.one
  | 2, 2 => Field.one
  | _, _ => Field.zero

/-- Structure matrix of `A₁` in natural basis `B₂`:
    `f₀² = f₁ + f₂`, `f₁² = f₀ - f₂`, `f₂² = 0`. -/
def matA1' : Mat K 3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => Field.one
  | 0, 2 => Field.one
  | 1, 0 => Field.one
  | 1, 2 => Field.neg Field.one
  | _, _ => Field.zero

def basisChangeA1 : NaturalBasisChange (matA1 (K := K)) where
  P := matP1
  Pinv := matP1Inv
  M' := matA1'
  inv := by
    constructor
    · funext i j
      revert j; refine forall_fin3 ?_ ?_ ?_ <;> (revert i; refine forall_fin3 ?_ ?_ ?_) <;>
        simp [matMul, sumFin_three, matP1, matP1Inv, idMat,
              Field.zero_add, add_zero, Field.one_mul, mul_one, mul_zero, zero_mul,
              Field.add_neg_cancel, neg_add_cancel]
    · funext i j
      revert j; refine forall_fin3 ?_ ?_ ?_ <;> (revert i; refine forall_fin3 ?_ ?_ ?_) <;>
        simp [matMul, sumFin_three, matP1, matP1Inv, idMat,
              Field.zero_add, add_zero, Field.one_mul, mul_one, mul_zero, zero_mul,
              Field.add_neg_cancel, neg_add_cancel]
  ortho := by
    intro i j hij
    funext k
    revert hij; revert j; refine forall_fin3 ?_ ?_ ?_ <;> (revert i; refine forall_fin3 ?_ ?_ ?_)
    all_goals
      intro hij
      first
      | exact absurd rfl hij
      | (revert k; refine forall_fin3 ?_ ?_ ?_ <;>
          simp [evoMul, sumFin_three, matA1, matP1, vecZero,
                Field.zero_add, add_zero, Field.one_mul, mul_one, mul_zero, zero_mul])
  sq_eq := by
    intro i s
    revert s; refine forall_fin3 ?_ ?_ ?_ <;> (revert i; refine forall_fin3 ?_ ?_ ?_) <;>
      simp [evoMul, sumFin_three, matA1, matP1, matA1',
            Field.zero_add, add_zero, Field.one_mul, mul_one, mul_zero, zero_mul,
            Field.add_neg_cancel, neg_add_cancel]

theorem matA1_degenerate : IsDegenerate (matA1 (K := K)) :=
  ⟨⟨2, by omega⟩, forall_fin3 rfl rfl rfl⟩

theorem matA1_graph_connected : IsWeaklyConnected (graphOf (matA1 (K := K))) := by
  have e01 : graphOf (matA1 (K := K)) ⟨0, by omega⟩ ⟨1, by omega⟩ := one_ne_zero
  have e02 : graphOf (matA1 (K := K)) ⟨0, by omega⟩ ⟨2, by omega⟩ := one_ne_zero
  intro u v
  revert v; refine forall_fin3 ?_ ?_ ?_ <;> (revert u; refine forall_fin3 ?_ ?_ ?_)
  · exact ⟨0, Walk.nil _⟩
  · exact ⟨-1 + 0, Walk.cons (Step.bwd e01) (Walk.nil _)⟩
  · exact ⟨-1 + 0, Walk.cons (Step.bwd e02) (Walk.nil _)⟩
  · exact ⟨1 + 0, Walk.cons (Step.fwd e01) (Walk.nil _)⟩
  · exact ⟨0, Walk.nil _⟩
  · exact ⟨-1 + (1 + 0), Walk.cons (Step.bwd e02) (Walk.cons (Step.fwd e01) (Walk.nil _))⟩
  · exact ⟨1 + 0, Walk.cons (Step.fwd e02) (Walk.nil _)⟩
  · exact ⟨-1 + (1 + 0), Walk.cons (Step.bwd e01) (Walk.cons (Step.fwd e02) (Walk.nil _))⟩
  · exact ⟨0, Walk.nil _⟩

theorem matA1_balance_two : HasBalance (graphOf (matA1 (K := K))) 2 := by
  constructor
  · intro c hc
    let ℓ : Fin 3 → Int := fun i => if i.val = 0 then 0 else 1
    apply closedWalk_dvd_of_mod_grading 2 ℓ _ hc
    intro u v huv
    revert huv; revert v; refine forall_fin3 ?_ ?_ ?_ <;> (revert u; refine forall_fin3 ?_ ?_ ?_)
    all_goals
      intro huv
      first
      | (exfalso; exact huv rfl)
      | (simp only [ℓ]; decide)
  · intro d hd
    have e01 : graphOf (matA1 (K := K)) ⟨0, by omega⟩ ⟨1, by omega⟩ := one_ne_zero
    have e10 : graphOf (matA1 (K := K)) ⟨1, by omega⟩ ⟨0, by omega⟩ := one_ne_zero
    have h2 : ClosedWalkBal (graphOf (matA1 (K := K))) 2 :=
      ⟨⟨0, by omega⟩, 1 + (1 + 0),
        Walk.cons (Step.fwd e01) (Walk.cons (Step.fwd e10) (Walk.nil _)), by decide⟩
    exact hd 2 h2

theorem matA1'_balance_one : HasBalance (graphOf (matA1' (K := K))) 1 := by
  apply hasBalance_one_of_walk
  exact closedWalkBal_one_of_triangle (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩) (t := ⟨2, by omega⟩)
    (by simp [graphOf, matA1']; exact one_ne_zero)
    (by simp [graphOf, matA1']; exact neg_one_ne_zero)
    (by simp [graphOf, matA1']; exact one_ne_zero)

/-- Main Theorem 1: Over every field `K`, there exists a 3-dimensional weakly connected
    degenerate evolution `K`-algebra having two natural bases with distinct graph
    balances `2` and `1`. -/
theorem q27_counterexample_dim3_finite_balance :
    ∃ (M : Mat K 3) (B₁ B₂ : NaturalBasisChange M) (b₁ b₂ : Nat),
      IsDegenerate M ∧
      IsWeaklyConnected (graphOf B₁.M') ∧
      HasBalance (graphOf B₁.M') b₁ ∧
      HasBalance (graphOf B₂.M') b₂ ∧
      b₁ ≠ b₂ :=
  ⟨matA1, stdNaturalBasis matA1, basisChangeA1, 2, 1,
    matA1_degenerate, matA1_graph_connected, matA1_balance_two, matA1'_balance_one, by decide⟩

end CounterexampleDim3Finite

/-! ## 5. Theorem 2: 3-Dimensional Indecomposable Nilpotent Counterexample (Balance 0 vs 1) -/

section CounterexampleDim3Indecomposable

variable {K : Type u} [Field K]

/-- Structure matrix of `A₂` in natural basis `B₁`:
    `e₀² = e₁`, `e₁² = e₂`, `e₂² = 0` (3-dim nilpotent evolution algebra of index 5). -/
def matA2 : Mat K 3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => Field.one
  | 1, 2 => Field.one
  | _, _ => Field.zero

/-- Change-of-basis matrix `P` for `B₂`: `f₀ = e₀`, `f₁ = e₁ + e₂`, `f₂ = e₂`. -/
def matP2 : Mat K 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Field.one
  | 1, 1 => Field.one
  | 1, 2 => Field.one
  | 2, 2 => Field.one
  | _, _ => Field.zero

/-- Inverse change-of-basis matrix `P⁻¹`: `e₀ = f₀`, `e₁ = f₁ - f₂`, `e₂ = f₂`. -/
def matP2Inv : Mat K 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Field.one
  | 1, 1 => Field.one
  | 1, 2 => Field.neg Field.one
  | 2, 2 => Field.one
  | _, _ => Field.zero

/-- Structure matrix of `A₂` in natural basis `B₂`:
    `f₀² = f₁ - f₂`, `f₁² = f₂`, `f₂² = 0`. -/
def matA2' : Mat K 3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => Field.one
  | 0, 2 => Field.neg Field.one
  | 1, 2 => Field.one
  | _, _ => Field.zero

def basisChangeA2 : NaturalBasisChange (matA2 (K := K)) where
  P := matP2
  Pinv := matP2Inv
  M' := matA2'
  inv := by
    constructor
    · funext i j
      revert j; refine forall_fin3 ?_ ?_ ?_ <;> (revert i; refine forall_fin3 ?_ ?_ ?_) <;>
        simp [matMul, sumFin_three, matP2, matP2Inv, idMat,
              Field.zero_add, add_zero, Field.one_mul, mul_one, mul_zero, zero_mul,
              Field.add_neg_cancel, neg_add_cancel]
    · funext i j
      revert j; refine forall_fin3 ?_ ?_ ?_ <;> (revert i; refine forall_fin3 ?_ ?_ ?_) <;>
        simp [matMul, sumFin_three, matP2, matP2Inv, idMat,
              Field.zero_add, add_zero, Field.one_mul, mul_one, mul_zero, zero_mul,
              Field.add_neg_cancel, neg_add_cancel]
  ortho := by
    intro i j hij
    funext k
    revert hij; revert j; refine forall_fin3 ?_ ?_ ?_ <;> (revert i; refine forall_fin3 ?_ ?_ ?_)
    all_goals
      intro hij
      first
      | exact absurd rfl hij
      | (revert k; refine forall_fin3 ?_ ?_ ?_ <;>
          simp [evoMul, sumFin_three, matA2, matP2, vecZero,
                Field.zero_add, add_zero, Field.one_mul, mul_one, mul_zero, zero_mul])
  sq_eq := by
    intro i s
    revert s; refine forall_fin3 ?_ ?_ ?_ <;> (revert i; refine forall_fin3 ?_ ?_ ?_) <;>
      simp [evoMul, sumFin_three, matA2, matP2, matA2',
            Field.zero_add, add_zero, Field.one_mul, mul_one, mul_zero, zero_mul,
            Field.add_neg_cancel, neg_add_cancel]

theorem matA2_degenerate : IsDegenerate (matA2 (K := K)) :=
  ⟨⟨2, by omega⟩, forall_fin3 rfl rfl rfl⟩

theorem matA2_balance_zero : HasBalance (graphOf (matA2 (K := K))) 0 := by
  apply hasBalance_zero_of_int_grading (fun i => (i.val : Int))
  intro u v huv
  revert huv; revert v; refine forall_fin3 ?_ ?_ ?_ <;> (revert u; refine forall_fin3 ?_ ?_ ?_)
  all_goals
    intro huv
    first
    | (exfalso; exact huv rfl)
    | decide

theorem matA2'_balance_one : HasBalance (graphOf (matA2' (K := K))) 1 := by
  apply hasBalance_one_of_walk
  exact closedWalkBal_one_of_triangle (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩) (t := ⟨2, by omega⟩)
    (by simp [graphOf, matA2']; exact one_ne_zero)
    (by simp [graphOf, matA2']; exact one_ne_zero)
    (by simp [graphOf, matA2']; exact neg_one_ne_zero)

private theorem matA2_mul_e1 (x : Vec K 3) :
    evoMul matA2 x (stdBasis ⟨1, by omega⟩) = vecSmul (x ⟨1, by omega⟩) (stdBasis ⟨2, by omega⟩) := by
  funext k
  revert k; refine forall_fin3 ?_ ?_ ?_ <;>
    simp [evoMul, sumFin_three, matA2, stdBasis, vecSmul,
          Field.zero_add, add_zero, Field.one_mul, mul_one, mul_zero, zero_mul]

private theorem matA2_mul_e0 (x : Vec K 3) :
    evoMul matA2 x (stdBasis ⟨0, by omega⟩) = vecSmul (x ⟨0, by omega⟩) (stdBasis ⟨1, by omega⟩) := by
  funext k
  revert k; refine forall_fin3 ?_ ?_ ?_ <;>
    simp [evoMul, sumFin_three, matA2, stdBasis, vecSmul,
          Field.zero_add, add_zero, Field.one_mul, mul_one, mul_zero, zero_mul]

/-- `A₂` is indecomposable as a direct sum of ideals over every field `K`. -/
theorem matA2_indecomposable : IsIndecomposable (matA2 (K := K)) := by
  intro I J hI hJ hDS
  have h_e2_in : I (stdBasis ⟨2, by omega⟩) ∨ J (stdBasis ⟨2, by omega⟩) := by
    obtain ⟨u, v, hu, hv, heq⟩ := hDS.span (stdBasis ⟨1, by omega⟩)
    have hsum : Field.add (u ⟨1, by omega⟩) (v ⟨1, by omega⟩) = Field.one := by
      have h1 := congrFun heq ⟨1, by omega⟩
      simp only [stdBasis, vecAdd, ↓reduceIte] at h1
      exact h1.symm
    by_cases hu1 : u ⟨1, by omega⟩ = Field.zero
    · right
      have hv1 : v ⟨1, by omega⟩ = Field.one := by
        rw [hu1, Field.zero_add] at hsum; exact hsum
      have hmem := hJ.mul_mem v (stdBasis ⟨1, by omega⟩) hv
      rw [matA2_mul_e1, hv1] at hmem
      have hsmul : vecSmul Field.one (stdBasis (K := K) (n := 3) ⟨2, by omega⟩) = stdBasis ⟨2, by omega⟩ := by
        funext k; simp only [vecSmul, Field.one_mul]
      rw [hsmul] at hmem
      exact hmem
    · left
      have hmem := hI.mul_mem u (stdBasis ⟨1, by omega⟩) hu
      rw [matA2_mul_e1] at hmem
      have hsmul := hI.smul_mem (Field.inv (u ⟨1, by omega⟩)) _ hmem
      have hsimpl : vecSmul (Field.inv (u ⟨1, by omega⟩))
          (vecSmul (u ⟨1, by omega⟩) (stdBasis (K := K) (n := 3) ⟨2, by omega⟩)) =
          stdBasis ⟨2, by omega⟩ := by
        funext k; simp only [vecSmul, ← Field.mul_assoc, inv_mul_cancel hu1, Field.one_mul]
      rw [hsimpl] at hsmul
      exact hsmul
  have vanish_of_e2 : ∀ (A B : Vec K 3 → Prop),
      IsIdeal matA2 A → IsIdeal matA2 B →
      (∀ x, A x → B x → x = vecZero) →
      A (stdBasis ⟨2, by omega⟩) → (∀ x, B x → x = vecZero) := by
    intro A B hA hB hdisj he2A x hxB
    have hx1 : x ⟨1, by omega⟩ = Field.zero := by
      by_cases h1 : x ⟨1, by omega⟩ = Field.zero
      · exact h1
      · exfalso
        have hmem := hB.mul_mem x (stdBasis ⟨1, by omega⟩) hxB
        rw [matA2_mul_e1] at hmem
        have hsmul := hB.smul_mem (Field.inv (x ⟨1, by omega⟩)) _ hmem
        have he2B : B (stdBasis ⟨2, by omega⟩) := by
          have : vecSmul (Field.inv (x ⟨1, by omega⟩))
              (vecSmul (x ⟨1, by omega⟩) (stdBasis (K := K) (n := 3) ⟨2, by omega⟩)) =
              stdBasis ⟨2, by omega⟩ := by
            funext k; simp only [vecSmul, ← Field.mul_assoc, inv_mul_cancel h1, Field.one_mul]
          rw [this] at hsmul; exact hsmul
        have hz := hdisj _ he2A he2B
        have h2 := congrFun hz ⟨2, by omega⟩
        simp only [stdBasis, vecZero, ↓reduceIte] at h2
        exact one_ne_zero h2
    have hx0 : x ⟨0, by omega⟩ = Field.zero := by
      by_cases h0 : x ⟨0, by omega⟩ = Field.zero
      · exact h0
      · exfalso
        have hmem := hB.mul_mem x (stdBasis ⟨0, by omega⟩) hxB
        rw [matA2_mul_e0] at hmem
        have hsmul := hB.smul_mem (Field.inv (x ⟨0, by omega⟩)) _ hmem
        have he1B : B (stdBasis ⟨1, by omega⟩) := by
          have : vecSmul (Field.inv (x ⟨0, by omega⟩))
              (vecSmul (x ⟨0, by omega⟩) (stdBasis (K := K) (n := 3) ⟨1, by omega⟩)) =
              stdBasis ⟨1, by omega⟩ := by
            funext k; simp only [vecSmul, ← Field.mul_assoc, inv_mul_cancel h0, Field.one_mul]
          rw [this] at hsmul; exact hsmul
        have he2B' := hB.mul_mem _ (stdBasis ⟨1, by omega⟩) he1B
        rw [matA2_mul_e1] at he2B'
        have he2B : B (stdBasis ⟨2, by omega⟩) := by
          have : vecSmul (stdBasis (K := K) (n := 3) ⟨1, by omega⟩ ⟨1, by omega⟩)
              (stdBasis (K := K) (n := 3) ⟨2, by omega⟩) = stdBasis ⟨2, by omega⟩ := by
            funext k; simp only [vecSmul, stdBasis, ↓reduceIte, Field.one_mul]
          rw [this] at he2B'; exact he2B'
        have hz := hdisj _ he2A he2B
        have h2 := congrFun hz ⟨2, by omega⟩
        simp only [stdBasis, vecZero, ↓reduceIte] at h2
        exact one_ne_zero h2
    have hx_eq : x = vecSmul (x ⟨2, by omega⟩) (stdBasis ⟨2, by omega⟩) := by
      funext k
      revert k; refine forall_fin3 ?_ ?_ ?_
      · simp [vecSmul, stdBasis, mul_zero]; exact hx0
      · simp [vecSmul, stdBasis, mul_zero]; exact hx1
      · simp [vecSmul, stdBasis, mul_one]
    have hxA : A x := by
      rw [hx_eq]
      exact hA.smul_mem (x ⟨2, by omega⟩) _ he2A
    exact hdisj x hxA hxB
  cases h_e2_in with
  | inl he2I =>
    exact Or.inr (vanish_of_e2 I J hI hJ hDS.disjoint he2I)
  | inr he2J =>
    exact Or.inl (vanish_of_e2 J I hJ hI (fun x hxJ hxI => hDS.disjoint x hxI hxJ) he2J)

/-- Main Theorem 2: Over every field `K`, there exists a 3-dimensional indecomposable
    degenerate (nilpotent) evolution `K`-algebra with natural bases whose attached graphs
    have balances `0` and `1`. -/
theorem q27_counterexample_dim3_indecomposable_nilpotent :
    ∃ (M : Mat K 3) (B₁ B₂ : NaturalBasisChange M) (b₁ b₂ : Nat),
      IsDegenerate M ∧
      IsIndecomposable M ∧
      HasBalance (graphOf B₁.M') b₁ ∧
      HasBalance (graphOf B₂.M') b₂ ∧
      b₁ ≠ b₂ :=
  ⟨matA2, stdNaturalBasis matA2, basisChangeA2, 0, 1,
    matA2_degenerate, matA2_indecomposable, matA2_balance_zero, matA2'_balance_one, by decide⟩

end CounterexampleDim3Indecomposable

/-! ## 6. Theorem 3: Infinite Family of `(k+2)`-Dimensional Indecomposable Counterexamples (Balance `k` vs `1`) -/

section CounterexampleInfiniteFamily

variable {K : Type u} [Field K]

/-- For `k ≥ 2`, the `(k + 2)`-dimensional evolution algebra `A^(k)`:
    - `e_i² = e_{i+1}` for `0 ≤ i < k - 1`,
    - `e_{k-1}² = e_0 + e_k`,
    - `e_k² = e_{k+1}`,
    - `e_{k+1}² = 0`. -/
def matAk (k : Nat) : Mat K (k + 2) := fun i j =>
  if i.val + 1 < k then
    if j.val = i.val + 1 then Field.one else Field.zero
  else if i.val + 1 = k then
    if j.val = 0 ∨ j.val = k then Field.one else Field.zero
  else if i.val = k then
    if j.val = k + 1 then Field.one else Field.zero
  else
    Field.zero

/-- Change-of-basis matrix `P` for `A^(k)`:
    `f_i = e_i + e_{k+1}` for `i < k`, and `f_i = e_i` for `i ≥ k`. -/
def matPk (k : Nat) : Mat K (k + 2) := fun i j =>
  if i = j then Field.one
  else if i.val < k ∧ j.val = k + 1 then Field.one
  else Field.zero

/-- Inverse change-of-basis matrix `P⁻¹` for `A^(k)`:
    `e_i = f_i - f_{k+1}` for `i < k`, and `e_i = f_i` for `i ≥ k`. -/
def matPkInv (k : Nat) : Mat K (k + 2) := fun i j =>
  if i = j then Field.one
  else if i.val < k ∧ j.val = k + 1 then Field.neg Field.one
  else Field.zero

/-- Structure matrix of `A^(k)` in basis `B₂`:
    - `f_i² = f_{i+1} - f_{k+1}` for `0 ≤ i < k - 1`,
    - `f_{k-1}² = f_0 + f_k - f_{k+1}`,
    - `f_k² = f_{k+1}`,
    - `f_{k+1}² = 0`. -/
def matAk' (k : Nat) : Mat K (k + 2) := fun i j =>
  if i.val + 1 < k then
    if j.val = i.val + 1 then Field.one
    else if j.val = k + 1 then Field.neg Field.one
    else Field.zero
  else if i.val + 1 = k then
    if j.val = 0 ∨ j.val = k then Field.one
    else if j.val = k + 1 then Field.neg Field.one
    else Field.zero
  else if i.val = k then
    if j.val = k + 1 then Field.one else Field.zero
  else
    Field.zero

private theorem matPk_inv (k : Nat) : IsInvertible (matPk (K := K) k) (matPkInv k) := by
  constructor
  · funext i j
    simp only [matMul, idMat]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [sumFin_single i _ (fun r hr => by
        have hri : i ≠ r := Ne.symm hr
        by_cases h1 : i.val < k ∧ r.val = k + 1
        · have h2 : ¬(r.val < k ∧ i.val = k + 1) := by omega
          simp only [matPk, matPkInv, hri, hr, ↓reduceIte, h2, mul_zero]
        · simp only [matPk, matPkInv, hri, ↓reduceIte, h1, zero_mul])]
      simp only [matPk, matPkInv, ↓reduceIte, Field.one_mul]
    · simp only [hij, ↓reduceIte]
      by_cases hjk : i.val < k ∧ j.val = k + 1
      · rw [sumFin_pair i j hij _ (fun r hri hrj => by
          have h1 : i ≠ r := Ne.symm hri
          have h3 : ¬(i.val < k ∧ r.val = k + 1) := by
            intro ⟨_, hrk⟩; exact hrj (Fin.ext (by omega))
          simp only [matPk, matPkInv, h1, h3, ↓reduceIte, zero_mul])]
        simp [matPk, matPkInv, hij, hjk, Field.one_mul, mul_one, Field.add_neg_cancel, neg_add_cancel]
      · apply sumFin_zero
        intro r
        by_cases hri : i = r
        · subst hri
          simp only [matPk, matPkInv, ↓reduceIte, hij, hjk, mul_zero]
        · by_cases h1 : i.val < k ∧ r.val = k + 1
          · have hrj : r ≠ j := fun h => hjk ⟨h1.1, by rw [← h]; exact h1.2⟩
            have h2 : ¬(r.val < k ∧ j.val = k + 1) := by omega
            simp only [matPk, matPkInv, hri, hrj, h2, ↓reduceIte, mul_zero]
          · simp only [matPk, matPkInv, hri, h1, ↓reduceIte, zero_mul]
  · funext i j
    simp only [matMul, idMat]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [sumFin_single i _ (fun r hr => by
        have hri : i ≠ r := Ne.symm hr
        by_cases h1 : i.val < k ∧ r.val = k + 1
        · have h2 : ¬(r.val < k ∧ i.val = k + 1) := by omega
          simp only [matPk, matPkInv, hri, hr, ↓reduceIte, h2, mul_zero]
        · simp only [matPk, matPkInv, hri, ↓reduceIte, h1, zero_mul])]
      simp only [matPk, matPkInv, ↓reduceIte, Field.one_mul]
    · simp only [hij, ↓reduceIte]
      by_cases hjk : i.val < k ∧ j.val = k + 1
      · rw [sumFin_pair i j hij _ (fun r hri hrj => by
          have h1 : i ≠ r := Ne.symm hri
          have h3 : ¬(i.val < k ∧ r.val = k + 1) := by
            intro ⟨_, hrk⟩; exact hrj (Fin.ext (by omega))
          simp only [matPk, matPkInv, h1, h3, ↓reduceIte, zero_mul])]
        simp [matPk, matPkInv, hij, hjk, Field.one_mul, mul_one, Field.add_neg_cancel, neg_add_cancel]
      · apply sumFin_zero
        intro r
        by_cases hri : i = r
        · subst hri
          simp only [matPk, matPkInv, ↓reduceIte, hij, hjk, mul_zero]
        · by_cases h1 : i.val < k ∧ r.val = k + 1
          · have hrj : r ≠ j := fun h => hjk ⟨h1.1, by rw [← h]; exact h1.2⟩
            have h2 : ¬(r.val < k ∧ j.val = k + 1) := by omega
            simp only [matPk, matPkInv, hri, hrj, h2, ↓reduceIte, mul_zero]
          · simp only [matPk, matPkInv, hri, h1, ↓reduceIte, zero_mul]

private theorem matAk_last_zero (k : Nat) (s : Fin (k + 2)) :
    matAk (K := K) k ⟨k + 1, by omega⟩ s = Field.zero := by
  simp only [matAk]
  have h1 : ¬(k + 1 + 1 < k) := by omega
  have h2 : ¬(k + 1 + 1 = k) := by omega
  have h3 : ¬(k + 1 = k) := by omega
  simp only [h1, h2, h3, ↓reduceIte]

private theorem evoMul_matAk_matPk_sq (k : Nat) (i s : Fin (k + 2)) :
    evoMul (matAk (K := K) k) (matPk k i) (matPk k i) s = matAk k i s := by
  simp only [evoMul]
  rw [sumFin_single i _ (fun r hr => by
    by_cases hrk : r.val = k + 1
    · have hr_eq : r = ⟨k + 1, by omega⟩ := Fin.ext hrk
      rw [hr_eq, matAk_last_zero, mul_zero]
    · have hp : matPk (K := K) k i r = Field.zero := by
        simp only [matPk]
        have hne : i ≠ r := Ne.symm hr
        have h2 : ¬(i.val < k ∧ r.val = k + 1) := fun h => hrk h.2
        simp only [hne, h2, ↓reduceIte]
      rw [hp, zero_mul, zero_mul])]
  simp only [matPk, ↓reduceIte, Field.one_mul]

def basisChangeAk (k : Nat) (hk : 2 ≤ k) : NaturalBasisChange (matAk (K := K) k) where
  P := matPk k
  Pinv := matPkInv k
  M' := matAk' k
  inv := matPk_inv k
  ortho := by
    intro i j hij
    funext s
    simp only [evoMul, vecZero]
    apply sumFin_zero
    intro r
    by_cases hrk : r.val = k + 1
    · have hr_eq : r = ⟨k + 1, by omega⟩ := Fin.ext hrk
      rw [hr_eq, matAk_last_zero, mul_zero]
    · by_cases hri : i = r
      · subst hri
        have hpj : matPk (K := K) k j i = Field.zero := by
          simp only [matPk]
          have hne : j ≠ i := Ne.symm hij
          have h2 : ¬(j.val < k ∧ i.val = k + 1) := fun h => hrk h.2
          simp only [hne, h2, ↓reduceIte]
        rw [hpj, mul_zero, zero_mul]
      · have hpi : matPk (K := K) k i r = Field.zero := by
          simp only [matPk]
          have h2 : ¬(i.val < k ∧ r.val = k + 1) := fun h => hrk h.2
          simp only [hri, h2, ↓reduceIte]
        rw [hpi, zero_mul, zero_mul]
  sq_eq := by
    intro i s
    rw [evoMul_matAk_matPk_sq]
    by_cases h1 : i.val + 1 < k
    · let j1 : Fin (k + 2) := ⟨i.val + 1, by omega⟩
      let j2 : Fin (k + 2) := ⟨k + 1, by omega⟩
      have hne : j1 ≠ j2 := fun h => by have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
      rw [sumFin_pair j1 j2 hne _ (fun j hj1 hj2 => by
        have hm : matAk' (K := K) k i j = Field.zero := by
          simp only [matAk', h1, ↓reduceIte]
          have c1 : j.val ≠ i.val + 1 := fun hv => hj1 (Fin.ext hv)
          have c2 : j.val ≠ k + 1 := fun hv => hj2 (Fin.ext hv)
          simp only [c1, c2, ↓reduceIte]
        rw [hm, zero_mul])]
      have hm1 : matAk' (K := K) k i j1 = Field.one := by
        simp only [matAk', h1, j1, ↓reduceIte]
      have hm2 : matAk' (K := K) k i j2 = Field.neg Field.one := by
        simp only [matAk', h1, j2, ↓reduceIte]
        have c1 : k + 1 ≠ i.val + 1 := by omega
        simp only [c1, ↓reduceIte]
      rw [hm1, hm2, Field.one_mul, neg_mul, Field.one_mul]
      simp only [matAk, h1, ↓reduceIte, matPk, j1, j2]
      by_cases hs1 : s.val = i.val + 1
      · have hjs : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) = s := Fin.ext hs1.symm
        have hj2s : (⟨k + 1, by omega⟩ : Fin (k + 2)) ≠ s := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hnk : ¬(k + 1 < k) := by omega
        simp [hjs, hj2s, hs1, hnk, neg_zero, add_zero]
      · by_cases hs2 : s.val = k + 1
        · have hjs : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) ≠ s := fun h => hs1 (congrArg Fin.val h).symm
          have h1c : i.val + 1 < k ∧ s.val = k + 1 := ⟨h1, hs2⟩
          have hj2s : (⟨k + 1, by omega⟩ : Fin (k + 2)) = s := Fin.ext hs2.symm
          have hne_ik : k ≠ i.val := by omega
          simp [hjs, h1c, hj2s, hs1, hne_ik, Field.add_neg_cancel]
        · have hjs : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) ≠ s := fun h => hs1 (congrArg Fin.val h).symm
          have h1c : ¬(i.val + 1 < k ∧ s.val = k + 1) := fun h => hs2 h.2
          have hj2s : (⟨k + 1, by omega⟩ : Fin (k + 2)) ≠ s := fun h => hs2 (congrArg Fin.val h).symm
          simp [hjs, h1c, hj2s, hs1, hs2, neg_zero, add_zero]
    · by_cases h2 : i.val + 1 = k
      · let f_term : Fin (k + 2) → K := fun j => Field.mul (matAk' k i j) (matPk k j s)
        let j0 : Fin (k + 2) := ⟨0, by omega⟩
        let jk : Fin (k + 2) := ⟨k, by omega⟩
        let jlast : Fin (k + 2) := ⟨k + 1, by omega⟩
        let g1 : Fin (k + 2) → K := fun j => if j = j0 then f_term j0 else Field.zero
        let g2 : Fin (k + 2) → K := fun j => if j = j0 then Field.zero else f_term j
        have hsplit : ∀ j, f_term j = Field.add (g1 j) (g2 j) := by
          intro j
          by_cases hj : j = j0
          · subst hj; simp only [g1, g2, ↓reduceIte, add_zero]
          · simp only [g1, g2, hj, ↓reduceIte, Field.zero_add]
        change matAk k i s = sumFin (k + 2) f_term
        rw [sumFin_congr hsplit, sumFin_add]
        have sg1 : sumFin (k + 2) g1 = f_term j0 := by
          rw [sumFin_single j0 g1 (fun j hj => by simp only [g1, hj, ↓reduceIte])]
          simp only [g1, ↓reduceIte]
        have hne_kl : jk ≠ jlast := fun h => by have := congrArg Fin.val h; dsimp [jk, jlast] at this; omega
        have sg2 : sumFin (k + 2) g2 = Field.add (f_term jk) (f_term jlast) := by
          rw [sumFin_pair jk jlast hne_kl g2 (fun j hjk hjl => by
            simp only [g2]
            by_cases hj0 : j = j0
            · simp only [hj0, ↓reduceIte]
            · simp only [hj0, ↓reduceIte, f_term]
              have hm : matAk' (K := K) k i j = Field.zero := by
                have c1 : ¬(j.val = 0 ∨ j.val = k) := by
                  intro hor; cases hor with
                  | inl hv => exact hj0 (Fin.ext hv)
                  | inr hv => exact hjk (Fin.ext hv)
                have c2 : j.val ≠ k + 1 := fun hv => hjl (Fin.ext hv)
                have c0 : j ≠ 0 := fun h => hj0 (Fin.ext (congrArg Fin.val h))
                have ck : j.val ≠ k := fun hv => hjk (Fin.ext hv)
                simp [matAk', h1, h2, c0, ck, c2]
              rw [hm, zero_mul])]
          have hkj0 : jk ≠ j0 := fun h => by have := congrArg Fin.val h; dsimp [jk, j0] at this; omega
          have hlj0 : jlast ≠ j0 := fun h => by have := congrArg Fin.val h; dsimp [jlast, j0] at this; omega
          simp only [g2, hkj0, hlj0, ↓reduceIte]
        rw [sg1, sg2]
        have hm0 : matAk' (K := K) k i j0 = Field.one := by
          simp [matAk', h1, h2, j0]
        have hmk : matAk' (K := K) k i jk = Field.one := by
          simp [matAk', h1, h2, jk]
        have hml : matAk' (K := K) k i jlast = Field.neg Field.one := by
          have c1 : ¬(k + 1 = 0 ∨ k + 1 = k) := by omega
          simp [matAk', h1, h2, jlast, c1]
        simp only [f_term, hm0, hmk, hml, Field.one_mul, neg_mul]
        simp only [matAk, h1, h2, ↓reduceIte, matPk, j0, jk, jlast]
        by_cases hs0 : s.val = 0
        · have hs0' : s = 0 := Fin.ext hs0
          have e0 : (⟨0, by omega⟩ : Fin (k + 2)) = s := Fin.ext hs0.symm
          have ek : (⟨k, by omega⟩ : Fin (k + 2)) ≠ s := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have el : (⟨k + 1, by omega⟩ : Fin (k + 2)) ≠ s := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hnk : ¬(k + 1 < k) := by omega
          have hk0 : k ≠ 0 := by omega
          simp [hs0', e0, ek, el, hnk, hk0, neg_zero, add_zero]
        · by_cases hsk : s.val = k
          · have hs0' : (0 : Fin (k + 2)) ≠ s := fun h => hs0 (congrArg Fin.val h).symm
            have e0 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ s := fun h => hs0 (congrArg Fin.val h).symm
            have ek : (⟨k, by omega⟩ : Fin (k + 2)) = s := Fin.ext hsk.symm
            have el : (⟨k + 1, by omega⟩ : Fin (k + 2)) ≠ s := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hsk' : s.val ≠ k + 1 := by omega
            simp [hsk, hs0', e0, ek, el, hsk', neg_zero, Field.zero_add, add_zero]
          · by_cases hsl : s.val = k + 1
            · have hor : ¬(s.val = 0 ∨ s.val = k) := by omega
              have e0 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ s := fun h => hs0 (congrArg Fin.val h).symm
              have c0 : 0 < k ∧ s.val = k + 1 := ⟨by omega, hsl⟩
              have ek : (⟨k, by omega⟩ : Fin (k + 2)) ≠ s := fun h => hsk (congrArg Fin.val h).symm
              have el : (⟨k + 1, by omega⟩ : Fin (k + 2)) = s := Fin.ext hsl.symm
              simp [hor, e0, c0, ek, el, Field.zero_add, Field.add_neg_cancel]
            · have hs0' : s ≠ 0 := fun h => hs0 (congrArg Fin.val h)
              have hs0'' : (0 : Fin (k + 2)) ≠ s := Ne.symm hs0'
              have e0 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ s := fun h => hs0 (congrArg Fin.val h).symm
              have ek : (⟨k, by omega⟩ : Fin (k + 2)) ≠ s := fun h => hsk (congrArg Fin.val h).symm
              have el : (⟨k + 1, by omega⟩ : Fin (k + 2)) ≠ s := fun h => hsl (congrArg Fin.val h).symm
              simp [hs0', hs0'', hsk, e0, ek, el, hsl, neg_zero, Field.zero_add, add_zero]
      · by_cases h3 : i.val = k
        · let jlast : Fin (k + 2) := ⟨k + 1, by omega⟩
          rw [sumFin_single jlast _ (fun j hj => by
            have hm : matAk' (K := K) k i j = Field.zero := by
              have c1 : j.val ≠ k + 1 := fun hv => hj (Fin.ext hv)
              simp [matAk', h1, h2, h3, c1]
            rw [hm, zero_mul])]
          have hml : matAk' (K := K) k i jlast = Field.one := by
            simp [matAk', h1, h2, h3, jlast]
          rw [hml, Field.one_mul]
          simp only [matAk, h1, h2, h3, ↓reduceIte, matPk, jlast]
          by_cases hsl : s.val = k + 1
          · have el : (⟨k + 1, by omega⟩ : Fin (k + 2)) = s := Fin.ext hsl.symm
            simp [el, hsl]
          · have el : (⟨k + 1, by omega⟩ : Fin (k + 2)) ≠ s := fun h => hsl (congrArg Fin.val h).symm
            simp [el, hsl]
        · simp only [matAk, h1, h2, h3, ↓reduceIte]
          symm
          apply sumFin_zero
          intro j
          simp only [matAk', h1, h2, h3, ↓reduceIte, zero_mul]

theorem matAk_degenerate (k : Nat) : IsDegenerate (matAk (K := K) k) :=
  ⟨⟨k + 1, by omega⟩, fun j => matAk_last_zero k j⟩

private theorem walk_append {n : Nat} {E : Fin n → Fin n → Prop} {a b c : Fin n} {w1 w2 : Int}
    (p1 : Walk E a b w1) (p2 : Walk E b c w2) : Walk E a c (w1 + w2) := by
  induction p1 with
  | nil u => simpa using p2
  | @cons u v t d w s _ ihp =>
    have h := Walk.cons s (ihp p2)
    have heq : d + (w + w2) = (d + w) + w2 := (Int.add_assoc d w w2).symm
    rw [heq] at h
    exact h

private theorem matAk_path (k : Nat) (hk : 2 ≤ k) :
    ∀ m (hm : m < k), Walk (graphOf (matAk (K := K) k)) ⟨0, by omega⟩ ⟨m, by omega⟩ (m : Int) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact Walk.nil ⟨0, by omega⟩
  | succ r ih =>
    intro hr
    have hprev := ih (by omega)
    have hedge : graphOf (matAk (K := K) k) ⟨r, by omega⟩ ⟨r + 1, by omega⟩ := by
      simp only [graphOf, matAk]
      have h1 : r + 1 < k := hr
      simp only [h1, ↓reduceIte]
      exact one_ne_zero
    have hstep : Walk (graphOf (matAk (K := K) k)) ⟨r, by omega⟩ ⟨r + 1, by omega⟩ 1 := by
      have := Walk.cons (Step.fwd hedge) (Walk.nil ⟨r + 1, by omega⟩)
      simpa using this
    have hcat := walk_append hprev hstep
    have heq : (r : Int) + 1 = ((r + 1 : Nat) : Int) := by omega
    rw [heq] at hcat
    exact hcat

theorem matAk_balance_k (k : Nat) (hk : 2 ≤ k) : HasBalance (graphOf (matAk (K := K) k)) k := by
  constructor
  · intro c hc
    let ℓ : Fin (k + 2) → Int := fun i =>
      if i.val < k then (i.val : Int)
      else if i.val = k then 0
      else 1
    apply closedWalk_dvd_of_mod_grading k ℓ _ hc
    intro u v huv
    simp only [graphOf, matAk] at huv
    by_cases h1 : u.val + 1 < k
    · simp only [h1, ↓reduceIte] at huv
      by_cases hv : v.val = u.val + 1
      · have hu_lt : u.val < k := by omega
        have hv_lt : v.val < k := by omega
        simp only [ℓ, hu_lt, hv_lt, ↓reduceIte]
        have : (v.val : Int) - (u.val : Int) - 1 = 0 := by omega
        rw [this]; exact Int.zero_emod _
      · simp only [hv, ↓reduceIte] at huv; exact absurd rfl huv
    · by_cases h2 : u.val + 1 = k
      · simp only [h1, h2, ↓reduceIte] at huv
        by_cases hv : v.val = 0 ∨ v.val = k
        · have hu_lt : u.val < k := by omega
          cases hv with
          | inl hv0 =>
            have hv_lt : v.val < k := by omega
            simp only [ℓ, hu_lt, hv_lt, ↓reduceIte]
            have : (v.val : Int) - (u.val : Int) - 1 = -(k : Int) := by omega
            rw [this]
            exact Int.emod_eq_zero_of_dvd ⟨-1, by rw [Int.mul_neg, Int.mul_one]⟩
          | inr hvk =>
            simp [ℓ, hu_lt, hvk]
            have : -(u.val : Int) - 1 = -(k : Int) := by omega
            rw [this]
            exact Int.emod_eq_zero_of_dvd ⟨-1, by rw [Int.mul_neg, Int.mul_one]⟩
        · exfalso
          simp [h2] at huv
          apply hv
          rcases huv.1 with h0 | hvk
          · exact Or.inl (congrArg Fin.val h0)
          · exact Or.inr hvk
      · by_cases h3 : u.val = k
        · simp [h1, h2, h3] at huv
          by_cases hv : v.val = k + 1
          · have hv_nlt : ¬(v.val < k) := by omega
            have hv_nk : ¬(v.val = k) := by omega
            simp [ℓ, hv_nlt, hv_nk, h3]
          · simp [hv] at huv
        · simp [h1, h2, h3] at huv
  · intro d hd
    have hpath := matAk_path (K := K) k hk (k - 1) (by omega)
    have hback : graphOf (matAk (K := K) k) ⟨k - 1, by omega⟩ ⟨0, by omega⟩ := by
      simp only [graphOf, matAk]
      have h1 : ¬(k - 1 + 1 < k) := by omega
      have h2 : k - 1 + 1 = k := by omega
      simp [h1, h2]
      exact one_ne_zero
    have hstep : Walk (graphOf (matAk (K := K) k)) ⟨k - 1, by omega⟩ ⟨0, by omega⟩ 1 := by
      have := Walk.cons (Step.fwd hback) (Walk.nil ⟨0, by omega⟩)
      simpa using this
    have hcycle := walk_append hpath hstep
    have hw : ((k - 1 : Nat) : Int) + 1 = (k : Int) := by omega
    rw [hw] at hcycle
    exact hd k ⟨⟨0, by omega⟩, (k : Int), hcycle, Int.natAbs_natCast k⟩

theorem matAk'_balance_one (k : Nat) (hk : 2 ≤ k) : HasBalance (graphOf (matAk' (K := K) k)) 1 := by
  apply hasBalance_one_of_walk
  have e01 : graphOf (matAk' (K := K) k) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    simp only [graphOf, matAk']
    have h1 : 0 + 1 < k := by omega
    simp only [h1, ↓reduceIte]
    exact one_ne_zero
  have e0last : graphOf (matAk' (K := K) k) ⟨0, by omega⟩ ⟨k + 1, by omega⟩ := by
    simp only [graphOf, matAk']
    have h1 : 0 + 1 < k := by omega
    have hne : k + 1 ≠ 0 + 1 := by omega
    simp only [h1, hne, ↓reduceIte]
    exact neg_one_ne_zero
  have e1last : graphOf (matAk' (K := K) k) ⟨1, by omega⟩ ⟨k + 1, by omega⟩ := by
    simp only [graphOf, matAk']
    by_cases hk2 : k = 2
    · subst hk2
      have h1 : ¬(1 + 1 < 2) := by omega
      have h2 : 1 + 1 = 2 := by omega
      have hne : ¬(2 + 1 = 0 ∨ 2 + 1 = 2) := by omega
      simp only [h1, h2, hne, ↓reduceIte]
      exact neg_one_ne_zero
    · have h1 : 1 + 1 < k := by omega
      have hne : k + 1 ≠ 1 + 1 := by omega
      simp only [h1, hne, ↓reduceIte]
      exact neg_one_ne_zero
  exact closedWalkBal_one_of_triangle e01 e1last e0last

private theorem evoMul_stdBasis {n : Nat} (M : Mat K n) (x : Vec K n) (j : Fin n) :
    evoMul M x (stdBasis j) = vecSmul (x j) (M j) := by
  funext s
  simp only [evoMul, vecSmul]
  rw [sumFin_single j _ (fun i hi => by
    simp only [stdBasis, hi, ↓reduceIte, mul_zero, zero_mul])]
  simp only [stdBasis, ↓reduceIte, mul_one]

/-- `A^(k)` is indecomposable as a direct sum of ideals for every `k ≥ 2` and every field `K`. -/
theorem matAk_indecomposable (k : Nat) (hk : 2 ≤ k) : IsIndecomposable (matAk (K := K) k) := by
  intro I J hI hJ hDS
  let eLast : Vec K (k + 2) := stdBasis ⟨k + 1, by omega⟩
  let ek : Vec K (k + 2) := stdBasis ⟨k, by omega⟩
  have hrow_k : matAk (K := K) k ⟨k, by omega⟩ = eLast := by
    funext s
    simp only [matAk, eLast, stdBasis]
    have h1 : ¬(k + 1 < k) := by omega
    have h2 : ¬(k + 1 = k) := by omega
    simp only [h1, h2, ↓reduceIte]
    by_cases hs : s.val = k + 1
    · have hse : s = ⟨k + 1, by omega⟩ := Fin.ext hs
      simp only [hs, hse, ↓reduceIte]
    · have hse : s ≠ ⟨k + 1, by omega⟩ := fun h => hs (congrArg Fin.val h)
      simp only [hs, hse, ↓reduceIte]
  have h_elast_in : I eLast ∨ J eLast := by
    obtain ⟨u, v, hu, hv, heq⟩ := hDS.span ek
    have hsum : Field.add (u ⟨k, by omega⟩) (v ⟨k, by omega⟩) = Field.one := by
      have h1 := congrFun heq ⟨k, by omega⟩
      simp only [ek, stdBasis, vecAdd, ↓reduceIte] at h1
      exact h1.symm
    by_cases huk : u ⟨k, by omega⟩ = Field.zero
    · right
      have hvk : v ⟨k, by omega⟩ = Field.one := by
        rw [huk, Field.zero_add] at hsum; exact hsum
      have hmem := hJ.mul_mem v ek hv
      rw [evoMul_stdBasis, hrow_k, hvk] at hmem
      have : vecSmul Field.one eLast = eLast := by funext s; simp only [vecSmul, Field.one_mul]
      rw [this] at hmem; exact hmem
    · left
      have hmem := hI.mul_mem u ek hu
      rw [evoMul_stdBasis, hrow_k] at hmem
      have hsmul := hI.smul_mem (Field.inv (u ⟨k, by omega⟩)) _ hmem
      have : vecSmul (Field.inv (u ⟨k, by omega⟩)) (vecSmul (u ⟨k, by omega⟩) eLast) = eLast := by
        funext s; simp only [vecSmul, ← Field.mul_assoc, inv_mul_cancel huk, Field.one_mul]
      rw [this] at hsmul; exact hsmul
  have vanish_of_elast : ∀ (A B : Vec K (k + 2) → Prop),
      IsIdeal (matAk k) A → IsIdeal (matAk k) B →
      (∀ x, A x → B x → x = vecZero) →
      A eLast → (∀ x, B x → x = vecZero) := by
    intro A B hA hB hdisj helastA
    have hxk : ∀ x, B x → x ⟨k, by omega⟩ = Field.zero := by
      intro x hxB
      by_cases h0 : x ⟨k, by omega⟩ = Field.zero
      · exact h0
      · exfalso
        have hmem := hB.mul_mem x ek hxB
        rw [evoMul_stdBasis, hrow_k] at hmem
        have hsmul := hB.smul_mem (Field.inv (x ⟨k, by omega⟩)) _ hmem
        have helastB : B eLast := by
          have : vecSmul (Field.inv (x ⟨k, by omega⟩)) (vecSmul (x ⟨k, by omega⟩) eLast) = eLast := by
            funext s; simp only [vecSmul, ← Field.mul_assoc, inv_mul_cancel h0, Field.one_mul]
          rw [this] at hsmul; exact hsmul
        have hz := hdisj eLast helastA helastB
        have h1 := congrFun hz ⟨k + 1, by omega⟩
        simp only [eLast, stdBasis, vecZero, ↓reduceIte] at h1
        exact one_ne_zero h1
    have hxkm1 : ∀ x, B x → x ⟨k - 1, by omega⟩ = Field.zero := by
      intro x hxB
      by_cases h0 : x ⟨k - 1, by omega⟩ = Field.zero
      · exact h0
      · exfalso
        have hmem := hB.mul_mem x (stdBasis ⟨k - 1, by omega⟩) hxB
        rw [evoMul_stdBasis] at hmem
        have hzk := hxk _ hmem
        simp only [vecSmul, matAk] at hzk
        have c1 : ¬(k - 1 + 1 < k) := by omega
        have c2 : k - 1 + 1 = k := by omega
        simp [c1, c2, mul_one] at hzk
        exact h0 hzk
    have hx_down : ∀ d : Nat, ∀ (hd : d ≤ k - 1), ∀ x, B x → x ⟨k - 1 - d, by omega⟩ = Field.zero := by
      intro d
      induction d with
      | zero =>
        intro _ x hxB
        exact hxkm1 x hxB
      | succ d' ih =>
        intro hd x hxB
        by_cases h0 : x ⟨k - 1 - (d' + 1), by omega⟩ = Field.zero
        · exact h0
        · exfalso
          have hmem := hB.mul_mem x (stdBasis ⟨k - 1 - (d' + 1), by omega⟩) hxB
          rw [evoMul_stdBasis] at hmem
          have hznext := ih (by omega) _ hmem
          simp only [vecSmul, matAk] at hznext
          have c1 : k - 1 - (d' + 1) + 1 < k := by omega
          have c2 : k - 1 - d' = k - 1 - (d' + 1) + 1 := by omega
          simp only [c1, c2, ↓reduceIte, mul_one] at hznext
          exact h0 hznext
    intro x hxB
    have hx_eq : x = vecSmul (x ⟨k + 1, by omega⟩) eLast := by
      funext j
      by_cases hj : j.val = k + 1
      · have hje : j = ⟨k + 1, by omega⟩ := Fin.ext hj
        rw [hje]
        simp only [vecSmul, eLast, stdBasis, ↓reduceIte, mul_one]
      · have hne : j ≠ ⟨k + 1, by omega⟩ := fun h => hj (congrArg Fin.val h)
        simp only [vecSmul, eLast, stdBasis, hne, ↓reduceIte, mul_zero]
        by_cases hjk : j.val = k
        · have hje : j = ⟨k, by omega⟩ := Fin.ext hjk
          rw [hje]; exact hxk x hxB
        · have hjlt : j.val < k + 2 := j.isLt
          have hje : j = ⟨k - 1 - (k - 1 - j.val), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hje]; exact hx_down (k - 1 - j.val) (by omega) x hxB
    have hxA : A x := by
      rw [hx_eq]
      exact hA.smul_mem (x ⟨k + 1, by omega⟩) eLast helastA
    exact hdisj x hxA hxB
  cases h_elast_in with
  | inl hI' => exact Or.inr (vanish_of_elast I J hI hJ hDS.disjoint hI')
  | inr hJ' => exact Or.inl (vanish_of_elast J I hJ hI (fun x hxJ hxI => hDS.disjoint x hxI hxJ) hJ')

/-- Main Theorem 3: For every field `K` and every `k ≥ 2`, there exists a
    `(k + 2)`-dimensional indecomposable degenerate evolution `K`-algebra having
    two natural bases whose attached graphs have balances `k` and `1`. -/
theorem q27_counterexample_infinite_family_indecomposable (k : Nat) (hk : 2 ≤ k) :
    ∃ (M : Mat K (k + 2)) (B₁ B₂ : NaturalBasisChange M) (b₁ b₂ : Nat),
      IsDegenerate M ∧
      IsIndecomposable M ∧
      HasBalance (graphOf B₁.M') b₁ ∧
      HasBalance (graphOf B₂.M') b₂ ∧
      b₁ = k ∧ b₂ = 1 ∧ b₁ ≠ b₂ :=
  ⟨matAk k, stdNaturalBasis (matAk k), basisChangeAk k hk, k, 1,
    matAk_degenerate k, matAk_indecomposable k hk,
    matAk_balance_k k hk, matAk'_balance_one k hk, rfl, rfl, by omega⟩

end CounterexampleInfiniteFamily

/-! ## 7. Theorem 4: Sharpness of Dimension 3 (Invariance for Degenerate Algebras in Dim ≤ 2) -/

section SharpnessDimLe2

variable {K : Type u} [Field K]

/-- Every 1-dimensional degenerate evolution algebra is zero, so its balance is `0`
    in every natural basis. -/
theorem q27_dim1_degenerate_invariant (M : Mat K 1) (hdeg : IsDegenerate M)
    (B : NaturalBasisChange M) : HasBalance (graphOf B.M') 0 := by
  have hM0 : ∀ i j : Fin 1, M i j = Field.zero := by
    rcases hdeg with ⟨i₀, hi₀⟩
    intro i j
    have : i = i₀ := Fin.ext (by omega)
    rw [this]; exact hi₀ j
  have hM'0 : ∀ i j : Fin 1, B.M' i j = Field.zero := by
    intro i j
    have hsq := B.sq_eq i ⟨0, by omega⟩
    have hlhs : evoMul M (B.P i) (B.P i) ⟨0, by omega⟩ = Field.zero := by
      simp only [evoMul, sumFin_one, hM0, mul_zero]
    rw [hlhs, sumFin_one] at hsq
    have hp0 : B.P ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ Field.zero := by
      intro h0
      have hinv := congrFun (congrFun B.inv.1 ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [matMul, sumFin_one, idMat, ↓reduceIte] at hinv
      rw [h0, zero_mul] at hinv
      exact Field.zero_ne_one hinv
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hj]
    cases mul_eq_zero_iff.mp hsq.symm with
    | inl h => exact h
    | inr h => exact absurd h hp0
  apply hasBalance_zero_of_int_grading (fun _ => 0)
  intro u v huv
  exact absurd (hM'0 u v) huv

private theorem inv2_upper {P Pinv : Mat K 2} (hinv : IsInvertible P Pinv)
    (h10 : P ⟨1, by omega⟩ ⟨0, by omega⟩ = Field.zero) :
    P ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ Field.zero ∧ P ⟨1, by omega⟩ ⟨1, by omega⟩ ≠ Field.zero := by
  constructor
  · intro h00
    have h := congrFun (congrFun hinv.2 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp only [matMul, sumFin_two, idMat, ↓reduceIte] at h
    rw [h00, h10, mul_zero, mul_zero, Field.zero_add] at h
    exact Field.zero_ne_one h
  · intro h11
    have h := congrFun (congrFun hinv.1 ⟨1, by omega⟩) ⟨1, by omega⟩
    simp only [matMul, sumFin_two, idMat, ↓reduceIte] at h
    rw [h10, h11, zero_mul, zero_mul, Field.zero_add] at h
    exact Field.zero_ne_one h

private theorem inv2_swap {P Pinv : Mat K 2} (hinv : IsInvertible P Pinv)
    (h00 : P ⟨0, by omega⟩ ⟨0, by omega⟩ = Field.zero) :
    P ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ Field.zero ∧ P ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ Field.zero := by
  constructor
  · intro h10
    have h := congrFun (congrFun hinv.2 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp only [matMul, sumFin_two, idMat, ↓reduceIte] at h
    rw [h00, h10, mul_zero, mul_zero, Field.zero_add] at h
    exact Field.zero_ne_one h
  · intro h01
    have h := congrFun (congrFun hinv.1 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp only [matMul, sumFin_two, idMat, ↓reduceIte] at h
    rw [h00, h01, zero_mul, zero_mul, Field.zero_add] at h
    exact Field.zero_ne_one h

private theorem dim2_row1_zero_balance (M : Mat K 2)
    (hrow1 : ∀ j : Fin 2, M ⟨1, by omega⟩ j = Field.zero)
    (B : NaturalBasisChange M) :
    (M ⟨0, by omega⟩ ⟨0, by omega⟩ = Field.zero → HasBalance (graphOf B.M') 0) ∧
    (M ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ Field.zero → HasBalance (graphOf B.M') 1) := by
  let i0 : Fin 2 := ⟨0, by omega⟩
  let i1 : Fin 2 := ⟨1, by omega⟩
  have hevo : ∀ (x y : Vec K 2) (s : Fin 2),
      evoMul M x y s = Field.mul (Field.mul (x i0) (y i0)) (M i0 s) := by
    intro x y s
    simp only [evoMul, sumFin_two]
    rw [hrow1 s, mul_zero, add_zero]
  by_cases hM0 : M i0 i0 = Field.zero ∧ M i0 i1 = Field.zero
  · constructor
    · intro _
      apply hasBalance_zero_of_int_grading (fun _ => 0)
      intro u v huv
      exfalso
      have h0 : ∀ s, sumFin 2 (fun j => Field.mul (B.M' u j) (B.P j s)) = Field.zero := by
        intro s
        rw [← B.sq_eq u s, hevo]
        revert s; refine forall_fin2 ?_ ?_
        · rw [hM0.1, mul_zero]
        · rw [hM0.2, mul_zero]
      have hmul : sumFin 2 (fun s => Field.mul (sumFin 2 (fun j => Field.mul (B.M' u j) (B.P j s))) (B.Pinv s v)) = Field.zero := by
        apply sumFin_zero; intro s; rw [h0 s, zero_mul]
      have hpinv : ∀ j, Field.add (Field.mul (B.P j i0) (B.Pinv i0 v)) (Field.mul (B.P j i1) (B.Pinv i1 v)) = idMat j v := by
        intro j
        have h := congrFun (congrFun B.inv.1 j) v
        simp only [matMul, sumFin_two] at h
        exact h
      simp only [sumFin_two] at hmul
      have hswap : Field.add
          (Field.mul (Field.add (Field.mul (B.M' u i0) (B.P i0 i0)) (Field.mul (B.M' u i1) (B.P i1 i0))) (B.Pinv i0 v))
          (Field.mul (Field.add (Field.mul (B.M' u i0) (B.P i0 i1)) (Field.mul (B.M' u i1) (B.P i1 i1))) (B.Pinv i1 v))
        = Field.add
          (Field.mul (B.M' u i0) (Field.add (Field.mul (B.P i0 i0) (B.Pinv i0 v)) (Field.mul (B.P i0 i1) (B.Pinv i1 v))))
          (Field.mul (B.M' u i1) (Field.add (Field.mul (B.P i1 i0) (B.Pinv i0 v)) (Field.mul (B.P i1 i1) (B.Pinv i1 v)))) := by
        simp only [right_distrib, Field.left_distrib, Field.mul_assoc]
        rw [Field.add_assoc, ← Field.add_assoc (Field.mul (B.M' u i1) (Field.mul (B.P i1 i0) (B.Pinv i0 v))),
            Field.add_comm (Field.mul (B.M' u i1) (Field.mul (B.P i1 i0) (B.Pinv i0 v))),
            Field.add_assoc, ← Field.add_assoc]
      rw [hswap, hpinv i0, hpinv i1] at hmul
      clear hpinv hswap
      revert huv hmul; revert v; refine forall_fin2 ?_ ?_
      · intro huv hmul
        simp [idMat, i0, i1, mul_one, mul_zero, add_zero] at hmul
        exact huv hmul
      · intro huv hmul
        simp [idMat, i0, i1, mul_one, mul_zero, Field.zero_add] at hmul
        exact huv hmul
    · intro hne; exact absurd hM0.1 hne
  · have hprod : Field.mul (B.P i0 i0) (B.P i1 i0) = Field.zero := by
      have horth := B.ortho i0 i1 (by decide)
      by_cases ha : M i0 i0 = Field.zero
      · have hb : M i0 i1 ≠ Field.zero := fun h => hM0 ⟨ha, h⟩
        have h1 := congrFun horth i1
        rw [hevo] at h1
        cases mul_eq_zero_iff.mp h1 with
        | inl h => exact h
        | inr h => exact absurd h hb
      · have h1 := congrFun horth i0
        rw [hevo] at h1
        cases mul_eq_zero_iff.mp h1 with
        | inl h => exact h
        | inr h => exact absurd h ha
    cases mul_eq_zero_iff.mp hprod with
    | inr h10 =>
      have ⟨hp00, hp11⟩ := inv2_upper B.inv h10
      have hM'00 : B.M' i0 i0 = Field.mul (B.P i0 i0) (M i0 i0) := by
        have h := B.sq_eq i0 i0
        rw [hevo, sumFin_two, h10, mul_zero, add_zero] at h
        have h1 := congrArg (fun z => Field.mul z (Field.inv (B.P i0 i0))) h
        rw [Field.mul_assoc (B.M' i0 i0), Field.mul_inv_cancel _ hp00, mul_one] at h1
        have hsimp : Field.mul (Field.mul (Field.mul (B.P i0 i0) (B.P i0 i0)) (M i0 i0)) (Field.inv (B.P i0 i0))
            = Field.mul (B.P i0 i0) (M i0 i0) := by
          rw [Field.mul_comm (Field.mul (B.P i0 i0) (B.P i0 i0)) (M i0 i0),
              Field.mul_assoc (M i0 i0), Field.mul_assoc (B.P i0 i0),
              Field.mul_inv_cancel _ hp00, mul_one, Field.mul_comm]
        rw [hsimp] at h1
        exact h1.symm
      have hM'10 : B.M' i1 i0 = Field.zero := by
        have h := B.sq_eq i1 i0
        rw [hevo, h10, zero_mul, zero_mul, sumFin_two, h10, mul_zero, add_zero] at h
        cases mul_eq_zero_iff.mp h.symm with
        | inl hz => exact hz
        | inr hz => exact absurd hz hp00
      have hM'11 : B.M' i1 i1 = Field.zero := by
        have h := B.sq_eq i1 i1
        rw [hevo, h10, zero_mul, zero_mul, sumFin_two, hM'10, zero_mul, Field.zero_add] at h
        cases mul_eq_zero_iff.mp h.symm with
        | inl hz => exact hz
        | inr hz => exact absurd hz hp11
      constructor
      · intro ha
        have hM'00z : B.M' i0 i0 = Field.zero := by rw [hM'00, ha, mul_zero]
        apply hasBalance_zero_of_int_grading (fun i => (i.val : Int))
        intro u v huv
        revert huv; revert v; refine forall_fin2 ?_ ?_ <;> (revert u; refine forall_fin2 ?_ ?_)
        · intro huv; exact absurd hM'00z huv
        · intro huv; exact absurd hM'10 huv
        · intro _; decide
        · intro huv; exact absurd hM'11 huv
      · intro ha
        apply hasBalance_one_of_walk
        exact closedWalkBal_one_of_loop (u := i0) (by rw [graphOf, hM'00]; exact mul_ne_zero hp00 ha)
    | inl h00 =>
      have ⟨hp10, hp01⟩ := inv2_swap B.inv h00
      have hM'11 : B.M' i1 i1 = Field.mul (B.P i1 i0) (M i0 i0) := by
        have h := B.sq_eq i1 i0
        rw [hevo, sumFin_two, h00, mul_zero, Field.zero_add] at h
        have h1 := congrArg (fun z => Field.mul z (Field.inv (B.P i1 i0))) h
        rw [Field.mul_assoc (B.M' i1 i1), Field.mul_inv_cancel _ hp10, mul_one] at h1
        have hsimp : Field.mul (Field.mul (Field.mul (B.P i1 i0) (B.P i1 i0)) (M i0 i0)) (Field.inv (B.P i1 i0))
            = Field.mul (B.P i1 i0) (M i0 i0) := by
          rw [Field.mul_comm (Field.mul (B.P i1 i0) (B.P i1 i0)) (M i0 i0),
              Field.mul_assoc (M i0 i0), Field.mul_assoc (B.P i1 i0),
              Field.mul_inv_cancel _ hp10, mul_one, Field.mul_comm]
        rw [hsimp] at h1
        exact h1.symm
      have hM'01 : B.M' i0 i1 = Field.zero := by
        have h := B.sq_eq i0 i0
        rw [hevo, h00, zero_mul, zero_mul, sumFin_two, h00, mul_zero, Field.zero_add] at h
        cases mul_eq_zero_iff.mp h.symm with
        | inl hz => exact hz
        | inr hz => exact absurd hz hp10
      have hM'00 : B.M' i0 i0 = Field.zero := by
        have h := B.sq_eq i0 i1
        rw [hevo, h00, zero_mul, zero_mul, sumFin_two, hM'01, zero_mul, add_zero] at h
        cases mul_eq_zero_iff.mp h.symm with
        | inl hz => exact hz
        | inr hz => exact absurd hz hp01
      constructor
      · intro ha
        have hM'11z : B.M' i1 i1 = Field.zero := by rw [hM'11, ha, mul_zero]
        apply hasBalance_zero_of_int_grading (fun i => if i.val = 1 then 0 else 1)
        intro u v huv
        revert huv; revert v; refine forall_fin2 ?_ ?_ <;> (revert u; refine forall_fin2 ?_ ?_)
        · intro huv; exact absurd hM'00 huv
        · intro _; decide
        · intro huv; exact absurd hM'01 huv
        · intro huv; exact absurd hM'11z huv
      · intro ha
        apply hasBalance_one_of_walk
        exact closedWalkBal_one_of_loop (u := i1) (by rw [graphOf, hM'11]; exact mul_ne_zero hp10 ha)

/-- Main Theorem 4 (Sharpness of dimension 3): For every 2-dimensional degenerate evolution
    algebra `M` over any field `K`, any two natural bases `B₁, B₂` of `M` produce attached
    graphs with the EXACT same balance. -/
theorem q27_dim2_degenerate_invariant (M : Mat K 2) (hdeg : IsDegenerate M)
    (B₁ B₂ : NaturalBasisChange M) {b₁ b₂ : Nat}
    (hb₁ : HasBalance (graphOf B₁.M') b₁) (hb₂ : HasBalance (graphOf B₂.M') b₂) :
    b₁ = b₂ := by
  rcases hdeg with ⟨⟨v, hv⟩, hi₀⟩
  match v with
  | 0 =>
    let swap : Fin 2 → Fin 2 := fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let Mswap : Mat K 2 := fun i j => M (swap i) (swap j)
    have hrow1 : ∀ j : Fin 2, Mswap ⟨1, by omega⟩ j = Field.zero := fun j => hi₀ (swap j)
    let liftB : NaturalBasisChange M → NaturalBasisChange Mswap := fun B =>
      { P := fun i j => B.P i (swap j)
        Pinv := fun i j => B.Pinv (swap i) j
        M' := B.M'
        inv := by
          constructor
          · funext i j
            have h := congrFun (congrFun B.inv.1 i) j
            simp only [matMul, sumFin_two] at h ⊢
            change Field.add (Field.mul (B.P i ⟨1, by omega⟩) (B.Pinv ⟨1, by omega⟩ j))
                             (Field.mul (B.P i ⟨0, by omega⟩) (B.Pinv ⟨0, by omega⟩ j)) = idMat i j
            rw [Field.add_comm]
            exact h
          · funext i j
            have h := congrFun (congrFun B.inv.2 (swap i)) (swap j)
            simp only [matMul, sumFin_two] at h ⊢
            rw [h]
            clear h
            revert j; refine forall_fin2 ?_ ?_ <;> (revert i; refine forall_fin2 ?_ ?_) <;> rfl
        ortho := by
          intro i j hij
          funext s
          have h := congrFun (B.ortho i j hij) (swap s)
          simp only [evoMul, sumFin_two, vecZero] at h ⊢
          change Field.add (Field.mul (Field.mul (B.P i ⟨1, by omega⟩) (B.P j ⟨1, by omega⟩)) (M ⟨1, by omega⟩ (swap s)))
                           (Field.mul (Field.mul (B.P i ⟨0, by omega⟩) (B.P j ⟨0, by omega⟩)) (M ⟨0, by omega⟩ (swap s))) = Field.zero
          rw [Field.add_comm]
          exact h
        sq_eq := by
          intro i s
          have h := B.sq_eq i (swap s)
          simp only [evoMul, sumFin_two] at h ⊢
          change Field.add (Field.mul (Field.mul (B.P i ⟨1, by omega⟩) (B.P i ⟨1, by omega⟩)) (M ⟨1, by omega⟩ (swap s)))
                           (Field.mul (Field.mul (B.P i ⟨0, by omega⟩) (B.P i ⟨0, by omega⟩)) (M ⟨0, by omega⟩ (swap s))) = _
          rw [Field.add_comm]
          exact h }
    have h1 := dim2_row1_zero_balance Mswap hrow1 (liftB B₁)
    have h2 := dim2_row1_zero_balance Mswap hrow1 (liftB B₂)
    by_cases h0 : Mswap ⟨0, by omega⟩ ⟨0, by omega⟩ = Field.zero
    · exact (hasBalance_unique hb₁ (h1.1 h0)).trans (hasBalance_unique (h2.1 h0) hb₂)
    · exact (hasBalance_unique hb₁ (h1.2 h0)).trans (hasBalance_unique (h2.2 h0) hb₂)
  | 1 =>
    have h1 := dim2_row1_zero_balance M hi₀ B₁
    have h2 := dim2_row1_zero_balance M hi₀ B₂
    by_cases h0 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = Field.zero
    · exact (hasBalance_unique hb₁ (h1.1 h0)).trans (hasBalance_unique (h2.1 h0) hb₂)
    · exact (hasBalance_unique hb₁ (h1.2 h0)).trans (hasBalance_unique (h2.2 h0) hb₂)
  | _ + 2 => omega

end SharpnessDimLe2

end EvolutionBalanceQ27

#print axioms EvolutionBalanceQ27.q27_counterexample_dim3_finite_balance
#print axioms EvolutionBalanceQ27.q27_counterexample_dim3_indecomposable_nilpotent
#print axioms EvolutionBalanceQ27.q27_counterexample_infinite_family_indecomposable
#print axioms EvolutionBalanceQ27.q27_dim1_degenerate_invariant
#print axioms EvolutionBalanceQ27.q27_dim2_degenerate_invariant

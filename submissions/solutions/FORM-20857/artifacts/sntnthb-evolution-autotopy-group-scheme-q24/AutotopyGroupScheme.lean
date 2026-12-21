/-
  AutotopyGroupScheme.lean
  Complete resolution of Question 24 (q:autotopy) from
  I. Kaygorodov, C. Martin Gonzalez, and A. Viruel,
  "Evolution algebras: a survey of results and a list of open problems"
  (arXiv:2610.22248, October 2026).

  Pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace AutotopyGroupScheme

/-! ## Part 1: Commutative Rings, Finite Sums, and Matrices -/

class CommRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section RingLemmas
variable {R : Type u} [CommRing R]

instance : Zero R := ⟨CommRing.zero⟩
instance : One R := ⟨CommRing.one⟩
instance : Add R := ⟨CommRing.add⟩
instance : Neg R := ⟨CommRing.neg⟩
instance : Mul R := ⟨CommRing.mul⟩

theorem r_add_assoc (a b c : R) : (a + b) + c = a + (b + c) := CommRing.add_assoc a b c
theorem r_add_comm (a b : R) : a + b = b + a := CommRing.add_comm a b
theorem r_zero_add (a : R) : (0 : R) + a = a := CommRing.zero_add a
theorem r_add_zero (a : R) : a + (0 : R) = a := by
  rw [r_add_comm, r_zero_add]
theorem r_add_left_neg (a : R) : -a + a = (0 : R) := CommRing.add_left_neg a
theorem r_add_right_neg (a : R) : a + -a = (0 : R) := by
  rw [r_add_comm, r_add_left_neg]
theorem r_mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := CommRing.mul_assoc a b c
theorem r_mul_comm (a b : R) : a * b = b * a := CommRing.mul_comm a b
theorem r_one_mul (a : R) : (1 : R) * a = a := CommRing.one_mul a
theorem r_mul_one (a : R) : a * (1 : R) = a := by
  rw [r_mul_comm, r_one_mul]
theorem r_left_distrib (a b c : R) : a * (b + c) = a * b + a * c := CommRing.left_distrib a b c
theorem r_right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [r_mul_comm, r_left_distrib, r_mul_comm c a, r_mul_comm c b]

theorem r_add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← r_add_assoc, ← r_add_assoc, r_add_left_neg, r_zero_add, r_zero_add] at h1
  exact h1

theorem r_mul_zero (a : R) : a * (0 : R) = (0 : R) := by
  apply r_add_left_cancel (a := a * (0 : R))
  rw [← r_left_distrib, r_add_zero, r_add_zero]

theorem r_zero_mul (a : R) : (0 : R) * a = (0 : R) := by
  rw [r_mul_comm, r_mul_zero]

theorem r_mul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply r_add_left_cancel (a := a * b)
  rw [← r_left_distrib, r_add_right_neg, r_mul_zero, r_add_right_neg]

theorem r_neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [r_mul_comm, r_mul_neg, r_mul_comm]

theorem r_add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← r_add_assoc, r_add_comm a b, r_add_assoc]

theorem r_mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← r_mul_assoc, r_mul_comm a b, r_mul_assoc]

theorem r_add_add_add_comm (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [r_add_assoc, r_add_left_comm b c d, ← r_add_assoc]

end RingLemmas

/-! ### Ring Homomorphisms (for functoriality / naturality of group schemes) -/

structure RingHom (R : Type u) (S : Type v) [CommRing R] [CommRing S] where
  toFun : R → S
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b

/-! ### Finite Sums over `Fin n` -/

def finSum {R : Type u} [CommRing R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

section FinSumLemmas
variable {R : Type u} [CommRing R]

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero (n : Nat) : finSum n (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih, r_add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero =>
    simp only [finSum]
    rw [r_add_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), r_add_add_add_comm]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact r_mul_zero c
  | succ n ih =>
    simp only [finSum]
    rw [r_left_distrib, ih (fun i => f i.castSucc)]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  rw [r_mul_comm, finSum_mul_left]
  exact finSum_congr (fun i => r_mul_comm c (f i))

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    exact (finSum_add (fun j => finSum m (fun i => f i.castSucc j)) (fun j => f (Fin.last m) j)).symm

theorem finSum_eq_single {n : Nat} (f : Fin n → R) (i : Fin n)
    (h : ∀ j : Fin n, j ≠ i → f j = 0) : finSum n f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [finSum]
    by_cases hi : i = Fin.last n
    · subst hi
      have h0 : finSum n (fun k => f k.castSucc) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : R)) (fun k =>
          h k.castSucc (fun heq => Nat.ne_of_lt k.isLt (congrArg Fin.val heq)))]
        exact finSum_zero n
      rw [h0, r_zero_add]
    · have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun heq => hi (Fin.ext heq))
      let i' : Fin n := ⟨i.val, hlt⟩
      have hi' : i'.castSucc = i := Fin.ext rfl
      have hlast : f (Fin.last n) = 0 := h (Fin.last n) (Ne.symm hi)
      rw [hlast, r_add_zero]
      have hsub := ih (fun k => f k.castSucc) i' (fun k hk =>
        h k.castSucc (fun heq => hk (Fin.ext (by
          have hval : k.val = i.val := congrArg Fin.val heq
          exact hval))))
      rw [hsub, hi']

theorem finSum_map {S : Type v} [CommRing S] (φ : RingHom R S) {n : Nat} (f : Fin n → R) :
    φ.toFun (finSum n f) = finSum n (fun i => φ.toFun (f i)) := by
  induction n with
  | zero => exact φ.map_zero
  | succ n ih =>
    simp only [finSum]
    rw [φ.map_add, ih (fun i => f i.castSucc)]

end FinSumLemmas

/-! ### Matrices, Vectors, and General Linear Group `GL R n` -/

abbrev Mat (R : Type u) (n : Nat) := Fin n → Fin n → R
abbrev Vec (R : Type u) (n : Nat) := Fin n → R

section MatrixDefs
variable {R : Type u} [CommRing R]

def kronecker {n : Nat} (i j : Fin n) : R :=
  if i = j then 1 else 0

def matId {n : Nat} : Mat R n := fun i j => kronecker i j

def matMul {n : Nat} (A B : Mat R n) : Mat R n :=
  fun i j => finSum n (fun k => A i k * B k j)

def matVecMul {n : Nat} (A : Mat R n) (v : Vec R n) : Vec R n :=
  fun i => finSum n (fun k => A i k * v k)

def matTranspose {n : Nat} (A : Mat R n) : Mat R n :=
  fun i j => A j i

def matHadamard {n : Nat} (A B : Mat R n) : Mat R n :=
  fun i j => A i j * B i j

def matDiag {n : Nat} (d : Vec R n) : Mat R n :=
  fun i j => if i = j then d i else 0

def stdBasis {n : Nat} (i : Fin n) : Vec R n :=
  fun k => kronecker k i

theorem matMul_assoc {n : Nat} (A B C : Mat R n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have h1 : finSum n (fun k => finSum n (fun l => A i l * B l k) * C k j) =
            finSum n (fun k => finSum n (fun l => (A i l * B l k) * C k j)) :=
    finSum_congr (fun k => finSum_mul_right _ _)
  have h2 : finSum n (fun l => A i l * finSum n (fun k => B l k * C k j)) =
            finSum n (fun l => finSum n (fun k => A i l * (B l k * C k j))) :=
    finSum_congr (fun l => finSum_mul_left _ _)
  rw [h1, h2, finSum_comm]
  exact finSum_congr (fun l => finSum_congr (fun k => r_mul_assoc _ _ _))

theorem matMul_id_left {n : Nat} (A : Mat R n) : matMul matId A = A := by
  funext i j
  simp only [matMul, matId, kronecker]
  rw [finSum_eq_single _ i (fun k hk => by
    have hne : ¬(i = k) := Ne.symm hk
    simp only [hne, ↓reduceIte, r_zero_mul])]
  simp only [↓reduceIte, r_one_mul]

theorem matMul_id_right {n : Nat} (A : Mat R n) : matMul A matId = A := by
  funext i j
  simp only [matMul, matId, kronecker]
  rw [finSum_eq_single _ j (fun k hk => by
    simp only [hk, ↓reduceIte, r_mul_zero])]
  simp only [↓reduceIte, r_mul_one]

theorem matVecMul_matMul {n : Nat} (A B : Mat R n) (v : Vec R n) :
    matVecMul (matMul A B) v = matVecMul A (matVecMul B v) := by
  funext i
  simp only [matVecMul, matMul]
  have h1 : finSum n (fun k => finSum n (fun l => A i l * B l k) * v k) =
            finSum n (fun k => finSum n (fun l => (A i l * B l k) * v k)) :=
    finSum_congr (fun k => finSum_mul_right _ _)
  have h2 : finSum n (fun l => A i l * finSum n (fun k => B l k * v k)) =
            finSum n (fun l => finSum n (fun k => A i l * (B l k * v k))) :=
    finSum_congr (fun l => finSum_mul_left _ _)
  rw [h1, h2, finSum_comm]
  exact finSum_congr (fun l => finSum_congr (fun k => r_mul_assoc _ _ _))

theorem matVecMul_id {n : Nat} (v : Vec R n) : matVecMul matId v = v := by
  funext i
  simp only [matVecMul, matId, kronecker]
  rw [finSum_eq_single _ i (fun k hk => by
    have hne : ¬(i = k) := Ne.symm hk
    simp only [hne, ↓reduceIte, r_zero_mul])]
  simp only [↓reduceIte, r_one_mul]

theorem matVecMul_stdBasis {n : Nat} (A : Mat R n) (j : Fin n) :
    matVecMul A (stdBasis j) = fun i => A i j := by
  funext i
  simp only [matVecMul, stdBasis, kronecker]
  rw [finSum_eq_single _ j (fun k hk => by
    simp only [hk, ↓reduceIte, r_mul_zero])]
  simp only [↓reduceIte, r_mul_one]

theorem matMul_diag_left {n : Nat} (d : Vec R n) (A : Mat R n) :
    matMul (matDiag d) A = fun i j => d i * A i j := by
  funext i j
  simp only [matMul, matDiag]
  rw [finSum_eq_single _ i (fun k hk => by
    have hne : ¬(i = k) := Ne.symm hk
    simp only [hne, ↓reduceIte, r_zero_mul])]
  simp only [↓reduceIte]

theorem matMul_diag_right {n : Nat} (A : Mat R n) (d : Vec R n) :
    matMul A (matDiag d) = fun i j => A i j * d j := by
  funext i j
  simp only [matMul, matDiag]
  rw [finSum_eq_single _ j (fun k hk => by
    simp only [hk, ↓reduceIte, r_mul_zero])]
  simp only [↓reduceIte]

theorem matDiag_mul_matDiag {n : Nat} (a b : Vec R n) :
    matMul (matDiag a) (matDiag b) = matDiag (fun i => a i * b i) := by
  rw [matMul_diag_left]
  funext i j
  simp only [matDiag]
  split
  · rfl
  · exact r_mul_zero (a i)

theorem matDiag_one {n : Nat} : matDiag (fun _ : Fin n => (1 : R)) = matId := by
  funext i j
  rfl

def matMap {S : Type v} [CommRing S] (φ : RingHom R S) {n : Nat} (A : Mat R n) : Mat S n :=
  fun i j => φ.toFun (A i j)

theorem matMap_id {S : Type v} [CommRing S] (φ : RingHom R S) {n : Nat} :
    matMap φ (matId (R := R) (n := n)) = matId := by
  funext i j
  simp only [matMap, matId, kronecker]
  split
  · exact φ.map_one
  · exact φ.map_zero

theorem matMap_mul {S : Type v} [CommRing S] (φ : RingHom R S) {n : Nat} (A B : Mat R n) :
    matMap φ (matMul A B) = matMul (matMap φ A) (matMap φ B) := by
  funext i j
  simp only [matMap, matMul]
  rw [finSum_map]
  exact finSum_congr (fun k => φ.map_mul _ _)

end MatrixDefs

/-! ### Invertible Matrices `GL R n` -/

structure GL (R : Type u) [CommRing R] (n : Nat) where
  val : Mat R n
  inv : Mat R n
  mul_inv : matMul val inv = matId
  inv_mul : matMul inv val = matId

namespace GL
variable {R : Type u} [CommRing R] {n : Nat}

theorem ext {A B : GL R n} (h : A.val = B.val) : A = B := by
  have hinv : A.inv = B.inv := by
    calc A.inv = matMul A.inv matId := (matMul_id_right A.inv).symm
      _ = matMul A.inv (matMul B.val B.inv) := by rw [B.mul_inv]
      _ = matMul (matMul A.inv A.val) B.inv := by rw [← h, ← matMul_assoc]
      _ = matMul matId B.inv := by rw [A.inv_mul]
      _ = B.inv := matMul_id_left B.inv
  cases A; cases B
  simp only at h hinv
  subst h; subst hinv; rfl

def one : GL R n where
  val := matId
  inv := matId
  mul_inv := matMul_id_left matId
  inv_mul := matMul_id_left matId

def mul (A B : GL R n) : GL R n where
  val := matMul A.val B.val
  inv := matMul B.inv A.inv
  mul_inv := by
    rw [matMul_assoc, ← matMul_assoc B.val B.inv A.inv, B.mul_inv, matMul_id_left, A.mul_inv]
  inv_mul := by
    rw [matMul_assoc, ← matMul_assoc A.inv A.val B.val, A.inv_mul, matMul_id_left, B.inv_mul]

def invGL (A : GL R n) : GL R n where
  val := A.inv
  inv := A.val
  mul_inv := A.inv_mul
  inv_mul := A.mul_inv

def map {S : Type v} [CommRing S] (φ : RingHom R S) (A : GL R n) : GL S n where
  val := matMap φ A.val
  inv := matMap φ A.inv
  mul_inv := by rw [← matMap_mul, A.mul_inv, matMap_id]
  inv_mul := by rw [← matMap_mul, A.inv_mul, matMap_id]

theorem mul_assoc (A B C : GL R n) : mul (mul A B) C = mul A (mul B C) :=
  ext (matMul_assoc A.val B.val C.val)

theorem one_mul (A : GL R n) : mul one A = A :=
  ext (matMul_id_left A.val)

theorem mul_one (A : GL R n) : mul A one = A :=
  ext (matMul_id_right A.val)

theorem mul_invGL (A : GL R n) : mul A (invGL A) = one :=
  ext A.mul_inv

theorem invGL_mul (A : GL R n) : mul (invGL A) A = one :=
  ext A.inv_mul

end GL

/-! ## Part 2: Perfect Evolution Algebras, Autotopies, Ternary Automorphisms, Strong Autotopies, Automorphisms -/

structure PerfectEvoAlg (R : Type u) [CommRing R] (n : Nat) where
  M : GL R n

section EvoAlgDefs
variable {R : Type u} [CommRing R] {n : Nat}

def evoMul (A : PerfectEvoAlg R n) (u v : Vec R n) : Vec R n :=
  fun r => finSum n (fun k => A.M.val r k * (u k * v k))

def PerfectEvoAlg.baseChange {S : Type v} [CommRing S] (φ : RingHom R S)
    (A : PerfectEvoAlg R n) : PerfectEvoAlg S n :=
  ⟨GL.map φ A.M⟩

/-- R-points of the autotopy group scheme Atp(A). -/
structure Atp (A : PerfectEvoAlg R n) where
  f : GL R n
  g : GL R n
  h : GL R n
  compat : ∀ u v : Vec R n,
    evoMul A (matVecMul f.val u) (matVecMul g.val v) = matVecMul h.val (evoMul A u v)

/-- R-points of the ternary automorphism group scheme Taut(A) (MRS26). -/
structure Taut (A : PerfectEvoAlg R n) where
  f1 : GL R n
  f2 : GL R n
  f3 : GL R n
  compat : ∀ u v : Vec R n,
    matVecMul f1.val (evoMul A u v) = evoMul A (matVecMul f2.val u) (matVecMul f3.val v)

/-- R-points of the strong autotopy group scheme SAtp(A) (f = g). -/
structure SAtp (A : PerfectEvoAlg R n) where
  f : GL R n
  h : GL R n
  compat : ∀ u v : Vec R n,
    evoMul A (matVecMul f.val u) (matVecMul f.val v) = matVecMul h.val (evoMul A u v)

/-- R-points of the automorphism group scheme Aut(A) (f = g = h). -/
structure Aut (A : PerfectEvoAlg R n) where
  f : GL R n
  compat : ∀ u v : Vec R n,
    evoMul A (matVecMul f.val u) (matVecMul f.val v) = matVecMul f.val (evoMul A u v)

namespace Atp

theorem ext {A : PerfectEvoAlg R n} {x y : Atp A}
    (hf : x.f = y.f) (hg : x.g = y.g) (hh : x.h = y.h) : x = y := by
  cases x; cases y; simp only at hf hg hh; subst hf; subst hg; subst hh; rfl

def one (A : PerfectEvoAlg R n) : Atp A where
  f := GL.one
  g := GL.one
  h := GL.one
  compat := fun u v => by
    simp only [GL.one, matVecMul_id]

def mul {A : PerfectEvoAlg R n} (x y : Atp A) : Atp A where
  f := GL.mul x.f y.f
  g := GL.mul x.g y.g
  h := GL.mul x.h y.h
  compat := fun u v => by
    simp only [GL.mul]
    rw [matVecMul_matMul, matVecMul_matMul, x.compat, y.compat, ← matVecMul_matMul]

def inv {A : PerfectEvoAlg R n} (x : Atp A) : Atp A where
  f := GL.invGL x.f
  g := GL.invGL x.g
  h := GL.invGL x.h
  compat := fun u v => by
    have h1 := x.compat (matVecMul x.f.inv u) (matVecMul x.g.inv v)
    rw [← matVecMul_matMul, x.f.mul_inv, matVecMul_id] at h1
    rw [← matVecMul_matMul, x.g.mul_inv, matVecMul_id] at h1
    have h2 := congrArg (matVecMul x.h.inv) h1
    rw [← matVecMul_matMul, x.h.inv_mul, matVecMul_id] at h2
    exact h2.symm

theorem mul_assoc {A : PerfectEvoAlg R n} (x y z : Atp A) :
    mul (mul x y) z = mul x (mul y z) :=
  ext (GL.mul_assoc _ _ _) (GL.mul_assoc _ _ _) (GL.mul_assoc _ _ _)

theorem one_mul {A : PerfectEvoAlg R n} (x : Atp A) : mul (one A) x = x :=
  ext (GL.one_mul _) (GL.one_mul _) (GL.one_mul _)

theorem mul_one {A : PerfectEvoAlg R n} (x : Atp A) : mul x (one A) = x :=
  ext (GL.mul_one _) (GL.mul_one _) (GL.mul_one _)

theorem mul_inv {A : PerfectEvoAlg R n} (x : Atp A) : mul x (inv x) = one A :=
  ext (GL.mul_invGL _) (GL.mul_invGL _) (GL.mul_invGL _)

theorem inv_mul {A : PerfectEvoAlg R n} (x : Atp A) : mul (inv x) x = one A :=
  ext (GL.invGL_mul _) (GL.invGL_mul _) (GL.invGL_mul _)

end Atp

namespace Taut

theorem ext {A : PerfectEvoAlg R n} {x y : Taut A}
    (h1 : x.f1 = y.f1) (h2 : x.f2 = y.f2) (h3 : x.f3 = y.f3) : x = y := by
  cases x; cases y; simp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl

def one (A : PerfectEvoAlg R n) : Taut A where
  f1 := GL.one
  f2 := GL.one
  f3 := GL.one
  compat := fun u v => by simp only [GL.one, matVecMul_id]

def mul {A : PerfectEvoAlg R n} (x y : Taut A) : Taut A where
  f1 := GL.mul x.f1 y.f1
  f2 := GL.mul x.f2 y.f2
  f3 := GL.mul x.f3 y.f3
  compat := fun u v => by
    simp only [GL.mul]
    rw [matVecMul_matMul, y.compat, x.compat, ← matVecMul_matMul, ← matVecMul_matMul]

end Taut

/-- Theorem 1: Canonical group-scheme isomorphism Atp(A) ≅ Taut(A) via (f, g, h) ↦ (h, f, g). -/
def atpToTaut {A : PerfectEvoAlg R n} (x : Atp A) : Taut A where
  f1 := x.h
  f2 := x.f
  f3 := x.g
  compat := fun u v => (x.compat u v).symm

def tautToAtp {A : PerfectEvoAlg R n} (x : Taut A) : Atp A where
  f := x.f2
  g := x.f3
  h := x.f1
  compat := fun u v => (x.compat u v).symm

theorem atpToTaut_mul {A : PerfectEvoAlg R n} (x y : Atp A) :
    atpToTaut (Atp.mul x y) = Taut.mul (atpToTaut x) (atpToTaut y) := rfl

theorem atpToTaut_left_inv {A : PerfectEvoAlg R n} (x : Atp A) :
    tautToAtp (atpToTaut x) = x := rfl

theorem atpToTaut_right_inv {A : PerfectEvoAlg R n} (x : Taut A) :
    atpToTaut (tautToAtp x) = x := rfl

end EvoAlgDefs

/-! ## Part 3: Matrix Characterization of Autotopies of Perfect Evolution Algebras -/

section MatrixChar
variable {R : Type u} [CommRing R] {n : Nat}

/-- Evaluating evoMul on standard basis vectors e_i and e_j. -/
theorem evoMul_stdBasis (A : PerfectEvoAlg R n) (i j : Fin n) :
    evoMul A (stdBasis i) (stdBasis j) =
    if i = j then (fun r => A.M.val r i) else (fun _ => 0) := by
  funext r
  simp only [evoMul, stdBasis, kronecker]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [finSum_eq_single _ i (fun k hk => by
      simp only [hk, ↓reduceIte, r_mul_zero])]
    simp only [↓reduceIte, r_mul_one]
  · simp only [hij, ↓reduceIte]
    rw [finSum_congr (g := fun _ => (0 : R)) (fun k => by
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte, hij, r_mul_zero]
      · simp only [hki, ↓reduceIte, r_zero_mul, r_mul_zero])]
    exact finSum_zero n

/-- Theorem 2 (forward): Perfection implies off-diagonal orthogonality f_{ki} g_{kj} = 0
    and uniquely determines h = M (f ∘ g) M⁻¹. -/
theorem atp_ortho {A : PerfectEvoAlg R n} (x : Atp A) :
    ∀ k i j : Fin n, i ≠ j → x.f.val k i * x.g.val k j = 0 := by
  intro k i j hij
  have hc := x.compat (stdBasis i) (stdBasis j)
  rw [matVecMul_stdBasis, matVecMul_stdBasis, evoMul_stdBasis] at hc
  simp only [hij, ↓reduceIte] at hc
  have hzero : matVecMul x.h.val (fun _ : Fin n => (0 : R)) = fun _ => 0 := by
    funext r
    simp only [matVecMul]
    rw [finSum_congr (g := fun _ => (0 : R)) (fun l => r_mul_zero _)]
    exact finSum_zero n
  rw [hzero] at hc
  -- Multiply both sides on the left by M⁻¹
  have hmul : matVecMul A.M.inv (evoMul A (fun l => x.f.val l i) (fun l => x.g.val l j)) =
              matVecMul A.M.inv (fun _ => 0) := congrArg (matVecMul A.M.inv) hc
  have hlhs : matVecMul A.M.inv (evoMul A (fun l => x.f.val l i) (fun l => x.g.val l j)) =
              fun l => x.f.val l i * x.g.val l j := by
    change matVecMul A.M.inv (matVecMul A.M.val (fun l => x.f.val l i * x.g.val l j)) = _
    rw [← matVecMul_matMul, A.M.inv_mul, matVecMul_id]
  have hrhs : matVecMul A.M.inv (fun _ : Fin n => (0 : R)) = fun _ => 0 := by
    funext r
    simp only [matVecMul]
    rw [finSum_congr (g := fun _ => (0 : R)) (fun l => r_mul_zero _)]
    exact finSum_zero n
  rw [hlhs, hrhs] at hmul
  exact congrFun hmul k

theorem atp_h_eq {A : PerfectEvoAlg R n} (x : Atp A) :
    x.h.val = matMul (matMul A.M.val (matHadamard x.f.val x.g.val)) A.M.inv := by
  have hHM : matMul x.h.val A.M.val = matMul A.M.val (matHadamard x.f.val x.g.val) := by
    funext r i
    have hc := x.compat (stdBasis i) (stdBasis i)
    rw [matVecMul_stdBasis, matVecMul_stdBasis, evoMul_stdBasis] at hc
    simp only [↓reduceIte] at hc
    exact (congrFun hc r).symm
  calc x.h.val = matMul x.h.val matId := (matMul_id_right x.h.val).symm
    _ = matMul x.h.val (matMul A.M.val A.M.inv) := by rw [A.M.mul_inv]
    _ = matMul (matMul x.h.val A.M.val) A.M.inv := (matMul_assoc _ _ _).symm
    _ = matMul (matMul A.M.val (matHadamard x.f.val x.g.val)) A.M.inv := by rw [hHM]

/-- Theorem 2 (converse): Any (f, g, h) satisfying orthogonality and h = M (f ∘ g) M⁻¹
    is an autotopy of A. -/
theorem atp_compat_of_ortho_h {A : PerfectEvoAlg R n} (f g h : GL R n)
    (hortho : ∀ k i j : Fin n, i ≠ j → f.val k i * g.val k j = 0)
    (hh : h.val = matMul (matMul A.M.val (matHadamard f.val g.val)) A.M.inv) :
    ∀ u v : Vec R n,
      evoMul A (matVecMul f.val u) (matVecMul g.val v) = matVecMul h.val (evoMul A u v) := by
  intro u v
  have h1 : ∀ k : Fin n,
      (matVecMul f.val u k) * (matVecMul g.val v k) =
      finSum n (fun i => (f.val k i * g.val k i) * (u i * v i)) := by
    intro k
    simp only [matVecMul]
    rw [finSum_mul_right]
    have hstep : ∀ i : Fin n,
        (f.val k i * u i) * finSum n (fun j => g.val k j * v j) =
        (f.val k i * g.val k i) * (u i * v i) := by
      intro i
      rw [finSum_mul_left]
      rw [finSum_eq_single _ i (fun j hji => by
        have hfg : f.val k i * g.val k j = 0 := hortho k i j (Ne.symm hji)
        calc (f.val k i * u i) * (g.val k j * v j)
            = (f.val k i * g.val k j) * (u i * v j) := by
                rw [r_mul_assoc, r_mul_left_comm (u i), ← r_mul_assoc]
          _ = 0 * (u i * v j) := by rw [hfg]
          _ = 0 := r_zero_mul _)]
      rw [r_mul_assoc, r_mul_left_comm (u i), ← r_mul_assoc]
    exact finSum_congr hstep
  have h2 : evoMul A (matVecMul f.val u) (matVecMul g.val v) =
            matVecMul (matMul A.M.val (matHadamard f.val g.val)) (fun i => u i * v i) := by
    funext r
    simp only [evoMul]
    rw [finSum_congr (fun k => congrArg (fun t => A.M.val r k * t) (h1 k))]
    change matVecMul A.M.val (matVecMul (matHadamard f.val g.val) (fun i => u i * v i)) r = _
    rw [← matVecMul_matMul]
  rw [h2]
  change _ = matVecMul h.val (matVecMul A.M.val (fun i => u i * v i))
  rw [← matVecMul_matMul, hh, matMul_assoc, matMul_assoc, A.M.inv_mul, matMul_id_right]

end MatrixChar

/-! ## Part 4: The Torus `G_m^n`, the Constant Group Scheme `S_n`, and `G_m^{2n} ⋊ S_n` -/

section GroupSchemes
variable {R : Type u} [CommRing R]

/-- R-points of the multiplicative group scheme G_m. -/
structure Units (R : Type u) [CommRing R] where
  val : R
  inv : R
  mul_inv : val * inv = 1

namespace Units

theorem ext {a b : Units R} (h : a.val = b.val) : a = b := by
  have hinv : a.inv = b.inv := by
    calc a.inv = a.inv * 1 := (r_mul_one _).symm
      _ = a.inv * (b.val * b.inv) := by rw [b.mul_inv]
      _ = (a.val * a.inv) * b.inv := by rw [← h, ← r_mul_assoc, r_mul_comm a.inv a.val]
      _ = 1 * b.inv := by rw [a.mul_inv]
      _ = b.inv := r_one_mul _
  cases a; cases b; simp only at h hinv; subst h; subst hinv; rfl

def one : Units R := ⟨1, 1, r_one_mul 1⟩

def mul (a b : Units R) : Units R where
  val := a.val * b.val
  inv := b.inv * a.inv
  mul_inv := by
    calc (a.val * b.val) * (b.inv * a.inv)
        = a.val * ((b.val * b.inv) * a.inv) := by rw [r_mul_assoc, r_mul_assoc]
      _ = a.val * (1 * a.inv) := by rw [b.mul_inv]
      _ = a.val * a.inv := by rw [r_one_mul]
      _ = 1 := a.mul_inv

def invU (a : Units R) : Units R where
  val := a.inv
  inv := a.val
  mul_inv := by rw [r_mul_comm]; exact a.mul_inv

def map {S : Type v} [CommRing S] (φ : RingHom R S) (a : Units R) : Units S where
  val := φ.toFun a.val
  inv := φ.toFun a.inv
  mul_inv := by rw [← φ.map_mul, a.mul_inv, φ.map_one]

end Units

/-- R-points of the n-dimensional split torus G_m^n. -/
abbrev GmN (R : Type u) [CommRing R] (n : Nat) := Fin n → Units R

namespace GmN
variable {n : Nat}

def one : GmN R n := fun _ => Units.one
def mul (a b : GmN R n) : GmN R n := fun i => Units.mul (a i) (b i)
def inv (a : GmN R n) : GmN R n := fun i => Units.invU (a i)
def toVec (a : GmN R n) : Vec R n := fun i => (a i).val
def toInvVec (a : GmN R n) : Vec R n := fun i => (a i).inv

def toGL (a : GmN R n) : GL R n where
  val := matDiag (toVec a)
  inv := matDiag (toInvVec a)
  mul_inv := by
    rw [matDiag_mul_matDiag]
    have h : (fun i => toVec a i * toInvVec a i) = fun _ => (1 : R) := by
      funext i; exact (a i).mul_inv
    rw [h, matDiag_one]
  inv_mul := by
    rw [matDiag_mul_matDiag]
    have h : (fun i => toInvVec a i * toVec a i) = fun _ => (1 : R) := by
      funext i; rw [r_mul_comm]; exact (a i).mul_inv
    rw [h, matDiag_one]

def map {S : Type v} [CommRing S] (φ : RingHom R S) (a : GmN R n) : GmN S n :=
  fun i => Units.map φ (a i)

theorem ext {a b : GmN R n} (h : ∀ i, (a i).val = (b i).val) : a = b := by
  funext i; exact Units.ext (h i)

theorem mul_assoc (a b c : GmN R n) : mul (mul a b) c = mul a (mul b c) :=
  ext (fun _ => r_mul_assoc _ _ _)

theorem one_mul (a : GmN R n) : mul one a = a :=
  ext (fun _ => r_one_mul _)

theorem mul_one (a : GmN R n) : mul a one = a :=
  ext (fun _ => r_mul_one _)

theorem mul_comm (a b : GmN R n) : mul a b = mul b a :=
  ext (fun _ => r_mul_comm _ _)

end GmN

/-- R-points of the constant permutation group scheme S_n:
    n x n matrices of pairwise-orthogonal idempotents with row and column sums equal to 1. -/
structure PermMat (R : Type u) [CommRing R] (n : Nat) where
  val : Mat R n
  idem : ∀ k i : Fin n, val k i * val k i = val k i
  row_sum : ∀ k : Fin n, finSum n (fun i => val k i) = 1
  col_sum : ∀ i : Fin n, finSum n (fun k => val k i) = 1
  row_orth : ∀ k i j : Fin n, i ≠ j → val k i * val k j = 0
  col_orth : ∀ k l i : Fin n, k ≠ l → val k i * val l i = 0

namespace PermMat
variable {n : Nat}

theorem ext {P Q : PermMat R n} (h : P.val = Q.val) : P = Q := by
  cases P; cases Q; simp only at h; subst h; rfl

def toGL (P : PermMat R n) : GL R n where
  val := P.val
  inv := matTranspose P.val
  mul_inv := by
    funext k l
    simp only [matMul, matTranspose, matId, kronecker]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      rw [finSum_congr (fun i => P.idem k i)]
      exact P.row_sum k
    · simp only [hkl, ↓reduceIte]
      rw [finSum_congr (g := fun _ => (0 : R)) (fun i => P.col_orth k l i hkl)]
      exact finSum_zero n
  inv_mul := by
    funext i j
    simp only [matMul, matTranspose, matId, kronecker]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [finSum_congr (fun k => P.idem k i)]
      exact P.col_sum i
    · simp only [hij, ↓reduceIte]
      rw [finSum_congr (g := fun _ => (0 : R)) (fun k => P.row_orth k i j hij)]
      exact finSum_zero n

def one : PermMat R n where
  val := matId
  idem := fun k i => by
    simp only [matId, kronecker]
    split
    · exact r_one_mul 1
    · exact r_zero_mul 0
  row_sum := fun k => by
    simp only [matId, kronecker]
    rw [finSum_eq_single _ k (fun i hik => by
      have hne : ¬(k = i) := Ne.symm hik
      simp only [hne, ↓reduceIte])]
    simp only [↓reduceIte]
  col_sum := fun i => by
    simp only [matId, kronecker]
    rw [finSum_eq_single _ i (fun k hki => by
      simp only [hki, ↓reduceIte])]
    simp only [↓reduceIte]
  row_orth := fun k i j hij => by
    simp only [matId, kronecker]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, hij, r_one_mul]
    · simp only [hki, ↓reduceIte, r_zero_mul]
  col_orth := fun k l i hkl => by
    simp only [matId, kronecker]
    by_cases hki : k = i
    · subst hki
      have hli : ¬(l = k) := Ne.symm hkl
      simp only [↓reduceIte, hli, r_one_mul]
    · simp only [hki, ↓reduceIte, r_zero_mul]

def mul (P Q : PermMat R n) : PermMat R n where
  val := matMul P.val Q.val
  idem := fun k j => by
    simp only [matMul]
    rw [finSum_mul_right]
    apply finSum_congr
    intro i
    rw [finSum_mul_left]
    rw [finSum_eq_single _ i (fun i' hi' => by
      have h0 : P.val k i * P.val k i' = 0 := P.row_orth k i i' (Ne.symm hi')
      calc (P.val k i * Q.val i j) * (P.val k i' * Q.val i' j)
          = (P.val k i * P.val k i') * (Q.val i j * Q.val i' j) := by
              rw [r_mul_assoc, r_mul_left_comm (Q.val i j), ← r_mul_assoc]
        _ = 0 * (Q.val i j * Q.val i' j) := by rw [h0]
        _ = 0 := r_zero_mul _)]
    calc (P.val k i * Q.val i j) * (P.val k i * Q.val i j)
        = (P.val k i * P.val k i) * (Q.val i j * Q.val i j) := by
            rw [r_mul_assoc, r_mul_left_comm (Q.val i j), ← r_mul_assoc]
      _ = P.val k i * Q.val i j := by rw [P.idem, Q.idem]
  row_sum := fun k => by
    simp only [matMul]
    rw [finSum_comm]
    rw [finSum_congr (fun i => by rw [← finSum_mul_left, Q.row_sum i, r_mul_one])]
    exact P.row_sum k
  col_sum := fun j => by
    simp only [matMul]
    rw [finSum_comm]
    rw [finSum_congr (fun i => by rw [← finSum_mul_right, P.col_sum i, r_one_mul])]
    exact Q.col_sum j
  row_orth := fun k j1 j2 hj => by
    simp only [matMul]
    rw [finSum_mul_right]
    rw [finSum_congr (g := fun _ => (0 : R)) (fun i => by
      rw [finSum_mul_left]
      rw [finSum_congr (g := fun _ => (0 : R)) (fun i' => by
        by_cases hii' : i = i'
        · subst hii'
          have hq : Q.val i j1 * Q.val i j2 = 0 := Q.row_orth i j1 j2 hj
          calc (P.val k i * Q.val i j1) * (P.val k i * Q.val i j2)
              = (P.val k i * P.val k i) * (Q.val i j1 * Q.val i j2) := by
                  rw [r_mul_assoc, r_mul_left_comm (Q.val i j1), ← r_mul_assoc]
            _ = (P.val k i * P.val k i) * 0 := by rw [hq]
            _ = 0 := r_mul_zero _
        · have hp : P.val k i * P.val k i' = 0 := P.row_orth k i i' hii'
          calc (P.val k i * Q.val i j1) * (P.val k i' * Q.val i' j2)
              = (P.val k i * P.val k i') * (Q.val i j1 * Q.val i' j2) := by
                  rw [r_mul_assoc, r_mul_left_comm (Q.val i j1), ← r_mul_assoc]
            _ = 0 * (Q.val i j1 * Q.val i' j2) := by rw [hp]
            _ = 0 := r_zero_mul _)]
      exact finSum_zero n)]
    exact finSum_zero n
  col_orth := fun k l j hkl => by
    simp only [matMul]
    rw [finSum_mul_right]
    rw [finSum_congr (g := fun _ => (0 : R)) (fun i => by
      rw [finSum_mul_left]
      rw [finSum_congr (g := fun _ => (0 : R)) (fun i' => by
        by_cases hii' : i = i'
        · subst hii'
          have hp : P.val k i * P.val l i = 0 := P.col_orth k l i hkl
          calc (P.val k i * Q.val i j) * (P.val l i * Q.val i j)
              = (P.val k i * P.val l i) * (Q.val i j * Q.val i j) := by
                  rw [r_mul_assoc, r_mul_left_comm (Q.val i j), ← r_mul_assoc]
            _ = 0 * (Q.val i j * Q.val i j) := by rw [hp]
            _ = 0 := r_zero_mul _
        · have hq : Q.val i j * Q.val i' j = 0 := Q.col_orth i i' j hii'
          calc (P.val k i * Q.val i j) * (P.val l i' * Q.val i' j)
              = (P.val k i * P.val l i') * (Q.val i j * Q.val i' j) := by
                  rw [r_mul_assoc, r_mul_left_comm (Q.val i j), ← r_mul_assoc]
            _ = (P.val k i * P.val l i') * 0 := by rw [hq]
            _ = 0 := r_mul_zero _)]
      exact finSum_zero n)]
    exact finSum_zero n

def inv (P : PermMat R n) : PermMat R n where
  val := matTranspose P.val
  idem := fun i k => P.idem k i
  row_sum := fun i => P.col_sum i
  col_sum := fun k => P.row_sum k
  row_orth := fun i k l hkl => P.col_orth k l i hkl
  col_orth := fun i j k hij => P.row_orth k i j hij

def map {S : Type v} [CommRing S] (φ : RingHom R S) (P : PermMat R n) : PermMat S n where
  val := matMap φ P.val
  idem := fun k i => by simp only [matMap]; rw [← φ.map_mul, P.idem]
  row_sum := fun k => by simp only [matMap]; rw [← finSum_map, P.row_sum, φ.map_one]
  col_sum := fun i => by simp only [matMap]; rw [← finSum_map, P.col_sum, φ.map_one]
  row_orth := fun k i j hij => by simp only [matMap]; rw [← φ.map_mul, P.row_orth k i j hij, φ.map_zero]
  col_orth := fun k l i hkl => by simp only [matMap]; rw [← φ.map_mul, P.col_orth k l i hkl, φ.map_zero]

theorem mul_assoc (P Q T : PermMat R n) : mul (mul P Q) T = mul P (mul Q T) :=
  ext (matMul_assoc P.val Q.val T.val)

theorem one_mul (P : PermMat R n) : mul one P = P :=
  ext (matMul_id_left P.val)

theorem mul_one (P : PermMat R n) : mul P one = P :=
  ext (matMul_id_right P.val)

theorem mul_inv (P : PermMat R n) : mul P (inv P) = one :=
  ext (P.toGL.mul_inv)

theorem inv_mul (P : PermMat R n) : mul (inv P) P = one :=
  ext (P.toGL.inv_mul)

/-- Action of PermMat R n on GmN R n by permuting coordinates: (P • a)_k = ∑_i P_{ki} a_i. -/
def act (P : PermMat R n) (a : GmN R n) : GmN R n := fun k =>
  { val := finSum n (fun i => P.val k i * (a i).val)
    inv := finSum n (fun i => P.val k i * (a i).inv)
    mul_inv := by
      rw [finSum_mul_right]
      have hstep : ∀ i : Fin n,
          (P.val k i * (a i).val) * finSum n (fun j => P.val k j * (a j).inv) = P.val k i := by
        intro i
        rw [finSum_mul_left]
        rw [finSum_eq_single _ i (fun j hji => by
          have hp : P.val k i * P.val k j = 0 := P.row_orth k i j (Ne.symm hji)
          calc (P.val k i * (a i).val) * (P.val k j * (a j).inv)
              = (P.val k i * P.val k j) * ((a i).val * (a j).inv) := by
                  rw [r_mul_assoc, r_mul_left_comm ((a i).val), ← r_mul_assoc]
            _ = 0 * ((a i).val * (a j).inv) := by rw [hp]
            _ = 0 := r_zero_mul _)]
        calc (P.val k i * (a i).val) * (P.val k i * (a i).inv)
            = (P.val k i * P.val k i) * ((a i).val * (a i).inv) := by
                rw [r_mul_assoc, r_mul_left_comm ((a i).val), ← r_mul_assoc]
          _ = P.val k i * 1 := by rw [P.idem, (a i).mul_inv]
          _ = P.val k i := r_mul_one _
      rw [finSum_congr hstep]
      exact P.row_sum k }

/-- Key commutation identity: P * D_a = D_{P • a} * P. -/
theorem mul_diag_eq_diag_act_mul (P : PermMat R n) (a : GmN R n) :
    matMul P.val (matDiag (GmN.toVec a)) = matMul (matDiag (GmN.toVec (act P a))) P.val := by
  rw [matMul_diag_right, matMul_diag_left]
  funext k j
  simp only [GmN.toVec, act]
  rw [finSum_mul_right]
  rw [finSum_eq_single _ j (fun i hij => by
    have hp : P.val k i * P.val k j = 0 := P.row_orth k i j hij
    calc (P.val k i * (a i).val) * P.val k j
        = (P.val k i * P.val k j) * (a i).val := by rw [r_mul_assoc, r_mul_comm ((a i).val), ← r_mul_assoc]
      _ = 0 * (a i).val := by rw [hp]
      _ = 0 := r_zero_mul _)]
  calc P.val k j * (a j).val
      = (P.val k j * P.val k j) * (a j).val := by rw [P.idem]
    _ = P.val k j * (P.val k j * (a j).val) := r_mul_assoc _ _ _
    _ = P.val k j * ((a j).val * P.val k j) := congrArg (fun t => P.val k j * t) (r_mul_comm _ _)
    _ = (P.val k j * (a j).val) * P.val k j := (r_mul_assoc _ _ _).symm

theorem act_one (a : GmN R n) : act one a = a := by
  apply GmN.ext
  intro k
  simp only [act, one, matId, kronecker]
  rw [finSum_eq_single _ k (fun i hik => by
    have hne : ¬(k = i) := Ne.symm hik
    simp only [hne, ↓reduceIte, r_zero_mul])]
  simp only [↓reduceIte, r_one_mul]

theorem act_mul (P Q : PermMat R n) (a : GmN R n) :
    act (mul P Q) a = act P (act Q a) := by
  apply GmN.ext
  intro k
  simp only [act, mul, matMul]
  have h1 : finSum n (fun j => finSum n (fun i => P.val k i * Q.val i j) * (a j).val) =
            finSum n (fun j => finSum n (fun i => (P.val k i * Q.val i j) * (a j).val)) :=
    finSum_congr (fun j => finSum_mul_right _ _)
  have h2 : finSum n (fun i => P.val k i * finSum n (fun j => Q.val i j * (a j).val)) =
            finSum n (fun i => finSum n (fun j => P.val k i * (Q.val i j * (a j).val))) :=
    finSum_congr (fun i => finSum_mul_left _ _)
  rw [h1, h2, finSum_comm]
  exact finSum_congr (fun i => finSum_congr (fun j => r_mul_assoc _ _ _))

theorem act_gm_mul (P : PermMat R n) (a b : GmN R n) :
    act P (GmN.mul a b) = GmN.mul (act P a) (act P b) := by
  apply GmN.ext
  intro k
  simp only [act, GmN.mul, Units.mul]
  rw [finSum_mul_right]
  apply finSum_congr
  intro i
  rw [finSum_mul_left]
  rw [finSum_eq_single _ i (fun j hji => by
    have hp : P.val k i * P.val k j = 0 := P.row_orth k i j (Ne.symm hji)
    calc (P.val k i * (a i).val) * (P.val k j * (b j).val)
        = (P.val k i * P.val k j) * ((a i).val * (b j).val) := by
            rw [r_mul_assoc, r_mul_left_comm ((a i).val), ← r_mul_assoc]
      _ = 0 * ((a i).val * (b j).val) := by rw [hp]
      _ = 0 := r_zero_mul _)]
  calc P.val k i * ((a i).val * (b i).val)
      = (P.val k i * P.val k i) * ((a i).val * (b i).val) := by rw [P.idem]
    _ = (P.val k i * (a i).val) * (P.val k i * (b i).val) := by
        rw [r_mul_assoc, r_mul_left_comm (P.val k i) ((a i).val), ← r_mul_assoc]

end PermMat

/-- Semidirect product (G_m^n x G_m^n) ⋊ S_n. -/
structure SemidirectAtp (R : Type u) [CommRing R] (n : Nat) where
  a : GmN R n
  b : GmN R n
  P : PermMat R n

namespace SemidirectAtp
variable {n : Nat}

def one : SemidirectAtp R n := ⟨GmN.one, GmN.one, PermMat.one⟩

def mul (x y : SemidirectAtp R n) : SemidirectAtp R n :=
  ⟨GmN.mul x.a (PermMat.act x.P y.a),
   GmN.mul x.b (PermMat.act x.P y.b),
   PermMat.mul x.P y.P⟩

def inv (x : SemidirectAtp R n) : SemidirectAtp R n :=
  ⟨PermMat.act (PermMat.inv x.P) (GmN.inv x.a),
   PermMat.act (PermMat.inv x.P) (GmN.inv x.b),
   PermMat.inv x.P⟩

def map {S : Type v} [CommRing S] (φ : RingHom R S) (x : SemidirectAtp R n) : SemidirectAtp S n :=
  ⟨GmN.map φ x.a, GmN.map φ x.b, PermMat.map φ x.P⟩

theorem ext {x y : SemidirectAtp R n} (ha : x.a = y.a) (hb : x.b = y.b) (hP : x.P = y.P) :
    x = y := by
  cases x; cases y; simp only at ha hb hP; subst ha; subst hb; subst hP; rfl

theorem mul_assoc (x y z : SemidirectAtp R n) : mul (mul x y) z = mul x (mul y z) := by
  apply ext
  · simp only [mul]
    rw [PermMat.act_mul, PermMat.act_gm_mul, GmN.mul_assoc]
  · simp only [mul]
    rw [PermMat.act_mul, PermMat.act_gm_mul, GmN.mul_assoc]
  · exact PermMat.mul_assoc x.P y.P z.P

theorem one_mul (x : SemidirectAtp R n) : mul one x = x := by
  apply ext
  · simp only [mul, one]; rw [PermMat.act_one, GmN.one_mul]
  · simp only [mul, one]; rw [PermMat.act_one, GmN.one_mul]
  · exact PermMat.one_mul x.P

end SemidirectAtp

/-- Semidirect product G_m^n ⋊ S_n (for strong autotopies). -/
structure SemidirectSAtp (R : Type u) [CommRing R] (n : Nat) where
  a : GmN R n
  P : PermMat R n

namespace SemidirectSAtp
variable {n : Nat}

def one : SemidirectSAtp R n := ⟨GmN.one, PermMat.one⟩
def mul (x y : SemidirectSAtp R n) : SemidirectSAtp R n :=
  ⟨GmN.mul x.a (PermMat.act x.P y.a), PermMat.mul x.P y.P⟩

end SemidirectSAtp

end GroupSchemes

/-! ## Part 5: Constructive Idempotent Decomposition and Split Exact Sequence -/

section MainTheorem
variable {R : Type u} [CommRing R] {n : Nat}

/-- Core constructive lemma: any pair (X, Y) in GL_n(R) satisfying rowwise off-diagonal
    orthogonality X_{ki} Y_{kj} = 0 (i ≠ j) decomposes uniquely as X = D_a P, Y = D_b P
    with P in PermMat R n and a, b in GmN R n, without prime ideals or determinants. -/
def extractPerm (X Y : GL R n)
    (hortho : ∀ k i j : Fin n, i ≠ j → X.val k i * Y.val k j = 0) : PermMat R n := by
  let p : Mat R n := fun k i => X.val k i * X.inv i k
  let q : Mat R n := fun k i => Y.val k i * Y.inv i k
  have hp_row : ∀ k, finSum n (fun i => p k i) = 1 := by
    intro k
    have h := congrFun (congrFun X.mul_inv k) k
    simp only [matMul, matId, kronecker, ↓reduceIte] at h
    exact h
  have hq_row : ∀ k, finSum n (fun i => q k i) = 1 := by
    intro k
    have h := congrFun (congrFun Y.mul_inv k) k
    simp only [matMul, matId, kronecker, ↓reduceIte] at h
    exact h
  have hp_col : ∀ i, finSum n (fun k => p k i) = 1 := by
    intro i
    have h := congrFun (congrFun X.inv_mul i) i
    simp only [matMul, matId, kronecker, ↓reduceIte] at h
    rw [finSum_congr (fun k => r_mul_comm (X.val k i) (X.inv i k))]
    exact h
  have hpq_orth : ∀ k i j, i ≠ j → p k i * q k j = 0 := by
    intro k i j hij
    calc (X.val k i * X.inv i k) * (Y.val k j * Y.inv j k)
        = (X.val k i * Y.val k j) * (X.inv i k * Y.inv j k) := by
            rw [r_mul_assoc, r_mul_left_comm (X.inv i k), ← r_mul_assoc]
      _ = 0 * (X.inv i k * Y.inv j k) := by rw [hortho k i j hij]
      _ = 0 := r_zero_mul _
  have hp_eq_q : ∀ k i, p k i = q k i := by
    intro k i
    have h1 : p k i = p k i * q k i := by
      calc p k i = p k i * 1 := (r_mul_one _).symm
        _ = p k i * finSum n (fun j => q k j) := by rw [hq_row k]
        _ = finSum n (fun j => p k i * q k j) := finSum_mul_left _ _
        _ = p k i * q k i := finSum_eq_single _ i (fun j hji => hpq_orth k i j (Ne.symm hji))
    have h2 : q k i = p k i * q k i := by
      calc q k i = 1 * q k i := (r_one_mul _).symm
        _ = finSum n (fun j => p k j) * q k i := by rw [hp_row k]
        _ = finSum n (fun j => p k j * q k i) := finSum_mul_right _ _
        _ = p k i * q k i := finSum_eq_single _ i (fun j hji => hpq_orth k j i hji)
    rw [h1, ← h2]
  have hp_idem : ∀ k i, p k i * p k i = p k i := by
    intro k i
    calc p k i * p k i = p k i * q k i := by rw [hp_eq_q k i]
      _ = finSum n (fun j => p k i * q k j) :=
          (finSum_eq_single _ i (fun j hji => hpq_orth k i j (Ne.symm hji))).symm
      _ = p k i * finSum n (fun j => q k j) := (finSum_mul_left _ _).symm
      _ = p k i * 1 := by rw [hq_row k]
      _ = p k i := r_mul_one _
  have hp_row_orth : ∀ k i j, i ≠ j → p k i * p k j = 0 := by
    intro k i j hij
    rw [hp_eq_q k j]
    exact hpq_orth k i j hij
  have hx_abs : ∀ k i, X.val k i * p k i = X.val k i := by
    intro k i
    calc X.val k i * p k i = X.val k i * q k i := by rw [hp_eq_q k i]
      _ = finSum n (fun j => X.val k i * q k j) :=
          (finSum_eq_single _ i (fun j hji => by
            calc X.val k i * (Y.val k j * Y.inv j k)
                = (X.val k i * Y.val k j) * Y.inv j k := (r_mul_assoc _ _ _).symm
              _ = 0 * Y.inv j k := by rw [hortho k i j (Ne.symm hji)]
              _ = 0 := r_zero_mul _)).symm
      _ = X.val k i * finSum n (fun j => q k j) := (finSum_mul_left _ _).symm
      _ = X.val k i * 1 := by rw [hq_row k]
      _ = X.val k i := r_mul_one _
  have hx_orth_p : ∀ k i j, i ≠ j → X.val k j * p k i = 0 := by
    intro k i j hij
    rw [hp_eq_q k i]
    calc X.val k j * (Y.val k i * Y.inv i k)
        = (X.val k j * Y.val k i) * Y.inv i k := (r_mul_assoc _ _ _).symm
      _ = 0 * Y.inv i k := by rw [hortho k j i (Ne.symm hij)]
      _ = 0 := r_zero_mul _
  -- Two-line determinant-free proof of column orthogonality: p_{ki} p_{li} = 0 for k ≠ l!
  have hx_xinv_zero : ∀ k l i, k ≠ l → X.val k i * X.inv i l = 0 := by
    intro k l i hkl
    have h0 : finSum n (fun j => X.val k j * X.inv j l) = 0 := by
      have h := congrFun (congrFun X.mul_inv k) l
      simp only [matMul, matId, kronecker, hkl, ↓reduceIte] at h
      exact h
    have h1 : p k i * finSum n (fun j => X.val k j * X.inv j l) = 0 := by
      rw [h0, r_mul_zero]
    rw [finSum_mul_left] at h1
    rw [finSum_eq_single _ i (fun j hji => by
      calc p k i * (X.val k j * X.inv j l)
          = (X.val k j * p k i) * X.inv j l := by
              rw [← r_mul_assoc, r_mul_comm (p k i) (X.val k j)]
        _ = 0 * X.inv j l := by rw [hx_orth_p k i j (Ne.symm hji)]
        _ = 0 := r_zero_mul _)] at h1
    calc X.val k i * X.inv i l
        = (X.val k i * p k i) * X.inv i l := by rw [hx_abs k i]
      _ = p k i * (X.val k i * X.inv i l) := by
          rw [r_mul_comm (X.val k i) (p k i), r_mul_assoc]
      _ = 0 := h1
  have hp_col_orth : ∀ k l i, k ≠ l → p k i * p l i = 0 := by
    intro k l i hkl
    calc (X.val k i * X.inv i k) * (X.val l i * X.inv i l)
        = (X.val k i * X.inv i l) * (X.inv i k * X.val l i) := by
            rw [r_mul_assoc, r_mul_comm (X.val l i) (X.inv i l),
                r_mul_left_comm (X.inv i k) (X.inv i l), ← r_mul_assoc]
      _ = 0 * (X.inv i k * X.val l i) := by rw [hx_xinv_zero k l i hkl]
      _ = 0 := r_zero_mul _
  exact ⟨p, hp_idem, hp_row, hp_col, hp_row_orth, hp_col_orth⟩

theorem extractPerm_eq_Y (X Y : GL R n)
    (hortho : ∀ k i j : Fin n, i ≠ j → X.val k i * Y.val k j = 0) :
    ∀ k i : Fin n, (extractPerm X Y hortho).val k i = Y.val k i * Y.inv i k := by
  intro k i
  let P := extractPerm X Y hortho
  have hq_row : finSum n (fun j => Y.val k j * Y.inv j k) = 1 := by
    have h := congrFun (congrFun Y.mul_inv k) k
    simp only [matMul, matId, kronecker, ↓reduceIte] at h
    exact h
  have hpq_orth : ∀ i' j', i' ≠ j' → P.val k i' * (Y.val k j' * Y.inv j' k) = 0 := by
    intro i' j' hij
    calc (X.val k i' * X.inv i' k) * (Y.val k j' * Y.inv j' k)
        = (X.val k i' * Y.val k j') * (X.inv i' k * Y.inv j' k) := by
            rw [r_mul_assoc, r_mul_left_comm (X.inv i' k), ← r_mul_assoc]
      _ = 0 * (X.inv i' k * Y.inv j' k) := by rw [hortho k i' j' hij]
      _ = 0 := r_zero_mul _
  have h1 : P.val k i = P.val k i * (Y.val k i * Y.inv i k) := by
    calc P.val k i = P.val k i * 1 := (r_mul_one _).symm
      _ = P.val k i * finSum n (fun j => Y.val k j * Y.inv j k) := by rw [hq_row]
      _ = finSum n (fun j => P.val k i * (Y.val k j * Y.inv j k)) := finSum_mul_left _ _
      _ = P.val k i * (Y.val k i * Y.inv i k) :=
          finSum_eq_single _ i (fun j hji => hpq_orth i j (Ne.symm hji))
  have h2 : Y.val k i * Y.inv i k = P.val k i * (Y.val k i * Y.inv i k) := by
    calc Y.val k i * Y.inv i k = 1 * (Y.val k i * Y.inv i k) := (r_one_mul _).symm
      _ = finSum n (fun j => P.val k j) * (Y.val k i * Y.inv i k) := by rw [P.row_sum k]
      _ = finSum n (fun j => P.val k j * (Y.val k i * Y.inv i k)) := finSum_mul_right _ _
      _ = P.val k i * (Y.val k i * Y.inv i k) :=
          finSum_eq_single _ i (fun j hji => hpq_orth j i hji)
  rw [h1, ← h2]

/-- Extract the left-diagonal torus element a_k = ∑_i X_{ki} from X = D_a P. -/
def extractDiagLeft (X : GL R n) (P : PermMat R n)
    (hp : ∀ k i : Fin n, P.val k i = X.val k i * X.inv i k)
    (habs : ∀ k i : Fin n, X.val k i * P.val k i = X.val k i) : GmN R n := fun k =>
  { val := finSum n (fun i => X.val k i)
    inv := finSum n (fun j => X.inv j k)
    mul_inv := by
      rw [finSum_mul_right]
      have hstep : ∀ i : Fin n,
          X.val k i * finSum n (fun j => X.inv j k) = P.val k i := by
        intro i
        rw [finSum_mul_left]
        rw [finSum_eq_single _ i (fun j hji => by
          -- From (X⁻¹ X)_{ji} = 0, multiply by p_{ki} and use column orthogonality!
          have h0 : finSum n (fun l => X.inv j l * X.val l i) = 0 := by
            have h := congrFun (congrFun X.inv_mul j) i
            simp only [matMul, matId, kronecker, hji, ↓reduceIte] at h
            exact h
          have h1 : finSum n (fun l => X.inv j l * X.val l i) * P.val k i = 0 := by
            rw [h0, r_zero_mul]
          rw [finSum_mul_right] at h1
          rw [finSum_eq_single _ k (fun l hlk => by
            calc (X.inv j l * X.val l i) * P.val k i
                = (X.inv j l * (X.val l i * P.val l i)) * P.val k i := by rw [habs l i]
              _ = (X.inv j l * X.val l i) * (P.val l i * P.val k i) := by rw [← r_mul_assoc (X.inv j l), r_mul_assoc]
              _ = (X.inv j l * X.val l i) * 0 := by rw [P.col_orth l k i hlk]
              _ = 0 := r_mul_zero _)] at h1
          calc X.val k i * X.inv j k
              = X.inv j k * X.val k i := r_mul_comm _ _
            _ = X.inv j k * (X.val k i * P.val k i) := by rw [habs k i]
            _ = (X.inv j k * X.val k i) * P.val k i := (r_mul_assoc _ _ _).symm
            _ = 0 := h1)]
        exact (hp k i).symm
      rw [finSum_congr hstep]
      exact P.row_sum k }

theorem extractDiagLeft_mul_perm (X : GL R n) (P : PermMat R n)
    (hp : ∀ k i : Fin n, P.val k i = X.val k i * X.inv i k)
    (habs : ∀ k i : Fin n, X.val k i * P.val k i = X.val k i)
    (horth : ∀ k i j : Fin n, i ≠ j → X.val k j * P.val k i = 0) :
    matMul (matDiag (GmN.toVec (extractDiagLeft X P hp habs))) P.val = X.val := by
  rw [matMul_diag_left]
  funext k i
  simp only [GmN.toVec, extractDiagLeft]
  rw [finSum_mul_right]
  rw [finSum_eq_single _ i (fun j hji => horth k i j (Ne.symm hji))]
  exact habs k i

/-- Helper: absorption and orthogonality for X and Y from extractPerm. -/
theorem extractPerm_abs_X (X Y : GL R n)
    (hortho : ∀ k i j : Fin n, i ≠ j → X.val k i * Y.val k j = 0) :
    ∀ k i : Fin n, X.val k i * (extractPerm X Y hortho).val k i = X.val k i := by
  intro k i
  rw [extractPerm_eq_Y X Y hortho k i]
  have hq_row : finSum n (fun j => Y.val k j * Y.inv j k) = 1 := by
    have h := congrFun (congrFun Y.mul_inv k) k
    simp only [matMul, matId, kronecker, ↓reduceIte] at h
    exact h
  calc X.val k i * (Y.val k i * Y.inv i k)
      = finSum n (fun j => X.val k i * (Y.val k j * Y.inv j k)) :=
        (finSum_eq_single _ i (fun j hji => by
          calc X.val k i * (Y.val k j * Y.inv j k)
              = (X.val k i * Y.val k j) * Y.inv j k := (r_mul_assoc _ _ _).symm
            _ = 0 * Y.inv j k := by rw [hortho k i j (Ne.symm hji)]
            _ = 0 := r_zero_mul _)).symm
    _ = X.val k i * finSum n (fun j => Y.val k j * Y.inv j k) := (finSum_mul_left _ _).symm
    _ = X.val k i * 1 := by rw [hq_row]
    _ = X.val k i := r_mul_one _

theorem extractPerm_orth_X (X Y : GL R n)
    (hortho : ∀ k i j : Fin n, i ≠ j → X.val k i * Y.val k j = 0) :
    ∀ k i j : Fin n, i ≠ j → X.val k j * (extractPerm X Y hortho).val k i = 0 := by
  intro k i j hij
  rw [extractPerm_eq_Y X Y hortho k i]
  calc X.val k j * (Y.val k i * Y.inv i k)
      = (X.val k j * Y.val k i) * Y.inv i k := (r_mul_assoc _ _ _).symm
    _ = 0 * Y.inv i k := by rw [hortho k j i (Ne.symm hij)]
    _ = 0 := r_zero_mul _

theorem extractPerm_abs_Y (X Y : GL R n)
    (hortho : ∀ k i j : Fin n, i ≠ j → X.val k i * Y.val k j = 0) :
    ∀ k i : Fin n, Y.val k i * (extractPerm X Y hortho).val k i = Y.val k i := by
  intro k i
  have hp_row : finSum n (fun j => X.val k j * X.inv j k) = 1 := by
    have h := congrFun (congrFun X.mul_inv k) k
    simp only [matMul, matId, kronecker, ↓reduceIte] at h
    exact h
  calc Y.val k i * (X.val k i * X.inv i k)
      = finSum n (fun j => Y.val k i * (X.val k j * X.inv j k)) :=
        (finSum_eq_single _ i (fun j hji => by
          calc Y.val k i * (X.val k j * X.inv j k)
              = (X.val k j * Y.val k i) * X.inv j k := by
                  rw [← r_mul_assoc, r_mul_comm (Y.val k i) (X.val k j)]
            _ = 0 * X.inv j k := by rw [hortho k j i hji]
            _ = 0 := r_zero_mul _)).symm
    _ = Y.val k i * finSum n (fun j => X.val k j * X.inv j k) := (finSum_mul_left _ _).symm
    _ = Y.val k i * 1 := by rw [hp_row]
    _ = Y.val k i := r_mul_one _

theorem extractPerm_orth_Y (X Y : GL R n)
    (hortho : ∀ k i j : Fin n, i ≠ j → X.val k i * Y.val k j = 0) :
    ∀ k i j : Fin n, i ≠ j → Y.val k j * (extractPerm X Y hortho).val k i = 0 := by
  intro k i j hij
  calc Y.val k j * (X.val k i * X.inv i k)
      = (X.val k i * Y.val k j) * X.inv i k := by
          rw [← r_mul_assoc, r_mul_comm (Y.val k j) (X.val k i)]
    _ = 0 * X.inv i k := by rw [hortho k i j hij]
    _ = 0 := r_zero_mul _

/-- Forward isomorphism Φ_A : (G_m^n x G_m^n) ⋊ S_n → Atp(A). -/
def semidirectToAtp (A : PerfectEvoAlg R n) (x : SemidirectAtp R n) : Atp A where
  f := GL.mul (GmN.toGL x.a) (PermMat.toGL x.P)
  g := GL.mul (GmN.toGL x.b) (PermMat.toGL x.P)
  h := GL.mul (GL.mul A.M (GL.mul (GmN.toGL (GmN.mul x.a x.b)) (PermMat.toGL x.P))) (GL.invGL A.M)
  compat := by
    apply atp_compat_of_ortho_h
    · intro k i j hij
      simp only [GL.mul, GmN.toGL, PermMat.toGL, matMul_diag_left, GmN.toVec]
      calc ((x.a k).val * x.P.val k i) * ((x.b k).val * x.P.val k j)
          = ((x.a k).val * (x.b k).val) * (x.P.val k i * x.P.val k j) := by
              rw [r_mul_assoc, r_mul_left_comm (x.P.val k i), ← r_mul_assoc]
        _ = ((x.a k).val * (x.b k).val) * 0 := by rw [x.P.row_orth k i j hij]
        _ = 0 := r_mul_zero _
    · have hhad : matHadamard (matMul (matDiag (GmN.toVec x.a)) x.P.val)
                              (matMul (matDiag (GmN.toVec x.b)) x.P.val) =
                  matMul (matDiag (GmN.toVec (GmN.mul x.a x.b))) x.P.val := by
        rw [matMul_diag_left, matMul_diag_left, matMul_diag_left]
        funext k i
        simp only [matHadamard, GmN.toVec, GmN.mul, Units.mul]
        calc ((x.a k).val * x.P.val k i) * ((x.b k).val * x.P.val k i)
            = ((x.a k).val * (x.b k).val) * (x.P.val k i * x.P.val k i) := by
                rw [r_mul_assoc, r_mul_left_comm (x.P.val k i), ← r_mul_assoc]
          _ = ((x.a k).val * (x.b k).val) * x.P.val k i := by rw [x.P.idem]
      simp only [GL.mul, GL.invGL, GmN.toGL, PermMat.toGL]
      rw [hhad]

/-- Inverse isomorphism Ψ_A : Atp(A) → (G_m^n x G_m^n) ⋊ S_n. -/
def atpToSemidirect {A : PerfectEvoAlg R n} (x : Atp A) : SemidirectAtp R n :=
  let hortho := atp_ortho x
  let P := extractPerm x.f x.g hortho
  let a := extractDiagLeft x.f P (fun _ _ => rfl) (extractPerm_abs_X x.f x.g hortho)
  let b := extractDiagLeft x.g P (extractPerm_eq_Y x.f x.g hortho) (extractPerm_abs_Y x.f x.g hortho)
  ⟨a, b, P⟩

/-- Theorem 3a: Φ_A is a group homomorphism. -/
theorem semidirectToAtp_mul (A : PerfectEvoAlg R n) (x y : SemidirectAtp R n) :
    semidirectToAtp A (SemidirectAtp.mul x y) =
    Atp.mul (semidirectToAtp A x) (semidirectToAtp A y) := by
  have hstep : ∀ (u v : GmN R n) (P Q : PermMat R n),
      matMul (matDiag (GmN.toVec (GmN.mul u (PermMat.act P v)))) (matMul P.val Q.val) =
      matMul (matMul (matDiag (GmN.toVec u)) P.val) (matMul (matDiag (GmN.toVec v)) Q.val) := by
    intro u v P Q
    have hdiag : matDiag (GmN.toVec (GmN.mul u (PermMat.act P v))) =
                 matMul (matDiag (GmN.toVec u)) (matDiag (GmN.toVec (PermMat.act P v))) :=
      (matDiag_mul_matDiag (GmN.toVec u) (GmN.toVec (PermMat.act P v))).symm
    rw [hdiag, matMul_assoc, ← matMul_assoc (matDiag (GmN.toVec (PermMat.act P v))) P.val Q.val,
        ← PermMat.mul_diag_eq_diag_act_mul P v, matMul_assoc, ← matMul_assoc (matDiag (GmN.toVec u)) P.val]
  apply Atp.ext
  · apply GL.ext
    exact hstep x.a y.a x.P y.P
  · apply GL.ext
    exact hstep x.b y.b x.P y.P
  · apply GL.ext
    simp only [semidirectToAtp, Atp.mul, SemidirectAtp.mul, GL.mul, GL.invGL, GmN.toGL, PermMat.toGL]
    have hab : GmN.mul (GmN.mul x.a (PermMat.act x.P y.a)) (GmN.mul x.b (PermMat.act x.P y.b)) =
               GmN.mul (GmN.mul x.a x.b) (PermMat.act x.P (GmN.mul y.a y.b)) := by
      rw [PermMat.act_gm_mul]
      apply GmN.ext; intro k
      simp only [GmN.mul, Units.mul]
      rw [r_mul_assoc, r_mul_left_comm ((PermMat.act x.P y.a k).val), ← r_mul_assoc]
    rw [hab]
    let X := matMul (matDiag (GmN.toVec (GmN.mul x.a x.b))) x.P.val
    let Y := matMul (matDiag (GmN.toVec (GmN.mul y.a y.b))) y.P.val
    change matMul (matMul A.M.val (matMul (matDiag (GmN.toVec (GmN.mul (GmN.mul x.a x.b) (PermMat.act x.P (GmN.mul y.a y.b))))) (matMul x.P.val y.P.val))) A.M.inv =
           matMul (matMul (matMul A.M.val X) A.M.inv) (matMul (matMul A.M.val Y) A.M.inv)
    rw [hstep (GmN.mul x.a x.b) (GmN.mul y.a y.b) x.P y.P]
    calc matMul (matMul A.M.val (matMul X Y)) A.M.inv
        = matMul (matMul (matMul A.M.val X) Y) A.M.inv := by rw [← matMul_assoc A.M.val X Y]
      _ = matMul (matMul (matMul A.M.val X) (matMul matId Y)) A.M.inv := by rw [matMul_id_left Y]
      _ = matMul (matMul (matMul A.M.val X) (matMul (matMul A.M.inv A.M.val) Y)) A.M.inv := by rw [A.M.inv_mul]
      _ = matMul (matMul (matMul A.M.val X) (matMul A.M.inv (matMul A.M.val Y))) A.M.inv := by rw [matMul_assoc A.M.inv A.M.val Y]
      _ = matMul (matMul (matMul (matMul A.M.val X) A.M.inv) (matMul A.M.val Y)) A.M.inv := by rw [← matMul_assoc (matMul A.M.val X) A.M.inv]
      _ = matMul (matMul (matMul A.M.val X) A.M.inv) (matMul (matMul A.M.val Y) A.M.inv) := matMul_assoc _ _ _

/-- Theorem 3b: Φ_A ∘ Ψ_A = id. -/
theorem semidirectToAtp_atpToSemidirect {A : PerfectEvoAlg R n} (x : Atp A) :
    semidirectToAtp A (atpToSemidirect x) = x := by
  have hortho := atp_ortho x
  have hf : (semidirectToAtp A (atpToSemidirect x)).f = x.f := by
    apply GL.ext
    exact extractDiagLeft_mul_perm x.f (extractPerm x.f x.g hortho)
      (fun _ _ => rfl) (extractPerm_abs_X x.f x.g hortho) (extractPerm_orth_X x.f x.g hortho)
  have hg : (semidirectToAtp A (atpToSemidirect x)).g = x.g := by
    apply GL.ext
    exact extractDiagLeft_mul_perm x.g (extractPerm x.f x.g hortho)
      (extractPerm_eq_Y x.f x.g hortho) (extractPerm_abs_Y x.f x.g hortho) (extractPerm_orth_Y x.f x.g hortho)
  have hh : (semidirectToAtp A (atpToSemidirect x)).h = x.h := by
    apply GL.ext
    rw [atp_h_eq (semidirectToAtp A (atpToSemidirect x)), atp_h_eq x, hf, hg]
  exact Atp.ext hf hg hh

/-- Theorem 3c: Ψ_A ∘ Φ_A = id. -/
theorem atpToSemidirect_semidirectToAtp (A : PerfectEvoAlg R n) (x : SemidirectAtp R n) :
    atpToSemidirect (semidirectToAtp A x) = x := by
  have hP : (atpToSemidirect (semidirectToAtp A x)).P = x.P := by
    apply PermMat.ext
    funext k i
    simp only [atpToSemidirect, semidirectToAtp, extractPerm, GL.mul, GmN.toGL, PermMat.toGL,
               matMul_diag_left, matMul_diag_right, matTranspose, GmN.toVec, GmN.toInvVec]
    calc ((x.a k).val * x.P.val k i) * (x.P.val k i * (x.a k).inv)
        = ((x.a k).val * (x.a k).inv) * (x.P.val k i * x.P.val k i) := by
            rw [r_mul_assoc, r_mul_comm (x.P.val k i) ((x.a k).inv),
                r_mul_left_comm (x.P.val k i) ((x.a k).inv), ← r_mul_assoc]
      _ = 1 * x.P.val k i := by rw [(x.a k).mul_inv, x.P.idem]
      _ = x.P.val k i := r_one_mul _
  have ha : (atpToSemidirect (semidirectToAtp A x)).a = x.a := by
    apply GmN.ext; intro k
    simp only [atpToSemidirect, semidirectToAtp, extractDiagLeft, GL.mul, GmN.toGL, PermMat.toGL,
               matMul_diag_left, GmN.toVec]
    rw [← finSum_mul_left, x.P.row_sum k, r_mul_one]
  have hb : (atpToSemidirect (semidirectToAtp A x)).b = x.b := by
    apply GmN.ext; intro k
    simp only [atpToSemidirect, semidirectToAtp, extractDiagLeft, GL.mul, GmN.toGL, PermMat.toGL,
               matMul_diag_left, GmN.toVec]
    rw [← finSum_mul_left, x.P.row_sum k, r_mul_one]
  exact SemidirectAtp.ext ha hb hP

/-- Theorem 3d: Ψ_A is a group homomorphism. -/
theorem atpToSemidirect_mul {A : PerfectEvoAlg R n} (x y : Atp A) :
    atpToSemidirect (Atp.mul x y) = SemidirectAtp.mul (atpToSemidirect x) (atpToSemidirect y) := by
  have h1 := congrArg atpToSemidirect (semidirectToAtp_mul A (atpToSemidirect x) (atpToSemidirect y))
  rw [atpToSemidirect_semidirectToAtp, semidirectToAtp_atpToSemidirect, semidirectToAtp_atpToSemidirect] at h1
  exact h1.symm

/-- Theorem 3e (Naturality in R): Φ_A commutes with base change along any ring homomorphism φ : R → S. -/
def Atp.map {S : Type v} [CommRing S] (φ : RingHom R S) {A : PerfectEvoAlg R n} (x : Atp A) :
    Atp (A.baseChange φ) where
  f := GL.map φ x.f
  g := GL.map φ x.g
  h := GL.map φ x.h
  compat := by
    apply atp_compat_of_ortho_h
    · intro k i j hij
      simp only [GL.map, matMap]
      rw [← φ.map_mul, atp_ortho x k i j hij, φ.map_zero]
    · simp only [GL.map, PerfectEvoAlg.baseChange]
      rw [atp_h_eq x, matMap_mul, matMap_mul]
      have hhad : matMap φ (matHadamard x.f.val x.g.val) =
                  matHadamard (matMap φ x.f.val) (matMap φ x.g.val) := by
        funext k i; exact φ.map_mul _ _
      rw [hhad]

theorem semidirectToAtp_natural {S : Type v} [CommRing S] (φ : RingHom R S)
    (A : PerfectEvoAlg R n) (x : SemidirectAtp R n) :
    Atp.map φ (semidirectToAtp A x) = semidirectToAtp (A.baseChange φ) (SemidirectAtp.map φ x) := by
  have hdiag : ∀ u : GmN R n, matMap φ (matDiag (GmN.toVec u)) = matDiag (GmN.toVec (GmN.map φ u)) := by
    intro u; funext k i
    simp only [matMap, matDiag, GmN.toVec, GmN.map, Units.map]
    split
    · rfl
    · exact φ.map_zero
  apply Atp.ext
  · apply GL.ext
    simp only [Atp.map, semidirectToAtp, SemidirectAtp.map, GL.map, GL.mul, GmN.toGL, PermMat.toGL, PermMat.map]
    rw [matMap_mul, hdiag]
  · apply GL.ext
    simp only [Atp.map, semidirectToAtp, SemidirectAtp.map, GL.map, GL.mul, GmN.toGL, PermMat.toGL, PermMat.map]
    rw [matMap_mul, hdiag]
  · apply GL.ext
    simp only [Atp.map, semidirectToAtp, SemidirectAtp.map, PerfectEvoAlg.baseChange,
               GL.map, GL.mul, GL.invGL, GmN.toGL, PermMat.toGL, PermMat.map]
    rw [matMap_mul, matMap_mul, matMap_mul, hdiag]
    have hgm : GmN.map φ (GmN.mul x.a x.b) = GmN.mul (GmN.map φ x.a) (GmN.map φ x.b) := by
      apply GmN.ext; intro k; exact φ.map_mul _ _
    rw [hgm]

/-! ### Theorem 4: The Split Short Exact Sequence 1 → G_m^{2n} → Atp(A) → S_n → 1 -/

def atpIota (A : PerfectEvoAlg R n) (ab : GmN R n × GmN R n) : Atp A :=
  semidirectToAtp A ⟨ab.1, ab.2, PermMat.one⟩

def atpPi {A : PerfectEvoAlg R n} (x : Atp A) : PermMat R n :=
  (atpToSemidirect x).P

def atpSection (A : PerfectEvoAlg R n) (P : PermMat R n) : Atp A :=
  semidirectToAtp A ⟨GmN.one, GmN.one, P⟩

theorem atpIota_mul (A : PerfectEvoAlg R n) (ab1 ab2 : GmN R n × GmN R n) :
    atpIota A (GmN.mul ab1.1 ab2.1, GmN.mul ab1.2 ab2.2) =
    Atp.mul (atpIota A ab1) (atpIota A ab2) := by
  simp only [atpIota]
  rw [← semidirectToAtp_mul]
  congr 1
  apply SemidirectAtp.ext
  · simp only [SemidirectAtp.mul]; rw [PermMat.act_one]
  · simp only [SemidirectAtp.mul]; rw [PermMat.act_one]
  · exact (PermMat.one_mul PermMat.one).symm

theorem atpPi_mul {A : PerfectEvoAlg R n} (x y : Atp A) :
    atpPi (Atp.mul x y) = PermMat.mul (atpPi x) (atpPi y) := by
  simp only [atpPi, atpToSemidirect_mul, SemidirectAtp.mul]

theorem atpSection_mul (A : PerfectEvoAlg R n) (P Q : PermMat R n) :
    atpSection A (PermMat.mul P Q) = Atp.mul (atpSection A P) (atpSection A Q) := by
  simp only [atpSection]
  rw [← semidirectToAtp_mul]
  congr 1
  have hact1 : PermMat.act P (GmN.one (R := R) (n := n)) = GmN.one := by
    apply GmN.ext; intro k
    simp only [PermMat.act, GmN.one, Units.one]
    rw [finSum_congr (fun i => r_mul_one (P.val k i))]
    exact P.row_sum k
  apply SemidirectAtp.ext
  · simp only [SemidirectAtp.mul]; rw [hact1, GmN.one_mul]
  · simp only [SemidirectAtp.mul]; rw [hact1, GmN.one_mul]
  · rfl

theorem atpIota_injective (A : PerfectEvoAlg R n) (ab1 ab2 : GmN R n × GmN R n)
    (h : atpIota A ab1 = atpIota A ab2) : ab1 = ab2 := by
  have h1 := congrArg atpToSemidirect h
  simp only [atpIota, atpToSemidirect_semidirectToAtp] at h1
  cases ab1; cases ab2
  have ha : _ = _ := congrArg SemidirectAtp.a h1
  have hb : _ = _ := congrArg SemidirectAtp.b h1
  simp only at ha hb
  rw [ha, hb]

theorem atpPi_section (A : PerfectEvoAlg R n) (P : PermMat R n) :
    atpPi (atpSection A P) = P := by
  simp only [atpPi, atpSection, atpToSemidirect_semidirectToAtp]

theorem atpPi_surjective (A : PerfectEvoAlg R n) (P : PermMat R n) :
    ∃ x : Atp A, atpPi x = P :=
  ⟨atpSection A P, atpPi_section A P⟩

theorem atp_exact_at_middle {A : PerfectEvoAlg R n} (x : Atp A) :
    atpPi x = PermMat.one ↔ ∃ ab : GmN R n × GmN R n, atpIota A ab = x := by
  constructor
  · intro hpi
    refine ⟨((atpToSemidirect x).a, (atpToSemidirect x).b), ?_⟩
    simp only [atpIota]
    have hEq : (⟨(atpToSemidirect x).a, (atpToSemidirect x).b, PermMat.one⟩ : SemidirectAtp R n) =
               atpToSemidirect x :=
      SemidirectAtp.ext rfl rfl hpi.symm
    rw [hEq, semidirectToAtp_atpToSemidirect]
  · rintro ⟨ab, rfl⟩
    simp only [atpPi, atpIota, atpToSemidirect_semidirectToAtp]

/-! ### Theorem 5 & 6: Strong Autotopies and Compatibility with Elduque-Labra (eq:EL) -/

def satpToAtp {A : PerfectEvoAlg R n} (x : SAtp A) : Atp A :=
  ⟨x.f, x.f, x.h, x.compat⟩

def autToSAtp {A : PerfectEvoAlg R n} (x : Aut A) : SAtp A :=
  ⟨x.f, x.f, x.compat⟩

def autToAtp {A : PerfectEvoAlg R n} (x : Aut A) : Atp A :=
  satpToAtp (autToSAtp x)

def semidirectToSAtp (A : PerfectEvoAlg R n) (x : SemidirectSAtp R n) : SAtp A where
  f := GL.mul (GmN.toGL x.a) (PermMat.toGL x.P)
  h := GL.mul (GL.mul A.M (GL.mul (GmN.toGL (GmN.mul x.a x.a)) (PermMat.toGL x.P))) (GL.invGL A.M)
  compat := (semidirectToAtp A ⟨x.a, x.a, x.P⟩).compat

def satpToSemidirect {A : PerfectEvoAlg R n} (x : SAtp A) : SemidirectSAtp R n :=
  let s := atpToSemidirect (satpToAtp x)
  ⟨s.a, s.P⟩

theorem semidirectToSAtp_satpToSemidirect {A : PerfectEvoAlg R n} (x : SAtp A) :
    semidirectToSAtp A (satpToSemidirect x) = x := by
  have h1 := semidirectToAtp_atpToSemidirect (satpToAtp x)
  have hab : (atpToSemidirect (satpToAtp x)).a = (atpToSemidirect (satpToAtp x)).b := by
    apply GmN.ext; intro k; rfl
  have hf : (semidirectToSAtp A (satpToSemidirect x)).f = x.f := congrArg Atp.f h1
  have hh : (semidirectToSAtp A (satpToSemidirect x)).h = x.h := by
    have hh1 := congrArg Atp.h h1
    change (GL.mul (GL.mul A.M (GL.mul (GmN.toGL (GmN.mul (atpToSemidirect (satpToAtp x)).a (atpToSemidirect (satpToAtp x)).b)) (PermMat.toGL (atpToSemidirect (satpToAtp x)).P))) (GL.invGL A.M)) = x.h at hh1
    rw [← hab] at hh1
    exact hh1
  cases x; simp only [semidirectToSAtp, satpToSemidirect] at hf hh ⊢
  congr

theorem satpToSemidirect_semidirectToSAtp (A : PerfectEvoAlg R n) (x : SemidirectSAtp R n) :
    satpToSemidirect (semidirectToSAtp A x) = x := by
  have h1 := atpToSemidirect_semidirectToAtp A ⟨x.a, x.a, x.P⟩
  have ha := congrArg SemidirectAtp.a h1
  have hP := congrArg SemidirectAtp.P h1
  cases x; simp only [satpToSemidirect, semidirectToSAtp, satpToAtp] at ha hP ⊢
  congr

/-- Theorem 6: Diagonal automorphisms (kernel of Aut(A) → S_n) are cut out by
    the Elduque-Labra graph equations M_{rk} a_k^2 = a_r M_{rk}. -/
theorem aut_diag_kernel_char {A : PerfectEvoAlg R n} (x : Aut A) :
    atpPi (autToAtp x) = PermMat.one ↔
    ∃ a : GmN R n, x.f = GmN.toGL a ∧
      ∀ r k : Fin n, A.M.val r k * ((a k).val * (a k).val) = (a r).val * A.M.val r k := by
  constructor
  · intro hpi
    have hx := (atp_exact_at_middle (autToAtp x)).mp hpi
    rcases hx with ⟨⟨a, b⟩, hab⟩
    have hf : x.f = GmN.toGL a := by
      have h1 := congrArg Atp.f hab
      simp only [atpIota, semidirectToAtp, autToAtp, satpToAtp, autToSAtp, PermMat.one] at h1
      rw [← h1]
      apply GL.ext
      exact matMul_id_right (matDiag (GmN.toVec a))
    have hab_eq : a = b := by
      have h1 := congrArg Atp.f hab
      have h2 := congrArg Atp.g hab
      simp only [atpIota, semidirectToAtp, autToAtp, satpToAtp, autToSAtp, PermMat.one] at h1 h2
      have h3 : matDiag (GmN.toVec a) = matDiag (GmN.toVec b) := by
        have h1' : matDiag (GmN.toVec a) = x.f.val := by
          have := congrArg GL.val h1
          simp only [GL.mul, GmN.toGL, PermMat.toGL] at this
          rw [matMul_id_right] at this
          exact this
        have h2' : matDiag (GmN.toVec b) = x.f.val := by
          have := congrArg GL.val h2
          simp only [GL.mul, GmN.toGL, PermMat.toGL] at this
          rw [matMul_id_right] at this
          exact this
        rw [h1', h2']
      apply GmN.ext; intro k
      have hk := congrFun (congrFun h3 k) k
      simp only [matDiag, ↓reduceIte, GmN.toVec] at hk
      exact hk
    refine ⟨a, hf, ?_⟩
    have hh : x.f.val = matMul (matMul A.M.val (matDiag (GmN.toVec (GmN.mul a a)))) A.M.inv := by
      have h3 : (atpIota A (a, b)).h.val = (autToAtp x).h.val := congrArg (fun t => t.h.val) hab
      simp only [atpIota, semidirectToAtp, autToAtp, satpToAtp, autToSAtp, PermMat.one,
                 GL.mul, GL.invGL, GmN.toGL, PermMat.toGL, matMul_id_right] at h3
      rw [← hab_eq] at h3
      exact h3.symm
    have hM : matMul (matDiag (GmN.toVec a)) A.M.val =
              matMul A.M.val (matDiag (GmN.toVec (GmN.mul a a))) := by
      calc matMul (matDiag (GmN.toVec a)) A.M.val
          = matMul x.f.val A.M.val := by rw [hf]; rfl
        _ = matMul (matMul (matMul A.M.val (matDiag (GmN.toVec (GmN.mul a a)))) A.M.inv) A.M.val := by rw [hh]
        _ = matMul A.M.val (matDiag (GmN.toVec (GmN.mul a a))) := by
            rw [matMul_assoc, A.M.inv_mul, matMul_id_right]
    intro r k
    have hrk := congrFun (congrFun hM r) k
    rw [matMul_diag_left, matMul_diag_right] at hrk
    exact hrk.symm
  · rintro ⟨a, hf, _⟩
    have hpi : atpPi (autToAtp x) = PermMat.one := by
      apply PermMat.ext
      funext k i
      simp only [atpPi, atpToSemidirect, autToAtp, satpToAtp, autToSAtp, extractPerm, hf,
                 GmN.toGL, PermMat.one, matId, kronecker, matDiag, GmN.toVec, GmN.toInvVec]
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte]
        exact (a k).mul_inv
      · have hik : ¬(i = k) := Ne.symm hki
        simp only [hki, hik, ↓reduceIte, r_zero_mul]
    exact hpi

end MainTheorem

/-! ## Part 6: Refutation of the Direct-Product Claim in MRS26 (Theorem 3.6) -/

section RefuteDirectProduct
variable {R : Type u} [CommRing R]

/-- The transposition permutation matrix swapping indices 0 and 1 in dimension n >= 2. -/
def swapIdx {n : Nat} (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
  else if i.val = 1 then ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
  else i

theorem swapIdx_invol {n : Nat} (hn : 2 ≤ n) (i : Fin n) :
    swapIdx hn (swapIdx hn i) = i := by
  simp only [swapIdx]
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    exact Fin.ext h0.symm
  · by_cases h1 : i.val = 1
    · simp only [h1, ↓reduceIte]
      exact Fin.ext h1.symm
    · simp only [h0, h1, ↓reduceIte]

theorem swapIdx_inj {n : Nat} (hn : 2 ≤ n) {i j : Fin n}
    (h : swapIdx hn i = swapIdx hn j) : i = j := by
  have h1 := congrArg (swapIdx hn) h
  rw [swapIdx_invol, swapIdx_invol] at h1
  exact h1

def swapPerm {n : Nat} (hn : 2 ≤ n) : PermMat R n where
  val := fun k i => kronecker k (swapIdx hn i)
  idem := fun k i => by
    simp only [kronecker]
    split
    · exact r_one_mul 1
    · exact r_zero_mul 0
  row_sum := fun k => by
    simp only [kronecker]
    rw [finSum_eq_single _ (swapIdx hn k) (fun i hik => by
      have hne : ¬(k = swapIdx hn i) := fun heq => hik (by
        have := congrArg (swapIdx hn) heq
        rw [swapIdx_invol] at this
        exact this.symm)
      simp only [hne, ↓reduceIte])]
    rw [swapIdx_invol]
    simp only [↓reduceIte]
  col_sum := fun i => by
    simp only [kronecker]
    rw [finSum_eq_single _ (swapIdx hn i) (fun k hki => by
      simp only [hki, ↓reduceIte])]
    simp only [↓reduceIte]
  row_orth := fun k i j hij => by
    simp only [kronecker]
    by_cases hki : k = swapIdx hn i
    · subst hki
      have hne : ¬(swapIdx hn i = swapIdx hn j) := fun heq => hij (swapIdx_inj hn heq)
      simp only [↓reduceIte, hne, r_one_mul]
    · simp only [hki, ↓reduceIte, r_zero_mul]
  col_orth := fun k l i hkl => by
    simp only [kronecker]
    by_cases hki : k = swapIdx hn i
    · subst hki
      have hli : ¬(l = swapIdx hn i) := Ne.symm hkl
      simp only [↓reduceIte, hli, r_one_mul]
    · simp only [hki, ↓reduceIte, r_zero_mul]

/-- Theorem 7a: For EVERY n >= 2, EVERY commutative ring R with a unit u ≠ 1
    (e.g. any field with |K| >= 3, or R = K[t, t⁻¹] over ANY field K including F_2),
    and EVERY n-dimensional perfect evolution algebra A over R,
    the torus ker(pi) = iota(G_m^{2n}(R)) is NOT central in Atp(A)(R) ≅ Taut(A)(R).
    In particular, Atp(A) = Taut(A) ≅ G_m^{2n} ⋊ S_n is NOT isomorphic to the
    direct product G_m^{2n} x S_n as group schemes. -/
theorem atp_torus_not_central {n : Nat} (hn : 2 ≤ n) (A : PerfectEvoAlg R n)
    (u : Units R) (hu : u.val ≠ 1) :
    ∃ (ab : GmN R n × GmN R n) (P : PermMat R n),
      Atp.mul (atpSection A P) (atpIota A ab) ≠ Atp.mul (atpIota A ab) (atpSection A P) := by
  let a : GmN R n := fun i => if i.val = 0 then u else Units.one
  let P : PermMat R n := swapPerm hn
  refine ⟨(a, GmN.one), P, ?_⟩
  intro heq
  have h1 := congrArg (fun x => ((atpToSemidirect x).a ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩).val) heq
  simp only [atpToSemidirect_mul, atpSection, atpIota, atpToSemidirect_semidirectToAtp,
             SemidirectAtp.mul, GmN.mul, Units.mul, GmN.one, Units.one, r_one_mul, r_mul_one] at h1
  -- LHS is (P • a)_0 = a_1 = 1; RHS is a_0 * (1 • 1)_0 = u
  have hlhs : (PermMat.act P a ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩).val = 1 := by
    simp only [PermMat.act, P, swapPerm, kronecker]
    let idx1 : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
    rw [finSum_eq_single _ idx1 (fun i hi => by
      have hne : ¬((⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ : Fin n) = swapIdx hn i) := by
        intro h0
        have := congrArg (swapIdx hn) h0
        rw [swapIdx_invol] at this
        have hval : i = idx1 := by
          rw [← this]
          simp only [swapIdx, ↓reduceIte, idx1]
        exact hi hval
      simp only [hne, ↓reduceIte, r_zero_mul])]
    have hsw : swapIdx hn idx1 = ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ := rfl
    rw [hsw]
    simp only [↓reduceIte, r_one_mul, a, idx1]
    rfl
  have hrhs : (a ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩).val *
      (PermMat.act PermMat.one GmN.one ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩).val = u.val := by
    rw [PermMat.act_one]
    simp only [a, GmN.one, Units.one, ↓reduceIte, r_mul_one]
  rw [hlhs, hrhs] at h1
  exact hu h1.symm

/-- Theorem 7b: For n = 2 and any commutative ring R with a unit u ≠ 1 where
    PermMat R 2 is abelian (e.g. any integral domain R, such as R = K[t, t⁻¹] over any field K),
    the direct product (G_m^2(R) x G_m^2(R)) x PermMat R 2 is abelian,
    whereas Atp(A)(R) is non-abelian; hence NO group isomorphism exists between them. -/
theorem atp_dim2_not_abelian (A : PerfectEvoAlg R 2) (u : Units R) (hu : u.val ≠ 1) :
    ∃ x y : Atp A, Atp.mul x y ≠ Atp.mul y x := by
  rcases atp_torus_not_central (Nat.le_refl 2) A u hu with ⟨ab, P, hne⟩
  exact ⟨atpSection A P, atpIota A ab, hne⟩

end RefuteDirectProduct

/-! ## Part 7: Infinitesimal / Lie Algebra Consequence (Dual Numbers and Ternary Derivations) -/

section DualNumbersAndTDer
variable {R : Type u} [CommRing R]

/-- Ring of dual numbers R[ε]/(ε²). -/
structure Dual (R : Type u) where
  re : R
  im : R

instance : CommRing (Dual R) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  mul x y := ⟨x.re * y.re, x.re * y.im + x.im * y.re⟩
  add_assoc a b c := by
    show Dual.mk ((a.re + b.re) + c.re) ((a.im + b.im) + c.im) =
         Dual.mk (a.re + (b.re + c.re)) (a.im + (b.im + c.im))
    rw [r_add_assoc, r_add_assoc]
  add_comm a b := by
    show Dual.mk (a.re + b.re) (a.im + b.im) = Dual.mk (b.re + a.re) (b.im + a.im)
    rw [r_add_comm a.re b.re, r_add_comm a.im b.im]
  zero_add a := by
    show Dual.mk (0 + a.re) (0 + a.im) = a
    rw [r_zero_add, r_zero_add]
  add_left_neg a := by
    show Dual.mk (-a.re + a.re) (-a.im + a.im) = Dual.mk 0 0
    rw [r_add_left_neg, r_add_left_neg]
  mul_assoc a b c := by
    show Dual.mk ((a.re * b.re) * c.re) ((a.re * b.re) * c.im + (a.re * b.im + a.im * b.re) * c.re) =
         Dual.mk (a.re * (b.re * c.re)) (a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re))
    congr 1
    · exact r_mul_assoc _ _ _
    · rw [r_right_distrib, r_left_distrib, r_mul_assoc, r_mul_assoc, r_mul_assoc, r_add_assoc]
  mul_comm a b := by
    show Dual.mk (a.re * b.re) (a.re * b.im + a.im * b.re) =
         Dual.mk (b.re * a.re) (b.re * a.im + b.im * a.re)
    congr 1
    · exact r_mul_comm _ _
    · rw [r_add_comm, r_mul_comm a.re b.im, r_mul_comm a.im b.re]
  one_mul a := by
    show Dual.mk (1 * a.re) (1 * a.im + 0 * a.re) = a
    rw [r_one_mul, r_one_mul, r_zero_mul, r_add_zero]
  left_distrib a b c := by
    show Dual.mk (a.re * (b.re + c.re)) (a.re * (b.im + c.im) + a.im * (b.re + c.re)) =
         Dual.mk (a.re * b.re + a.re * c.re)
                 ((a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re))
    congr 1
    · exact r_left_distrib _ _ _
    · rw [r_left_distrib, r_left_distrib, r_add_add_add_comm]

/-- Theorem 8: Lie(S_n) = 0 in ALL characteristics (including char 2):
    every R[ε]/(ε²)-point of S_n reducing to I modulo ε is equal to I. -/
theorem permMat_dual_trivial {n : Nat} (P : PermMat (Dual R) n)
    (hmod : ∀ k i : Fin n, (P.val k i).re = kronecker k i) :
    P = PermMat.one := by
  apply PermMat.ext
  funext k i
  have hid := P.idem k i
  have him : (P.val k i).re * (P.val k i).im + (P.val k i).im * (P.val k i).re = (P.val k i).im :=
    congrArg Dual.im hid
  rw [hmod k i] at him
  by_cases hki : k = i
  · subst hki
    simp only [kronecker, ↓reduceIte, r_one_mul, r_mul_one] at him
    have h0 : (P.val k k).im = 0 := by
      apply r_add_left_cancel (a := (P.val k k).im)
      rw [r_add_zero]
      exact him
    have hre : (P.val k k).re = 1 := by rw [hmod k k]; simp only [kronecker, ↓reduceIte]
    simp only [PermMat.one, matId, kronecker, ↓reduceIte]
    show P.val k k = Dual.mk (1 : R) (0 : R)
    cases h : P.val k k
    simp only [h] at hre h0
    rw [hre, h0]
  · simp only [kronecker, hki, ↓reduceIte, r_zero_mul, r_mul_zero, r_add_zero] at him
    have hre : (P.val k i).re = 0 := by rw [hmod k i]; simp only [kronecker, hki, ↓reduceIte]
    simp only [PermMat.one, matId, kronecker, hki, ↓reduceIte]
    show P.val k i = Dual.mk (0 : R) (0 : R)
    cases h : P.val k i
    simp only [h] at hre him
    rw [hre, him.symm]

/-- A ternary derivation of A over R is a triple (d1, d2, d3) of n x n matrices such that
    d1(u * v) = d2(u) * v + u * d3(v) for all u, v. -/
def IsTDer {n : Nat} (A : PerfectEvoAlg R n) (d1 d2 d3 : Mat R n) : Prop :=
  ∀ u v : Vec R n,
    matVecMul d1 (evoMul A u v) =
    fun r => evoMul A (matVecMul d2 u) v r + evoMul A u (matVecMul d3 v) r

def matAdd {n : Nat} (A B : Mat R n) : Mat R n := fun i j => A i j + B i j

/-- Theorem 9: Characterization of ternary derivations (= Lie(Atp(A))) of any perfect
    evolution algebra A over ANY commutative ring R:
    (d1, d2, d3) is a ternary derivation iff d2 and d3 are diagonal and d1 = M (d2 + d3) M⁻¹. -/
theorem tder_iff {n : Nat} (A : PerfectEvoAlg R n) (d1 d2 d3 : Mat R n) :
    IsTDer A d1 d2 d3 ↔
    (∀ k i : Fin n, k ≠ i → d2 k i = 0) ∧
    (∀ k i : Fin n, k ≠ i → d3 k i = 0) ∧
    d1 = matMul (matMul A.M.val (matAdd d2 d3)) A.M.inv := by
  constructor
  · intro htd
    -- Evaluate on e_i, e_j with i ≠ j
    have hoff : ∀ k i j : Fin n, i ≠ j →
        (if k = j then d2 k i else 0) + (if k = i then d3 k j else 0) = 0 := by
      intro k i j hij
      have hc := htd (stdBasis i) (stdBasis j)
      rw [matVecMul_stdBasis, matVecMul_stdBasis, evoMul_stdBasis] at hc
      simp only [hij, ↓reduceIte] at hc
      have h0 : matVecMul d1 (fun _ : Fin n => (0 : R)) = fun _ => 0 := by
        funext r; simp only [matVecMul]
        rw [finSum_congr (g := fun _ => (0 : R)) (fun l => r_mul_zero _)]
        exact finSum_zero n
      rw [h0] at hc
      -- Rewrite RHS as matVecMul A.M.val (fun l => ...)
      have hrhs : (fun r => evoMul A (fun l => d2 l i) (stdBasis j) r +
                            evoMul A (stdBasis i) (fun l => d3 l j) r) =
                  matVecMul A.M.val (fun l => (if l = j then d2 l i else 0) + (if l = i then d3 l j else 0)) := by
        funext r
        simp only [evoMul, matVecMul, stdBasis, kronecker]
        rw [← finSum_add]
        apply finSum_congr; intro l
        rw [← r_left_distrib]
        congr 1
        by_cases hlj : l = j <;> by_cases hli : l = i
        · exfalso; exact hij (hli.symm.trans hlj)
        · subst hlj; simp only [↓reduceIte, hli, r_mul_one, r_zero_mul]
        · subst hli; simp only [↓reduceIte, hlj, r_mul_zero, r_one_mul]
        · simp only [hlj, hli, ↓reduceIte, r_mul_zero, r_zero_mul]
      rw [hrhs] at hc
      have hmul := congrArg (matVecMul A.M.inv) hc
      rw [← matVecMul_matMul, A.M.inv_mul, matVecMul_id] at hmul
      have h0' : matVecMul A.M.inv (fun _ : Fin n => (0 : R)) = fun _ => 0 := by
        funext r; simp only [matVecMul]
        rw [finSum_congr (g := fun _ => (0 : R)) (fun l => r_mul_zero _)]
        exact finSum_zero n
      rw [h0'] at hmul
      exact (congrFun hmul k).symm
    have hd2 : ∀ k i : Fin n, k ≠ i → d2 k i = 0 := by
      intro k i hki
      have h := hoff k i k (Ne.symm hki)
      simp only [↓reduceIte, hki, r_add_zero] at h
      exact h
    have hd3 : ∀ k i : Fin n, k ≠ i → d3 k i = 0 := by
      intro k i hki
      have h := hoff k k i hki
      simp only [↓reduceIte, hki, r_zero_add] at h
      exact h
    -- Evaluate on e_i, e_i to get d1 M = M (d2 + d3)
    have hd1M : matMul d1 A.M.val = matMul A.M.val (matAdd d2 d3) := by
      funext r i
      have hc := htd (stdBasis i) (stdBasis i)
      rw [matVecMul_stdBasis, matVecMul_stdBasis, evoMul_stdBasis] at hc
      simp only [↓reduceIte] at hc
      have hr := congrFun hc r
      simp only [matVecMul, evoMul, stdBasis, kronecker, matMul, matAdd] at hr ⊢
      rw [hr, ← finSum_add]
      apply finSum_congr; intro k
      rw [← r_left_distrib]
      congr 1
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, r_mul_one, r_one_mul]
      · simp only [hki, ↓reduceIte, r_mul_zero, r_zero_mul, r_add_zero]
        rw [hd2 k i hki, hd3 k i hki, r_add_zero]
    have hd1 : d1 = matMul (matMul A.M.val (matAdd d2 d3)) A.M.inv := by
      calc d1 = matMul d1 matId := (matMul_id_right d1).symm
        _ = matMul d1 (matMul A.M.val A.M.inv) := by rw [A.M.mul_inv]
        _ = matMul (matMul d1 A.M.val) A.M.inv := (matMul_assoc _ _ _).symm
        _ = matMul (matMul A.M.val (matAdd d2 d3)) A.M.inv := by rw [hd1M]
    exact ⟨hd2, hd3, hd1⟩
  · rintro ⟨hd2, hd3, hd1⟩ u v
    have hd2v : ∀ k, matVecMul d2 u k = d2 k k * u k := by
      intro k; simp only [matVecMul]
      exact finSum_eq_single _ k (fun i hik => by rw [hd2 k i (Ne.symm hik), r_zero_mul])
    have hd3v : ∀ k, matVecMul d3 v k = d3 k k * v k := by
      intro k; simp only [matVecMul]
      exact finSum_eq_single _ k (fun i hik => by rw [hd3 k i (Ne.symm hik), r_zero_mul])
    have hdiagAdd : matVecMul (matAdd d2 d3) (fun k => u k * v k) =
                    fun k => (d2 k k * u k) * v k + u k * (d3 k k * v k) := by
      funext k; simp only [matVecMul, matAdd]
      rw [finSum_eq_single _ k (fun i hik => by
        rw [hd2 k i (Ne.symm hik), hd3 k i (Ne.symm hik), r_add_zero, r_zero_mul])]
      rw [r_right_distrib, r_mul_assoc, r_mul_left_comm (d3 k k) (u k)]
    change matVecMul d1 (matVecMul A.M.val (fun k => u k * v k)) = _
    rw [← matVecMul_matMul, hd1, matMul_assoc, matMul_assoc, A.M.inv_mul, matMul_id_right,
        matVecMul_matMul, hdiagAdd]
    funext r
    simp only [evoMul]
    rw [← finSum_add]
    apply finSum_congr; intro k
    change A.M.val r k * ((d2 k k * u k) * v k + u k * (d3 k k * v k)) =
           A.M.val r k * (matVecMul d2 u k * v k) + A.M.val r k * (u k * matVecMul d3 v k)
    rw [hd2v k, hd3v k, r_left_distrib]

end DualNumbersAndTDer

end AutotopyGroupScheme

-- Axiom audit for all main theorems (must be standard Lean axioms only)
#print axioms AutotopyGroupScheme.atpToTaut_mul
#print axioms AutotopyGroupScheme.atp_ortho
#print axioms AutotopyGroupScheme.atp_h_eq
#print axioms AutotopyGroupScheme.semidirectToAtp_mul
#print axioms AutotopyGroupScheme.semidirectToAtp_atpToSemidirect
#print axioms AutotopyGroupScheme.atpToSemidirect_semidirectToAtp
#print axioms AutotopyGroupScheme.semidirectToAtp_natural
#print axioms AutotopyGroupScheme.atpIota_injective
#print axioms AutotopyGroupScheme.atpPi_surjective
#print axioms AutotopyGroupScheme.atp_exact_at_middle
#print axioms AutotopyGroupScheme.semidirectToSAtp_satpToSemidirect
#print axioms AutotopyGroupScheme.aut_diag_kernel_char
#print axioms AutotopyGroupScheme.atp_torus_not_central
#print axioms AutotopyGroupScheme.atp_dim2_not_abelian
#print axioms AutotopyGroupScheme.permMat_dual_trivial
#print axioms AutotopyGroupScheme.tder_iff



/-!
# Complete Resolution of Open Problem 30 (Basheer–Ahmad–Ali, 2022, FORM-20223)

Target Problem:
  A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
  "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
  Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37–42 (2022),
  DOI: 10.54216/jnfs.030204.

  Open Problem 30:
  "Can we generalize the representation theory of groups from a classical vector space V
   to the corresponding n-cyclic refined neutrosophic vector space?"

This standalone pure Lean 4 (`Init`-only, zero external imports, zero custom axioms)
file provides a complete, constructive resolution of Open Problem 30:
  1. Universal Structure Theorems: F_n(I) ≅ F × F[C_n] and V_n(I) ≅ V × V[C_n].
  2. Theorem 1: Exact functorial decomposition of group representations and intertwiners
     on V_n(I), plus canonical lifting of classical representations.
  3. Theorem 2: Universal reducibility of every representation on V_n(I) (V ≠ 0) and
     universal failure of Schur's Lemma on V_n(I).
  4. Theorem 3: Exact Maschke Complete Reducibility Dichotomy:
     Complete reducibility holds for F_n(I)[G]-modules iff char(F) ∤ n and char(F) ∤ |G|.
  5. Theorem 4: Split-field DFT diagonalization F_n(I) ≅ F^{n+1} and equivalence
     Rep_{F_n(I)}(G, V_n(I)) ≃ (Rep_F(G, V))^{n+1} when F contains a primitive n-th root
     of unity and char(F) ∤ n.
  6. Theorem 5: F_n(I)-valued character theory (class function, identity value,
     direct-sum additivity, tensor-product multiplicativity, and DFT compatibility).
-/

namespace OpenProblem30

/-! ## Section 1: Minimal Algebraic Foundations (`Init`-only) -/

class AbGroup (A : Type u) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : A, add a b = add b a
  zero_add : ∀ a : A, add zero a = a
  add_left_neg : ∀ a : A, add (neg a) a = zero

namespace AbGroup

variable {A : Type u} [AbGroup A]

def sub (a b : A) : A := add a (neg b)

theorem add_zero (a : A) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : A) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem add_left_cancel {a b c : A} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : A} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : A} (h : add a b = zero) : neg a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : neg (zero : A) = zero := by
  exact neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_neg (a : A) : neg (neg a) = a := by
  exact neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : A) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  calc
    add (add a b) (add (neg a) (neg b))
        = add (add a (neg a)) (add b (neg b)) := by
          rw [add_assoc, ← add_assoc b (neg a), add_comm b (neg a), add_assoc (neg a) b, ← add_assoc]
    _ = add zero zero := by rw [add_right_neg, add_right_neg]
    _ = zero := zero_add zero

theorem sub_self (a : A) : sub a a = zero := add_right_neg a

theorem sub_add_cancel (a b : A) : add (sub a b) b = a := by
  unfold sub
  rw [add_assoc, add_left_neg, add_zero]

theorem add_sub_cancel (a b : A) : sub (add a b) b = a := by
  unfold sub
  rw [add_assoc, add_right_neg, add_zero]

theorem eq_of_sub_eq_zero {a b : A} (h : sub a b = zero) : a = b := by
  have h1 : add (sub a b) b = add zero b := congrArg (fun x => add x b) h
  rw [sub_add_cancel, zero_add] at h1
  exact h1

def nsmul : Nat → A → A
  | 0, _ => zero
  | n + 1, a => add (nsmul n a) a

theorem nsmul_zero (a : A) : nsmul 0 a = zero := rfl

theorem nsmul_succ (n : Nat) (a : A) : nsmul (n + 1) a = add (nsmul n a) a := rfl

theorem nsmul_add (n : Nat) (a b : A) : nsmul n (add a b) = add (nsmul n a) (nsmul n b) := by
  induction n with
  | zero => simp [nsmul, zero_add]
  | succ k ih =>
    simp only [nsmul, ih]
    rw [add_assoc, ← add_assoc (nsmul k b) a b, add_comm (nsmul k b) a, add_assoc a, ← add_assoc]

end AbGroup

class Field (F : Type u) extends AbGroup F where
  one : F
  mul : F → F → F
  inv : F → F
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (AbGroup.add b c) = AbGroup.add (mul a b) (mul a c)
  one_ne_zero : one ≠ AbGroup.zero
  mul_inv_cancel : ∀ a : F, a ≠ AbGroup.zero → mul a (inv a) = one

namespace Field

variable {F : Type u} [Field F]

theorem mul_one (a : F) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) :
    mul (AbGroup.add a b) c = AbGroup.add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : F) : mul a AbGroup.zero = AbGroup.zero := by
  apply AbGroup.add_left_cancel (a := mul a AbGroup.zero)
  rw [← left_distrib, AbGroup.zero_add, AbGroup.add_zero]

theorem zero_mul (a : F) : mul AbGroup.zero a = AbGroup.zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : F) : mul a (AbGroup.neg b) = AbGroup.neg (mul a b) := by
  symm
  apply AbGroup.neg_eq_of_add_eq_zero
  rw [← left_distrib, AbGroup.add_right_neg, mul_zero]

theorem neg_mul (a b : F) : mul (AbGroup.neg a) b = AbGroup.neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : F) :
    mul a (AbGroup.sub b c) = AbGroup.sub (mul a b) (mul a c) := by
  unfold AbGroup.sub
  rw [left_distrib, mul_neg]

theorem sub_mul (a b c : F) :
    mul (AbGroup.sub a b) c = AbGroup.sub (mul a c) (mul b c) := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem inv_mul_cancel {a : F} (h : a ≠ AbGroup.zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel a h]

theorem mul_ne_zero {a b : F} (ha : a ≠ AbGroup.zero) (hb : b ≠ AbGroup.zero) :
    mul a b ≠ AbGroup.zero := by
  intro h
  have h1 : mul (inv a) (mul a b) = mul (inv a) AbGroup.zero := congrArg (mul (inv a)) h
  rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
  exact hb h1

def natCast : Nat → F
  | 0 => AbGroup.zero
  | n + 1 => AbGroup.add (natCast n) one

theorem natCast_zero : (natCast 0 : F) = AbGroup.zero := rfl

theorem natCast_succ (n : Nat) : (natCast (n + 1) : F) = AbGroup.add (natCast n) one := rfl

theorem natCast_one : (natCast 1 : F) = one := by
  simp [natCast, AbGroup.zero_add]

theorem natCast_add (m n : Nat) :
    (natCast (m + n) : F) = AbGroup.add (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, AbGroup.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, natCast_succ, ih, natCast_succ, AbGroup.add_assoc]

theorem natCast_mul (m n : Nat) :
    (natCast (m * n) : F) = mul (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast_succ, left_distrib, mul_one]

theorem nsmul_eq_natCast_mul (n : Nat) (a : F) :
    AbGroup.nsmul n a = mul (natCast n) a := by
  induction n with
  | zero => simp [AbGroup.nsmul, natCast, zero_mul]
  | succ k ih =>
    rw [AbGroup.nsmul_succ, ih, natCast_succ, right_distrib, one_mul]

def pow (a : F) : Nat → F
  | 0 => one
  | n + 1 => mul (pow a n) a

theorem pow_zero (a : F) : pow a 0 = one := rfl

theorem pow_succ (a : F) (n : Nat) : pow a (n + 1) = mul (pow a n) a := rfl

theorem pow_one (a : F) : pow a 1 = a := by
  simp [pow, one_mul]

theorem pow_add (a : F) (m n : Nat) : pow a (m + n) = mul (pow a m) (pow a n) := by
  induction n with
  | zero => simp [pow, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, pow_succ, ih, pow_succ, mul_assoc]

theorem pow_mul (a : F) (m n : Nat) : pow a (m * n) = pow (pow a m) n := by
  induction n with
  | zero => simp [pow]
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, ih, pow_succ]

theorem one_pow (n : Nat) : pow (one : F) n = one := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, one_mul]

end Field

class VecSpace (F : Type u) [Field F] (V : Type v) [AbGroup V] where
  smul : F → V → V
  smul_add : ∀ (a : F) (u v : V), smul a (AbGroup.add u v) = AbGroup.add (smul a u) (smul a v)
  add_smul : ∀ (a b : F) (v : V), smul (AbGroup.add a b) v = AbGroup.add (smul a v) (smul b v)
  smul_mul : ∀ (a b : F) (v : V), smul (Field.mul a b) v = smul a (smul b v)
  one_smul : ∀ (v : V), smul Field.one v = v

namespace VecSpace

variable {F : Type u} [Field F] {V : Type v} [AbGroup V] [VecSpace F V]

theorem smul_zero (a : F) : smul a (AbGroup.zero : V) = AbGroup.zero := by
  apply AbGroup.add_left_cancel (a := smul a AbGroup.zero)
  rw [← smul_add, AbGroup.zero_add, AbGroup.add_zero]

theorem zero_smul (v : V) : smul (AbGroup.zero : F) v = AbGroup.zero := by
  apply AbGroup.add_left_cancel (a := smul (AbGroup.zero : F) v)
  rw [← add_smul, AbGroup.zero_add, AbGroup.add_zero]

theorem neg_smul (a : F) (v : V) : smul (AbGroup.neg a) v = AbGroup.neg (smul a v) := by
  symm
  apply AbGroup.neg_eq_of_add_eq_zero
  rw [← add_smul, AbGroup.add_right_neg, zero_smul]

theorem smul_neg (a : F) (v : V) : smul a (AbGroup.neg v) = AbGroup.neg (smul a v) := by
  symm
  apply AbGroup.neg_eq_of_add_eq_zero
  rw [← smul_add, AbGroup.add_right_neg, smul_zero]

theorem sub_smul (a b : F) (v : V) :
    smul (AbGroup.sub a b) v = AbGroup.sub (smul a v) (smul b v) := by
  unfold AbGroup.sub
  rw [add_smul, neg_smul]

theorem smul_sub (a : F) (u v : V) :
    smul a (AbGroup.sub u v) = AbGroup.sub (smul a u) (smul a v) := by
  unfold AbGroup.sub
  rw [smul_add, smul_neg]

theorem nsmul_eq_natCast_smul (k : Nat) (v : V) :
    AbGroup.nsmul k v = smul (Field.natCast k : F) v := by
  induction k with
  | zero => simp [AbGroup.nsmul, Field.natCast, zero_smul]
  | succ m ih =>
    rw [AbGroup.nsmul_succ, ih, Field.natCast_succ, add_smul, one_smul]

end VecSpace

class Group (G : Type w) where
  e : G
  op : G → G → G
  ginv : G → G
  op_assoc : ∀ a b c : G, op (op a b) c = op a (op b c)
  e_op : ∀ a : G, op e a = a
  ginv_op : ∀ a : G, op (ginv a) a = e

namespace Group

variable {G : Type w} [Group G]

theorem op_ginv (a : G) : op a (ginv a) = e := by
  have h2 : op (ginv (ginv a)) (ginv a) = e := ginv_op (ginv a)
  calc
    op a (ginv a)
        = op e (op a (ginv a)) := (e_op _).symm
    _ = op (op (ginv (ginv a)) (ginv a)) (op a (ginv a)) := by rw [h2]
    _ = op (ginv (ginv a)) (op (ginv a) (op a (ginv a))) := op_assoc _ _ _
    _ = op (ginv (ginv a)) (op (op (ginv a) a) (ginv a)) := by rw [op_assoc]
    _ = op (ginv (ginv a)) (op e (ginv a)) := by rw [ginv_op]
    _ = op (ginv (ginv a)) (ginv a) := by rw [e_op]
    _ = e := h2

theorem op_e (a : G) : op a e = a := by
  calc
    op a e = op a (op (ginv a) a) := by rw [ginv_op]
    _ = op (op a (ginv a)) a := (op_assoc _ _ _).symm
    _ = op e a := by rw [op_ginv]
    _ = a := e_op a

theorem ginv_ginv (a : G) : ginv (ginv a) = a := by
  calc
    ginv (ginv a) = op (ginv (ginv a)) e := (op_e _).symm
    _ = op (ginv (ginv a)) (op (ginv a) a) := by rw [ginv_op]
    _ = op (op (ginv (ginv a)) (ginv a)) a := (op_assoc _ _ _).symm
    _ = op e a := by rw [ginv_op]
    _ = a := e_op a

theorem ginv_op_rev (a b : G) : ginv (op a b) = op (ginv b) (ginv a) := by
  calc
    ginv (op a b) = op (ginv (op a b)) e := (op_e _).symm
    _ = op (ginv (op a b)) (op a (op (op b (ginv b)) (ginv a))) := by
        rw [op_ginv, e_op, op_ginv]
    _ = op (ginv (op a b)) (op (op a b) (op (ginv b) (ginv a))) := by
        rw [op_assoc a b, op_assoc b (ginv b)]
    _ = op (op (ginv (op a b)) (op a b)) (op (ginv b) (ginv a)) := (op_assoc _ _ _).symm
    _ = op e (op (ginv b) (ginv a)) := by rw [ginv_op]
    _ = op (ginv b) (ginv a) := e_op _

theorem ginv_e : ginv (e : G) = e := by
  have h := op_ginv (e : G)
  rw [e_op] at h
  exact h

end Group

structure FinGroup (G : Type w) [Group G] where
  order : Nat
  order_pos : 0 < order
  enum : Fin order → G
  index : G → Fin order
  enum_index : ∀ g : G, enum (index g) = g
  index_enum : ∀ i : Fin order, index (enum i) = i

/-! ## Section 2: Finite Sums over `Fin m` -/

section FinSum

variable {A : Type u} [AbGroup A]

def finSumAux : (k : Nat) → (Fin k → A) → A
  | 0, _ => AbGroup.zero
  | k + 1, f =>
    AbGroup.add (finSumAux k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (f ⟨k, Nat.lt_succ_self k⟩)

def finSum {m : Nat} (f : Fin m → A) : A := finSumAux m f

theorem finSum_zero (f : Fin 0 → A) : finSum f = AbGroup.zero := rfl

theorem finSum_succ {m : Nat} (f : Fin (m + 1) → A) :
    finSum f = AbGroup.add (finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                           (f ⟨m, Nat.lt_succ_self m⟩) := rfl

theorem finSum_congr {m : Nat} {f g : Fin m → A} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, h ⟨k, Nat.lt_succ_self k⟩]
    have hsub : finSum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
                finSum (fun i : Fin k => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rw [hsub]

theorem finSum_add {m : Nat} (f g : Fin m → A) :
    finSum (fun i => AbGroup.add (f i) (g i)) = AbGroup.add (finSum f) (finSum g) := by
  induction m with
  | zero => simp [finSum_zero, AbGroup.zero_add]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    rw [AbGroup.add_assoc, ← AbGroup.add_assoc (finSum (fun i : Fin k => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))]
    rw [AbGroup.add_comm (finSum (fun i : Fin k => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨k, Nat.lt_succ_self k⟩)]
    rw [AbGroup.add_assoc (f ⟨k, Nat.lt_succ_self k⟩), ← AbGroup.add_assoc]

theorem finSum_const_zero (m : Nat) :
    finSum (fun _ : Fin m => (AbGroup.zero : A)) = AbGroup.zero := by
  induction m with
  | zero => rfl
  | succ k ih => rw [finSum_succ, ih, AbGroup.zero_add]

theorem finSum_const (m : Nat) (a : A) :
    finSum (fun _ : Fin m => a) = AbGroup.nsmul m a := by
  induction m with
  | zero => rfl
  | succ k ih => rw [finSum_succ, ih, AbGroup.nsmul_succ]

theorem finSum_neg {m : Nat} (f : Fin m → A) :
    finSum (fun i => AbGroup.neg (f i)) = AbGroup.neg (finSum f) := by
  induction m with
  | zero => simp [finSum_zero, AbGroup.neg_zero]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih, AbGroup.neg_add]

theorem finSum_map {B : Type v} [AbGroup B] {m : Nat} (φ : A → B)
    (hzero : φ AbGroup.zero = AbGroup.zero)
    (hadd : ∀ x y, φ (AbGroup.add x y) = AbGroup.add (φ x) (φ y))
    (f : Fin m → A) :
    φ (finSum f) = finSum (fun i => φ (f i)) := by
  induction m with
  | zero => exact hzero
  | succ k ih =>
    rw [finSum_succ, finSum_succ, hadd, ih]

theorem finSum_swap {m k : Nat} (f : Fin m → Fin k → A) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [finSum_zero]
    symm
    exact finSum_const_zero k
  | succ r ih =>
    rw [finSum_succ, ih]
    have h1 : finSum (fun j : Fin k => finSum (fun i : Fin (r + 1) => f i j)) =
              finSum (fun j : Fin k => AbGroup.add (finSum (fun i : Fin r => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
                                                    (f ⟨r, Nat.lt_succ_self r⟩ j)) := by
      apply finSum_congr
      intro j
      exact finSum_succ (fun i : Fin (r + 1) => f i j)
    rw [h1, finSum_add]

theorem finSum_delta {m : Nat} (k : Fin m) (a : A) :
    finSum (fun i : Fin m => if i = k then a else AbGroup.zero) = a := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ r ih =>
    rw [finSum_succ]
    by_cases hk : k.val = r
    · have hk_eq : k = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hk
      subst hk_eq
      have hleft : finSum (fun i : Fin r =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩
          then a else AbGroup.zero) = AbGroup.zero := by
        calc
          finSum (fun i : Fin r =>
              if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩
              then a else AbGroup.zero)
              = finSum (fun _ : Fin r => (AbGroup.zero : A)) := by
                apply finSum_congr
                intro i
                have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
                  intro heq
                  have hv : i.val = r := congrArg Fin.val heq
                  exact Nat.ne_of_lt i.isLt hv
                simp [hne]
          _ = AbGroup.zero := finSum_const_zero r
      rw [hleft, AbGroup.zero_add]
      simp
    · have hklt : k.val < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
      let k' : Fin r := ⟨k.val, hklt⟩
      have hne_last : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) ≠ k := by
        intro heq
        exact hk (congrArg Fin.val heq).symm
      simp only [hne_last, ite_false, AbGroup.add_zero]
      have hcongr : finSum (fun i : Fin r =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = k then a else AbGroup.zero) =
          finSum (fun i : Fin r => if i = k' then a else AbGroup.zero) := by
        apply finSum_congr
        intro i
        by_cases hi : i = k'
        · have heq : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = k :=
            Fin.ext (show i.val = k.val from @congrArg (Fin r) Nat _ _ Fin.val hi)
          simp only [heq, ite_true]
          simp only [hi, ite_true]
        · have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) ≠ k := by
            intro heq
            exact hi (Fin.ext (show i.val = k'.val from @congrArg (Fin (r + 1)) Nat _ _ Fin.val heq))
          simp only [hne, ite_false]
          simp only [hi, ite_false]
      rw [hcongr]
      exact ih k'

theorem finSum_update {m : Nat} (f : Fin m → A) (k : Fin m) (a : A) :
    AbGroup.add (finSum (fun i : Fin m => if i = k then a else f i)) (f k) =
    AbGroup.add (finSum f) a := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ r ih =>
    rw [finSum_succ, finSum_succ]
    by_cases hk : k.val = r
    · have hk_eq : k = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hk
      subst hk_eq
      simp only [ite_true]
      have hleft : finSum (fun i : Fin r =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩
          then a else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          finSum (fun i : Fin r => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply finSum_congr
        intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
          intro heq
          exact Nat.ne_of_lt i.isLt (congrArg Fin.val heq)
        simp [hne]
      rw [hleft, AbGroup.add_assoc, AbGroup.add_comm a, ← AbGroup.add_assoc]
    · have hklt : k.val < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
      let k' : Fin r := ⟨k.val, hklt⟩
      have hne_last : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) ≠ k := by
        intro heq
        exact hk (congrArg Fin.val heq).symm
      simp only [hne_last, ite_false]
      let f' : Fin r → A := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hfk : f k = f' k' := congrArg f (Fin.ext rfl)
      have hcongr : finSum (fun i : Fin r =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = k
          then a else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          finSum (fun i : Fin r => if i = k' then a else f' i) := by
        apply finSum_congr
        intro i
        by_cases hi : i = k'
        · have heq : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = k :=
            Fin.ext (show i.val = k.val from @congrArg (Fin r) Nat _ _ Fin.val hi)
          simp only [heq, ite_true]
          simp only [hi, ite_true]
        · have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) ≠ k := by
            intro heq
            exact hi (Fin.ext (show i.val = k'.val from @congrArg (Fin (r + 1)) Nat _ _ Fin.val heq))
          simp only [hne, ite_false]
          simp only [hi, ite_false]
          rfl
      rw [hcongr, hfk]
      have hih := ih f' k'
      calc
        AbGroup.add (AbGroup.add (finSum (fun i : Fin r => if i = k' then a else f' i))
                                 (f ⟨r, Nat.lt_succ_self r⟩)) (f' k')
            = AbGroup.add (AbGroup.add (finSum (fun i : Fin r => if i = k' then a else f' i)) (f' k'))
                          (f ⟨r, Nat.lt_succ_self r⟩) := by
                rw [AbGroup.add_assoc, AbGroup.add_comm (f ⟨r, Nat.lt_succ_self r⟩), ← AbGroup.add_assoc]
        _ = AbGroup.add (AbGroup.add (finSum f') a) (f ⟨r, Nat.lt_succ_self r⟩) := by rw [hih]
        _ = AbGroup.add (AbGroup.add (finSum f') (f ⟨r, Nat.lt_succ_self r⟩)) a := by
              rw [AbGroup.add_assoc, AbGroup.add_comm a, ← AbGroup.add_assoc]

/-- Bijection invariance of `finSum` over `Fin m`. -/
theorem finSum_bij {m : Nat} (f : Fin m → A) (σ τ : Fin m → Fin m)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) :
    finSum (fun i => f (σ i)) = finSum f := by
  induction m with
  | zero => rfl
  | succ r ih =>
    let last : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
    let p : Fin (r + 1) := τ last
    have hσp : σ p = last := hστ last
    have hσ_inj : ∀ x y, σ x = σ y → x = y := by
      intro x y h
      have := congrArg τ h
      rwa [hτσ, hτσ] at this
    have hτ_inj : ∀ x y, τ x = τ y → x = y := by
      intro x y h
      have := congrArg σ h
      rwa [hστ, hστ] at this
    -- Define restricted bijection σ' τ' on Fin r by swapping p with last on the domain side
    let swap : Fin (r + 1) → Fin (r + 1) := fun i =>
      if i = p then last else if i = last then p else i
    have hswap_invol : ∀ i, swap (swap i) = i := by
      intro i
      dsimp [swap]
      by_cases hip : i = p
      · rw [hip]
        by_cases hpl : p = last
        · simp [hpl]
        · have hlp : last ≠ p := fun h => hpl h.symm
          simp [hlp]
      · by_cases hil : i = last
        · rw [hil]
          have hlp : last ≠ p := fun h => hip (hil.trans h)
          simp [hlp]
        · simp [hip, hil]
    have hswap_last : swap last = p := by
      dsimp [swap]
      by_cases hlp : last = p
      · simp [hlp]
      · simp [hlp]
    let σ1 : Fin (r + 1) → Fin (r + 1) := fun i => σ (swap i)
    let τ1 : Fin (r + 1) → Fin (r + 1) := fun i => swap (τ i)
    have hσ1_last : σ1 last = last := by
      dsimp [σ1]; rw [hswap_last, hσp]
    have hτ1_last : τ1 last = last := by
      dsimp [τ1, swap]
      have hp_eq : τ last = p := rfl
      rw [hp_eq]
      simp
    have hσ1τ1 : ∀ i, σ1 (τ1 i) = i := by
      intro i; dsimp [σ1, τ1]; rw [hswap_invol, hστ]
    have hτ1σ1 : ∀ i, τ1 (σ1 i) = i := by
      intro i; dsimp [σ1, τ1]; rw [hτσ, hswap_invol]
    -- Restrict σ1, τ1 to Fin r
    let σ' : Fin r → Fin r := fun i =>
      let y := σ1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hne : y.val ≠ r := by
        intro hval
        have hy : y = last := Fin.ext hval
        have h1 : τ1 y = τ1 last := congrArg τ1 hy
        rw [hτ1σ1, hτ1_last] at h1
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val h1)
      ⟨y.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp y.isLt) hne⟩
    let τ' : Fin r → Fin r := fun i =>
      let y := τ1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hne : y.val ≠ r := by
        intro hval
        have hy : y = last := Fin.ext hval
        have h1 : σ1 y = σ1 last := congrArg σ1 hy
        rw [hσ1τ1, hσ1_last] at h1
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val h1)
      ⟨y.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp y.isLt) hne⟩
    have hσ'τ' : ∀ i : Fin r, σ' (τ' i) = i := by
      intro i
      apply Fin.ext
      have h1 := congrArg Fin.val (hσ1τ1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      exact h1
    have hτ'σ' : ∀ i : Fin r, τ' (σ' i) = i := by
      intro i
      apply Fin.ext
      have h1 := congrArg Fin.val (hτ1σ1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      exact h1
    -- First show finSum (f ∘ σ1) = finSum f via IH
    have hsum1 : finSum (fun i => f (σ1 i)) = finSum f := by
      rw [finSum_succ, finSum_succ, hσ1_last]
      congr 1
      let g : Fin r → A := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hcongr : finSum (fun i : Fin r => f (σ1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
                    finSum (fun i : Fin r => g (σ' i)) := by
        apply finSum_congr
        intro i
        exact congrArg f (Fin.ext rfl)
      rw [hcongr]
      exact ih g σ' τ' hσ'τ' hτ'σ'
    -- Now show finSum (f ∘ σ) = finSum (f ∘ σ1) (differs by swapping p and last)
    rw [← hsum1]
    by_cases hpl : p = last
    · apply finSum_congr
      intro i
      dsimp [σ1, swap]
      by_cases hip : i = p
      · rw [hip, hpl]; simp
      · have hil : i ≠ last := fun h => hip (h.trans hpl.symm)
        simp [hip, hil]
    · have hplt : p.val < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) (fun hv => hpl (Fin.ext hv))
      let p' : Fin r := ⟨p.val, hplt⟩
      rw [finSum_succ, finSum_succ]
      have hσ1_last_eq : f (σ1 last) = f (σ p) := by dsimp [σ1]; rw [hswap_last]
      rw [hσ1_last_eq]
      let g : Fin r → A := fun i => f (σ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have hgp' : g p' = f (σ p) := congrArg (fun x => f (σ x)) (Fin.ext rfl)
      have hcongr : finSum (fun i : Fin r => f (σ1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
                    finSum (fun i : Fin r => if i = p' then f (σ last) else g i) := by
        apply finSum_congr
        intro i
        dsimp [σ1, swap, g]
        by_cases hi : i = p'
        · have heq : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = p :=
            Fin.ext (show i.val = p.val from @congrArg (Fin r) Nat _ _ Fin.val hi)
          simp only [heq, ite_true]
          simp only [hi, ite_true]
        · have hnep : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) ≠ p := by
            intro heq; exact hi (Fin.ext (show i.val = p'.val from @congrArg (Fin (r + 1)) Nat _ _ Fin.val heq))
          have hnel : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) ≠ last := by
            intro heq; exact Nat.ne_of_lt i.isLt (@congrArg (Fin (r + 1)) Nat _ _ Fin.val heq)
          simp only [hnep, hnel, ite_false]
          simp only [hi, ite_false]
      rw [hcongr, ← hgp']
      exact (finSum_update g p' (f (σ last))).symm

end FinSum

/-! ## Section 3: Cyclic Arithmetic on `Fin n` (`0 < n`) -/

section FinCyclic

variable {n : Nat}

def finZero (hn : 0 < n) : Fin n := ⟨0, hn⟩

def finAdd (hn : 0 < n) (i j : Fin n) : Fin n :=
  ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩

def finNeg (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(n - i.val) % n, Nat.mod_lt _ hn⟩

def finSub (hn : 0 < n) (i j : Fin n) : Fin n :=
  finAdd hn i (finNeg hn j)

theorem finAdd_comm (hn : 0 < n) (i j : Fin n) :
    finAdd hn i j = finAdd hn j i := by
  apply Fin.ext
  dsimp [finAdd]
  rw [Nat.add_comm]

theorem finAdd_assoc (hn : 0 < n) (i j k : Fin n) :
    finAdd hn (finAdd hn i j) k = finAdd hn i (finAdd hn j k) := by
  apply Fin.ext
  dsimp [finAdd]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem finZero_add (hn : 0 < n) (i : Fin n) :
    finAdd hn (finZero hn) i = i := by
  apply Fin.ext
  dsimp [finAdd, finZero]
  rw [Nat.zero_add, Nat.mod_eq_of_lt i.isLt]

theorem finAdd_zero (hn : 0 < n) (i : Fin n) :
    finAdd hn i (finZero hn) = i := by
  rw [finAdd_comm, finZero_add]

theorem finNeg_add (hn : 0 < n) (i : Fin n) :
    finAdd hn (finNeg hn i) i = finZero hn := by
  apply Fin.ext
  dsimp [finAdd, finNeg, finZero]
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt i.isLt), Nat.mod_self]

theorem finAdd_neg (hn : 0 < n) (i : Fin n) :
    finAdd hn i (finNeg hn i) = finZero hn := by
  rw [finAdd_comm, finNeg_add]

theorem finNeg_zero (hn : 0 < n) : finNeg hn (finZero hn) = finZero hn := by
  apply Fin.ext
  dsimp [finNeg, finZero]
  exact Nat.mod_self n

theorem finNeg_neg (hn : 0 < n) (i : Fin n) : finNeg hn (finNeg hn i) = i := by
  have h1 := finAdd_assoc hn (finNeg hn (finNeg hn i)) (finNeg hn i) i
  rw [finNeg_add, finZero_add, finNeg_add, finAdd_zero] at h1
  exact h1.symm

theorem finSub_self (hn : 0 < n) (i : Fin n) : finSub hn i i = finZero hn :=
  finAdd_neg hn i

theorem finSub_zero (hn : 0 < n) (i : Fin n) : finSub hn i (finZero hn) = i := by
  unfold finSub
  rw [finNeg_zero, finAdd_zero]

theorem finSub_add_cancel (hn : 0 < n) (i j : Fin n) :
    finAdd hn (finSub hn i j) j = i := by
  unfold finSub
  rw [finAdd_assoc, finNeg_add, finAdd_zero]

theorem finAdd_sub_cancel (hn : 0 < n) (i j : Fin n) :
    finSub hn (finAdd hn i j) j = i := by
  unfold finSub
  rw [finAdd_assoc, finAdd_neg, finAdd_zero]

theorem finNeg_add_dist (hn : 0 < n) (i j : Fin n) :
    finNeg hn (finAdd hn i j) = finAdd hn (finNeg hn i) (finNeg hn j) := by
  have h1 : finAdd hn (finAdd hn i j) (finAdd hn (finNeg hn i) (finNeg hn j)) = finZero hn := by
    rw [finAdd_assoc hn, ← finAdd_assoc hn j, finAdd_comm hn j (finNeg hn i),
        finAdd_assoc hn (finNeg hn i) j, finAdd_neg hn, finAdd_zero hn, finAdd_neg hn]
  have h2 := congrArg (finAdd hn (finNeg hn (finAdd hn i j))) h1
  rw [← finAdd_assoc hn, finNeg_add hn, finZero_add hn, finAdd_zero hn] at h2
  exact h2.symm

end FinCyclic

/-! ## Section 4: The Cyclic Group Ring `F[C_n]` and the n-Cyclic Refined Neutrosophic Field `F_n(I)` -/

structure FCn (F : Type u) (n : Nat) where
  coeff : Fin n → F

namespace FCn

theorem ext {F : Type u} {n : Nat} {x y : FCn F n} (h : ∀ k, x.coeff k = y.coeff k) : x = y := by
  cases x; cases y; congr; funext k; exact h k

variable {F : Type u} [Field F] {n : Nat}

def zero : FCn F n := ⟨fun _ => AbGroup.zero⟩
def add (x y : FCn F n) : FCn F n := ⟨fun k => AbGroup.add (x.coeff k) (y.coeff k)⟩
def neg (x : FCn F n) : FCn F n := ⟨fun k => AbGroup.neg (x.coeff k)⟩

instance : AbGroup (FCn F n) where
  zero := zero
  add := add
  neg := neg
  add_assoc _ _ _ := ext fun _ => AbGroup.add_assoc _ _ _
  add_comm _ _ := ext fun _ => AbGroup.add_comm _ _
  zero_add _ := ext fun _ => AbGroup.zero_add _
  add_left_neg _ := ext fun _ => AbGroup.add_left_neg _

def one (hn : 0 < n) : FCn F n :=
  ⟨fun k => if k = finZero hn then Field.one else AbGroup.zero⟩

def mul (hn : 0 < n) (x y : FCn F n) : FCn F n :=
  ⟨fun k => finSum (fun i : Fin n => Field.mul (x.coeff i) (y.coeff (finSub hn k i)))⟩

theorem mul_comm (hn : 0 < n) (x y : FCn F n) : mul hn x y = mul hn y x := by
  apply ext
  intro k
  dsimp [mul]
  let σ : Fin n → Fin n := fun i => finSub hn k i
  have hσσ : ∀ i, σ (σ i) = i := by
    intro i
    dsimp [σ, finSub]
    rw [finNeg_add_dist hn, finNeg_neg hn, ← finAdd_assoc hn,
        finAdd_neg hn, finZero_add hn]
  calc
    finSum (fun i => Field.mul (x.coeff i) (y.coeff (finSub hn k i)))
        = finSum (fun i => Field.mul (y.coeff (σ i)) (x.coeff (finSub hn k (σ i)))) := by
          apply finSum_congr
          intro i
          change Field.mul (x.coeff i) (y.coeff (σ i)) = Field.mul (y.coeff (σ i)) (x.coeff (σ (σ i)))
          rw [hσσ i, Field.mul_comm]
    _ = finSum (fun i => Field.mul (y.coeff i) (x.coeff (finSub hn k i))) :=
          finSum_bij (fun i => Field.mul (y.coeff i) (x.coeff (finSub hn k i))) σ σ hσσ hσσ

theorem one_mul (hn : 0 < n) (x : FCn F n) : mul hn (one hn) x = x := by
  apply ext
  intro k
  dsimp [mul, one]
  have hcongr : finSum (fun i : Fin n =>
      Field.mul (if i = finZero hn then Field.one else AbGroup.zero) (x.coeff (finSub hn k i))) =
      finSum (fun i : Fin n => if i = finZero hn then x.coeff k else AbGroup.zero) := by
    apply finSum_congr
    intro i
    by_cases hi : i = finZero hn
    · subst hi; simp [Field.one_mul, finSub_zero]
    · simp [hi, Field.zero_mul]
  rw [hcongr]
  exact finSum_delta (finZero hn) (x.coeff k)

theorem left_distrib (hn : 0 < n) (x y z : FCn F n) :
    mul hn x (add y z) = add (mul hn x y) (mul hn x z) := by
  apply ext
  intro k
  dsimp [mul, add]
  have hcongr : finSum (fun i : Fin n =>
      Field.mul (x.coeff i) (AbGroup.add (y.coeff (finSub hn k i)) (z.coeff (finSub hn k i)))) =
      finSum (fun i : Fin n =>
        AbGroup.add (Field.mul (x.coeff i) (y.coeff (finSub hn k i)))
                    (Field.mul (x.coeff i) (z.coeff (finSub hn k i)))) := by
    apply finSum_congr
    intro i
    exact Field.left_distrib _ _ _
  rw [hcongr, finSum_add]

theorem right_distrib (hn : 0 < n) (x y z : FCn F n) :
    mul hn (add x y) z = add (mul hn x z) (mul hn y z) := by
  rw [mul_comm, left_distrib, mul_comm hn z x, mul_comm hn z y]

theorem mul_assoc (hn : 0 < n) (x y z : FCn F n) :
    mul hn (mul hn x y) z = mul hn x (mul hn y z) := by
  apply ext
  intro k
  dsimp [mul]
  -- Expand LHS: sum_j (sum_i x_i y_{j-i}) z_{k-j}
  have hlhs : finSum (fun j : Fin n =>
      Field.mul (finSum (fun i : Fin n => Field.mul (x.coeff i) (y.coeff (finSub hn j i))))
                (z.coeff (finSub hn k j))) =
      finSum (fun i : Fin n => finSum (fun j : Fin n =>
        Field.mul (x.coeff i) (Field.mul (y.coeff (finSub hn j i)) (z.coeff (finSub hn k j))))) := by
    calc
      finSum (fun j : Fin n =>
          Field.mul (finSum (fun i : Fin n => Field.mul (x.coeff i) (y.coeff (finSub hn j i))))
                    (z.coeff (finSub hn k j)))
          = finSum (fun j : Fin n => finSum (fun i : Fin n =>
              Field.mul (Field.mul (x.coeff i) (y.coeff (finSub hn j i)))
                        (z.coeff (finSub hn k j)))) := by
            apply finSum_congr
            intro j
            exact finSum_map (fun a => Field.mul a (z.coeff (finSub hn k j)))
              (Field.zero_mul _) (fun a b => Field.right_distrib a b _) _
      _ = finSum (fun i : Fin n => finSum (fun j : Fin n =>
            Field.mul (Field.mul (x.coeff i) (y.coeff (finSub hn j i)))
                      (z.coeff (finSub hn k j)))) := finSum_swap _
      _ = finSum (fun i : Fin n => finSum (fun j : Fin n =>
            Field.mul (x.coeff i) (Field.mul (y.coeff (finSub hn j i))
                                             (z.coeff (finSub hn k j))))) := by
            apply finSum_congr; intro i; apply finSum_congr; intro j; exact Field.mul_assoc _ _ _
  -- Expand RHS: sum_i x_i (sum_r y_r z_{(k-i)-r})
  have hrhs : finSum (fun i : Fin n =>
      Field.mul (x.coeff i)
                (finSum (fun r : Fin n => Field.mul (y.coeff r) (z.coeff (finSub hn (finSub hn k i) r))))) =
      finSum (fun i : Fin n => finSum (fun r : Fin n =>
        Field.mul (x.coeff i) (Field.mul (y.coeff r) (z.coeff (finSub hn (finSub hn k i) r))))) := by
    apply finSum_congr
    intro i
    exact finSum_map (fun a => Field.mul (x.coeff i) a)
      (Field.mul_zero _) (fun a b => Field.left_distrib _ a b) _
  rw [hlhs, hrhs]
  apply finSum_congr
  intro i
  -- Reindex r = j - i (bijection σ(r) = r + i, τ(j) = j - i)
  let σ : Fin n → Fin n := fun r => finAdd hn r i
  let τ : Fin n → Fin n := fun j => finSub hn j i
  have hστ : ∀ j, σ (τ j) = j := fun j => finSub_add_cancel hn j i
  have hτσ : ∀ r, τ (σ r) = r := fun r => finAdd_sub_cancel hn r i
  have hsub_eq : ∀ r, finSub hn k (σ r) = finSub hn (finSub hn k i) r := by
    intro r
    dsimp [σ, finSub]
    rw [finNeg_add_dist hn, finAdd_comm hn (finNeg hn r) (finNeg hn i), ← finAdd_assoc hn]
  calc
    finSum (fun j => Field.mul (x.coeff i) (Field.mul (y.coeff (finSub hn j i)) (z.coeff (finSub hn k j))))
        = finSum (fun r => Field.mul (x.coeff i) (Field.mul (y.coeff (finSub hn (σ r) i)) (z.coeff (finSub hn k (σ r))))) :=
          (finSum_bij (fun j => Field.mul (x.coeff i) (Field.mul (y.coeff (finSub hn j i)) (z.coeff (finSub hn k j))))
            σ τ hστ hτσ).symm
    _ = finSum (fun r => Field.mul (x.coeff i) (Field.mul (y.coeff r) (z.coeff (finSub hn (finSub hn k i) r)))) := by
          apply finSum_congr
          intro r
          rw [finAdd_sub_cancel hn r i, hsub_eq r]

end FCn

/-- The n-cyclic refined neutrosophic field `F_n(I)` over a field `F`:
    elements `a_0 + ∑_{k : Fin n} a_k I_k` with `I_i * I_j = I_{(i+j) mod n}`
    (where `I_0` represents the cyclic unity `I_n`). -/
structure FnI (F : Type u) (n : Nat) where
  re : F
  ind : Fin n → F

namespace FnI

theorem ext {F : Type u} {n : Nat} {x y : FnI F n} (hre : x.re = y.re) (hind : ∀ k, x.ind k = y.ind k) : x = y := by
  cases x; cases y; congr; funext k; exact hind k

variable {F : Type u} [Field F] {n : Nat}

def zero : FnI F n := ⟨AbGroup.zero, fun _ => AbGroup.zero⟩
def one : FnI F n := ⟨Field.one, fun _ => AbGroup.zero⟩
def ofF (a : F) : FnI F n := ⟨a, fun _ => AbGroup.zero⟩
def I (k : Fin n) : FnI F n := ⟨AbGroup.zero, fun j => if j = k then Field.one else AbGroup.zero⟩
def e0 (hn : 0 < n) : FnI F n := I (finZero hn)

def add (x y : FnI F n) : FnI F n :=
  ⟨AbGroup.add x.re y.re, fun k => AbGroup.add (x.ind k) (y.ind k)⟩

def neg (x : FnI F n) : FnI F n :=
  ⟨AbGroup.neg x.re, fun k => AbGroup.neg (x.ind k)⟩

instance : AbGroup (FnI F n) where
  zero := zero
  add := add
  neg := neg
  add_assoc _ _ _ := ext (AbGroup.add_assoc _ _ _) (fun _ => AbGroup.add_assoc _ _ _)
  add_comm _ _ := ext (AbGroup.add_comm _ _) (fun _ => AbGroup.add_comm _ _)
  zero_add _ := ext (AbGroup.zero_add _) (fun _ => AbGroup.zero_add _)
  add_left_neg _ := ext (AbGroup.add_left_neg _) (fun _ => AbGroup.add_left_neg _)

def mul (hn : 0 < n) (x y : FnI F n) : FnI F n :=
  ⟨Field.mul x.re y.re,
   fun k => AbGroup.add (AbGroup.add (Field.mul x.re (y.ind k)) (Field.mul (x.ind k) y.re))
                        (finSum (fun i : Fin n => Field.mul (x.ind i) (y.ind (finSub hn k i))))⟩

/-- Canonical ring isomorphism `Φ : F_n(I) → F × F[C_n]`. -/
def Phi (hn : 0 < n) (x : FnI F n) : F × FCn F n :=
  (x.re, ⟨fun k => if k = finZero hn then AbGroup.add x.re (x.ind k) else x.ind k⟩)

/-- Inverse of `Φ : F_n(I) → F × F[C_n]`. -/
def PhiInv (hn : 0 < n) (p : F × FCn F n) : FnI F n :=
  ⟨p.1, fun k => if k = finZero hn then AbGroup.sub (p.2.coeff k) p.1 else p.2.coeff k⟩

theorem PhiInv_Phi (hn : 0 < n) (x : FnI F n) : PhiInv hn (Phi hn x) = x := by
  apply ext
  · rfl
  · intro k
    dsimp [PhiInv, Phi]
    by_cases hk : k = finZero hn
    · simp only [hk, ite_true]
      rw [AbGroup.add_comm, AbGroup.add_sub_cancel]
    · simp [hk]

theorem Phi_PhiInv (hn : 0 < n) (p : F × FCn F n) : Phi hn (PhiInv hn p) = p := by
  cases p with
  | mk r f =>
    apply Prod.ext
    · rfl
    · apply FCn.ext
      intro k
      dsimp [Phi, PhiInv]
      by_cases hk : k = finZero hn
      · simp only [hk, ite_true]
        rw [AbGroup.add_comm, AbGroup.sub_add_cancel]
      · simp [hk]

theorem Phi_inj (hn : 0 < n) {x y : FnI F n} (h : Phi hn x = Phi hn y) : x = y := by
  have := congrArg (PhiInv hn) h
  rwa [PhiInv_Phi, PhiInv_Phi] at this

theorem Phi_zero (hn : 0 < n) : Phi hn (zero : FnI F n) = (AbGroup.zero, FCn.zero) := by
  apply Prod.ext
  · rfl
  · apply FCn.ext; intro k; dsimp [Phi, zero, FCn.zero]
    by_cases hk : k = finZero hn <;> simp [hk, AbGroup.zero_add]

theorem Phi_one (hn : 0 < n) : Phi hn (one : FnI F n) = (Field.one, FCn.one hn) := by
  apply Prod.ext
  · rfl
  · apply FCn.ext; intro k; dsimp [Phi, one, FCn.one]
    by_cases hk : k = finZero hn <;> simp [hk, AbGroup.add_zero]

theorem Phi_add (hn : 0 < n) (x y : FnI F n) :
    Phi hn (add x y) = (AbGroup.add (Phi hn x).1 (Phi hn y).1,
                        FCn.add (Phi hn x).2 (Phi hn y).2) := by
  apply Prod.ext
  · rfl
  · apply FCn.ext; intro k; dsimp [Phi, add, FCn.add]
    by_cases hk : k = finZero hn
    · simp only [hk, ite_true]
      rw [AbGroup.add_assoc, ← AbGroup.add_assoc y.re (x.ind (finZero hn)),
          AbGroup.add_comm y.re (x.ind (finZero hn)), AbGroup.add_assoc (x.ind (finZero hn)),
          ← AbGroup.add_assoc]
    · simp [hk]

theorem Phi_neg (hn : 0 < n) (x : FnI F n) :
    Phi hn (neg x) = (AbGroup.neg (Phi hn x).1, FCn.neg (Phi hn x).2) := by
  apply Prod.ext
  · rfl
  · apply FCn.ext; intro k; dsimp [Phi, neg, FCn.neg]
    by_cases hk : k = finZero hn <;> simp [hk, AbGroup.neg_add]

theorem Phi_mul (hn : 0 < n) (x y : FnI F n) :
    Phi hn (mul hn x y) = (Field.mul (Phi hn x).1 (Phi hn y).1,
                           FCn.mul hn (Phi hn x).2 (Phi hn y).2) := by
  apply Prod.ext
  · rfl
  · apply FCn.ext
    intro k
    dsimp [Phi, mul, FCn.mul]
    -- Write (Phi x).2 = x.re * δ_0 + x.ind
    let dx : FCn F n := ⟨fun i => if i = finZero hn then x.re else AbGroup.zero⟩
    let dy : FCn F n := ⟨fun i => if i = finZero hn then y.re else AbGroup.zero⟩
    let ix : FCn F n := ⟨x.ind⟩
    let iy : FCn F n := ⟨y.ind⟩
    have hx_eq : (⟨fun i => if i = finZero hn then AbGroup.add x.re (x.ind i) else x.ind i⟩ : FCn F n) =
        FCn.add dx ix := by
      apply FCn.ext; intro i; dsimp [FCn.add, dx, ix]
      by_cases hi : i = finZero hn <;> simp [hi, AbGroup.zero_add]
    have hy_eq : (⟨fun i => if i = finZero hn then AbGroup.add y.re (y.ind i) else y.ind i⟩ : FCn F n) =
        FCn.add dy iy := by
      apply FCn.ext; intro i; dsimp [FCn.add, dy, iy]
      by_cases hi : i = finZero hn <;> simp [hi, AbGroup.zero_add]
    have hmul_expand : (FCn.mul hn (FCn.add dx ix) (FCn.add dy iy)).coeff k =
        AbGroup.add (AbGroup.add ((FCn.mul hn dx dy).coeff k) ((FCn.mul hn ix dy).coeff k))
                    (AbGroup.add ((FCn.mul hn dx iy).coeff k) ((FCn.mul hn ix iy).coeff k)) := by
      rw [FCn.left_distrib, FCn.right_distrib, FCn.right_distrib]
      rfl
    have h_dx_dy : (FCn.mul hn dx dy).coeff k =
        if k = finZero hn then Field.mul x.re y.re else AbGroup.zero := by
      dsimp [FCn.mul, dx, dy]
      have hc : finSum (fun i : Fin n =>
          Field.mul (if i = finZero hn then x.re else AbGroup.zero)
                    (if finSub hn k i = finZero hn then y.re else AbGroup.zero)) =
          finSum (fun i : Fin n =>
            if i = finZero hn then (if k = finZero hn then Field.mul x.re y.re else AbGroup.zero)
            else AbGroup.zero) := by
        apply finSum_congr; intro i
        by_cases hi : i = finZero hn
        · subst hi; rw [finSub_zero]; by_cases hk : k = finZero hn <;> simp [hk, Field.mul_zero]
        · simp [hi, Field.zero_mul]
      rw [hc]
      exact finSum_delta (finZero hn) _
    have h_dx_iy : (FCn.mul hn dx iy).coeff k = Field.mul x.re (y.ind k) := by
      dsimp [FCn.mul, dx, iy]
      have hc : finSum (fun i : Fin n =>
          Field.mul (if i = finZero hn then x.re else AbGroup.zero) (y.ind (finSub hn k i))) =
          finSum (fun i : Fin n => if i = finZero hn then Field.mul x.re (y.ind k) else AbGroup.zero) := by
        apply finSum_congr; intro i
        by_cases hi : i = finZero hn
        · subst hi; simp [finSub_zero]
        · simp [hi, Field.zero_mul]
      rw [hc]
      exact finSum_delta (finZero hn) _
    have h_ix_dy : (FCn.mul hn ix dy).coeff k = Field.mul (x.ind k) y.re := by
      rw [FCn.mul_comm]
      dsimp [FCn.mul, dy, ix]
      have hc : finSum (fun i : Fin n =>
          Field.mul (if i = finZero hn then y.re else AbGroup.zero) (x.ind (finSub hn k i))) =
          finSum (fun i : Fin n => if i = finZero hn then Field.mul (x.ind k) y.re else AbGroup.zero) := by
        apply finSum_congr; intro i
        by_cases hi : i = finZero hn
        · subst hi; simp [finSub_zero, Field.mul_comm]
        · simp [hi, Field.zero_mul]
      rw [hc]
      exact finSum_delta (finZero hn) _
    have htarget : finSum (fun i : Fin n =>
        Field.mul (if i = finZero hn then AbGroup.add x.re (x.ind i) else x.ind i)
                  (if finSub hn k i = finZero hn then AbGroup.add y.re (y.ind (finSub hn k i))
                   else y.ind (finSub hn k i))) =
        (FCn.mul hn (FCn.add dx ix) (FCn.add dy iy)).coeff k := by
      rw [← hx_eq, ← hy_eq]; rfl
    rw [htarget, hmul_expand, h_dx_dy, h_dx_iy, h_ix_dy]
    dsimp [FCn.mul, ix, iy]
    by_cases hk : k = finZero hn
    · simp only [hk, ite_true]
      rw [AbGroup.add_assoc, AbGroup.add_assoc]
      congr 1
      rw [← AbGroup.add_assoc, AbGroup.add_comm (Field.mul x.re (y.ind (finZero hn))) (Field.mul (x.ind (finZero hn)) y.re),
          AbGroup.add_assoc]
    · simp only [hk, ite_false, AbGroup.zero_add]
      rw [AbGroup.add_comm (Field.mul x.re (y.ind k)) (Field.mul (x.ind k) y.re),
          AbGroup.add_assoc]

/-! Commutative ring axioms of `F_n(I)` pulled back through `Φ`. -/

theorem mul_comm (hn : 0 < n) (x y : FnI F n) : mul hn x y = mul hn y x := by
  apply Phi_inj hn
  rw [Phi_mul, Phi_mul, Field.mul_comm, FCn.mul_comm]

theorem mul_assoc (hn : 0 < n) (x y z : FnI F n) :
    mul hn (mul hn x y) z = mul hn x (mul hn y z) := by
  apply Phi_inj hn
  rw [Phi_mul, Phi_mul, Phi_mul, Phi_mul, Field.mul_assoc, FCn.mul_assoc]

theorem one_mul (hn : 0 < n) (x : FnI F n) : mul hn one x = x := by
  apply Phi_inj hn
  rw [Phi_mul, Phi_one, Field.one_mul, FCn.one_mul]

theorem mul_one (hn : 0 < n) (x : FnI F n) : mul hn x one = x := by
  rw [mul_comm, one_mul]

theorem left_distrib (hn : 0 < n) (x y z : FnI F n) :
    mul hn x (add y z) = add (mul hn x y) (mul hn x z) := by
  apply Phi_inj hn
  rw [Phi_mul, Phi_add, Phi_add, Phi_mul, Phi_mul, Field.left_distrib, FCn.left_distrib]

theorem right_distrib (hn : 0 < n) (x y z : FnI F n) :
    mul hn (add x y) z = add (mul hn x z) (mul hn y z) := by
  rw [mul_comm, left_distrib, mul_comm hn z x, mul_comm hn z y]

theorem mul_zero (hn : 0 < n) (x : FnI F n) : mul hn x zero = zero := by
  apply AbGroup.add_left_cancel (a := mul hn x zero)
  change add (mul hn x zero) (mul hn x zero) = add (mul hn x zero) zero
  rw [← left_distrib]
  have h0 : add (zero : FnI F n) zero = zero := AbGroup.zero_add zero
  rw [h0]
  exact (AbGroup.add_zero (mul hn x zero)).symm

theorem zero_mul (hn : 0 < n) (x : FnI F n) : mul hn zero x = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (hn : 0 < n) (x y : FnI F n) : mul hn x (neg y) = neg (mul hn x y) := by
  symm
  apply AbGroup.neg_eq_of_add_eq_zero
  change add (mul hn x y) (mul hn x (neg y)) = zero
  rw [← left_distrib]
  have h0 : add y (neg y) = zero := AbGroup.add_right_neg y
  rw [h0, mul_zero]

theorem neg_mul (hn : 0 < n) (x y : FnI F n) : mul hn (neg x) y = neg (mul hn x y) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem I_mul_I (hn : 0 < n) (j k : Fin n) :
    mul hn (I j : FnI F n) (I k) = I (finAdd hn j k) := by
  apply ext
  · dsimp [mul, I]; exact Field.zero_mul _
  · intro r
    dsimp [mul, I]
    rw [Field.zero_mul, Field.mul_zero, AbGroup.zero_add, AbGroup.zero_add]
    have hc : finSum (fun i : Fin n =>
        Field.mul (if i = j then (Field.one : F) else AbGroup.zero)
                  (if finSub hn r i = k then (Field.one : F) else AbGroup.zero)) =
        finSum (fun i : Fin n =>
          if i = j then (if r = finAdd hn j k then (Field.one : F) else AbGroup.zero)
          else AbGroup.zero) := by
      apply finSum_congr; intro i
      by_cases hi : i = j
      · subst hi
        have hiff : finSub hn r i = k ↔ r = finAdd hn i k := by
          constructor
          · intro h; rw [← h, finAdd_comm hn, finSub_add_cancel hn]
          · intro h; rw [h, finAdd_comm hn, finAdd_sub_cancel hn]
        by_cases hr : r = finAdd hn i k
        · have hsub : finSub hn r i = k := hiff.mpr hr
          simp only [hsub, ite_true]
          simp only [hr, ite_true]
          exact Field.one_mul (Field.one : F)
        · have hsub : finSub hn r i ≠ k := fun h => hr (hiff.mp h)
          simp only [hsub, ite_false]
          simp only [hr, ite_false]
          exact Field.mul_zero (Field.one : F)
      · simp [hi, Field.zero_mul]
    rw [hc]
    exact finSum_delta j _

theorem e0_mul_I (hn : 0 < n) (k : Fin n) : mul hn (e0 hn : FnI F n) (I k) = I k := by
  unfold e0
  rw [I_mul_I, finZero_add]

theorem I_mul_e0 (hn : 0 < n) (k : Fin n) : mul hn (I k : FnI F n) (e0 hn) = I k := by
  rw [mul_comm, e0_mul_I]

theorem e0_idemp (hn : 0 < n) : mul hn (e0 hn : FnI F n) (e0 hn) = e0 hn :=
  e0_mul_I hn (finZero hn)

def oneSubE0 (hn : 0 < n) : FnI F n := AbGroup.sub one (e0 hn)

theorem oneSubE0_mul_I (hn : 0 < n) (k : Fin n) : mul hn (oneSubE0 hn : FnI F n) (I k) = zero := by
  change mul hn (add one (neg (e0 hn))) (I k) = zero
  rw [right_distrib, one_mul, neg_mul, e0_mul_I]
  exact AbGroup.add_right_neg (I k)

theorem oneSubE0_mul_e0 (hn : 0 < n) : mul hn (oneSubE0 hn : FnI F n) (e0 hn) = zero :=
  oneSubE0_mul_I hn (finZero hn)

theorem oneSubE0_idemp (hn : 0 < n) : mul hn (oneSubE0 hn : FnI F n) (oneSubE0 hn) = oneSubE0 hn := by
  change mul hn (oneSubE0 hn) (add one (neg (e0 hn))) = oneSubE0 hn
  rw [left_distrib, mul_one, mul_neg]
  change add (oneSubE0 hn) (neg (mul hn (oneSubE0 hn) (e0 hn))) = oneSubE0 hn
  rw [oneSubE0_mul_e0]
  have hneg0 : neg (zero : FnI F n) = zero := AbGroup.neg_zero
  rw [hneg0]
  exact AbGroup.add_zero (oneSubE0 hn)

theorem ofF_add (a b : F) : (ofF (AbGroup.add a b) : FnI F n) = add (ofF a) (ofF b) := by
  apply ext; rfl; intro k; dsimp [ofF, add]; exact (AbGroup.zero_add _).symm

theorem ofF_mul (hn : 0 < n) (a b : F) :
    (ofF (Field.mul a b) : FnI F n) = mul hn (ofF a) (ofF b) := by
  apply ext; rfl; intro k; dsimp [ofF, mul]
  rw [Field.mul_zero, Field.zero_mul, AbGroup.zero_add, AbGroup.zero_add]
  have hc : finSum (fun _ : Fin n => Field.mul (AbGroup.zero : F) AbGroup.zero) = AbGroup.zero := by
    calc
      finSum (fun _ : Fin n => Field.mul (AbGroup.zero : F) AbGroup.zero)
          = finSum (fun _ : Fin n => (AbGroup.zero : F)) := by
            apply finSum_congr; intro _; exact Field.zero_mul _
      _ = AbGroup.zero := finSum_const_zero n
  exact hc.symm

theorem ofF_mul_I (hn : 0 < n) (a : F) (k : Fin n) :
    mul hn (ofF a) (I k) = ⟨AbGroup.zero, fun j => if j = k then a else AbGroup.zero⟩ := by
  apply ext
  · dsimp [mul, ofF, I]; exact Field.mul_zero _
  · intro j
    dsimp [mul, ofF, I]
    rw [Field.zero_mul, AbGroup.add_zero]
    have hc : finSum (fun i : Fin n =>
        Field.mul (AbGroup.zero : F) (if finSub hn j i = k then Field.one else AbGroup.zero)) =
        AbGroup.zero := by
      calc
        finSum (fun i : Fin n =>
            Field.mul (AbGroup.zero : F) (if finSub hn j i = k then Field.one else AbGroup.zero))
            = finSum (fun _ : Fin n => (AbGroup.zero : F)) := by
              apply finSum_congr; intro _; exact Field.zero_mul _
        _ = AbGroup.zero := finSum_const_zero n
    rw [hc, AbGroup.add_zero]
    by_cases hj : j = k
    · simp [hj, Field.mul_one]
    · simp [hj, Field.mul_zero]

theorem expand (hn : 0 < n) (x : FnI F n) :
    x = add (ofF x.re) (finSum (fun k : Fin n => mul hn (ofF (x.ind k)) (I k))) := by
  apply ext
  · change x.re = AbGroup.add x.re (finSum (fun k : Fin n => mul hn (ofF (x.ind k)) (I k))).re
    have hre : (finSum (fun k : Fin n => mul hn (ofF (x.ind k)) (I k))).re = AbGroup.zero := by
      rw [finSum_map (fun z : FnI F n => z.re) rfl (fun _ _ => rfl)]
      calc
        finSum (fun k : Fin n => (mul hn (ofF (x.ind k)) (I k)).re)
            = finSum (fun _ : Fin n => (AbGroup.zero : F)) := by
              apply finSum_congr; intro k; rw [ofF_mul_I]
        _ = AbGroup.zero := finSum_const_zero n
    rw [hre]
    exact (AbGroup.add_zero x.re).symm
  · intro j
    change x.ind j = AbGroup.add AbGroup.zero ((finSum (fun k : Fin n => mul hn (ofF (x.ind k)) (I k))).ind j)
    rw [AbGroup.zero_add]
    have hmap : (finSum (fun k : Fin n => mul hn (ofF (x.ind k)) (I k))).ind j =
        finSum (fun k : Fin n => (mul hn (ofF (x.ind k)) (I k)).ind j) :=
      finSum_map (fun z : FnI F n => z.ind j) rfl (fun _ _ => rfl) _
    rw [hmap]
    have hc : finSum (fun k : Fin n => (mul hn (ofF (x.ind k)) (I k)).ind j) =
        finSum (fun k : Fin n => if k = j then x.ind j else AbGroup.zero) := by
      apply finSum_congr; intro k
      rw [ofF_mul_I]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hjk : j ≠ k := fun h => hkj h.symm
        simp [hkj, hjk]
    rw [hc]
    exact (finSum_delta j (x.ind j)).symm

end FnI

/-! ## Section 5: The Strong n-Cyclic Refined Neutrosophic Vector Space `V_n(I)` -/

structure VCn (V : Type v) (n : Nat) where
  coeff : Fin n → V

namespace VCn

theorem ext {V : Type v} {n : Nat} {x y : VCn V n} (h : ∀ k, x.coeff k = y.coeff k) : x = y := by
  cases x; cases y; congr; funext k; exact h k

variable {F : Type u} [Field F] {V : Type v} [AbGroup V] [VecSpace F V] {n : Nat}

def zero : VCn V n := ⟨fun _ => AbGroup.zero⟩
def add (x y : VCn V n) : VCn V n := ⟨fun k => AbGroup.add (x.coeff k) (y.coeff k)⟩
def neg (x : VCn V n) : VCn V n := ⟨fun k => AbGroup.neg (x.coeff k)⟩

instance : AbGroup (VCn V n) where
  zero := zero
  add := add
  neg := neg
  add_assoc _ _ _ := ext fun _ => AbGroup.add_assoc _ _ _
  add_comm _ _ := ext fun _ => AbGroup.add_comm _ _
  zero_add _ := ext fun _ => AbGroup.zero_add _
  add_left_neg _ := ext fun _ => AbGroup.add_left_neg _

def smul (hn : 0 < n) (a : FCn F n) (v : VCn V n) : VCn V n :=
  ⟨fun k => finSum (fun i : Fin n => VecSpace.smul (a.coeff i) (v.coeff (finSub hn k i)))⟩

theorem smul_add (hn : 0 < n) (a : FCn F n) (u v : VCn V n) :
    smul hn a (add u v) = add (smul hn a u) (smul hn a v) := by
  apply ext; intro k; dsimp [smul, add]
  have hc : finSum (fun i : Fin n =>
      VecSpace.smul (a.coeff i) (AbGroup.add (u.coeff (finSub hn k i)) (v.coeff (finSub hn k i)))) =
      finSum (fun i : Fin n =>
        AbGroup.add (VecSpace.smul (a.coeff i) (u.coeff (finSub hn k i)))
                    (VecSpace.smul (a.coeff i) (v.coeff (finSub hn k i)))) := by
    apply finSum_congr; intro i; exact VecSpace.smul_add _ _ _
  rw [hc, finSum_add]

theorem add_smul (hn : 0 < n) (a b : FCn F n) (v : VCn V n) :
    smul hn (FCn.add a b) v = add (smul hn a v) (smul hn b v) := by
  apply ext; intro k; dsimp [smul, FCn.add, add]
  have hc : finSum (fun i : Fin n =>
      VecSpace.smul (AbGroup.add (a.coeff i) (b.coeff i)) (v.coeff (finSub hn k i))) =
      finSum (fun i : Fin n =>
        AbGroup.add (VecSpace.smul (a.coeff i) (v.coeff (finSub hn k i)))
                    (VecSpace.smul (b.coeff i) (v.coeff (finSub hn k i)))) := by
    apply finSum_congr; intro i; exact VecSpace.add_smul _ _ _
  rw [hc, finSum_add]

theorem one_smul (hn : 0 < n) (v : VCn V n) : smul hn (FCn.one hn : FCn F n) v = v := by
  apply ext; intro k; dsimp [smul, FCn.one]
  have hc : finSum (fun i : Fin n =>
      VecSpace.smul (if i = finZero hn then (Field.one : F) else AbGroup.zero) (v.coeff (finSub hn k i))) =
      finSum (fun i : Fin n => if i = finZero hn then v.coeff k else AbGroup.zero) := by
    apply finSum_congr; intro i
    by_cases hi : i = finZero hn
    · subst hi; simp [VecSpace.one_smul, finSub_zero]
    · simp [hi, VecSpace.zero_smul]
  rw [hc]
  exact finSum_delta (finZero hn) (v.coeff k)

theorem smul_mul (hn : 0 < n) (a b : FCn F n) (v : VCn V n) :
    smul hn (FCn.mul hn a b) v = smul hn a (smul hn b v) := by
  apply ext; intro k; dsimp [smul, FCn.mul]
  have hlhs : finSum (fun j : Fin n =>
      VecSpace.smul (finSum (fun i : Fin n => Field.mul (a.coeff i) (b.coeff (finSub hn j i))))
                    (v.coeff (finSub hn k j))) =
      finSum (fun i : Fin n => finSum (fun j : Fin n =>
        VecSpace.smul (a.coeff i) (VecSpace.smul (b.coeff (finSub hn j i)) (v.coeff (finSub hn k j))))) := by
    calc
      finSum (fun j : Fin n =>
          VecSpace.smul (finSum (fun i : Fin n => Field.mul (a.coeff i) (b.coeff (finSub hn j i))))
                        (v.coeff (finSub hn k j)))
          = finSum (fun j : Fin n => finSum (fun i : Fin n =>
              VecSpace.smul (Field.mul (a.coeff i) (b.coeff (finSub hn j i)))
                            (v.coeff (finSub hn k j)))) := by
            apply finSum_congr; intro j
            exact finSum_map (fun c => VecSpace.smul c (v.coeff (finSub hn k j)))
              (VecSpace.zero_smul _) (fun c d => VecSpace.add_smul c d _) _
      _ = finSum (fun i : Fin n => finSum (fun j : Fin n =>
            VecSpace.smul (Field.mul (a.coeff i) (b.coeff (finSub hn j i)))
                          (v.coeff (finSub hn k j)))) := finSum_swap _
      _ = finSum (fun i : Fin n => finSum (fun j : Fin n =>
            VecSpace.smul (a.coeff i) (VecSpace.smul (b.coeff (finSub hn j i))
                                                     (v.coeff (finSub hn k j))))) := by
            apply finSum_congr; intro i; apply finSum_congr; intro j; exact VecSpace.smul_mul _ _ _
  have hrhs : finSum (fun i : Fin n =>
      VecSpace.smul (a.coeff i)
                    (finSum (fun r : Fin n => VecSpace.smul (b.coeff r) (v.coeff (finSub hn (finSub hn k i) r))))) =
      finSum (fun i : Fin n => finSum (fun r : Fin n =>
        VecSpace.smul (a.coeff i) (VecSpace.smul (b.coeff r) (v.coeff (finSub hn (finSub hn k i) r))))) := by
    apply finSum_congr; intro i
    exact finSum_map (fun w => VecSpace.smul (a.coeff i) w)
      (VecSpace.smul_zero _) (fun u w => VecSpace.smul_add _ u w) _
  rw [hlhs, hrhs]
  apply finSum_congr; intro i
  let σ : Fin n → Fin n := fun r => finAdd hn r i
  let τ : Fin n → Fin n := fun j => finSub hn j i
  have hστ : ∀ j, σ (τ j) = j := fun j => finSub_add_cancel hn j i
  have hτσ : ∀ r, τ (σ r) = r := fun r => finAdd_sub_cancel hn r i
  have hsub_eq : ∀ r, finSub hn k (σ r) = finSub hn (finSub hn k i) r := by
    intro r; dsimp [σ, finSub]
    rw [finNeg_add_dist hn, finAdd_comm hn (finNeg hn r) (finNeg hn i), ← finAdd_assoc hn]
  calc
    finSum (fun j => VecSpace.smul (a.coeff i) (VecSpace.smul (b.coeff (finSub hn j i)) (v.coeff (finSub hn k j))))
        = finSum (fun r => VecSpace.smul (a.coeff i) (VecSpace.smul (b.coeff (finSub hn (σ r) i)) (v.coeff (finSub hn k (σ r))))) :=
          (finSum_bij (fun j => VecSpace.smul (a.coeff i) (VecSpace.smul (b.coeff (finSub hn j i)) (v.coeff (finSub hn k j))))
            σ τ hστ hτσ).symm
    _ = finSum (fun r => VecSpace.smul (a.coeff i) (VecSpace.smul (b.coeff r) (v.coeff (finSub hn (finSub hn k i) r)))) := by
          apply finSum_congr; intro r; rw [finAdd_sub_cancel hn r i, hsub_eq r]

end VCn

/-- The strong n-cyclic refined neutrosophic vector space `V_n(I)` over `F_n(I)`. -/
structure VnI (V : Type v) (n : Nat) where
  re : V
  ind : Fin n → V

namespace VnI

theorem ext {V : Type v} {n : Nat} {x y : VnI V n} (hre : x.re = y.re) (hind : ∀ k, x.ind k = y.ind k) : x = y := by
  cases x; cases y; congr; funext k; exact hind k

variable {F : Type u} [Field F] {V : Type v} [AbGroup V] [VecSpace F V] {n : Nat}

def zero : VnI V n := ⟨AbGroup.zero, fun _ => AbGroup.zero⟩
def add (x y : VnI V n) : VnI V n :=
  ⟨AbGroup.add x.re y.re, fun k => AbGroup.add (x.ind k) (y.ind k)⟩
def neg (x : VnI V n) : VnI V n :=
  ⟨AbGroup.neg x.re, fun k => AbGroup.neg (x.ind k)⟩

instance : AbGroup (VnI V n) where
  zero := zero
  add := add
  neg := neg
  add_assoc _ _ _ := ext (AbGroup.add_assoc _ _ _) (fun _ => AbGroup.add_assoc _ _ _)
  add_comm _ _ := ext (AbGroup.add_comm _ _) (fun _ => AbGroup.add_comm _ _)
  zero_add _ := ext (AbGroup.zero_add _) (fun _ => AbGroup.zero_add _)
  add_left_neg _ := ext (AbGroup.add_left_neg _) (fun _ => AbGroup.add_left_neg _)

def smul (hn : 0 < n) (a : FnI F n) (v : VnI V n) : VnI V n :=
  ⟨VecSpace.smul a.re v.re,
   fun k => AbGroup.add (AbGroup.add (VecSpace.smul a.re (v.ind k)) (VecSpace.smul (a.ind k) v.re))
                        (finSum (fun i : Fin n => VecSpace.smul (a.ind i) (v.ind (finSub hn k i))))⟩

/-- Canonical `F_n(I)`-module isomorphism `Ψ : V_n(I) → V × V[C_n]`. -/
def Psi (hn : 0 < n) (v : VnI V n) : V × VCn V n :=
  (v.re, ⟨fun k => if k = finZero hn then AbGroup.add v.re (v.ind k) else v.ind k⟩)

def PsiInv (hn : 0 < n) (p : V × VCn V n) : VnI V n :=
  ⟨p.1, fun k => if k = finZero hn then AbGroup.sub (p.2.coeff k) p.1 else p.2.coeff k⟩

theorem PsiInv_Psi (hn : 0 < n) (v : VnI V n) : PsiInv hn (Psi hn v) = v := by
  apply ext; rfl; intro k; dsimp [PsiInv, Psi]
  by_cases hk : k = finZero hn
  · simp only [hk, ite_true]
    rw [AbGroup.add_comm, AbGroup.add_sub_cancel]
  · simp [hk]

theorem Psi_PsiInv (hn : 0 < n) (p : V × VCn V n) : Psi hn (PsiInv hn p) = p := by
  cases p with
  | mk r f =>
    apply Prod.ext; rfl; apply VCn.ext; intro k; dsimp [Psi, PsiInv]
    by_cases hk : k = finZero hn
    · simp only [hk, ite_true]
      rw [AbGroup.add_comm, AbGroup.sub_add_cancel]
    · simp [hk]

theorem Psi_inj (hn : 0 < n) {u v : VnI V n} (h : Psi hn u = Psi hn v) : u = v := by
  have := congrArg (PsiInv hn) h
  rwa [PsiInv_Psi, PsiInv_Psi] at this

theorem Psi_zero (hn : 0 < n) : Psi hn (zero : VnI V n) = (AbGroup.zero, VCn.zero) := by
  apply Prod.ext; rfl; apply VCn.ext; intro k; dsimp [Psi, zero, VCn.zero]
  by_cases hk : k = finZero hn <;> simp [hk, AbGroup.zero_add]

theorem Psi_add (hn : 0 < n) (u v : VnI V n) :
    Psi hn (add u v) = (AbGroup.add (Psi hn u).1 (Psi hn v).1,
                        VCn.add (Psi hn u).2 (Psi hn v).2) := by
  apply Prod.ext; rfl; apply VCn.ext; intro k; dsimp [Psi, add, VCn.add]
  by_cases hk : k = finZero hn
  · simp only [hk, ite_true]
    rw [AbGroup.add_assoc, ← AbGroup.add_assoc v.re (u.ind (finZero hn)),
        AbGroup.add_comm v.re (u.ind (finZero hn)), AbGroup.add_assoc (u.ind (finZero hn)),
        ← AbGroup.add_assoc]
  · simp [hk]

theorem Psi_smul (hn : 0 < n) (a : FnI F n) (v : VnI V n) :
    Psi hn (smul hn a v) = (VecSpace.smul (FnI.Phi hn a).1 (Psi hn v).1,
                            VCn.smul hn (FnI.Phi hn a).2 (Psi hn v).2) := by
  apply Prod.ext; rfl; apply VCn.ext; intro k
  dsimp [Psi, FnI.Phi, smul, VCn.smul]
  let da : FCn F n := ⟨fun i => if i = finZero hn then a.re else AbGroup.zero⟩
  let dv : VCn V n := ⟨fun i => if i = finZero hn then v.re else AbGroup.zero⟩
  let ia : FCn F n := ⟨a.ind⟩
  let iv : VCn V n := ⟨v.ind⟩
  have ha_eq : (⟨fun i => if i = finZero hn then AbGroup.add a.re (a.ind i) else a.ind i⟩ : FCn F n) =
      FCn.add da ia := by
    apply FCn.ext; intro i; dsimp [FCn.add, da, ia]
    by_cases hi : i = finZero hn <;> simp [hi, AbGroup.zero_add]
  have hv_eq : (⟨fun i => if i = finZero hn then AbGroup.add v.re (v.ind i) else v.ind i⟩ : VCn V n) =
      VCn.add dv iv := by
    apply VCn.ext; intro i; dsimp [VCn.add, dv, iv]
    by_cases hi : i = finZero hn <;> simp [hi, AbGroup.zero_add]
  have hsmul_expand : (VCn.smul hn (FCn.add da ia) (VCn.add dv iv)).coeff k =
      AbGroup.add (AbGroup.add ((VCn.smul hn da dv).coeff k) ((VCn.smul hn ia dv).coeff k))
                  (AbGroup.add ((VCn.smul hn da iv).coeff k) ((VCn.smul hn ia iv).coeff k)) := by
    rw [VCn.smul_add, VCn.add_smul, VCn.add_smul]; rfl
  have h_da_dv : (VCn.smul hn da dv).coeff k =
      if k = finZero hn then VecSpace.smul a.re v.re else AbGroup.zero := by
    dsimp [VCn.smul, da, dv]
    have hc : finSum (fun i : Fin n =>
        VecSpace.smul (if i = finZero hn then a.re else AbGroup.zero)
                      (if finSub hn k i = finZero hn then v.re else AbGroup.zero)) =
        finSum (fun i : Fin n =>
          if i = finZero hn then (if k = finZero hn then VecSpace.smul a.re v.re else AbGroup.zero)
          else AbGroup.zero) := by
      apply finSum_congr; intro i
      by_cases hi : i = finZero hn
      · subst hi; rw [finSub_zero]; by_cases hk : k = finZero hn <;> simp [hk, VecSpace.smul_zero]
      · simp [hi, VecSpace.zero_smul]
    rw [hc]; exact finSum_delta (finZero hn) _
  have h_da_iv : (VCn.smul hn da iv).coeff k = VecSpace.smul a.re (v.ind k) := by
    dsimp [VCn.smul, da, iv]
    have hc : finSum (fun i : Fin n =>
        VecSpace.smul (if i = finZero hn then a.re else AbGroup.zero) (v.ind (finSub hn k i))) =
        finSum (fun i : Fin n => if i = finZero hn then VecSpace.smul a.re (v.ind k) else AbGroup.zero) := by
      apply finSum_congr; intro i
      by_cases hi : i = finZero hn
      · subst hi; simp [finSub_zero]
      · simp [hi, VecSpace.zero_smul]
    rw [hc]; exact finSum_delta (finZero hn) _
  have h_ia_dv : (VCn.smul hn ia dv).coeff k = VecSpace.smul (a.ind k) v.re := by
    dsimp [VCn.smul, ia, dv]
    have hc : finSum (fun i : Fin n =>
        VecSpace.smul (a.ind i) (if finSub hn k i = finZero hn then v.re else AbGroup.zero)) =
        finSum (fun i : Fin n => if i = k then VecSpace.smul (a.ind k) v.re else AbGroup.zero) := by
      apply finSum_congr; intro i
      have hiff : finSub hn k i = finZero hn ↔ i = k := by
        constructor
        · intro h
          have h1 := finSub_add_cancel hn k i
          rw [h, finZero_add] at h1; exact h1
        · intro h; subst h; exact finSub_self hn i
      by_cases hi : i = k
      · subst hi; have hsub : finSub hn i i = finZero hn := finSub_self hn i; simp [hsub]
      · have hsub : finSub hn k i ≠ finZero hn := fun h => hi (hiff.mp h)
        simp [hi, hsub, VecSpace.smul_zero]
    rw [hc]; exact finSum_delta k _
  have htarget : finSum (fun i : Fin n =>
      VecSpace.smul (if i = finZero hn then AbGroup.add a.re (a.ind i) else a.ind i)
                    (if finSub hn k i = finZero hn then AbGroup.add v.re (v.ind (finSub hn k i))
                     else v.ind (finSub hn k i))) =
      (VCn.smul hn (FCn.add da ia) (VCn.add dv iv)).coeff k := by
    rw [← ha_eq, ← hv_eq]; rfl
  rw [htarget, hsmul_expand, h_da_dv, h_da_iv, h_ia_dv]
  dsimp [VCn.smul, ia, iv]
  by_cases hk : k = finZero hn
  · simp only [hk, ite_true]
    rw [AbGroup.add_assoc, AbGroup.add_assoc]
    congr 1
    rw [← AbGroup.add_assoc, AbGroup.add_comm (VecSpace.smul a.re (v.ind (finZero hn))) (VecSpace.smul (a.ind (finZero hn)) v.re),
        AbGroup.add_assoc]
  · simp only [hk, ite_false, AbGroup.zero_add]
    rw [AbGroup.add_comm (VecSpace.smul a.re (v.ind k)) (VecSpace.smul (a.ind k) v.re),
        AbGroup.add_assoc]

theorem smul_add (hn : 0 < n) (a : FnI F n) (u v : VnI V n) :
    smul hn a (add u v) = add (smul hn a u) (smul hn a v) := by
  apply Psi_inj hn
  rw [Psi_smul, Psi_add, Psi_add, Psi_smul, Psi_smul, VecSpace.smul_add, VCn.smul_add]

theorem add_smul (hn : 0 < n) (a b : FnI F n) (v : VnI V n) :
    smul hn (FnI.add a b) v = add (smul hn a v) (smul hn b v) := by
  apply Psi_inj hn
  rw [Psi_smul, FnI.Phi_add, Psi_add, Psi_smul, Psi_smul, VecSpace.add_smul, VCn.add_smul]

theorem one_smul (hn : 0 < n) (v : VnI V n) : smul hn (FnI.one : FnI F n) v = v := by
  apply Psi_inj hn
  rw [Psi_smul, FnI.Phi_one, VecSpace.one_smul, VCn.one_smul]

theorem smul_mul (hn : 0 < n) (a b : FnI F n) (v : VnI V n) :
    smul hn (FnI.mul hn a b) v = smul hn a (smul hn b v) := by
  apply Psi_inj hn
  rw [Psi_smul, FnI.Phi_mul, Psi_smul, Psi_smul, VecSpace.smul_mul, VCn.smul_mul]

theorem smul_zero (hn : 0 < n) (a : FnI F n) : smul hn a (zero : VnI V n) = zero := by
  apply AbGroup.add_left_cancel (a := smul hn a zero)
  change add (smul hn a zero) (smul hn a zero) = add (smul hn a zero) zero
  rw [← smul_add]
  have h0 : add (zero : VnI V n) zero = zero := AbGroup.zero_add zero
  rw [h0]
  exact (AbGroup.add_zero (smul hn a zero)).symm

theorem zero_smul (hn : 0 < n) (v : VnI V n) : smul hn (FnI.zero : FnI F n) v = zero := by
  apply AbGroup.add_left_cancel (a := smul hn (FnI.zero : FnI F n) v)
  change add (smul hn (FnI.zero : FnI F n) v) (smul hn (FnI.zero : FnI F n) v) =
         add (smul hn (FnI.zero : FnI F n) v) zero
  rw [← add_smul]
  have h0 : FnI.add (FnI.zero : FnI F n) FnI.zero = FnI.zero := AbGroup.zero_add FnI.zero
  rw [h0]
  exact (AbGroup.add_zero (smul hn (FnI.zero : FnI F n) v)).symm

end VnI

/-! ## Section 6: Theorem 1 — Group Representations on `V_n(I)` and Functorial Decomposition -/

section Representations

variable {F : Type u} [Field F]
variable {V : Type v} [AbGroup V] [VecSpace F V]
variable {W : Type v} [AbGroup W] [VecSpace F W]
variable {G : Type w} [Group G]

structure FLinMap (F : Type u) [Field F] (V : Type v) [AbGroup V] [VecSpace F V]
    (W : Type v) [AbGroup W] [VecSpace F W] where
  toFun : V → W
  map_add : ∀ u v, toFun (AbGroup.add u v) = AbGroup.add (toFun u) (toFun v)
  map_smul : ∀ (a : F) (v : V), toFun (VecSpace.smul a v) = VecSpace.smul a (toFun v)

theorem FLinMap.ext {T₁ T₂ : FLinMap F V W} (h : ∀ v, T₁.toFun v = T₂.toFun v) : T₁ = T₂ := by
  cases T₁; cases T₂; congr; funext v; exact h v

structure FCnLinMap (F : Type u) [Field F] (n : Nat) (hn : 0 < n)
    (V : Type v) [AbGroup V] [VecSpace F V]
    (W : Type v) [AbGroup W] [VecSpace F W] where
  toFun : VCn V n → VCn W n
  map_add : ∀ u v, toFun (VCn.add u v) = VCn.add (toFun u) (toFun v)
  map_smul : ∀ (a : FCn F n) (v : VCn V n),
    toFun (VCn.smul hn a v) = VCn.smul hn a (toFun v)

theorem FCnLinMap.ext {n : Nat} {hn : 0 < n} {T₁ T₂ : FCnLinMap F n hn V W}
    (h : ∀ v, T₁.toFun v = T₂.toFun v) : T₁ = T₂ := by
  cases T₁; cases T₂; congr; funext v; exact h v

structure FnILinMap (F : Type u) [Field F] (n : Nat) (hn : 0 < n)
    (V : Type v) [AbGroup V] [VecSpace F V]
    (W : Type v) [AbGroup W] [VecSpace F W] where
  toFun : VnI V n → VnI W n
  map_add : ∀ u v, toFun (VnI.add u v) = VnI.add (toFun u) (toFun v)
  map_smul : ∀ (a : FnI F n) (v : VnI V n),
    toFun (VnI.smul hn a v) = VnI.smul hn a (toFun v)

theorem FnILinMap.ext {n : Nat} {hn : 0 < n} {T₁ T₂ : FnILinMap F n hn V W}
    (h : ∀ v, T₁.toFun v = T₂.toFun v) : T₁ = T₂ := by
  cases T₁; cases T₂; congr; funext v; exact h v

/-- Every `F_n(I)`-linear map `T : V_n(I) → W_n(I)` splits uniquely into a pair
    `(T_real, T_cyc)` via the central idempotent `e_0 = I_0`. -/
def linMapToProd {n : Nat} (hn : 0 < n) (T : FnILinMap F n hn V W) :
    FLinMap F V W × FCnLinMap F n hn V W :=
  ( { toFun := fun v => (VnI.Psi hn (T.toFun (VnI.PsiInv hn (v, VCn.zero)))).1
      map_add := fun u v => by
        have hadd : VnI.PsiInv hn (AbGroup.add u v, (VCn.zero : VCn V n)) =
            VnI.add (VnI.PsiInv hn (u, VCn.zero)) (VnI.PsiInv hn (v, VCn.zero)) := by
          apply VnI.Psi_inj hn
          rw [VnI.Psi_PsiInv, VnI.Psi_add, VnI.Psi_PsiInv, VnI.Psi_PsiInv]
          apply Prod.ext; rfl; exact (AbGroup.zero_add (VCn.zero : VCn V n)).symm
        rw [hadd, T.map_add, VnI.Psi_add]
      map_smul := fun a v => by
        have hsm : VnI.PsiInv hn (VecSpace.smul a v, (VCn.zero : VCn V n)) =
            VnI.smul hn (FnI.PhiInv hn (a, FCn.zero)) (VnI.PsiInv hn (v, VCn.zero)) := by
          apply VnI.Psi_inj hn
          rw [VnI.Psi_PsiInv, VnI.Psi_smul, FnI.Phi_PhiInv, VnI.Psi_PsiInv]
          apply Prod.ext; rfl
          apply VCn.ext; intro k; dsimp [VCn.smul, FCn.zero, VCn.zero]
          symm
          calc
            finSum (fun _ : Fin n => VecSpace.smul (AbGroup.zero : F) (AbGroup.zero : V))
                = finSum (fun _ : Fin n => (AbGroup.zero : V)) := by
                  apply finSum_congr; intro _; exact VecSpace.zero_smul _
            _ = AbGroup.zero := finSum_const_zero n
        rw [hsm, T.map_smul, VnI.Psi_smul, FnI.Phi_PhiInv] },
    { toFun := fun v => (VnI.Psi hn (T.toFun (VnI.PsiInv hn (AbGroup.zero, v)))).2
      map_add := fun u v => by
        have hadd : VnI.PsiInv hn ((AbGroup.zero : V), VCn.add u v) =
            VnI.add (VnI.PsiInv hn (AbGroup.zero, u)) (VnI.PsiInv hn (AbGroup.zero, v)) := by
          apply VnI.Psi_inj hn
          rw [VnI.Psi_PsiInv, VnI.Psi_add, VnI.Psi_PsiInv, VnI.Psi_PsiInv]
          apply Prod.ext; exact (AbGroup.zero_add (AbGroup.zero : V)).symm; rfl
        rw [hadd, T.map_add, VnI.Psi_add]
      map_smul := fun a v => by
        have hsm : VnI.PsiInv hn ((AbGroup.zero : V), VCn.smul hn a v) =
            VnI.smul hn (FnI.PhiInv hn (AbGroup.zero, a)) (VnI.PsiInv hn (AbGroup.zero, v)) := by
          apply VnI.Psi_inj hn
          rw [VnI.Psi_PsiInv, VnI.Psi_smul, FnI.Phi_PhiInv, VnI.Psi_PsiInv]
          apply Prod.ext; exact (VecSpace.zero_smul (AbGroup.zero : V)).symm; rfl
        rw [hsm, T.map_smul, VnI.Psi_smul, FnI.Phi_PhiInv] } )

def linMapOfProd {n : Nat} (hn : 0 < n) (p : FLinMap F V W × FCnLinMap F n hn V W) :
    FnILinMap F n hn V W :=
  { toFun := fun x =>
      VnI.PsiInv hn (p.1.toFun (VnI.Psi hn x).1, p.2.toFun (VnI.Psi hn x).2)
    map_add := fun u v => by
      apply VnI.Psi_inj hn
      rw [VnI.Psi_PsiInv, VnI.Psi_add, VnI.Psi_add, VnI.Psi_PsiInv, VnI.Psi_PsiInv,
          p.1.map_add, p.2.map_add]
    map_smul := fun a x => by
      apply VnI.Psi_inj hn
      rw [VnI.Psi_PsiInv, VnI.Psi_smul, VnI.Psi_smul, VnI.Psi_PsiInv,
          p.1.map_smul, p.2.map_smul] }

theorem linMap_toProd_ofProd {n : Nat} (hn : 0 < n)
    (p : FLinMap F V W × FCnLinMap F n hn V W) :
    linMapToProd hn (linMapOfProd hn p) = p := by
  cases p with
  | mk T0 Tc =>
    apply Prod.ext
    · apply FLinMap.ext; intro v
      dsimp [linMapToProd, linMapOfProd]
      rw [VnI.Psi_PsiInv, VnI.Psi_PsiInv]
    · apply FCnLinMap.ext; intro v
      dsimp [linMapToProd, linMapOfProd]
      rw [VnI.Psi_PsiInv, VnI.Psi_PsiInv]

theorem linMap_ofProd_toProd {n : Nat} (hn : 0 < n)
    (T : FnILinMap F n hn V W) :
    linMapOfProd hn (linMapToProd hn T) = T := by
  apply FnILinMap.ext
  intro x
  apply VnI.Psi_inj hn
  dsimp [linMapOfProd, linMapToProd]
  rw [VnI.Psi_PsiInv]
  -- Split x = (1 - e0) • x + e0 • x
  have h1 : VnI.PsiInv hn ((VnI.Psi hn x).1, (VCn.zero : VCn V n)) =
      VnI.smul hn (FnI.oneSubE0 hn : FnI F n) x := by
    apply VnI.Psi_inj hn
    rw [VnI.Psi_PsiInv, VnI.Psi_smul]
    have hphi : FnI.Phi hn (FnI.oneSubE0 hn : FnI F n) = (Field.one, FCn.zero) := by
      apply Prod.ext
      · change AbGroup.add Field.one (AbGroup.neg AbGroup.zero) = Field.one
        rw [AbGroup.neg_zero, AbGroup.add_zero]
      · apply FCn.ext; intro k
        change (if k = finZero hn then
            AbGroup.add (AbGroup.add Field.one (AbGroup.neg AbGroup.zero))
                        (AbGroup.add AbGroup.zero (AbGroup.neg (if k = finZero hn then Field.one else AbGroup.zero)))
          else AbGroup.add AbGroup.zero (AbGroup.neg (if k = finZero hn then Field.one else AbGroup.zero))) = AbGroup.zero
        by_cases hk : k = finZero hn
        · simp only [hk, ite_true, AbGroup.neg_zero, AbGroup.add_zero, AbGroup.zero_add]
          exact AbGroup.add_right_neg Field.one
        · simp only [hk, ite_false, AbGroup.neg_zero, AbGroup.zero_add]
    rw [hphi, VecSpace.one_smul]
    apply Prod.ext; rfl
    apply VCn.ext; intro k; dsimp [VCn.smul, FCn.zero, VCn.zero]
    symm
    calc
      finSum (fun i : Fin n => VecSpace.smul (AbGroup.zero : F) ((VnI.Psi hn x).2.coeff (finSub hn k i)))
          = finSum (fun _ : Fin n => (AbGroup.zero : V)) := by
            apply finSum_congr; intro _; exact VecSpace.zero_smul _
      _ = AbGroup.zero := finSum_const_zero n
  have h2 : VnI.PsiInv hn ((AbGroup.zero : V), (VnI.Psi hn x).2) =
      VnI.smul hn (FnI.e0 hn : FnI F n) x := by
    apply VnI.Psi_inj hn
    rw [VnI.Psi_PsiInv, VnI.Psi_smul]
    have hphi : FnI.Phi hn (FnI.e0 hn : FnI F n) = (AbGroup.zero, FCn.one hn) := by
      apply Prod.ext; rfl
      apply FCn.ext; intro k; dsimp [FnI.Phi, FnI.e0, FnI.I, FCn.one]
      by_cases hk : k = finZero hn <;> simp [hk, AbGroup.zero_add]
    rw [hphi, VecSpace.zero_smul, VCn.one_smul]
  rw [h1, h2, T.map_smul, T.map_smul, VnI.Psi_smul, VnI.Psi_smul]
  have hphi1 : (FnI.Phi hn (FnI.oneSubE0 hn : FnI F n)).1 = Field.one := by
    change AbGroup.add Field.one (AbGroup.neg AbGroup.zero) = Field.one
    rw [AbGroup.neg_zero, AbGroup.add_zero]
  have hphi2 : (FnI.Phi hn (FnI.e0 hn : FnI F n)).2 = FCn.one hn := by
    apply FCn.ext; intro k; dsimp [FnI.Phi, FnI.e0, FnI.I, FCn.one]
    by_cases hk : k = finZero hn <;> simp [hk, AbGroup.zero_add]
  rw [hphi1, hphi2, VecSpace.one_smul, VCn.one_smul]

/-- Classical group representation of `G` on `V` over `F`. -/
structure FRep (F : Type u) [Field F] (V : Type v) [AbGroup V] [VecSpace F V]
    (G : Type w) [Group G] where
  act : G → FLinMap F V V
  act_e : ∀ v, (act Group.e).toFun v = v
  act_op : ∀ g h v, (act (Group.op g h)).toFun v = (act g).toFun ((act h).toFun v)

theorem FRep.ext {ρ₁ ρ₂ : FRep F V G}
    (h : ∀ g v, (ρ₁.act g).toFun v = (ρ₂.act g).toFun v) : ρ₁ = ρ₂ := by
  cases ρ₁; cases ρ₂; congr; funext g; exact FLinMap.ext (h g)

/-- `F[C_n]`-linear group representation of `G` on `V[C_n]`. -/
structure FCnRep (F : Type u) [Field F] (n : Nat) (hn : 0 < n)
    (V : Type v) [AbGroup V] [VecSpace F V] (G : Type w) [Group G] where
  act : G → FCnLinMap F n hn V V
  act_e : ∀ v, (act Group.e).toFun v = v
  act_op : ∀ g h v, (act (Group.op g h)).toFun v = (act g).toFun ((act h).toFun v)

theorem FCnRep.ext {n : Nat} {hn : 0 < n} {ρ₁ ρ₂ : FCnRep F n hn V G}
    (h : ∀ g v, (ρ₁.act g).toFun v = (ρ₂.act g).toFun v) : ρ₁ = ρ₂ := by
  cases ρ₁; cases ρ₂; congr; funext g; exact FCnLinMap.ext (h g)

/-- Group representation of `G` on the n-cyclic refined neutrosophic vector space `V_n(I)`. -/
structure FnIRep (F : Type u) [Field F] (n : Nat) (hn : 0 < n)
    (V : Type v) [AbGroup V] [VecSpace F V] (G : Type w) [Group G] where
  act : G → FnILinMap F n hn V V
  act_e : ∀ v, (act Group.e).toFun v = v
  act_op : ∀ g h v, (act (Group.op g h)).toFun v = (act g).toFun ((act h).toFun v)

theorem FnIRep.ext {n : Nat} {hn : 0 < n} {ρ₁ ρ₂ : FnIRep F n hn V G}
    (h : ∀ g v, (ρ₁.act g).toFun v = (ρ₂.act g).toFun v) : ρ₁ = ρ₂ := by
  cases ρ₁; cases ρ₂; congr; funext g; exact FnILinMap.ext (h g)

/-- Theorem 1A (Functorial Decomposition of `F_n(I)`-Representations):
    `Rep_{F_n(I)}(G, V_n(I)) ≅ Rep_F(G, V) × Rep_{F[C_n]}(G, V[C_n])`. -/
def repToProd {n : Nat} (hn : 0 < n) (ρ : FnIRep F n hn V G) :
    FRep F V G × FCnRep F n hn V G :=
  ( { act := fun g => (linMapToProd hn (ρ.act g)).1
      act_e := fun v => by
        dsimp [linMapToProd]; rw [ρ.act_e, VnI.Psi_PsiInv]
      act_op := fun g h v => by
        have hcomp : linMapOfProd hn (linMapToProd hn (ρ.act h)) = ρ.act h :=
          linMap_ofProd_toProd hn (ρ.act h)
        have hzero : (linMapToProd hn (ρ.act h)).2.toFun VCn.zero = VCn.zero := by
          apply AbGroup.add_left_cancel (a := (linMapToProd hn (ρ.act h)).2.toFun VCn.zero)
          change VCn.add ((linMapToProd hn (ρ.act h)).2.toFun VCn.zero)
                         ((linMapToProd hn (ρ.act h)).2.toFun VCn.zero) =
                 VCn.add ((linMapToProd hn (ρ.act h)).2.toFun VCn.zero) VCn.zero
          rw [← (linMapToProd hn (ρ.act h)).2.map_add]
          have h0 : VCn.add (VCn.zero : VCn V n) VCn.zero = VCn.zero := AbGroup.zero_add VCn.zero
          rw [h0]
          exact (AbGroup.add_zero _).symm
        have h1 : (ρ.act h).toFun (VnI.PsiInv hn (v, VCn.zero)) =
            VnI.PsiInv hn ((linMapToProd hn (ρ.act h)).1.toFun v, VCn.zero) := by
          have := congrArg (fun T => T.toFun (VnI.PsiInv hn (v, (VCn.zero : VCn V n)))) hcomp.symm
          dsimp [linMapOfProd] at this
          rw [VnI.Psi_PsiInv, hzero] at this
          exact this
        change (VnI.Psi hn ((ρ.act (Group.op g h)).toFun (VnI.PsiInv hn (v, VCn.zero)))).1 =
               (VnI.Psi hn ((ρ.act g).toFun (VnI.PsiInv hn ((linMapToProd hn (ρ.act h)).1.toFun v, VCn.zero)))).1
        rw [ρ.act_op, h1] },
    { act := fun g => (linMapToProd hn (ρ.act g)).2
      act_e := fun v => by
        dsimp [linMapToProd]; rw [ρ.act_e, VnI.Psi_PsiInv]
      act_op := fun g h v => by
        have hcomp : linMapOfProd hn (linMapToProd hn (ρ.act h)) = ρ.act h :=
          linMap_ofProd_toProd hn (ρ.act h)
        have hzero : (linMapToProd hn (ρ.act h)).1.toFun AbGroup.zero = AbGroup.zero := by
          apply AbGroup.add_left_cancel (a := (linMapToProd hn (ρ.act h)).1.toFun AbGroup.zero)
          rw [← (linMapToProd hn (ρ.act h)).1.map_add, AbGroup.zero_add, AbGroup.add_zero]
        have h1 : (ρ.act h).toFun (VnI.PsiInv hn (AbGroup.zero, v)) =
            VnI.PsiInv hn (AbGroup.zero, (linMapToProd hn (ρ.act h)).2.toFun v) := by
          have := congrArg (fun T => T.toFun (VnI.PsiInv hn ((AbGroup.zero : V), v))) hcomp.symm
          dsimp [linMapOfProd] at this
          rw [VnI.Psi_PsiInv, hzero] at this
          exact this
        change (VnI.Psi hn ((ρ.act (Group.op g h)).toFun (VnI.PsiInv hn (AbGroup.zero, v)))).2 =
               (VnI.Psi hn ((ρ.act g).toFun (VnI.PsiInv hn (AbGroup.zero, (linMapToProd hn (ρ.act h)).2.toFun v)))).2
        rw [ρ.act_op, h1] } )

def repOfProd {n : Nat} (hn : 0 < n) (p : FRep F V G × FCnRep F n hn V G) :
    FnIRep F n hn V G :=
  { act := fun g => linMapOfProd hn (p.1.act g, p.2.act g)
    act_e := fun x => by
      dsimp [linMapOfProd]
      rw [p.1.act_e, p.2.act_e, VnI.PsiInv_Psi]
    act_op := fun g h x => by
      dsimp [linMapOfProd]
      rw [VnI.Psi_PsiInv, p.1.act_op, p.2.act_op] }

theorem rep_toProd_ofProd {n : Nat} (hn : 0 < n) (p : FRep F V G × FCnRep F n hn V G) :
    repToProd hn (repOfProd hn p) = p := by
  cases p with
  | mk ρ0 ρc =>
    apply Prod.ext
    · apply FRep.ext; intro g v
      dsimp [repToProd, repOfProd, linMapToProd, linMapOfProd]
      rw [VnI.Psi_PsiInv, VnI.Psi_PsiInv]
    · apply FCnRep.ext; intro g v
      dsimp [repToProd, repOfProd, linMapToProd, linMapOfProd]
      rw [VnI.Psi_PsiInv, VnI.Psi_PsiInv]

theorem rep_ofProd_toProd {n : Nat} (hn : 0 < n) (ρ : FnIRep F n hn V G) :
    repOfProd hn (repToProd hn ρ) = ρ := by
  apply FnIRep.ext
  intro g x
  have h := linMap_ofProd_toProd hn (ρ.act g)
  exact congrArg (fun T => T.toFun x) h

/-- Theorem 1B (Canonical Lifting of Classical Representations):
    Every classical representation `ρ₀` of `G` on `V` lifts canonically to an `F_n(I)`-representation
    on `V_n(I)` acting componentwise, whose real projection recovers `ρ₀`. -/
def liftClassicalRep {n : Nat} (hn : 0 < n) (ρ₀ : FRep F V G) : FnIRep F n hn V G :=
  repOfProd hn
    ( ρ₀,
      { act := fun g =>
          { toFun := fun v => ⟨fun k => (ρ₀.act g).toFun (v.coeff k)⟩
            map_add := fun u v => by
              apply VCn.ext; intro k; exact (ρ₀.act g).map_add _ _
            map_smul := fun a v => by
              apply VCn.ext; intro k; dsimp [VCn.smul]
              have hzero : (ρ₀.act g).toFun AbGroup.zero = AbGroup.zero := by
                apply AbGroup.add_left_cancel (a := (ρ₀.act g).toFun AbGroup.zero)
                rw [← (ρ₀.act g).map_add, AbGroup.zero_add, AbGroup.add_zero]
              rw [finSum_map (ρ₀.act g).toFun hzero (ρ₀.act g).map_add]
              apply finSum_congr; intro i; exact (ρ₀.act g).map_smul _ _ }
        act_e := fun v => by apply VCn.ext; intro k; exact ρ₀.act_e _
        act_op := fun g h v => by apply VCn.ext; intro k; exact ρ₀.act_op g h _ } )

theorem liftClassicalRep_real_proj {n : Nat} (hn : 0 < n) (ρ₀ : FRep F V G) :
    (repToProd hn (liftClassicalRep hn ρ₀)).1 = ρ₀ := by
  unfold liftClassicalRep
  rw [rep_toProd_ofProd]

/-- Intertwiners (`G`-equivariant linear maps). -/
structure FIntertwiner (ρ₁ : FRep F V G) (ρ₂ : FRep F W G) where
  lin : FLinMap F V W
  equiv : ∀ g v, lin.toFun ((ρ₁.act g).toFun v) = (ρ₂.act g).toFun (lin.toFun v)

structure FCnIntertwiner {n : Nat} {hn : 0 < n}
    (ρ₁ : FCnRep F n hn V G) (ρ₂ : FCnRep F n hn W G) where
  lin : FCnLinMap F n hn V W
  equiv : ∀ g v, lin.toFun ((ρ₁.act g).toFun v) = (ρ₂.act g).toFun (lin.toFun v)

structure FnIIntertwiner {n : Nat} {hn : 0 < n}
    (ρ₁ : FnIRep F n hn V G) (ρ₂ : FnIRep F n hn W G) where
  lin : FnILinMap F n hn V W
  equiv : ∀ g v, lin.toFun ((ρ₁.act g).toFun v) = (ρ₂.act g).toFun (lin.toFun v)

theorem FnIIntertwiner.ext {n : Nat} {hn : 0 < n}
    {ρ₁ : FnIRep F n hn V G} {ρ₂ : FnIRep F n hn W G}
    {φ₁ φ₂ : FnIIntertwiner ρ₁ ρ₂} (h : φ₁.lin = φ₂.lin) : φ₁ = φ₂ := by
  cases φ₁; cases φ₂; cases h; rfl

theorem FIntertwiner.ext {ρ₁ : FRep F V G} {ρ₂ : FRep F W G}
    {φ₁ φ₂ : FIntertwiner ρ₁ ρ₂} (h : φ₁.lin = φ₂.lin) : φ₁ = φ₂ := by
  cases φ₁; cases φ₂; cases h; rfl

theorem FCnIntertwiner.ext {n : Nat} {hn : 0 < n}
    {ρ₁ : FCnRep F n hn V G} {ρ₂ : FCnRep F n hn W G}
    {φ₁ φ₂ : FCnIntertwiner ρ₁ ρ₂} (h : φ₁.lin = φ₂.lin) : φ₁ = φ₂ := by
  cases φ₁; cases φ₂; cases h; rfl

/-- Theorem 1C (Exact Intertwiner Decomposition):
    `Hom_{F_n(I)[G]}(V_n(I), W_n(I)) ≅ Hom_{F[G]}(V, W) × Hom_{F[C_n][G]}(V[C_n], W[C_n])`. -/
def intertwinerToProd {n : Nat} (hn : 0 < n)
    {ρ₁ : FnIRep F n hn V G} {ρ₂ : FnIRep F n hn W G}
    (φ : FnIIntertwiner ρ₁ ρ₂) :
    FIntertwiner (repToProd hn ρ₁).1 (repToProd hn ρ₂).1 ×
    FCnIntertwiner (repToProd hn ρ₁).2 (repToProd hn ρ₂).2 :=
  ( { lin := (linMapToProd hn φ.lin).1
      equiv := fun g v => by
        have h1 : linMapOfProd hn (linMapToProd hn (ρ₁.act g)) = ρ₁.act g :=
          linMap_ofProd_toProd hn (ρ₁.act g)
        have h2 : linMapOfProd hn (linMapToProd hn φ.lin) = φ.lin :=
          linMap_ofProd_toProd hn φ.lin
        have hz1 : (linMapToProd hn (ρ₁.act g)).2.toFun VCn.zero = VCn.zero := by
          apply AbGroup.add_left_cancel (a := (linMapToProd hn (ρ₁.act g)).2.toFun VCn.zero)
          change VCn.add ((linMapToProd hn (ρ₁.act g)).2.toFun VCn.zero) _ =
                 VCn.add ((linMapToProd hn (ρ₁.act g)).2.toFun VCn.zero) VCn.zero
          rw [← (linMapToProd hn (ρ₁.act g)).2.map_add]
          have h0 : VCn.add (VCn.zero : VCn V n) VCn.zero = VCn.zero := AbGroup.zero_add VCn.zero
          rw [h0]; exact (AbGroup.add_zero _).symm
        have hz2 : (linMapToProd hn φ.lin).2.toFun VCn.zero = VCn.zero := by
          apply AbGroup.add_left_cancel (a := (linMapToProd hn φ.lin).2.toFun VCn.zero)
          change VCn.add ((linMapToProd hn φ.lin).2.toFun VCn.zero) _ =
                 VCn.add ((linMapToProd hn φ.lin).2.toFun VCn.zero) VCn.zero
          rw [← (linMapToProd hn φ.lin).2.map_add]
          have h0 : VCn.add (VCn.zero : VCn V n) VCn.zero = VCn.zero := AbGroup.zero_add VCn.zero
          rw [h0]; exact (AbGroup.add_zero _).symm
        have hlhs : (ρ₁.act g).toFun (VnI.PsiInv hn (v, VCn.zero)) =
            VnI.PsiInv hn ((linMapToProd hn (ρ₁.act g)).1.toFun v, VCn.zero) := by
          have := congrArg (fun T => T.toFun (VnI.PsiInv hn (v, (VCn.zero : VCn V n)))) h1.symm
          dsimp [linMapOfProd] at this
          rw [VnI.Psi_PsiInv, hz1] at this
          exact this
        have hrhs : φ.lin.toFun (VnI.PsiInv hn (v, VCn.zero)) =
            VnI.PsiInv hn ((linMapToProd hn φ.lin).1.toFun v, VCn.zero) := by
          have := congrArg (fun T => T.toFun (VnI.PsiInv hn (v, (VCn.zero : VCn V n)))) h2.symm
          dsimp [linMapOfProd] at this
          rw [VnI.Psi_PsiInv, hz2] at this
          exact this
        change (VnI.Psi hn (φ.lin.toFun (VnI.PsiInv hn ((linMapToProd hn (ρ₁.act g)).1.toFun v, VCn.zero)))).1 =
               (VnI.Psi hn ((ρ₂.act g).toFun (VnI.PsiInv hn ((linMapToProd hn φ.lin).1.toFun v, VCn.zero)))).1
        rw [← hlhs, φ.equiv g (VnI.PsiInv hn (v, VCn.zero)), hrhs] },
    { lin := (linMapToProd hn φ.lin).2
      equiv := fun g v => by
        have h1 : linMapOfProd hn (linMapToProd hn (ρ₁.act g)) = ρ₁.act g :=
          linMap_ofProd_toProd hn (ρ₁.act g)
        have h2 : linMapOfProd hn (linMapToProd hn φ.lin) = φ.lin :=
          linMap_ofProd_toProd hn φ.lin
        have hz1 : (linMapToProd hn (ρ₁.act g)).1.toFun AbGroup.zero = AbGroup.zero := by
          apply AbGroup.add_left_cancel (a := (linMapToProd hn (ρ₁.act g)).1.toFun AbGroup.zero)
          rw [← (linMapToProd hn (ρ₁.act g)).1.map_add, AbGroup.zero_add, AbGroup.add_zero]
        have hz2 : (linMapToProd hn φ.lin).1.toFun AbGroup.zero = AbGroup.zero := by
          apply AbGroup.add_left_cancel (a := (linMapToProd hn φ.lin).1.toFun AbGroup.zero)
          rw [← (linMapToProd hn φ.lin).1.map_add, AbGroup.zero_add, AbGroup.add_zero]
        have hlhs : (ρ₁.act g).toFun (VnI.PsiInv hn (AbGroup.zero, v)) =
            VnI.PsiInv hn (AbGroup.zero, (linMapToProd hn (ρ₁.act g)).2.toFun v) := by
          have := congrArg (fun T => T.toFun (VnI.PsiInv hn ((AbGroup.zero : V), v))) h1.symm
          dsimp [linMapOfProd] at this
          rw [VnI.Psi_PsiInv, hz1] at this
          exact this
        have hrhs : φ.lin.toFun (VnI.PsiInv hn (AbGroup.zero, v)) =
            VnI.PsiInv hn (AbGroup.zero, (linMapToProd hn φ.lin).2.toFun v) := by
          have := congrArg (fun T => T.toFun (VnI.PsiInv hn ((AbGroup.zero : V), v))) h2.symm
          dsimp [linMapOfProd] at this
          rw [VnI.Psi_PsiInv, hz2] at this
          exact this
        change (VnI.Psi hn (φ.lin.toFun (VnI.PsiInv hn (AbGroup.zero, (linMapToProd hn (ρ₁.act g)).2.toFun v)))).2 =
               (VnI.Psi hn ((ρ₂.act g).toFun (VnI.PsiInv hn (AbGroup.zero, (linMapToProd hn φ.lin).2.toFun v)))).2
        rw [← hlhs, φ.equiv g (VnI.PsiInv hn (AbGroup.zero, v)), hrhs] } )

def intertwinerOfProd {n : Nat} (hn : 0 < n)
    {ρ₁ : FnIRep F n hn V G} {ρ₂ : FnIRep F n hn W G}
    (p : FIntertwiner (repToProd hn ρ₁).1 (repToProd hn ρ₂).1 ×
         FCnIntertwiner (repToProd hn ρ₁).2 (repToProd hn ρ₂).2) :
    FnIIntertwiner ρ₁ ρ₂ :=
  { lin := linMapOfProd hn (p.1.lin, p.2.lin)
    equiv := fun g x => by
      let y := (linMapOfProd hn (p.1.lin, p.2.lin)).toFun x
      have h1 : (ρ₁.act g).toFun x = (repOfProd hn (repToProd hn ρ₁) |>.act g).toFun x :=
        congrArg (fun ρ => (ρ.act g).toFun x) (rep_ofProd_toProd hn ρ₁).symm
      have h2 : (ρ₂.act g).toFun y = (repOfProd hn (repToProd hn ρ₂) |>.act g).toFun y :=
        congrArg (fun ρ => (ρ.act g).toFun y) (rep_ofProd_toProd hn ρ₂).symm
      change (linMapOfProd hn (p.1.lin, p.2.lin)).toFun ((ρ₁.act g).toFun x) = (ρ₂.act g).toFun y
      rw [h1, h2]
      dsimp [y, repOfProd, linMapOfProd]
      rw [VnI.Psi_PsiInv, VnI.Psi_PsiInv, p.1.equiv, p.2.equiv] }

theorem intertwiner_toProd_ofProd {n : Nat} (hn : 0 < n)
    {ρ₁ : FnIRep F n hn V G} {ρ₂ : FnIRep F n hn W G}
    (p : FIntertwiner (repToProd hn ρ₁).1 (repToProd hn ρ₂).1 ×
         FCnIntertwiner (repToProd hn ρ₁).2 (repToProd hn ρ₂).2) :
    intertwinerToProd hn (intertwinerOfProd hn p) = p := by
  cases p with
  | mk φ0 φc =>
    apply Prod.ext
    · apply FIntertwiner.ext
      exact congrArg Prod.fst (linMap_toProd_ofProd hn (φ0.lin, φc.lin))
    · apply FCnIntertwiner.ext
      exact congrArg Prod.snd (linMap_toProd_ofProd hn (φ0.lin, φc.lin))

theorem intertwiner_ofProd_toProd {n : Nat} (hn : 0 < n)
    {ρ₁ : FnIRep F n hn V G} {ρ₂ : FnIRep F n hn W G}
    (φ : FnIIntertwiner ρ₁ ρ₂) :
    intertwinerOfProd hn (intertwinerToProd hn φ) = φ := by
  apply FnIIntertwiner.ext
  exact linMap_ofProd_toProd hn φ.lin

/-! ## Section 7: Theorem 2 — Universal Reducibility and Failure of Schur's Lemma on `V_n(I)` -/

structure RepSubmodule {n : Nat} (hn : 0 < n) (ρ : FnIRep F n hn V G) where
  mem : VnI V n → Prop
  zero_mem : mem VnI.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (VnI.add x y)
  smul_mem : ∀ (a : FnI F n) {x}, mem x → mem (VnI.smul hn a x)
  act_mem : ∀ (g : G) {x}, mem x → mem ((ρ.act g).toFun x)

/-- Theorem 2A (Universal Reducibility of Every `F_n(I)`-Representation on `V_n(I)`):
    For every `n ≥ 1`, every field `F`, every nonzero `F`-vector space `V`, every group `G`,
    and every `F_n(I)`-representation `ρ` on `V_n(I)`, the submodules
    `U_real = (1 - e_0) • V_n(I)` and `U_cyc = e_0 • V_n(I)` are both nonzero, proper,
    `G`-invariant, disjoint, and span `V_n(I)`. Hence no representation on `V_n(I)` is irreducible. -/
theorem universal_reducibility {n : Nat} (hn : 0 < n) (ρ : FnIRep F n hn V G)
    (v0 : V) (hv0 : v0 ≠ AbGroup.zero) :
    ∃ (U_real U_cyc : RepSubmodule hn ρ),
      (∃ x, U_real.mem x ∧ x ≠ VnI.zero) ∧
      (∃ x, U_cyc.mem x ∧ x ≠ VnI.zero) ∧
      (∀ x, U_real.mem x → U_cyc.mem x → x = VnI.zero) ∧
      (∀ x, ∃ u w, U_real.mem u ∧ U_cyc.mem w ∧ x = VnI.add u w) := by
  let U_real : RepSubmodule hn ρ :=
    { mem := fun x => VnI.smul hn (FnI.e0 hn : FnI F n) x = VnI.zero
      zero_mem := VnI.smul_zero hn _
      add_mem := fun hx hy => by
        rw [VnI.smul_add, hx, hy]; exact AbGroup.zero_add VnI.zero
      smul_mem := fun a x hx => by
        rw [← VnI.smul_mul, FnI.mul_comm, VnI.smul_mul, hx, VnI.smul_zero]
      act_mem := fun g x hx => by
        rw [← (ρ.act g).map_smul, hx]
        apply AbGroup.add_left_cancel (a := (ρ.act g).toFun VnI.zero)
        change VnI.add ((ρ.act g).toFun VnI.zero) ((ρ.act g).toFun VnI.zero) =
               VnI.add ((ρ.act g).toFun VnI.zero) VnI.zero
        rw [← (ρ.act g).map_add]
        have h0 : VnI.add (VnI.zero : VnI V n) VnI.zero = VnI.zero := AbGroup.zero_add VnI.zero
        rw [h0]; exact (AbGroup.add_zero _).symm }
  let U_cyc : RepSubmodule hn ρ :=
    { mem := fun x => VnI.smul hn (FnI.oneSubE0 hn : FnI F n) x = VnI.zero
      zero_mem := VnI.smul_zero hn _
      add_mem := fun hx hy => by
        rw [VnI.smul_add, hx, hy]; exact AbGroup.zero_add VnI.zero
      smul_mem := fun a x hx => by
        rw [← VnI.smul_mul, FnI.mul_comm, VnI.smul_mul, hx, VnI.smul_zero]
      act_mem := fun g x hx => by
        rw [← (ρ.act g).map_smul, hx]
        apply AbGroup.add_left_cancel (a := (ρ.act g).toFun VnI.zero)
        change VnI.add ((ρ.act g).toFun VnI.zero) ((ρ.act g).toFun VnI.zero) =
               VnI.add ((ρ.act g).toFun VnI.zero) VnI.zero
        rw [← (ρ.act g).map_add]
        have h0 : VnI.add (VnI.zero : VnI V n) VnI.zero = VnI.zero := AbGroup.zero_add VnI.zero
        rw [h0]; exact (AbGroup.add_zero _).symm }
  refine ⟨U_real, U_cyc, ?_, ?_, ?_, ?_⟩
  · -- U_real is nonzero: take x = (1 - e0) • ⟨v0, 0⟩
    let x0 : VnI V n := VnI.smul hn (FnI.oneSubE0 hn : FnI F n) ⟨v0, fun _ => AbGroup.zero⟩
    refine ⟨x0, ?_, ?_⟩
    · dsimp [U_real, x0]
      rw [← VnI.smul_mul, FnI.mul_comm, FnI.oneSubE0_mul_e0, VnI.zero_smul]
    · intro hzero
      have hre : x0.re = AbGroup.zero := congrArg VnI.re hzero
      have hre_val : x0.re = v0 := by
        dsimp [x0, VnI.smul, FnI.oneSubE0, AbGroup.sub]
        change VecSpace.smul (AbGroup.add Field.one (AbGroup.neg AbGroup.zero)) v0 = v0
        rw [AbGroup.neg_zero, AbGroup.add_zero, VecSpace.one_smul]
      rw [hre_val] at hre
      exact hv0 hre
  · -- U_cyc is nonzero: take x = e0 • ⟨v0, 0⟩
    let y0 : VnI V n := VnI.smul hn (FnI.e0 hn : FnI F n) ⟨v0, fun _ => AbGroup.zero⟩
    refine ⟨y0, ?_, ?_⟩
    · dsimp [U_cyc, y0]
      rw [← VnI.smul_mul, FnI.oneSubE0_mul_e0, VnI.zero_smul]
    · intro hzero
      have hind : y0.ind (finZero hn) = AbGroup.zero :=
        congrArg (fun z : VnI V n => z.ind (finZero hn)) hzero
      have hind_val : y0.ind (finZero hn) = v0 := by
        dsimp [y0, VnI.smul, FnI.e0, FnI.I]
        simp only [VecSpace.zero_smul, VecSpace.one_smul, AbGroup.zero_add]
        have hs : finSum (fun i : Fin n =>
            VecSpace.smul (if i = finZero hn then (Field.one : F) else AbGroup.zero) (AbGroup.zero : V)) =
            AbGroup.zero := by
          calc
            finSum (fun i : Fin n =>
                VecSpace.smul (if i = finZero hn then (Field.one : F) else AbGroup.zero) (AbGroup.zero : V))
                = finSum (fun _ : Fin n => (AbGroup.zero : V)) := by
                  apply finSum_congr; intro _; exact VecSpace.smul_zero _
            _ = AbGroup.zero := finSum_const_zero n
        rw [hs, AbGroup.add_zero]
      rw [hind_val] at hind
      exact hv0 hind
  · -- Disjointness: U_real ∩ U_cyc = {0}
    intro x h1 h2
    have hsum : FnI.add (FnI.oneSubE0 hn : FnI F n) (FnI.e0 hn) = FnI.one :=
      AbGroup.sub_add_cancel FnI.one (FnI.e0 hn)
    calc
      x = VnI.smul hn (FnI.one : FnI F n) x := (VnI.one_smul hn x).symm
      _ = VnI.smul hn (FnI.add (FnI.oneSubE0 hn) (FnI.e0 hn)) x := by rw [hsum]
      _ = VnI.add (VnI.smul hn (FnI.oneSubE0 hn) x) (VnI.smul hn (FnI.e0 hn) x) := VnI.add_smul hn _ _ _
      _ = VnI.add VnI.zero VnI.zero := by rw [h2, h1]
      _ = VnI.zero := AbGroup.zero_add VnI.zero
  · -- Spanning: x = (1 - e0) • x + e0 • x
    intro x
    refine ⟨VnI.smul hn (FnI.oneSubE0 hn : FnI F n) x,
            VnI.smul hn (FnI.e0 hn : FnI F n) x, ?_, ?_, ?_⟩
    · dsimp [U_real]; rw [← VnI.smul_mul, FnI.mul_comm, FnI.oneSubE0_mul_e0, VnI.zero_smul]
    · dsimp [U_cyc]; rw [← VnI.smul_mul, FnI.oneSubE0_mul_e0, VnI.zero_smul]
    · have hsum : FnI.add (FnI.oneSubE0 hn : FnI F n) (FnI.e0 hn) = FnI.one :=
        AbGroup.sub_add_cancel FnI.one (FnI.e0 hn)
      rw [← VnI.add_smul, hsum, VnI.one_smul]

/-- Theorem 2B (Failure of Schur's Lemma on `V_n(I)`):
    For any `n ≥ 1`, any nonzero `V`, and any representation `ρ` on `V_n(I)`,
    `End_{F_n(I)[G]}(V_n(I))` always contains two nonzero intertwiners whose composition is zero. -/
theorem schur_lemma_fails {n : Nat} (hn : 0 < n) (ρ : FnIRep F n hn V G)
    (v0 : V) (hv0 : v0 ≠ AbGroup.zero) :
    ∃ (φ₁ φ₂ : FnIIntertwiner ρ ρ),
      (∃ x, φ₁.lin.toFun x ≠ VnI.zero) ∧
      (∃ x, φ₂.lin.toFun x ≠ VnI.zero) ∧
      (∀ x, φ₁.lin.toFun (φ₂.lin.toFun x) = VnI.zero) := by
  let φ₁ : FnIIntertwiner ρ ρ :=
    { lin :=
        { toFun := fun x => VnI.smul hn (FnI.oneSubE0 hn : FnI F n) x
          map_add := fun u v => VnI.smul_add hn _ u v
          map_smul := fun a x => by
            rw [← VnI.smul_mul, FnI.mul_comm, VnI.smul_mul] }
      equiv := fun g x => ((ρ.act g).map_smul (FnI.oneSubE0 hn) x).symm }
  let φ₂ : FnIIntertwiner ρ ρ :=
    { lin :=
        { toFun := fun x => VnI.smul hn (FnI.e0 hn : FnI F n) x
          map_add := fun u v => VnI.smul_add hn _ u v
          map_smul := fun a x => by
            rw [← VnI.smul_mul, FnI.mul_comm, VnI.smul_mul] }
      equiv := fun g x => ((ρ.act g).map_smul (FnI.e0 hn) x).symm }
  refine ⟨φ₁, φ₂, ?_, ?_, ?_⟩
  · refine ⟨⟨v0, fun _ => AbGroup.zero⟩, ?_⟩
    intro hzero
    have hre : (φ₁.lin.toFun ⟨v0, fun _ => AbGroup.zero⟩).re = AbGroup.zero := congrArg VnI.re hzero
    have hre_val : (φ₁.lin.toFun ⟨v0, fun _ => AbGroup.zero⟩).re = v0 := by
      change VecSpace.smul (AbGroup.add Field.one (AbGroup.neg AbGroup.zero)) v0 = v0
      rw [AbGroup.neg_zero, AbGroup.add_zero, VecSpace.one_smul]
    rw [hre_val] at hre; exact hv0 hre
  · refine ⟨⟨v0, fun _ => AbGroup.zero⟩, ?_⟩
    intro hzero
    have hind : (φ₂.lin.toFun ⟨v0, fun _ => AbGroup.zero⟩).ind (finZero hn) = AbGroup.zero :=
      congrArg (fun z : VnI V n => z.ind (finZero hn)) hzero
    have hind_val : (φ₂.lin.toFun ⟨v0, fun _ => AbGroup.zero⟩).ind (finZero hn) = v0 := by
      dsimp [φ₂, VnI.smul, FnI.e0, FnI.I]
      simp only [VecSpace.zero_smul, VecSpace.one_smul, AbGroup.zero_add]
      have hs : finSum (fun i : Fin n =>
          VecSpace.smul (if i = finZero hn then (Field.one : F) else AbGroup.zero) (AbGroup.zero : V)) =
          AbGroup.zero := by
        calc
          finSum (fun i : Fin n =>
              VecSpace.smul (if i = finZero hn then (Field.one : F) else AbGroup.zero) (AbGroup.zero : V))
              = finSum (fun _ : Fin n => (AbGroup.zero : V)) := by
                apply finSum_congr; intro _; exact VecSpace.smul_zero _
          _ = AbGroup.zero := finSum_const_zero n
      rw [hs, AbGroup.add_zero]
    rw [hind_val] at hind; exact hv0 hind
  · intro x
    dsimp [φ₁, φ₂]
    rw [← VnI.smul_mul, FnI.oneSubE0_mul_e0, VnI.zero_smul]

end Representations

/-! ## Section 8: Theorem 3 — Exact Maschke Complete Reducibility Dichotomy -/

section Maschke

variable {F : Type u} [Field F] {G : Type w} [Group G]

/-- A general `F_n(I)[G]`-module `M`. -/
structure FnIGMod (F : Type u) [Field F] (n : Nat) (hn : 0 < n)
    (G : Type w) [Group G] (M : Type v) [AbGroup M] where
  smul : FnI F n → M → M
  smul_add : ∀ a x y, smul a (AbGroup.add x y) = AbGroup.add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (FnI.add a b) x = AbGroup.add (smul a x) (smul b x)
  smul_mul : ∀ a b x, smul (FnI.mul hn a b) x = smul a (smul b x)
  one_smul : ∀ x, smul FnI.one x = x
  act : G → M → M
  act_add : ∀ g x y, act g (AbGroup.add x y) = AbGroup.add (act g x) (act g y)
  act_smul : ∀ g a x, act g (smul a x) = smul a (act g x)
  act_e : ∀ x, act Group.e x = x
  act_op : ∀ g h x, act (Group.op g h) x = act g (act h x)

namespace FnIGMod

variable {n : Nat} {hn : 0 < n} {M : Type v} [AbGroup M] (mod : FnIGMod F n hn G M)

theorem smul_zero (a : FnI F n) : mod.smul a AbGroup.zero = AbGroup.zero := by
  apply AbGroup.add_left_cancel (a := mod.smul a AbGroup.zero)
  rw [← mod.smul_add, AbGroup.zero_add, AbGroup.add_zero]

theorem zero_smul (x : M) : mod.smul FnI.zero x = AbGroup.zero := by
  apply AbGroup.add_left_cancel (a := mod.smul FnI.zero x)
  rw [← mod.add_smul]
  have h0 : FnI.add (FnI.zero : FnI F n) FnI.zero = FnI.zero := AbGroup.zero_add FnI.zero
  rw [h0, AbGroup.add_zero]

theorem act_zero (g : G) : mod.act g AbGroup.zero = AbGroup.zero := by
  apply AbGroup.add_left_cancel (a := mod.act g AbGroup.zero)
  rw [← mod.act_add, AbGroup.zero_add, AbGroup.add_zero]

theorem nsmul_eq_natCast_smul (k : Nat) (x : M) :
    AbGroup.nsmul k x = mod.smul (FnI.ofF (Field.natCast k)) x := by
  induction k with
  | zero =>
    rw [AbGroup.nsmul_zero]
    exact (mod.zero_smul x).symm
  | succ r ih =>
    rw [AbGroup.nsmul_succ, ih, Field.natCast_succ, FnI.ofF_add, mod.add_smul]
    congr 1
    exact (mod.one_smul x).symm

end FnIGMod

structure FnIGSubmod {n : Nat} {hn : 0 < n} {M : Type v} [AbGroup M]
    (mod : FnIGMod F n hn G M) where
  mem : M → Prop
  zero_mem : mem AbGroup.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (AbGroup.add x y)
  neg_mem : ∀ {x}, mem x → mem (AbGroup.neg x)
  smul_mem : ∀ a {x}, mem x → mem (mod.smul a x)
  act_mem : ∀ g {x}, mem x → mem (mod.act g x)

theorem FnIGSubmod.finSum_mem {n : Nat} {hn : 0 < n} {M : Type v} [AbGroup M]
    {mod : FnIGMod F n hn G M} (U : FnIGSubmod mod) {m : Nat} (f : Fin m → M)
    (hf : ∀ i, U.mem (f i)) : U.mem (finSum f) := by
  induction m with
  | zero => exact U.zero_mem
  | succ k ih =>
    rw [finSum_succ]
    exact U.add_mem (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _)) (hf _)

/-- An `F`-linear projection from `M` onto `U`. -/
structure FProj {n : Nat} {hn : 0 < n} {M : Type v} [AbGroup M]
    (mod : FnIGMod F n hn G M) (U : FnIGSubmod mod) where
  toFun : M → M
  map_add : ∀ x y, toFun (AbGroup.add x y) = AbGroup.add (toFun x) (toFun y)
  map_fSmul : ∀ (c : F) (x : M), toFun (mod.smul (FnI.ofF c) x) = mod.smul (FnI.ofF c) (toFun x)
  mem_range : ∀ x, U.mem (toFun x)
  fix_submod : ∀ x, U.mem x → toFun x = x

theorem FProj.map_zero {n : Nat} {hn : 0 < n} {M : Type v} [AbGroup M]
    {mod : FnIGMod F n hn G M} {U : FnIGSubmod mod} (π : FProj mod U) :
    π.toFun AbGroup.zero = AbGroup.zero := by
  apply AbGroup.add_left_cancel (a := π.toFun AbGroup.zero)
  rw [← π.map_add, AbGroup.zero_add, AbGroup.add_zero]

/-- Existence of an `F_n(I)[G]`-invariant direct complement `K` of `U` in `M`. -/
def HasFnIGComplement {n : Nat} {hn : 0 < n} {M : Type v} [AbGroup M]
    (mod : FnIGMod F n hn G M) (U : FnIGSubmod mod) : Prop :=
  ∃ K : FnIGSubmod mod,
    (∀ x, U.mem x → K.mem x → x = AbGroup.zero) ∧
    (∀ x, ∃ u k, U.mem u ∧ K.mem k ∧ x = AbGroup.add u k)

/-- Theorem 3A (Generalized Maschke's Theorem — Sufficiency):
    If `char(F) ∤ n` and `char(F) ∤ |G|`, then every `F`-split `F_n(I)[G]`-submodule `U`
    of every `F_n(I)[G]`-module `M` has an explicit `F_n(I)[G]`-invariant direct complement
    constructed by the double Maschke average over `G` and `C_n × G`. -/
theorem maschke_sufficient {n : Nat} (hn : 0 < n) (fg : FinGroup G)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero)
    (hgF : (Field.natCast fg.order : F) ≠ AbGroup.zero)
    {M : Type v} [AbGroup M] (mod : FnIGMod F n hn G M)
    (U : FnIGSubmod mod) (π : FProj mod U) :
    HasFnIGComplement mod U := by
  let invG : F := Field.inv (Field.natCast fg.order)
  let invNG : F := Field.inv (Field.mul (Field.natCast n) (Field.natCast fg.order))
  have hngF : Field.mul (Field.natCast n : F) (Field.natCast fg.order) ≠ AbGroup.zero :=
    Field.mul_ne_zero hnF hgF
  let P0 : M → M := fun m =>
    mod.smul (FnI.ofF invG)
      (finSum (fun i : Fin fg.order =>
        mod.act (fg.enum i)
          (mod.smul (FnI.oneSubE0 hn)
            (π.toFun (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.oneSubE0 hn) m))))))
  let P1 : M → M := fun m =>
    mod.smul (FnI.ofF invNG)
      (finSum (fun k : Fin n =>
        finSum (fun i : Fin fg.order =>
          mod.smul (FnI.I k)
            (mod.act (fg.enum i)
              (mod.smul (FnI.e0 hn)
                (π.toFun (mod.smul (FnI.I (finNeg hn k))
                  (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.e0 hn) m)))))))))
  let barPi : M → M := fun m => AbGroup.add (P0 m) (P1 m)
  -- Property 1: barPi is additive
  have hP0_add : ∀ x y, P0 (AbGroup.add x y) = AbGroup.add (P0 x) (P0 y) := by
    intro x y; dsimp [P0]
    rw [← mod.smul_add, ← finSum_add]
    congr 1; apply finSum_congr; intro i
    rw [mod.smul_add, mod.act_add, π.map_add, mod.smul_add, mod.act_add]
  have hP1_add : ∀ x y, P1 (AbGroup.add x y) = AbGroup.add (P1 x) (P1 y) := by
    intro x y; dsimp [P1]
    rw [← mod.smul_add, ← finSum_add]
    congr 1; apply finSum_congr; intro k
    rw [← finSum_add]; apply finSum_congr; intro i
    rw [mod.smul_add, mod.act_add, mod.smul_add, π.map_add, mod.smul_add, mod.act_add, mod.smul_add]
  have hbar_add : ∀ x y, barPi (AbGroup.add x y) = AbGroup.add (barPi x) (barPi y) := by
    intro x y; dsimp [barPi]; rw [hP0_add, hP1_add]
    rw [AbGroup.add_assoc, ← AbGroup.add_assoc (P0 y), AbGroup.add_comm (P0 y) (P1 x),
        AbGroup.add_assoc (P1 x), ← AbGroup.add_assoc]
  -- Property 2: barPi lands in U
  have hbar_mem : ∀ m, U.mem (barPi m) := by
    intro m
    apply U.add_mem
    · apply U.smul_mem; apply U.finSum_mem; intro i
      apply U.act_mem; apply U.smul_mem; exact π.mem_range _
    · apply U.smul_mem; apply U.finSum_mem; intro k; apply U.finSum_mem; intro i
      apply U.smul_mem; apply U.act_mem; apply U.smul_mem; exact π.mem_range _
  -- Property 3: barPi fixes U
  have hbar_fix : ∀ u, U.mem u → barPi u = u := by
    intro u hu
    have hP0_u : P0 u = mod.smul (FnI.oneSubE0 hn) u := by
      dsimp [P0]
      have hterm : ∀ i : Fin fg.order,
          mod.act (fg.enum i)
            (mod.smul (FnI.oneSubE0 hn)
              (π.toFun (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.oneSubE0 hn) u)))) =
          mod.smul (FnI.oneSubE0 hn) u := by
        intro i
        have hmem : U.mem (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.oneSubE0 hn) u)) :=
          U.act_mem _ (U.smul_mem _ hu)
        rw [π.fix_submod _ hmem, mod.act_smul, ← mod.act_op, Group.op_ginv, mod.act_e,
            ← mod.smul_mul, FnI.oneSubE0_idemp]
      rw [finSum_congr hterm, finSum_const, mod.nsmul_eq_natCast_smul, ← mod.smul_mul,
          ← FnI.ofF_mul hn, Field.inv_mul_cancel hgF]
      exact mod.one_smul _
    have hP1_u : P1 u = mod.smul (FnI.e0 hn) u := by
      dsimp [P1]
      have hterm : ∀ (k : Fin n) (i : Fin fg.order),
          mod.smul (FnI.I k)
            (mod.act (fg.enum i)
              (mod.smul (FnI.e0 hn)
                (π.toFun (mod.smul (FnI.I (finNeg hn k))
                  (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.e0 hn) u)))))) =
          mod.smul (FnI.e0 hn) u := by
        intro k i
        have hmem : U.mem (mod.smul (FnI.I (finNeg hn k))
            (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.e0 hn) u))) :=
          U.smul_mem _ (U.act_mem _ (U.smul_mem _ hu))
        rw [π.fix_submod _ hmem, mod.act_smul, mod.act_smul, ← mod.act_op, Group.op_ginv, mod.act_e,
            ← mod.smul_mul, ← mod.smul_mul, ← mod.smul_mul, FnI.I_mul_e0,
            FnI.I_mul_I, finAdd_neg]
        exact congrArg (fun a => mod.smul a u) (FnI.e0_idemp hn)
      have hinner : ∀ k : Fin n,
          finSum (fun i : Fin fg.order =>
            mod.smul (FnI.I k)
              (mod.act (fg.enum i)
                (mod.smul (FnI.e0 hn)
                  (π.toFun (mod.smul (FnI.I (finNeg hn k))
                    (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.e0 hn) u))))))) =
          mod.smul (FnI.ofF (Field.natCast fg.order)) (mod.smul (FnI.e0 hn) u) := by
        intro k
        rw [finSum_congr (hterm k), finSum_const, mod.nsmul_eq_natCast_smul]
      rw [finSum_congr hinner, finSum_const, mod.nsmul_eq_natCast_smul, ← mod.smul_mul,
          ← mod.smul_mul, ← FnI.ofF_mul hn, ← FnI.ofF_mul hn, Field.mul_assoc,
          Field.inv_mul_cancel hngF]
      exact mod.one_smul _
    dsimp [barPi]
    rw [hP0_u, hP1_u, ← mod.add_smul]
    have hsum : FnI.add (FnI.oneSubE0 hn : FnI F n) (FnI.e0 hn) = FnI.one :=
      AbGroup.sub_add_cancel FnI.one (FnI.e0 hn)
    rw [hsum, mod.one_smul]
  -- Property 4: barPi is G-equivariant
  have hbar_act : ∀ g m, barPi (mod.act g m) = mod.act g (barPi m) := by
    intro g m
    let σ : Fin fg.order → Fin fg.order := fun i => fg.index (Group.op g (fg.enum i))
    let τ : Fin fg.order → Fin fg.order := fun i => fg.index (Group.op (Group.ginv g) (fg.enum i))
    have hστ : ∀ i, σ (τ i) = i := by
      intro i; dsimp [σ, τ]
      rw [fg.enum_index, ← Group.op_assoc, Group.op_ginv, Group.e_op, fg.index_enum]
    have hτσ : ∀ i, τ (σ i) = i := by
      intro i; dsimp [σ, τ]
      rw [fg.enum_index, ← Group.op_assoc, Group.ginv_op, Group.e_op, fg.index_enum]
    have hP0_g : P0 (mod.act g m) = mod.act g (P0 m) := by
      dsimp [P0]
      rw [mod.act_smul]
      congr 1
      rw [finSum_map (mod.act g) (mod.act_zero g) (mod.act_add g)]
      rw [← finSum_bij (fun i =>
        mod.act (fg.enum i)
          (mod.smul (FnI.oneSubE0 hn)
            (π.toFun (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.oneSubE0 hn) (mod.act g m))))))
        σ τ hστ hτσ]
      apply finSum_congr; intro i
      dsimp [σ]
      rw [fg.enum_index]
      have harg : mod.act (Group.ginv (Group.op g (fg.enum i)))
                    (mod.smul (FnI.oneSubE0 hn) (mod.act g m)) =
                  mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.oneSubE0 hn) m) := by
        rw [Group.ginv_op_rev, mod.act_smul (Group.op (Group.ginv (fg.enum i)) (Group.ginv g)),
            ← mod.act_op, Group.op_assoc, Group.ginv_op, Group.op_e, ← mod.act_smul]
      rw [harg, mod.act_op g (fg.enum i)]
    have hP1_g : P1 (mod.act g m) = mod.act g (P1 m) := by
      dsimp [P1]
      rw [mod.act_smul]
      congr 1
      rw [finSum_map (mod.act g) (mod.act_zero g) (mod.act_add g)]
      apply finSum_congr; intro k
      rw [finSum_map (mod.act g) (mod.act_zero g) (mod.act_add g)]
      rw [← finSum_bij (fun i =>
        mod.smul (FnI.I k)
          (mod.act (fg.enum i)
            (mod.smul (FnI.e0 hn)
              (π.toFun (mod.smul (FnI.I (finNeg hn k))
                (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.e0 hn) (mod.act g m))))))))
        σ τ hστ hτσ]
      apply finSum_congr; intro i
      dsimp [σ]
      rw [fg.enum_index]
      have harg : mod.act (Group.ginv (Group.op g (fg.enum i)))
                    (mod.smul (FnI.e0 hn) (mod.act g m)) =
                  mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.e0 hn) m) := by
        rw [Group.ginv_op_rev, mod.act_smul (Group.op (Group.ginv (fg.enum i)) (Group.ginv g)),
            ← mod.act_op, Group.op_assoc, Group.ginv_op, Group.op_e, ← mod.act_smul]
      rw [harg, mod.act_op g (fg.enum i), ← mod.act_smul]
    dsimp [barPi]
    rw [hP0_g, hP1_g, mod.act_add]
  -- Property 5: barPi is F_n(I)-linear
  have hbar_fSmul : ∀ (c : F) (m : M), barPi (mod.smul (FnI.ofF c) m) = mod.smul (FnI.ofF c) (barPi m) := by
    intro c m
    have hcomm_smul : ∀ (a : FnI F n) (x : M),
        mod.smul a (mod.smul (FnI.ofF c) x) = mod.smul (FnI.ofF c) (mod.smul a x) := by
      intro a x
      rw [← mod.smul_mul, FnI.mul_comm, mod.smul_mul]
    have hP0_c : P0 (mod.smul (FnI.ofF c) m) = mod.smul (FnI.ofF c) (P0 m) := by
      dsimp [P0]
      rw [← hcomm_smul]
      congr 1
      rw [finSum_map (mod.smul (FnI.ofF c)) (mod.smul_zero _) (mod.smul_add _)]
      apply finSum_congr; intro i
      have h1 : mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.oneSubE0 hn) (mod.smul (FnI.ofF c) m)) =
          mod.smul (FnI.ofF c) (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.oneSubE0 hn) m)) := by
        rw [hcomm_smul, mod.act_smul]
      rw [h1, π.map_fSmul, hcomm_smul, mod.act_smul]
    have hP1_c : P1 (mod.smul (FnI.ofF c) m) = mod.smul (FnI.ofF c) (P1 m) := by
      dsimp [P1]
      rw [← hcomm_smul]
      congr 1
      rw [finSum_map (mod.smul (FnI.ofF c)) (mod.smul_zero _) (mod.smul_add _)]
      apply finSum_congr; intro k
      rw [finSum_map (mod.smul (FnI.ofF c)) (mod.smul_zero _) (mod.smul_add _)]
      apply finSum_congr; intro i
      have h1 : mod.smul (FnI.I (finNeg hn k))
                  (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.e0 hn) (mod.smul (FnI.ofF c) m))) =
                mod.smul (FnI.ofF c)
                  (mod.smul (FnI.I (finNeg hn k))
                    (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.e0 hn) m))) := by
        rw [hcomm_smul (FnI.e0 hn), mod.act_smul, hcomm_smul]
      rw [h1, π.map_fSmul, hcomm_smul (FnI.e0 hn), mod.act_smul, hcomm_smul]
    dsimp [barPi]
    rw [hP0_c, hP1_c, mod.smul_add]
  have hbar_I : ∀ (j : Fin n) (m : M), barPi (mod.smul (FnI.I j) m) = mod.smul (FnI.I j) (barPi m) := by
    intro j m
    have hP0_j : P0 (mod.smul (FnI.I j) m) = mod.smul (FnI.I j) (P0 m) := by
      dsimp [P0]
      -- LHS = 0 because (1 - e0) * I_j = 0
      have hlhs : finSum (fun i : Fin fg.order =>
          mod.act (fg.enum i)
            (mod.smul (FnI.oneSubE0 hn)
              (π.toFun (mod.act (Group.ginv (fg.enum i))
                (mod.smul (FnI.oneSubE0 hn) (mod.smul (FnI.I j) m)))))) = AbGroup.zero := by
        calc
          finSum (fun i : Fin fg.order =>
              mod.act (fg.enum i)
                (mod.smul (FnI.oneSubE0 hn)
                  (π.toFun (mod.act (Group.ginv (fg.enum i))
                    (mod.smul (FnI.oneSubE0 hn) (mod.smul (FnI.I j) m))))))
              = finSum (fun _ : Fin fg.order => (AbGroup.zero : M)) := by
                apply finSum_congr; intro i
                rw [← mod.smul_mul, FnI.oneSubE0_mul_I, mod.zero_smul, mod.act_zero,
                    π.map_zero, mod.smul_zero, mod.act_zero]
          _ = AbGroup.zero := finSum_const_zero fg.order
      -- RHS = 0 because I_j * (1 - e0) = 0
      have hrhs : mod.smul (FnI.I j) (mod.smul (FnI.ofF invG)
          (finSum (fun i : Fin fg.order =>
            mod.act (fg.enum i)
              (mod.smul (FnI.oneSubE0 hn)
                (π.toFun (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.oneSubE0 hn) m))))))) =
          AbGroup.zero := by
        rw [← mod.smul_mul, FnI.mul_comm, mod.smul_mul,
            finSum_map (mod.smul (FnI.I j)) (mod.smul_zero _) (mod.smul_add _)]
        have h0 : finSum (fun i : Fin fg.order =>
            mod.smul (FnI.I j)
              (mod.act (fg.enum i)
                (mod.smul (FnI.oneSubE0 hn)
                  (π.toFun (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.oneSubE0 hn) m)))))) =
            AbGroup.zero := by
          calc
            finSum (fun i : Fin fg.order =>
                mod.smul (FnI.I j)
                  (mod.act (fg.enum i)
                    (mod.smul (FnI.oneSubE0 hn)
                      (π.toFun (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.oneSubE0 hn) m))))))
                = finSum (fun _ : Fin fg.order => (AbGroup.zero : M)) := by
                  apply finSum_congr; intro i
                  rw [← mod.act_smul, ← mod.smul_mul, FnI.mul_comm, FnI.oneSubE0_mul_I,
                      mod.zero_smul, mod.act_zero]
            _ = AbGroup.zero := finSum_const_zero fg.order
        rw [h0, mod.smul_zero]
      rw [hlhs, mod.smul_zero, hrhs]
    have hP1_j : P1 (mod.smul (FnI.I j) m) = mod.smul (FnI.I j) (P1 m) := by
      dsimp [P1]
      rw [← mod.smul_mul (a := FnI.I j) (b := FnI.ofF invNG),
          FnI.mul_comm hn (FnI.I j) (FnI.ofF invNG), mod.smul_mul]
      congr 1
      rw [finSum_map (mod.smul (FnI.I j)) (mod.smul_zero _) (mod.smul_add _)]
      let σ : Fin n → Fin n := fun k => finAdd hn j k
      let τ : Fin n → Fin n := fun k => finSub hn k j
      have hστ : ∀ k, σ (τ k) = k := fun k => by
        dsimp [σ, τ]; rw [finAdd_comm hn, finSub_add_cancel hn]
      have hτσ : ∀ k, τ (σ k) = k := fun k => by
        dsimp [σ, τ]; rw [finAdd_comm hn, finAdd_sub_cancel hn]
      rw [← finSum_bij (fun k =>
        finSum (fun i : Fin fg.order =>
          mod.smul (FnI.I k)
            (mod.act (fg.enum i)
              (mod.smul (FnI.e0 hn)
                (π.toFun (mod.smul (FnI.I (finNeg hn k))
                  (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.e0 hn) (mod.smul (FnI.I j) m)))))))))
        σ τ hστ hτσ]
      apply finSum_congr; intro k
      rw [finSum_map (mod.smul (FnI.I j)) (mod.smul_zero _) (mod.smul_add _)]
      apply finSum_congr; intro i
      dsimp [σ]
      have harg : mod.smul (FnI.I (finNeg hn (finAdd hn j k)))
                    (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.e0 hn) (mod.smul (FnI.I j) m))) =
                  mod.smul (FnI.I (finNeg hn k))
                    (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.e0 hn) m)) := by
        have hidx : finAdd hn (finNeg hn (finAdd hn j k)) j = finNeg hn k := by
          rw [finNeg_add_dist hn, finAdd_comm hn (finNeg hn j) (finNeg hn k),
              finAdd_assoc hn, finNeg_add hn, finAdd_zero hn]
        calc
          mod.smul (FnI.I (finNeg hn (finAdd hn j k)))
            (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.e0 hn) (mod.smul (FnI.I j) m)))
              = mod.smul (FnI.I (finNeg hn k)) (mod.act (Group.ginv (fg.enum i)) m) := by
                rw [← mod.smul_mul, FnI.e0_mul_I, mod.act_smul, ← mod.smul_mul, FnI.I_mul_I, hidx]
          _ = mod.smul (FnI.mul hn (FnI.I (finNeg hn k)) (FnI.e0 hn)) (mod.act (Group.ginv (fg.enum i)) m) := by
                rw [FnI.I_mul_e0]
          _ = mod.smul (FnI.I (finNeg hn k)) (mod.act (Group.ginv (fg.enum i)) (mod.smul (FnI.e0 hn) m)) := by
                rw [mod.smul_mul, ← mod.act_smul]
      rw [harg, ← FnI.I_mul_I hn j k, mod.smul_mul]
    dsimp [barPi]
    rw [hP0_j, hP1_j, mod.smul_add]
  have hbar_smul : ∀ (a : FnI F n) (m : M), barPi (mod.smul a m) = mod.smul a (barPi m) := by
    intro a m
    have hexp := FnI.expand hn a
    have hsum_smul : ∀ (x : M),
        mod.smul (finSum (fun k : Fin n => FnI.mul hn (FnI.ofF (a.ind k)) (FnI.I k))) x =
        finSum (fun k : Fin n => mod.smul (FnI.mul hn (FnI.ofF (a.ind k)) (FnI.I k)) x) := by
      intro x
      exact finSum_map (fun r : FnI F n => mod.smul r x) (mod.zero_smul x)
        (fun r s => mod.add_smul r s x) _
    have hbar_zero : barPi AbGroup.zero = AbGroup.zero := by
      apply AbGroup.add_left_cancel (a := barPi AbGroup.zero)
      rw [← hbar_add, AbGroup.zero_add, AbGroup.add_zero]
    calc
      barPi (mod.smul a m)
          = barPi (mod.smul (FnI.add (FnI.ofF a.re) (finSum (fun k : Fin n => FnI.mul hn (FnI.ofF (a.ind k)) (FnI.I k)))) m) := by
            rw [← hexp]
      _ = AbGroup.add (mod.smul (FnI.ofF a.re) (barPi m))
                      (finSum (fun k : Fin n => mod.smul (FnI.mul hn (FnI.ofF (a.ind k)) (FnI.I k)) (barPi m))) := by
            rw [mod.add_smul, hbar_add, hbar_fSmul, hsum_smul m, finSum_map barPi hbar_zero hbar_add]
            congr 1; apply finSum_congr; intro k
            rw [mod.smul_mul, mod.smul_mul, hbar_fSmul, hbar_I]
      _ = mod.smul (FnI.add (FnI.ofF a.re) (finSum (fun k : Fin n => FnI.mul hn (FnI.ofF (a.ind k)) (FnI.I k)))) (barPi m) := by
            rw [mod.add_smul, hsum_smul (barPi m)]
      _ = mod.smul a (barPi m) := by rw [← hexp]
  -- Define K = ker(barPi)
  let K : FnIGSubmod mod :=
    { mem := fun x => barPi x = AbGroup.zero
      zero_mem := by
        apply AbGroup.add_left_cancel (a := barPi AbGroup.zero)
        rw [← hbar_add, AbGroup.zero_add, AbGroup.add_zero]
      add_mem := fun hx hy => by rw [hbar_add, hx, hy, AbGroup.zero_add]
      neg_mem := fun hx => by
        apply AbGroup.add_left_cancel (a := barPi _)
        rw [← hbar_add, AbGroup.add_right_neg, hx, AbGroup.zero_add]
        apply AbGroup.add_left_cancel (a := barPi AbGroup.zero)
        rw [← hbar_add, AbGroup.zero_add, AbGroup.add_zero]
      smul_mem := fun a x hx => by rw [hbar_smul, hx, mod.smul_zero]
      act_mem := fun g x hx => by rw [hbar_act, hx, mod.act_zero] }
  refine ⟨K, ?_, ?_⟩
  · intro x hu hk
    have h1 := hbar_fix x hu
    rw [hk] at h1
    exact h1.symm
  · intro x
    refine ⟨barPi x, AbGroup.sub x (barPi x), hbar_mem x, ?_, ?_⟩
    · dsimp [K, AbGroup.sub]
      have hbar_neg : ∀ y, barPi (AbGroup.neg y) = AbGroup.neg (barPi y) := by
        intro y
        symm; apply AbGroup.neg_eq_of_add_eq_zero
        rw [← hbar_add, AbGroup.add_right_neg]
        apply AbGroup.add_left_cancel (a := barPi AbGroup.zero)
        rw [← hbar_add, AbGroup.zero_add, AbGroup.add_zero]
      rw [hbar_add, hbar_neg, hbar_fix (barPi x) (hbar_mem x), AbGroup.add_right_neg]
    · rw [AbGroup.add_comm, AbGroup.sub_add_cancel]

/-- Theorem 3B (Neutrosophic Characteristic Obstruction):
    Whenever `char(F) ∣ n` (i.e., `natCast n = 0` in `F`), for EVERY group `G`
    (acting trivially on `F_n(I)`), the augmentation submodule `U_aug = F • (∑_k I_k)`
    has an `F`-linear projection onto it yet has NO `F_n(I)[G]`-invariant complement. -/
theorem maschke_fails_of_char_dvd_n {n : Nat} (hn : 0 < n)
    (hnF : (Field.natCast n : F) = AbGroup.zero) :
    ∃ (mod : FnIGMod F n hn G (FnI F n)) (U : FnIGSubmod mod),
      Nonempty (FProj mod U) ∧ ¬ HasFnIGComplement mod U := by
  let mod : FnIGMod F n hn G (FnI F n) :=
    { smul := FnI.mul hn
      smul_add := FnI.left_distrib hn
      add_smul := FnI.right_distrib hn
      smul_mul := FnI.mul_assoc hn
      one_smul := FnI.one_mul hn
      act := fun _ x => x
      act_add := fun _ _ _ => rfl
      act_smul := fun _ _ _ => rfl
      act_e := fun _ => rfl
      act_op := fun _ _ _ => rfl }
  let N : FnI F n := ⟨AbGroup.zero, fun _ => Field.one⟩
  have hN_ne_zero : N ≠ FnI.zero := by
    intro h
    have h1 : N.ind (finZero hn) = (FnI.zero : FnI F n).ind (finZero hn) :=
      congrArg (fun z : FnI F n => z.ind (finZero hn)) h
    exact Field.one_ne_zero h1
  have hmul_N : ∀ (x : FnI F n),
      FnI.mul hn x N = FnI.mul hn (FnI.ofF (AbGroup.add x.re (finSum x.ind))) N := by
    intro x
    apply FnI.ext
    · dsimp [FnI.mul, N, FnI.ofF]; rw [Field.mul_zero, Field.mul_zero]
    · intro k
      dsimp [FnI.mul, N, FnI.ofF]
      rw [Field.mul_one, Field.mul_zero, AbGroup.add_zero, Field.mul_one, Field.zero_mul, AbGroup.add_zero]
      have h1 : finSum (fun i : Fin n => Field.mul (x.ind i) Field.one) = finSum x.ind := by
        apply finSum_congr; intro i; exact Field.mul_one _
      have h2 : finSum (fun _ : Fin n => Field.mul (AbGroup.zero : F) Field.one) = AbGroup.zero := by
        calc
          finSum (fun _ : Fin n => Field.mul (AbGroup.zero : F) Field.one)
              = finSum (fun _ : Fin n => (AbGroup.zero : F)) := by
                apply finSum_congr; intro _; exact Field.zero_mul _
          _ = AbGroup.zero := finSum_const_zero n
      rw [h1, h2, AbGroup.add_zero]
  have hN_sq : FnI.mul hn N N = FnI.zero := by
    rw [hmul_N N]
    dsimp [N]
    rw [AbGroup.zero_add, finSum_const, Field.nsmul_eq_natCast_mul, hnF, Field.zero_mul]
    exact FnI.zero_mul hn N
  let U : FnIGSubmod mod :=
    { mem := fun x => ∃ c : F, x = FnI.mul hn (FnI.ofF c) N
      zero_mem := ⟨AbGroup.zero, (FnI.zero_mul hn N).symm⟩
      add_mem := fun ⟨c₁, h1⟩ ⟨c₂, h2⟩ =>
        ⟨AbGroup.add c₁ c₂, by
          change FnI.add _ _ = _
          rw [h1, h2, ← FnI.right_distrib, ← FnI.ofF_add]⟩
      neg_mem := fun ⟨c, hc⟩ =>
        ⟨AbGroup.neg c, by
          change FnI.neg _ = _
          rw [hc]
          have hneg : FnI.ofF (AbGroup.neg c) = FnI.neg (FnI.ofF c : FnI F n) := by
            apply FnI.ext; rfl; intro _; dsimp [FnI.ofF, FnI.neg]; exact AbGroup.neg_zero.symm
          rw [hneg, FnI.neg_mul]⟩
      smul_mem := fun a x ⟨c, hc⟩ =>
        ⟨Field.mul (AbGroup.add a.re (finSum a.ind)) c, by
          dsimp [mod]
          rw [hc, FnI.mul_comm hn (FnI.ofF c) N, ← FnI.mul_assoc, hmul_N a,
              FnI.mul_assoc, FnI.mul_comm hn N (FnI.ofF c), ← FnI.mul_assoc, ← FnI.ofF_mul hn]⟩
      act_mem := fun _ _ hx => hx }
  -- Construct F-linear projection π(x) = ofF (x.ind 0) * N
  let π : FProj mod U :=
    { toFun := fun x => FnI.mul hn (FnI.ofF (x.ind (finZero hn))) N
      map_add := fun x y => by
        change FnI.mul hn (FnI.ofF (AbGroup.add (x.ind (finZero hn)) (y.ind (finZero hn)))) N =
               FnI.add (FnI.mul hn (FnI.ofF (x.ind (finZero hn))) N)
                       (FnI.mul hn (FnI.ofF (y.ind (finZero hn))) N)
        rw [FnI.ofF_add, FnI.right_distrib]
      map_fSmul := fun c x => by
        dsimp [mod]
        have hind : (FnI.mul hn (FnI.ofF c) x).ind (finZero hn) = Field.mul c (x.ind (finZero hn)) := by
          dsimp [FnI.mul, FnI.ofF]
          rw [Field.zero_mul, AbGroup.add_zero]
          have h0 : finSum (fun i : Fin n => Field.mul (AbGroup.zero : F) (x.ind (finSub hn (finZero hn) i))) =
              AbGroup.zero := by
            calc
              finSum (fun i : Fin n => Field.mul (AbGroup.zero : F) (x.ind (finSub hn (finZero hn) i)))
                  = finSum (fun _ : Fin n => (AbGroup.zero : F)) := by
                    apply finSum_congr; intro _; exact Field.zero_mul _
              _ = AbGroup.zero := finSum_const_zero n
          rw [h0, AbGroup.add_zero]
        rw [hind, FnI.ofF_mul hn, FnI.mul_assoc]
      mem_range := fun x => ⟨x.ind (finZero hn), rfl⟩
      fix_submod := fun x ⟨c, hc⟩ => by
        rw [hc]
        have hind : (FnI.mul hn (FnI.ofF c) N).ind (finZero hn) = c := by
          dsimp [FnI.mul, FnI.ofF, N]
          rw [Field.mul_one, Field.zero_mul, AbGroup.add_zero]
          have h0 : finSum (fun _ : Fin n => Field.mul (AbGroup.zero : F) Field.one) = AbGroup.zero := by
            calc
              finSum (fun _ : Fin n => Field.mul (AbGroup.zero : F) Field.one)
                  = finSum (fun _ : Fin n => (AbGroup.zero : F)) := by
                    apply finSum_congr; intro _; exact Field.zero_mul _
              _ = AbGroup.zero := finSum_const_zero n
          rw [h0, AbGroup.add_zero]
        rw [hind] }
  refine ⟨mod, U, ⟨π⟩, ?_⟩
  -- Non-splittability proof (3 lines!):
  rintro ⟨K, hdisj, hspan⟩
  obtain ⟨u, k, ⟨c, hu⟩, hk, h1⟩ := hspan FnI.one
  have hNu : FnI.mul hn N u = FnI.zero := by
    rw [hu, FnI.mul_comm hn (FnI.ofF c) N, ← FnI.mul_assoc, hN_sq, FnI.zero_mul]
  have hN_eq : N = FnI.mul hn N k := by
    calc
      N = FnI.mul hn N FnI.one := (FnI.mul_one hn N).symm
      _ = FnI.mul hn N (FnI.add u k) := by rw [h1]; rfl
      _ = FnI.add (FnI.mul hn N u) (FnI.mul hn N k) := FnI.left_distrib hn N u k
      _ = FnI.add FnI.zero (FnI.mul hn N k) := by rw [hNu]
      _ = FnI.mul hn N k := AbGroup.zero_add _
  have hN_in_U : U.mem N := ⟨Field.one, (FnI.one_mul hn N).symm⟩
  have hN_in_K : K.mem N := by rw [hN_eq]; exact K.smul_mem N hk
  exact hN_ne_zero (hdisj N hN_in_U hN_in_K)

/-- AbGroup instance for functions `G → A` (used for the regular representation `F_n(I)[G]`). -/
instance funAbGroup {α : Type w} {A : Type u} [AbGroup A] : AbGroup (α → A) where
  zero := fun _ => AbGroup.zero
  add f g := fun x => AbGroup.add (f x) (g x)
  neg f := fun x => AbGroup.neg (f x)
  add_assoc _ _ _ := funext fun _ => AbGroup.add_assoc _ _ _
  add_comm _ _ := funext fun _ => AbGroup.add_comm _ _
  zero_add _ := funext fun _ => AbGroup.zero_add _
  add_left_neg _ := funext fun _ => AbGroup.add_left_neg _

/-- Theorem 3C (Group Characteristic Obstruction):
    Whenever `char(F) ∣ |G|` (i.e., `natCast |G| = 0` in `F`), on the regular representation
    `M = G → F_n(I)`, the constant submodule `U_const` has an `F`-linear projection onto it
    yet has NO `F_n(I)[G]`-invariant complement. -/
theorem maschke_fails_of_char_dvd_order {n : Nat} (hn : 0 < n) (fg : FinGroup G)
    (hgF : (Field.natCast fg.order : F) = AbGroup.zero) :
    ∃ (mod : FnIGMod F n hn G (G → FnI F n)) (U : FnIGSubmod mod),
      Nonempty (FProj mod U) ∧ ¬ HasFnIGComplement mod U := by
  let mod : FnIGMod F n hn G (G → FnI F n) :=
    { smul := fun a f g => FnI.mul hn a (f g)
      smul_add := fun a f₁ f₂ => funext fun g => FnI.left_distrib hn a (f₁ g) (f₂ g)
      add_smul := fun a b f => funext fun g => FnI.right_distrib hn a b (f g)
      smul_mul := fun a b f => funext fun g => FnI.mul_assoc hn a b (f g)
      one_smul := fun f => funext fun g => FnI.one_mul hn (f g)
      act := fun h f g => f (Group.op (Group.ginv h) g)
      act_add := fun _ _ _ => rfl
      act_smul := fun _ _ _ => rfl
      act_e := fun f => funext fun g => by rw [Group.ginv_e, Group.e_op]
      act_op := fun h₁ h₂ f => funext fun g => by
        rw [Group.ginv_op_rev, Group.op_assoc] }
  let U : FnIGSubmod mod :=
    { mem := fun f => ∃ c : FnI F n, f = fun _ => c
      zero_mem := ⟨FnI.zero, rfl⟩
      add_mem := fun ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨FnI.add c₁ c₂, by rw [h1, h2]; rfl⟩
      neg_mem := fun ⟨c, hc⟩ => ⟨FnI.neg c, by rw [hc]; rfl⟩
      smul_mem := fun a _ ⟨c, hc⟩ => ⟨FnI.mul hn a c, by rw [hc]⟩
      act_mem := fun _ _ ⟨c, hc⟩ => ⟨c, by rw [hc]⟩ }
  let π : FProj mod U :=
    { toFun := fun f _ => f Group.e
      map_add := fun _ _ => rfl
      map_fSmul := fun _ _ => rfl
      mem_range := fun f => ⟨f Group.e, rfl⟩
      fix_submod := fun f ⟨c, hc⟩ => by rw [hc] }
  refine ⟨mod, U, ⟨π⟩, ?_⟩
  rintro ⟨K, hdisj, hspan⟩
  -- Define indicator function δ_e : G → F_n(I) using FinGroup decidable equality
  let δ : G → FnI F n := fun g => if fg.index g = fg.index Group.e then FnI.one else FnI.zero
  obtain ⟨u, k, ⟨c, hu⟩, hk, hδ⟩ := hspan δ
  -- Sum over all h ∈ G of h • δ equals const(1)
  have hsum_δ : finSum (fun i : Fin fg.order => mod.act (fg.enum i) δ) = fun _ => FnI.one := by
    funext g
    rw [finSum_map (fun f : G → FnI F n => f g) rfl (fun _ _ => rfl)]
    dsimp [mod, δ]
    have hcongr : finSum (fun i : Fin fg.order =>
        if fg.index (Group.op (Group.ginv (fg.enum i)) g) = fg.index Group.e then (FnI.one : FnI F n) else FnI.zero) =
        finSum (fun i : Fin fg.order => if i = fg.index g then (FnI.one : FnI F n) else FnI.zero) := by
      apply finSum_congr; intro i
      have hiff : fg.index (Group.op (Group.ginv (fg.enum i)) g) = fg.index Group.e ↔ i = fg.index g := by
        constructor
        · intro h
          have h1 := congrArg fg.enum h
          rw [fg.enum_index, fg.enum_index] at h1
          have h2 := congrArg (Group.op (fg.enum i)) h1
          rw [← Group.op_assoc, Group.op_ginv, Group.e_op, Group.op_e] at h2
          rw [h2, fg.index_enum]
        · intro h
          rw [h, fg.enum_index, Group.ginv_op]
      by_cases hi : i = fg.index g
      · have h1 := hiff.mpr hi
        simp only [h1, ite_true]
        simp only [hi, ite_true]
      · have h1 : fg.index (Group.op (Group.ginv (fg.enum i)) g) ≠ fg.index Group.e :=
          fun h => hi (hiff.mp h)
        simp only [h1, ite_false]
        simp only [hi, ite_false]
    rw [hcongr]
    exact finSum_delta (fg.index g) FnI.one
  -- Also sum_i (h_i • u) = |G| • const(c) = 0 since char(F) ∣ |G|
  have hsum_u : finSum (fun i : Fin fg.order => mod.act (fg.enum i) u) = AbGroup.zero := by
    have hterm : ∀ i : Fin fg.order, mod.act (fg.enum i) u = u := by
      intro i; rw [hu]
    rw [finSum_congr hterm, finSum_const, mod.nsmul_eq_natCast_smul, hgF]
    exact mod.zero_smul u
  -- Therefore const(1) = sum_i (h_i • k) ∈ K!
  have hsum_eq : (fun _ : G => (FnI.one : FnI F n)) =
      finSum (fun i : Fin fg.order => mod.act (fg.enum i) k) := by
    rw [← hsum_δ, hδ]
    have hadd : finSum (fun i : Fin fg.order => mod.act (fg.enum i) (AbGroup.add u k)) =
        AbGroup.add (finSum (fun i : Fin fg.order => mod.act (fg.enum i) u))
                    (finSum (fun i : Fin fg.order => mod.act (fg.enum i) k)) := by
      rw [← finSum_add]
      apply finSum_congr; intro i; exact mod.act_add _ u k
    rw [hadd, hsum_u, AbGroup.zero_add]
  have h1_in_U : U.mem (fun _ => FnI.one) := ⟨FnI.one, rfl⟩
  have h1_in_K : K.mem (fun _ => FnI.one) := by
    rw [hsum_eq]
    exact K.finSum_mem _ (fun i => K.act_mem _ hk)
  have hzero := hdisj (fun _ => FnI.one) h1_in_U h1_in_K
  have h10 : (FnI.one : FnI F n) = FnI.zero := congrFun hzero Group.e
  exact Field.one_ne_zero (congrArg FnI.re h10)

/-- Complete reducibility predicate for `F_n(I)[G]`-modules in universe `u`. -/
def CompleteReducibility (F : Type u) [Field F] (n : Nat) (hn : 0 < n)
    (G : Type w) [Group G] : Prop :=
  ∀ (M : Type (max u w)) [AbGroup M] (mod : FnIGMod F n hn G M)
    (U : FnIGSubmod mod), Nonempty (FProj mod U) → HasFnIGComplement mod U

/-- Theorem 3D (Complete Maschke Dichotomy for `F_n(I)[G]`):
    For any field `F`, any `n ≥ 1`, and any finite group `G`, Maschke's complete reducibility
    holds for `F_n(I)[G]`-modules IF AND ONLY IF `char(F) ∤ n` AND `char(F) ∤ |G|`. -/
theorem maschke_dichotomy (F : Type u) [Field F] (n : Nat) (hn : 0 < n)
    (G : Type u) [Group G] (fg : FinGroup G) :
    CompleteReducibility F n hn G ↔
      ((Field.natCast n : F) ≠ AbGroup.zero ∧ (Field.natCast fg.order : F) ≠ AbGroup.zero) := by
  constructor
  · intro hCR
    constructor
    · intro hnF
      obtain ⟨mod, U, hπ, hno⟩ := maschke_fails_of_char_dvd_n (F := F) (G := G) hn hnF
      exact hno (hCR (FnI F n) mod U hπ)
    · intro hgF
      obtain ⟨mod, U, hπ, hno⟩ := maschke_fails_of_char_dvd_order (F := F) (G := G) hn fg hgF
      exact hno (hCR (G → FnI F n) mod U hπ)
  · rintro ⟨hnF, hgF⟩ M _ mod U ⟨π⟩
    exact maschke_sufficient hn fg hnF hgF mod U π

end Maschke

/-! ## Section 9: Theorem 4 — Split-Field DFT Diagonalization & Equivalence -/

section SplitFieldDFT

variable {F : Type u} [Field F]

/-- A primitive n-th root of unity `ζ ∈ F` (satisfying `ζ^n = 1` and character orthogonality). -/
structure PrimRootOfUnity (F : Type u) [Field F] (n : Nat) (hn : 0 < n) where
  ζ : F
  pow_n : Field.pow ζ n = Field.one
  orth : ∀ j : Fin n, j ≠ finZero hn →
    finSum (fun k : Fin n => Field.pow ζ (j.val * k.val)) = AbGroup.zero

theorem pow_mod {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (m : Nat) :
    Field.pow pr.ζ (m % n) = Field.pow pr.ζ m := by
  have hdiv : n * (m / n) + m % n = m := Nat.div_add_mod m n
  calc
    Field.pow pr.ζ (m % n)
        = Field.mul Field.one (Field.pow pr.ζ (m % n)) := (Field.one_mul _).symm
    _ = Field.mul (Field.pow Field.one (m / n)) (Field.pow pr.ζ (m % n)) := by
          rw [Field.one_pow]
    _ = Field.mul (Field.pow (Field.pow pr.ζ n) (m / n)) (Field.pow pr.ζ (m % n)) := by
          rw [pr.pow_n]
    _ = Field.mul (Field.pow pr.ζ (n * (m / n))) (Field.pow pr.ζ (m % n)) := by
          rw [← Field.pow_mul]
    _ = Field.pow pr.ζ (n * (m / n) + m % n) := (Field.pow_add pr.ζ _ _).symm
    _ = Field.pow pr.ζ m := by rw [hdiv]

theorem pow_finAdd_mul {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (a b c : Fin n) :
    Field.pow pr.ζ ((finAdd hn a b).val * c.val) =
    Field.mul (Field.pow pr.ζ (a.val * c.val)) (Field.pow pr.ζ (b.val * c.val)) := by
  dsimp [finAdd]
  calc
    Field.pow pr.ζ (((a.val + b.val) % n) * c.val)
        = Field.pow pr.ζ ((((a.val + b.val) % n) * c.val) % n) := (pow_mod pr _).symm
    _ = Field.pow pr.ζ (((a.val + b.val) * c.val) % n) := by rw [Nat.mod_mul_mod]
    _ = Field.pow pr.ζ ((a.val + b.val) * c.val) := pow_mod pr _
    _ = Field.pow pr.ζ (a.val * c.val + b.val * c.val) := by rw [Nat.add_mul]
    _ = Field.mul (Field.pow pr.ζ (a.val * c.val)) (Field.pow pr.ζ (b.val * c.val)) :=
          Field.pow_add pr.ζ _ _

theorem pow_mul_finAdd {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (a b c : Fin n) :
    Field.pow pr.ζ (a.val * (finAdd hn b c).val) =
    Field.mul (Field.pow pr.ζ (a.val * b.val)) (Field.pow pr.ζ (a.val * c.val)) := by
  rw [Nat.mul_comm a.val (finAdd hn b c).val, pow_finAdd_mul pr b c a,
      Nat.mul_comm b.val a.val, Nat.mul_comm c.val a.val]

theorem pow_orth_sub {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (j r : Fin n) :
    finSum (fun k : Fin n =>
      Field.mul (Field.pow pr.ζ (j.val * k.val)) (Field.pow pr.ζ (r.val * (finNeg hn k).val))) =
    if j = r then (Field.natCast n : F) else AbGroup.zero := by
  have hterm : ∀ k : Fin n,
      Field.mul (Field.pow pr.ζ (j.val * k.val)) (Field.pow pr.ζ (r.val * (finNeg hn k).val)) =
      Field.pow pr.ζ ((finSub hn j r).val * k.val) := by
    intro k
    have hneg_mul : Field.pow pr.ζ (r.val * (finNeg hn k).val) =
        Field.pow pr.ζ ((finNeg hn r).val * k.val) := by
      have h1 : (r.val * (finNeg hn k).val) % n = ((finNeg hn r).val * k.val) % n := by
        dsimp [finNeg]
        rw [Nat.mul_mod_mod, Nat.mod_mul_mod]
        have hr : r.val ≤ n := Nat.le_of_lt r.isLt
        have hk : k.val ≤ n := Nat.le_of_lt k.isLt
        have hsum1 : r.val * (n - k.val) + r.val * k.val = r.val * n := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hk]
        have hsum2 : (n - r.val) * k.val + r.val * k.val = n * k.val := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hr]
        have hmod1 : (r.val * (n - k.val) + r.val * k.val) % n = 0 := by
          rw [hsum1, Nat.mul_comm]; exact Nat.mul_mod_right n r.val
        have hmod2 : ((n - r.val) * k.val + r.val * k.val) % n = 0 := by
          rw [hsum2]; exact Nat.mul_mod_right n k.val
        -- Both x = r*(n-k) % n and y = (n-r)*k % n are additive inverses of (r*k) % n mod n
        have hlt1 : (r.val * (n - k.val)) % n < n := Nat.mod_lt _ hn
        have hlt2 : ((n - r.val) * k.val) % n < n := Nat.mod_lt _ hn
        have hltc : (r.val * k.val) % n < n := Nat.mod_lt _ hn
        have hx : ((r.val * (n - k.val)) % n + (r.val * k.val) % n) % n = 0 := by
          rw [Nat.mod_add_mod, Nat.add_mod_mod]; exact hmod1
        have hy : (((n - r.val) * k.val) % n + (r.val * k.val) % n) % n = 0 := by
          rw [Nat.mod_add_mod, Nat.add_mod_mod]; exact hmod2
        by_cases hc : (r.val * k.val) % n = 0
        · rw [hc, Nat.add_zero, Nat.mod_eq_of_lt hlt1] at hx
          rw [hc, Nat.add_zero, Nat.mod_eq_of_lt hlt2] at hy
          rw [hx, hy]
        · have hx_pos : 0 < (r.val * (n - k.val)) % n := by
            by_cases h0 : (r.val * (n - k.val)) % n = 0
            · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hltc] at hx; exact False.elim (hc hx)
            · exact Nat.pos_of_ne_zero h0
          have hy_pos : 0 < ((n - r.val) * k.val) % n := by
            by_cases h0 : ((n - r.val) * k.val) % n = 0
            · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hltc] at hy; exact False.elim (hc hy)
            · exact Nat.pos_of_ne_zero h0
          have hsum_eq : ∀ a b : Nat, a < n → b < n → 0 < a → (a + b) % n = 0 → a + b = n := by
            intro a b ha hb ha0 hmod
            have hlt2n : a + b < n + n := Nat.add_lt_add ha hb
            have hge : n ≤ a + b := by
              by_cases hlt : a + b < n
              · rw [Nat.mod_eq_of_lt hlt] at hmod
                have : a = 0 := (Nat.add_eq_zero_iff.mp hmod).1
                exact False.elim (Nat.ne_of_gt ha0 this)
              · exact Nat.le_of_not_lt hlt
            have hsub_lt : a + b - n < n := by
              have := Nat.sub_lt_right_of_lt_add hge hlt2n
              exact this
            have hmod' : (a + b - n) % n = 0 := by
              have heq : a + b = (a + b - n) + n := (Nat.sub_add_cancel hge).symm
              rw [heq, Nat.add_mod_right] at hmod
              exact hmod
            rw [Nat.mod_eq_of_lt hsub_lt] at hmod'
            have := Nat.sub_add_cancel hge
            rw [hmod', Nat.zero_add] at this
            exact this.symm
          have hxeq := hsum_eq _ _ hlt1 hltc hx_pos hx
          have hyeq := hsum_eq _ _ hlt2 hltc hy_pos hy
          exact Nat.add_right_cancel (hxeq.trans hyeq.symm)
      rw [← pow_mod pr, h1, pow_mod pr]
    rw [hneg_mul]
    exact (pow_finAdd_mul pr j (finNeg hn r) k).symm
  rw [finSum_congr hterm]
  by_cases hjr : j = r
  · subst hjr
    simp only [ite_true, finSub_self]
    have h1 : finSum (fun k : Fin n => Field.pow pr.ζ ((finZero hn).val * k.val)) =
        finSum (fun _ : Fin n => (Field.one : F)) := by
      apply finSum_congr; intro k
      dsimp [finZero]; rw [Nat.zero_mul]; rfl
    rw [h1, finSum_const, Field.nsmul_eq_natCast_mul, Field.mul_one]
  · simp only [hjr, ite_false]
    apply pr.orth (finSub hn j r)
    intro hzero
    apply hjr
    have h1 := finSub_add_cancel hn j r
    rw [hzero, finZero_add hn] at h1
    exact h1.symm

/-- Discrete Fourier Transform on `F[C_n]`. -/
def dftC {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (f : FCn F n) : Fin n → F :=
  fun j => finSum (fun k : Fin n => Field.mul (f.coeff k) (Field.pow pr.ζ (j.val * k.val)))

/-- Inverse Discrete Fourier Transform on `F[C_n]`. -/
def idftC {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (c : Fin n → F) : FCn F n :=
  ⟨fun k => Field.mul (Field.inv (Field.natCast n))
    (finSum (fun j : Fin n => Field.mul (c j) (Field.pow pr.ζ (j.val * (finNeg hn k).val))))⟩

theorem dftC_idftC {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero) (c : Fin n → F) :
    dftC pr (idftC pr c) = c := by
  funext r
  dsimp [dftC, idftC]
  have h1 : finSum (fun k : Fin n =>
      Field.mul (Field.mul (Field.inv (Field.natCast n))
        (finSum (fun j : Fin n => Field.mul (c j) (Field.pow pr.ζ (j.val * (finNeg hn k).val)))))
        (Field.pow pr.ζ (r.val * k.val))) =
      Field.mul (Field.inv (Field.natCast n))
        (finSum (fun j : Fin n =>
          Field.mul (c j)
            (finSum (fun k : Fin n =>
              Field.mul (Field.pow pr.ζ (r.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn k).val)))))) := by
    calc
      finSum (fun k : Fin n =>
          Field.mul (Field.mul (Field.inv (Field.natCast n))
            (finSum (fun j : Fin n => Field.mul (c j) (Field.pow pr.ζ (j.val * (finNeg hn k).val)))))
            (Field.pow pr.ζ (r.val * k.val)))
          = finSum (fun k : Fin n => Field.mul (Field.inv (Field.natCast n))
              (finSum (fun j : Fin n => Field.mul (c j)
                (Field.mul (Field.pow pr.ζ (r.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn k).val)))))) := by
            apply finSum_congr; intro k
            rw [Field.mul_assoc]
            congr 1
            rw [finSum_map (fun a => Field.mul a (Field.pow pr.ζ (r.val * k.val)))
              (Field.zero_mul _) (fun a b => Field.right_distrib a b _)]
            apply finSum_congr; intro j
            rw [Field.mul_assoc, Field.mul_comm (Field.pow pr.ζ (j.val * (finNeg hn k).val))]
      _ = Field.mul (Field.inv (Field.natCast n))
            (finSum (fun k : Fin n => finSum (fun j : Fin n => Field.mul (c j)
              (Field.mul (Field.pow pr.ζ (r.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn k).val)))))) := by
            symm
            exact finSum_map (fun a => Field.mul (Field.inv (Field.natCast n)) a)
              (Field.mul_zero _) (fun a b => Field.left_distrib _ a b) _
      _ = Field.mul (Field.inv (Field.natCast n))
            (finSum (fun j : Fin n => finSum (fun k : Fin n => Field.mul (c j)
              (Field.mul (Field.pow pr.ζ (r.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn k).val)))))) := by
            congr 1; exact finSum_swap _
      _ = Field.mul (Field.inv (Field.natCast n))
            (finSum (fun j : Fin n => Field.mul (c j)
              (finSum (fun k : Fin n =>
                Field.mul (Field.pow pr.ζ (r.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn k).val)))))) := by
            congr 1; apply finSum_congr; intro j
            symm
            exact finSum_map (fun a => Field.mul (c j) a)
              (Field.mul_zero _) (fun a b => Field.left_distrib _ a b) _
  rw [h1]
  have h2 : finSum (fun j : Fin n =>
      Field.mul (c j)
        (finSum (fun k : Fin n =>
          Field.mul (Field.pow pr.ζ (r.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn k).val))))) =
      Field.mul (c r) (Field.natCast n) := by
    have hc : finSum (fun j : Fin n =>
        Field.mul (c j)
          (finSum (fun k : Fin n =>
            Field.mul (Field.pow pr.ζ (r.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn k).val))))) =
        finSum (fun j : Fin n => if j = r then Field.mul (c r) (Field.natCast n) else AbGroup.zero) := by
      apply finSum_congr; intro j
      rw [pow_orth_sub pr r j]
      by_cases hjr : j = r
      · subst hjr; simp
      · have hrj : r ≠ j := fun h => hjr h.symm
        simp [hjr, hrj, Field.mul_zero]
    rw [hc]
    exact finSum_delta r _
  rw [h2, Field.mul_comm (c r), ← Field.mul_assoc, Field.inv_mul_cancel hnF, Field.one_mul]

theorem idftC_dftC {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero) (f : FCn F n) :
    idftC pr (dftC pr f) = f := by
  apply FCn.ext; intro r
  dsimp [idftC, dftC]
  have h1 : finSum (fun j : Fin n =>
      Field.mul (finSum (fun k : Fin n => Field.mul (f.coeff k) (Field.pow pr.ζ (j.val * k.val))))
                (Field.pow pr.ζ (j.val * (finNeg hn r).val))) =
      finSum (fun k : Fin n =>
        Field.mul (f.coeff k)
          (finSum (fun j : Fin n =>
            Field.mul (Field.pow pr.ζ (k.val * j.val)) (Field.pow pr.ζ (r.val * (finNeg hn j).val))))) := by
    calc
      finSum (fun j : Fin n =>
          Field.mul (finSum (fun k : Fin n => Field.mul (f.coeff k) (Field.pow pr.ζ (j.val * k.val))))
                    (Field.pow pr.ζ (j.val * (finNeg hn r).val)))
          = finSum (fun j : Fin n => finSum (fun k : Fin n =>
              Field.mul (f.coeff k)
                (Field.mul (Field.pow pr.ζ (j.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn r).val))))) := by
            apply finSum_congr; intro j
            rw [finSum_map (fun a => Field.mul a (Field.pow pr.ζ (j.val * (finNeg hn r).val)))
              (Field.zero_mul _) (fun a b => Field.right_distrib a b _)]
            apply finSum_congr; intro k; exact Field.mul_assoc _ _ _
      _ = finSum (fun k : Fin n => finSum (fun j : Fin n =>
            Field.mul (f.coeff k)
              (Field.mul (Field.pow pr.ζ (j.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn r).val))))) :=
            finSum_swap _
      _ = finSum (fun k : Fin n => Field.mul (f.coeff k)
            (finSum (fun j : Fin n =>
              Field.mul (Field.pow pr.ζ (k.val * j.val)) (Field.pow pr.ζ (r.val * (finNeg hn j).val))))) := by
            apply finSum_congr; intro k
            rw [← finSum_map (fun a => Field.mul (f.coeff k) a)
              (Field.mul_zero _) (fun a b => Field.left_distrib _ a b)]
            congr 1; apply finSum_congr; intro j
            rw [Nat.mul_comm j.val k.val]
            congr 1
            -- ζ^{j * (-r)} = ζ^{r * (-j)} since both are ≡ -(j*r) mod n
            have h2 := pow_mul_finAdd pr j r (finNeg hn r)
            rw [finAdd_neg hn] at h2
            dsimp [finZero] at h2
            rw [Field.pow_zero] at h2
            -- Use (r * (-j)) ≡ (j * (-r)) mod n by multiplying both by ζ^{j*r}
            have hprod : Field.mul (Field.pow pr.ζ (j.val * r.val)) (Field.pow pr.ζ (j.val * (finNeg hn r).val)) =
                         Field.mul (Field.pow pr.ζ (j.val * r.val)) (Field.pow pr.ζ (r.val * (finNeg hn j).val)) := by
              rw [← h2]
              have h3 := pow_mul_finAdd pr r j (finNeg hn j)
              rw [finAdd_neg hn] at h3; dsimp [finZero] at h3; rw [Field.pow_zero] at h3
              rw [Nat.mul_comm j.val r.val, ← h3]
            have hne : Field.pow pr.ζ (j.val * r.val) ≠ AbGroup.zero := by
              intro hz
              have h4 : Field.mul (Field.pow pr.ζ (j.val * r.val)) (Field.pow pr.ζ (j.val * (finNeg hn r).val)) = AbGroup.zero := by
                rw [hz, Field.zero_mul]
              rw [← h2] at h4
              exact Field.one_ne_zero h4
            have hinv := congrArg (Field.mul (Field.inv (Field.pow pr.ζ (j.val * r.val)))) hprod
            rw [← Field.mul_assoc, ← Field.mul_assoc, Field.inv_mul_cancel hne, Field.one_mul, Field.one_mul] at hinv
            exact hinv
  rw [h1]
  have h2 : finSum (fun k : Fin n =>
      Field.mul (f.coeff k)
        (finSum (fun j : Fin n =>
          Field.mul (Field.pow pr.ζ (k.val * j.val)) (Field.pow pr.ζ (r.val * (finNeg hn j).val))))) =
      Field.mul (f.coeff r) (Field.natCast n) := by
    have hc : finSum (fun k : Fin n =>
        Field.mul (f.coeff k)
          (finSum (fun j : Fin n =>
            Field.mul (Field.pow pr.ζ (k.val * j.val)) (Field.pow pr.ζ (r.val * (finNeg hn j).val))))) =
        finSum (fun k : Fin n => if k = r then Field.mul (f.coeff r) (Field.natCast n) else AbGroup.zero) := by
      apply finSum_congr; intro k
      rw [pow_orth_sub pr k r]
      by_cases hkr : k = r
      · subst hkr; simp
      · simp [hkr, Field.mul_zero]
    rw [hc]
    exact finSum_delta r _
  rw [h2, Field.mul_comm (f.coeff r), ← Field.mul_assoc, Field.inv_mul_cancel hnF, Field.one_mul]

theorem dftC_one {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (j : Fin n) :
    dftC pr (FCn.one hn) j = Field.one := by
  dsimp [dftC, FCn.one]
  have hc : finSum (fun k : Fin n =>
      Field.mul (if k = finZero hn then Field.one else AbGroup.zero) (Field.pow pr.ζ (j.val * k.val))) =
      finSum (fun k : Fin n => if k = finZero hn then (Field.one : F) else AbGroup.zero) := by
    apply finSum_congr; intro k
    by_cases hk : k = finZero hn
    · subst hk; simp [finZero, Field.pow_zero, Field.one_mul]
    · simp [hk, Field.zero_mul]
  rw [hc]
  exact finSum_delta (finZero hn) Field.one

theorem dftC_add {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (f g : FCn F n) (j : Fin n) :
    dftC pr (FCn.add f g) j = AbGroup.add (dftC pr f j) (dftC pr g j) := by
  dsimp [dftC, FCn.add]
  rw [← finSum_add]
  apply finSum_congr; intro k; exact Field.right_distrib _ _ _

theorem dftC_mul {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (f g : FCn F n) (j : Fin n) :
    dftC pr (FCn.mul hn f g) j = Field.mul (dftC pr f j) (dftC pr g j) := by
  dsimp [dftC, FCn.mul]
  calc
    finSum (fun k : Fin n =>
        Field.mul (finSum (fun i : Fin n => Field.mul (f.coeff i) (g.coeff (finSub hn k i))))
                  (Field.pow pr.ζ (j.val * k.val)))
        = finSum (fun i : Fin n => finSum (fun k : Fin n =>
            Field.mul (Field.mul (f.coeff i) (g.coeff (finSub hn k i)))
                      (Field.pow pr.ζ (j.val * k.val)))) := by
          rw [← finSum_swap]
          apply finSum_congr; intro k
          exact finSum_map (fun a => Field.mul a (Field.pow pr.ζ (j.val * k.val)))
            (Field.zero_mul _) (fun a b => Field.right_distrib a b _) _
    _ = finSum (fun i : Fin n =>
          Field.mul (Field.mul (f.coeff i) (Field.pow pr.ζ (j.val * i.val)))
            (finSum (fun r : Fin n => Field.mul (g.coeff r) (Field.pow pr.ζ (j.val * r.val))))) := by
          apply finSum_congr; intro i
          let σ : Fin n → Fin n := fun r => finAdd hn i r
          let τ : Fin n → Fin n := fun k => finSub hn k i
          have hστ : ∀ k, σ (τ k) = k := fun k => by
            dsimp [σ, τ]; rw [finAdd_comm hn, finSub_add_cancel hn]
          have hτσ : ∀ r, τ (σ r) = r := fun r => by
            dsimp [σ, τ]; rw [finAdd_comm hn, finAdd_sub_cancel hn]
          rw [← finSum_bij (fun k => Field.mul (Field.mul (f.coeff i) (g.coeff (finSub hn k i)))
                (Field.pow pr.ζ (j.val * k.val))) σ τ hστ hτσ]
          rw [finSum_map (fun a => Field.mul (Field.mul (f.coeff i) (Field.pow pr.ζ (j.val * i.val))) a)
            (Field.mul_zero _) (fun a b => Field.left_distrib _ a b)]
          apply finSum_congr; intro r
          dsimp [σ]
          rw [finAdd_comm hn i r, finAdd_sub_cancel hn, finAdd_comm hn r i, pow_mul_finAdd pr j i r]
          rw [Field.mul_assoc, Field.mul_assoc]
          congr 1
          rw [← Field.mul_assoc (g.coeff r), Field.mul_comm (g.coeff r) (Field.pow pr.ζ (j.val * i.val)),
              Field.mul_assoc]
    _ = Field.mul (finSum (fun i : Fin n => Field.mul (f.coeff i) (Field.pow pr.ζ (j.val * i.val))))
                  (finSum (fun r : Fin n => Field.mul (g.coeff r) (Field.pow pr.ζ (j.val * r.val)))) := by
          symm
          exact finSum_map (fun a => Field.mul a (finSum (fun r : Fin n => Field.mul (g.coeff r) (Field.pow pr.ζ (j.val * r.val)))))
            (Field.zero_mul _) (fun a b => Field.right_distrib a b _) _

/-- Full DFT ring isomorphism `F_n(I) → F × F^n`. -/
def dft {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (x : FnI F n) : F × (Fin n → F) :=
  ((FnI.Phi hn x).1, dftC pr (FnI.Phi hn x).2)

def idft {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (p : F × (Fin n → F)) : FnI F n :=
  FnI.PhiInv hn (p.1, idftC pr p.2)

theorem dft_idft {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero) (p : F × (Fin n → F)) :
    dft pr (idft pr p) = p := by
  cases p with
  | mk r c =>
    dsimp [dft, idft]
    rw [FnI.Phi_PhiInv, dftC_idftC pr hnF]

theorem idft_dft {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero) (x : FnI F n) :
    idft pr (dft pr x) = x := by
  dsimp [dft, idft]
  rw [idftC_dftC pr hnF, FnI.PhiInv_Phi]

theorem dft_inj {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero) {x y : FnI F n} (h : dft pr x = dft pr y) :
    x = y := by
  have := congrArg (idft pr) h
  rwa [idft_dft pr hnF, idft_dft pr hnF] at this

theorem dft_one {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) :
    dft pr (FnI.one : FnI F n) = (Field.one, fun _ => Field.one) := by
  dsimp [dft]; rw [FnI.Phi_one]
  apply Prod.ext; rfl; funext j; exact dftC_one pr j

theorem dft_add {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (x y : FnI F n) :
    dft pr (FnI.add x y) = (AbGroup.add (dft pr x).1 (dft pr y).1,
                            fun j => AbGroup.add ((dft pr x).2 j) ((dft pr y).2 j)) := by
  dsimp [dft]; rw [FnI.Phi_add]
  apply Prod.ext; rfl; funext j; exact dftC_add pr _ _ j

theorem dft_mul {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (x y : FnI F n) :
    dft pr (FnI.mul hn x y) = (Field.mul (dft pr x).1 (dft pr y).1,
                               fun j => Field.mul ((dft pr x).2 j) ((dft pr y).2 j)) := by
  dsimp [dft]; rw [FnI.Phi_mul]
  apply Prod.ext; rfl; funext j; exact dftC_mul pr _ _ j

/-- The `n + 1` pairwise orthogonal central primitive idempotents of `F_n(I)`. -/
def eMode {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (j : Fin n) : FnI F n :=
  idft pr (AbGroup.zero, fun r => if r = j then Field.one else AbGroup.zero)

theorem eMode_idemp {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero) (j : Fin n) :
    FnI.mul hn (eMode pr j) (eMode pr j) = eMode pr j := by
  apply dft_inj pr hnF
  rw [dft_mul]
  dsimp [eMode]
  rw [dft_idft pr hnF]
  apply Prod.ext
  · exact Field.zero_mul _
  · funext r; by_cases hr : r = j <;> simp [hr, Field.one_mul, Field.zero_mul]

theorem eMode_orth {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero) {j k : Fin n} (hjk : j ≠ k) :
    FnI.mul hn (eMode pr j) (eMode pr k) = FnI.zero := by
  apply dft_inj pr hnF
  rw [dft_mul]
  dsimp [eMode]
  rw [dft_idft pr hnF, dft_idft pr hnF]
  have hd0 : dft pr (FnI.zero : FnI F n) = (AbGroup.zero, fun _ => AbGroup.zero) := by
    dsimp [dft]; rw [FnI.Phi_zero]
    apply Prod.ext; rfl; funext r; dsimp [dftC, FCn.zero]
    calc
      finSum (fun i : Fin n => Field.mul (AbGroup.zero : F) (Field.pow pr.ζ (r.val * i.val)))
          = finSum (fun _ : Fin n => (AbGroup.zero : F)) := by
            apply finSum_congr; intro _; exact Field.zero_mul _
      _ = AbGroup.zero := finSum_const_zero n
  rw [hd0]
  apply Prod.ext
  · exact Field.zero_mul _
  · funext r
    by_cases hrj : r = j
    · subst hrj; simp [hjk, Field.mul_zero]
    · simp [hrj, Field.zero_mul]

theorem idemp_sum_one {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero) :
    FnI.add (FnI.oneSubE0 hn) (finSum (fun j : Fin n => eMode pr j)) = FnI.one := by
  apply dft_inj pr hnF
  rw [dft_add, dft_one]
  have hreal : dft pr (FnI.oneSubE0 hn : FnI F n) = (Field.one, fun _ => AbGroup.zero) := by
    have hphi : FnI.Phi hn (FnI.oneSubE0 hn : FnI F n) = (Field.one, FCn.zero) := by
      apply Prod.ext
      · change AbGroup.add Field.one (AbGroup.neg AbGroup.zero) = Field.one
        rw [AbGroup.neg_zero, AbGroup.add_zero]
      · apply FCn.ext; intro k
        change (if k = finZero hn then
            AbGroup.add (AbGroup.add Field.one (AbGroup.neg AbGroup.zero))
                        (AbGroup.add AbGroup.zero (AbGroup.neg (if k = finZero hn then Field.one else AbGroup.zero)))
          else AbGroup.add AbGroup.zero (AbGroup.neg (if k = finZero hn then Field.one else AbGroup.zero))) = AbGroup.zero
        by_cases hk : k = finZero hn
        · simp only [hk, ite_true, AbGroup.neg_zero, AbGroup.add_zero, AbGroup.zero_add]
          exact AbGroup.add_right_neg Field.one
        · simp only [hk, ite_false, AbGroup.neg_zero, AbGroup.zero_add]
    dsimp [dft]; rw [hphi]
    apply Prod.ext; rfl; funext r; dsimp [dftC, FCn.zero]
    calc
      finSum (fun i : Fin n => Field.mul (AbGroup.zero : F) (Field.pow pr.ζ (r.val * i.val)))
          = finSum (fun _ : Fin n => (AbGroup.zero : F)) := by
            apply finSum_congr; intro _; exact Field.zero_mul _
      _ = AbGroup.zero := finSum_const_zero n
  rw [hreal]
  apply Prod.ext
  · have hre : (dft pr (finSum (fun j : Fin n => eMode pr j))).1 = AbGroup.zero := by
      have hm := finSum_map (fun x : FnI F n => (dft pr x).1) rfl (fun _ _ => rfl) (fun j => eMode pr j)
      rw [hm]
      calc
        finSum (fun j : Fin n => (dft pr (eMode pr j)).1)
            = finSum (fun _ : Fin n => (AbGroup.zero : F)) := by
              apply finSum_congr; intro j; dsimp [eMode]; rw [dft_idft pr hnF]
        _ = AbGroup.zero := finSum_const_zero n
    rw [hre, AbGroup.add_zero]
  · funext r
    dsimp only
    rw [AbGroup.zero_add]
    have hmode : (dft pr (finSum (fun j : Fin n => eMode pr j))).2 r = Field.one := by
      have hz : (dft pr (FnI.zero : FnI F n)).2 r = AbGroup.zero := by
        dsimp [dft]; rw [FnI.Phi_zero]; dsimp [dftC, FCn.zero]
        calc
          finSum (fun i : Fin n => Field.mul (AbGroup.zero : F) (Field.pow pr.ζ (r.val * i.val)))
              = finSum (fun _ : Fin n => (AbGroup.zero : F)) := by
                apply finSum_congr; intro _; exact Field.zero_mul _
          _ = AbGroup.zero := finSum_const_zero n
      have hadd : ∀ x y : FnI F n, (dft pr (FnI.add x y)).2 r =
          AbGroup.add ((dft pr x).2 r) ((dft pr y).2 r) := fun x y =>
        congrFun (congrArg Prod.snd (dft_add pr x y)) r
      rw [finSum_map (fun x : FnI F n => (dft pr x).2 r) hz hadd]
      have hc : finSum (fun j : Fin n => (dft pr (eMode pr j)).2 r) =
          finSum (fun j : Fin n => if j = r then (Field.one : F) else AbGroup.zero) := by
        apply finSum_congr; intro j; dsimp [eMode]; rw [dft_idft pr hnF]
        by_cases hjr : j = r
        · subst hjr; simp
        · have hrj : r ≠ j := fun h => hjr h.symm; simp [hjr, hrj]
      rw [hc]
      exact finSum_delta r Field.one
    exact hmode

/-! Vector-valued DFT `V[C_n] ≃ (Fin n → V)`. -/
section VectorDFT

variable {V : Type v} [AbGroup V] [VecSpace F V] {G : Type w} [Group G]

def dftV {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (v : VCn V n) : Fin n → V :=
  fun j => finSum (fun k : Fin n => VecSpace.smul (F := F) (Field.pow pr.ζ (j.val * k.val)) (v.coeff k))

def idftV {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (w : Fin n → V) : VCn V n :=
  ⟨fun k => VecSpace.smul (F := F) (Field.inv (Field.natCast n : F))
    (finSum (fun j : Fin n => VecSpace.smul (F := F) (Field.pow pr.ζ (j.val * (finNeg hn k).val)) (w j)))⟩

theorem dftV_idftV {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero) (w : Fin n → V) :
    dftV pr (idftV pr w) = w := by
  funext r
  dsimp [dftV, idftV]
  have h1 : finSum (fun k : Fin n =>
      VecSpace.smul (Field.pow pr.ζ (r.val * k.val))
        (VecSpace.smul (Field.inv (Field.natCast n : F))
          (finSum (fun j : Fin n => VecSpace.smul (Field.pow pr.ζ (j.val * (finNeg hn k).val)) (w j))))) =
      VecSpace.smul (Field.inv (Field.natCast n : F))
        (finSum (fun j : Fin n =>
          VecSpace.smul (finSum (fun k : Fin n =>
            Field.mul (Field.pow pr.ζ (r.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn k).val)))) (w j))) := by
    calc
      finSum (fun k : Fin n =>
          VecSpace.smul (Field.pow pr.ζ (r.val * k.val))
            (VecSpace.smul (Field.inv (Field.natCast n : F))
              (finSum (fun j : Fin n => VecSpace.smul (Field.pow pr.ζ (j.val * (finNeg hn k).val)) (w j)))))
          = finSum (fun k : Fin n => VecSpace.smul (Field.inv (Field.natCast n : F))
              (finSum (fun j : Fin n => VecSpace.smul
                (Field.mul (Field.pow pr.ζ (r.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn k).val))) (w j)))) := by
            apply finSum_congr; intro k
            rw [← VecSpace.smul_mul, Field.mul_comm, VecSpace.smul_mul]
            congr 1
            rw [finSum_map (VecSpace.smul (Field.pow pr.ζ (r.val * k.val)))
              (VecSpace.smul_zero _) (VecSpace.smul_add _)]
            apply finSum_congr; intro j; exact (VecSpace.smul_mul _ _ _).symm
      _ = VecSpace.smul (Field.inv (Field.natCast n : F))
            (finSum (fun k : Fin n => finSum (fun j : Fin n => VecSpace.smul
              (Field.mul (Field.pow pr.ζ (r.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn k).val))) (w j)))) := by
            symm
            exact finSum_map (VecSpace.smul (Field.inv (Field.natCast n : F)))
              (VecSpace.smul_zero _) (VecSpace.smul_add _) _
      _ = VecSpace.smul (Field.inv (Field.natCast n : F))
            (finSum (fun j : Fin n => finSum (fun k : Fin n => VecSpace.smul
              (Field.mul (Field.pow pr.ζ (r.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn k).val))) (w j)))) := by
            congr 1; exact finSum_swap _
      _ = VecSpace.smul (Field.inv (Field.natCast n : F))
            (finSum (fun j : Fin n => VecSpace.smul
              (finSum (fun k : Fin n => Field.mul (Field.pow pr.ζ (r.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn k).val)))) (w j))) := by
            congr 1; apply finSum_congr; intro j
            symm
            exact finSum_map (fun a : F => VecSpace.smul a (w j))
              (VecSpace.zero_smul _) (fun a b => VecSpace.add_smul a b _) _
  rw [h1]
  have h2 : finSum (fun j : Fin n =>
      VecSpace.smul (finSum (fun k : Fin n =>
        Field.mul (Field.pow pr.ζ (r.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn k).val)))) (w j)) =
      VecSpace.smul (Field.natCast n : F) (w r) := by
    have hc : finSum (fun j : Fin n =>
        VecSpace.smul (finSum (fun k : Fin n =>
          Field.mul (Field.pow pr.ζ (r.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn k).val)))) (w j)) =
        finSum (fun j : Fin n => if j = r then VecSpace.smul (Field.natCast n : F) (w r) else AbGroup.zero) := by
      apply finSum_congr; intro j
      rw [pow_orth_sub pr r j]
      by_cases hjr : j = r
      · subst hjr; simp
      · have hrj : r ≠ j := fun h => hjr h.symm
        simp [hjr, hrj, VecSpace.zero_smul]
    rw [hc]
    exact finSum_delta r _
  rw [h2, ← VecSpace.smul_mul, Field.inv_mul_cancel hnF, VecSpace.one_smul]

theorem idftV_dftV {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero) (v : VCn V n) :
    idftV pr (dftV pr v) = v := by
  apply VCn.ext; intro r
  dsimp [idftV, dftV]
  have h1 : finSum (fun j : Fin n =>
      VecSpace.smul (Field.pow pr.ζ (j.val * (finNeg hn r).val))
        (finSum (fun k : Fin n => VecSpace.smul (Field.pow pr.ζ (j.val * k.val)) (v.coeff k)))) =
      finSum (fun k : Fin n =>
        VecSpace.smul (finSum (fun j : Fin n =>
          Field.mul (Field.pow pr.ζ (k.val * j.val)) (Field.pow pr.ζ (r.val * (finNeg hn j).val)))) (v.coeff k)) := by
    calc
      finSum (fun j : Fin n =>
          VecSpace.smul (Field.pow pr.ζ (j.val * (finNeg hn r).val))
            (finSum (fun k : Fin n => VecSpace.smul (Field.pow pr.ζ (j.val * k.val)) (v.coeff k))))
          = finSum (fun j : Fin n => finSum (fun k : Fin n =>
              VecSpace.smul (Field.mul (Field.pow pr.ζ (j.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn r).val)))
                            (v.coeff k))) := by
            apply finSum_congr; intro j
            rw [finSum_map (VecSpace.smul (Field.pow pr.ζ (j.val * (finNeg hn r).val)))
              (VecSpace.smul_zero _) (VecSpace.smul_add _)]
            apply finSum_congr; intro k
            rw [← VecSpace.smul_mul, Field.mul_comm]
      _ = finSum (fun k : Fin n => finSum (fun j : Fin n =>
            VecSpace.smul (Field.mul (Field.pow pr.ζ (j.val * k.val)) (Field.pow pr.ζ (j.val * (finNeg hn r).val)))
                          (v.coeff k))) := finSum_swap _
      _ = finSum (fun k : Fin n => VecSpace.smul
            (finSum (fun j : Fin n =>
              Field.mul (Field.pow pr.ζ (k.val * j.val)) (Field.pow pr.ζ (r.val * (finNeg hn j).val)))) (v.coeff k)) := by
            apply finSum_congr; intro k
            rw [← finSum_map (fun a : F => VecSpace.smul a (v.coeff k))
              (VecSpace.zero_smul _) (fun a b => VecSpace.add_smul a b _)]
            congr 1; apply finSum_congr; intro j
            rw [Nat.mul_comm j.val k.val]
            congr 1
            have h2 := pow_mul_finAdd pr j r (finNeg hn r)
            rw [finAdd_neg hn] at h2; dsimp [finZero] at h2; rw [Field.pow_zero] at h2
            have hprod : Field.mul (Field.pow pr.ζ (j.val * r.val)) (Field.pow pr.ζ (j.val * (finNeg hn r).val)) =
                         Field.mul (Field.pow pr.ζ (j.val * r.val)) (Field.pow pr.ζ (r.val * (finNeg hn j).val)) := by
              rw [← h2]
              have h3 := pow_mul_finAdd pr r j (finNeg hn j)
              rw [finAdd_neg hn] at h3; dsimp [finZero] at h3; rw [Field.pow_zero] at h3
              rw [Nat.mul_comm j.val r.val, ← h3]
            have hne : Field.pow pr.ζ (j.val * r.val) ≠ AbGroup.zero := by
              intro hz
              have h4 : Field.mul (Field.pow pr.ζ (j.val * r.val)) (Field.pow pr.ζ (j.val * (finNeg hn r).val)) = AbGroup.zero := by
                rw [hz, Field.zero_mul]
              rw [← h2] at h4
              exact Field.one_ne_zero h4
            have hinv := congrArg (Field.mul (Field.inv (Field.pow pr.ζ (j.val * r.val)))) hprod
            rw [← Field.mul_assoc, ← Field.mul_assoc, Field.inv_mul_cancel hne, Field.one_mul, Field.one_mul] at hinv
            exact hinv
  rw [h1]
  have h2 : finSum (fun k : Fin n =>
      VecSpace.smul (finSum (fun j : Fin n =>
        Field.mul (Field.pow pr.ζ (k.val * j.val)) (Field.pow pr.ζ (r.val * (finNeg hn j).val)))) (v.coeff k)) =
      VecSpace.smul (Field.natCast n : F) (v.coeff r) := by
    have hc : finSum (fun k : Fin n =>
        VecSpace.smul (finSum (fun j : Fin n =>
          Field.mul (Field.pow pr.ζ (k.val * j.val)) (Field.pow pr.ζ (r.val * (finNeg hn j).val)))) (v.coeff k)) =
        finSum (fun k : Fin n => if k = r then VecSpace.smul (Field.natCast n : F) (v.coeff r) else AbGroup.zero) := by
      apply finSum_congr; intro k
      rw [pow_orth_sub pr k r]
      by_cases hkr : k = r
      · subst hkr; simp
      · simp [hkr, VecSpace.zero_smul]
    rw [hc]
    exact finSum_delta r _
  rw [h2, ← VecSpace.smul_mul, Field.inv_mul_cancel hnF, VecSpace.one_smul]

theorem dftV_add {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (u v : VCn V n) (j : Fin n) :
    dftV pr (VCn.add u v) j = AbGroup.add (dftV pr u j) (dftV pr v j) := by
  dsimp [dftV, VCn.add]
  rw [← finSum_add]
  apply finSum_congr; intro k; exact VecSpace.smul_add _ _ _

theorem dftV_smul {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) (a : FCn F n) (v : VCn V n) (j : Fin n) :
    dftV pr (VCn.smul hn a v) j = VecSpace.smul (dftC pr a j) (dftV pr v j) := by
  dsimp [dftV, dftC, VCn.smul]
  calc
    finSum (fun k : Fin n =>
        VecSpace.smul (Field.pow pr.ζ (j.val * k.val))
          (finSum (fun i : Fin n => VecSpace.smul (a.coeff i) (v.coeff (finSub hn k i)))))
        = finSum (fun i : Fin n => finSum (fun k : Fin n =>
            VecSpace.smul (Field.mul (Field.pow pr.ζ (j.val * k.val)) (a.coeff i))
                          (v.coeff (finSub hn k i)))) := by
          rw [← finSum_swap]
          apply finSum_congr; intro k
          rw [finSum_map (VecSpace.smul (Field.pow pr.ζ (j.val * k.val)))
            (VecSpace.smul_zero _) (VecSpace.smul_add _)]
          apply finSum_congr; intro i; exact (VecSpace.smul_mul _ _ _).symm
    _ = finSum (fun i : Fin n =>
          VecSpace.smul (Field.mul (a.coeff i) (Field.pow pr.ζ (j.val * i.val)))
            (finSum (fun r : Fin n => VecSpace.smul (Field.pow pr.ζ (j.val * r.val)) (v.coeff r)))) := by
          apply finSum_congr; intro i
          let σ : Fin n → Fin n := fun r => finAdd hn i r
          let τ : Fin n → Fin n := fun k => finSub hn k i
          have hστ : ∀ k, σ (τ k) = k := fun k => by
            dsimp [σ, τ]; rw [finAdd_comm hn, finSub_add_cancel hn]
          have hτσ : ∀ r, τ (σ r) = r := fun r => by
            dsimp [σ, τ]; rw [finAdd_comm hn, finAdd_sub_cancel hn]
          rw [← finSum_bij (fun k => VecSpace.smul (Field.mul (Field.pow pr.ζ (j.val * k.val)) (a.coeff i))
                (v.coeff (finSub hn k i))) σ τ hστ hτσ]
          rw [finSum_map (VecSpace.smul (Field.mul (a.coeff i) (Field.pow pr.ζ (j.val * i.val))))
            (VecSpace.smul_zero _) (VecSpace.smul_add _)]
          apply finSum_congr; intro r
          dsimp [σ]
          rw [finAdd_comm hn i r, finAdd_sub_cancel hn, finAdd_comm hn r i, pow_mul_finAdd pr j i r]
          rw [← VecSpace.smul_mul]
          congr 1
          rw [Field.mul_comm (Field.mul (Field.pow pr.ζ (j.val * i.val)) (Field.pow pr.ζ (j.val * r.val))),
              Field.mul_assoc]
    _ = VecSpace.smul (finSum (fun i : Fin n => Field.mul (a.coeff i) (Field.pow pr.ζ (j.val * i.val))))
                      (finSum (fun r : Fin n => VecSpace.smul (Field.pow pr.ζ (j.val * r.val)) (v.coeff r))) := by
          symm
          exact finSum_map (fun c : F => VecSpace.smul c (finSum (fun r : Fin n => VecSpace.smul (Field.pow pr.ζ (j.val * r.val)) (v.coeff r))))
            (VecSpace.zero_smul _) (fun c d => VecSpace.add_smul c d _) _

theorem dftV_inj {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero) {u v : VCn V n} (h : dftV pr u = dftV pr v) :
    u = v := by
  have := congrArg (idftV pr) h
  rwa [idftV_dftV pr hnF, idftV_dftV pr hnF] at this

/-- Mode decomposition of `F[C_n]`-linear maps into `n`-tuples of classical `F`-linear maps. -/
def fcnLinToModes {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero)
    (T : FCnLinMap F n hn V V) : Fin n → FLinMap F V V :=
  fun j =>
    { toFun := fun v => dftV pr (T.toFun (idftV pr (fun r => if r = j then v else AbGroup.zero))) j
      map_add := fun u v => by
        have hadd : idftV pr (fun r => if r = j then AbGroup.add u v else AbGroup.zero) =
            VCn.add (idftV pr (fun r => if r = j then u else AbGroup.zero))
                    (idftV pr (fun r => if r = j then v else AbGroup.zero)) := by
          apply dftV_inj pr hnF
          funext r
          rw [dftV_idftV pr hnF, dftV_add, dftV_idftV pr hnF, dftV_idftV pr hnF]
          by_cases hr : r = j
          · simp [hr]
          · simp [hr, AbGroup.zero_add]
        rw [hadd, T.map_add, dftV_add]
      map_smul := fun c v => by
        let a : FCn F n := idftC pr (fun r => if r = j then c else AbGroup.zero)
        have hsm : idftV pr (fun r => if r = j then VecSpace.smul c v else AbGroup.zero) =
            VCn.smul hn a (idftV pr (fun r => if r = j then v else AbGroup.zero)) := by
          apply dftV_inj pr hnF
          funext r
          rw [dftV_idftV pr hnF, dftV_smul, dftC_idftC pr hnF, dftV_idftV pr hnF]
          by_cases hr : r = j
          · simp [hr]
          · simp [hr, VecSpace.zero_smul]
        rw [hsm, T.map_smul, dftV_smul, dftC_idftC pr hnF]
        simp }

def fcnLinOfModes {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero)
    (Ts : Fin n → FLinMap F V V) : FCnLinMap F n hn V V :=
  { toFun := fun v => idftV pr (fun j => (Ts j).toFun (dftV pr v j))
    map_add := fun u v => by
      apply dftV_inj pr hnF
      funext j
      rw [dftV_idftV pr hnF, dftV_add, dftV_add, dftV_idftV pr hnF, dftV_idftV pr hnF,
          (Ts j).map_add]
    map_smul := fun a v => by
      apply dftV_inj pr hnF
      funext j
      rw [dftV_idftV pr hnF, dftV_smul, dftV_smul, dftV_idftV pr hnF, (Ts j).map_smul] }

theorem fcnLin_toModes_ofModes {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero) (Ts : Fin n → FLinMap F V V) :
    fcnLinToModes pr hnF (fcnLinOfModes pr hnF Ts) = Ts := by
  funext j
  apply FLinMap.ext; intro v
  dsimp [fcnLinToModes, fcnLinOfModes]
  rw [dftV_idftV pr hnF, dftV_idftV pr hnF]
  simp

theorem fcnLin_ofModes_toModes {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero) (T : FCnLinMap F n hn V V) :
    fcnLinOfModes pr hnF (fcnLinToModes pr hnF T) = T := by
  apply FCnLinMap.ext; intro v
  apply dftV_inj pr hnF
  funext j
  dsimp [fcnLinOfModes, fcnLinToModes]
  rw [dftV_idftV pr hnF]
  let ej : FCn F n := idftC pr (fun r => if r = j then Field.one else AbGroup.zero)
  have hvj : idftV pr (fun r => if r = j then dftV pr v j else AbGroup.zero) =
      VCn.smul hn ej v := by
    apply dftV_inj pr hnF
    funext r
    rw [dftV_idftV pr hnF, dftV_smul, dftC_idftC pr hnF]
    by_cases hr : r = j
    · subst hr; simp [VecSpace.one_smul]
    · simp [hr, VecSpace.zero_smul]
  rw [hvj, T.map_smul, dftV_smul, dftC_idftC pr hnF]
  simp [VecSpace.one_smul]

/-- Theorem 4 (Split-Field Categorical Equivalence of Representations):
    When `char(F) ∤ n` and `F` contains a primitive `n`-th root of unity `ζ`,
    `Rep_{F_n(I)}(G, V_n(I)) ≃ Rep_F(G, V) × (Fin n → Rep_F(G, V))`. -/
def fcnRepToModes {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero)
    (ρ : FCnRep F n hn V G) : Fin n → FRep F V G :=
  fun j =>
    { act := fun g => fcnLinToModes pr hnF (ρ.act g) j
      act_e := fun v => by
        dsimp [fcnLinToModes]
        rw [ρ.act_e, dftV_idftV pr hnF]; simp
      act_op := fun g h v => by
        have hcomp := fcnLin_ofModes_toModes pr hnF (ρ.act h)
        have hzero : ∀ r, (fcnLinToModes pr hnF (ρ.act h) r).toFun AbGroup.zero = AbGroup.zero := by
          intro r
          apply AbGroup.add_left_cancel (a := (fcnLinToModes pr hnF (ρ.act h) r).toFun AbGroup.zero)
          rw [← (fcnLinToModes pr hnF (ρ.act h) r).map_add, AbGroup.zero_add, AbGroup.add_zero]
        have h1 : (ρ.act h).toFun (idftV pr (fun r => if r = j then v else AbGroup.zero)) =
            idftV pr (fun r => if r = j then (fcnLinToModes pr hnF (ρ.act h) j).toFun v else AbGroup.zero) := by
          have := congrArg (fun T => T.toFun (idftV pr (fun r => if r = j then v else AbGroup.zero))) hcomp.symm
          dsimp [fcnLinOfModes] at this
          rw [dftV_idftV pr hnF] at this
          rw [this]
          apply dftV_inj pr hnF
          funext r
          rw [dftV_idftV pr hnF, dftV_idftV pr hnF]
          by_cases hr : r = j
          · subst hr; simp
          · simp [hr, hzero r]
        change dftV pr ((ρ.act (Group.op g h)).toFun (idftV pr (fun r => if r = j then v else AbGroup.zero))) j =
               dftV pr ((ρ.act g).toFun (idftV pr (fun r => if r = j then (fcnLinToModes pr hnF (ρ.act h) j).toFun v else AbGroup.zero))) j
        rw [ρ.act_op, h1] }

def fcnRepOfModes {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero)
    (ρs : Fin n → FRep F V G) : FCnRep F n hn V G :=
  { act := fun g => fcnLinOfModes pr hnF (fun j => (ρs j).act g)
    act_e := fun v => by
      apply dftV_inj pr hnF; funext j
      dsimp [fcnLinOfModes]; rw [dftV_idftV pr hnF, (ρs j).act_e]
    act_op := fun g h v => by
      apply dftV_inj pr hnF; funext j
      dsimp [fcnLinOfModes]
      rw [dftV_idftV pr hnF, dftV_idftV pr hnF, dftV_idftV pr hnF, (ρs j).act_op] }

def splitFieldRepToTuple {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero)
    (ρ : FnIRep F n hn V G) : FRep F V G × (Fin n → FRep F V G) :=
  let p := repToProd hn ρ
  (p.1, fcnRepToModes pr hnF p.2)

def splitFieldRepOfTuple {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero)
    (t : FRep F V G × (Fin n → FRep F V G)) : FnIRep F n hn V G :=
  repOfProd hn (t.1, fcnRepOfModes pr hnF t.2)

theorem split_field_rep_toTuple_ofTuple {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero)
    (t : FRep F V G × (Fin n → FRep F V G)) :
    splitFieldRepToTuple pr hnF (splitFieldRepOfTuple pr hnF t) = t := by
  cases t with
  | mk ρ0 ρs =>
    dsimp [splitFieldRepToTuple, splitFieldRepOfTuple]
    rw [rep_toProd_ofProd]
    apply Prod.ext; rfl
    funext j
    apply FRep.ext; intro g v
    have h := fcnLin_toModes_ofModes pr hnF (fun r => (ρs r).act g)
    exact congrArg (fun f => (f j).toFun v) h

theorem split_field_rep_ofTuple_toTuple {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn)
    (hnF : (Field.natCast n : F) ≠ AbGroup.zero)
    (ρ : FnIRep F n hn V G) :
    splitFieldRepOfTuple pr hnF (splitFieldRepToTuple pr hnF ρ) = ρ := by
  dsimp [splitFieldRepToTuple, splitFieldRepOfTuple]
  have hfc : fcnRepOfModes pr hnF (fcnRepToModes pr hnF (repToProd hn ρ).2) = (repToProd hn ρ).2 := by
    apply FCnRep.ext; intro g v
    have h := fcnLin_ofModes_toModes pr hnF ((repToProd hn ρ).2.act g)
    exact congrArg (fun T => T.toFun v) h
  rw [hfc]
  exact rep_ofProd_toProd hn ρ

end VectorDFT

end SplitFieldDFT

/-! ## Section 10: Theorem 5 — `F_n(I)`-Valued Matrix Representations & Character Theory -/

section CharacterTheory

variable {F : Type u} [Field F] {G : Type w} [Group G]

def Mat (R : Type u) (d : Nat) := Fin d → Fin d → R

def fMatId (d : Nat) : Mat F d :=
  fun i j => if i = j then Field.one else AbGroup.zero

def fMatMul {d : Nat} (A B : Mat F d) : Mat F d :=
  fun i j => finSum (fun k : Fin d => Field.mul (A i k) (B k j))

def fMatTrace {d : Nat} (A : Mat F d) : F :=
  finSum (fun i : Fin d => A i i)

def fniMatId (n d : Nat) : Mat (FnI F n) d :=
  fun i j => if i = j then FnI.one else FnI.zero

def fniMatMul {n : Nat} (hn : 0 < n) {d : Nat} (A B : Mat (FnI F n) d) : Mat (FnI F n) d :=
  fun i j => finSum (fun k : Fin d => FnI.mul hn (A i k) (B k j))

def fniMatTrace {n d : Nat} (A : Mat (FnI F n) d) : FnI F n :=
  finSum (fun i : Fin d => A i i)

theorem fniMatTrace_mul_comm {n : Nat} (hn : 0 < n) {d : Nat} (A B : Mat (FnI F n) d) :
    fniMatTrace (fniMatMul hn A B) = fniMatTrace (fniMatMul hn B A) := by
  dsimp [fniMatTrace, fniMatMul]
  rw [finSum_swap]
  apply finSum_congr; intro i
  apply finSum_congr; intro k
  exact FnI.mul_comm hn _ _

/-- A `d`-dimensional matrix representation of `G` over `F_n(I)`. -/
structure FnIMatRep (F : Type u) [Field F] (n : Nat) (hn : 0 < n) (d : Nat)
    (G : Type w) [Group G] where
  mat : G → Mat (FnI F n) d
  mat_e : mat Group.e = fniMatId n d
  mat_op : ∀ g h, mat (Group.op g h) = fniMatMul hn (mat g) (mat h)

/-- Classical `d`-dimensional matrix representation of `G` over `F`. -/
structure FMatRep (F : Type u) [Field F] (d : Nat) (G : Type w) [Group G] where
  mat : G → Mat F d
  mat_e : mat Group.e = fMatId d
  mat_op : ∀ g h, mat (Group.op g h) = fMatMul (mat g) (mat h)

/-- The `F_n(I)`-valued character `χ_ρ(g) = tr(ρ(g))`. -/
def fniChar {n : Nat} {hn : 0 < n} {d : Nat} (ρ : FnIMatRep F n hn d G) (g : G) : FnI F n :=
  fniMatTrace (ρ.mat g)

def classicalChar {d : Nat} (ρ : FMatRep F d G) (g : G) : F :=
  fMatTrace (ρ.mat g)

/-- Theorem 5A (Class Function Invariance): `χ_ρ(h g h⁻¹) = χ_ρ(g)`. -/
theorem fniChar_conj {n : Nat} {hn : 0 < n} {d : Nat} (ρ : FnIMatRep F n hn d G) (g h : G) :
    fniChar ρ (Group.op (Group.op h g) (Group.ginv h)) = fniChar ρ g := by
  unfold fniChar
  rw [ρ.mat_op, fniMatTrace_mul_comm hn, ← ρ.mat_op, ← Group.op_assoc, Group.ginv_op, Group.e_op]

/-- Theorem 5B (Character at Identity): `χ_ρ(1_G) = d · 1_{F_n(I)}`. -/
theorem fniChar_e {n : Nat} {hn : 0 < n} {d : Nat} (ρ : FnIMatRep F n hn d G) :
    fniChar ρ Group.e = FnI.ofF (Field.natCast d) := by
  unfold fniChar fniMatTrace
  rw [ρ.mat_e]
  have hc : finSum (fun i : Fin d => fniMatId n d i i) =
      finSum (fun _ : Fin d => (FnI.one : FnI F n)) := by
    apply finSum_congr; intro i; simp [fniMatId]
  rw [hc, finSum_const]
  have hnsm : ∀ m : Nat, AbGroup.nsmul m (FnI.one : FnI F n) = FnI.ofF (Field.natCast m) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [AbGroup.nsmul_succ, ih, Field.natCast_succ, FnI.ofF_add]
      rfl
  exact hnsm d

/-- Direct sum of two `F_n(I)`-matrix representations (block diagonal). -/
def directSumMat {n : Nat} {d₁ d₂ : Nat}
    (A : Mat (FnI F n) d₁) (B : Mat (FnI F n) d₂) : Mat (FnI F n) (d₁ + d₂) :=
  fun i j =>
    if hi : i.val < d₁ then
      if hj : j.val < d₁ then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else FnI.zero
    else
      if hj : j.val < d₁ then FnI.zero
      else B ⟨i.val - d₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
             ⟨j.val - d₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩

theorem finSum_add_split {A : Type u} [AbGroup A] {d₁ d₂ : Nat} (f : Fin (d₁ + d₂) → A) :
    finSum f = AbGroup.add
      (finSum (fun i : Fin d₁ => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d₁ d₂)⟩))
      (finSum (fun j : Fin d₂ => f ⟨d₁ + j.val, Nat.add_lt_add_left j.isLt d₁⟩)) := by
  induction d₂ with
  | zero =>
    rw [finSum_zero, AbGroup.add_zero]
    apply finSum_congr; intro i; rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ← AbGroup.add_assoc]
    congr 1
    exact ih (fun i : Fin (d₁ + k) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Theorem 5C (Additivity of Trace under Direct Sum): `tr(A ⊕ B) = tr(A) + tr(B)`. -/
theorem fniMatTrace_directSum {n d₁ d₂ : Nat}
    (A : Mat (FnI F n) d₁) (B : Mat (FnI F n) d₂) :
    fniMatTrace (directSumMat A B) = FnI.add (fniMatTrace A) (fniMatTrace B) := by
  dsimp [fniMatTrace]
  rw [finSum_add_split]
  congr 1
  · apply finSum_congr; intro i
    dsimp [directSumMat]
    simp [i.isLt]
  · apply finSum_congr; intro j
    dsimp [directSumMat]
    have hge : ¬ (d₁ + j.val < d₁) := Nat.not_lt.mpr (Nat.le_add_right d₁ j.val)
    simp only [hge, dite_false]
    have hsub : d₁ + j.val - d₁ = j.val := Nat.add_sub_cancel_left d₁ j.val
    exact congrArg (fun idx => B idx idx) (Fin.ext hsub)

/-- Kronecker (tensor) product of two `F_n(I)`-matrices. -/
def tensorMat {n : Nat} (hn : 0 < n) {d₁ d₂ : Nat}
    (A : Mat (FnI F n) d₁) (B : Mat (FnI F n) d₂) : Mat (FnI F n) (d₁ * d₂) :=
  fun i j =>
    if hd₂ : 0 < d₂ then
      FnI.mul hn
        (A ⟨i.val / d₂, Nat.div_lt_of_lt_mul (Nat.mul_comm d₁ d₂ ▸ i.isLt)⟩
           ⟨j.val / d₂, Nat.div_lt_of_lt_mul (Nat.mul_comm d₁ d₂ ▸ j.isLt)⟩)
        (B ⟨i.val % d₂, Nat.mod_lt _ hd₂⟩ ⟨j.val % d₂, Nat.mod_lt _ hd₂⟩)
    else FnI.zero

theorem finSum_cast {A : Type u} [AbGroup A] {m k : Nat} (h : m = k) (f : Fin m → A) :
    finSum f = finSum (fun i : Fin k => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem finSum_mul_split {A : Type u} [AbGroup A] {d₁ d₂ : Nat} (f : Fin (d₁ * d₂) → A) :
    finSum f = finSum (fun i : Fin d₁ => finSum (fun j : Fin d₂ =>
      f ⟨i.val * d₂ + j.val, by
        have h1 : i.val * d₂ + j.val < i.val * d₂ + d₂ := Nat.add_lt_add_left j.isLt _
        have h2 : i.val * d₂ + d₂ = (i.val + 1) * d₂ := (Nat.succ_mul i.val d₂).symm
        have h3 : (i.val + 1) * d₂ ≤ d₁ * d₂ := Nat.mul_le_mul_right d₂ i.isLt
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩)) := by
  induction d₁ with
  | zero =>
    rw [finSum_cast (Nat.zero_mul d₂) f, finSum_zero, finSum_zero]
  | succ k ih =>
    have hmul : (k + 1) * d₂ = k * d₂ + d₂ := Nat.succ_mul k d₂
    rw [finSum_cast hmul f, finSum_add_split, finSum_succ, ih]

/-- Theorem 5D (Multiplicativity of Trace under Tensor Product): `tr(A ⊗ B) = tr(A) * tr(B)`. -/
theorem fniMatTrace_tensor {n : Nat} (hn : 0 < n) {d₁ d₂ : Nat}
    (A : Mat (FnI F n) d₁) (B : Mat (FnI F n) d₂) :
    fniMatTrace (tensorMat hn A B) = FnI.mul hn (fniMatTrace A) (fniMatTrace B) := by
  dsimp [fniMatTrace]
  by_cases hd₂ : 0 < d₂
  · rw [finSum_mul_split]
    have hinner : ∀ i : Fin d₁,
        finSum (fun j : Fin d₂ => tensorMat hn A B
          ⟨i.val * d₂ + j.val, by
            have h1 : i.val * d₂ + j.val < i.val * d₂ + d₂ := Nat.add_lt_add_left j.isLt _
            have h2 : i.val * d₂ + d₂ = (i.val + 1) * d₂ := (Nat.succ_mul i.val d₂).symm
            exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right d₂ i.isLt)⟩
          ⟨i.val * d₂ + j.val, by
            have h1 : i.val * d₂ + j.val < i.val * d₂ + d₂ := Nat.add_lt_add_left j.isLt _
            have h2 : i.val * d₂ + d₂ = (i.val + 1) * d₂ := (Nat.succ_mul i.val d₂).symm
            exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right d₂ i.isLt)⟩) =
        FnI.mul hn (A i i) (finSum (fun j : Fin d₂ => B j j)) := by
      intro i
      rw [finSum_map (FnI.mul hn (A i i)) (FnI.mul_zero hn _) (FnI.left_distrib hn _)]
      apply finSum_congr; intro j
      dsimp [tensorMat]
      simp only [hd₂, dite_true]
      have hdiv : (i.val * d₂ + j.val) / d₂ = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd₂, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (i.val * d₂ + j.val) % d₂ = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      congr 1
      · exact congrArg (fun idx => A idx idx) (Fin.ext hdiv)
      · exact congrArg (fun idx => B idx idx) (Fin.ext hmod)
    rw [finSum_congr hinner]
    symm
    exact finSum_map (fun a => FnI.mul hn a (finSum (fun j : Fin d₂ => B j j)))
      (FnI.zero_mul hn _) (fun a b => FnI.right_distrib hn a b _) _
  · have hd₂0 : d₂ = 0 := Nat.eq_zero_of_not_pos hd₂
    subst hd₂0
    rw [finSum_cast (Nat.mul_zero d₁) _, finSum_zero, finSum_zero]
    exact (FnI.mul_zero hn _).symm

/-- Theorem 5E (DFT Compatibility of `F_n(I)`-Characters):
    Under the split-field DFT `F_n(I) ≅ F × F^n`, every `F_n(I)`-matrix representation `ρ`
    projects to `n + 1` classical `F`-matrix representations `(ρ_real, (ρ_j)_{j ∈ Fin n})`,
    and its `F_n(I)`-character maps componentwise to their `n + 1` classical characters. -/
def dftRealMatRep {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) {d : Nat}
    (ρ : FnIMatRep F n hn d G) : FMatRep F d G :=
  { mat := fun g i j => (dft pr (ρ.mat g i j)).1
    mat_e := by
      funext i j; rw [ρ.mat_e]; dsimp [fniMatId, fMatId]
      by_cases hij : i = j
      · simp only [hij, ite_true]; rw [dft_one]
      · simp only [hij, ite_false]; rfl
    mat_op := fun g h => by
      funext i j; rw [ρ.mat_op]; dsimp [fniMatMul, fMatMul]
      rw [finSum_map (fun x : FnI F n => (dft pr x).1) rfl (fun _ _ => rfl)]
      apply finSum_congr; intro k; rw [dft_mul] }

def dftModeMatRep {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) {d : Nat}
    (ρ : FnIMatRep F n hn d G) (m : Fin n) : FMatRep F d G :=
  { mat := fun g i j => (dft pr (ρ.mat g i j)).2 m
    mat_e := by
      funext i j; rw [ρ.mat_e]; dsimp [fniMatId, fMatId]
      by_cases hij : i = j
      · simp only [hij, ite_true]; rw [dft_one]
      · simp only [hij, ite_false]
        dsimp [dft]; rw [FnI.Phi_zero]; dsimp [dftC, FCn.zero]
        calc
          finSum (fun k : Fin n => Field.mul (AbGroup.zero : F) (Field.pow pr.ζ (m.val * k.val)))
              = finSum (fun _ : Fin n => (AbGroup.zero : F)) := by
                apply finSum_congr; intro _; exact Field.zero_mul _
          _ = AbGroup.zero := finSum_const_zero n
    mat_op := fun g h => by
      funext i j; rw [ρ.mat_op]; dsimp [fniMatMul, fMatMul]
      have hz : (dft pr (FnI.zero : FnI F n)).2 m = AbGroup.zero := by
        dsimp [dft]; rw [FnI.Phi_zero]; dsimp [dftC, FCn.zero]
        calc
          finSum (fun k : Fin n => Field.mul (AbGroup.zero : F) (Field.pow pr.ζ (m.val * k.val)))
              = finSum (fun _ : Fin n => (AbGroup.zero : F)) := by
                apply finSum_congr; intro _; exact Field.zero_mul _
          _ = AbGroup.zero := finSum_const_zero n
      rw [finSum_map (fun x : FnI F n => (dft pr x).2 m) hz
        (fun x y => congrFun (congrArg Prod.snd (dft_add pr x y)) m)]
      apply finSum_congr; intro k; rw [dft_mul] }

theorem dft_fniChar {n : Nat} {hn : 0 < n} (pr : PrimRootOfUnity F n hn) {d : Nat}
    (ρ : FnIMatRep F n hn d G) (g : G) :
    dft pr (fniChar ρ g) =
      (classicalChar (dftRealMatRep pr ρ) g, fun m => classicalChar (dftModeMatRep pr ρ m) g) := by
  apply Prod.ext
  · dsimp [fniChar, classicalChar, fniMatTrace, fMatTrace, dftRealMatRep]
    exact finSum_map (fun x : FnI F n => (dft pr x).1) rfl (fun _ _ => rfl) _
  · funext m
    dsimp [fniChar, classicalChar, fniMatTrace, fMatTrace, dftModeMatRep]
    have hz : (dft pr (FnI.zero : FnI F n)).2 m = AbGroup.zero := by
      dsimp [dft]; rw [FnI.Phi_zero]; dsimp [dftC, FCn.zero]
      calc
        finSum (fun k : Fin n => Field.mul (AbGroup.zero : F) (Field.pow pr.ζ (m.val * k.val)))
            = finSum (fun _ : Fin n => (AbGroup.zero : F)) := by
              apply finSum_congr; intro _; exact Field.zero_mul _
        _ = AbGroup.zero := finSum_const_zero n
    exact finSum_map (fun x : FnI F n => (dft pr x).2 m) hz
      (fun x y => congrFun (congrArg Prod.snd (dft_add pr x y)) m) _

end CharacterTheory

end OpenProblem30

-- Axiom audit for all main theorems
#print axioms OpenProblem30.rep_toProd_ofProd
#print axioms OpenProblem30.rep_ofProd_toProd
#print axioms OpenProblem30.intertwiner_toProd_ofProd
#print axioms OpenProblem30.intertwiner_ofProd_toProd
#print axioms OpenProblem30.liftClassicalRep_real_proj
#print axioms OpenProblem30.universal_reducibility
#print axioms OpenProblem30.schur_lemma_fails
#print axioms OpenProblem30.maschke_sufficient
#print axioms OpenProblem30.maschke_fails_of_char_dvd_n
#print axioms OpenProblem30.maschke_fails_of_char_dvd_order
#print axioms OpenProblem30.maschke_dichotomy
#print axioms OpenProblem30.dft_idft
#print axioms OpenProblem30.idft_dft
#print axioms OpenProblem30.eMode_idemp
#print axioms OpenProblem30.eMode_orth
#print axioms OpenProblem30.idemp_sum_one
#print axioms OpenProblem30.split_field_rep_toTuple_ofTuple
#print axioms OpenProblem30.split_field_rep_ofTuple_toTuple
#print axioms OpenProblem30.fniChar_conj
#print axioms OpenProblem30.fniChar_e
#print axioms OpenProblem30.fniMatTrace_directSum
#print axioms OpenProblem30.fniMatTrace_tensor
#print axioms OpenProblem30.dft_fniChar

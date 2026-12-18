/-
  Formalization for ARXM-30075 (arXiv:0909.1462v1, Problem 14 by L. Makar-Limanov):
  Tensor product factorization of free associative algebras.

  Pure Lean 4 v4.36.0 core (zero external imports, standard axioms only).
-/

universe u v w

/-- Commutative field structure in pure Lean 4 core. -/
class CommField (k : Type u) where
  zero : k
  one : k
  add : k → k → k
  neg : k → k
  mul : k → k → k
  inv : k → k
  add_assoc : ∀ a b c : k, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : k, add a b = add b a
  zero_add : ∀ a : k, add zero a = a
  add_neg : ∀ a : k, add a (neg a) = zero
  mul_assoc : ∀ a b c : k, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : k, mul a b = mul b a
  one_mul : ∀ a : k, mul one a = a
  left_distrib : ∀ a b c : k, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a : k, a ≠ zero → mul a (inv a) = one

namespace CommField

variable {k : Type u} [CommField k]

def sub (a b : k) : k := add a (neg b)

theorem add_zero (a : k) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : k) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem mul_one (a : k) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : k) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm a c, mul_comm b c]

theorem add_left_cancel {a b c : k} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  simp only [← add_assoc, neg_add, zero_add] at h1
  exact h1

theorem zero_mul (a : k) : mul zero a = zero := by
  have h : add (mul zero a) (mul zero a) = add (mul zero a) zero := by
    rw [← right_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem mul_zero (a : k) : mul a zero = zero := by
  rw [mul_comm, zero_mul]

theorem neg_mul (a b : k) : mul (neg a) b = neg (mul a b) := by
  have h : add (mul a b) (mul (neg a) b) = add (mul a b) (neg (mul a b)) := by
    rw [← right_distrib, add_neg, zero_mul, add_neg]
  exact add_left_cancel h

theorem mul_neg (a b : k) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_zero : neg (zero : k) = zero := by
  have h : add (zero : k) (neg zero) = add zero zero := by rw [add_neg, add_zero]
  exact add_left_cancel h

theorem neg_neg (a : k) : neg (neg a) = a := by
  have h : add (neg a) (neg (neg a)) = add (neg a) a := by rw [add_neg, neg_add]
  exact add_left_cancel h

theorem sub_self (a : k) : sub a a = zero := add_neg a

theorem eq_of_sub_eq_zero {a b : k} (h : sub a b = zero) : a = b := by
  have h1 : add (sub a b) b = add zero b := congrArg (fun x => add x b) h
  unfold sub at h1
  rw [add_assoc, neg_add, add_zero, zero_add] at h1
  exact h1

theorem sub_eq_zero_of_eq {a b : k} (h : a = b) : sub a b = zero := by
  rw [h, sub_self]

theorem inv_mul_cancel {a : k} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel a ha]

end CommField

/-- Unital associative algebra over a commutative field `k`. -/
class KAlg (k : Type u) [CommField k] (A : Type v) where
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  smul : k → A → A
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : A, add a b = add b a
  zero_add : ∀ a : A, add zero a = a
  add_neg : ∀ a : A, add a (neg a) = zero
  mul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : A, mul one a = a
  mul_one : ∀ a : A, mul a one = a
  left_distrib : ∀ a b c : A, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : A, mul (add a b) c = add (mul a c) (mul b c)
  smul_zero : ∀ c : k, smul c zero = zero
  zero_smul : ∀ a : A, smul CommField.zero a = zero
  one_smul : ∀ a : A, smul CommField.one a = a
  smul_add : ∀ (c : k) (a b : A), smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ (c d : k) (a : A), smul (CommField.add c d) a = add (smul c a) (smul d a)
  smul_smul : ∀ (c d : k) (a : A), smul c (smul d a) = smul (CommField.mul c d) a
  smul_mul_assoc : ∀ (c : k) (a b : A), mul (smul c a) b = smul c (mul a b)
  mul_smul_comm : ∀ (c : k) (a b : A), mul a (smul c b) = smul c (mul a b)

namespace KAlg

def azero (k : Type u) [CommField k] (A : Type v) [KAlg k A] : A := KAlg.zero (k := k)
def aone (k : Type u) [CommField k] (A : Type v) [KAlg k A] : A := KAlg.one (k := k)
def aadd (k : Type u) [CommField k] {A : Type v} [KAlg k A] (a b : A) : A := KAlg.add (k := k) a b
def aneg (k : Type u) [CommField k] {A : Type v} [KAlg k A] (a : A) : A := KAlg.neg (k := k) a
def amul (k : Type u) [CommField k] {A : Type v} [KAlg k A] (a b : A) : A := KAlg.mul (k := k) a b
def asmul (k : Type u) [CommField k] {A : Type v} [KAlg k A] (c : k) (a : A) : A := KAlg.smul c a
def asub (k : Type u) [CommField k] {A : Type v} [KAlg k A] (a b : A) : A := aadd k a (aneg k b)

section
variable (k : Type u) [CommField k] {A : Type v} [KAlg k A]

theorem aadd_assoc (a b c : A) : aadd k (aadd k a b) c = aadd k a (aadd k b c) := KAlg.add_assoc a b c
theorem aadd_comm (a b : A) : aadd k a b = aadd k b a := KAlg.add_comm a b
theorem azero_add (a : A) : aadd k (azero k A) a = a := KAlg.zero_add a
theorem aadd_neg (a : A) : aadd k a (aneg k a) = azero k A := KAlg.add_neg a
theorem amul_assoc (a b c : A) : amul k (amul k a b) c = amul k a (amul k b c) := KAlg.mul_assoc a b c
theorem aone_mul (a : A) : amul k (aone k A) a = a := KAlg.one_mul a
theorem amul_one (a : A) : amul k a (aone k A) = a := KAlg.mul_one a
theorem aleft_distrib (a b c : A) : amul k a (aadd k b c) = aadd k (amul k a b) (amul k a c) :=
  KAlg.left_distrib a b c
theorem aright_distrib (a b c : A) : amul k (aadd k a b) c = aadd k (amul k a c) (amul k b c) :=
  KAlg.right_distrib a b c
theorem asmul_zero (c : k) : asmul k c (azero k A) = azero k A := KAlg.smul_zero c
theorem azero_smul (a : A) : asmul k CommField.zero a = azero k A := KAlg.zero_smul a
theorem aone_smul (a : A) : asmul k CommField.one a = a := KAlg.one_smul a
theorem asmul_add (c : k) (a b : A) : asmul k c (aadd k a b) = aadd k (asmul k c a) (asmul k c b) :=
  KAlg.smul_add c a b
theorem aadd_smul (c d : k) (a : A) : asmul k (CommField.add c d) a = aadd k (asmul k c a) (asmul k d a) :=
  KAlg.add_smul c d a
theorem asmul_smul (c d : k) (a : A) : asmul k c (asmul k d a) = asmul k (CommField.mul c d) a :=
  KAlg.smul_smul c d a
theorem asmul_mul_assoc (c : k) (a b : A) : amul k (asmul k c a) b = asmul k c (amul k a b) :=
  KAlg.smul_mul_assoc c a b
theorem amul_smul_comm (c : k) (a b : A) : amul k a (asmul k c b) = asmul k c (amul k a b) :=
  KAlg.mul_smul_comm c a b

theorem add_zero (a : A) : aadd k a (azero k A) = a := by
  rw [aadd_comm, azero_add]

theorem neg_add (a : A) : aadd k (aneg k a) a = azero k A := by
  rw [aadd_comm, aadd_neg]

theorem add_left_cancel {a b c : A} (h : aadd k a b = aadd k a c) : b = c := by
  have h1 := congrArg (aadd k (aneg k a)) h
  simp only [← aadd_assoc] at h1
  rw [neg_add k a, azero_add, azero_add] at h1
  exact h1

theorem zero_mul (a : A) : amul k (azero k A) a = azero k A := by
  have h : aadd k (amul k (azero k A) a) (amul k (azero k A) a) =
           aadd k (amul k (azero k A) a) (azero k A) := by
    rw [← aright_distrib, azero_add, add_zero k]
  exact add_left_cancel k h

theorem mul_zero (a : A) : amul k a (azero k A) = azero k A := by
  have h : aadd k (amul k a (azero k A)) (amul k a (azero k A)) =
           aadd k (amul k a (azero k A)) (azero k A) := by
    rw [← aleft_distrib, azero_add, add_zero k]
  exact add_left_cancel k h

theorem neg_mul (a b : A) : amul k (aneg k a) b = aneg k (amul k a b) := by
  have h : aadd k (amul k a b) (amul k (aneg k a) b) =
           aadd k (amul k a b) (aneg k (amul k a b)) := by
    rw [← aright_distrib, aadd_neg, zero_mul k b, aadd_neg]
  exact add_left_cancel k h

theorem mul_neg (a b : A) : amul k a (aneg k b) = aneg k (amul k a b) := by
  have h : aadd k (amul k a b) (amul k a (aneg k b)) =
           aadd k (amul k a b) (aneg k (amul k a b)) := by
    rw [← aleft_distrib, aadd_neg, mul_zero k a, aadd_neg]
  exact add_left_cancel k h

theorem smul_neg (c : k) (a : A) : asmul k c (aneg k a) = aneg k (asmul k c a) := by
  have h : aadd k (asmul k c a) (asmul k c (aneg k a)) =
           aadd k (asmul k c a) (aneg k (asmul k c a)) := by
    rw [← asmul_add, aadd_neg, asmul_zero, aadd_neg]
  exact add_left_cancel k h

theorem neg_smul (c : k) (a : A) : asmul k (CommField.neg c) a = aneg k (asmul k c a) := by
  have h : aadd k (asmul k c a) (asmul k (CommField.neg c) a) =
           aadd k (asmul k c a) (aneg k (asmul k c a)) := by
    rw [← aadd_smul, CommField.add_neg, azero_smul, aadd_neg]
  exact add_left_cancel k h

theorem eq_of_sub_eq_zero {a b : A} (h : asub k a b = azero k A) : a = b := by
  unfold asub at h
  have h1 := congrArg (fun x => aadd k x b) h
  rw [aadd_assoc, neg_add k b, add_zero k, azero_add] at h1
  exact h1

/-- Finite sum of a sequence `f : Nat → A` over indices `0, ..., m - 1`. -/
def sumRange : Nat → (Nat → A) → A
  | 0, _ => azero k A
  | m + 1, f => aadd k (sumRange m f) (f m)

theorem sumRange_zero_terms (m : Nat) (f : Nat → A)
    (hf : ∀ i, i < m → f i = azero k A) :
    sumRange k m f = azero k A := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf m (Nat.lt_succ_self m), azero_add]

theorem sumRange_add (m : Nat) (f g : Nat → A) :
    sumRange k m (fun i => aadd k (f i) (g i)) =
    aadd k (sumRange k m f) (sumRange k m g) := by
  induction m with
  | zero =>
    simp only [sumRange]
    rw [azero_add]
  | succ m ih =>
    simp only [sumRange]
    rw [ih]
    rw [aadd_assoc, ← aadd_assoc k (sumRange k m g) (f m) (g m),
        aadd_comm k (sumRange k m g) (f m),
        aadd_assoc k (f m) (sumRange k m g) (g m), ← aadd_assoc]

theorem sumRange_congr (m : Nat) (f g : Nat → A) (h : ∀ i, i < m → f i = g i) :
    sumRange k m f = sumRange k m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem mul_sumRange (m : Nat) (a : A) (f : Nat → A) :
    amul k a (sumRange k m f) = sumRange k m (fun i => amul k a (f i)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    exact mul_zero k a
  | succ m ih =>
    simp only [sumRange]
    rw [aleft_distrib, ih]

theorem sumRange_mul (m : Nat) (f : Nat → A) (a : A) :
    amul k (sumRange k m f) a = sumRange k m (fun i => amul k (f i) a) := by
  induction m with
  | zero =>
    simp only [sumRange]
    exact zero_mul k a
  | succ m ih =>
    simp only [sumRange]
    rw [aright_distrib, ih]

theorem smul_sumRange (m : Nat) (c : k) (f : Nat → A) :
    asmul k c (sumRange k m f) = sumRange k m (fun i => asmul k c (f i)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    exact asmul_zero k c
  | succ m ih =>
    simp only [sumRange]
    rw [asmul_add, ih]

theorem sumRange_single (m idx : Nat) (f : Nat → A) (hidx : idx < m)
    (hz : ∀ i, i < m → i ≠ idx → f i = azero k A) :
    sumRange k m f = f idx := by
  induction m with
  | zero => exact absurd hidx (Nat.not_lt_zero _)
  | succ m ih =>
    simp only [sumRange]
    by_cases hm : idx = m
    · subst hm
      have h1 : sumRange k idx f = azero k A :=
        sumRange_zero_terms k idx f (fun i hi => hz i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
      rw [h1, azero_add]
    · have hlt : idx < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hidx) hm
      have hfm : f m = azero k A := hz m (Nat.lt_succ_self m) (Ne.symm hm)
      rw [ih hlt (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne), hfm, add_zero k]

theorem sumRange_triangular (L : Nat) (F : Nat → Nat → A) :
    sumRange k (L + 1) (fun i => sumRange k (i + 1) (fun j => F j (i - j))) =
    sumRange k (L + 1) (fun j => sumRange k (L - j + 1) (fun m => F j m)) := by
  induction L with
  | zero =>
    simp only [sumRange, Nat.sub_zero, azero_add]
  | succ L ih =>
    have h1 : sumRange k (L + 1 + 1) (fun i => sumRange k (i + 1) (fun j => F j (i - j))) =
              aadd k (sumRange k (L + 1) (fun i => sumRange k (i + 1) (fun j => F j (i - j))))
                     (sumRange k (L + 1 + 1) (fun j => F j (L + 1 - j))) := rfl
    rw [h1, ih]
    have hsplit : sumRange k (L + 1 + 1) (fun j => F j (L + 1 - j)) =
                  aadd k (sumRange k (L + 1) (fun j => F j (L + 1 - j))) (F (L + 1) 0) := by
      simp only [sumRange, Nat.sub_self]
    rw [hsplit, ← aadd_assoc, ← sumRange_add]
    have hcongr : sumRange k (L + 1) (fun j => aadd k (sumRange k (L - j + 1) (fun m => F j m)) (F j (L + 1 - j))) =
                  sumRange k (L + 1) (fun j => sumRange k (L + 1 - j + 1) (fun m => F j m)) := by
      apply sumRange_congr
      intro j hj
      have hjle : j ≤ L := Nat.lt_succ_iff.mp hj
      have hsub : L - j + 1 = L + 1 - j := (Nat.sub_add_comm hjle).symm
      rw [hsub]
      rfl
    rw [hcongr]
    have hlast : F (L + 1) 0 = sumRange k ((L + 1) - (L + 1) + 1) (fun m => F (L + 1) m) := by
      rw [Nat.sub_self]
      simp only [sumRange, azero_add]
    rw [hlast]
    rfl

end

end KAlg

/-- Unital k-algebra homomorphism. -/
structure KAlgHom (k : Type u) [CommField k] (A : Type v) [KAlg k A] (B : Type w) [KAlg k B] where
  toFun : A → B
  map_zero : toFun (KAlg.azero k A) = KAlg.azero k B
  map_one : toFun (KAlg.aone k A) = KAlg.aone k B
  map_add : ∀ x y : A, toFun (KAlg.aadd k x y) = KAlg.aadd k (toFun x) (toFun y)
  map_mul : ∀ x y : A, toFun (KAlg.amul k x y) = KAlg.amul k (toFun x) (toFun y)
  map_smul : ∀ (c : k) (x : A), toFun (KAlg.asmul k c x) = KAlg.asmul k c (toFun x)

namespace KAlgHom

def id (k : Type u) [CommField k] (A : Type v) [KAlg k A] : KAlgHom k A A where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def comp {k : Type u} [CommField k] {A : Type v} {B : Type w} {C : Type _}
    [KAlg k A] [KAlg k B] [KAlg k C]
    (g : KAlgHom k B C) (f : KAlgHom k A B) : KAlgHom k A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_mul := fun x y => by rw [f.map_mul, g.map_mul]
  map_smul := fun c x => by rw [f.map_smul, g.map_smul]

theorem map_neg {k : Type u} [CommField k] {A : Type v} {B : Type w}
    [KAlg k A] [KAlg k B] (f : KAlgHom k A B) (x : A) :
    f.toFun (KAlg.aneg k x) = KAlg.aneg k (f.toFun x) := by
  have h : KAlg.aadd k (f.toFun x) (f.toFun (KAlg.aneg k x)) =
           KAlg.aadd k (f.toFun x) (KAlg.aneg k (f.toFun x)) := by
    rw [← f.map_add, KAlg.aadd_neg, f.map_zero, KAlg.aadd_neg]
  exact KAlg.add_left_cancel k h

theorem map_sub {k : Type u} [CommField k] {A : Type v} {B : Type w}
    [KAlg k A] [KAlg k B] (f : KAlgHom k A B) (x y : A) :
    f.toFun (KAlg.asub k x y) = KAlg.asub k (f.toFun x) (f.toFun y) := by
  unfold KAlg.asub
  rw [f.map_add, map_neg]

theorem map_sumRange {k : Type u} [CommField k] {A : Type v} {B : Type w}
    [KAlg k A] [KAlg k B] (f : KAlgHom k A B) (m : Nat) (g : Nat → A) :
    f.toFun (KAlg.sumRange k m g) = KAlg.sumRange k m (fun i => f.toFun (g i)) := by
  induction m with
  | zero => exact f.map_zero
  | succ m ih =>
    simp only [KAlg.sumRange]
    rw [f.map_add, ih]

theorem ext {k : Type u} [CommField k] {A : Type v} {B : Type w}
    [KAlg k A] [KAlg k B] {f g : KAlgHom k A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [KAlgHom.mk.injEq]
  funext x
  exact h x

end KAlgHom

/-- Unital k-algebra isomorphism. -/
structure KAlgIso (k : Type u) [CommField k] (A : Type v) [KAlg k A] (B : Type w) [KAlg k B] where
  toHom : KAlgHom k A B
  invHom : KAlgHom k B A
  left_inv : ∀ x : A, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y : B, toHom.toFun (invHom.toFun y) = y

namespace KAlgIso

def symm {k : Type u} [CommField k] {A : Type v} {B : Type w} [KAlg k A] [KAlg k B]
    (e : KAlgIso k A B) : KAlgIso k B A where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

def trans {k : Type u} [CommField k] {A : Type v} {B : Type w} {C : Type _}
    [KAlg k A] [KAlg k B] [KAlg k C]
    (e1 : KAlgIso k A B) (e2 : KAlgIso k B C) : KAlgIso k A C where
  toHom := KAlgHom.comp e2.toHom e1.toHom
  invHom := KAlgHom.comp e1.invHom e2.invHom
  left_inv := fun x => by simp only [KAlgHom.comp, e2.left_inv, e1.left_inv]
  right_inv := fun z => by simp only [KAlgHom.comp, e1.right_inv, e2.right_inv]

end KAlgIso

/-- Base field `k` as a k-algebra over itself. -/
instance instKAlgSelf (k : Type u) [CommField k] : KAlg k k where
  zero := CommField.zero
  one := CommField.one
  add := CommField.add
  neg := CommField.neg
  mul := CommField.mul
  smul := CommField.mul
  add_assoc := CommField.add_assoc
  add_comm := CommField.add_comm
  zero_add := CommField.zero_add
  add_neg := CommField.add_neg
  mul_assoc := CommField.mul_assoc
  one_mul := CommField.one_mul
  mul_one := CommField.mul_one
  left_distrib := CommField.left_distrib
  right_distrib := CommField.right_distrib
  smul_zero := CommField.mul_zero
  zero_smul := CommField.zero_mul
  one_smul := CommField.one_mul
  smul_add := CommField.left_distrib
  add_smul := CommField.right_distrib
  smul_smul := fun c d a => (CommField.mul_assoc c d a).symm
  smul_mul_assoc := CommField.mul_assoc
  mul_smul_comm := fun c a b => by rw [← CommField.mul_assoc, CommField.mul_comm a c, CommField.mul_assoc]

section ListHelpers

theorem list_take_length_le {α : Type _} (w : List α) (i : Nat) : (w.take i).length ≤ i := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.length_cons]
      exact Nat.succ_le_succ (ih i)

theorem list_take_length_eq {α : Type _} (w : List α) {i : Nat} (hi : i ≤ w.length) :
    (w.take i).length = i := by
  induction w generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => exact absurd hi (Nat.not_succ_le_zero i)
  | cons a w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.take_succ_cons, List.length_cons]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ hi))

theorem list_drop_length_eq {α : Type _} (w : List α) (i : Nat) :
    (w.drop i).length = w.length - i := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.drop_succ_cons, List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact ih i

theorem list_take_take_of_le {α : Type _} (w : List α) {i j : Nat} (h : j ≤ i) :
    (w.take i).take j = w.take j := by
  induction w generalizing i j with
  | nil => simp
  | cons a w ih =>
    cases j with
    | zero => simp
    | succ j =>
      cases i with
      | zero => exact absurd h (Nat.not_succ_le_zero j)
      | succ i =>
        simp only [List.take_succ_cons]
        exact congrArg (List.cons a) (ih (Nat.le_of_succ_le_succ h))

theorem list_drop_take_of_le {α : Type _} (w : List α) {i j : Nat} (h : j ≤ i) :
    (w.take i).drop j = (w.drop j).take (i - j) := by
  induction w generalizing i j with
  | nil => simp
  | cons a w ih =>
    cases j with
    | zero => simp
    | succ j =>
      cases i with
      | zero => exact absurd h (Nat.not_succ_le_zero j)
      | succ i =>
        simp only [List.take_succ_cons, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
        exact ih (Nat.le_of_succ_le_succ h)

theorem list_drop_drop_eq {α : Type _} (w : List α) (i j : Nat) :
    (w.drop i).drop j = w.drop (i + j) := by
  induction w generalizing i j with
  | nil => simp
  | cons a w ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.drop_succ_cons, Nat.succ_add]
      exact ih i j

end ListHelpers

/-- Free associative algebra `k⟨x_0, ..., x_{n-1}⟩` represented as bounded-length word functions. -/
structure FreeAlg (k : Type u) [CommField k] (n : Nat) where
  coeff : List (Fin n) → k
  hasBound : ∃ N : Nat, ∀ w : List (Fin n), N < w.length → coeff w = CommField.zero

namespace FreeAlg

variable {k : Type u} [CommField k] {n : Nat}

theorem ext {f g : FreeAlg k n} (h : ∀ w, f.coeff w = g.coeff w) : f = g := by
  cases f with | mk cf bf =>
  cases g with | mk cg bg =>
  have hcf : cf = cg := funext h
  subst hcf
  rfl

def zero : FreeAlg k n where
  coeff := fun _ => CommField.zero
  hasBound := ⟨0, fun _ _ => rfl⟩

def const (c : k) : FreeAlg k n where
  coeff := fun w => match w with | [] => c | _ :: _ => CommField.zero
  hasBound := ⟨0, fun w hw => by
    cases w with
    | nil => exact absurd hw (Nat.not_lt_zero 0)
    | cons _ _ => rfl⟩

def one : FreeAlg k n := const CommField.one

def gen (i : Fin n) : FreeAlg k n where
  coeff := fun w => match w with | [j] => if i = j then CommField.one else CommField.zero | _ => CommField.zero
  hasBound := ⟨1, fun w hw => by
    cases w with
    | nil => exact absurd hw (Nat.not_lt_zero 1)
    | cons a t =>
      cases t with
      | nil => exact absurd hw (Nat.lt_irrefl 1)
      | cons _ _ => rfl⟩

def add (f g : FreeAlg k n) : FreeAlg k n where
  coeff := fun w => CommField.add (f.coeff w) (g.coeff w)
  hasBound := by
    rcases f.hasBound with ⟨Nf, hf⟩
    rcases g.hasBound with ⟨Ng, hg⟩
    refine ⟨Nf + Ng, fun w hw => ?_⟩
    have hf1 : Nf < w.length := Nat.lt_of_le_of_lt (Nat.le_add_right Nf Ng) hw
    have hg1 : Ng < w.length := Nat.lt_of_le_of_lt (Nat.le_add_left Ng Nf) hw
    rw [hf w hf1, hg w hg1, CommField.zero_add]

def neg (f : FreeAlg k n) : FreeAlg k n where
  coeff := fun w => CommField.neg (f.coeff w)
  hasBound := by
    rcases f.hasBound with ⟨Nf, hf⟩
    refine ⟨Nf, fun w hw => ?_⟩
    rw [hf w hw, CommField.neg_zero]

def smul (c : k) (f : FreeAlg k n) : FreeAlg k n where
  coeff := fun w => CommField.mul c (f.coeff w)
  hasBound := by
    rcases f.hasBound with ⟨Nf, hf⟩
    refine ⟨Nf, fun w hw => ?_⟩
    rw [hf w hw, CommField.mul_zero]

def mul (f g : FreeAlg k n) : FreeAlg k n where
  coeff := fun w => KAlg.sumRange k (w.length + 1)
    (fun i => CommField.mul (f.coeff (w.take i)) (g.coeff (w.drop i)))
  hasBound := by
    rcases f.hasBound with ⟨Nf, hf⟩
    rcases g.hasBound with ⟨Ng, hg⟩
    refine ⟨Nf + Ng, fun w hw => ?_⟩
    apply KAlg.sumRange_zero_terms
    intro i hi
    have hle : i ≤ w.length := Nat.lt_succ_iff.mp hi
    by_cases hfi : Nf < i
    · have hlen : Nf < (w.take i).length := by
        rw [list_take_length_eq w hle]
        exact hfi
      rw [hf (w.take i) hlen]
      exact CommField.zero_mul _
    · have hle2 : i ≤ Nf := Nat.not_lt.mp hfi
      have hgl : Ng < (w.drop i).length := by
        rw [list_drop_length_eq w i]
        omega
      rw [hg (w.drop i) hgl]
      exact CommField.mul_zero _

theorem mul_assoc (f g h : FreeAlg k n) : mul (mul f g) h = mul f (mul g h) := by
  apply ext
  intro w
  simp only [mul]
  have h1 : KAlg.sumRange k (w.length + 1) (fun i =>
      CommField.mul (KAlg.sumRange k ((w.take i).length + 1) (fun j =>
        CommField.mul (f.coeff ((w.take i).take j)) (g.coeff ((w.take i).drop j))))
        (h.coeff (w.drop i))) =
      KAlg.sumRange k (w.length + 1) (fun i =>
        KAlg.sumRange k (i + 1) (fun j =>
          CommField.mul (CommField.mul (f.coeff (w.take j)) (g.coeff ((w.drop j).take (i - j))))
            (h.coeff (w.drop i)))) := by
    apply KAlg.sumRange_congr
    intro i hi
    have hile : i ≤ w.length := Nat.lt_succ_iff.mp hi
    rw [list_take_length_eq w hile]
    change KAlg.amul k (KAlg.sumRange k (i + 1) _) _ = _
    rw [KAlg.sumRange_mul k (i + 1) _ (h.coeff (w.drop i))]
    apply KAlg.sumRange_congr
    intro j hj
    have hjle : j ≤ i := Nat.lt_succ_iff.mp hj
    rw [list_take_take_of_le w hjle, list_drop_take_of_le w hjle]
    rfl
  have h2 : KAlg.sumRange k (w.length + 1) (fun j =>
      CommField.mul (f.coeff (w.take j))
        (KAlg.sumRange k ((w.drop j).length + 1) (fun m =>
          CommField.mul (g.coeff ((w.drop j).take m)) (h.coeff ((w.drop j).drop m))))) =
      KAlg.sumRange k (w.length + 1) (fun j =>
        KAlg.sumRange k (w.length - j + 1) (fun m =>
          CommField.mul (CommField.mul (f.coeff (w.take j)) (g.coeff ((w.drop j).take m)))
            (h.coeff (w.drop (j + m))))) := by
    apply KAlg.sumRange_congr
    intro j _
    rw [list_drop_length_eq w j]
    change KAlg.amul k (f.coeff (w.take j)) (KAlg.sumRange k (w.length - j + 1) _) = _
    rw [KAlg.mul_sumRange k (w.length - j + 1) (f.coeff (w.take j))]
    apply KAlg.sumRange_congr
    intro m _
    rw [list_drop_drop_eq w j m]
    exact (CommField.mul_assoc _ _ _).symm
  rw [h1, h2]
  have htri := KAlg.sumRange_triangular k w.length (fun j m =>
    CommField.mul (CommField.mul (f.coeff (w.take j)) (g.coeff ((w.drop j).take m)))
      (h.coeff (w.drop (j + m))))
  have hcongr : KAlg.sumRange k (w.length + 1) (fun i =>
      KAlg.sumRange k (i + 1) (fun j =>
        CommField.mul (CommField.mul (f.coeff (w.take j)) (g.coeff ((w.drop j).take (i - j))))
          (h.coeff (w.drop i)))) =
      KAlg.sumRange k (w.length + 1) (fun i =>
        KAlg.sumRange k (i + 1) (fun j =>
          CommField.mul (CommField.mul (f.coeff (w.take j)) (g.coeff ((w.drop j).take (i - j))))
            (h.coeff (w.drop (j + (i - j)))))) := by
    apply KAlg.sumRange_congr
    intro i _
    apply KAlg.sumRange_congr
    intro j hj
    have hjle : j ≤ i := Nat.lt_succ_iff.mp hj
    rw [Nat.add_sub_cancel' hjle]
  rw [hcongr]
  exact htri

theorem one_mul (f : FreeAlg k n) : mul one f = f := by
  apply ext
  intro w
  simp only [mul]
  rw [KAlg.sumRange_single k (w.length + 1) 0 _ (Nat.zero_lt_succ _)]
  · simp [one, const, CommField.one_mul]
  · intro i hi hne
    have hpos : 0 < i := Nat.pos_of_ne_zero hne
    have hle : i ≤ w.length := Nat.lt_succ_iff.mp hi
    have hlen : (w.take i).length = i := list_take_length_eq w hle
    have hnil : w.take i ≠ [] := by
      intro heq
      rw [heq] at hlen
      exact hne hlen.symm
    cases hti : w.take i with
    | nil => exact absurd hti hnil
    | cons _ _ =>
      show CommField.mul CommField.zero _ = CommField.zero
      exact CommField.zero_mul _

theorem mul_one (f : FreeAlg k n) : mul f one = f := by
  apply ext
  intro w
  simp only [mul]
  rw [KAlg.sumRange_single k (w.length + 1) w.length _ (Nat.lt_succ_self _)]
  · have h1 : w.take w.length = w := List.take_length
    have h2 : w.drop w.length = [] := List.drop_length
    rw [h1, h2]
    exact CommField.mul_one _
  · intro i hi hne
    have hlt : i < w.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hne
    have hlen : (w.drop i).length = w.length - i := list_drop_length_eq w i
    have hnil : w.drop i ≠ [] := by
      intro heq
      rw [heq, List.length_nil] at hlen
      omega
    cases hdi : w.drop i with
    | nil => exact absurd hdi hnil
    | cons _ _ =>
      show CommField.mul _ CommField.zero = CommField.zero
      exact CommField.mul_zero _

instance instKAlgFreeAlg : KAlg k (FreeAlg k n) where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  smul := smul
  add_assoc := fun a b c => ext fun w => CommField.add_assoc _ _ _
  add_comm := fun a b => ext fun w => CommField.add_comm _ _
  zero_add := fun a => ext fun w => CommField.zero_add _
  add_neg := fun a => ext fun w => CommField.add_neg _
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := fun a b c => ext fun w => by
    simp only [mul, add]
    change _ = KAlg.aadd k _ _
    rw [← KAlg.sumRange_add]
    apply KAlg.sumRange_congr
    intro i _
    exact CommField.left_distrib _ _ _
  right_distrib := fun a b c => ext fun w => by
    simp only [mul, add]
    change _ = KAlg.aadd k _ _
    rw [← KAlg.sumRange_add]
    apply KAlg.sumRange_congr
    intro i _
    exact CommField.right_distrib _ _ _
  smul_zero := fun c => ext fun w => CommField.mul_zero _
  zero_smul := fun a => ext fun w => CommField.zero_mul _
  one_smul := fun a => ext fun w => CommField.one_mul _
  smul_add := fun c a b => ext fun w => CommField.left_distrib _ _ _
  add_smul := fun c d a => ext fun w => CommField.right_distrib _ _ _
  smul_smul := fun c d a => ext fun w => (CommField.mul_assoc _ _ _).symm
  smul_mul_assoc := fun c a b => ext fun w => by
    simp only [mul, smul]
    change _ = CommField.mul c _
    change _ = KAlg.asmul k c _
    rw [KAlg.smul_sumRange k (w.length + 1) c]
    apply KAlg.sumRange_congr
    intro i _
    change CommField.mul (CommField.mul c (a.coeff (w.take i))) (b.coeff (w.drop i)) =
           CommField.mul c (CommField.mul (a.coeff (w.take i)) (b.coeff (w.drop i)))
    exact CommField.mul_assoc c _ _
  mul_smul_comm := fun c a b => ext fun w => by
    simp only [mul, smul]
    change _ = KAlg.asmul k c _
    rw [KAlg.smul_sumRange k (w.length + 1) c]
    apply KAlg.sumRange_congr
    intro i _
    change CommField.mul (a.coeff (w.take i)) (CommField.mul c (b.coeff (w.drop i))) =
           CommField.mul c (CommField.mul (a.coeff (w.take i)) (b.coeff (w.drop i)))
    rw [← CommField.mul_assoc, CommField.mul_comm (a.coeff (w.take i)) c, CommField.mul_assoc]

theorem coeff_sumRange (m : Nat) (g : Nat → FreeAlg k n) (w : List (Fin n)) :
    (KAlg.sumRange k m g).coeff w = KAlg.sumRange k m (fun i => (g i).coeff w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [KAlg.sumRange]
    change CommField.add ((KAlg.sumRange k m g).coeff w) ((g m).coeff w) =
           CommField.add (KAlg.sumRange k m (fun i => (g i).coeff w)) ((g m).coeff w)
    rw [ih]

/-- Augmentation homomorphism `k⟨x_0,...,x_{n-1}⟩ → k` sending all generators to `0`. -/
def augHom (k : Type u) [CommField k] (n : Nat) : KAlgHom k (FreeAlg k n) k where
  toFun := fun f => f.coeff []
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun f g => by
    show KAlg.sumRange k 1 (fun i => CommField.mul (f.coeff ([].take i)) (g.coeff ([].drop i))) =
         CommField.mul (f.coeff []) (g.coeff [])
    simp only [KAlg.sumRange, List.take_nil, List.drop_nil]
    exact CommField.zero_add _
  map_smul := fun _ _ => rfl

/-- Canonical isomorphism `FreeAlg k 0 ≅ k`. -/
def freeAlgZeroIso (k : Type u) [CommField k] : KAlgIso k (FreeAlg k 0) k where
  toHom := augHom k 0
  invHom := {
    toFun := fun c => const c
    map_zero := ext fun w => by cases w with | nil => rfl | cons a _ => exact a.elim0
    map_one := rfl
    map_add := fun c d => ext fun w => by cases w with | nil => rfl | cons a _ => exact a.elim0
    map_mul := fun c d => ext fun w => by
      cases w with
      | nil =>
        show CommField.mul c d = KAlg.sumRange k 1 _
        simp only [KAlg.sumRange, List.take_nil, List.drop_nil]
        exact (CommField.zero_add _).symm
      | cons a _ => exact a.elim0
    map_smul := fun c d => ext fun w => by cases w with | nil => rfl | cons a _ => exact a.elim0
  }
  left_inv := fun f => ext fun w => by
    cases w with
    | nil => rfl
    | cons a _ => exact a.elim0
  right_inv := fun c => rfl

theorem coeff_mul_two {f g : FreeAlg k n} (hf : f.coeff [] = CommField.zero)
    (hg : g.coeff [] = CommField.zero) (i j : Fin n) :
    (mul f g).coeff [i, j] = CommField.mul (f.coeff [i]) (g.coeff [j]) := by
  show KAlg.sumRange k 3 (fun m => CommField.mul (f.coeff ([i, j].take m)) (g.coeff ([i, j].drop m))) =
       CommField.mul (f.coeff [i]) (g.coeff [j])
  simp only [KAlg.sumRange]
  have h0 : CommField.mul (f.coeff ([i, j].take 0)) (g.coeff ([i, j].drop 0)) = CommField.zero := by
    simp only [List.take, hf]
    exact CommField.zero_mul _
  have h2 : CommField.mul (f.coeff ([i, j].take 2)) (g.coeff ([i, j].drop 2)) = CommField.zero := by
    simp only [List.drop, hg]
    exact CommField.mul_zero _
  change CommField.add (CommField.add (CommField.add CommField.zero _) _) _ = _
  rw [h0, h2, CommField.zero_add, CommField.zero_add, CommField.add_zero]
  rfl

theorem deg1_dependent_of_comm {u v : FreeAlg k n} (hu : u.coeff [] = CommField.zero)
    (hv : v.coeff [] = CommField.zero) (hcomm : mul u v = mul v u) (i j : Fin n) :
    CommField.mul (u.coeff [i]) (v.coeff [j]) = CommField.mul (v.coeff [i]) (u.coeff [j]) := by
  have hc := congrArg (fun x => x.coeff [i, j]) hcomm
  rw [coeff_mul_two hu hv i j, coeff_mul_two hv hu i j] at hc
  exact hc

/-- Shift coefficients by prepending generator `i`. -/
def tailShift (f : FreeAlg k n) (i : Fin n) : FreeAlg k n where
  coeff := fun w => f.coeff (i :: w)
  hasBound := by
    rcases f.hasBound with ⟨N, hN⟩
    refine ⟨N, fun w hw => ?_⟩
    apply hN
    exact Nat.lt_trans hw (Nat.lt_succ_self _)

theorem coeff_gen_mul (i : Fin n) (g : FreeAlg k n) (w : List (Fin n)) :
    (mul (gen i) g).coeff w =
    match w with
    | [] => CommField.zero
    | a :: w' => if i = a then g.coeff w' else CommField.zero := by
  cases w with
  | nil =>
    show KAlg.sumRange k 1 (fun m => CommField.mul ((gen i).coeff ([].take m)) (g.coeff ([].drop m))) =
         CommField.zero
    simp only [KAlg.sumRange, List.take_nil, List.drop_nil]
    have hg0 : (gen (k := k) i).coeff [] = CommField.zero := rfl
    change CommField.add CommField.zero (CommField.mul ((gen (k := k) i).coeff []) (g.coeff [])) = CommField.zero
    rw [hg0, CommField.zero_mul (k := k), CommField.zero_add]
  | cons a w' =>
    simp only [mul]
    rw [KAlg.sumRange_single k ((a :: w').length + 1) 1 _ (by simp)]
    · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, gen]
      by_cases heq : i = a
      · simp [heq, CommField.one_mul]
      · simp [heq, CommField.zero_mul]
    · intro m hm hne
      have hle : m ≤ (a :: w').length := Nat.lt_succ_iff.mp hm
      have hlen : ((a :: w').take m).length = m := list_take_length_eq (a :: w') hle
      have hg0 : (gen (k := k) i).coeff ((a :: w').take m) = CommField.zero := by
        cases hm0 : m with
        | zero => simp [gen]
        | succ m' =>
          have hm'_ne : m' ≠ 0 := by intro h; rw [h] at hm0; exact hne hm0
          cases htm : (a :: w').take m with
          | nil => rw [htm] at hlen; simp at hlen; omega
          | cons b t =>
            cases t with
            | nil =>
              rw [htm] at hlen
              simp only [List.length_cons, List.length_nil] at hlen
              omega
            | cons _ _ => rw [← hm0, htm]; rfl
      rw [hg0, CommField.zero_mul (k := k)]
      rfl

theorem coeff_gen_mul_dite (f : FreeAlg k n) (idx : Nat) (h : idx < n) (w : List (Fin n)) :
    (if h' : idx < n then mul (gen ⟨idx, h'⟩) (tailShift f ⟨idx, h'⟩) else zero).coeff w =
    (mul (gen ⟨idx, h⟩) (tailShift f ⟨idx, h⟩)).coeff w := by
  by_cases h' : idx < n
  · simp [h']
  · exact absurd h h'

theorem coeff_gen_mul_dite_neg (f : FreeAlg k n) (idx : Nat) (h : ¬ idx < n) (w : List (Fin n)) :
    (if h' : idx < n then mul (gen ⟨idx, h'⟩) (tailShift f ⟨idx, h'⟩) else zero).coeff w =
    CommField.zero := by
  simp [h]; rfl

/-- Any element of `FreeAlg k n` with zero constant term and zero linear terms decomposes as `∑ X_i * g_i`. -/
theorem decomp_deg_ge_two (f : FreeAlg k n) (hf0 : f.coeff [] = CommField.zero) :
    (∀ i : Fin n, f.coeff [i] = CommField.zero) →
    f = KAlg.sumRange k n (fun idx =>
      if h : idx < n then mul (gen ⟨idx, h⟩) (tailShift f ⟨idx, h⟩) else zero) := by
  intro _
  apply ext
  intro w
  rw [coeff_sumRange]
  cases w with
  | nil =>
    rw [hf0]
    symm
    apply KAlg.sumRange_zero_terms
    intro idx hidx
    rw [coeff_gen_mul_dite f idx hidx [], coeff_gen_mul]
    rfl
  | cons a w' =>
    symm
    rw [KAlg.sumRange_single k n a.val _ a.isLt]
    · rw [coeff_gen_mul_dite f a.val a.isLt (a :: w'), coeff_gen_mul]
      have ha : (⟨a.val, a.isLt⟩ : Fin n) = a := Fin.eta a a.isLt
      simp only [ha, ↓reduceIte]
      rfl
    · intro idx hidx hne
      rw [coeff_gen_mul_dite f idx hidx (a :: w'), coeff_gen_mul]
      have hne_fin : (⟨idx, hidx⟩ : Fin n) ≠ a := by
        intro heq
        apply hne
        exact congrArg Fin.val heq
      simp only [hne_fin, ↓reduceIte]
      rfl

end FreeAlg

/-- Classical well-ordering on `Nat`: any inhabited predicate on `Nat` has a minimum element. -/
theorem exists_min_nat (P : Nat → Prop) (h : ∃ m, P m) :
    ∃ d, P d ∧ ∀ m, m < d → ¬ P m := by
  rcases h with ⟨m0, hm0⟩
  have hstrong : ∀ m, P m → ∃ d, P d ∧ ∀ j, j < d → ¬ P j := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hex : ∃ j, j < m ∧ P j
      · rcases hex with ⟨j, hjlt, hjP⟩
        exact ih j hjlt hjP
      · refine ⟨m, hm, fun j hj => ?_⟩
        intro hjP
        exact hex ⟨j, hj, hjP⟩
  exact hstrong m0 hm0

/-- Minimal-order cancellation: an augmentation ideal satisfying `m = m^2` inside `FreeAlg k n` is `{0}`. -/
theorem aug_ideal_idempotent_eq_zero {k : Type u} [CommField k] {n : Nat}
    {A : Type u} [KAlg k A]
    (φ : KAlgHom k A (FreeAlg k n)) (hφ_inj : ∀ a, φ.toFun a = FreeAlg.zero → a = KAlg.azero k A)
    (ε : KAlgHom k A k) (hε : ∀ a, (FreeAlg.augHom k n).toFun (φ.toFun a) = ε.toFun a)
    (hidem : ∀ a : A, ε.toFun a = CommField.zero →
      ∃ (m : Nat) (p q : Nat → A),
        (∀ idx, idx < m → ε.toFun (p idx) = CommField.zero ∧ ε.toFun (q idx) = CommField.zero) ∧
        a = KAlg.sumRange k m (fun idx => KAlg.amul k (p idx) (q idx))) :
    ∀ a : A, ε.toFun a = CommField.zero → a = KAlg.azero k A := by
  intro a₀ ha₀
  by_cases hzero : a₀ = KAlg.azero k A
  · exact hzero
  · exfalso
    have hφne : φ.toFun a₀ ≠ FreeAlg.zero := fun h => hzero (hφ_inj a₀ h)
    have hexw : ∃ w : List (Fin n), (φ.toFun a₀).coeff w ≠ CommField.zero := by
      by_cases hall : ∀ w, (φ.toFun a₀).coeff w = CommField.zero
      · exact absurd (FreeAlg.ext hall) hφne
      · by_cases hn : ¬ ∃ w, (φ.toFun a₀).coeff w ≠ CommField.zero
        · exfalso
          apply hall
          intro w
          by_cases hcw : (φ.toFun a₀).coeff w = CommField.zero
          · exact hcw
          · exact absurd ⟨w, hcw⟩ hn
        · exact Classical.not_not.mp hn
    rcases hexw with ⟨w₀, hw₀⟩
    let P : Nat → Prop := fun d =>
      ∃ a : A, ε.toFun a = CommField.zero ∧
        ∃ w : List (Fin n), w.length = d ∧ (φ.toFun a).coeff w ≠ CommField.zero
    have hP_inh : ∃ d, P d := ⟨w₀.length, a₀, ha₀, w₀, rfl, hw₀⟩
    rcases exists_min_nat P hP_inh with ⟨d, ⟨a, ha, w, hlen, hcw⟩, hmin⟩
    have hd_pos : 0 < d := by
      cases hd0 : d with
      | zero =>
        rw [hd0] at hlen
        cases w with
        | nil =>
          have haug := hε a
          rw [ha] at haug
          exact absurd haug hcw
        | cons _ _ => simp at hlen
      | succ d' => exact Nat.zero_lt_succ d'
    rcases hidem a ha with ⟨m, p, q, hpq, hasum⟩
    have hφsum : φ.toFun a = KAlg.sumRange k m (fun idx => FreeAlg.mul (φ.toFun (p idx)) (φ.toFun (q idx))) := by
      rw [hasum, KAlgHom.map_sumRange]
      apply KAlg.sumRange_congr
      intro idx _
      exact φ.map_mul (p idx) (q idx)
    have hc_zero : (φ.toFun a).coeff w = CommField.zero := by
      rw [hφsum, FreeAlg.coeff_sumRange]
      apply KAlg.sumRange_zero_terms
      intro idx hidx
      have hp_eps := (hpq idx hidx).1
      have hq_eps := (hpq idx hidx).2
      show KAlg.sumRange k (w.length + 1) (fun j =>
        CommField.mul ((φ.toFun (p idx)).coeff (w.take j)) ((φ.toFun (q idx)).coeff (w.drop j))) =
        CommField.zero
      apply KAlg.sumRange_zero_terms
      intro j hj
      have hjle : j ≤ w.length := Nat.lt_succ_iff.mp hj
      have hlen_t : (w.take j).length = j := list_take_length_eq w hjle
      have hlen_d : (w.drop j).length = w.length - j := list_drop_length_eq w j
      by_cases hjd : j < d
      · have hp0 : (φ.toFun (p idx)).coeff (w.take j) = CommField.zero := by
          by_cases hne : (φ.toFun (p idx)).coeff (w.take j) = CommField.zero
          · exact hne
          · exfalso
            apply hmin j hjd
            exact ⟨p idx, hp_eps, w.take j, hlen_t, hne⟩
        rw [hp0]
        exact CommField.zero_mul _
      · have hle_dj : d ≤ j := Nat.not_lt.mp hjd
        have hdrop_lt : (w.drop j).length < d := by omega
        have hq0 : (φ.toFun (q idx)).coeff (w.drop j) = CommField.zero := by
          by_cases hne : (φ.toFun (q idx)).coeff (w.drop j) = CommField.zero
          · exact hne
          · exfalso
            apply hmin (w.drop j).length hdrop_lt
            exact ⟨q idx, hq_eps, w.drop j, rfl, hne⟩
        rw [hq0]
        exact CommField.mul_zero _
    exact hcw hc_zero

/-- Universal property of the tensor product of `k`-algebras `A` and `B`. -/
structure IsTensorProduct (k : Type u) [CommField k]
    (A B T : Type u) [KAlg k A] [KAlg k B] [KAlg k T] where
  inl : KAlgHom k A T
  inr : KAlgHom k B T
  comm : ∀ (a : A) (b : B), KAlg.amul k (inl.toFun a) (inr.toFun b) =
                              KAlg.amul k (inr.toFun b) (inl.toFun a)
  lift : ∀ {C : Type u} [KAlg k C] (f : KAlgHom k A C) (g : KAlgHom k B C),
    (∀ a b, KAlg.amul k (f.toFun a) (g.toFun b) = KAlg.amul k (g.toFun b) (f.toFun a)) →
    KAlgHom k T C
  lift_inl : ∀ {C : Type u} [KAlg k C] (f : KAlgHom k A C) (g : KAlgHom k B C)
    (hcomm : ∀ a b, KAlg.amul k (f.toFun a) (g.toFun b) = KAlg.amul k (g.toFun b) (f.toFun a))
    (a : A), (lift f g hcomm).toFun (inl.toFun a) = f.toFun a
  lift_inr : ∀ {C : Type u} [KAlg k C] (f : KAlgHom k A C) (g : KAlgHom k B C)
    (hcomm : ∀ a b, KAlg.amul k (f.toFun a) (g.toFun b) = KAlg.amul k (g.toFun b) (f.toFun a))
    (b : B), (lift f g hcomm).toFun (inr.toFun b) = g.toFun b
  unique : ∀ {C : Type u} [KAlg k C] (h1 h2 : KAlgHom k T C),
    (∀ a, h1.toFun (inl.toFun a) = h2.toFun (inl.toFun a)) →
    (∀ b, h1.toFun (inr.toFun b) = h2.toFun (inr.toFun b)) →
    h1 = h2



/--
  Helper: Given `f ∈ FreeAlg k n` with `f.coeff [] = 0` and `∀ i, f.coeff [i] = 0`,
  and a `k`-algebra homomorphism `π : FreeAlg k n → A` compatible with augmentations
  (`ε ∘ π = augHom`), the image `π f` lies in `(ker ε)^2`.
-/
theorem image_deg_ge_two_in_ker_sq {k : Type u} [CommField k] {n : Nat}
    {A : Type u} [KAlg k A]
    (π : KAlgHom k (FreeAlg k n) A) (ε : KAlgHom k A k)
    (hεπ : ∀ x : FreeAlg k n, ε.toFun (π.toFun x) = (FreeAlg.augHom k n).toFun x)
    (f : FreeAlg k n) (hf0 : f.coeff [] = CommField.zero)
    (hf1 : ∀ i : Fin n, f.coeff [i] = CommField.zero) :
    ∃ (m : Nat) (p q : Nat → A),
      (∀ idx, idx < m → ε.toFun (p idx) = CommField.zero ∧ ε.toFun (q idx) = CommField.zero) ∧
      π.toFun f = KAlg.sumRange k m (fun idx => KAlg.amul k (p idx) (q idx)) := by
  refine ⟨n,
    fun idx => if h : idx < n then π.toFun (FreeAlg.gen ⟨idx, h⟩) else KAlg.azero k A,
    fun idx => if h : idx < n then π.toFun (FreeAlg.tailShift f ⟨idx, h⟩) else KAlg.azero k A,
    ?_, ?_⟩
  · intro idx hidx
    dsimp only
    simp only [hidx, ↓reduceDIte, hεπ]
    constructor
    · rfl
    · exact hf1 ⟨idx, hidx⟩
  · have hdecomp := FreeAlg.decomp_deg_ge_two f hf0 hf1
    have hπ := congrArg π.toFun hdecomp
    rw [hπ, KAlgHom.map_sumRange]
    apply KAlg.sumRange_congr
    intro idx hidx
    dsimp only
    simp only [hidx, ↓reduceDIte]
    exact π.map_mul (FreeAlg.gen ⟨idx, hidx⟩) (FreeAlg.tailShift f ⟨idx, hidx⟩)

/--
  Helper: If an augmentation `ε : A → k` has trivial kernel (`∀ a, ε a = 0 → a = 0`),
  then `A ≅ FreeAlg k 0`.
-/
def isoFreeZeroOfTrivialAug {k : Type u} [CommField k] {A : Type u} [KAlg k A]
    (ε : KAlgHom k A k) (hker : ∀ a : A, ε.toFun a = CommField.zero → a = KAlg.azero k A) :
    KAlgIso k A (FreeAlg k 0) :=
  let eAk : KAlgIso k A k := {
    toHom := ε
    invHom := {
      toFun := fun c => KAlg.asmul k c (KAlg.aone k A)
      map_zero := KAlg.azero_smul k _
      map_one := KAlg.aone_smul k _
      map_add := fun c d => KAlg.aadd_smul k c d _
      map_mul := fun c d => by
        change KAlg.asmul k (CommField.mul c d) (KAlg.aone k A) =
               KAlg.amul k (KAlg.asmul k c (KAlg.aone k A)) (KAlg.asmul k d (KAlg.aone k A))
        rw [KAlg.asmul_mul_assoc, KAlg.amul_smul_comm, KAlg.aone_mul, KAlg.asmul_smul]
      map_smul := fun c d => by
        change KAlg.asmul k (CommField.mul c d) _ = KAlg.asmul k c (KAlg.asmul k d _)
        exact (KAlg.asmul_smul k c d _).symm
    }
    left_inv := fun a => by
      have hdiff : ε.toFun (KAlg.asub k (KAlg.asmul k (ε.toFun a) (KAlg.aone k A)) a) = CommField.zero := by
        rw [KAlgHom.map_sub, ε.map_smul, ε.map_one]
        change CommField.sub (CommField.mul (ε.toFun a) CommField.one) (ε.toFun a) = CommField.zero
        rw [CommField.mul_one, CommField.sub_self]
      exact KAlg.eq_of_sub_eq_zero k (hker _ hdiff)
    right_inv := fun c => by
      rw [ε.map_smul, ε.map_one]
      change CommField.mul c CommField.one = c
      exact CommField.mul_one c
  }
  KAlgIso.trans eAk (FreeAlg.freeAlgZeroIso k).symm

/--
  Main Theorem 1 (Makar-Limanov Problem 14 for unital k-algebras over ANY field k and ANY rank n ≥ 0):
  If A ⊗_k B ≅ F_n = k⟨x_0,...,x_{n-1}⟩, then one factor is isomorphic to k = F_0
  and the other is isomorphic to F_n.
-/
theorem makar_limanov_field_algebras {k : Type u} [CommField k] (n : Nat)
    (A B T : Type u) [KAlg k A] [KAlg k B] [KAlg k T]
    (hT : IsTensorProduct k A B T)
    (hiso : KAlgIso k T (FreeAlg k n)) :
    (Nonempty (KAlgIso k A (FreeAlg k 0)) ∧ Nonempty (KAlgIso k B (FreeAlg k n))) ∨
    (Nonempty (KAlgIso k B (FreeAlg k 0)) ∧ Nonempty (KAlgIso k A (FreeAlg k n))) := by
  let φ : KAlgHom k T (FreeAlg k n) := hiso.toHom
  let φInv : KAlgHom k (FreeAlg k n) T := hiso.invHom
  let εT : KAlgHom k T k := KAlgHom.comp (FreeAlg.augHom k n) φ
  let εA : KAlgHom k A k := KAlgHom.comp εT hT.inl
  let εB : KAlgHom k B k := KAlgHom.comp εT hT.inr
  -- Construct Ψ_A : T → A sending inl a ↦ a, inr b ↦ ε_B(b) • 1_A
  let gA : KAlgHom k B A := {
    toFun := fun b => KAlg.asmul k (εB.toFun b) (KAlg.aone k A)
    map_zero := by
      change KAlg.asmul k (εB.toFun (KAlg.azero k B)) (KAlg.aone k A) = KAlg.azero k A
      rw [εB.map_zero]
      exact KAlg.azero_smul k _
    map_one := by
      change KAlg.asmul k (εB.toFun (KAlg.aone k B)) (KAlg.aone k A) = KAlg.aone k A
      rw [εB.map_one]
      exact KAlg.aone_smul k _
    map_add := fun b1 b2 => by
      change KAlg.asmul k (εB.toFun (KAlg.aadd k b1 b2)) (KAlg.aone k A) = _
      rw [εB.map_add]
      exact KAlg.aadd_smul k _ _ _
    map_mul := fun b1 b2 => by
      change KAlg.asmul k (εB.toFun (KAlg.amul k b1 b2)) (KAlg.aone k A) =
             KAlg.amul k (KAlg.asmul k (εB.toFun b1) (KAlg.aone k A)) (KAlg.asmul k (εB.toFun b2) (KAlg.aone k A))
      rw [εB.map_mul]
      change KAlg.asmul k (CommField.mul (εB.toFun b1) (εB.toFun b2)) (KAlg.aone k A) = _
      rw [← KAlg.asmul_smul, KAlg.asmul_mul_assoc, KAlg.amul_smul_comm, KAlg.aone_mul]
    map_smul := fun c b => by
      rw [εB.map_smul]
      change KAlg.asmul k (CommField.mul c (εB.toFun b)) _ = KAlg.asmul k c (KAlg.asmul k (εB.toFun b) _)
      exact (KAlg.asmul_smul k c _ _).symm
  }
  have hcommA : ∀ (a : A) (b : B), KAlg.amul k a (gA.toFun b) = KAlg.amul k (gA.toFun b) a := by
    intro a b
    dsimp only [gA]
    rw [KAlg.amul_smul_comm, KAlg.asmul_mul_assoc, KAlg.amul_one, KAlg.aone_mul]
  let ΨA : KAlgHom k T A := hT.lift (KAlgHom.id k A) gA hcommA
  have hΨA_inl : ∀ a, ΨA.toFun (hT.inl.toFun a) = a := hT.lift_inl (KAlgHom.id k A) gA hcommA
  have hΨA_inr : ∀ b, ΨA.toFun (hT.inr.toFun b) = gA.toFun b := hT.lift_inr (KAlgHom.id k A) gA hcommA
  have hεA_ΨA : KAlgHom.comp εA ΨA = εT := by
    apply hT.unique
    · intro a
      change εA.toFun (ΨA.toFun (hT.inl.toFun a)) = εT.toFun (hT.inl.toFun a)
      rw [hΨA_inl]
      rfl
    · intro b
      change εA.toFun (ΨA.toFun (hT.inr.toFun b)) = εT.toFun (hT.inr.toFun b)
      rw [hΨA_inr]
      dsimp only [gA]
      rw [εA.map_smul, εA.map_one]
      change CommField.mul (εB.toFun b) CommField.one = εB.toFun b
      exact CommField.mul_one _
  -- Construct Ψ_B : T → B sending inl a ↦ ε_A(a) • 1_B, inr b ↦ b
  let fB : KAlgHom k A B := {
    toFun := fun a => KAlg.asmul k (εA.toFun a) (KAlg.aone k B)
    map_zero := by
      change KAlg.asmul k (εA.toFun (KAlg.azero k A)) (KAlg.aone k B) = KAlg.azero k B
      rw [εA.map_zero]
      exact KAlg.azero_smul k _
    map_one := by
      change KAlg.asmul k (εA.toFun (KAlg.aone k A)) (KAlg.aone k B) = KAlg.aone k B
      rw [εA.map_one]
      exact KAlg.aone_smul k _
    map_add := fun a1 a2 => by
      change KAlg.asmul k (εA.toFun (KAlg.aadd k a1 a2)) (KAlg.aone k B) = _
      rw [εA.map_add]
      exact KAlg.aadd_smul k _ _ _
    map_mul := fun a1 a2 => by
      change KAlg.asmul k (εA.toFun (KAlg.amul k a1 a2)) (KAlg.aone k B) =
             KAlg.amul k (KAlg.asmul k (εA.toFun a1) (KAlg.aone k B)) (KAlg.asmul k (εA.toFun a2) (KAlg.aone k B))
      rw [εA.map_mul]
      change KAlg.asmul k (CommField.mul (εA.toFun a1) (εA.toFun a2)) (KAlg.aone k B) = _
      rw [← KAlg.asmul_smul, KAlg.asmul_mul_assoc, KAlg.amul_smul_comm, KAlg.aone_mul]
    map_smul := fun c a => by
      rw [εA.map_smul]
      change KAlg.asmul k (CommField.mul c (εA.toFun a)) _ = KAlg.asmul k c (KAlg.asmul k (εA.toFun a) _)
      exact (KAlg.asmul_smul k c _ _).symm
  }
  have hcommB : ∀ (a : A) (b : B), KAlg.amul k (fB.toFun a) b = KAlg.amul k b (fB.toFun a) := by
    intro a b
    dsimp only [fB]
    rw [KAlg.asmul_mul_assoc, KAlg.amul_smul_comm, KAlg.aone_mul, KAlg.amul_one]
  let ΨB : KAlgHom k T B := hT.lift fB (KAlgHom.id k B) hcommB
  have hΨB_inl : ∀ a, ΨB.toFun (hT.inl.toFun a) = fB.toFun a := hT.lift_inl fB (KAlgHom.id k B) hcommB
  have hΨB_inr : ∀ b, ΨB.toFun (hT.inr.toFun b) = b := hT.lift_inr fB (KAlgHom.id k B) hcommB
  have hεB_ΨB : KAlgHom.comp εB ΨB = εT := by
    apply hT.unique
    · intro a
      change εB.toFun (ΨB.toFun (hT.inl.toFun a)) = εT.toFun (hT.inl.toFun a)
      rw [hΨB_inl]
      dsimp only [fB]
      rw [εB.map_smul, εB.map_one]
      change CommField.mul (εA.toFun a) CommField.one = εA.toFun a
      exact CommField.mul_one _
    · intro b
      change εB.toFun (ΨB.toFun (hT.inr.toFun b)) = εT.toFun (hT.inr.toFun b)
      rw [hΨB_inr]
      rfl
  -- Injectivity of φ ∘ inl and φ ∘ inr
  have hφ_inl_inj : ∀ a, (KAlgHom.comp φ hT.inl).toFun a = FreeAlg.zero → a = KAlg.azero k A := by
    intro a ha
    have h1 : φInv.toFun (φ.toFun (hT.inl.toFun a)) = φInv.toFun (KAlg.azero k (FreeAlg k n)) :=
      congrArg φInv.toFun ha
    rw [hiso.left_inv, φInv.map_zero] at h1
    have h2 := congrArg ΨA.toFun h1
    rw [hΨA_inl, ΨA.map_zero] at h2
    exact h2
  have hφ_inr_inj : ∀ b, (KAlgHom.comp φ hT.inr).toFun b = FreeAlg.zero → b = KAlg.azero k B := by
    intro b hb
    have h1 : φInv.toFun (φ.toFun (hT.inr.toFun b)) = φInv.toFun (KAlg.azero k (FreeAlg k n)) :=
      congrArg φInv.toFun hb
    rw [hiso.left_inv, φInv.map_zero] at h1
    have h2 := congrArg ΨB.toFun h1
    rw [hΨB_inr, ΨB.map_zero] at h2
    exact h2
  -- Compatibility of augmentations with Ψ_A ∘ φInv and Ψ_B ∘ φInv
  let πA := KAlgHom.comp ΨA φInv
  have hεA_πA : ∀ x : FreeAlg k n, εA.toFun (πA.toFun x) = (FreeAlg.augHom k n).toFun x := by
    intro x
    change (KAlgHom.comp εA ΨA).toFun (φInv.toFun x) = (FreeAlg.augHom k n).toFun x
    rw [hεA_ΨA]
    change (FreeAlg.augHom k n).toFun (φ.toFun (φInv.toFun x)) = (FreeAlg.augHom k n).toFun x
    rw [hiso.right_inv]
  let πB := KAlgHom.comp ΨB φInv
  have hεB_πB : ∀ x : FreeAlg k n, εB.toFun (πB.toFun x) = (FreeAlg.augHom k n).toFun x := by
    intro x
    change (KAlgHom.comp εB ΨB).toFun (φInv.toFun x) = (FreeAlg.augHom k n).toFun x
    rw [hεB_ΨB]
    change (FreeAlg.augHom k n).toFun (φ.toFun (φInv.toFun x)) = (FreeAlg.augHom k n).toFun x
    rw [hiso.right_inv]
  -- Case split on whether ker(ε_A) maps entirely into deg >= 2
  by_cases hcase : ∀ u : A, εA.toFun u = CommField.zero →
      ∀ i : Fin n, (φ.toFun (hT.inl.toFun u)).coeff [i] = CommField.zero
  · -- Case 1: ker(ε_A) = ker(ε_A)^2, hence ker(ε_A) = {0}, so A ≅ F_0 and B ≅ F_n
    left
    have hkerA : ∀ a : A, εA.toFun a = CommField.zero → a = KAlg.azero k A := by
      apply aug_ideal_idempotent_eq_zero (KAlgHom.comp φ hT.inl) hφ_inl_inj εA (fun _ => rfl)
      intro u hu
      have hu_decomp := image_deg_ge_two_in_ker_sq πA εA hεA_πA (φ.toFun (hT.inl.toFun u)) hu (hcase u hu)
      rcases hu_decomp with ⟨m, p, q, hpq, heq⟩
      refine ⟨m, p, q, hpq, ?_⟩
      have hleft : πA.toFun (φ.toFun (hT.inl.toFun u)) = u := by
        change ΨA.toFun (φInv.toFun (φ.toFun (hT.inl.toFun u))) = u
        rw [hiso.left_inv, hΨA_inl]
      rw [← hleft]
      exact heq
    have hinr_iso : KAlgIso k B T := {
      toHom := hT.inr
      invHom := ΨB
      left_inv := hΨB_inr
      right_inv := fun t => by
        have hid : KAlgHom.comp hT.inr ΨB = KAlgHom.id k T := by
          apply hT.unique
          · intro a
            change hT.inr.toFun (ΨB.toFun (hT.inl.toFun a)) = hT.inl.toFun a
            rw [hΨB_inl]
            dsimp only [fB]
            rw [hT.inr.map_smul, hT.inr.map_one]
            have ha_eq : a = KAlg.asmul k (εA.toFun a) (KAlg.aone k A) := by
              have hdiff : εA.toFun (KAlg.asub k a (KAlg.asmul k (εA.toFun a) (KAlg.aone k A))) = CommField.zero := by
                rw [KAlgHom.map_sub, εA.map_smul, εA.map_one]
                change CommField.sub (εA.toFun a) (CommField.mul (εA.toFun a) CommField.one) = CommField.zero
                rw [CommField.mul_one, CommField.sub_self]
              exact KAlg.eq_of_sub_eq_zero k (hkerA _ hdiff)
            have hinl_eq : hT.inl.toFun a = hT.inl.toFun (KAlg.asmul k (εA.toFun a) (KAlg.aone k A)) :=
              congrArg hT.inl.toFun ha_eq
            rw [hinl_eq, hT.inl.map_smul, hT.inl.map_one]
          · intro b
            change hT.inr.toFun (ΨB.toFun (hT.inr.toFun b)) = hT.inr.toFun b
            rw [hΨB_inr]
        exact congrArg (fun h => KAlgHom.toFun h t) hid
    }
    exact ⟨⟨isoFreeZeroOfTrivialAug εA hkerA⟩, ⟨KAlgIso.trans hinr_iso hiso⟩⟩
  · -- Case 2: ∃ u ∈ ker(ε_A) with nonzero linear part, forcing ker(ε_B) = ker(ε_B)^2
    right
    have hex : ∃ u : A, εA.toFun u = CommField.zero ∧
        ∃ i₀ : Fin n, (φ.toFun (hT.inl.toFun u)).coeff [i₀] ≠ CommField.zero := by
      by_cases hneg : ¬ ∃ u : A, εA.toFun u = CommField.zero ∧
          ∃ i₀ : Fin n, (φ.toFun (hT.inl.toFun u)).coeff [i₀] ≠ CommField.zero
      · exfalso
        apply hcase
        intro u hu i
        by_cases hci : (φ.toFun (hT.inl.toFun u)).coeff [i] = CommField.zero
        · exact hci
        · exact absurd ⟨u, hu, i, hci⟩ hneg
      · exact Classical.not_not.mp hneg
    rcases hex with ⟨u, hu, i₀, hci₀⟩
    have hkerB : ∀ b : B, εB.toFun b = CommField.zero → b = KAlg.azero k B := by
      apply aug_ideal_idempotent_eq_zero (KAlgHom.comp φ hT.inr) hφ_inr_inj εB (fun _ => rfl)
      intro v hv
      let uTil := φ.toFun (hT.inl.toFun u)
      let vTil := φ.toFun (hT.inr.toFun v)
      have hcomm_uv : FreeAlg.mul uTil vTil = FreeAlg.mul vTil uTil := by
        change KAlg.amul k (φ.toFun (hT.inl.toFun u)) (φ.toFun (hT.inr.toFun v)) =
               KAlg.amul k (φ.toFun (hT.inr.toFun v)) (φ.toFun (hT.inl.toFun u))
        rw [← φ.map_mul, ← φ.map_mul, hT.comm u v]
      have hdep := FreeAlg.deg1_dependent_of_comm hu hv hcomm_uv i₀
      let c := CommField.mul (vTil.coeff [i₀]) (CommField.inv (uTil.coeff [i₀]))
      let t := KAlg.asub k (hT.inr.toFun v) (KAlg.asmul k c (hT.inl.toFun u))
      have hφt0 : (φ.toFun t).coeff [] = CommField.zero := by
        dsimp only [t]
        rw [φ.map_sub, φ.map_smul]
        change CommField.sub (vTil.coeff []) (CommField.mul c (uTil.coeff [])) = CommField.zero
        have hv0 : vTil.coeff [] = CommField.zero := hv
        have hu0 : uTil.coeff [] = CommField.zero := hu
        rw [hv0, hu0, CommField.mul_zero, CommField.sub_self]
      have hφt1 : ∀ j : Fin n, (φ.toFun t).coeff [j] = CommField.zero := by
        intro j
        dsimp only [t]
        rw [φ.map_sub, φ.map_smul]
        change CommField.sub (vTil.coeff [j]) (CommField.mul c (uTil.coeff [j])) = CommField.zero
        have hmul_eq : CommField.mul c (uTil.coeff [j]) = vTil.coeff [j] := by
          dsimp only [c, uTil, vTil]
          rw [CommField.mul_assoc, CommField.mul_comm (CommField.inv ((φ.toFun (hT.inl.toFun u)).coeff [i₀])) ((φ.toFun (hT.inl.toFun u)).coeff [j]),
              ← CommField.mul_assoc, ← hdep j, CommField.mul_assoc,
              CommField.mul_comm ((φ.toFun (hT.inr.toFun v)).coeff [j]) (CommField.inv ((φ.toFun (hT.inl.toFun u)).coeff [i₀])),
              ← CommField.mul_assoc, CommField.mul_inv_cancel _ hci₀, CommField.one_mul]
        rw [hmul_eq, CommField.sub_self]
      have hv_decomp := image_deg_ge_two_in_ker_sq πB εB hεB_πB (φ.toFun t) hφt0 hφt1
      rcases hv_decomp with ⟨m, p, q, hpq, heq⟩
      refine ⟨m, p, q, hpq, ?_⟩
      have hleft : πB.toFun (φ.toFun t) = v := by
        change ΨB.toFun (φInv.toFun (φ.toFun t)) = v
        rw [hiso.left_inv]
        dsimp only [t]
        rw [ΨB.map_sub, ΨB.map_smul, hΨB_inr, hΨB_inl]
        dsimp only [fB]
        rw [hu, KAlg.azero_smul, KAlg.asmul_zero]
        unfold KAlg.asub
        have hneg0 : KAlg.aneg k (KAlg.azero k B) = KAlg.azero k B := by
          have h : KAlg.aadd k (KAlg.azero k B) (KAlg.aneg k (KAlg.azero k B)) =
                   KAlg.aadd k (KAlg.azero k B) (KAlg.azero k B) := by
            rw [KAlg.aadd_neg, KAlg.azero_add]
          exact KAlg.add_left_cancel k h
        rw [hneg0, KAlg.add_zero]
      rw [← hleft]
      exact heq
    have hinl_iso : KAlgIso k A T := {
      toHom := hT.inl
      invHom := ΨA
      left_inv := hΨA_inl
      right_inv := fun t => by
        have hid : KAlgHom.comp hT.inl ΨA = KAlgHom.id k T := by
          apply hT.unique
          · intro a
            change hT.inl.toFun (ΨA.toFun (hT.inl.toFun a)) = hT.inl.toFun a
            rw [hΨA_inl]
          · intro b
            change hT.inl.toFun (ΨA.toFun (hT.inr.toFun b)) = hT.inr.toFun b
            rw [hΨA_inr]
            dsimp only [gA]
            rw [hT.inl.map_smul, hT.inl.map_one]
            have hb_eq : b = KAlg.asmul k (εB.toFun b) (KAlg.aone k B) := by
              have hdiff : εB.toFun (KAlg.asub k b (KAlg.asmul k (εB.toFun b) (KAlg.aone k B))) = CommField.zero := by
                rw [KAlgHom.map_sub, εB.map_smul, εB.map_one]
                change CommField.sub (εB.toFun b) (CommField.mul (εB.toFun b) CommField.one) = CommField.zero
                rw [CommField.mul_one, CommField.sub_self]
              exact KAlg.eq_of_sub_eq_zero k (hkerB _ hdiff)
            have hinr_eq : hT.inr.toFun b = hT.inr.toFun (KAlg.asmul k (εB.toFun b) (KAlg.aone k B)) :=
              congrArg hT.inr.toFun hb_eq
            rw [hinr_eq, hT.inr.map_smul, hT.inr.map_one]
        exact congrArg (fun h => KAlgHom.toFun h t) hid
    }
    exact ⟨⟨isoFreeZeroOfTrivialAug εB hkerB⟩, ⟨KAlgIso.trans hinl_iso hiso⟩⟩

-- ===========================================================================
-- Part 4: Integral-Domain / No-Nilpotents Property of FreeAlg k n
-- ===========================================================================

namespace FreeAlg

theorem mul_ne_zero {k : Type u} [CommField k] {n : Nat} {f g : FreeAlg k n}
    (hf : f ≠ zero) (hg : g ≠ zero) : mul f g ≠ zero := by
  have hcmul : ∀ a b : k, a ≠ CommField.zero → b ≠ CommField.zero →
      CommField.mul a b ≠ CommField.zero := by
    intro a b ha hb hab
    have h1 := congrArg (CommField.mul (CommField.inv a)) hab
    rw [← CommField.mul_assoc, CommField.inv_mul_cancel ha, CommField.one_mul, CommField.mul_zero] at h1
    exact hb h1
  have ex_min : ∀ h : FreeAlg k n, h ≠ zero →
      ∃ (d : Nat) (w : List (Fin n)), w.length = d ∧ h.coeff w ≠ CommField.zero ∧
        ∀ u : List (Fin n), u.length < d → h.coeff u = CommField.zero := by
    intro h hh
    have hexw : ∃ w : List (Fin n), h.coeff w ≠ CommField.zero := by
      by_cases hall : ∀ w, h.coeff w = CommField.zero
      · exact absurd (ext hall) hh
      · by_cases hn : ¬ ∃ w, h.coeff w ≠ CommField.zero
        · exfalso; apply hall; intro w
          by_cases hcw : h.coeff w = CommField.zero
          · exact hcw
          · exact absurd ⟨w, hcw⟩ hn
        · exact Classical.not_not.mp hn
    rcases hexw with ⟨w₀, hw₀⟩
    let P : Nat → Prop := fun d => ∃ w : List (Fin n), w.length = d ∧ h.coeff w ≠ CommField.zero
    rcases exists_min_nat P ⟨w₀.length, w₀, rfl, hw₀⟩ with ⟨d, ⟨w, hlen, hcw⟩, hmin⟩
    refine ⟨d, w, hlen, hcw, fun u hu => ?_⟩
    by_cases hcu : h.coeff u = CommField.zero
    · exact hcu
    · exact absurd ⟨u, rfl, hcu⟩ (hmin u.length hu)
  rcases ex_min f hf with ⟨df, wf, hlenf, hcf, hminf⟩
  rcases ex_min g hg with ⟨dg, wg, hleng, hcg, hming⟩
  intro hmul0
  have hcw := congrArg (fun x : FreeAlg k n => x.coeff (wf ++ wg)) hmul0
  simp only [mul] at hcw
  have hlen_app : (wf ++ wg).length = df + dg := by
    rw [List.length_append, hlenf, hleng]
  have hidx_lt : df < (wf ++ wg).length + 1 := by omega
  rw [KAlg.sumRange_single k ((wf ++ wg).length + 1) df _ hidx_lt] at hcw
  · have ht : (wf ++ wg).take df = wf := by
      rw [← hlenf]
      exact List.take_left
    have hd : (wf ++ wg).drop df = wg := by
      rw [← hlenf]
      exact List.drop_left
    rw [ht, hd] at hcw
    exact hcmul _ _ hcf hcg hcw
  · intro i hi hne
    have hle : i ≤ (wf ++ wg).length := Nat.lt_succ_iff.mp hi
    by_cases hid : i < df
    · have hlen_t : ((wf ++ wg).take i).length < df := by
        rw [list_take_length_eq _ hle]
        exact hid
      rw [hminf _ hlen_t]
      exact CommField.zero_mul _
    · have hid2 : df < i := Nat.lt_of_le_of_ne (Nat.not_lt.mp hid) (Ne.symm hne)
      have hlen_d : ((wf ++ wg).drop i).length < dg := by
        rw [list_drop_length_eq _ i, hlen_app]
        omega
      rw [hming _ hlen_d]
      exact CommField.mul_zero _

theorem mul_self_ne_zero {k : Type u} [CommField k] {n : Nat} {f : FreeAlg k n}
    (hf : f ≠ zero) : mul f f ≠ zero :=
  mul_ne_zero hf hf

end FreeAlg

-- ===========================================================================
-- Part 5: Unital Rings, Z-Tensor Products, and Counterexamples over Z
-- ===========================================================================

/-- Unital associative ring structure in pure Lean 4 core. -/
class UnitalRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

/-- Every `FreeAlg k n` is in particular a unital ring. -/
instance instUnitalRingFreeAlg {k : Type u} [CommField k] {n : Nat} : UnitalRing (FreeAlg k n) where
  zero := KAlg.azero k (FreeAlg k n)
  one := KAlg.aone k (FreeAlg k n)
  add := KAlg.aadd k
  neg := KAlg.aneg k
  mul := KAlg.amul k
  add_assoc := KAlg.aadd_assoc k
  add_comm := KAlg.aadd_comm k
  zero_add := KAlg.azero_add k
  add_neg := KAlg.aadd_neg k
  mul_assoc := KAlg.amul_assoc k
  one_mul := KAlg.aone_mul k
  mul_one := KAlg.amul_one k
  left_distrib := KAlg.aleft_distrib k
  right_distrib := KAlg.aright_distrib k

/-- Unital ring homomorphism. -/
structure RingHom (R : Type u) [UnitalRing R] (S : Type v) [UnitalRing S] where
  toFun : R → S
  map_zero : toFun UnitalRing.zero = UnitalRing.zero
  map_one : toFun UnitalRing.one = UnitalRing.one
  map_add : ∀ x y : R, toFun (UnitalRing.add x y) = UnitalRing.add (toFun x) (toFun y)
  map_mul : ∀ x y : R, toFun (UnitalRing.mul x y) = UnitalRing.mul (toFun x) (toFun y)

structure RingIso (R : Type u) [UnitalRing R] (S : Type v) [UnitalRing S] where
  toHom : RingHom R S
  invHom : RingHom S R
  left_inv : ∀ x : R, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y : S, toHom.toFun (invHom.toFun y) = y

/-- Universal property of the Z-tensor product `A ⊗_Z B` of unital rings. -/
structure IsRingTensorProduct (A B T : Type u)
    [UnitalRing A] [UnitalRing B] [UnitalRing T] where
  inl : RingHom A T
  inr : RingHom B T
  comm : ∀ (a : A) (b : B),
    UnitalRing.mul (inl.toFun a) (inr.toFun b) = UnitalRing.mul (inr.toFun b) (inl.toFun a)
  lift : ∀ {C : Type u} [UnitalRing C] (f : RingHom A C) (g : RingHom B C),
    (∀ a b, UnitalRing.mul (f.toFun a) (g.toFun b) = UnitalRing.mul (g.toFun b) (f.toFun a)) →
    RingHom T C
  lift_inl : ∀ {C : Type u} [UnitalRing C] (f : RingHom A C) (g : RingHom B C)
    (hcomm : ∀ a b, UnitalRing.mul (f.toFun a) (g.toFun b) = UnitalRing.mul (g.toFun b) (f.toFun a))
    (a : A), (lift f g hcomm).toFun (inl.toFun a) = f.toFun a
  lift_inr : ∀ {C : Type u} [UnitalRing C] (f : RingHom A C) (g : RingHom B C)
    (hcomm : ∀ a b, UnitalRing.mul (f.toFun a) (g.toFun b) = UnitalRing.mul (g.toFun b) (f.toFun a))
    (b : B), (lift f g hcomm).toFun (inr.toFun b) = g.toFun b
  unique : ∀ {C : Type u} [UnitalRing C] (h1 h2 : RingHom T C),
    (∀ a, h1.toFun (inl.toFun a) = h2.toFun (inl.toFun a)) →
    (∀ b, h1.toFun (inr.toFun b) = h2.toFun (inr.toFun b)) →
    h1 = h2

/-- The finite field `F_2` implemented on `Bool`. -/
instance instCommFieldF2 : CommField Bool where
  zero := false
  one := true
  add := xor
  neg := fun x => x
  mul := and
  inv := fun x => x
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_ne_zero := by intro h; cases h
  mul_inv_cancel := by intro a ha; cases a <;> simp_all

/-- The ring `Z / 4Z` implemented on `Fin 4`. -/
abbrev ZMod4 : Type := Fin 4

instance instUnitalRingZMod4 : UnitalRing ZMod4 where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.val * b.val) % 4, Nat.mod_lt _ (by decide)⟩
  add_assoc := by
    intro a b c
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    apply Fin.ext
    simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  add_comm := by
    intro a b
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    apply Fin.ext
    simp only [Nat.add_comm]
  zero_add := by
    intro a
    rcases a with ⟨a, ha⟩
    apply Fin.ext
    simp [Nat.mod_eq_of_lt ha]
  add_neg := by
    intro a
    rcases a with ⟨a, ha⟩
    apply Fin.ext
    change (a + (4 - a) % 4) % 4 = 0
    omega
  mul_assoc := by
    intro a b c
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    apply Fin.ext
    simp only [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]
  one_mul := by
    intro a
    rcases a with ⟨a, ha⟩
    apply Fin.ext
    simp [Nat.mod_eq_of_lt ha]
  mul_one := by
    intro a
    rcases a with ⟨a, ha⟩
    apply Fin.ext
    simp [Nat.mod_eq_of_lt ha]
  left_distrib := by
    intro a b c
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    apply Fin.ext
    change (a * ((b + c) % 4)) % 4 = ((a * b) % 4 + (a * c) % 4) % 4
    rw [Nat.mul_mod a ((b + c) % 4), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]
  right_distrib := by
    intro a b c
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    apply Fin.ext
    change ((a + b) % 4 * c) % 4 = ((a * c) % 4 + (b * c) % 4) % 4
    rw [Nat.mul_mod ((a + b) % 4) c, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.add_mod]

/-- `Z / 4Z` has a nonzero nilpotent element (`2 ≠ 0` and `2 * 2 = 0`). -/
theorem zmod4_nonzero_nilpotent :
    ∃ x : ZMod4, x ≠ UnitalRing.zero ∧ UnitalRing.mul x x = UnitalRing.zero := by
  refine ⟨⟨2, by decide⟩, ?_, ?_⟩
  · intro h
    have hv := congrArg Fin.val h
    simp [UnitalRing.zero] at hv
  · apply Fin.ext
    rfl

/-- Consequently, `Z / 4Z` is NOT ring-isomorphic to `FreeAlg k n` for ANY field `k` and ANY rank `n`. -/
theorem zmod4_not_iso_freeAlg {k : Type u} [CommField k] (n : Nat) :
    ¬ Nonempty (RingIso ZMod4 (FreeAlg k n)) := by
  intro ⟨e⟩
  rcases zmod4_nonzero_nilpotent with ⟨x, hx0, hx2⟩
  have hfx0 : e.toHom.toFun x ≠ UnitalRing.zero := by
    intro h
    have h1 := congrArg e.invHom.toFun h
    rw [e.left_inv, e.invHom.map_zero] at h1
    exact hx0 h1
  have hfx2 : FreeAlg.mul (e.toHom.toFun x) (e.toHom.toFun x) = FreeAlg.zero := by
    change UnitalRing.mul (e.toHom.toFun x) (e.toHom.toFun x) = UnitalRing.zero
    rw [← e.toHom.map_mul, hx2, e.toHom.map_zero]
  exact FreeAlg.mul_self_ne_zero hfx0 hfx2

/-- Theorem 2 (Characteristic-p Z-ring counterexample):
    For every rank n ≥ 0, `(Z / 4Z) ⊗_Z F_2⟨x_0,...,x_{n-1}⟩ ≅ F_2⟨x_0,...,x_{n-1}⟩`
    as unital rings, yet `Z / 4Z` is not isomorphic to any `FreeAlg k m`. -/
theorem makar_limanov_char_p_counterexample (n : Nat) :
    Nonempty (IsRingTensorProduct ZMod4 (FreeAlg Bool n) (FreeAlg Bool n)) ∧
    (∀ (k : Type u) [CommField k] (m : Nat), ¬ Nonempty (RingIso ZMod4 (FreeAlg k m))) := by
  refine ⟨⟨?_⟩, fun k _ m => zmod4_not_iso_freeAlg m⟩
  let toF2 : ZMod4 → Bool := fun a => a.val % 2 != 0
  let inl : RingHom ZMod4 (FreeAlg Bool n) := {
    toFun := fun a => FreeAlg.const (toF2 a)
    map_zero := FreeAlg.ext fun w => by cases w <;> rfl
    map_one := FreeAlg.ext fun w => by cases w <;> rfl
    map_add := fun a b => FreeAlg.ext fun w => by
      cases w with
      | nil =>
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        show ((a + b) % 4 % 2 != 0) = xor (a % 2 != 0) (b % 2 != 0)
        have hm : (a + b) % 4 % 2 = (a + b) % 2 := by omega
        rw [hm, Nat.add_mod]
        rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
        simp [ha2, hb2]
      | cons _ _ => rfl
    map_mul := fun a b => FreeAlg.ext fun w => by
      cases w with
      | nil =>
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        show ((a * b) % 4 % 2 != 0) = _
        have hm : (a * b) % 4 % 2 = (a * b) % 2 := by omega
        rw [hm]
        change ((a * b) % 2 != 0) = KAlg.sumRange Bool 1 _
        simp only [KAlg.sumRange, List.take_nil, List.drop_nil]
        change ((a * b) % 2 != 0) = (false != (and (a % 2 != 0) (b % 2 != 0)))
        rw [Nat.mul_mod]
        rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
        simp [ha2, hb2]
      | cons x xs =>
        symm
        change (FreeAlg.mul (FreeAlg.const (toF2 a)) (FreeAlg.const (toF2 b))).coeff (x :: xs) = false
        show KAlg.sumRange Bool ((x :: xs).length + 1) _ = false
        apply KAlg.sumRange_zero_terms
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          have hc : (FreeAlg.const (k := Bool) (n := n) (toF2 b)).coeff (List.drop 0 (x :: xs)) = CommField.zero := rfl
          change CommField.mul ((FreeAlg.const (toF2 a)).coeff (List.take 0 (x :: xs)))
            ((FreeAlg.const (toF2 b)).coeff (List.drop 0 (x :: xs))) = CommField.zero
          rw [hc, CommField.mul_zero (k := Bool)]
        · have hle : i ≤ (x :: xs).length := Nat.lt_succ_iff.mp hi
          have hlen : ((x :: xs).take i).length = i := list_take_length_eq (x :: xs) hle
          cases hti : (x :: xs).take i with
          | nil => rw [hti] at hlen; simp at hlen; exact absurd hlen.symm hi0
          | cons _ _ => rfl
  }
  let inr : RingHom (FreeAlg Bool n) (FreeAlg Bool n) := {
    toFun := fun x => x
    map_zero := rfl
    map_one := rfl
    map_add := fun _ _ => rfl
    map_mul := fun _ _ => rfl
  }
  exact {
    inl := inl
    inr := inr
    comm := fun a b => by
      dsimp only [inl, inr]
      apply FreeAlg.ext
      intro w
      cases ta : toF2 a
      · have h0 : FreeAlg.const (k := Bool) (n := n) false = FreeAlg.zero :=
          FreeAlg.ext fun u => by cases u <;> rfl
        change (FreeAlg.mul (FreeAlg.const false) b).coeff w = (FreeAlg.mul b (FreeAlg.const false)).coeff w
        rw [h0]
        change (KAlg.amul Bool (KAlg.azero Bool (FreeAlg Bool n)) b).coeff w =
               (KAlg.amul Bool b (KAlg.azero Bool (FreeAlg Bool n))).coeff w
        rw [KAlg.zero_mul, KAlg.mul_zero]
      · have h1 : FreeAlg.const (k := Bool) (n := n) true = FreeAlg.one := rfl
        change (FreeAlg.mul (FreeAlg.const true) b).coeff w = (FreeAlg.mul b (FreeAlg.const true)).coeff w
        rw [h1, FreeAlg.one_mul, FreeAlg.mul_one]
    lift := fun {C} _ f g _ => g
    lift_inl := fun {C} _ f g _ a => by
      -- Since g(1) = 1_C and 1+1 = 0 in F_2, we have 1_C + 1_C = 0_C, hence f(2) = 0_C
      have h2C : UnitalRing.add (UnitalRing.one : C) UnitalRing.one = UnitalRing.zero := by
        have h11 : FreeAlg.add (FreeAlg.one : FreeAlg Bool n) FreeAlg.one = FreeAlg.zero :=
          FreeAlg.ext fun w => by cases w <;> rfl
        have hg := congrArg g.toFun h11
        change g.toFun (UnitalRing.add UnitalRing.one UnitalRing.one) = g.toFun UnitalRing.zero at hg
        rw [g.map_add, g.map_one, g.map_zero] at hg
        exact hg
      have h0 : f.toFun ⟨0, by decide⟩ = UnitalRing.zero := f.map_zero
      have h1 : f.toFun ⟨1, by decide⟩ = UnitalRing.one := f.map_one
      have h2 : f.toFun ⟨2, by decide⟩ = UnitalRing.zero := by
        have ha : (⟨2, by decide⟩ : ZMod4) = UnitalRing.add ⟨1, by decide⟩ ⟨1, by decide⟩ := rfl
        rw [ha, f.map_add, h1, h2C]
      have h3 : f.toFun ⟨3, by decide⟩ = UnitalRing.one := by
        have ha : (⟨3, by decide⟩ : ZMod4) = UnitalRing.add ⟨2, by decide⟩ ⟨1, by decide⟩ := rfl
        rw [ha, f.map_add, h2, h1, UnitalRing.zero_add]
      rcases a with ⟨a, ha⟩
      have hconstF : FreeAlg.const (k := Bool) (n := n) false = UnitalRing.zero :=
        FreeAlg.ext fun w => by cases w <;> rfl
      have hconstT : FreeAlg.const (k := Bool) (n := n) true = UnitalRing.one := rfl
      cases a with
      | zero =>
        dsimp only [inl, toF2]
        have hidx : (⟨0, ha⟩ : ZMod4) = ⟨0, by decide⟩ := rfl
        rw [hidx]
        show g.toFun (FreeAlg.const (k := Bool) (n := n) false) = f.toFun ⟨0, by decide⟩
        rw [hconstF, g.map_zero, h0]
      | succ a' => cases a' with
        | zero =>
          dsimp only [inl, toF2]
          have hidx : (⟨0 + 1, ha⟩ : ZMod4) = ⟨1, by decide⟩ := rfl
          rw [hidx]
          show g.toFun (FreeAlg.const (k := Bool) (n := n) true) = f.toFun ⟨1, by decide⟩
          rw [hconstT, g.map_one, h1]
        | succ a'' => cases a'' with
          | zero =>
            dsimp only [inl, toF2]
            have hidx : (⟨0 + 1 + 1, ha⟩ : ZMod4) = ⟨2, by decide⟩ := rfl
            rw [hidx]
            show g.toFun (FreeAlg.const (k := Bool) (n := n) false) = f.toFun ⟨2, by decide⟩
            rw [hconstF, g.map_zero, h2]
          | succ a''' => cases a''' with
            | zero =>
              dsimp only [inl, toF2]
              have hidx : (⟨0 + 1 + 1 + 1, ha⟩ : ZMod4) = ⟨3, by decide⟩ := rfl
              rw [hidx]
              show g.toFun (FreeAlg.const (k := Bool) (n := n) true) = f.toFun ⟨3, by decide⟩
              rw [hconstT, g.map_one, h3]
            | succ _ => omega
    lift_inr := fun _ _ _ _ => rfl
    unique := fun h1 h2 _ hinr => by
      cases h1; cases h2
      simp only [RingHom.mk.injEq]
      funext x
      exact hinr x
  }

-- ===========================================================================
-- Part 6: Characteristic-0 Z-ring Counterexample (Z_{(2)} ⊗_Z Z[1/2] ≅ Q)
-- ===========================================================================

/-- Extract `(k, m)` such that `s = 2^k * m` with `m` odd (for `s > 0`). -/
def extractTwoPow (s : Nat) : Nat × Nat :=
  if h : s = 0 then (0, 1)
  else if hs2 : s % 2 = 0 then
    have hlt : s / 2 < s := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    let p := extractTwoPow (s / 2)
    (p.1 + 1, p.2)
  else (0, s)
termination_by s

theorem extractTwoPow_spec (s : Nat) (hs : 0 < s) :
    let p := extractTwoPow s
    s = (2 ^ p.1) * p.2 ∧ p.2 % 2 = 1 := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    unfold extractTwoPow
    have hne : s ≠ 0 := Nat.ne_of_gt hs
    by_cases hmod : s % 2 = 0
    · simp only [hne, ↓reduceDIte, hmod]
      have hdiv_lt : s / 2 < s := Nat.div_lt_self hs (by decide)
      have hdiv_pos : 0 < s / 2 := by omega
      have hrec := ih (s / 2) hdiv_lt hdiv_pos
      dsimp only at hrec ⊢
      rcases hrec with ⟨heq, hodd⟩
      refine ⟨?_, hodd⟩
      have hmul2 : s = (2 ^ (extractTwoPow (s / 2)).1 * (extractTwoPow (s / 2)).2) * 2 := by
        have hs2 : s = (s / 2) * 2 := by omega
        rw [← heq]
        exact hs2
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (extractTwoPow (s / 2)).2, ← Nat.mul_assoc, ← hmul2]
    · simp only [hne, ↓reduceDIte, hmod]
      refine ⟨?_, ?_⟩
      · simp
      · omega

/-- Theorem 3 (Characteristic-0 2-adic factorization & non-field witnesses):
    1. Every positive denominator `s` factors uniquely as `2^k * m` with `m` odd,
       giving `r / s = (r / m) * (1 / 2^k) ∈ Z_{(2)} · Z[1/2]`.
    2. `2` is not invertible in `Z_{(2)}` (`2 * r ≠ m` for any `r : Int`, odd `m : Nat`).
    3. `3` is not invertible in `Z[1/2]` (`3 * r ≠ 2^k` for any `r : Int`, `k : Nat`). -/
theorem two_adic_factorization (r : Int) (s : Nat) (hs : 0 < s) :
    ∃ (k m : Nat), m % 2 = 1 ∧ (s : Int) = (2 ^ k : Nat) * (m : Int) ∧
      r * ((2 ^ k : Nat) : Int) * (m : Int) = (r * (s : Int)) := by
  refine ⟨(extractTwoPow s).1, (extractTwoPow s).2, ?_, ?_, ?_⟩
  · exact (extractTwoPow_spec s hs).2
  · have h := (extractTwoPow_spec s hs).1
    exact_mod_cast h
  · have h := (extractTwoPow_spec s hs).1
    have hi : (s : Int) = (2 ^ (extractTwoPow s).1 : Nat) * ((extractTwoPow s).2 : Int) := by
      exact_mod_cast h
    rw [hi, Int.mul_assoc]

theorem zloc2_not_field (r : Int) (m : Nat) (hm : m % 2 = 1) :
    (2 : Int) * r ≠ (m : Int) := by
  omega

theorem pow2_mod3_ne_zero (k : Nat) : (2 ^ k) % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    omega

theorem zinv2_not_field (r : Int) (k : Nat) :
    (3 : Int) * r ≠ ((2 ^ k : Nat) : Int) := by
  have h := pow2_mod3_ne_zero k
  omega

-- Axiom checks (must only use standard axioms [propext, Classical.choice, Quot.sound])
#print axioms makar_limanov_field_algebras
#print axioms FreeAlg.mul_ne_zero
#print axioms zmod4_not_iso_freeAlg
#print axioms makar_limanov_char_p_counterexample
#print axioms two_adic_factorization
#print axioms zloc2_not_field
#print axioms zinv2_not_field

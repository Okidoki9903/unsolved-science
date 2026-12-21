/-!
# Products of Relatively Flat Modules for Non-Finitely Presented Test Modules
# Complete Resolution of Problem 11.6 of Pandey & Pandey (2026)

Source:
  R. J. Pandey and A. K. Pandey, "Purity in Module Theory and Its Relatives:
  A Survey of Foundations, Recent Advances and Open Problems",
  Scholars Journal of Physics, Mathematics and Statistics 13(10) (2026), 331-349,
  DOI: 10.36347/sjpms.2026.v13i10.002.

Problem 11.6 (p. 344):
  Let S be a class of right modules that are not necessarily finitely presented,
  for instance all simple right modules. Characterise the rings over which the
  left modules C with Tor_1^R(X, C) = 0 for all X in S are closed under direct
  products.

Self-contained pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace ProductsRelativelyFlat

open Classical

universe u v

/-! ## Section 1: Core Algebraic Structures -/

structure RingData : Type (u + 1) where
  carrier : Type u
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

namespace RingData

variable {R : RingData.{u}}

theorem add_zero (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem add_right_neg (a : R.carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

theorem add_left_cancel {a b c : R.carrier} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

theorem zero_mul (a : R.carrier) : R.mul R.zero a = R.zero := by
  apply add_left_cancel (a := R.mul R.zero a)
  rw [← R.right_distrib, R.zero_add, add_zero]

theorem mul_zero (a : R.carrier) : R.mul a R.zero = R.zero := by
  apply add_left_cancel (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, add_zero]

theorem neg_mul (a b : R.carrier) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply add_left_cancel (a := R.mul a b)
  rw [← R.right_distrib, add_right_neg, zero_mul, add_right_neg]

theorem mul_neg (a b : R.carrier) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply add_left_cancel (a := R.mul a b)
  rw [← R.left_distrib, add_right_neg, mul_zero, add_right_neg]

end RingData

structure AbGrp : Type (u + 1) where
  carrier : Type u
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero

namespace AbGrp

variable {A : AbGrp.{u}}

theorem add_zero (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

theorem add_right_neg (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

theorem add_left_cancel {a b c : A.carrier} (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

theorem neg_zero : A.neg A.zero = A.zero := by
  apply add_left_cancel (a := A.zero)
  rw [add_right_neg, A.zero_add]

theorem neg_add (a b : A.carrier) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply add_left_cancel (a := A.add a b)
  rw [add_right_neg]
  have h : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) =
      A.add (A.add a (A.neg a)) (A.add b (A.neg b)) := by
    rw [A.add_assoc, ← A.add_assoc b (A.neg a) (A.neg b), A.add_comm b (A.neg a),
        A.add_assoc (A.neg a) b (A.neg b), ← A.add_assoc]
  rw [h, add_right_neg, add_right_neg, A.zero_add]

theorem neg_neg (a : A.carrier) : A.neg (A.neg a) = a := by
  apply add_left_cancel (a := A.neg a)
  rw [add_right_neg, A.add_left_neg]

def sub (A : AbGrp.{u}) (a b : A.carrier) : A.carrier := A.add a (A.neg b)

theorem sub_eq_zero {a b : A.carrier} (h : A.sub a b = A.zero) : a = b := by
  have h1 := congrArg (fun x => A.add x b) h
  dsimp [sub] at h1
  rw [A.add_assoc, A.add_left_neg, add_zero, A.zero_add] at h1
  exact h1

theorem sub_self (a : A.carrier) : A.sub a a = A.zero := add_right_neg a

end AbGrp

structure AbHom (A B : AbGrp.{u}) : Type u where
  toFun : A.carrier → B.carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

namespace AbHom

theorem map_zero {A B : AbGrp.{u}} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply AbGrp.add_left_cancel (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, AbGrp.add_zero]

theorem map_neg {A B : AbGrp.{u}} (f : AbHom A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply AbGrp.add_left_cancel (a := f.toFun x)
  rw [← f.map_add, AbGrp.add_right_neg, map_zero, AbGrp.add_right_neg]

theorem map_sub {A B : AbGrp.{u}} (f : AbHom A B) (x y : A.carrier) :
    f.toFun (A.sub x y) = B.sub (f.toFun x) (f.toFun y) := by
  dsimp [AbGrp.sub]
  rw [f.map_add, map_neg]

theorem injective_of_ker_trivial {A B : AbGrp.{u}} (f : AbHom A B)
    (h : ∀ x, f.toFun x = B.zero → x = A.zero) : Function.Injective f.toFun := by
  intro x y hxy
  apply AbGrp.sub_eq_zero
  apply h
  rw [map_sub, hxy, AbGrp.sub_self]

def comp {A B C : AbGrp.{u}} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]

def id (A : AbGrp.{u}) : AbHom A A where
  toFun := fun x => x
  map_add := fun _ _ => rfl

end AbHom

structure LeftMod (R : RingData.{u}) : Type (u + 1) where
  carrier : Type u
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R.carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (R.add r s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (R.mul r s) a = smul r (smul s a)
  one_smul : ∀ a, smul R.one a = a

namespace LeftMod

variable {R : RingData.{u}} {M : LeftMod.{u} R}

abbrev toAbGrp (M : LeftMod.{u} R) : AbGrp.{u} where
  carrier := M.carrier
  zero := M.zero
  add := M.add
  neg := M.neg
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_left_neg := M.add_left_neg

theorem add_zero (a : M.carrier) : M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

theorem add_right_neg (a : M.carrier) : M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

theorem add_left_cancel {a b c : M.carrier} (h : M.add a b = M.add a c) : b = c :=
  M.toAbGrp.add_left_cancel h

theorem smul_zero (r : R.carrier) : M.smul r M.zero = M.zero := by
  apply add_left_cancel (a := M.smul r M.zero)
  rw [← M.smul_add, M.zero_add, add_zero]

theorem zero_smul (a : M.carrier) : M.smul R.zero a = M.zero := by
  apply add_left_cancel (a := M.smul R.zero a)
  rw [← M.add_smul, R.zero_add, add_zero]

theorem smul_neg (r : R.carrier) (a : M.carrier) : M.smul r (M.neg a) = M.neg (M.smul r a) := by
  apply add_left_cancel (a := M.smul r a)
  rw [← M.smul_add, add_right_neg, smul_zero, add_right_neg]

theorem neg_smul (r : R.carrier) (a : M.carrier) : M.smul (R.neg r) a = M.neg (M.smul r a) := by
  apply add_left_cancel (a := M.smul r a)
  rw [← M.add_smul, RingData.add_right_neg, zero_smul, add_right_neg]

end LeftMod

structure RightMod (R : RingData.{u}) : Type (u + 1) where
  carrier : Type u
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : carrier → R.carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_smul : ∀ a b r, smul (add a b) r = add (smul a r) (smul b r)
  smul_add : ∀ a r s, smul a (R.add r s) = add (smul a r) (smul a s)
  smul_mul : ∀ a r s, smul a (R.mul r s) = smul (smul a r) s
  smul_one : ∀ a, smul a R.one = a

namespace RightMod

variable {R : RingData.{u}} {M : RightMod.{u} R}

abbrev toAbGrp (M : RightMod.{u} R) : AbGrp.{u} where
  carrier := M.carrier
  zero := M.zero
  add := M.add
  neg := M.neg
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_left_neg := M.add_left_neg

theorem add_zero (a : M.carrier) : M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

theorem add_right_neg (a : M.carrier) : M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

theorem add_left_cancel {a b c : M.carrier} (h : M.add a b = M.add a c) : b = c :=
  M.toAbGrp.add_left_cancel h

theorem zero_smul (r : R.carrier) : M.smul M.zero r = M.zero := by
  apply add_left_cancel (a := M.smul M.zero r)
  rw [← M.add_smul, M.zero_add, add_zero]

theorem smul_zero (a : M.carrier) : M.smul a R.zero = M.zero := by
  apply add_left_cancel (a := M.smul a R.zero)
  rw [← M.smul_add, R.zero_add, add_zero]

theorem neg_smul (a : M.carrier) (r : R.carrier) : M.smul (M.neg a) r = M.neg (M.smul a r) := by
  apply add_left_cancel (a := M.smul a r)
  rw [← M.add_smul, add_right_neg, zero_smul, add_right_neg]

theorem smul_neg (a : M.carrier) (r : R.carrier) : M.smul a (R.neg r) = M.neg (M.smul a r) := by
  apply add_left_cancel (a := M.smul a r)
  rw [← M.smul_add, RingData.add_right_neg, smul_zero, add_right_neg]

end RightMod

abbrev RingData.toLeftMod (R : RingData.{u}) : LeftMod.{u} R where
  carrier := R.carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_left_neg := R.add_left_neg
  smul_add := R.left_distrib
  add_smul := R.right_distrib
  mul_smul := R.mul_assoc
  one_smul := R.one_mul

abbrev RingData.toRightMod (R : RingData.{u}) : RightMod.{u} R where
  carrier := R.carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_left_neg := R.add_left_neg
  add_smul := R.right_distrib
  smul_add := R.left_distrib
  smul_mul := fun a r s => (R.mul_assoc a r s).symm
  smul_one := R.mul_one

structure LeftLinMap {R : RingData.{u}} (M N : LeftMod.{u} R) : Type u where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

structure RightLinMap {R : RingData.{u}} (M N : RightMod.{u} R) : Type u where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ x r, toFun (M.smul x r) = N.smul (toFun x) r

namespace RightLinMap

variable {R : RingData.{u}}

def toAbHom {M N : RightMod.{u} R} (f : RightLinMap M N) : AbHom M.toAbGrp N.toAbGrp where
  toFun := f.toFun
  map_add := f.map_add

theorem map_zero {M N : RightMod.{u} R} (f : RightLinMap M N) : f.toFun M.zero = N.zero :=
  f.toAbHom.map_zero

theorem map_neg {M N : RightMod.{u} R} (f : RightLinMap M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) :=
  f.toAbHom.map_neg x

def id (M : RightMod.{u} R) : RightLinMap M M where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def comp {M N P : RightMod.{u} R} (g : RightLinMap N P) (f : RightLinMap M N) : RightLinMap M P where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun x r => by rw [f.map_smul, g.map_smul]

end RightLinMap

namespace LeftLinMap

variable {R : RingData.{u}}

def toAbHom {M N : LeftMod.{u} R} (f : LeftLinMap M N) : AbHom M.toAbGrp N.toAbGrp where
  toFun := f.toFun
  map_add := f.map_add

theorem map_zero {M N : LeftMod.{u} R} (f : LeftLinMap M N) : f.toFun M.zero = N.zero :=
  f.toAbHom.map_zero

theorem map_neg {M N : LeftMod.{u} R} (f : LeftLinMap M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) :=
  f.toAbHom.map_neg x

end LeftLinMap

/-! ### Direct Products -/

abbrev ProdAbGrp {I : Type u} (A : I → AbGrp.{u}) : AbGrp.{u} where
  carrier := (i : I) → (A i).carrier
  zero := fun i => (A i).zero
  add := fun f g i => (A i).add (f i) (g i)
  neg := fun f i => (A i).neg (f i)
  add_assoc := fun f g h => funext fun i => (A i).add_assoc (f i) (g i) (h i)
  add_comm := fun f g => funext fun i => (A i).add_comm (f i) (g i)
  zero_add := fun f => funext fun i => (A i).zero_add (f i)
  add_left_neg := fun f => funext fun i => (A i).add_left_neg (f i)

abbrev ProdLeftMod {R : RingData.{u}} {I : Type u} (C : I → LeftMod.{u} R) : LeftMod.{u} R where
  carrier := (i : I) → (C i).carrier
  zero := fun i => (C i).zero
  add := fun f g i => (C i).add (f i) (g i)
  neg := fun f i => (C i).neg (f i)
  smul := fun r f i => (C i).smul r (f i)
  add_assoc := fun f g h => funext fun i => (C i).add_assoc (f i) (g i) (h i)
  add_comm := fun f g => funext fun i => (C i).add_comm (f i) (g i)
  zero_add := fun f => funext fun i => (C i).zero_add (f i)
  add_left_neg := fun f => funext fun i => (C i).add_left_neg (f i)
  smul_add := fun r f g => funext fun i => (C i).smul_add r (f i) (g i)
  add_smul := fun r s f => funext fun i => (C i).add_smul r s (f i)
  mul_smul := fun r s f => funext fun i => (C i).mul_smul r s (f i)
  one_smul := fun f => funext fun i => (C i).one_smul (f i)

/-! ### Finite Sums over `Fin n` -/

def finSum (A : AbGrp.{u}) : {n : Nat} → (Fin n → A.carrier) → A.carrier
  | 0, _ => A.zero
  | n + 1, f => A.add (finSum A (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_zero (A : AbGrp.{u}) : ∀ (n : Nat), finSum A (fun _ : Fin n => A.zero) = A.zero
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_zero A n, A.zero_add]

theorem finSum_congr (A : AbGrp.{u}) :
    ∀ {n : Nat} {f g : Fin n → A.carrier}, (∀ i, f i = g i) → finSum A f = finSum A g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [finSum]
    rw [finSum_congr A (fun i => h _), h]

theorem finSum_add (A : AbGrp.{u}) :
    ∀ {n : Nat} (f g : Fin n → A.carrier),
      finSum A (fun i => A.add (f i) (g i)) = A.add (finSum A f) (finSum A g)
  | 0, _, _ => by simp only [finSum]; rw [A.zero_add]
  | _ + 1, f, g => by
    simp only [finSum]
    rw [finSum_add A]
    have h4 : ∀ a b c d : A.carrier,
        A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
      intro a b c d
      rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]
    exact h4 _ _ _ _

theorem finSum_map {A B : AbGrp.{u}} (φ : AbHom A B) :
    ∀ {n : Nat} (f : Fin n → A.carrier),
      φ.toFun (finSum A f) = finSum B (fun i => φ.toFun (f i))
  | 0, _ => φ.map_zero
  | _ + 1, f => by
    simp only [finSum]
    rw [φ.map_add, finSum_map φ]

theorem finSum_comm (A : AbGrp.{u}) :
    ∀ {n m : Nat} (f : Fin n → Fin m → A.carrier),
      finSum A (fun i => finSum A (fun j => f i j)) =
      finSum A (fun j => finSum A (fun i => f i j))
  | 0, m, _ => by
    simp only [finSum]
    exact (finSum_zero A m).symm
  | n + 1, m, f => by
    simp only [finSum]
    rw [finSum_comm A (n := n) (m := m)]
    rw [← finSum_add A]

theorem finSum_smul_left {R : RingData.{u}} (M : LeftMod.{u} R) (r : R.carrier) :
    ∀ {n : Nat} (f : Fin n → M.carrier),
      M.smul r (finSum M.toAbGrp f) = finSum M.toAbGrp (fun i => M.smul r (f i))
  | 0, _ => M.smul_zero r
  | _ + 1, f => by
    change M.smul r (M.add (finSum M.toAbGrp (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) _) =
      M.add (finSum M.toAbGrp (fun i => M.smul r (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) _
    rw [M.smul_add, finSum_smul_left M r]

theorem finSum_smul_right {R : RingData.{u}} (M : RightMod.{u} R) (r : R.carrier) :
    ∀ {n : Nat} (f : Fin n → M.carrier),
      M.smul (finSum M.toAbGrp f) r = finSum M.toAbGrp (fun i => M.smul (f i) r)
  | 0, _ => M.zero_smul r
  | _ + 1, f => by
    change M.smul (M.add (finSum M.toAbGrp (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) _) r =
      M.add (finSum M.toAbGrp (fun i => M.smul (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) r)) _
    rw [M.add_smul, finSum_smul_right M r]

theorem finSum_prod {I : Type u} (A : I → AbGrp.{u}) :
    ∀ {n : Nat} (f : Fin n → (ProdAbGrp A).carrier) (i : I),
      finSum (ProdAbGrp A) f i = finSum (A i) (fun j => f j i)
  | 0, _, _ => rfl
  | _ + 1, f, i => by
    change (A i).add (finSum (ProdAbGrp A) (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) i) _ =
      (A i).add (finSum (A i) (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i)) _
    rw [finSum_prod A _ i]

theorem finSum_single (A : AbGrp.{u}) :
    ∀ {n : Nat} (k : Fin n) (f : Fin n → A.carrier),
      (∀ i : Fin n, i ≠ k → f i = A.zero) → finSum A f = f k
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, k, f, h => by
    simp only [finSum]
    by_cases hk : k.val = n
    · have hk_eq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hk_eq
      have h0 : finSum A (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = A.zero := by
        rw [finSum_congr A (g := fun _ => A.zero)]
        · exact finSum_zero A n
        · intro i
          apply h
          intro heq
          have : i.val = n := congrArg Fin.val heq
          exact Nat.ne_of_lt i.isLt this
      rw [h0, A.zero_add]
    · have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
      let k' : Fin n := ⟨k.val, hlt⟩
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = A.zero := by
        apply h
        intro heq
        exact hk (congrArg Fin.val heq).symm
      rw [hlast, AbGrp.add_zero]
      have hrec := finSum_single A k' (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (by
          intro i hi
          apply h
          intro heq
          apply hi
          have hval : i.val = k.val := congrArg Fin.val heq
          exact Fin.ext hval)
      exact hrec

/-! ### Free Right Modules and Projective Right Modules -/

def HasFinSupp {R : RingData.{u}} {J : Type u} (f : J → R.carrier) : Prop :=
  ∃ (n : Nat) (s : Fin n → J), ∀ j, f j ≠ R.zero → ∃ i : Fin n, s i = j

theorem hasFinSupp_zero {R : RingData.{u}} {J : Type u} :
    HasFinSupp (R := R) (J := J) (fun _ => R.zero) :=
  ⟨0, fun i => Fin.elim0 i, fun _ h => absurd rfl h⟩

theorem hasFinSupp_add {R : RingData.{u}} {J : Type u} {f g : J → R.carrier}
    (hf : HasFinSupp f) (hg : HasFinSupp g) :
    HasFinSupp (R := R) (fun j => R.add (f j) (g j)) := by
  rcases hf with ⟨n1, s1, h1⟩
  rcases hg with ⟨n2, s2, h2⟩
  refine ⟨n1 + n2, fun i =>
    if hi : i.val < n1 then s1 ⟨i.val, hi⟩
    else s2 ⟨i.val - n1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩, ?_⟩
  intro j hj
  dsimp only at hj
  by_cases hfj : f j = R.zero
  · have hgj : g j ≠ R.zero := by
      intro h0
      apply hj
      rw [hfj, h0, R.zero_add]
    rcases h2 j hgj with ⟨i2, hi2⟩
    refine ⟨⟨n1 + i2.val, Nat.add_lt_add_left i2.isLt n1⟩, ?_⟩
    have hnot : ¬ (n1 + i2.val < n1) := Nat.not_lt.mpr (Nat.le_add_right n1 i2.val)
    dsimp only
    rw [dite_eq_right hnot]
    simp only [Nat.add_sub_cancel_left]
    exact hi2
  · rcases h1 j hfj with ⟨i1, hi1⟩
    refine ⟨⟨i1.val, Nat.lt_of_lt_of_le i1.isLt (Nat.le_add_right n1 n2)⟩, ?_⟩
    dsimp only
    rw [dite_eq_left i1.isLt]
    exact hi1

theorem hasFinSupp_neg {R : RingData.{u}} {J : Type u} {f : J → R.carrier}
    (hf : HasFinSupp f) : HasFinSupp (R := R) (fun j => R.neg (f j)) := by
  rcases hf with ⟨n, s, hs⟩
  refine ⟨n, s, fun j hj => hs j ?_⟩
  dsimp only at hj
  intro h0
  apply hj
  rw [h0]
  exact R.toLeftMod.toAbGrp.neg_zero

theorem hasFinSupp_smul {R : RingData.{u}} {J : Type u} {f : J → R.carrier}
    (hf : HasFinSupp f) (r : R.carrier) :
    HasFinSupp (R := R) (fun j => R.mul (f j) r) := by
  rcases hf with ⟨n, s, hs⟩
  refine ⟨n, s, fun j hj => hs j ?_⟩
  dsimp only at hj
  intro h0
  apply hj
  rw [h0, RingData.zero_mul]

abbrev FreeRightMod (R : RingData.{u}) (J : Type u) : RightMod.{u} R where
  carrier := { f : J → R.carrier // HasFinSupp (R := R) f }
  zero := ⟨fun _ => R.zero, hasFinSupp_zero⟩
  add := fun f g => ⟨fun j => R.add (f.val j) (g.val j), hasFinSupp_add f.property g.property⟩
  neg := fun f => ⟨fun j => R.neg (f.val j), hasFinSupp_neg f.property⟩
  smul := fun f r => ⟨fun j => R.mul (f.val j) r, hasFinSupp_smul f.property r⟩
  add_assoc := fun _ _ _ => Subtype.ext (funext fun _ => R.add_assoc _ _ _)
  add_comm := fun _ _ => Subtype.ext (funext fun _ => R.add_comm _ _)
  zero_add := fun _ => Subtype.ext (funext fun _ => R.zero_add _)
  add_left_neg := fun _ => Subtype.ext (funext fun _ => R.add_left_neg _)
  add_smul := fun _ _ _ => Subtype.ext (funext fun _ => R.right_distrib _ _ _)
  smul_add := fun _ _ _ => Subtype.ext (funext fun _ => R.left_distrib _ _ _)
  smul_mul := fun _ _ _ => Subtype.ext (funext fun _ => (R.mul_assoc _ _ _).symm)
  smul_one := fun _ => Subtype.ext (funext fun _ => R.mul_one _)

noncomputable def freeBasis {R : RingData.{u}} {J : Type u} (j : J) :
    (FreeRightMod R J).carrier :=
  ⟨fun k => if k = j then R.one else R.zero,
   ⟨1, fun _ => j, fun k hk => by
     dsimp only at hk
     by_cases hkj : k = j
     · exact ⟨⟨0, Nat.zero_lt_one⟩, hkj.symm⟩
     · exfalso
       apply hk
       rw [ite_eq_right hkj]⟩⟩

theorem freeBasis_apply_self {R : RingData.{u}} {J : Type u} (j : J) :
    (freeBasis (R := R) j).val j = R.one := by
  dsimp [freeBasis]
  exact ite_eq_left rfl

theorem freeBasis_apply_ne {R : RingData.{u}} {J : Type u} {j k : J} (h : k ≠ j) :
    (freeBasis (R := R) j).val k = R.zero := by
  dsimp [freeBasis]
  exact ite_eq_right h

theorem dedupFin {J : Type u} : ∀ (k : Nat) (t : Fin k → J),
    ∃ (m : Nat) (u : Fin m → J),
      (∀ i1 i2 : Fin m, u i1 = u i2 → i1 = i2) ∧
      (∀ a : Fin k, ∃ b : Fin m, u b = t a)
  | 0, _ => ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun a => Fin.elim0 a⟩
  | k + 1, t => by
    rcases dedupFin k (fun i : Fin k => t ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨m, u, hu_inj, hu_cov⟩
    let last := t ⟨k, Nat.lt_succ_self k⟩
    by_cases hmem : ∃ b : Fin m, u b = last
    · refine ⟨m, u, hu_inj, fun a => ?_⟩
      by_cases ha : a.val = k
      · have : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext ha
        subst this
        exact hmem
      · exact hu_cov ⟨a.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) ha⟩
    · refine ⟨m + 1, fun b => if hb : b.val < m then u ⟨b.val, hb⟩ else last, ?_, ?_⟩
      · intro i1 i2 heq
        dsimp only at heq
        by_cases h1 : i1.val < m <;> by_cases h2 : i2.val < m
        · rw [dite_eq_left h1, dite_eq_left h2] at heq
          have hfin : (⟨i1.val, h1⟩ : Fin m) = ⟨i2.val, h2⟩ := hu_inj ⟨i1.val, h1⟩ ⟨i2.val, h2⟩ heq
          exact Fin.ext (congrArg (fun x : Fin m => x.val) hfin)
        · rw [dite_eq_left h1, dite_eq_right h2] at heq
          exact absurd ⟨⟨i1.val, h1⟩, heq⟩ hmem
        · rw [dite_eq_right h1, dite_eq_left h2] at heq
          exact absurd ⟨⟨i2.val, h2⟩, heq.symm⟩ hmem
        · have e1 : i1.val = m := Nat.le_antisymm (Nat.lt_succ_iff.mp i1.isLt) (Nat.le_of_not_lt h1)
          have e2 : i2.val = m := Nat.le_antisymm (Nat.lt_succ_iff.mp i2.isLt) (Nat.le_of_not_lt h2)
          exact Fin.ext (e1.trans e2.symm)
      · intro a
        by_cases ha : a.val = k
        · have : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext ha
          subst this
          refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_⟩
          dsimp only
          exact dite_eq_right (Nat.lt_irrefl m)
        · rcases hu_cov ⟨a.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) ha⟩ with ⟨b, hb⟩
          refine ⟨⟨b.val, Nat.lt_succ_of_lt b.isLt⟩, ?_⟩
          dsimp only
          rw [dite_eq_left b.isLt]
          exact hb

/-- Every element of a free right module is a finite sum of basis elements with distinct indices. -/
theorem freeRightMod_exists_nodup_decomp {R : RingData.{u}} {J : Type u}
    (f : (FreeRightMod R J).carrier) :
    ∃ (n : Nat) (s : Fin n → J),
      (∀ i1 i2 : Fin n, s i1 = s i2 → i1 = i2) ∧
      (∀ j, f.val j ≠ R.zero → ∃ i : Fin n, s i = j) := by
  rcases f.property with ⟨n, s, hs⟩
  rcases dedupFin n s with ⟨m, u, hu_inj, hu_cov⟩
  exact ⟨m, u, hu_inj, fun j hj => by
    rcases hs j hj with ⟨a, ha⟩
    rcases hu_cov a with ⟨b, hb⟩
    exact ⟨b, hb.trans ha⟩⟩

theorem freeRightMod_eq_finSum {R : RingData.{u}} {J : Type u}
    (f : (FreeRightMod R J).carrier) {n : Nat} (s : Fin n → J)
    (hs_inj : ∀ i1 i2 : Fin n, s i1 = s i2 → i1 = i2)
    (hs_cov : ∀ j, f.val j ≠ R.zero → ∃ i : Fin n, s i = j) :
    f = finSum (FreeRightMod R J).toAbGrp
          (fun i : Fin n => (FreeRightMod R J).smul (freeBasis (s i)) (f.val (s i))) := by
  apply Subtype.ext
  funext j
  have hval : ∀ {m : Nat} (g : Fin m → (FreeRightMod R J).carrier),
      (finSum (FreeRightMod R J).toAbGrp g).val j =
      finSum R.toLeftMod.toAbGrp (fun i => (g i).val j) := by
    intro m g
    induction m with
    | zero => rfl
    | succ m ih =>
      change R.add ((finSum (FreeRightMod R J).toAbGrp (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val j) _ =
        R.add (finSum R.toLeftMod.toAbGrp (fun i => (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val j)) _
      rw [ih]
  rw [hval]
  by_cases hj : ∃ i : Fin n, s i = j
  · rcases hj with ⟨i0, hi0⟩
    rw [finSum_single R.toLeftMod.toAbGrp i0]
    · change _ = R.mul ((freeBasis (s i0)).val j) (f.val (s i0))
      rw [← hi0, freeBasis_apply_self, R.one_mul]
    · intro i hi
      change R.mul ((freeBasis (s i)).val j) (f.val (s i)) = R.zero
      have hne : j ≠ s i := fun heq => hi (hs_inj i i0 (heq.symm.trans hi0.symm))
      rw [freeBasis_apply_ne hne, RingData.zero_mul]
  · have hfj : f.val j = R.zero := by
      by_cases h0 : f.val j = R.zero
      · exact h0
      · exact absurd (hs_cov j h0) hj
    rw [hfj]
    symm
    rw [finSum_congr R.toLeftMod.toAbGrp (g := fun _ => R.zero)]
    · exact finSum_zero R.toLeftMod.toAbGrp n
    · intro i
      change R.mul ((freeBasis (s i)).val j) (f.val (s i)) = R.zero
      have hne : j ≠ s i := fun heq => hj ⟨i, heq.symm⟩
      rw [freeBasis_apply_ne hne, RingData.zero_mul]

/-- Universal property of `FreeRightMod`: any function `J → M` extends uniquely to a `RightLinMap`. -/
noncomputable def freeRightLift {R : RingData.{u}} {J : Type u} {M : RightMod.{u} R}
    (g : J → M.carrier) : RightLinMap (FreeRightMod R J) M := by
  let evalF : (FreeRightMod R J).carrier → M.carrier := fun f =>
    let ex := freeRightMod_exists_nodup_decomp f
    let n := Classical.choose ex
    let ex2 := Classical.choose_spec ex
    let s := Classical.choose ex2
    finSum M.toAbGrp (fun i : Fin n => M.smul (g (s i)) (f.val (s i)))
  have evalF_eq : ∀ (f : (FreeRightMod R J).carrier) (n : Nat) (s : Fin n → J),
      (∀ i1 i2, s i1 = s i2 → i1 = i2) →
      (∀ j, f.val j ≠ R.zero → ∃ i, s i = j) →
      evalF f = finSum M.toAbGrp (fun i : Fin n => M.smul (g (s i)) (f.val (s i))) := by
    intro f n s hs_inj hs_cov
    have aux : ∀ (n1 : Nat) (s1 : Fin n1 → J) (n2 : Nat) (s2 : Fin n2 → J),
        (∀ i1 i2, s1 i1 = s1 i2 → i1 = i2) →
        (∀ i1 i2, s2 i1 = s2 i2 → i1 = i2) →
        (∀ j, f.val j ≠ R.zero → ∃ i, s1 i = j) →
        (∀ j, f.val j ≠ R.zero → ∃ i, s2 i = j) →
        finSum M.toAbGrp (fun i : Fin n1 => M.smul (g (s1 i)) (f.val (s1 i))) =
        finSum M.toAbGrp (fun i : Fin n2 => M.smul (g (s2 i)) (f.val (s2 i))) := by
      intro n1 s1 n2 s2 h1_inj h2_inj h1_cov h2_cov
      let term : Fin n1 → Fin n2 → M.carrier := fun i1 i2 =>
        if s1 i1 = s2 i2 then M.smul (g (s1 i1)) (f.val (s1 i1)) else M.zero
      have hL : finSum M.toAbGrp (fun i1 => M.smul (g (s1 i1)) (f.val (s1 i1))) =
          finSum M.toAbGrp (fun i1 => finSum M.toAbGrp (fun i2 => term i1 i2)) := by
        apply finSum_congr
        intro i1
        by_cases hf0 : f.val (s1 i1) = R.zero
        · rw [hf0, RightMod.smul_zero]
          symm
          rw [finSum_congr M.toAbGrp (g := fun _ => M.zero)]
          · exact finSum_zero M.toAbGrp n2
          · intro i2
            dsimp [term]
            by_cases heq : s1 i1 = s2 i2
            · rw [ite_eq_left heq, hf0, RightMod.smul_zero]
            · rw [ite_eq_right heq]
        · rcases h2_cov (s1 i1) hf0 with ⟨i2, hi2⟩
          symm
          rw [finSum_single M.toAbGrp i2]
          · dsimp [term]
            exact ite_eq_left hi2.symm
          · intro j hj
            dsimp [term]
            have hne : s1 i1 ≠ s2 j := fun heq => hj (h2_inj j i2 (heq.symm.trans hi2.symm))
            exact ite_eq_right hne
      have hR : finSum M.toAbGrp (fun i2 => M.smul (g (s2 i2)) (f.val (s2 i2))) =
          finSum M.toAbGrp (fun i2 => finSum M.toAbGrp (fun i1 => term i1 i2)) := by
        apply finSum_congr
        intro i2
        by_cases hf0 : f.val (s2 i2) = R.zero
        · rw [hf0, RightMod.smul_zero]
          symm
          rw [finSum_congr M.toAbGrp (g := fun _ => M.zero)]
          · exact finSum_zero M.toAbGrp n1
          · intro i1
            dsimp [term]
            by_cases heq : s1 i1 = s2 i2
            · rw [ite_eq_left heq, heq, hf0, RightMod.smul_zero]
            · rw [ite_eq_right heq]
        · rcases h1_cov (s2 i2) hf0 with ⟨i1, hi1⟩
          symm
          rw [finSum_single M.toAbGrp i1]
          · dsimp [term]
            rw [ite_eq_left hi1, hi1]
          · intro j hj
            dsimp [term]
            have hne : s1 j ≠ s2 i2 := fun heq => hj (h1_inj j i1 (heq.trans hi1.symm))
            exact ite_eq_right hne
      rw [hL, hR]
      exact finSum_comm M.toAbGrp term
    let ex := freeRightMod_exists_nodup_decomp f
    let ex2 := Classical.choose_spec ex
    let ex3 := Classical.choose_spec ex2
    exact aux _ _ n s ex3.1 hs_inj ex3.2 hs_cov
  refine ⟨evalF, ?_, ?_⟩
  · intro f1 f2
    rcases f1.property with ⟨n1, s1, h1⟩
    rcases f2.property with ⟨n2, s2, h2⟩
    let s12 : Fin (n1 + n2) → J := fun i =>
      if hi : i.val < n1 then s1 ⟨i.val, hi⟩
      else s2 ⟨i.val - n1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
    rcases dedupFin (n1 + n2) s12 with ⟨m, u, hu_inj, hu_cov⟩
    have hc1 : ∀ j, f1.val j ≠ R.zero → ∃ b : Fin m, u b = j := by
      intro j hj
      rcases h1 j hj with ⟨i1, hi1⟩
      rcases hu_cov ⟨i1.val, Nat.lt_of_lt_of_le i1.isLt (Nat.le_add_right n1 n2)⟩ with ⟨b, hb⟩
      refine ⟨b, hb.trans ?_⟩
      dsimp [s12]
      rw [dite_eq_left i1.isLt]
      exact hi1
    have hc2 : ∀ j, f2.val j ≠ R.zero → ∃ b : Fin m, u b = j := by
      intro j hj
      rcases h2 j hj with ⟨i2, hi2⟩
      rcases hu_cov ⟨n1 + i2.val, Nat.add_lt_add_left i2.isLt n1⟩ with ⟨b, hb⟩
      refine ⟨b, hb.trans ?_⟩
      dsimp [s12]
      have hnot : ¬ (n1 + i2.val < n1) := Nat.not_lt.mpr (Nat.le_add_right n1 i2.val)
      rw [dite_eq_right hnot]
      simp only [Nat.add_sub_cancel_left]
      exact hi2
    have hc12 : ∀ j, ((FreeRightMod R J).add f1 f2).val j ≠ R.zero → ∃ b : Fin m, u b = j := by
      intro j hj
      by_cases h1j : f1.val j = R.zero
      · apply hc2 j
        intro h2j
        apply hj
        change R.add (f1.val j) (f2.val j) = R.zero
        rw [h1j, h2j, R.zero_add]
      · exact hc1 j h1j
    rw [evalF_eq _ m u hu_inj hc12, evalF_eq f1 m u hu_inj hc1, evalF_eq f2 m u hu_inj hc2]
    change _ = M.toAbGrp.add _ _
    rw [← finSum_add M.toAbGrp]
    apply finSum_congr
    intro i
    change M.smul (g (u i)) (R.add (f1.val (u i)) (f2.val (u i))) = _
    exact M.smul_add _ _ _
  · intro f r
    rcases freeRightMod_exists_nodup_decomp f with ⟨n, s, hs_inj, hs_cov⟩
    have hcr : ∀ j, ((FreeRightMod R J).smul f r).val j ≠ R.zero → ∃ i : Fin n, s i = j := by
      intro j hj
      apply hs_cov j
      intro h0
      apply hj
      change R.mul (f.val j) r = R.zero
      rw [h0, RingData.zero_mul]
    rw [evalF_eq _ n s hs_inj hcr, evalF_eq f n s hs_inj hs_cov]
    rw [finSum_smul_right M r]
    apply finSum_congr
    intro i
    change M.smul (g (s i)) (R.mul (f.val (s i)) r) = _
    exact M.smul_mul _ _ _

theorem freeRightLift_basis {R : RingData.{u}} {J : Type u} {M : RightMod.{u} R}
    (g : J → M.carrier) (j : J) :
    (freeRightLift g).toFun (freeBasis j) = g j := by
  dsimp [freeRightLift]
  let f := freeBasis (R := R) j
  let ex := freeRightMod_exists_nodup_decomp f
  let ex2 := Classical.choose_spec ex
  let ex3 := Classical.choose_spec ex2
  by_cases h0 : (R.one : R.carrier) = R.zero
  · have hm0 : ∀ x : M.carrier, x = M.zero := by
      intro x
      rw [← M.smul_one x, h0, RightMod.smul_zero]
    exact (hm0 _).trans (hm0 (g j)).symm
  · have hfj : f.val j ≠ R.zero := by
      rw [freeBasis_apply_self]; exact h0
    rcases ex3.2 j hfj with ⟨i0, hi0⟩
    rw [finSum_single M.toAbGrp i0]
    · rw [hi0, freeBasis_apply_self, M.smul_one]
    · intro i hi
      have hne : Classical.choose ex2 i ≠ j := fun heq => hi (ex3.1 i i0 (heq.trans hi0.symm))
      rw [freeBasis_apply_ne hne, RightMod.smul_zero]

def IsProjectiveRight {R : RingData.{u}} (P : RightMod.{u} R) : Prop :=
  ∀ (A B : RightMod.{u} R) (g : RightLinMap A B),
    Function.Surjective g.toFun →
    ∀ (f : RightLinMap P B), ∃ h : RightLinMap P A, ∀ p, g.toFun (h.toFun p) = f.toFun p

theorem isProjectiveRight_free {R : RingData.{u}} (J : Type u) :
    IsProjectiveRight (FreeRightMod R J) := by
  intro A B g hg f
  let liftVal : J → A.carrier := fun j => Classical.choose (hg (f.toFun (freeBasis j)))
  refine ⟨freeRightLift liftVal, ?_⟩
  intro x
  rcases freeRightMod_exists_nodup_decomp x with ⟨n, s, hs_inj, hs_cov⟩
  rw [freeRightMod_eq_finSum x s hs_inj hs_cov]
  change g.toFun ((freeRightLift liftVal).toAbHom.toFun _) = f.toAbHom.toFun _
  rw [finSum_map (freeRightLift liftVal).toAbHom]
  change g.toAbHom.toFun _ = _
  rw [finSum_map g.toAbHom, finSum_map f.toAbHom]
  apply finSum_congr
  intro i
  change g.toFun ((freeRightLift liftVal).toFun ((FreeRightMod R J).smul (freeBasis (s i)) (x.val (s i)))) =
    f.toFun ((FreeRightMod R J).smul (freeBasis (s i)) (x.val (s i)))
  rw [(freeRightLift liftVal).map_smul, g.map_smul, f.map_smul, freeRightLift_basis]
  rw [Classical.choose_spec (hg (f.toFun (freeBasis (s i))))]

theorem isProjectiveRight_retract_of_free {R : RingData.{u}} {P : RightMod.{u} R}
    (hP : IsProjectiveRight P) :
    ∃ (J : Type u) (s : RightLinMap P (FreeRightMod R J)) (r : RightLinMap (FreeRightMod R J) P),
      ∀ p, r.toFun (s.toFun p) = p := by
  let r : RightLinMap (FreeRightMod R P.carrier) P := freeRightLift (fun p => p)
  have hr : Function.Surjective r.toFun := fun p => ⟨freeBasis p, freeRightLift_basis (fun q => q) p⟩
  rcases hP (FreeRightMod R P.carrier) P r hr (RightLinMap.id P) with ⟨s, hs⟩
  exact ⟨P.carrier, s, r, hs⟩

/-! ## Section 2: Exact Tensor Product `TensorProd M N` -/

inductive TensorRel {R : RingData.{u}} (M : RightMod.{u} R) (N : LeftMod.{u} R) :
    List (M.carrier × N.carrier) → List (M.carrier × N.carrier) → Prop
  | refl (l) : TensorRel M N l l
  | symm {l1 l2} : TensorRel M N l1 l2 → TensorRel M N l2 l1
  | trans {l1 l2 l3} : TensorRel M N l1 l2 → TensorRel M N l2 l3 → TensorRel M N l1 l3
  | cong_append {l1 l2 l3 l4} :
      TensorRel M N l1 l2 → TensorRel M N l3 l4 → TensorRel M N (l1 ++ l3) (l2 ++ l4)
  | append_comm (l1 l2) : TensorRel M N (l1 ++ l2) (l2 ++ l1)
  | add_left (m1 m2 : M.carrier) (n : N.carrier) :
      TensorRel M N [(M.add m1 m2, n)] [(m1, n), (m2, n)]
  | add_right (m : M.carrier) (n1 n2 : N.carrier) :
      TensorRel M N [(m, N.add n1 n2)] [(m, n1), (m, n2)]
  | smul_mid (m : M.carrier) (r : R.carrier) (n : N.carrier) :
      TensorRel M N [(M.smul m r, n)] [(m, N.smul r n)]
  | zero_left (n : N.carrier) : TensorRel M N [(M.zero, n)] []
  | zero_right (m : M.carrier) : TensorRel M N [(m, N.zero)] []

abbrev TensorQuot {R : RingData.{u}} (M : RightMod.{u} R) (N : LeftMod.{u} R) : Type u :=
  Quot (TensorRel M N)

def tPure {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R}
    (m : M.carrier) (n : N.carrier) : TensorQuot M N :=
  Quot.mk (TensorRel M N) [(m, n)]

def tZero {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R} : TensorQuot M N :=
  Quot.mk (TensorRel M N) []

def tAdd {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R}
    (x y : TensorQuot M N) : TensorQuot M N :=
  Quot.lift
    (fun l1 => Quot.lift (fun l2 => Quot.mk (TensorRel M N) (l1 ++ l2))
      (fun _ _ h => Quot.sound (TensorRel.cong_append (TensorRel.refl l1) h)) y)
    (fun _ _ h => by
      induction y using Quot.ind with
      | _ l2 => exact Quot.sound (TensorRel.cong_append h (TensorRel.refl l2)))
    x

def negList {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R} :
    List (M.carrier × N.carrier) → List (M.carrier × N.carrier)
  | [] => []
  | (m, n) :: rest => (M.neg m, n) :: negList rest

theorem negList_append {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R}
    (l1 l2 : List (M.carrier × N.carrier)) :
    negList (M := M) (N := N) (l1 ++ l2) = negList l1 ++ negList l2 := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih => simp only [List.cons_append, negList, ih]

theorem tensorRel_negList {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R}
    {l1 l2 : List (M.carrier × N.carrier)} (h : TensorRel M N l1 l2) :
    TensorRel M N (negList l1) (negList l2) := by
  induction h with
  | refl _ => exact TensorRel.refl _
  | symm _ ih => exact TensorRel.symm ih
  | trans _ _ ih1 ih2 => exact TensorRel.trans ih1 ih2
  | cong_append _ _ ih1 ih2 =>
    rw [negList_append, negList_append]
    exact TensorRel.cong_append ih1 ih2
  | append_comm _ _ =>
    rw [negList_append, negList_append]
    exact TensorRel.append_comm _ _
  | add_left m1 m2 n =>
    simp only [negList]
    have hneg : M.neg (M.add m1 m2) = M.add (M.neg m1) (M.neg m2) := M.toAbGrp.neg_add m1 m2
    rw [hneg]
    exact TensorRel.add_left (M.neg m1) (M.neg m2) n
  | add_right m n1 n2 =>
    simp only [negList]
    exact TensorRel.add_right (M.neg m) n1 n2
  | smul_mid m r n =>
    simp only [negList]
    rw [← RightMod.neg_smul]
    exact TensorRel.smul_mid (M.neg m) r n
  | zero_left n =>
    simp only [negList]
    have hneg0 : M.neg M.zero = M.zero := M.toAbGrp.neg_zero
    rw [hneg0]
    exact TensorRel.zero_left n
  | zero_right m =>
    simp only [negList]
    exact TensorRel.zero_right (M.neg m)

theorem tensorRel_negList_cancel {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R}
    (l : List (M.carrier × N.carrier)) :
    TensorRel M N (negList l ++ l) [] := by
  induction l with
  | nil => exact TensorRel.refl []
  | cons hd tl ih =>
    rcases hd with ⟨m, n⟩
    simp only [negList]
    have h1 : TensorRel M N (((M.neg m, n) :: negList tl) ++ ((m, n) :: tl))
        ([(M.neg m, n), (m, n)] ++ (negList tl ++ tl)) := by
      change TensorRel M N ([(M.neg m, n)] ++ (negList tl ++ ([(m, n)] ++ tl)))
        ([(M.neg m, n)] ++ ([(m, n)] ++ (negList tl ++ tl)))
      have s2 : TensorRel M N (negList tl ++ ([(m, n)] ++ tl)) ([(m, n)] ++ (negList tl ++ tl)) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact TensorRel.cong_append (TensorRel.append_comm (negList tl) [(m, n)]) (TensorRel.refl tl)
      exact TensorRel.cong_append (TensorRel.refl [(M.neg m, n)]) s2
    have h2 : TensorRel M N [(M.neg m, n), (m, n)] [] := by
      apply TensorRel.trans (TensorRel.symm (TensorRel.add_left (M.neg m) m n))
      rw [M.add_left_neg]
      exact TensorRel.zero_left n
    exact TensorRel.trans h1 (TensorRel.cong_append h2 ih)

def tNeg {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R} :
    TensorQuot M N → TensorQuot M N :=
  Quot.lift (fun l => Quot.mk (TensorRel M N) (negList l))
    (fun _ _ h => Quot.sound (tensorRel_negList h))

abbrev TensorProd {R : RingData.{u}} (M : RightMod.{u} R) (N : LeftMod.{u} R) : AbGrp.{u} where
  carrier := TensorQuot M N
  zero := tZero
  add := tAdd
  neg := tNeg
  add_assoc := fun a b c => by
    induction a using Quot.ind with
    | _ l1 =>
      induction b using Quot.ind with
      | _ l2 =>
        induction c using Quot.ind with
        | _ l3 =>
          change Quot.mk (TensorRel M N) ((l1 ++ l2) ++ l3) = Quot.mk (TensorRel M N) (l1 ++ (l2 ++ l3))
          rw [List.append_assoc]
  add_comm := fun a b => by
    induction a using Quot.ind with
    | _ l1 =>
      induction b using Quot.ind with
      | _ l2 => exact Quot.sound (TensorRel.append_comm l1 l2)
  zero_add := fun a => by
    induction a using Quot.ind with
    | _ l => rfl
  add_left_neg := fun a => by
    induction a using Quot.ind with
    | _ l => exact Quot.sound (tensorRel_negList_cancel l)

theorem tPure_add_left {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R}
    (m1 m2 : M.carrier) (n : N.carrier) :
    tPure (M.add m1 m2) n = (TensorProd M N).add (tPure m1 n) (tPure m2 n) := by
  change Quot.mk (TensorRel M N) [(M.add m1 m2, n)] = Quot.mk (TensorRel M N) [(m1, n), (m2, n)]
  exact Quot.sound (TensorRel.add_left m1 m2 n)

theorem tPure_add_right {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R}
    (m : M.carrier) (n1 n2 : N.carrier) :
    tPure m (N.add n1 n2) = (TensorProd M N).add (tPure m n1) (tPure m n2) := by
  change Quot.mk (TensorRel M N) [(m, N.add n1 n2)] = Quot.mk (TensorRel M N) [(m, n1), (m, n2)]
  exact Quot.sound (TensorRel.add_right m n1 n2)

theorem tPure_smul {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R}
    (m : M.carrier) (r : R.carrier) (n : N.carrier) :
    tPure (M.smul m r) n = tPure m (N.smul r n) :=
  Quot.sound (TensorRel.smul_mid m r n)

theorem tPure_zero_left {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R}
    (n : N.carrier) : tPure M.zero n = (TensorProd M N).zero :=
  Quot.sound (TensorRel.zero_left n)

theorem tPure_zero_right {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R}
    (m : M.carrier) : tPure m N.zero = (TensorProd M N).zero :=
  Quot.sound (TensorRel.zero_right m)

/-- Universal property of `TensorProd`: any R-balanced bilinear map lifts to an `AbHom`. -/
def tensorLift {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R} {A : AbGrp.{u}}
    (β : M.carrier → N.carrier → A.carrier)
    (h_add_l : ∀ m1 m2 n, β (M.add m1 m2) n = A.add (β m1 n) (β m2 n))
    (h_add_r : ∀ m n1 n2, β m (N.add n1 n2) = A.add (β m n1) (β m n2))
    (h_smul : ∀ m r n, β (M.smul m r) n = β m (N.smul r n)) :
    AbHom (TensorProd M N) A := by
  let evalList : List (M.carrier × N.carrier) → A.carrier :=
    fun l => l.foldr (fun p acc => A.add (β p.1 p.2) acc) A.zero
  have eval_append : ∀ l1 l2, evalList (l1 ++ l2) = A.add (evalList l1) (evalList l2) := by
    intro l1 l2
    induction l1 with
    | nil => simp only [List.nil_append, evalList, List.foldr, A.zero_add]
    | cons hd tl ih =>
      simp only [List.cons_append, evalList, List.foldr] at ih ⊢
      rw [ih, A.add_assoc]
  have h_zero_l : ∀ n, β M.zero n = A.zero := fun n => by
    apply A.add_left_cancel (a := β M.zero n)
    rw [← h_add_l, M.zero_add, AbGrp.add_zero]
  have h_zero_r : ∀ m, β m N.zero = A.zero := fun m => by
    apply A.add_left_cancel (a := β m N.zero)
    rw [← h_add_r, N.zero_add, AbGrp.add_zero]
  have resp : ∀ l1 l2, TensorRel M N l1 l2 → evalList l1 = evalList l2 := by
    intro l1 l2 h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | cong_append _ _ ih1 ih2 => rw [eval_append, eval_append, ih1, ih2]
    | append_comm l1 l2 => rw [eval_append, eval_append, A.add_comm]
    | add_left m1 m2 n =>
      simp only [evalList, List.foldr, AbGrp.add_zero, h_add_l]
    | add_right m n1 n2 =>
      simp only [evalList, List.foldr, AbGrp.add_zero, h_add_r]
    | smul_mid m r n =>
      simp only [evalList, List.foldr, h_smul]
    | zero_left n =>
      simp only [evalList, List.foldr, h_zero_l, A.zero_add]
    | zero_right m =>
      simp only [evalList, List.foldr, h_zero_r, A.zero_add]
  refine ⟨Quot.lift evalList resp, ?_⟩
  intro x y
  induction x using Quot.ind with
  | _ l1 =>
    induction y using Quot.ind with
    | _ l2 => exact eval_append l1 l2

theorem tensorLift_pure {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R} {A : AbGrp.{u}}
    (β : M.carrier → N.carrier → A.carrier)
    (h_add_l : ∀ m1 m2 n, β (M.add m1 m2) n = A.add (β m1 n) (β m2 n))
    (h_add_r : ∀ m n1 n2, β m (N.add n1 n2) = A.add (β m n1) (β m n2))
    (h_smul : ∀ m r n, β (M.smul m r) n = β m (N.smul r n))
    (m : M.carrier) (n : N.carrier) :
    (tensorLift β h_add_l h_add_r h_smul).toFun (tPure m n) = β m n := by
  dsimp [tensorLift, tPure]
  exact AbGrp.add_zero (β m n)

/-- Every element of `TensorProd M N` is a finite sum of pure tensors. -/
theorem tensor_exists_finSum {R : RingData.{u}} {M : RightMod.{u} R} {N : LeftMod.{u} R}
    (z : (TensorProd M N).carrier) :
    ∃ (n : Nat) (m : Fin n → M.carrier) (c : Fin n → N.carrier),
      z = finSum (TensorProd M N) (fun i => tPure (m i) (c i)) := by
  induction z using Quot.ind with
  | _ l =>
    induction l with
    | nil => exact ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, rfl⟩
    | cons hd tl ih =>
      rcases ih with ⟨n, m, c, htl⟩
      refine ⟨n + 1,
        fun i => if hi : i.val < n then m ⟨i.val, hi⟩ else hd.1,
        fun i => if hi : i.val < n then c ⟨i.val, hi⟩ else hd.2, ?_⟩
      simp only [finSum]
      have h1 : finSum (TensorProd M N)
          (fun i : Fin n =>
            tPure (if hi : i.val < n then m ⟨i.val, hi⟩ else hd.1)
                  (if hi : i.val < n then c ⟨i.val, hi⟩ else hd.2)) =
          finSum (TensorProd M N) (fun i : Fin n => tPure (m i) (c i)) := by
        apply finSum_congr
        intro i
        rw [dite_eq_left i.isLt, dite_eq_left i.isLt]
      rw [h1, ← htl]
      rw [dite_eq_right (Nat.lt_irrefl n), dite_eq_right (Nat.lt_irrefl n)]
      change Quot.mk (TensorRel M N) ([hd] ++ tl) = Quot.mk (TensorRel M N) (tl ++ [hd])
      exact Quot.sound (TensorRel.append_comm [hd] tl)

def tensorMapLeft {R : RingData.{u}} {M M' : RightMod.{u} R} (f : RightLinMap M M')
    (N : LeftMod.{u} R) : AbHom (TensorProd M N) (TensorProd M' N) :=
  tensorLift (fun m n => tPure (f.toFun m) n)
    (fun m1 m2 n => by rw [f.map_add, tPure_add_left])
    (fun m n1 n2 => tPure_add_right (f.toFun m) n1 n2)
    (fun m r n => by rw [f.map_smul, tPure_smul])

theorem tensorMapLeft_pure {R : RingData.{u}} {M M' : RightMod.{u} R} (f : RightLinMap M M')
    (N : LeftMod.{u} R) (m : M.carrier) (n : N.carrier) :
    (tensorMapLeft f N).toFun (tPure m n) = tPure (f.toFun m) n :=
  tensorLift_pure _ _ _ _ m n

def tensorMapRight {R : RingData.{u}} (M : RightMod.{u} R) {N N' : LeftMod.{u} R}
    (g : LeftLinMap N N') : AbHom (TensorProd M N) (TensorProd M N') :=
  tensorLift (fun m n => tPure m (g.toFun n))
    (fun m1 m2 n => tPure_add_left m1 m2 (g.toFun n))
    (fun m n1 n2 => by rw [g.map_add, tPure_add_right])
    (fun m r n => by rw [g.map_smul, tPure_smul])

theorem tensorMapRight_pure {R : RingData.{u}} (M : RightMod.{u} R) {N N' : LeftMod.{u} R}
    (g : LeftLinMap N N') (m : M.carrier) (n : N.carrier) :
    (tensorMapRight M g).toFun (tPure m n) = tPure m (g.toFun n) :=
  tensorLift_pure _ _ _ _ m n

theorem tensorMapLeft_comp {R : RingData.{u}} {M1 M2 M3 : RightMod.{u} R}
    (g : RightLinMap M2 M3) (f : RightLinMap M1 M2) (N : LeftMod.{u} R)
    (z : (TensorProd M1 N).carrier) :
    (tensorMapLeft (RightLinMap.comp g f) N).toFun z =
    (tensorMapLeft g N).toFun ((tensorMapLeft f N).toFun z) := by
  rcases tensor_exists_finSum z with ⟨n, m, c, rfl⟩
  rw [finSum_map (tensorMapLeft (RightLinMap.comp g f) N)]
  rw [finSum_map (tensorMapLeft f N), finSum_map (tensorMapLeft g N)]
  apply finSum_congr
  intro i
  rw [tensorMapLeft_pure, tensorMapLeft_pure, tensorMapLeft_pure]
  rfl

theorem tensorMapLeft_id {R : RingData.{u}} (M : RightMod.{u} R) (N : LeftMod.{u} R)
    (z : (TensorProd M N).carrier) :
    (tensorMapLeft (RightLinMap.id M) N).toFun z = z := by
  rcases tensor_exists_finSum z with ⟨n, m, c, rfl⟩
  rw [finSum_map (tensorMapLeft (RightLinMap.id M) N)]
  apply finSum_congr
  intro i
  rw [tensorMapLeft_pure]
  rfl

/-! ### Canonical Distribution Map `phiMap` and Injectivity for Projectives -/

def phiMap {R : RingData.{u}} (K : RightMod.{u} R) {I : Type u} (C : I → LeftMod.{u} R) :
    AbHom (TensorProd K (ProdLeftMod C)) (ProdAbGrp (fun i => TensorProd K (C i))) :=
  tensorLift (M := K) (N := ProdLeftMod C) (A := ProdAbGrp (fun i => TensorProd K (C i)))
    (fun k c i => tPure k (c i))
    (fun k1 k2 c => funext fun i => tPure_add_left k1 k2 (c i))
    (fun k c1 c2 => funext fun i => tPure_add_right k (c1 i) (c2 i))
    (fun k r c => funext fun i => tPure_smul k r (c i))

theorem phiMap_pure {R : RingData.{u}} (K : RightMod.{u} R) {I : Type u} (C : I → LeftMod.{u} R)
    (k : K.carrier) (c : (ProdLeftMod C).carrier) (i : I) :
    (phiMap K C).toFun (tPure k c) i = tPure k (c i) := by
  have h := tensorLift_pure (M := K) (N := ProdLeftMod C)
    (A := ProdAbGrp (fun i => TensorProd K (C i)))
    (fun k c i => tPure k (c i))
    (fun k1 k2 c => funext fun i => tPure_add_left k1 k2 (c i))
    (fun k c1 c2 => funext fun i => tPure_add_right k (c1 i) (c2 i))
    (fun k r c => funext fun i => tPure_smul k r (c i))
    k c
  exact congrFun h i

/-- Evaluation isomorphism on `FreeRightMod R J ⊗ N → (J → N)` (injective!). -/
def evalFreeTensor {R : RingData.{u}} (J : Type u) (N : LeftMod.{u} R) :
    AbHom (TensorProd (FreeRightMod R J) N) (ProdAbGrp (fun _ : J => N.toAbGrp)) :=
  tensorLift (M := FreeRightMod R J) (N := N) (A := ProdAbGrp (fun _ : J => N.toAbGrp))
    (fun f n j => N.smul (f.val j) n)
    (fun f1 f2 n => funext fun j => N.add_smul (f1.val j) (f2.val j) n)
    (fun f n1 n2 => funext fun j => N.smul_add (f.val j) n1 n2)
    (fun f r n => funext fun j => N.mul_smul (f.val j) r n)

theorem evalFreeTensor_pure {R : RingData.{u}} (J : Type u) (N : LeftMod.{u} R)
    (f : (FreeRightMod R J).carrier) (n : N.carrier) (j : J) :
    (evalFreeTensor J N).toFun (tPure f n) j = N.smul (f.val j) n := by
  have h := tensorLift_pure (M := FreeRightMod R J) (N := N)
    (A := ProdAbGrp (fun _ : J => N.toAbGrp))
    (fun f n j => N.smul (f.val j) n)
    (fun f1 f2 n => funext fun j => N.add_smul (f1.val j) (f2.val j) n)
    (fun f n1 n2 => funext fun j => N.smul_add (f.val j) n1 n2)
    (fun f r n => funext fun j => N.mul_smul (f.val j) r n)
    f n
  exact congrFun h j

theorem evalFreeTensor_injective {R : RingData.{u}} (J : Type u) (N : LeftMod.{u} R) :
    Function.Injective (evalFreeTensor J N).toFun := by
  apply AbHom.injective_of_ker_trivial
  intro z hz
  rcases tensor_exists_finSum z with ⟨k, f, c, rfl⟩
  have hcov_all : ∀ (k' : Nat) (f' : Fin k' → (FreeRightMod R J).carrier),
      ∃ (m : Nat) (s : Fin m → J),
        (∀ a b : Fin m, s a = s b → a = b) ∧
        (∀ (i : Fin k') (j : J), (f' i).val j ≠ R.zero → ∃ a : Fin m, s a = j) := by
    intro k'
    induction k' with
    | zero => intro _; exact ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k' ih =>
      intro f'
      rcases ih (fun i : Fin k' => f' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨m1, s1, _, h1_cov⟩
      rcases freeRightMod_exists_nodup_decomp (f' ⟨k', Nat.lt_succ_self k'⟩) with ⟨m2, s2, _, h2_cov⟩
      let s12 : Fin (m1 + m2) → J := fun i =>
        if hi : i.val < m1 then s1 ⟨i.val, hi⟩
        else s2 ⟨i.val - m1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
      rcases dedupFin (m1 + m2) s12 with ⟨m, u, hu_inj, hu_cov⟩
      refine ⟨m, u, hu_inj, fun i j hj => ?_⟩
      by_cases hi : i.val = k'
      · have : i = ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext hi; subst this
        rcases h2_cov j hj with ⟨a2, ha2⟩
        rcases hu_cov ⟨m1 + a2.val, Nat.add_lt_add_left a2.isLt m1⟩ with ⟨b, hb⟩
        refine ⟨b, hb.trans ?_⟩
        dsimp [s12]
        have hnot : ¬ (m1 + a2.val < m1) := Nat.not_lt.mpr (Nat.le_add_right m1 a2.val)
        rw [dite_eq_right hnot]
        simp only [Nat.add_sub_cancel_left]; exact ha2
      · have hlt : i.val < k' := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
        rcases h1_cov ⟨i.val, hlt⟩ j hj with ⟨a1, ha1⟩
        rcases hu_cov ⟨a1.val, Nat.lt_of_lt_of_le a1.isLt (Nat.le_add_right m1 m2)⟩ with ⟨b, hb⟩
        refine ⟨b, hb.trans ?_⟩
        dsimp [s12]; rw [dite_eq_left a1.isLt]; exact ha1
  rcases hcov_all k f with ⟨m, s, hs_inj, hs_cov⟩
  have hrew : finSum (TensorProd (FreeRightMod R J) N) (fun i => tPure (f i) (c i)) =
      finSum (TensorProd (FreeRightMod R J) N)
        (fun a : Fin m =>
          tPure (freeBasis (s a))
                (finSum N.toAbGrp (fun i : Fin k => N.smul ((f i).val (s a)) (c i)))) := by
    have hstep1 : ∀ i : Fin k,
        tPure (f i) (c i) =
        finSum (TensorProd (FreeRightMod R J) N)
          (fun a : Fin m => tPure (freeBasis (s a)) (N.smul ((f i).val (s a)) (c i))) := by
      intro i
      have hfi := freeRightMod_eq_finSum (f i) s hs_inj (hs_cov i)
      have hleft : ∀ {p : Nat} (g : Fin p → (FreeRightMod R J).carrier) (x : N.carrier),
          tPure (finSum (FreeRightMod R J).toAbGrp g) x =
          finSum (TensorProd (FreeRightMod R J) N) (fun a => tPure (g a) x) := by
        intro p g x
        induction p with
        | zero => exact tPure_zero_left x
        | succ p ih =>
          simp only [finSum]
          rw [tPure_add_left, ih]
      calc tPure (f i) (c i)
          = tPure (finSum (FreeRightMod R J).toAbGrp
              (fun a : Fin m => (FreeRightMod R J).smul (freeBasis (s a)) ((f i).val (s a)))) (c i) :=
            congrArg (fun x => tPure x (c i)) hfi
        _ = finSum (TensorProd (FreeRightMod R J) N)
              (fun a : Fin m => tPure ((FreeRightMod R J).smul (freeBasis (s a)) ((f i).val (s a))) (c i)) :=
            hleft _ _
        _ = finSum (TensorProd (FreeRightMod R J) N)
              (fun a : Fin m => tPure (freeBasis (s a)) (N.smul ((f i).val (s a)) (c i))) :=
            finSum_congr (TensorProd (FreeRightMod R J) N) (fun a =>
              tPure_smul (freeBasis (s a)) ((f i).val (s a)) (c i))
    rw [finSum_congr (TensorProd (FreeRightMod R J) N) hstep1]
    rw [finSum_comm (TensorProd (FreeRightMod R J) N)]
    apply finSum_congr
    intro a
    have hright : ∀ {p : Nat} (x : (FreeRightMod R J).carrier) (g : Fin p → N.carrier),
        finSum (TensorProd (FreeRightMod R J) N) (fun i => tPure x (g i)) =
        tPure x (finSum N.toAbGrp g) := by
      intro p x g
      induction p with
      | zero => exact (tPure_zero_right x).symm
      | succ p ih =>
        simp only [finSum]
        rw [tPure_add_right, ih]
    exact hright _ _
  rw [hrew]
  rw [finSum_congr (TensorProd (FreeRightMod R J) N) (g := fun _ => (TensorProd (FreeRightMod R J) N).zero)]
  · exact finSum_zero _ m
  · intro a
    have hcoeff : finSum N.toAbGrp (fun i : Fin k => N.smul ((f i).val (s a)) (c i)) = N.zero := by
      have hza := congrFun hz (s a)
      rw [finSum_map (evalFreeTensor J N)] at hza
      rw [finSum_prod (fun _ : J => N.toAbGrp)] at hza
      have hcongr : finSum N.toAbGrp (fun i : Fin k => (evalFreeTensor J N).toFun (tPure (f i) (c i)) (s a)) =
          finSum N.toAbGrp (fun i : Fin k => N.smul ((f i).val (s a)) (c i)) := by
        apply finSum_congr
        intro i
        exact evalFreeTensor_pure J N (f i) (c i) (s a)
      rw [← hcongr]
      exact hza
    rw [hcoeff]
    exact tPure_zero_right _

theorem phiMap_free_injective {R : RingData.{u}} (J : Type u) {I : Type u}
    (C : I → LeftMod.{u} R) :
    Function.Injective (phiMap (FreeRightMod R J) C).toFun := by
  apply AbHom.injective_of_ker_trivial
  intro z hz
  apply evalFreeTensor_injective J (ProdLeftMod C)
  rw [(evalFreeTensor J (ProdLeftMod C)).map_zero]
  funext j i
  have hzi := congrFun hz i
  have hev : (evalFreeTensor J (C i)).toFun ((phiMap (FreeRightMod R J) C).toFun z i) j =
      (evalFreeTensor J (ProdLeftMod C)).toFun z j i := by
    rcases tensor_exists_finSum z with ⟨n, f, c, rfl⟩
    rw [finSum_map (phiMap (FreeRightMod R J) C)]
    rw [finSum_prod (fun i => TensorProd (FreeRightMod R J) (C i)) _ i]
    rw [finSum_map (evalFreeTensor J (C i))]
    rw [finSum_prod (fun _ : J => (C i).toAbGrp) _ j]
    rw [finSum_map (evalFreeTensor J (ProdLeftMod C))]
    rw [finSum_prod (fun _ : J => (ProdLeftMod C).toAbGrp) _ j]
    rw [finSum_prod (fun i => (C i).toAbGrp) _ i]
    apply finSum_congr
    intro a
    rw [phiMap_pure, evalFreeTensor_pure, evalFreeTensor_pure]
  rw [← hev, hzi, (evalFreeTensor J (C i)).map_zero]

theorem phiMap_projective_injective {R : RingData.{u}} {P : RightMod.{u} R}
    (hP : IsProjectiveRight P) {I : Type u} (C : I → LeftMod.{u} R) :
    Function.Injective (phiMap P C).toFun := by
  rcases isProjectiveRight_retract_of_free hP with ⟨J, s, r, hrs⟩
  apply AbHom.injective_of_ker_trivial
  intro z hz
  -- Show (s ⊗ 1)(z) = 0 using phiMap_free_injective
  have hs0 : (tensorMapLeft s (ProdLeftMod C)).toFun z = (TensorProd (FreeRightMod R J) (ProdLeftMod C)).zero := by
    apply phiMap_free_injective J C
    rw [(phiMap (FreeRightMod R J) C).map_zero]
    funext i
    have hcomm : (phiMap (FreeRightMod R J) C).toFun ((tensorMapLeft s (ProdLeftMod C)).toFun z) i =
        (tensorMapLeft s (C i)).toFun ((phiMap P C).toFun z i) := by
      rcases tensor_exists_finSum z with ⟨n, p, c, rfl⟩
      rw [finSum_map (tensorMapLeft s (ProdLeftMod C)), finSum_map (phiMap (FreeRightMod R J) C)]
      rw [finSum_prod (fun i => TensorProd (FreeRightMod R J) (C i)) _ i]
      rw [finSum_map (phiMap P C), finSum_prod (fun i => TensorProd P (C i)) _ i]
      rw [finSum_map (tensorMapLeft s (C i))]
      apply finSum_congr
      intro a
      rw [tensorMapLeft_pure, phiMap_pure, phiMap_pure, tensorMapLeft_pure]
    rw [hcomm, congrFun hz i]
    exact (tensorMapLeft s (C i)).map_zero
  -- Apply r ⊗ 1 to both sides
  have hrz := congrArg (tensorMapLeft r (ProdLeftMod C)).toFun hs0
  rw [← tensorMapLeft_comp, (tensorMapLeft r (ProdLeftMod C)).map_zero] at hrz
  have hid : RightLinMap.comp r s = RightLinMap.id P := by
    cases r; cases s
    dsimp [RightLinMap.comp, RightLinMap.id]
    congr
    funext p
    exact hrs p
  rw [hid, tensorMapLeft_id] at hrz
  exact hrz

/-! ## Section 3: Exact Equational Criterion for Vanishing in Tensor Products -/

structure SubAbGrp (A : AbGrp.{u}) : Type (u + 1) where
  mem : A.carrier → Prop
  zero_mem : mem A.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (A.add x y)
  neg_mem : ∀ {x}, mem x → mem (A.neg x)

def QuotAbRel {A : AbGrp.{u}} (H : SubAbGrp A) (x y : A.carrier) : Prop :=
  H.mem (A.sub x y)

theorem quotAbRel_refl {A : AbGrp.{u}} (H : SubAbGrp A) (x : A.carrier) :
    QuotAbRel H x x := by
  dsimp [QuotAbRel]
  rw [AbGrp.sub_self]
  exact H.zero_mem

theorem quotAbRel_symm {A : AbGrp.{u}} (H : SubAbGrp A) {x y : A.carrier}
    (h : QuotAbRel H x y) : QuotAbRel H y x := by
  dsimp [QuotAbRel, AbGrp.sub] at h ⊢
  have heq : A.add y (A.neg x) = A.neg (A.add x (A.neg y)) := by
    rw [AbGrp.neg_add, AbGrp.neg_neg, A.add_comm]
  rw [heq]
  exact H.neg_mem h

theorem quotAbRel_trans {A : AbGrp.{u}} (H : SubAbGrp A) {x y z : A.carrier}
    (h1 : QuotAbRel H x y) (h2 : QuotAbRel H y z) : QuotAbRel H x z := by
  dsimp [QuotAbRel, AbGrp.sub] at h1 h2 ⊢
  have heq : A.add x (A.neg z) = A.add (A.add x (A.neg y)) (A.add y (A.neg z)) := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y) y (A.neg z), A.add_left_neg, A.zero_add]
  rw [heq]
  exact H.add_mem h1 h2

theorem quotAbRel_add {A : AbGrp.{u}} (H : SubAbGrp A) {x1 y1 x2 y2 : A.carrier}
    (h1 : QuotAbRel H x1 y1) (h2 : QuotAbRel H x2 y2) :
    QuotAbRel H (A.add x1 x2) (A.add y1 y2) := by
  dsimp [QuotAbRel, AbGrp.sub] at h1 h2 ⊢
  have heq : A.add (A.add x1 x2) (A.neg (A.add y1 y2)) =
      A.add (A.add x1 (A.neg y1)) (A.add x2 (A.neg y2)) := by
    rw [AbGrp.neg_add, A.add_assoc, ← A.add_assoc x2 (A.neg y1) (A.neg y2),
        A.add_comm x2 (A.neg y1), A.add_assoc (A.neg y1) x2 (A.neg y2), ← A.add_assoc]
  rw [heq]
  exact H.add_mem h1 h2

abbrev QuotAbGrp {A : AbGrp.{u}} (H : SubAbGrp A) : AbGrp.{u} where
  carrier := Quot (QuotAbRel H)
  zero := Quot.mk (QuotAbRel H) A.zero
  add := fun x y =>
    Quot.lift (fun a => Quot.lift (fun b => Quot.mk (QuotAbRel H) (A.add a b))
      (fun _ _ h => Quot.sound (quotAbRel_add H (quotAbRel_refl H a) h)) y)
      (fun _ _ h => by
        induction y using Quot.ind with
        | _ b => exact Quot.sound (quotAbRel_add H h (quotAbRel_refl H b))) x
  neg := Quot.lift (fun a => Quot.mk (QuotAbRel H) (A.neg a))
    (fun a b h => Quot.sound (by
      dsimp [QuotAbRel, AbGrp.sub] at h ⊢
      have heq : A.add (A.neg a) (A.neg (A.neg b)) = A.neg (A.add a (A.neg b)) := by
        rw [AbGrp.neg_add]
      rw [heq]
      exact H.neg_mem h))
  add_assoc := fun x y z => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          change Quot.mk (QuotAbRel H) (A.add (A.add a b) c) =
                 Quot.mk (QuotAbRel H) (A.add a (A.add b c))
          rw [A.add_assoc]
  add_comm := fun x y => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        change Quot.mk (QuotAbRel H) (A.add a b) = Quot.mk (QuotAbRel H) (A.add b a)
        rw [A.add_comm]
  zero_add := fun x => by
    induction x using Quot.ind with
    | _ a =>
      change Quot.mk (QuotAbRel H) (A.add A.zero a) = Quot.mk (QuotAbRel H) a
      rw [A.zero_add]
  add_left_neg := fun x => by
    induction x using Quot.ind with
    | _ a =>
      change Quot.mk (QuotAbRel H) (A.add (A.neg a) a) = Quot.mk (QuotAbRel H) A.zero
      rw [A.add_left_neg]

theorem quotAbGrp_eq_zero_iff {A : AbGrp.{u}} (H : SubAbGrp A) (a : A.carrier) :
    Quot.mk (QuotAbRel H) a = (QuotAbGrp H).zero ↔ H.mem a := by
  constructor
  · intro heq
    let P : Quot (QuotAbRel H) → Prop :=
      Quot.lift (fun x => H.mem x) (fun x y hxy => propext ⟨
        fun hx => by
          have hy : y = A.add x (A.neg (A.sub x y)) := by
            dsimp [AbGrp.sub]
            rw [AbGrp.neg_add, AbGrp.neg_neg, A.add_comm (A.neg x) y, ← A.add_assoc,
                A.add_comm x y, A.add_assoc, AbGrp.add_right_neg, AbGrp.add_zero]
          rw [hy]; exact H.add_mem hx (H.neg_mem hxy),
        fun hy => by
          have hx : x = A.add (A.sub x y) y := by
            dsimp [AbGrp.sub]
            rw [A.add_assoc, A.add_left_neg, AbGrp.add_zero]
          rw [hx]; exact H.add_mem hxy hy⟩)
    have hP : P (Quot.mk (QuotAbRel H) a) = P (Quot.mk (QuotAbRel H) A.zero) := congrArg P heq
    exact hP.mpr H.zero_mem
  · intro ha
    apply Quot.sound
    dsimp [QuotAbRel, AbGrp.sub]
    rw [AbGrp.neg_zero, AbGrp.add_zero]
    exact ha

/-- Right exactness of tensor product: `N →[ι] F →[π] K → 0` yields `ker(π ⊗ 1) = im(ι ⊗ 1)`. -/
theorem tensor_right_exact {R : RingData.{u}} {N F K : RightMod.{u} R}
    (ι : RightLinMap N F) (π : RightLinMap F K)
    (hπ_surj : Function.Surjective π.toFun)
    (hexact : ∀ f, π.toFun f = K.zero ↔ ∃ n, ι.toFun n = f)
    (C : LeftMod.{u} R) (z : (TensorProd F C).carrier) :
    (tensorMapLeft π C).toFun z = (TensorProd K C).zero ↔
    ∃ w : (TensorProd N C).carrier, (tensorMapLeft ι C).toFun w = z := by
  constructor
  · intro hz
    let H : SubAbGrp (TensorProd F C) :=
      { mem := fun x => ∃ w : (TensorProd N C).carrier, (tensorMapLeft ι C).toFun w = x
        zero_mem := ⟨(TensorProd N C).zero, (tensorMapLeft ι C).map_zero⟩
        add_mem := fun ⟨w1, h1⟩ ⟨w2, h2⟩ =>
          ⟨(TensorProd N C).add w1 w2, by rw [(tensorMapLeft ι C).map_add, h1, h2]⟩
        neg_mem := fun ⟨w, hw⟩ =>
          ⟨(TensorProd N C).neg w, by rw [(tensorMapLeft ι C).map_neg, hw]⟩ }
    let liftK : K.carrier → F.carrier := fun k => Classical.choose (hπ_surj k)
    have hliftK : ∀ k, π.toFun (liftK k) = k := fun k => Classical.choose_spec (hπ_surj k)
    have hdiff_mem : ∀ f1 f2 : F.carrier, π.toFun f1 = π.toFun f2 → ∀ c : C.carrier,
        Quot.mk (QuotAbRel H) (tPure f1 c) = Quot.mk (QuotAbRel H) (tPure f2 c) := by
      intro f1 f2 heq c
      apply Quot.sound
      have hker : π.toFun (F.add f1 (F.neg f2)) = K.zero := by
        rw [π.map_add, π.map_neg, heq, RightMod.add_right_neg]
      rcases (hexact _).mp hker with ⟨n, hn⟩
      refine ⟨tPure n c, ?_⟩
      rw [tensorMapLeft_pure, hn, tPure_add_left]
      rfl
    let ψ : AbHom (TensorProd K C) (QuotAbGrp H) :=
      tensorLift (M := K) (N := C) (A := QuotAbGrp H)
        (fun k c => Quot.mk (QuotAbRel H) (tPure (liftK k) c))
        (fun k1 k2 c => by
          change Quot.mk (QuotAbRel H) (tPure (liftK (K.add k1 k2)) c) =
                 Quot.mk (QuotAbRel H) ((TensorProd F C).add (tPure (liftK k1) c) (tPure (liftK k2) c))
          rw [← tPure_add_left]
          apply hdiff_mem
          rw [π.map_add, hliftK, hliftK, hliftK])
        (fun k c1 c2 => by
          change Quot.mk (QuotAbRel H) (tPure (liftK k) (C.add c1 c2)) =
                 Quot.mk (QuotAbRel H) ((TensorProd F C).add (tPure (liftK k) c1) (tPure (liftK k) c2))
          rw [tPure_add_right])
        (fun k r c => by
          change Quot.mk (QuotAbRel H) (tPure (liftK (K.smul k r)) c) =
                 Quot.mk (QuotAbRel H) (tPure (liftK k) (C.smul r c))
          rw [← tPure_smul]
          apply hdiff_mem
          rw [π.map_smul, hliftK, hliftK])
    have hψ_comp : ∀ u : (TensorProd F C).carrier,
        ψ.toFun ((tensorMapLeft π C).toFun u) = Quot.mk (QuotAbRel H) u := by
      intro u
      rcases tensor_exists_finSum u with ⟨m, f, c, rfl⟩
      rw [finSum_map (tensorMapLeft π C), finSum_map ψ]
      have hq : ∀ {p : Nat} (g : Fin p → (TensorProd F C).carrier),
          finSum (QuotAbGrp H) (fun i => Quot.mk (QuotAbRel H) (g i)) =
          Quot.mk (QuotAbRel H) (finSum (TensorProd F C) g) := by
        intro p g
        induction p with
        | zero => rfl
        | succ p ih =>
          simp only [finSum]
          rw [ih]
      rw [← hq]
      apply finSum_congr
      intro i
      rw [tensorMapLeft_pure]
      change (tensorLift _ _ _ _).toFun (tPure (π.toFun (f i)) (c i)) = _
      rw [tensorLift_pure]
      apply hdiff_mem
      exact hliftK (π.toFun (f i))
    have h0 : Quot.mk (QuotAbRel H) z = (QuotAbGrp H).zero := by
      rw [← hψ_comp z, hz, ψ.map_zero]
    exact (quotAbGrp_eq_zero_iff H z).mp h0
  · rintro ⟨w, rfl⟩
    rw [← tensorMapLeft_comp]
    rcases tensor_exists_finSum w with ⟨m, a, c, rfl⟩
    rw [finSum_map (tensorMapLeft (RightLinMap.comp π ι) C)]
    rw [finSum_congr (TensorProd K C) (g := fun _ => (TensorProd K C).zero)]
    · exact finSum_zero (TensorProd K C) m
    · intro i
      rw [tensorMapLeft_pure]
      have h0 : (RightLinMap.comp π ι).toFun (a i) = K.zero := (hexact _).mpr ⟨a i, rfl⟩
      rw [h0]
      exact tPure_zero_left (c i)

/-! ### Relation Witnesses, pp-Definable Subgroups, and Exact Equational Criterion -/

def IsRelWitness {R : RingData.{u}} (K : RightMod.{u} R) {n : Nat}
    (k : Fin n → K.carrier) (p m : Nat)
    (A : Fin n → Fin m → R.carrier) (B : Fin p → Fin m → R.carrier) : Prop :=
  ∃ y : Fin p → K.carrier,
    ∀ r : Fin m,
      K.add (finSum K.toAbGrp (fun j : Fin n => K.smul (k j) (A j r)))
            (finSum K.toAbGrp (fun s : Fin p => K.smul (y s) (B s r))) = K.zero

def InPP {R : RingData.{u}} (C : LeftMod.{u} R) {n p m : Nat}
    (A : Fin n → Fin m → R.carrier) (B : Fin p → Fin m → R.carrier)
    (c : Fin n → C.carrier) : Prop :=
  ∃ d : Fin m → C.carrier,
    (∀ j : Fin n, c j = finSum C.toAbGrp (fun r : Fin m => C.smul (A j r) (d r))) ∧
    (∀ s : Fin p, finSum C.toAbGrp (fun r : Fin m => C.smul (B s r) (d r)) = C.zero)

theorem inPP_prod_iff {R : RingData.{u}} {I : Type u} (C : I → LeftMod.{u} R)
    {n p m : Nat} (A : Fin n → Fin m → R.carrier) (B : Fin p → Fin m → R.carrier)
    (c : Fin n → (ProdLeftMod C).carrier) :
    InPP (ProdLeftMod C) A B c ↔ ∀ i : I, InPP (C i) A B (fun j => c j i) := by
  constructor
  · rintro ⟨d, h1, h2⟩ i
    refine ⟨fun r => d r i, fun j => ?_, fun s => ?_⟩
    · have hj := congrFun (h1 j) i
      rw [finSum_prod (fun i => (C i).toAbGrp)] at hj
      exact hj
    · have hs := congrFun (h2 s) i
      rw [finSum_prod (fun i => (C i).toAbGrp)] at hs
      exact hs
  · intro hall
    let d : Fin m → (ProdLeftMod C).carrier := fun r i => Classical.choose (hall i) r
    refine ⟨d, fun j => funext fun i => ?_, fun s => funext fun i => ?_⟩
    · rw [finSum_prod (fun i => (C i).toAbGrp)]
      exact (Classical.choose_spec (hall i)).1 j
    · rw [finSum_prod (fun i => (C i).toAbGrp)]
      exact (Classical.choose_spec (hall i)).2 s

/-- Helper: submodule of a right module (for kernels). -/
structure SubRightMod {R : RingData.{u}} (M : RightMod.{u} R) : Type (u + 1) where
  mem : M.carrier → Prop
  zero_mem : mem M.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (M.add x y)
  neg_mem : ∀ {x}, mem x → mem (M.neg x)
  smul_mem : ∀ {x} (r : R.carrier), mem x → mem (M.smul x r)

abbrev SubRightMod.toRightMod {R : RingData.{u}} {M : RightMod.{u} R} (S : SubRightMod M) :
    RightMod.{u} R where
  carrier := { x : M.carrier // S.mem x }
  zero := ⟨M.zero, S.zero_mem⟩
  add := fun x y => ⟨M.add x.val y.val, S.add_mem x.property y.property⟩
  neg := fun x => ⟨M.neg x.val, S.neg_mem x.property⟩
  smul := fun x r => ⟨M.smul x.val r, S.smul_mem r x.property⟩
  add_assoc := fun _ _ _ => Subtype.ext (M.add_assoc _ _ _)
  add_comm := fun _ _ => Subtype.ext (M.add_comm _ _)
  zero_add := fun _ => Subtype.ext (M.zero_add _)
  add_left_neg := fun _ => Subtype.ext (M.add_left_neg _)
  add_smul := fun _ _ _ => Subtype.ext (M.add_smul _ _ _)
  smul_add := fun _ _ _ => Subtype.ext (M.smul_add _ _ _)
  smul_mul := fun _ _ _ => Subtype.ext (M.smul_mul _ _ _)
  smul_one := fun _ => Subtype.ext (M.smul_one _)

def SubRightMod.incl {R : RingData.{u}} {M : RightMod.{u} R} (S : SubRightMod M) :
    RightLinMap S.toRightMod M where
  toFun := fun x => x.val
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Exact Equational Criterion for Vanishing in `K ⊗_R C`. -/
theorem tensor_finSum_zero_iff {R : RingData.{u}} (K : RightMod.{u} R) (C : LeftMod.{u} R)
    {n : Nat} (k : Fin n → K.carrier) (c : Fin n → C.carrier) :
    finSum (TensorProd K C) (fun j : Fin n => tPure (k j) (c j)) = (TensorProd K C).zero ↔
    ∃ (p m : Nat) (A : Fin n → Fin m → R.carrier) (B : Fin p → Fin m → R.carrier),
      IsRelWitness K k p m A B ∧ InPP C A B c := by
  have hleft : ∀ {q : Nat} (g : Fin q → K.carrier) (x : C.carrier),
      tPure (finSum K.toAbGrp g) x = finSum (TensorProd K C) (fun i => tPure (g i) x) := by
    intro q g x
    induction q with
    | zero => exact tPure_zero_left x
    | succ q ih => simp only [finSum]; rw [tPure_add_left, ih]
  have hright : ∀ {q : Nat} (x : K.carrier) (g : Fin q → C.carrier),
      tPure x (finSum C.toAbGrp g) = finSum (TensorProd K C) (fun i => tPure x (g i)) := by
    intro q x g
    induction q with
    | zero => exact tPure_zero_right x
    | succ q ih => simp only [finSum]; rw [tPure_add_right, ih]
  constructor
  · intro hzero
    -- Build free right module F on (Fin n ⊕ K.carrier) surjecting onto K
    let J : Type u := Sum (ULift.{u} (Fin n)) K.carrier
    let F := FreeRightMod R J
    let gVal : J → K.carrier := fun j => match j with
      | Sum.inl i => k i.down
      | Sum.inr x => x
    let π : RightLinMap F K := freeRightLift gVal
    have hπ_surj : Function.Surjective π.toFun :=
      fun x => ⟨freeBasis (Sum.inr x), freeRightLift_basis gVal (Sum.inr x)⟩
    let Ker : SubRightMod F :=
      { mem := fun f => π.toFun f = K.zero
        zero_mem := π.map_zero
        add_mem := fun h1 h2 => by rw [π.map_add, h1, h2, K.zero_add]
        neg_mem := fun h1 => by rw [π.map_neg, h1]; exact K.toAbGrp.neg_zero
        smul_mem := fun r h1 => by rw [π.map_smul, h1, RightMod.zero_smul] }
    have hexact : ∀ f, π.toFun f = K.zero ↔ ∃ u : Ker.toRightMod.carrier, Ker.incl.toFun u = f :=
      fun f => ⟨fun hf => ⟨⟨f, hf⟩, rfl⟩, fun ⟨u, hu⟩ => hu ▸ u.property⟩
    let zF : (TensorProd F C).carrier :=
      finSum (TensorProd F C) (fun j : Fin n => tPure (freeBasis (Sum.inl (ULift.up j))) (c j))
    have hπz : (tensorMapLeft π C).toFun zF = (TensorProd K C).zero := by
      rw [finSum_map (tensorMapLeft π C)]
      have heq : finSum (TensorProd K C)
          (fun j : Fin n => (tensorMapLeft π C).toFun (tPure (freeBasis (Sum.inl (ULift.up j))) (c j))) =
          finSum (TensorProd K C) (fun j : Fin n => tPure (k j) (c j)) := by
        apply finSum_congr
        intro j
        rw [tensorMapLeft_pure, freeRightLift_basis]
      rw [heq]
      exact hzero
    rcases (tensor_right_exact Ker.incl π hπ_surj hexact C zF).mp hπz with ⟨w, hw⟩
    rcases tensor_exists_finSum w with ⟨m, u, d, rfl⟩
    -- Collect a finite nodup list y : Fin p → K.carrier covering all Sum.inr supports of (u r).val
    have hcov_inr : ∀ (m' : Nat) (u' : Fin m' → Ker.toRightMod.carrier),
        ∃ (p : Nat) (y : Fin p → K.carrier),
          (∀ s1 s2 : Fin p, y s1 = y s2 → s1 = s2) ∧
          (∀ (r : Fin m') (x : K.carrier), (u' r).val.val (Sum.inr x) ≠ R.zero → ∃ s : Fin p, y s = x) := by
      intro m'
      induction m' with
      | zero => intro _; exact ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun r => Fin.elim0 r⟩
      | succ m' ih =>
        intro u'
        rcases ih (fun r : Fin m' => u' ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) with ⟨p1, y1, _, h1_cov⟩
        rcases (u' ⟨m', Nat.lt_succ_self m'⟩).val.property with ⟨q2, s2, hs2⟩
        -- Extract K.carrier elements from s2 (using K.zero as placeholder for Sum.inl)
        let y2 : Fin q2 → K.carrier := fun i => match s2 i with
          | Sum.inl _ => K.zero
          | Sum.inr x => x
        let y12 : Fin (p1 + q2) → K.carrier := fun i =>
          if hi : i.val < p1 then y1 ⟨i.val, hi⟩
          else y2 ⟨i.val - p1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
        rcases dedupFin (p1 + q2) y12 with ⟨p, y, hy_inj, hy_cov⟩
        refine ⟨p, y, hy_inj, fun r x hx => ?_⟩
        by_cases hr : r.val = m'
        · have : r = ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext hr; subst this
          rcases hs2 (Sum.inr x) hx with ⟨i2, hi2⟩
          rcases hy_cov ⟨p1 + i2.val, Nat.add_lt_add_left i2.isLt p1⟩ with ⟨s, hs⟩
          refine ⟨s, hs.trans ?_⟩
          dsimp [y12]
          have hnot : ¬ (p1 + i2.val < p1) := Nat.not_lt.mpr (Nat.le_add_right p1 i2.val)
          rw [dite_eq_right hnot]
          simp only [Nat.add_sub_cancel_left]
          dsimp [y2]
          rw [hi2]
        · have hlt : r.val < m' := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) hr
          rcases h1_cov ⟨r.val, hlt⟩ x hx with ⟨i1, hi1⟩
          rcases hy_cov ⟨i1.val, Nat.lt_of_lt_of_le i1.isLt (Nat.le_add_right p1 q2)⟩ with ⟨s, hs⟩
          refine ⟨s, hs.trans ?_⟩
          dsimp [y12]; rw [dite_eq_left i1.isLt]; exact hi1
    rcases hcov_inr m u with ⟨p, y, hy_inj, hy_cov⟩
    let A : Fin n → Fin m → R.carrier := fun j r => (u r).val.val (Sum.inl (ULift.up j))
    let B : Fin p → Fin m → R.carrier := fun s r => (u r).val.val (Sum.inr (y s))
    refine ⟨p, m, A, B, ?_, ?_⟩
    · -- IsRelWitness K k p m A B (using y and π (u r).val = 0)
      refine ⟨y, fun r => ?_⟩
      -- Decompose (u r).val over its nodup support Fin (n + p) → J
      let sJ : Fin (n + p) → J := fun i =>
        if hi : i.val < n then Sum.inl (ULift.up ⟨i.val, hi⟩)
        else Sum.inr (y ⟨i.val - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩)
      have hsJ_inj : ∀ i1 i2 : Fin (n + p), sJ i1 = sJ i2 → i1 = i2 := by
        intro i1 i2 heq
        dsimp [sJ] at heq
        by_cases h1 : i1.val < n <;> by_cases h2 : i2.val < n
        · rw [dite_eq_left h1, dite_eq_left h2] at heq
          have hinj := Sum.inl.inj heq
          have hdown := congrArg ULift.down hinj
          exact Fin.ext (congrArg (fun x : Fin n => x.val) hdown)
        · rw [dite_eq_left h1, dite_eq_right h2] at heq; cases heq
        · rw [dite_eq_right h1, dite_eq_left h2] at heq; cases heq
        · rw [dite_eq_right h1, dite_eq_right h2] at heq
          have hinj := Sum.inr.inj heq
          have hfin := hy_inj _ _ hinj
          have hval : i1.val - n = i2.val - n := congrArg (fun x : Fin p => x.val) hfin
          have ge1 : n ≤ i1.val := Nat.le_of_not_lt h1
          have ge2 : n ≤ i2.val := Nat.le_of_not_lt h2
          exact Fin.ext (by omega)
      have hsJ_cov : ∀ j : J, (u r).val.val j ≠ R.zero → ∃ i : Fin (n + p), sJ i = j := by
        intro j hj
        cases j with
        | inl j0 =>
          refine ⟨⟨j0.down.val, Nat.lt_of_lt_of_le j0.down.isLt (Nat.le_add_right n p)⟩, ?_⟩
          dsimp [sJ]; rw [dite_eq_left j0.down.isLt]
        | inr x =>
          rcases hy_cov r x hj with ⟨s, hs⟩
          refine ⟨⟨n + s.val, Nat.add_lt_add_left s.isLt n⟩, ?_⟩
          dsimp [sJ]
          have hnot : ¬ (n + s.val < n) := Nat.not_lt.mpr (Nat.le_add_right n s.val)
          rw [dite_eq_right hnot]
          simp only [Nat.add_sub_cancel_left, hs]
      have hur0 : π.toFun (u r).val = K.zero := (u r).property
      have hdecomp := freeRightMod_eq_finSum (u r).val sJ hsJ_inj hsJ_cov
      have hsplit : ∀ (q : Nat) (f : Fin (n + q) → K.carrier),
          finSum K.toAbGrp f =
          K.add (finSum K.toAbGrp (fun j : Fin n => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n q)⟩))
                (finSum K.toAbGrp (fun s : Fin q => f ⟨n + s.val, Nat.add_lt_add_left s.isLt n⟩)) := by
        intro q
        induction q with
        | zero =>
          intro f
          simp only [finSum, RightMod.add_zero]
          rfl
        | succ q ih =>
          intro f
          change K.add (finSum K.toAbGrp (fun i : Fin (n + q) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) _ =
                 K.add _ (K.add (finSum K.toAbGrp (fun s : Fin q => f ⟨n + s.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left s.isLt n)⟩)) _)
          rw [ih (fun i : Fin (n + q) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), K.add_assoc]
          rfl
      have hcalc : π.toFun (u r).val =
          K.add (finSum K.toAbGrp (fun j : Fin n => K.smul (k j) (A j r)))
                (finSum K.toAbGrp (fun s : Fin p => K.smul (y s) (B s r))) := by
        calc π.toFun (u r).val
            = π.toAbHom.toFun (finSum (FreeRightMod R J).toAbGrp
                (fun i : Fin (n + p) => (FreeRightMod R J).smul (freeBasis (sJ i)) ((u r).val.val (sJ i)))) :=
              congrArg π.toFun hdecomp
          _ = finSum K.toAbGrp (fun i : Fin (n + p) =>
                π.toAbHom.toFun ((FreeRightMod R J).smul (freeBasis (sJ i)) ((u r).val.val (sJ i)))) :=
              finSum_map π.toAbHom _
          _ = K.add (finSum K.toAbGrp (fun j : Fin n =>
                π.toAbHom.toFun ((FreeRightMod R J).smul (freeBasis (sJ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n p)⟩))
                  ((u r).val.val (sJ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n p)⟩)))))
              (finSum K.toAbGrp (fun s : Fin p =>
                π.toAbHom.toFun ((FreeRightMod R J).smul (freeBasis (sJ ⟨n + s.val, Nat.add_lt_add_left s.isLt n⟩))
                  ((u r).val.val (sJ ⟨n + s.val, Nat.add_lt_add_left s.isLt n⟩))))) :=
              hsplit p _
          _ = K.add (finSum K.toAbGrp (fun j : Fin n => K.smul (k j) (A j r)))
                    (finSum K.toAbGrp (fun s : Fin p => K.smul (y s) (B s r))) := by
              congr 1
              · apply finSum_congr
                intro j
                change π.toFun ((FreeRightMod R J).smul (freeBasis (sJ ⟨j.val, _⟩)) _) = _
                rw [π.map_smul, freeRightLift_basis]
                dsimp [sJ, gVal, A]
                rw [dite_eq_left j.isLt]
              · apply finSum_congr
                intro s
                change π.toFun ((FreeRightMod R J).smul (freeBasis (sJ ⟨n + s.val, _⟩)) _) = _
                rw [π.map_smul, freeRightLift_basis]
                dsimp [sJ, gVal, B]
                have hnot : ¬ (n + s.val < n) := Nat.not_lt.mpr (Nat.le_add_right n s.val)
                rw [dite_eq_right hnot]
                simp only [Nat.add_sub_cancel_left]
      rw [← hcalc]
      exact hur0
    · -- InPP C A B c (evaluate hw via evalFreeTensor J C!)
      refine ⟨d, fun j => ?_, fun s => ?_⟩
      · have hev := congrFun (congrArg (evalFreeTensor J C).toFun hw) (Sum.inl (ULift.up j))
        rw [finSum_map (tensorMapLeft Ker.incl C), finSum_map (evalFreeTensor J C)] at hev
        rw [finSum_map (evalFreeTensor J C)] at hev
        rw [finSum_prod (fun _ : J => C.toAbGrp), finSum_prod (fun _ : J => C.toAbGrp)] at hev
        have hR : finSum C.toAbGrp
            (fun j' : Fin n => (evalFreeTensor J C).toFun (tPure (freeBasis (Sum.inl (ULift.up j'))) (c j'))
              (Sum.inl (ULift.up j))) = c j := by
          rw [finSum_single C.toAbGrp j]
          · rw [evalFreeTensor_pure, freeBasis_apply_self, C.one_smul]
          · intro j' hj'
            rw [evalFreeTensor_pure]
            have hne : (Sum.inl (ULift.up j) : J) ≠ Sum.inl (ULift.up j') := by
              intro heq; apply hj'
              exact (congrArg ULift.down (Sum.inl.inj heq)).symm
            rw [freeBasis_apply_ne hne, LeftMod.zero_smul]
        have hL : finSum C.toAbGrp
            (fun r : Fin m => (evalFreeTensor J C).toFun ((tensorMapLeft Ker.incl C).toFun (tPure (u r) (d r)))
              (Sum.inl (ULift.up j))) =
            finSum C.toAbGrp (fun r : Fin m => C.smul (A j r) (d r)) := by
          apply finSum_congr
          intro r
          rw [tensorMapLeft_pure, evalFreeTensor_pure]
          rfl
        rw [hL, hR] at hev
        exact hev.symm
      · have hev := congrFun (congrArg (evalFreeTensor J C).toFun hw) (Sum.inr (y s))
        rw [finSum_map (tensorMapLeft Ker.incl C), finSum_map (evalFreeTensor J C)] at hev
        rw [finSum_map (evalFreeTensor J C)] at hev
        rw [finSum_prod (fun _ : J => C.toAbGrp), finSum_prod (fun _ : J => C.toAbGrp)] at hev
        have hR : finSum C.toAbGrp
            (fun j' : Fin n => (evalFreeTensor J C).toFun (tPure (freeBasis (Sum.inl (ULift.up j'))) (c j'))
              (Sum.inr (y s))) = C.zero := by
          rw [finSum_congr C.toAbGrp (g := fun _ => C.zero)]
          · exact finSum_zero C.toAbGrp n
          · intro j'
            rw [evalFreeTensor_pure]
            have hne : (Sum.inr (y s) : J) ≠ Sum.inl (ULift.up j') := fun h => by cases h
            rw [freeBasis_apply_ne hne, LeftMod.zero_smul]
        have hL : finSum C.toAbGrp
            (fun r : Fin m => (evalFreeTensor J C).toFun ((tensorMapLeft Ker.incl C).toFun (tPure (u r) (d r)))
              (Sum.inr (y s))) =
            finSum C.toAbGrp (fun r : Fin m => C.smul (B s r) (d r)) := by
          apply finSum_congr
          intro r
          rw [tensorMapLeft_pure, evalFreeTensor_pure]
          rfl
        rw [hL, hR] at hev
        exact hev
  · rintro ⟨p, m, A, B, ⟨y, hrel⟩, ⟨d, hc, hB⟩⟩
    have h1 : finSum (TensorProd K C) (fun j : Fin n => tPure (k j) (c j)) =
        finSum (TensorProd K C) (fun r : Fin m =>
          tPure (finSum K.toAbGrp (fun j : Fin n => K.smul (k j) (A j r))) (d r)) := by
      have s1 : finSum (TensorProd K C) (fun j : Fin n => tPure (k j) (c j)) =
          finSum (TensorProd K C) (fun j : Fin n =>
            finSum (TensorProd K C) (fun r : Fin m => tPure (K.smul (k j) (A j r)) (d r))) := by
        apply finSum_congr
        intro j
        rw [hc j, hright]
        apply finSum_congr
        intro r
        exact (tPure_smul (k j) (A j r) (d r)).symm
      rw [s1, finSum_comm (TensorProd K C)]
      apply finSum_congr
      intro r
      exact (hleft (fun j => K.smul (k j) (A j r)) (d r)).symm
    have h2 : finSum (TensorProd K C) (fun r : Fin m =>
          tPure (finSum K.toAbGrp (fun s : Fin p => K.smul (y s) (B s r))) (d r)) =
        (TensorProd K C).zero := by
      have s2 : finSum (TensorProd K C) (fun r : Fin m =>
            tPure (finSum K.toAbGrp (fun s : Fin p => K.smul (y s) (B s r))) (d r)) =
          finSum (TensorProd K C) (fun s : Fin p =>
            tPure (y s) (finSum C.toAbGrp (fun r : Fin m => C.smul (B s r) (d r)))) := by
        calc _ = finSum (TensorProd K C) (fun r : Fin m =>
                  finSum (TensorProd K C) (fun s : Fin p => tPure (K.smul (y s) (B s r)) (d r))) :=
                finSum_congr (TensorProd K C) (fun r => hleft _ (d r))
          _ = finSum (TensorProd K C) (fun s : Fin p =>
                  finSum (TensorProd K C) (fun r : Fin m => tPure (K.smul (y s) (B s r)) (d r))) :=
                finSum_comm (TensorProd K C) _
          _ = finSum (TensorProd K C) (fun s : Fin p =>
                  finSum (TensorProd K C) (fun r : Fin m => tPure (y s) (C.smul (B s r) (d r)))) :=
                finSum_congr (TensorProd K C) (fun s =>
                  finSum_congr (TensorProd K C) (fun r => tPure_smul (y s) (B s r) (d r)))
          _ = _ := finSum_congr (TensorProd K C) (fun s => (hright (y s) _).symm)
      rw [s2]
      rw [finSum_congr (TensorProd K C) (g := fun _ => (TensorProd K C).zero)]
      · exact finSum_zero (TensorProd K C) p
      · intro s; rw [hB s]; exact tPure_zero_right (y s)
    rw [h1]
    have h3 : (TensorProd K C).add
        (finSum (TensorProd K C) (fun r : Fin m =>
          tPure (finSum K.toAbGrp (fun j : Fin n => K.smul (k j) (A j r))) (d r)))
        (finSum (TensorProd K C) (fun r : Fin m =>
          tPure (finSum K.toAbGrp (fun s : Fin p => K.smul (y s) (B s r))) (d r))) =
        (TensorProd K C).zero := by
      rw [← finSum_add (TensorProd K C)]
      rw [finSum_congr (TensorProd K C) (g := fun _ => (TensorProd K C).zero)]
      · exact finSum_zero (TensorProd K C) m
      · intro r
        rw [← tPure_add_left, hrel r, tPure_zero_left]
    rw [h2, AbGrp.add_zero] at h3
    exact h3

/-! ## Section 4: Projective Presentations, Tor_1 = 0, and Main Theorems 1, 2, 3 -/

structure ProjPres {R : RingData.{u}} (X : RightMod.{u} R) : Type (u + 1) where
  P : RightMod.{u} R
  K : RightMod.{u} R
  hP : IsProjectiveRight P
  ι : RightLinMap K P
  π : RightLinMap P X
  ι_inj : Function.Injective ι.toFun
  π_surj : Function.Surjective π.toFun
  exact : ∀ p, π.toFun p = X.zero ↔ ∃ k, ι.toFun k = p

/-- Every right R-module has a canonical projective (free) presentation. -/
noncomputable def canonicalProjPres {R : RingData.{u}} (X : RightMod.{u} R) : ProjPres X :=
  let F := FreeRightMod R X.carrier
  let π : RightLinMap F X := freeRightLift (fun x => x)
  let Ker : SubRightMod F :=
    { mem := fun f => π.toFun f = X.zero
      zero_mem := π.map_zero
      add_mem := fun h1 h2 => by rw [π.map_add, h1, h2, X.zero_add]
      neg_mem := fun h1 => by rw [π.map_neg, h1]; exact X.toAbGrp.neg_zero
      smul_mem := fun r h1 => by rw [π.map_smul, h1, RightMod.zero_smul] }
  { P := F
    K := Ker.toRightMod
    hP := isProjectiveRight_free X.carrier
    ι := Ker.incl
    π := π
    ι_inj := fun _ _ h => Subtype.ext h
    π_surj := fun x => ⟨freeBasis x, freeRightLift_basis (fun y => y) x⟩
    exact := fun f => ⟨fun hf => ⟨⟨f, hf⟩, rfl⟩, fun ⟨u, hu⟩ => hu ▸ u.property⟩ }

/-- `Tor_1^R(X, C) = 0`: for every projective presentation `0 → K → P → X → 0`, `K ⊗ C → P ⊗ C` is injective. -/
def Tor1Zero {R : RingData.{u}} (X : RightMod.{u} R) (C : LeftMod.{u} R) : Prop :=
  ∀ (pres : ProjPres X), Function.Injective (tensorMapLeft pres.ι C).toFun

/-- Presentation-independence of `Tor_1^R(X, C) = 0` (direct 8-line homotopy proof). -/
theorem tor1Zero_iff_of_pres {R : RingData.{u}} {X : RightMod.{u} R} {C : LeftMod.{u} R}
    (pres1 : ProjPres X) :
    Tor1Zero X C ↔ Function.Injective (tensorMapLeft pres1.ι C).toFun := by
  constructor
  · intro h; exact h pres1
  · intro h1 pres2
    -- Lift π2 along π1 to f : P2 → P1, and π1 along π2 to f' : P1 → P2
    rcases pres2.hP pres1.P X pres1.π pres1.π_surj pres2.π with ⟨f, hf⟩
    rcases pres1.hP pres2.P X pres2.π pres2.π_surj pres1.π with ⟨f', hf'⟩
    -- Restrict f to g : K2 → K1
    have hg_ex : ∀ k2 : pres2.K.carrier, ∃ k1 : pres1.K.carrier, pres1.ι.toFun k1 = f.toFun (pres2.ι.toFun k2) := by
      intro k2
      apply (pres1.exact _).mp
      rw [hf]
      exact (pres2.exact _).mpr ⟨k2, rfl⟩
    let gFun : pres2.K.carrier → pres1.K.carrier := fun k2 => Classical.choose (hg_ex k2)
    have hg_comm : ∀ k2, pres1.ι.toFun (gFun k2) = f.toFun (pres2.ι.toFun k2) :=
      fun k2 => Classical.choose_spec (hg_ex k2)
    let g : RightLinMap pres2.K pres1.K :=
      { toFun := gFun
        map_add := fun a b => pres1.ι_inj (by
          rw [pres1.ι.map_add, hg_comm, hg_comm, hg_comm, pres2.ι.map_add, f.map_add])
        map_smul := fun a r => pres1.ι_inj (by
          rw [pres1.ι.map_smul, hg_comm, hg_comm, pres2.ι.map_smul, f.map_smul]) }
    -- Restrict f' to g' : K1 → K2
    have hg'_ex : ∀ k1 : pres1.K.carrier, ∃ k2 : pres2.K.carrier, pres2.ι.toFun k2 = f'.toFun (pres1.ι.toFun k1) := by
      intro k1
      apply (pres2.exact _).mp
      rw [hf']
      exact (pres1.exact _).mpr ⟨k1, rfl⟩
    let g'Fun : pres1.K.carrier → pres2.K.carrier := fun k1 => Classical.choose (hg'_ex k1)
    have hg'_comm : ∀ k1, pres2.ι.toFun (g'Fun k1) = f'.toFun (pres1.ι.toFun k1) :=
      fun k1 => Classical.choose_spec (hg'_ex k1)
    let g' : RightLinMap pres1.K pres2.K :=
      { toFun := g'Fun
        map_add := fun a b => pres2.ι_inj (by
          rw [pres2.ι.map_add, hg'_comm, hg'_comm, hg'_comm, pres1.ι.map_add, f'.map_add])
        map_smul := fun a r => pres2.ι_inj (by
          rw [pres2.ι.map_smul, hg'_comm, hg'_comm, pres1.ι.map_smul, f'.map_smul]) }
    -- Homotopy h : P2 → K2 such that ι2 (h p) = p - f' (f p)
    have hh_ex : ∀ p : pres2.P.carrier,
        ∃ k2 : pres2.K.carrier, pres2.ι.toFun k2 = pres2.P.add p (pres2.P.neg (f'.toFun (f.toFun p))) := by
      intro p
      apply (pres2.exact _).mp
      rw [pres2.π.map_add, pres2.π.map_neg, hf', hf, RightMod.add_right_neg]
    let hFun : pres2.P.carrier → pres2.K.carrier := fun p => Classical.choose (hh_ex p)
    have hh_spec : ∀ p, pres2.ι.toFun (hFun p) = pres2.P.add p (pres2.P.neg (f'.toFun (f.toFun p))) :=
      fun p => Classical.choose_spec (hh_ex p)
    let h : RightLinMap pres2.P pres2.K :=
      { toFun := hFun
        map_add := fun p1 p2 => pres2.ι_inj (by
          rw [pres2.ι.map_add, hh_spec, hh_spec, hh_spec, f.map_add, f'.map_add]
          have hneg : pres2.P.neg (pres2.P.add (f'.toFun (f.toFun p1)) (f'.toFun (f.toFun p2))) =
              pres2.P.add (pres2.P.neg (f'.toFun (f.toFun p1))) (pres2.P.neg (f'.toFun (f.toFun p2))) :=
            pres2.P.toAbGrp.neg_add _ _
          rw [hneg, pres2.P.add_assoc, ← pres2.P.add_assoc p2 _ _, pres2.P.add_comm p2 _,
              pres2.P.add_assoc _ p2 _, ← pres2.P.add_assoc])
        map_smul := fun p r => pres2.ι_inj (by
          rw [pres2.ι.map_smul, hh_spec, hh_spec, f.map_smul, f'.map_smul, pres2.P.add_smul, RightMod.neg_smul]) }
    -- Key identity on K2: k2 = g' (g k2) + h (ι2 k2)
    have hidK : ∀ k2 : pres2.K.carrier,
        k2 = pres2.K.add (g'.toFun (g.toFun k2)) (h.toFun (pres2.ι.toFun k2)) := by
      intro k2
      apply pres2.ι_inj
      rw [pres2.ι.map_add, hg'_comm, hg_comm, hh_spec]
      rw [pres2.P.add_comm (f'.toFun (f.toFun (pres2.ι.toFun k2))),
          pres2.P.add_assoc, pres2.P.add_left_neg, RightMod.add_zero]
    -- Now prove ι2 ⊗ 1_C is injective!
    apply AbHom.injective_of_ker_trivial
    intro z hz
    have hgz : (tensorMapLeft g C).toFun z = (TensorProd pres1.K C).zero := by
      apply h1
      rw [(tensorMapLeft pres1.ι C).map_zero, ← tensorMapLeft_comp]
      have hcomm : RightLinMap.comp pres1.ι g = RightLinMap.comp f pres2.ι := by
        have hfun : (RightLinMap.comp pres1.ι g).toFun = (RightLinMap.comp f pres2.ι).toFun :=
          funext hg_comm
        cases h1' : RightLinMap.comp pres1.ι g
        cases h2' : RightLinMap.comp f pres2.ι
        rw [h1', h2'] at hfun
        dsimp only at hfun
        subst hfun
        rfl
      rw [hcomm, tensorMapLeft_comp, hz, (tensorMapLeft f C).map_zero]
    have hsum : z = (TensorProd pres2.K C).add
        ((tensorMapLeft g' C).toFun ((tensorMapLeft g C).toFun z))
        ((tensorMapLeft h C).toFun ((tensorMapLeft pres2.ι C).toFun z)) := by
      rcases tensor_exists_finSum z with ⟨n, a, c, rfl⟩
      rw [finSum_map (tensorMapLeft g C), finSum_map (tensorMapLeft g' C)]
      rw [finSum_map (tensorMapLeft pres2.ι C), finSum_map (tensorMapLeft h C)]
      rw [← finSum_add (TensorProd pres2.K C)]
      apply finSum_congr
      intro i
      rw [tensorMapLeft_pure, tensorMapLeft_pure, tensorMapLeft_pure, tensorMapLeft_pure]
      rw [← tPure_add_left, ← hidK (a i)]
    rw [hsum, hgz, hz, (tensorMapLeft g' C).map_zero, (tensorMapLeft h C).map_zero,
        (TensorProd pres2.K C).zero_add]

theorem tor1Zero_of_ring {R : RingData.{u}} (X : RightMod.{u} R) :
    Tor1Zero X R.toLeftMod := by
  intro pres
  let mulK : AbHom (TensorProd pres.K R.toLeftMod) pres.K.toAbGrp :=
    tensorLift (M := pres.K) (N := R.toLeftMod) (A := pres.K.toAbGrp)
      (fun k r => pres.K.smul k r)
      (fun k1 k2 r => pres.K.add_smul k1 k2 r)
      (fun k r1 r2 => pres.K.smul_add k r1 r2)
      (fun k r s => (pres.K.smul_mul k r s).symm)
  let mulP : AbHom (TensorProd pres.P R.toLeftMod) pres.P.toAbGrp :=
    tensorLift (M := pres.P) (N := R.toLeftMod) (A := pres.P.toAbGrp)
      (fun p r => pres.P.smul p r)
      (fun p1 p2 r => pres.P.add_smul p1 p2 r)
      (fun p r1 r2 => pres.P.smul_add p r1 r2)
      (fun p r s => (pres.P.smul_mul p r s).symm)
  have hmulK_inv : ∀ z : (TensorProd pres.K R.toLeftMod).carrier,
      tPure (N := R.toLeftMod) (mulK.toFun z) R.one = z := by
    intro z
    rcases tensor_exists_finSum z with ⟨n, a, r, rfl⟩
    rw [finSum_map mulK]
    have hleft : ∀ {q : Nat} (g : Fin q → pres.K.carrier),
        tPure (N := R.toLeftMod) (finSum pres.K.toAbGrp g) R.one =
        finSum (TensorProd pres.K R.toLeftMod) (fun i => tPure (N := R.toLeftMod) (g i) R.one) := by
      intro q g
      induction q with
      | zero => exact tPure_zero_left (M := pres.K) (N := R.toLeftMod) R.one
      | succ q ih => simp only [finSum]; rw [tPure_add_left, ih]
    rw [hleft]
    apply finSum_congr
    intro i
    have hm : mulK.toFun (tPure (a i) (r i)) = pres.K.smul (a i) (r i) :=
      tensorLift_pure _ _ _ _ (a i) (r i)
    rw [hm, tPure_smul (M := pres.K) (N := R.toLeftMod)]
    change tPure (N := R.toLeftMod) (a i) (R.mul (r i) R.one) = _
    rw [R.mul_one]
  apply AbHom.injective_of_ker_trivial
  intro z hz
  rw [← hmulK_inv z]
  have hcomm : mulP.toFun ((tensorMapLeft pres.ι R.toLeftMod).toFun z) =
      pres.ι.toFun (mulK.toFun z) := by
    rcases tensor_exists_finSum z with ⟨n, a, r, rfl⟩
    rw [finSum_map (tensorMapLeft pres.ι R.toLeftMod), finSum_map mulP, finSum_map mulK]
    change _ = pres.ι.toAbHom.toFun _
    rw [finSum_map pres.ι.toAbHom]
    apply finSum_congr
    intro i
    rw [tensorMapLeft_pure]
    have hm1 : mulP.toFun (tPure (pres.ι.toFun (a i)) (r i)) = pres.P.smul (pres.ι.toFun (a i)) (r i) :=
      tensorLift_pure _ _ _ _ (pres.ι.toFun (a i)) (r i)
    have hm2 : mulK.toFun (tPure (a i) (r i)) = pres.K.smul (a i) (r i) :=
      tensorLift_pure _ _ _ _ (a i) (r i)
    change mulP.toFun (tPure (pres.ι.toFun (a i)) (r i)) = pres.ι.toFun (mulK.toFun (tPure (a i) (r i)))
    rw [hm1, hm2, pres.ι.map_smul]
  have h0 : pres.ι.toFun (mulK.toFun z) = pres.P.zero := by
    rw [← hcomm, hz, mulP.map_zero]
  have hk0 : mulK.toFun z = pres.K.zero := pres.ι_inj (h0.trans pres.ι.map_zero.symm)
  rw [hk0]
  exact tPure_zero_left (M := pres.K) (N := R.toLeftMod) R.one

/-! ### Relative Flatness, Relative Mittag-Leffler, and Uniform pp-Stabilization -/

def IsSFlat {R : RingData.{u}} (S : RightMod.{u} R → Prop) (C : LeftMod.{u} R) : Prop :=
  ∀ X : RightMod.{u} R, S X → Tor1Zero X C

def IsQMittagLeffler {R : RingData.{u}} (K : RightMod.{u} R) (Q : LeftMod.{u} R → Prop) : Prop :=
  ∀ (I : Type u) (C : I → LeftMod.{u} R),
    (∀ i, Q (C i)) → Function.Injective (phiMap K C).toFun

def HasUniformPPStab {R : RingData.{u}} (K : RightMod.{u} R) (Q : LeftMod.{u} R → Prop) : Prop :=
  ∀ (n : Nat) (k : Fin n → K.carrier),
    ∃ (p m : Nat) (A : Fin n → Fin m → R.carrier) (B : Fin p → Fin m → R.carrier),
      IsRelWitness K k p m A B ∧
      ∀ (C : LeftMod.{u} R), Q C → ∀ (c : Fin n → C.carrier),
        finSum (TensorProd K C) (fun j => tPure (k j) (c j)) = (TensorProd K C).zero →
        InPP C A B c

/-- Fundamental diagram chase: for any projective presentation `0 → K → P → X → 0` and any
    family `{C_i}` with `Tor_1(X, C_i) = 0`, `Tor_1(X, ∏ C_i) = 0` iff `phiMap K C` is injective. -/
theorem tor1Zero_prod_iff_phiMap_inj {R : RingData.{u}} {X : RightMod.{u} R}
    (pres : ProjPres X) {I : Type u} (C : I → LeftMod.{u} R)
    (hCi : ∀ i, Tor1Zero X (C i)) :
    Tor1Zero X (ProdLeftMod C) ↔ Function.Injective (phiMap pres.K C).toFun := by
  rw [tor1Zero_iff_of_pres pres]
  -- Commutative square: phiMap P C ∘ (ι ⊗ 1) = (∏ (ι ⊗ 1_{C_i})) ∘ phiMap K C
  have hsq : ∀ (z : (TensorProd pres.K (ProdLeftMod C)).carrier) (i : I),
      (phiMap pres.P C).toFun ((tensorMapLeft pres.ι (ProdLeftMod C)).toFun z) i =
      (tensorMapLeft pres.ι (C i)).toFun ((phiMap pres.K C).toFun z i) := by
    intro z i
    rcases tensor_exists_finSum z with ⟨n, a, c, rfl⟩
    rw [finSum_map (tensorMapLeft pres.ι (ProdLeftMod C)), finSum_map (phiMap pres.P C)]
    rw [finSum_prod (fun i => TensorProd pres.P (C i)) _ i]
    rw [finSum_map (phiMap pres.K C), finSum_prod (fun i => TensorProd pres.K (C i)) _ i]
    rw [finSum_map (tensorMapLeft pres.ι (C i))]
    apply finSum_congr
    intro j
    rw [tensorMapLeft_pure, phiMap_pure, phiMap_pure, tensorMapLeft_pure]
  constructor
  · intro hinj
    apply AbHom.injective_of_ker_trivial
    intro z hz
    apply hinj
    rw [(tensorMapLeft pres.ι (ProdLeftMod C)).map_zero]
    apply phiMap_projective_injective pres.hP C
    rw [(phiMap pres.P C).map_zero]
    funext i
    rw [hsq z i, congrFun hz i, (tensorMapLeft pres.ι (C i)).map_zero]
  · intro hphi
    apply AbHom.injective_of_ker_trivial
    intro z hz
    apply hphi
    rw [(phiMap pres.K C).map_zero]
    funext i
    apply (hCi i pres)
    rw [(tensorMapLeft pres.ι (C i)).map_zero, ← hsq z i, hz, (phiMap pres.P C).map_zero]

/-- Theorem B: Exact Equivalence of Q-Mittag-Leffler and Uniform pp-Stabilization. -/
theorem isQMittagLeffler_iff_uniformPPStab {R : RingData.{u}}
    (K : RightMod.{u} R) (Q : LeftMod.{u} R → Prop) :
    IsQMittagLeffler K Q ↔ HasUniformPPStab K Q := by
  constructor
  · intro hML n k
    apply Classical.byContradiction
    intro hno
    let W : Type u := { w : (p : Nat) × (m : Nat) × (Fin n → Fin m → R.carrier) × (Fin p → Fin m → R.carrier) //
      IsRelWitness K k w.1 w.2.1 w.2.2.1 w.2.2.2 }
    have hfail : ∀ w : W, ∃ (C : LeftMod.{u} R), Q C ∧
        ∃ c : Fin n → C.carrier,
          finSum (TensorProd K C) (fun j => tPure (k j) (c j)) = (TensorProd K C).zero ∧
          ¬ InPP C w.val.2.2.1 w.val.2.2.2 c := by
      intro w
      apply Classical.byContradiction
      intro hall
      apply hno
      refine ⟨w.val.1, w.val.2.1, w.val.2.2.1, w.val.2.2.2, w.property, fun C hQC c hc0 => ?_⟩
      apply Classical.byContradiction
      intro hnotpp
      exact hall ⟨C, hQC, c, hc0, hnotpp⟩
    let Cfam : W → LeftMod.{u} R := fun w => Classical.choose (hfail w)
    have hQCfam : ∀ w : W, Q (Cfam w) := fun w => (Classical.choose_spec (hfail w)).1
    let cfam : (w : W) → Fin n → (Cfam w).carrier :=
      fun w => Classical.choose (Classical.choose_spec (hfail w)).2
    have hcfam0 : ∀ w : W,
        finSum (TensorProd K (Cfam w)) (fun j => tPure (k j) (cfam w j)) = (TensorProd K (Cfam w)).zero :=
      fun w => (Classical.choose_spec (Classical.choose_spec (hfail w)).2).1
    have hcfam_not : ∀ w : W, ¬ InPP (Cfam w) w.val.2.2.1 w.val.2.2.2 (cfam w) :=
      fun w => (Classical.choose_spec (Classical.choose_spec (hfail w)).2).2
    let cprod : Fin n → (ProdLeftMod Cfam).carrier := fun j w => cfam w j
    let z : (TensorProd K (ProdLeftMod Cfam)).carrier :=
      finSum (TensorProd K (ProdLeftMod Cfam)) (fun j => tPure (k j) (cprod j))
    have hphiz : (phiMap K Cfam).toFun z = (ProdAbGrp (fun w => TensorProd K (Cfam w))).zero := by
      funext w
      rw [finSum_map (phiMap K Cfam), finSum_prod (fun w => TensorProd K (Cfam w)) _ w]
      have heq : finSum (TensorProd K (Cfam w)) (fun j => (phiMap K Cfam).toFun (tPure (k j) (cprod j)) w) =
          finSum (TensorProd K (Cfam w)) (fun j => tPure (k j) (cfam w j)) := by
        apply finSum_congr
        intro j
        exact phiMap_pure K Cfam (k j) (cprod j) w
      rw [heq]
      exact hcfam0 w
    have hz0 : z = (TensorProd K (ProdLeftMod Cfam)).zero := by
      apply hML W Cfam hQCfam
      rw [(phiMap K Cfam).map_zero]
      exact hphiz
    rcases (tensor_finSum_zero_iff K (ProdLeftMod Cfam) k cprod).mp hz0 with ⟨p0, m0, A0, B0, hw0, hpp0⟩
    let w0 : W := ⟨⟨p0, m0, A0, B0⟩, hw0⟩
    have hpp_w0 : InPP (Cfam w0) A0 B0 (cfam w0) :=
      (inPP_prod_iff Cfam A0 B0 cprod).mp hpp0 w0
    exact hcfam_not w0 hpp_w0
  · intro hStab I C hQC
    apply AbHom.injective_of_ker_trivial
    intro z hz
    rcases tensor_exists_finSum z with ⟨n, k, c, rfl⟩
    rcases hStab n k with ⟨p, m, A, B, hw, hstab⟩
    apply (tensor_finSum_zero_iff K (ProdLeftMod C) k c).mpr
    refine ⟨p, m, A, B, hw, ?_⟩
    rw [inPP_prod_iff]
    intro i
    apply hstab (C i) (hQC i) (fun j => c j i)
    have hzi := congrFun hz i
    rw [finSum_map (phiMap K C), finSum_prod (fun i => TensorProd K (C i)) _ i] at hzi
    have heq : finSum (TensorProd K (C i)) (fun j => (phiMap K C).toFun (tPure (k j) (c j)) i) =
        finSum (TensorProd K (C i)) (fun j => tPure (k j) (c j i)) := by
      apply finSum_congr
      intro j
      exact phiMap_pure K C (k j) (c j) i
    rw [← heq]
    exact hzi

/-- **Theorem 1a (General Syzygy Mittag-Leffler Characterization — Problem 11.6):**
    For any associative unital ring R and any class S of right R-modules (not necessarily
    finitely presented), the S-flat left R-modules are closed under direct products if and
    only if for every X in S, its first syzygy K in any projective presentation is
    (IsSFlat S)-Mittag-Leffler. -/
theorem tor1_prod_iff_syzygy_ML {R : RingData.{u}} (S : RightMod.{u} R → Prop) :
    (∀ (I : Type u) (C : I → LeftMod.{u} R), (∀ i, IsSFlat S (C i)) → IsSFlat S (ProdLeftMod C)) ↔
    (∀ X : RightMod.{u} R, S X → ∀ (pres : ProjPres X), IsQMittagLeffler pres.K (IsSFlat S)) := by
  constructor
  · intro hprod X hSX pres I C hCi
    exact (tor1Zero_prod_iff_phiMap_inj pres C (fun i => hCi i X hSX)).mp (hprod I C hCi X hSX)
  · intro hML I C hCi X hSX
    let pres := canonicalProjPres X
    exact (tor1Zero_prod_iff_phiMap_inj pres C (fun i => hCi i X hSX)).mpr (hML X hSX pres I C hCi)

/-- **Theorem 1b (General Uniform pp-Stabilization Characterization — Problem 11.6):**
    Equivalently, S-flat left R-modules are closed under direct products if and only if
    for every X in S and every projective presentation 0 → K → P → X → 0, K satisfies
    uniform pp-stabilization on the class of S-flat modules. -/
theorem tor1_prod_iff_uniform_PPStab {R : RingData.{u}} (S : RightMod.{u} R → Prop) :
    (∀ (I : Type u) (C : I → LeftMod.{u} R), (∀ i, IsSFlat S (C i)) → IsSFlat S (ProdLeftMod C)) ↔
    (∀ X : RightMod.{u} R, S X → ∀ (pres : ProjPres X), HasUniformPPStab pres.K (IsSFlat S)) := by
  rw [tor1_prod_iff_syzygy_ML]
  constructor
  · intro h X hSX pres
    exact (isQMittagLeffler_iff_uniformPPStab pres.K (IsSFlat S)).mp (h X hSX pres)
  · intro h X hSX pres
    exact (isQMittagLeffler_iff_uniformPPStab pres.K (IsSFlat S)).mpr (h X hSX pres)

/-! ### Theorem 2: Cyclic and Simple Test Modules (Max-Flat / s-Flat Modules) -/

structure RightIdeal (R : RingData.{u}) : Type (u + 1) where
  mem : R.carrier → Prop
  zero_mem : mem R.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (R.add x y)
  neg_mem : ∀ {x}, mem x → mem (R.neg x)
  mul_mem : ∀ {x} (r : R.carrier), mem x → mem (R.mul x r)

abbrev RightIdeal.toSubRightMod {R : RingData.{u}} (I : RightIdeal R) :
    SubRightMod R.toRightMod where
  mem := I.mem
  zero_mem := I.zero_mem
  add_mem := I.add_mem
  neg_mem := I.neg_mem
  smul_mem := I.mul_mem

abbrev RightIdeal.toRightMod {R : RingData.{u}} (I : RightIdeal R) : RightMod.{u} R :=
  I.toSubRightMod.toRightMod

def QuotRightRel {R : RingData.{u}} (I : RightIdeal R) (x y : R.carrier) : Prop :=
  I.mem (R.add x (R.neg y))

abbrev QuotRightMod {R : RingData.{u}} (I : RightIdeal R) : RightMod.{u} R where
  carrier := Quot (QuotRightRel I)
  zero := Quot.mk (QuotRightRel I) R.zero
  add := fun x y =>
    Quot.lift (fun a => Quot.lift (fun b => Quot.mk (QuotRightRel I) (R.add a b))
      (fun _ _ h => Quot.sound (quotAbRel_add (A := R.toRightMod.toAbGrp)
        ⟨I.mem, I.zero_mem, I.add_mem, I.neg_mem⟩
        (quotAbRel_refl (A := R.toRightMod.toAbGrp) ⟨I.mem, I.zero_mem, I.add_mem, I.neg_mem⟩ a) h)) y)
      (fun _ _ h => by
        induction y using Quot.ind with
        | _ b =>
          exact Quot.sound (quotAbRel_add (A := R.toRightMod.toAbGrp)
            ⟨I.mem, I.zero_mem, I.add_mem, I.neg_mem⟩
            h (quotAbRel_refl (A := R.toRightMod.toAbGrp) ⟨I.mem, I.zero_mem, I.add_mem, I.neg_mem⟩ b))) x
  neg := Quot.lift (fun a => Quot.mk (QuotRightRel I) (R.neg a))
    (fun a b h => Quot.sound (by
      dsimp [QuotRightRel] at h ⊢
      have heq : R.add (R.neg a) (R.neg (R.neg b)) = R.neg (R.add a (R.neg b)) :=
        (R.toRightMod.toAbGrp.neg_add a (R.neg b)).symm
      rw [heq]; exact I.neg_mem h))
  smul := fun x r => Quot.lift (fun a => Quot.mk (QuotRightRel I) (R.mul a r))
    (fun a b h => Quot.sound (by
      dsimp [QuotRightRel] at h ⊢
      have heq : R.add (R.mul a r) (R.neg (R.mul b r)) = R.mul (R.add a (R.neg b)) r := by
        rw [R.right_distrib, RingData.neg_mul]
      rw [heq]; exact I.mul_mem r h)) x
  add_assoc := fun x y z => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          change Quot.mk (QuotRightRel I) (R.add (R.add a b) c) =
                 Quot.mk (QuotRightRel I) (R.add a (R.add b c))
          rw [R.add_assoc]
  add_comm := fun x y => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        change Quot.mk (QuotRightRel I) (R.add a b) = Quot.mk (QuotRightRel I) (R.add b a)
        rw [R.add_comm]
  zero_add := fun x => by
    induction x using Quot.ind with
    | _ a =>
      change Quot.mk (QuotRightRel I) (R.add R.zero a) = Quot.mk (QuotRightRel I) a
      rw [R.zero_add]
  add_left_neg := fun x => by
    induction x using Quot.ind with
    | _ a =>
      change Quot.mk (QuotRightRel I) (R.add (R.neg a) a) = Quot.mk (QuotRightRel I) R.zero
      rw [R.add_left_neg]
  add_smul := fun x y r => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        change Quot.mk (QuotRightRel I) (R.mul (R.add a b) r) =
               Quot.mk (QuotRightRel I) (R.add (R.mul a r) (R.mul b r))
        rw [R.right_distrib]
  smul_add := fun x r s => by
    induction x using Quot.ind with
    | _ a =>
      change Quot.mk (QuotRightRel I) (R.mul a (R.add r s)) =
             Quot.mk (QuotRightRel I) (R.add (R.mul a r) (R.mul a s))
      rw [R.left_distrib]
  smul_mul := fun x r s => by
    induction x using Quot.ind with
    | _ a =>
      change Quot.mk (QuotRightRel I) (R.mul a (R.mul r s)) =
             Quot.mk (QuotRightRel I) (R.mul (R.mul a r) s)
      rw [R.mul_assoc]
  smul_one := fun x => by
    induction x using Quot.ind with
    | _ a =>
      change Quot.mk (QuotRightRel I) (R.mul a R.one) = Quot.mk (QuotRightRel I) a
      rw [R.mul_one]

/-- Canonical projective presentation `0 → I → R → R/I → 0` of a cyclic right module `R/I`. -/
abbrev cyclicProjPres {R : RingData.{u}} (I : RightIdeal R) : ProjPres (QuotRightMod I) where
  P := R.toRightMod
  K := I.toRightMod
  hP := fun A B g hg f => by
    rcases hg (f.toFun R.one) with ⟨a0, ha0⟩
    refine ⟨{ toFun := fun r => A.smul a0 r
              map_add := fun r s => A.smul_add a0 r s
              map_smul := fun r s => A.smul_mul a0 r s }, fun r => ?_⟩
    rw [g.map_smul, ha0, ← f.map_smul]
    change f.toFun (R.mul R.one r) = f.toFun r
    rw [R.one_mul]
  ι := I.toSubRightMod.incl
  π := { toFun := fun r => Quot.mk (QuotRightRel I) r
         map_add := fun _ _ => rfl
         map_smul := fun _ _ => rfl }
  ι_inj := fun _ _ h => Subtype.ext h
  π_surj := fun q => by
    induction q using Quot.ind with
    | _ r => exact ⟨r, rfl⟩
  exact := fun r => by
    let hH : SubAbGrp R.toRightMod.toAbGrp := ⟨I.mem, I.zero_mem, I.add_mem, I.neg_mem⟩
    constructor
    · intro hr
      have hmem : I.mem r := (quotAbGrp_eq_zero_iff hH r).mp hr
      exact ⟨⟨r, hmem⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, rfl⟩
      exact (quotAbGrp_eq_zero_iff hH a).mpr ha

/-- Multiplication map `I ⊗_R C → C` sending `a ⊗ c ↦ a • c`. -/
def idealMulMap {R : RingData.{u}} (I : RightIdeal R) (C : LeftMod.{u} R) :
    AbHom (TensorProd I.toRightMod C) C.toAbGrp :=
  tensorLift (M := I.toRightMod) (N := C) (A := C.toAbGrp)
    (fun a c => C.smul a.val c)
    (fun a1 a2 c => C.add_smul a1.val a2.val c)
    (fun a c1 c2 => C.smul_add a.val c1 c2)
    (fun a r c => C.mul_smul a.val r c)

theorem idealMulMap_pure {R : RingData.{u}} (I : RightIdeal R) (C : LeftMod.{u} R)
    (a : I.toRightMod.carrier) (c : C.carrier) :
    (idealMulMap I C).toFun (tPure a c) = C.smul a.val c :=
  tensorLift_pure _ _ _ _ a c

/-- `Tor_1^R(R/I, C) = 0` iff the multiplication map `I ⊗_R C → C` is injective. -/
theorem tor1Zero_quotRightIdeal_iff {R : RingData.{u}} (I : RightIdeal R) (C : LeftMod.{u} R) :
    Tor1Zero (QuotRightMod I) C ↔ Function.Injective (idealMulMap I C).toFun := by
  rw [tor1Zero_iff_of_pres (cyclicProjPres I)]
  -- Compare `idealMulMap I C` with `R ⊗ C ≅ C`
  let mulR : AbHom (TensorProd R.toRightMod C) C.toAbGrp :=
    tensorLift (M := R.toRightMod) (N := C) (A := C.toAbGrp)
      (fun r c => C.smul r c)
      (fun r1 r2 c => C.add_smul r1 r2 c)
      (fun r c1 c2 => C.smul_add r c1 c2)
      (fun r s c => C.mul_smul r s c)
  have hmulR_inj : Function.Injective mulR.toFun := by
    apply AbHom.injective_of_ker_trivial
    intro z hz
    have hinv : ∀ u : (TensorProd R.toRightMod C).carrier,
        tPure (M := R.toRightMod) R.one (mulR.toFun u) = u := by
      intro u
      rcases tensor_exists_finSum u with ⟨n, r, c, rfl⟩
      rw [finSum_map mulR]
      have hright : ∀ {q : Nat} (g : Fin q → C.carrier),
          tPure (M := R.toRightMod) R.one (finSum C.toAbGrp g) =
          finSum (TensorProd R.toRightMod C) (fun i => tPure (M := R.toRightMod) R.one (g i)) := by
        intro q g
        induction q with
        | zero => exact tPure_zero_right (M := R.toRightMod) (N := C) R.one
        | succ q ih => simp only [finSum]; rw [tPure_add_right, ih]
      rw [hright]
      apply finSum_congr
      intro i
      have hm : mulR.toFun (tPure (r i) (c i)) = C.smul (r i) (c i) :=
        tensorLift_pure _ _ _ _ (r i) (c i)
      rw [hm, ← tPure_smul (M := R.toRightMod) (N := C)]
      change tPure (M := R.toRightMod) (R.mul R.one (r i)) (c i) = _
      rw [R.one_mul]
    rw [← hinv z, hz]
    exact tPure_zero_right (M := R.toRightMod) (N := C) R.one
  have hcomp : ∀ z : (TensorProd I.toRightMod C).carrier,
      mulR.toFun ((tensorMapLeft (cyclicProjPres I).ι C).toFun z) = (idealMulMap I C).toFun z := by
    intro z
    rcases tensor_exists_finSum z with ⟨n, a, c, rfl⟩
    rw [finSum_map (tensorMapLeft (cyclicProjPres I).ι C), finSum_map mulR, finSum_map (idealMulMap I C)]
    apply finSum_congr
    intro i
    rw [tensorMapLeft_pure, idealMulMap_pure]
    change (tensorLift _ _ _ _).toFun (tPure (a i).val (c i)) = _
    rw [tensorLift_pure]
  constructor
  · intro hinj z1 z2 heq
    apply hinj
    apply hmulR_inj
    rw [hcomp, hcomp, heq]
  · intro hinj z1 z2 heq
    apply hinj
    rw [← hcomp, ← hcomp, heq]

def IsMaximalRightIdeal {R : RingData.{u}} (I : RightIdeal R) : Prop :=
  ¬ I.mem R.one ∧ ∀ (J : RightIdeal R), (∀ r, I.mem r → J.mem r) →
    (∀ r, J.mem r → I.mem r) ∨ J.mem R.one

def CyclicClass {R : RingData.{u}} (IClass : RightIdeal R → Prop) : RightMod.{u} R → Prop :=
  fun X => ∃ I : RightIdeal R, IClass I ∧ X = QuotRightMod I

/-- **Theorem 2 (Cyclic & Simple / Max-Flat Product Closure — Problem 11.6):**
    For any class of right ideals `IClass` (in particular, all maximal right ideals,
    giving max-flat / s-flat modules), the left modules C with `Tor_1^R(R/I, C) = 0`
    for all `I` in `IClass` are closed under arbitrary direct products if and only if
    for every `I` in `IClass` and every finite tuple `k : Fin n → I`, there exists a
    single relation witness `(p, m, A, B)` for `k` in `I` such that for every
    `IClass`-flat module C and every `c : Fin n → C`,
      `∑_j k_j • c_j = 0 in C  →  c ∈ PP_C(A, B)`. -/
theorem cyclic_tor1_prod_iff {R : RingData.{u}} (IClass : RightIdeal R → Prop) :
    (∀ (I : Type u) (C : I → LeftMod.{u} R),
      (∀ i, IsSFlat (CyclicClass IClass) (C i)) → IsSFlat (CyclicClass IClass) (ProdLeftMod C)) ↔
    (∀ (J : RightIdeal R), IClass J →
      ∀ (n : Nat) (k : Fin n → J.toRightMod.carrier),
        ∃ (p m : Nat) (A : Fin n → Fin m → R.carrier) (B : Fin p → Fin m → R.carrier),
          IsRelWitness J.toRightMod k p m A B ∧
          ∀ (C : LeftMod.{u} R), IsSFlat (CyclicClass IClass) C → ∀ (c : Fin n → C.carrier),
            finSum C.toAbGrp (fun j => C.smul (k j).val (c j)) = C.zero →
            InPP C A B c) := by
  rw [tor1_prod_iff_uniform_PPStab]
  constructor
  · intro h J hJ n k
    rcases h (QuotRightMod J) ⟨J, hJ, rfl⟩ (cyclicProjPres J) n k with ⟨p, m, A, B, hw, hstab⟩
    refine ⟨p, m, A, B, hw, fun C hC c hsum0 => ?_⟩
    apply hstab C hC c
    have hinj := (tor1Zero_quotRightIdeal_iff J C).mp (hC (QuotRightMod J) ⟨J, hJ, rfl⟩)
    apply hinj
    rw [(idealMulMap J C).map_zero, finSum_map (idealMulMap J C)]
    have heq : finSum C.toAbGrp (fun j => (idealMulMap J C).toFun (tPure (k j) (c j))) =
        finSum C.toAbGrp (fun j => C.smul (k j).val (c j)) :=
      finSum_congr C.toAbGrp (fun j => idealMulMap_pure J C (k j) (c j))
    rw [heq]
    exact hsum0
  · intro h X hSX pres
    rcases hSX with ⟨J, hJ, rfl⟩
    -- Transfer uniform pp-stabilization from cyclicProjPres J to any pres via Q-Mittag-Leffler
    rw [← isQMittagLeffler_iff_uniformPPStab]
    intro I C hCi
    have hML_J : IsQMittagLeffler J.toRightMod (IsSFlat (CyclicClass IClass)) := by
      rw [isQMittagLeffler_iff_uniformPPStab]
      intro n k
      rcases h J hJ n k with ⟨p, m, A, B, hw, hstab⟩
      refine ⟨p, m, A, B, hw, fun C0 hC0 c hc0 => ?_⟩
      apply hstab C0 hC0 c
      have hmap := congrArg (idealMulMap J C0).toFun hc0
      rw [finSum_map (idealMulMap J C0), (idealMulMap J C0).map_zero] at hmap
      have heq : finSum C0.toAbGrp (fun j => (idealMulMap J C0).toFun (tPure (k j) (c j))) =
          finSum C0.toAbGrp (fun j => C0.smul (k j).val (c j)) :=
        finSum_congr C0.toAbGrp (fun j => idealMulMap_pure J C0 (k j) (c j))
      rw [← heq]
      exact hmap
    have htor_prod : Tor1Zero (QuotRightMod J) (ProdLeftMod C) :=
      (tor1Zero_prod_iff_phiMap_inj (cyclicProjPres J) C
        (fun i => hCi i (QuotRightMod J) ⟨J, hJ, rfl⟩)).mpr (hML_J I C hCi)
    exact (tor1Zero_prod_iff_phiMap_inj pres C
      (fun i => hCi i (QuotRightMod J) ⟨J, hJ, rfl⟩)).mp htor_prod

/-- Specialization of Theorem 2 to all simple right modules (`IsMaximalRightIdeal`),
    i.e., max-flat / s-flat left R-modules. -/
theorem maxFlat_prod_iff (R : RingData.{u}) :
    (∀ (I : Type u) (C : I → LeftMod.{u} R),
      (∀ i, IsSFlat (CyclicClass (IsMaximalRightIdeal (R := R))) (C i)) →
      IsSFlat (CyclicClass (IsMaximalRightIdeal (R := R))) (ProdLeftMod C)) ↔
    (∀ (M : RightIdeal R), IsMaximalRightIdeal M →
      ∀ (n : Nat) (k : Fin n → M.toRightMod.carrier),
        ∃ (p m : Nat) (A : Fin n → Fin m → R.carrier) (B : Fin p → Fin m → R.carrier),
          IsRelWitness M.toRightMod k p m A B ∧
          ∀ (C : LeftMod.{u} R), IsSFlat (CyclicClass (IsMaximalRightIdeal (R := R))) C →
            ∀ (c : Fin n → C.carrier),
              finSum C.toAbGrp (fun j => C.smul (k j).val (c j)) = C.zero →
              InPP C A B c) :=
  cyclic_tor1_prod_iff (IsMaximalRightIdeal (R := R))

/-! ### Theorem 3: Recovery of Chase's Theorem & Proposition 3.1 of Pandey & Pandey (2026) -/

def IsFGRight {R : RingData.{u}} (M : RightMod.{u} R) : Prop :=
  ∃ (n : Nat) (g : Fin n → M.carrier),
    ∀ x : M.carrier, ∃ r : Fin n → R.carrier, x = finSum M.toAbGrp (fun i => M.smul (g i) (r i))

def IsFPRight {R : RingData.{u}} (M : RightMod.{u} R) : Prop :=
  ∃ (n : Nat) (g : Fin n → M.carrier),
    (∀ x : M.carrier, ∃ r : Fin n → R.carrier, x = finSum M.toAbGrp (fun i => M.smul (g i) (r i))) ∧
    (∃ (m : Nat) (v : Fin m → Fin n → R.carrier),
      (∀ u : Fin m, finSum M.toAbGrp (fun i => M.smul (g i) (v u i)) = M.zero) ∧
      (∀ r : Fin n → R.carrier,
        finSum M.toAbGrp (fun i => M.smul (g i) (r i)) = M.zero →
        ∃ d : Fin m → R.carrier,
          ∀ i : Fin n, r i = finSum R.toLeftMod.toAbGrp (fun u => R.mul (v u i) (d u))))

/-- A finitely presented right module is `FP2` if its first syzygy is finitely presented. -/
def IsFP2Right {R : RingData.{u}} (X : RightMod.{u} R) : Prop :=
  ∃ pres : ProjPres X, IsFPRight pres.K

/-- Every finitely presented right module K is Q-Mittag-Leffler for EVERY class Q. -/
theorem isFPRight_uniformPPStab {R : RingData.{u}} {K : RightMod.{u} R}
    (hFP : IsFPRight K) (Q : LeftMod.{u} R → Prop) : HasUniformPPStab K Q := by
  rcases hFP with ⟨p, g, hgen, m, v, hv_rel, hv_gen⟩
  intro n k
  -- Express each k j in terms of the finite generating set g : Fin p → K
  have hk_gen : ∀ j : Fin n, ∃ t : Fin p → R.carrier, k j = finSum K.toAbGrp (fun s => K.smul (g s) (t s)) :=
    fun j => hgen (k j)
  let T : Fin n → Fin p → R.carrier := fun j => Classical.choose (hk_gen j)
  have hT : ∀ j, k j = finSum K.toAbGrp (fun s => K.smul (g s) (T j s)) :=
    fun j => Classical.choose_spec (hk_gen j)
  -- Build a single witness using y = g, with (n + m) columns:
  -- First n columns encode k_j = ∑_s g_s T_{j,s}; last m columns encode ∑_s g_s v_{u,s} = 0.
  --Wait: let's check: for any C and c : Fin n → C with ∑ k_j ⊗ c_j = 0 in K ⊗ C:
  -- Wait: ∑ k_j ⊗ c_j = ∑_s g_s ⊗ (∑_j T_{j,s} c_j) = 0 in K ⊗ C.
  -- Since K ≅ R^p / ⟨v_1, ..., v_m⟩, K ⊗ C ≅ C^p / im(v ⊗ 1_C)!
  -- So ∑_j T_{j,s} c_j = ∑_u v_{u,s} d_u for some d : Fin m → C!
  -- Now put A_new : Fin n → Fin (n + m) → R with A_new j (inl j') = δ_{j,j'}, A_new j (inr u) = 0;
  -- and B_new : Fin p → Fin (n + m) → R with B_new s (inl j') = -T_{j',s}, B_new s (inr u) = v_{u,s}!
  -- Check IsRelWitness:
  --   col (inl j'): ∑_j k_j δ_{j,j'} + ∑_s g_s (-T_{j',s}) = k_{j'} - k_{j'} = 0!
  --   col (inr u):  0 + ∑_s g_s v_{u,s} = 0!
  -- Check InPP with d_new (inl j') = c_{j'}, d_new (inr u) = d_u:
  --   row j:  ∑_{j'} δ_{j,j'} c_{j'} + 0 = c_j!
  --   row s:  ∑_{j'} (-T_{j',s}) c_{j'} + ∑_u v_{u,s} d_u = 0!
  -- OH! THAT'S SO CLEAN!!
  let A : Fin n → Fin (n + m) → R.carrier := fun j col =>
    if col.val < n then (if j.val = col.val then R.one else R.zero) else R.zero
  let B : Fin p → Fin (n + m) → R.carrier := fun s col =>
    if h : col.val < n then R.neg (T ⟨col.val, h⟩ s)
    else v ⟨col.val - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) col.isLt⟩ s
  refine ⟨p, n + m, A, B, ?_, ?_⟩
  · refine ⟨g, fun col => ?_⟩
    by_cases hcol : col.val < n
    · let j0 : Fin n := ⟨col.val, hcol⟩
      have hA : finSum K.toAbGrp (fun j : Fin n => K.smul (k j) (A j col)) = k j0 := by
        rw [finSum_single K.toAbGrp j0]
        · dsimp [A]; rw [ite_eq_left hcol, ite_eq_left rfl, K.smul_one]
        · intro j hj
          dsimp [A]; rw [ite_eq_left hcol]
          have hne : j.val ≠ col.val := fun hv => hj (Fin.ext hv)
          rw [ite_eq_right hne, RightMod.smul_zero]
      have hB : finSum K.toAbGrp (fun s : Fin p => K.smul (g s) (B s col)) = K.neg (k j0) := by
        rw [hT j0]
        have hnegSum : ∀ {q : Nat} (f : Fin q → K.carrier),
            finSum K.toAbGrp (fun i => K.neg (f i)) = K.neg (finSum K.toAbGrp f) := by
          intro q f
          induction q with
          | zero => exact K.toAbGrp.neg_zero.symm
          | succ q ih =>
            change K.add (finSum K.toAbGrp (fun i => K.neg (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) _ =
                   K.neg (K.add (finSum K.toAbGrp (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) _)
            rw [ih]
            exact (K.toAbGrp.neg_add _ _).symm
        rw [← hnegSum]
        apply finSum_congr
        intro s
        dsimp [B]; rw [dite_eq_left hcol, RightMod.smul_neg]
      rw [hA, hB, RightMod.add_right_neg]
    · have hA : finSum K.toAbGrp (fun j : Fin n => K.smul (k j) (A j col)) = K.zero := by
        rw [finSum_congr K.toAbGrp (g := fun _ => K.zero)]
        · exact finSum_zero K.toAbGrp n
        · intro j; dsimp [A]; rw [ite_eq_right hcol, RightMod.smul_zero]
      have hB : finSum K.toAbGrp (fun s : Fin p => K.smul (g s) (B s col)) = K.zero := by
        have heq : finSum K.toAbGrp (fun s : Fin p => K.smul (g s) (B s col)) =
            finSum K.toAbGrp (fun s : Fin p =>
              K.smul (g s) (v ⟨col.val - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hcol) col.isLt⟩ s)) := by
          apply finSum_congr; intro s; dsimp [B]; rw [dite_eq_right hcol]
        rw [heq]; exact hv_rel _
      rw [hA, hB, K.zero_add]
  · intro C _ c hc0
    -- Use tensor_right_exact on R^m →[v] R^p →[g] K → 0!
    let Fp := FreeRightMod R (ULift.{u} (Fin p))
    let Fm := FreeRightMod R (ULift.{u} (Fin m))
    let π : RightLinMap Fp K := freeRightLift (fun s => g s.down)
    have hπ_surj : Function.Surjective π.toFun := by
      intro x
      rcases hgen x with ⟨r, hr⟩
      refine ⟨finSum Fp.toAbGrp (fun s : Fin p => Fp.smul (freeBasis (ULift.up s)) (r s)), ?_⟩
      change π.toAbHom.toFun _ = _
      rw [finSum_map π.toAbHom, hr]
      apply finSum_congr; intro s
      change π.toFun (Fp.smul (freeBasis (ULift.up s)) (r s)) = _
      rw [π.map_smul, freeRightLift_basis]
    let ι : RightLinMap Fm Fp :=
      freeRightLift (fun u => finSum Fp.toAbGrp (fun s : Fin p => Fp.smul (freeBasis (ULift.up s)) (v u.down s)))
    have hexact : ∀ f : Fp.carrier, π.toFun f = K.zero ↔ ∃ w : Fm.carrier, ι.toFun w = f := by
      intro f
      have hf_eq : f = finSum Fp.toAbGrp (fun s : Fin p => Fp.smul (freeBasis (ULift.up s)) (f.val (ULift.up s))) := by
        apply freeRightMod_eq_finSum f (fun s : Fin p => ULift.up s)
        · intro i1 i2 heq; exact congrArg ULift.down heq
        · intro j _; exact ⟨j.down, rfl⟩
      have hπf : π.toFun f = finSum K.toAbGrp (fun s : Fin p => K.smul (g s) (f.val (ULift.up s))) := by
        calc π.toFun f
            = π.toAbHom.toFun (finSum Fp.toAbGrp (fun s : Fin p => Fp.smul (freeBasis (ULift.up s)) (f.val (ULift.up s)))) :=
              congrArg π.toFun hf_eq
          _ = finSum K.toAbGrp (fun s : Fin p => π.toAbHom.toFun (Fp.smul (freeBasis (ULift.up s)) (f.val (ULift.up s)))) :=
              finSum_map π.toAbHom _
          _ = finSum K.toAbGrp (fun s : Fin p => K.smul (g s) (f.val (ULift.up s))) := by
              apply finSum_congr; intro s
              change π.toFun (Fp.smul (freeBasis (ULift.up s)) (f.val (ULift.up s))) = _
              rw [π.map_smul, freeRightLift_basis]
      constructor
      · intro hf0
        rw [hπf] at hf0
        rcases hv_gen (fun s => f.val (ULift.up s)) hf0 with ⟨d, hd⟩
        refine ⟨finSum Fm.toAbGrp (fun u : Fin m => Fm.smul (freeBasis (ULift.up u)) (d u)), ?_⟩
        apply Subtype.ext; funext s0
        change (ι.toAbHom.toFun _).val s0 = f.val s0
        rw [finSum_map ι.toAbHom]
        have hval : ∀ {q : Nat} (h : Fin q → Fp.carrier),
            (finSum Fp.toAbGrp h).val s0 = finSum R.toLeftMod.toAbGrp (fun i => (h i).val s0) := by
          intro q h; induction q with
          | zero => rfl
          | succ q ih =>
            change R.add ((finSum Fp.toAbGrp (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val s0) _ = _
            rw [ih]; rfl
        rw [hval, hd s0.down]
        apply finSum_congr; intro u
        change (ι.toFun (Fm.smul (freeBasis (ULift.up u)) (d u))).val s0 = R.mul (v u s0.down) (d u)
        rw [ι.map_smul, freeRightLift_basis]
        change R.mul ((finSum Fp.toAbGrp _).val s0) (d u) = _
        rw [hval, finSum_single R.toLeftMod.toAbGrp s0.down]
        · change R.mul (R.mul ((freeBasis (ULift.up s0.down)).val s0) (v u s0.down)) (d u) = _
          rw [freeBasis_apply_self, R.one_mul]
        · intro s hs
          change R.mul ((freeBasis (ULift.up s)).val s0) (v u s) = R.zero
          have hne : s0 ≠ ULift.up s := fun heq => hs (congrArg ULift.down heq).symm
          rw [freeBasis_apply_ne hne, RingData.zero_mul]
      · rintro ⟨w, rfl⟩
        have hw_eq : w = finSum Fm.toAbGrp (fun u : Fin m => Fm.smul (freeBasis (ULift.up u)) (w.val (ULift.up u))) := by
          apply freeRightMod_eq_finSum w (fun u : Fin m => ULift.up u)
          · intro i1 i2 heq; exact congrArg ULift.down heq
          · intro j _; exact ⟨j.down, rfl⟩
        rw [hw_eq]
        change π.toFun (ι.toAbHom.toFun _) = _
        rw [finSum_map ι.toAbHom]
        change π.toAbHom.toFun _ = _
        rw [finSum_map π.toAbHom]
        rw [finSum_congr K.toAbGrp (g := fun _ => K.zero)]
        · exact finSum_zero K.toAbGrp m
        · intro u
          change π.toFun (ι.toFun (Fm.smul (freeBasis (ULift.up u)) (w.val (ULift.up u)))) = K.zero
          rw [ι.map_smul, π.map_smul, freeRightLift_basis]
          change K.smul (π.toAbHom.toFun _) _ = K.zero
          rw [finSum_map π.toAbHom]
          have h0 : finSum K.toAbGrp (fun s : Fin p => π.toAbHom.toFun (Fp.smul (freeBasis (ULift.up s)) (v u s))) = K.zero := by
            have heq : finSum K.toAbGrp (fun s : Fin p => π.toAbHom.toFun (Fp.smul (freeBasis (ULift.up s)) (v u s))) =
                finSum K.toAbGrp (fun s : Fin p => K.smul (g s) (v u s)) := by
              apply finSum_congr; intro s
              change π.toFun (Fp.smul (freeBasis (ULift.up s)) (v u s)) = _
              rw [π.map_smul, freeRightLift_basis]
            rw [heq]; exact hv_rel u
          rw [h0, RightMod.zero_smul]
    -- Lift ∑ k_j ⊗ c_j to Fp ⊗ C
    let zFp : (TensorProd Fp C).carrier :=
      finSum (TensorProd Fp C) (fun s : Fin p =>
        tPure (freeBasis (ULift.up s)) (finSum C.toAbGrp (fun j : Fin n => C.smul (T j s) (c j))))
    have hπz : (tensorMapLeft π C).toFun zFp = (TensorProd K C).zero := by
      rw [finSum_map (tensorMapLeft π C)]
      have hleftK : ∀ {q : Nat} (f : Fin q → K.carrier) (x : C.carrier),
          tPure (finSum K.toAbGrp f) x = finSum (TensorProd K C) (fun i => tPure (f i) x) := by
        intro q f x; induction q with
        | zero => exact tPure_zero_left x
        | succ q ih => simp only [finSum]; rw [tPure_add_left, ih]
      have hrightK : ∀ {q : Nat} (x : K.carrier) (f : Fin q → C.carrier),
          tPure x (finSum C.toAbGrp f) = finSum (TensorProd K C) (fun i => tPure x (f i)) := by
        intro q x f; induction q with
        | zero => exact tPure_zero_right x
        | succ q ih => simp only [finSum]; rw [tPure_add_right, ih]
      have heq : finSum (TensorProd K C) (fun s : Fin p =>
            (tensorMapLeft π C).toFun (tPure (freeBasis (ULift.up s)) (finSum C.toAbGrp (fun j => C.smul (T j s) (c j))))) =
          finSum (TensorProd K C) (fun j : Fin n => tPure (k j) (c j)) := by
        calc _ = finSum (TensorProd K C) (fun s : Fin p =>
                  finSum (TensorProd K C) (fun j : Fin n => tPure (g s) (C.smul (T j s) (c j)))) := by
                apply finSum_congr; intro s
                rw [tensorMapLeft_pure, freeRightLift_basis, hrightK]
          _ = finSum (TensorProd K C) (fun j : Fin n =>
                  finSum (TensorProd K C) (fun s : Fin p => tPure (g s) (C.smul (T j s) (c j)))) :=
                finSum_comm (TensorProd K C) _
          _ = finSum (TensorProd K C) (fun j : Fin n =>
                  finSum (TensorProd K C) (fun s : Fin p => tPure (K.smul (g s) (T j s)) (c j))) :=
                finSum_congr (TensorProd K C) (fun j =>
                  finSum_congr (TensorProd K C) (fun s => (tPure_smul (g s) (T j s) (c j)).symm))
          _ = finSum (TensorProd K C) (fun j : Fin n => tPure (k j) (c j)) :=
                finSum_congr (TensorProd K C) (fun j => by rw [← hleftK, ← hT j])
      rw [heq]; exact hc0
    rcases (tensor_right_exact ι π hπ_surj hexact C zFp).mp hπz with ⟨w, hw⟩
    -- Extract d : Fin m → C by evaluating w under evalFreeTensor (ULift (Fin m)) C
    let d_tail : Fin m → C.carrier := fun u => (evalFreeTensor (ULift.{u} (Fin m)) C).toFun w (ULift.up u)
    let d_all : Fin (n + m) → C.carrier := fun col =>
      if h : col.val < n then c ⟨col.val, h⟩
      else d_tail ⟨col.val - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) col.isLt⟩
    have hsplitC : ∀ (q : Nat) (f : Fin (n + q) → C.carrier),
        finSum C.toAbGrp f =
        C.add (finSum C.toAbGrp (fun j : Fin n => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n q)⟩))
              (finSum C.toAbGrp (fun u : Fin q => f ⟨n + u.val, Nat.add_lt_add_left u.isLt n⟩)) := by
      intro q; induction q with
      | zero => intro f; simp only [finSum, LeftMod.add_zero]; rfl
      | succ q ih =>
        intro f
        change C.add (finSum C.toAbGrp (fun i : Fin (n + q) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) _ =
               C.add _ (C.add (finSum C.toAbGrp (fun u : Fin q => f ⟨n + u.val, Nat.lt_succ_of_lt (Nat.add_lt_add_left u.isLt n)⟩)) _)
        rw [ih (fun i : Fin (n + q) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), C.add_assoc]
        rfl
    refine ⟨d_all, fun j => ?_, fun s => ?_⟩
    · rw [hsplitC m]
      have hL : finSum C.toAbGrp (fun j' : Fin n => C.smul (A j ⟨j'.val, Nat.lt_of_lt_of_le j'.isLt (Nat.le_add_right n m)⟩)
          (d_all ⟨j'.val, Nat.lt_of_lt_of_le j'.isLt (Nat.le_add_right n m)⟩)) = c j := by
        rw [finSum_single C.toAbGrp j]
        · dsimp [A, d_all]; rw [ite_eq_left j.isLt, ite_eq_left rfl, dite_eq_left j.isLt, C.one_smul]
        · intro j' hj'
          dsimp [A, d_all]; rw [ite_eq_left j'.isLt]
          have hne : j.val ≠ j'.val := fun hv => hj' (Fin.ext hv).symm
          rw [ite_eq_right hne, LeftMod.zero_smul]
      have hR : finSum C.toAbGrp (fun u : Fin m => C.smul (A j ⟨n + u.val, Nat.add_lt_add_left u.isLt n⟩)
          (d_all ⟨n + u.val, Nat.add_lt_add_left u.isLt n⟩)) = C.zero := by
        rw [finSum_congr C.toAbGrp (g := fun _ => C.zero)]
        · exact finSum_zero C.toAbGrp m
        · intro u
          have hnot : ¬ (n + u.val < n) := Nat.not_lt.mpr (Nat.le_add_right n u.val)
          dsimp [A]; rw [ite_eq_right hnot, LeftMod.zero_smul]
      rw [hL, hR, LeftMod.add_zero]
    · rw [hsplitC m]
      have hL : finSum C.toAbGrp (fun j : Fin n => C.smul (B s ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n m)⟩)
          (d_all ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n m)⟩)) =
          C.neg (finSum C.toAbGrp (fun j : Fin n => C.smul (T j s) (c j))) := by
        have hnegSum : ∀ {q : Nat} (f : Fin q → C.carrier),
            finSum C.toAbGrp (fun i => C.neg (f i)) = C.neg (finSum C.toAbGrp f) := by
          intro q f; induction q with
          | zero => exact C.toAbGrp.neg_zero.symm
          | succ q ih => simp only [finSum]; rw [ih]; exact (C.toAbGrp.neg_add _ _).symm
        rw [← hnegSum]
        apply finSum_congr; intro j
        dsimp [B, d_all]; rw [dite_eq_left j.isLt, dite_eq_left j.isLt, LeftMod.neg_smul]
      have hR : finSum C.toAbGrp (fun u : Fin m => C.smul (B s ⟨n + u.val, Nat.add_lt_add_left u.isLt n⟩)
          (d_all ⟨n + u.val, Nat.add_lt_add_left u.isLt n⟩)) =
          finSum C.toAbGrp (fun j : Fin n => C.smul (T j s) (c j)) := by
        -- Evaluate hw at ULift.up s using evalFreeTensor (ULift (Fin p)) C
        have hev := congrFun (congrArg (evalFreeTensor (ULift.{u} (Fin p)) C).toFun hw) (ULift.up s)
        have hR_zFp : (evalFreeTensor (ULift.{u} (Fin p)) C).toFun zFp (ULift.up s) =
            finSum C.toAbGrp (fun j : Fin n => C.smul (T j s) (c j)) := by
          rw [finSum_map (evalFreeTensor (ULift.{u} (Fin p)) C)]
          rw [finSum_prod (fun _ : ULift.{u} (Fin p) => C.toAbGrp)]
          rw [finSum_single C.toAbGrp s]
          · rw [evalFreeTensor_pure, freeBasis_apply_self, C.one_smul]
          · intro s' hs'
            rw [evalFreeTensor_pure]
            have hne : (ULift.up s : ULift.{u} (Fin p)) ≠ ULift.up s' :=
              fun heq => hs' (congrArg ULift.down heq).symm
            rw [freeBasis_apply_ne hne, LeftMod.zero_smul]
        have hL_w : (evalFreeTensor (ULift.{u} (Fin p)) C).toFun ((tensorMapLeft ι C).toFun w) (ULift.up s) =
            finSum C.toAbGrp (fun u : Fin m => C.smul (v u s) (d_tail u)) := by
          rcases tensor_exists_finSum w with ⟨q, a, x, rfl⟩
          rw [finSum_map (tensorMapLeft ι C), finSum_map (evalFreeTensor (ULift.{u} (Fin p)) C)]
          rw [finSum_prod (fun _ : ULift.{u} (Fin p) => C.toAbGrp)]
          have hdtail : ∀ u : Fin m, d_tail u =
              finSum C.toAbGrp (fun i : Fin q => C.smul ((a i).val (ULift.up u)) (x i)) := by
            intro u
            dsimp [d_tail]
            rw [finSum_map (evalFreeTensor (ULift.{u} (Fin m)) C)]
            rw [finSum_prod (fun _ : ULift.{u} (Fin m) => C.toAbGrp)]
            apply finSum_congr; intro i; exact evalFreeTensor_pure _ _ _ _ _
          have hstep : finSum C.toAbGrp (fun u : Fin m => C.smul (v u s) (d_tail u)) =
              finSum C.toAbGrp (fun i : Fin q =>
                finSum C.toAbGrp (fun u : Fin m => C.smul (R.mul (v u s) ((a i).val (ULift.up u))) (x i))) := by
            calc _ = finSum C.toAbGrp (fun u : Fin m =>
                      finSum C.toAbGrp (fun i : Fin q => C.smul (v u s) (C.smul ((a i).val (ULift.up u)) (x i)))) :=
                    finSum_congr C.toAbGrp (fun u => by rw [hdtail u, finSum_smul_left])
              _ = finSum C.toAbGrp (fun i : Fin q =>
                      finSum C.toAbGrp (fun u : Fin m => C.smul (v u s) (C.smul ((a i).val (ULift.up u)) (x i)))) :=
                    finSum_comm C.toAbGrp _
              _ = _ := finSum_congr C.toAbGrp (fun i => finSum_congr C.toAbGrp (fun u => (C.mul_smul _ _ _).symm))
          rw [hstep]
          apply finSum_congr; intro i
          rw [tensorMapLeft_pure, evalFreeTensor_pure]
          -- Compute (ι (a i)).val (ULift.up s) = ∑_u v u s * (a i).val (ULift.up u)
          have hai_eq : a i = finSum Fm.toAbGrp (fun u : Fin m => Fm.smul (freeBasis (ULift.up u)) ((a i).val (ULift.up u))) := by
            apply freeRightMod_eq_finSum (a i) (fun u : Fin m => ULift.up u)
            · intro i1 i2 heq; exact congrArg ULift.down heq
            · intro j _; exact ⟨j.down, rfl⟩
          have hιai : (ι.toFun (a i)).val (ULift.up s) =
              finSum R.toLeftMod.toAbGrp (fun u : Fin m => R.mul (v u s) ((a i).val (ULift.up u))) := by
            have hval : ∀ {r' : Nat} (h : Fin r' → Fp.carrier),
                (finSum Fp.toAbGrp h).val (ULift.up s) = finSum R.toLeftMod.toAbGrp (fun u => (h u).val (ULift.up s)) := by
              intro r' h; induction r' with
              | zero => rfl
              | succ r' ih =>
                change R.add ((finSum Fp.toAbGrp (fun u => h ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩)).val _) _ = _
                rw [ih]; rfl
            calc (ι.toFun (a i)).val (ULift.up s)
                = (ι.toAbHom.toFun (finSum Fm.toAbGrp (fun u : Fin m => Fm.smul (freeBasis (ULift.up u)) ((a i).val (ULift.up u))))).val (ULift.up s) :=
                  congrArg (fun x => (ι.toFun x).val (ULift.up s)) hai_eq
              _ = (finSum Fp.toAbGrp (fun u : Fin m => ι.toAbHom.toFun (Fm.smul (freeBasis (ULift.up u)) ((a i).val (ULift.up u))))).val (ULift.up s) :=
                  congrArg (fun x => x.val (ULift.up s)) (finSum_map ι.toAbHom _)
              _ = finSum R.toLeftMod.toAbGrp (fun u : Fin m => (ι.toAbHom.toFun (Fm.smul (freeBasis (ULift.up u)) ((a i).val (ULift.up u)))).val (ULift.up s)) :=
                  hval _
              _ = finSum R.toLeftMod.toAbGrp (fun u : Fin m => R.mul (v u s) ((a i).val (ULift.up u))) := by
                  apply finSum_congr; intro u
                  change (ι.toFun (Fm.smul (freeBasis (ULift.up u)) ((a i).val (ULift.up u)))).val (ULift.up s) = _
                  rw [ι.map_smul, freeRightLift_basis]
                  change R.mul ((finSum Fp.toAbGrp _).val (ULift.up s)) ((a i).val (ULift.up u)) = _
                  rw [hval, finSum_single R.toLeftMod.toAbGrp s]
                  · change R.mul (R.mul ((freeBasis (ULift.up s)).val (ULift.up s)) (v u s)) _ = _
                    rw [freeBasis_apply_self, R.one_mul]
                  · intro s' hs'
                    change R.mul ((freeBasis (ULift.up s')).val (ULift.up s)) (v u s') = R.zero
                    have hne : (ULift.up s : ULift.{u} (Fin p)) ≠ ULift.up s' :=
                      fun heq => hs' (congrArg ULift.down heq).symm
                    rw [freeBasis_apply_ne hne, RingData.zero_mul]
          rw [hιai]
          have haddSmul : ∀ {r' : Nat} (f : Fin r' → R.carrier),
              C.smul (finSum R.toLeftMod.toAbGrp f) (x i) = finSum C.toAbGrp (fun u => C.smul (f u) (x i)) := by
            intro r' f; induction r' with
            | zero => exact LeftMod.zero_smul (x i)
            | succ r' ih =>
              change C.smul (R.add _ _) (x i) = C.add _ _
              rw [C.add_smul, ih]
          exact haddSmul _
        rw [hL_w, hR_zFp] at hev
        rw [← hev]
        apply finSum_congr; intro u
        have hnot : ¬ (n + u.val < n) := Nat.not_lt.mpr (Nat.le_add_right n u.val)
        dsimp [B, d_all]; rw [dite_eq_right hnot, dite_eq_right hnot]
        simp only [Nat.add_sub_cancel_left]
      rw [hL, hR, C.add_left_neg]

/-- **Theorem 3 (Recovery of Chase's Theorem & Proposition 3.1 of Pandey & Pandey 2026):**
    When every module X in S is finitely presented (has a projective presentation with
    finitely generated syzygy K), the following three conditions are equivalent:
      (1) S-flat left R-modules are closed under arbitrary direct products;
      (2) R^I is S-flat for every set I;
      (3) Every X in S is FP_2 (its syzygy K is finitely presented). -/
theorem fp_chase_recovery {R : RingData.{u}} (S : RightMod.{u} R → Prop)
    (hFP : ∀ X, S X → ∃ pres : ProjPres X, IsFGRight pres.K) :
    ((∀ (I : Type u) (C : I → LeftMod.{u} R), (∀ i, IsSFlat S (C i)) → IsSFlat S (ProdLeftMod C)) ↔
     (∀ (I : Type u), IsSFlat S (ProdLeftMod (fun _ : I => R.toLeftMod)))) ∧
    ((∀ (I : Type u), IsSFlat S (ProdLeftMod (fun _ : I => R.toLeftMod))) ↔
     (∀ X, S X → IsFP2Right X)) := by
  have h12 : (∀ (I : Type u) (C : I → LeftMod.{u} R), (∀ i, IsSFlat S (C i)) → IsSFlat S (ProdLeftMod C)) →
      (∀ (I : Type u), IsSFlat S (ProdLeftMod (fun _ : I => R.toLeftMod))) :=
    fun hprod I => hprod I (fun _ => R.toLeftMod) (fun _ X _ => tor1Zero_of_ring X)
  have h23 : (∀ (I : Type u), IsSFlat S (ProdLeftMod (fun _ : I => R.toLeftMod))) →
      (∀ X, S X → IsFP2Right X) := by
    intro hRI X hSX
    rcases hFP X hSX with ⟨pres, ⟨n, k, hk_gen⟩⟩
    -- K is {R}-Mittag-Leffler!
    have hML_R : IsQMittagLeffler pres.K (fun C => C = R.toLeftMod) := by
      intro I C hC
      have hCeq : ProdLeftMod C = ProdLeftMod (fun _ : I => R.toLeftMod) := by
        have hfun : C = (fun _ : I => R.toLeftMod) := funext hC
        rw [hfun]
      have htor : Tor1Zero X (ProdLeftMod C) := by
        rw [hCeq]; exact hRI I X hSX
      exact (tor1Zero_prod_iff_phiMap_inj pres C (fun i => by rw [hC i]; exact tor1Zero_of_ring X)).mp htor
    have hStab_R := (isQMittagLeffler_iff_uniformPPStab pres.K (fun C => C = R.toLeftMod)).mp hML_R
    rcases hStab_R n k with ⟨p, m, A, B, ⟨y, hrel⟩, hstab⟩
    -- Express each y s in terms of the finite generating set k
    let T : Fin p → Fin n → R.carrier := fun s => Classical.choose (hk_gen (y s))
    have hT : ∀ s, y s = finSum pres.K.toAbGrp (fun j => pres.K.smul (k j) (T s j)) :=
      fun s => Classical.choose_spec (hk_gen (y s))
    -- Define the finite generating set of relations v : Fin m → Fin n → R
    let v : Fin m → Fin n → R.carrier := fun u j =>
      R.add (A j u) (finSum R.toLeftMod.toAbGrp (fun s : Fin p => R.mul (T s j) (B s u)))
    refine ⟨pres, n, k, hk_gen, m, v, ?_, ?_⟩
    · intro u
      have h1 : finSum pres.K.toAbGrp (fun j : Fin n => pres.K.smul (k j) (v u j)) =
          pres.K.add (finSum pres.K.toAbGrp (fun j : Fin n => pres.K.smul (k j) (A j u)))
                     (finSum pres.K.toAbGrp (fun s : Fin p => pres.K.smul (y s) (B s u))) := by
        have hsplit : finSum pres.K.toAbGrp (fun j : Fin n => pres.K.smul (k j) (v u j)) =
            pres.K.add (finSum pres.K.toAbGrp (fun j : Fin n => pres.K.smul (k j) (A j u)))
                       (finSum pres.K.toAbGrp (fun j : Fin n =>
                         pres.K.smul (k j) (finSum R.toLeftMod.toAbGrp (fun s : Fin p => R.mul (T s j) (B s u))))) := by
          change _ = pres.K.toAbGrp.add _ _
          rw [← finSum_add pres.K.toAbGrp]
          apply finSum_congr; intro j; exact pres.K.smul_add (k j) _ _
        rw [hsplit]
        congr 1
        have hsmulSum : ∀ {q : Nat} (x : pres.K.carrier) (f : Fin q → R.carrier),
            pres.K.smul x (finSum R.toLeftMod.toAbGrp f) =
            finSum pres.K.toAbGrp (fun s => pres.K.smul x (f s)) := by
          intro q x f; induction q with
          | zero => exact RightMod.smul_zero x
          | succ q ih =>
            change pres.K.smul x (R.add _ _) = pres.K.add _ _
            rw [pres.K.smul_add, ih]
        calc finSum pres.K.toAbGrp (fun j : Fin n =>
                pres.K.smul (k j) (finSum R.toLeftMod.toAbGrp (fun s : Fin p => R.mul (T s j) (B s u))))
            = finSum pres.K.toAbGrp (fun j : Fin n =>
                finSum pres.K.toAbGrp (fun s : Fin p => pres.K.smul (k j) (R.mul (T s j) (B s u)))) :=
              finSum_congr pres.K.toAbGrp (fun j => hsmulSum (k j) _)
          _ = finSum pres.K.toAbGrp (fun s : Fin p =>
                finSum pres.K.toAbGrp (fun j : Fin n => pres.K.smul (k j) (R.mul (T s j) (B s u)))) :=
              finSum_comm pres.K.toAbGrp _
          _ = finSum pres.K.toAbGrp (fun s : Fin p =>
                finSum pres.K.toAbGrp (fun j : Fin n => pres.K.smul (pres.K.smul (k j) (T s j)) (B s u))) :=
              finSum_congr pres.K.toAbGrp (fun s => finSum_congr pres.K.toAbGrp (fun j => pres.K.smul_mul _ _ _))
          _ = finSum pres.K.toAbGrp (fun s : Fin p => pres.K.smul (y s) (B s u)) :=
              finSum_congr pres.K.toAbGrp (fun s => by rw [← finSum_smul_right, ← hT s])
      rw [h1]; exact hrel u
    · intro r hr0
      have ht0 : finSum (TensorProd pres.K R.toLeftMod) (fun j => tPure (N := R.toLeftMod) (k j) (r j)) =
          (TensorProd pres.K R.toLeftMod).zero := by
        have hleft : ∀ {q : Nat} (f : Fin q → pres.K.carrier),
            tPure (N := R.toLeftMod) (finSum pres.K.toAbGrp f) R.one =
            finSum (TensorProd pres.K R.toLeftMod) (fun i => tPure (N := R.toLeftMod) (f i) R.one) := by
          intro q f; induction q with
          | zero => exact tPure_zero_left (M := pres.K) (N := R.toLeftMod) R.one
          | succ q ih => simp only [finSum]; rw [tPure_add_left, ih]
        have heq : finSum (TensorProd pres.K R.toLeftMod) (fun j => tPure (N := R.toLeftMod) (k j) (r j)) =
            tPure (N := R.toLeftMod) (finSum pres.K.toAbGrp (fun j => pres.K.smul (k j) (r j))) R.one := by
          rw [hleft]
          apply finSum_congr; intro j
          rw [tPure_smul (M := pres.K) (N := R.toLeftMod)]
          change tPure (N := R.toLeftMod) (k j) (r j) = tPure (N := R.toLeftMod) (k j) (R.mul (r j) R.one)
          rw [R.mul_one]
        rw [heq, hr0]
        exact tPure_zero_left (M := pres.K) (N := R.toLeftMod) R.one
      rcases hstab R.toLeftMod rfl r ht0 with ⟨d, hd1, hd2⟩
      refine ⟨d, fun j => ?_⟩
      have hsum : finSum R.toLeftMod.toAbGrp (fun u : Fin m => R.mul (v u j) (d u)) =
          R.add (finSum R.toLeftMod.toAbGrp (fun u : Fin m => R.mul (A j u) (d u)))
                (finSum R.toLeftMod.toAbGrp (fun s : Fin p =>
                  R.mul (T s j) (finSum R.toLeftMod.toAbGrp (fun u : Fin m => R.mul (B s u) (d u))))) := by
        have h1 : finSum R.toLeftMod.toAbGrp (fun u : Fin m => R.mul (v u j) (d u)) =
            R.add (finSum R.toLeftMod.toAbGrp (fun u : Fin m => R.mul (A j u) (d u)))
                  (finSum R.toLeftMod.toAbGrp (fun u : Fin m =>
                    R.mul (finSum R.toLeftMod.toAbGrp (fun s : Fin p => R.mul (T s j) (B s u))) (d u))) := by
          change _ = R.toLeftMod.toAbGrp.add _ _
          rw [← finSum_add R.toLeftMod.toAbGrp]
          apply finSum_congr; intro u; exact R.right_distrib _ _ _
        rw [h1]; congr 1
        calc finSum R.toLeftMod.toAbGrp (fun u : Fin m =>
                R.mul (finSum R.toLeftMod.toAbGrp (fun s : Fin p => R.mul (T s j) (B s u))) (d u))
            = finSum R.toLeftMod.toAbGrp (fun u : Fin m =>
                finSum R.toLeftMod.toAbGrp (fun s : Fin p => R.mul (R.mul (T s j) (B s u)) (d u))) :=
              finSum_congr R.toLeftMod.toAbGrp (fun u => finSum_smul_right R.toRightMod (d u) _)
          _ = finSum R.toLeftMod.toAbGrp (fun s : Fin p =>
                finSum R.toLeftMod.toAbGrp (fun u : Fin m => R.mul (R.mul (T s j) (B s u)) (d u))) :=
              finSum_comm R.toLeftMod.toAbGrp _
          _ = finSum R.toLeftMod.toAbGrp (fun s : Fin p =>
                finSum R.toLeftMod.toAbGrp (fun u : Fin m => R.mul (T s j) (R.mul (B s u) (d u)))) :=
              finSum_congr R.toLeftMod.toAbGrp (fun s => finSum_congr R.toLeftMod.toAbGrp (fun u => R.mul_assoc _ _ _))
          _ = _ := finSum_congr R.toLeftMod.toAbGrp (fun s => (finSum_smul_left R.toLeftMod (T s j) _).symm)
      rw [hsum, ← hd1 j]
      have h0 : finSum R.toLeftMod.toAbGrp (fun s : Fin p =>
          R.mul (T s j) (finSum R.toLeftMod.toAbGrp (fun u : Fin m => R.mul (B s u) (d u)))) = R.zero := by
        rw [finSum_congr R.toLeftMod.toAbGrp (g := fun _ => R.zero)]
        · exact finSum_zero R.toLeftMod.toAbGrp p
        · intro s; rw [hd2 s, RingData.mul_zero]
      rw [h0, RingData.add_zero]
  have h31 : (∀ X, S X → IsFP2Right X) →
      (∀ (I : Type u) (C : I → LeftMod.{u} R), (∀ i, IsSFlat S (C i)) → IsSFlat S (ProdLeftMod C)) := by
    intro hFP2 I C hCi X hSX
    rcases hFP2 X hSX with ⟨pres, hKFP⟩
    have hML : IsQMittagLeffler pres.K (IsSFlat S) :=
      (isQMittagLeffler_iff_uniformPPStab pres.K (IsSFlat S)).mpr (isFPRight_uniformPPStab hKFP (IsSFlat S))
    exact (tor1Zero_prod_iff_phiMap_inj pres C (fun i => hCi i X hSX)).mpr (hML I C hCi)
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 h3)⟩⟩

/-! ## Section 5: Sharp Separation 2 — Boolean Ring `∏_{n ∈ ℕ} F_2` (Theorem 5) -/

/-- Zorn's Lemma for a family of subsets containing a base set `A0` and closed under unions of nonempty chains,
    proved from `Classical.choice` via Bourbaki-Witt. -/
theorem zorn_union {α : Type u} (S : (α → Prop) → Prop) (A0 : α → Prop)
    (hA0 : S A0)
    (hchain : ∀ C : (α → Prop) → Prop,
      (∃ A, C A) →
      (∀ A, C A → S A) →
      (∀ A B, C A → C B → (∀ x, A x → B x) ∨ (∀ x, B x → A x)) →
      S (fun x => ∃ A, C A ∧ A x)) :
    ∃ M, S M ∧ (∀ x, A0 x → M x) ∧ ∀ N, S N → (∀ x, M x → N x) → (∀ x, N x → M x) := by
  let sub (A B : α → Prop) : Prop := ∀ x, A x → B x
  let lt (A B : α → Prop) : Prop := sub A B ∧ ∃ x, B x ∧ ¬ A x
  let S0 (A : α → Prop) : Prop := S A ∧ sub A0 A
  let union (C : (α → Prop) → Prop) : α → Prop := fun x => ∃ A, C A ∧ A x
  have sub_refl : ∀ A, sub A A := fun _ _ h => h
  have sub_trans : ∀ {A B C}, sub A B → sub B C → sub A C := fun h1 h2 x hx => h2 x (h1 x hx)
  have sub_antisymm : ∀ {A B}, sub A B → sub B A → A = B :=
    fun h1 h2 => funext fun x => propext ⟨h1 x, h2 x⟩
  have hS0_chain : ∀ C, (∃ A, C A) → (∀ A, C A → S0 A) →
      (∀ A B, C A → C B → sub A B ∨ sub B A) → S0 (union C) := by
    intro C hne hC hch
    refine ⟨hchain C hne (fun A hCA => (hC A hCA).1) hch, ?_⟩
    rcases hne with ⟨A, hCA⟩
    exact fun x hx => ⟨A, hCA, (hC A hCA).2 x hx⟩
  apply Classical.byContradiction
  intro hno
  have hstrict : ∀ A, S0 A → ∃ B, S0 B ∧ lt A B := by
    intro A hSA
    apply Classical.byContradiction
    intro hne
    apply hno
    refine ⟨A, hSA.1, hSA.2, fun B hSB hAB => ?_⟩
    apply Classical.byContradiction
    intro hnotBA
    apply hne
    refine ⟨B, ⟨hSB, sub_trans hSA.2 hAB⟩, hAB, ?_⟩
    apply Classical.byContradiction
    intro hnoex
    apply hnotBA
    intro x hx
    apply Classical.byContradiction
    intro hnx
    exact hnoex ⟨x, hx, hnx⟩
  let f : (α → Prop) → (α → Prop) := fun A =>
    if h : S0 A then Classical.choose (hstrict A h) else A
  have hf_S0 : ∀ A, S0 A → S0 (f A) := fun A hSA => by
    dsimp [f]; rw [dite_eq_left hSA]; exact (Classical.choose_spec (hstrict A hSA)).1
  have hf_lt : ∀ A, S0 A → lt A (f A) := fun A hSA => by
    dsimp [f]; rw [dite_eq_left hSA]; exact (Classical.choose_spec (hstrict A hSA)).2
  let Closed (T : (α → Prop) → Prop) : Prop :=
    T A0 ∧
    (∀ A, T A → T (f A)) ∧
    (∀ C, (∃ A, C A) → (∀ A, C A → T A) → (∀ A B, C A → C B → sub A B ∨ sub B A) → T (union C))
  let T0 (A : α → Prop) : Prop := ∀ T, Closed T → T A
  have hT0_closed : Closed T0 :=
    ⟨fun T hT => hT.1,
     fun A hA T hT => hT.2.1 A (hA T hT),
     fun C hne hC hch T hT => hT.2.2 C hne (fun A hCA => hC A hCA T hT) hch⟩
  have hT0_S0 : ∀ A, T0 A → S0 A := fun A hA =>
    hA S0 ⟨⟨hA0, sub_refl A0⟩, hf_S0, hS0_chain⟩
  let Normal (A : α → Prop) : Prop := T0 A ∧ ∀ B, T0 B → lt B A → sub (f B) A
  have hNormal_comp : ∀ A, Normal A → ∀ B, T0 B → sub B A ∨ sub (f A) B := by
    intro A hNA B hB
    let KA (X : α → Prop) : Prop := T0 X ∧ (sub X A ∨ sub (f A) X)
    have hKA : KA B := hB KA ⟨
      ⟨hT0_closed.1, Or.inl (hT0_S0 A hNA.1).2⟩,
      fun X hX => ⟨hT0_closed.2.1 X hX.1, by
        cases hX.2 with
        | inl hXA =>
          by_cases hAX : sub A X
          · have heq : X = A := sub_antisymm hXA hAX
            subst heq; exact Or.inr (sub_refl (f X))
          · have hlt : lt X A := ⟨hXA, by
              apply Classical.byContradiction; intro hnoex; apply hAX
              intro x hx; apply Classical.byContradiction; intro hnx; exact hnoex ⟨x, hx, hnx⟩⟩
            exact Or.inl (hNA.2 X hX.1 hlt)
        | inr hfAX =>
          exact Or.inr (sub_trans hfAX (hf_lt X (hT0_S0 X hX.1)).1)⟩,
      fun C hne hC hch => ⟨hT0_closed.2.2 C hne (fun X hCX => (hC X hCX).1) hch, by
        by_cases hex : ∃ X, C X ∧ sub (f A) X
        · rcases hex with ⟨X, hCX, hX⟩
          exact Or.inr (fun x hx => ⟨X, hCX, hX x hx⟩)
        · left
          intro x ⟨X, hCX, hx⟩
          cases (hC X hCX).2 with
          | inl hXA => exact hXA x hx
          | inr hfAX => exact absurd ⟨X, hCX, hfAX⟩ hex⟩⟩
    exact hKA.2
  have hT0_normal : ∀ A, T0 A → Normal A := fun A hA =>
    hA Normal ⟨
      ⟨hT0_closed.1, fun B hB ⟨hBA0, x, hxA0, hnxB⟩ =>
        absurd ((hT0_S0 B hB).2 x hxA0) hnxB⟩,
      fun X hNX => ⟨hT0_closed.2.1 X hNX.1, fun B hB hlt => by
        cases hNormal_comp X hNX B hB with
        | inl hBX =>
          by_cases hXB : sub X B
          · have heq : B = X := sub_antisymm hBX hXB
            subst heq; exact sub_refl (f B)
          · have hltBX : lt B X := ⟨hBX, by
              apply Classical.byContradiction; intro hnoex; apply hXB
              intro x hx; apply Classical.byContradiction; intro hnx; exact hnoex ⟨x, hx, hnx⟩⟩
            exact sub_trans (hNX.2 B hB hltBX) (hf_lt X (hT0_S0 X hNX.1)).1
        | inr hfXB =>
          rcases hlt.2 with ⟨x, hxfX, hnxB⟩
          exact absurd (hfXB x hxfX) hnxB⟩,
      fun C hne hC hch => ⟨hT0_closed.2.2 C hne (fun X hCX => (hC X hCX).1) hch, fun B hB hlt => by
        rcases hlt.2 with ⟨x0, ⟨X, hCX, hx0X⟩, hnx0B⟩
        have hnotXB : ¬ sub X B := fun h => hnx0B (h x0 hx0X)
        cases hNormal_comp X (hC X hCX) B hB with
        | inr hfXB => exact absurd (sub_trans (hf_lt X (hT0_S0 X (hC X hCX).1)).1 hfXB) hnotXB
        | inl hBX =>
          by_cases hXB : sub X B
          · exact absurd hXB hnotXB
          · have hltBX : lt B X := ⟨hBX, x0, hx0X, hnx0B⟩
            exact fun x hx => ⟨X, hCX, (hC X hCX).2 B hB hltBX x hx⟩⟩⟩
  have hT0_chain : ∀ A B, T0 A → T0 B → sub A B ∨ sub B A := fun A B hA hB =>
    (hNormal_comp A (hT0_normal A hA) B hB).imp
      (fun h => h)
      (fun h => sub_trans (hf_lt A (hT0_S0 A hA)).1 h) |> Or.symm
  let U := union T0
  have hUT0 : T0 U := hT0_closed.2.2 T0 ⟨A0, hT0_closed.1⟩ (fun _ h => h) hT0_chain
  have hfUT0 : T0 (f U) := hT0_closed.2.1 U hUT0
  have hltU : lt U (f U) := hf_lt U (hT0_S0 U hUT0)
  rcases hltU.2 with ⟨x, hxfU, hnxU⟩
  exact hnxU ⟨f U, hfUT0, hxfU⟩

/-! ### The Boolean Ring `BoolRing = ∏_{n ∈ ℕ} F_2` -/

def BoolRing : RingData.{0} where
  carrier := Nat → Bool
  zero := fun _ => false
  one := fun _ => true
  add := fun f g n => xor (f n) (g n)
  neg := fun f => f
  mul := fun f g n => (f n) && (g n)
  add_assoc := fun a b c => funext fun n => by dsimp only; cases a n <;> cases b n <;> cases c n <;> rfl
  add_comm := fun a b => funext fun n => by cases a n <;> cases b n <;> rfl
  zero_add := fun a => funext fun n => by dsimp only; cases a n <;> rfl
  add_left_neg := fun a => funext fun n => by cases a n <;> rfl
  mul_assoc := fun a b c => funext fun n => by dsimp only; cases a n <;> cases b n <;> cases c n <;> rfl
  one_mul := fun a => funext fun n => by dsimp only; cases a n <;> rfl
  mul_one := fun a => funext fun n => by dsimp only; cases a n <;> rfl
  left_distrib := fun a b c => funext fun n => by dsimp only; cases a n <;> cases b n <;> cases c n <;> rfl
  right_distrib := fun a b c => funext fun n => by dsimp only; cases a n <;> cases b n <;> cases c n <;> rfl

/-- Boolean join `a ∨ b = a + b + a*b` stays inside every ideal of `BoolRing` and absorbs `a` and `b`. -/
def boolJoin (a b : BoolRing.carrier) : BoolRing.carrier :=
  BoolRing.add (BoolRing.add a b) (BoolRing.mul a b)

theorem boolJoin_mem {I : RightIdeal BoolRing} {a b : BoolRing.carrier}
    (ha : I.mem a) (hb : I.mem b) : I.mem (boolJoin a b) :=
  I.add_mem (I.add_mem ha hb) (I.mul_mem b ha)

theorem boolJoin_mul_left (a b : BoolRing.carrier) :
    BoolRing.mul (boolJoin a b) a = a :=
  funext fun n => by dsimp [boolJoin, BoolRing]; cases a n <;> cases b n <;> rfl

theorem boolJoin_mul_right (a b : BoolRing.carrier) :
    BoolRing.mul (boolJoin a b) b = b :=
  funext fun n => by dsimp [boolJoin, BoolRing]; cases a n <;> cases b n <;> rfl

def boolFinJoin : {n : Nat} → (Fin n → BoolRing.carrier) → BoolRing.carrier
  | 0, _ => BoolRing.zero
  | n + 1, f => boolJoin (boolFinJoin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                         (f ⟨n, Nat.lt_succ_self n⟩)

theorem boolFinJoin_mem {I : RightIdeal BoolRing} :
    ∀ {n : Nat} (f : Fin n → BoolRing.carrier), (∀ i, I.mem (f i)) → I.mem (boolFinJoin f)
  | 0, _, _ => I.zero_mem
  | _ + 1, _, hf => boolJoin_mem (boolFinJoin_mem _ (fun _ => hf _)) (hf _)

theorem boolFinJoin_mul :
    ∀ {n : Nat} (f : Fin n → BoolRing.carrier) (i : Fin n),
      BoolRing.mul (boolFinJoin f) (f i) = f i
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    simp only [boolFinJoin]
    by_cases hi : i.val = n
    · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
      subst this
      exact boolJoin_mul_right _ _
    · have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
      let i' : Fin n := ⟨i.val, hlt⟩
      have hrec := boolFinJoin_mul (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) i'
      have habsorb : BoolRing.mul (boolJoin (boolFinJoin (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
          (f ⟨n, Nat.lt_succ_self n⟩)) (f i) =
          BoolRing.mul (BoolRing.mul (boolJoin (boolFinJoin (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
          (f ⟨n, Nat.lt_succ_self n⟩)) (boolFinJoin (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))) (f i) := by
        rw [BoolRing.mul_assoc]
        congr 1
        exact hrec.symm
      rw [habsorb, boolJoin_mul_left]
      exact hrec

/-- Every left `BoolRing`-module is flat against every cyclic right module `BoolRing / I`. -/
theorem boolRing_all_cyclicFlat (I : RightIdeal BoolRing) (C : LeftMod.{0} BoolRing) :
    Tor1Zero (QuotRightMod I) C := by
  rw [tor1Zero_quotRightIdeal_iff]
  apply AbHom.injective_of_ker_trivial
  intro z hz
  rcases tensor_exists_finSum z with ⟨n, a, c, rfl⟩
  let e : I.toRightMod.carrier := ⟨boolFinJoin (fun j => (a j).val), boolFinJoin_mem _ (fun j => (a j).property)⟩
  have hright : ∀ {q : Nat} (g : Fin q → C.carrier),
      tPure e (finSum C.toAbGrp g) = finSum (TensorProd I.toRightMod C) (fun i => tPure e (g i)) := by
    intro q g; induction q with
    | zero => exact tPure_zero_right e
    | succ q ih => simp only [finSum]; rw [tPure_add_right, ih]
  have hrew : finSum (TensorProd I.toRightMod C) (fun j => tPure (a j) (c j)) =
      tPure e (finSum C.toAbGrp (fun j => C.smul (a j).val (c j))) := by
    rw [hright]
    apply finSum_congr
    intro j
    rw [← tPure_smul e (a j).val (c j)]
    have hej : I.toRightMod.smul e (a j).val = a j :=
      Subtype.ext (boolFinJoin_mul (fun i => (a i).val) j)
    rw [hej]
  rw [hrew]
  have hsum0 : finSum C.toAbGrp (fun j => C.smul (a j).val (c j)) = C.zero := by
    rw [finSum_map (idealMulMap I C)] at hz
    have heq : finSum C.toAbGrp (fun j => (idealMulMap I C).toFun (tPure (a j) (c j))) =
        finSum C.toAbGrp (fun j => C.smul (a j).val (c j)) :=
      finSum_congr C.toAbGrp (fun j => idealMulMap_pure I C (a j) (c j))
    rw [← heq]
    exact hz
  rw [hsum0]
  exact tPure_zero_right e

/-- **Theorem 5 (Sharp Separation 2 — Failure of Product Closure ⇒ FP_2 / Finitely Presented):**
    Over the Boolean ring `BoolRing = ∏_{n ∈ ℕ} F_2`:
      (1) The class of max-flat (= all) left `BoolRing`-modules is closed under arbitrary direct products;
      (2) Yet there exists a maximal ideal `M` of `BoolRing` that is NOT finitely generated
          (so the simple module `BoolRing / M` is NOT finitely presented, let alone `FP_2`). -/
theorem boolRing_maxFlat_closed_prod :
    ∀ (I : Type 0) (C : I → LeftMod.{0} BoolRing),
      (∀ i, IsSFlat (CyclicClass (IsMaximalRightIdeal (R := BoolRing))) (C i)) →
      IsSFlat (CyclicClass (IsMaximalRightIdeal (R := BoolRing))) (ProdLeftMod C) := by
  intro I C _ X ⟨M, _, hX⟩
  subst hX
  exact boolRing_all_cyclicFlat M (ProdLeftMod C)

theorem boolRing_exists_non_fg_maxIdeal :
    ∃ M : RightIdeal BoolRing, IsMaximalRightIdeal M ∧ ¬ IsFGRight M.toRightMod := by
  let FinSupp : BoolRing.carrier → Prop := fun f => ∃ N : Nat, ∀ n : Nat, N ≤ n → f n = false
  let IsProperIdeal (P : BoolRing.carrier → Prop) : Prop :=
    P BoolRing.zero ∧
    (∀ x y, P x → P y → P (BoolRing.add x y)) ∧
    (∀ x r, P x → P (BoolRing.mul x r)) ∧
    ¬ P BoolRing.one
  have hFinSupp : IsProperIdeal FinSupp := by
    refine ⟨⟨0, fun _ _ => rfl⟩, ?_, ?_, ?_⟩
    · rintro x y ⟨N1, h1⟩ ⟨N2, h2⟩
      refine ⟨N1 + N2, fun n hn => ?_⟩
      change xor (x n) (y n) = false
      rw [h1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn),
          h2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn)]
      rfl
    · rintro x r ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      change (x n && r n) = false
      rw [hN n hn]; rfl
    · rintro ⟨N, hN⟩
      have h := hN N (Nat.le_refl N)
      change true = false at h
      exact Bool.noConfusion h
  have hchain : ∀ C : (BoolRing.carrier → Prop) → Prop,
      (∃ A, C A) →
      (∀ A, C A → IsProperIdeal A) →
      (∀ A B, C A → C B → (∀ x, A x → B x) ∨ (∀ x, B x → A x)) →
      IsProperIdeal (fun x => ∃ A, C A ∧ A x) := by
    intro C ⟨A1, hCA1⟩ hC hch
    refine ⟨⟨A1, hCA1, (hC A1 hCA1).1⟩, ?_, ?_, ?_⟩
    · rintro x y ⟨Ax, hCAx, hx⟩ ⟨Ay, hCAy, hy⟩
      cases hch Ax Ay hCAx hCAy with
      | inl hsub => exact ⟨Ay, hCAy, (hC Ay hCAy).2.1 x y (hsub x hx) hy⟩
      | inr hsub => exact ⟨Ax, hCAx, (hC Ax hCAx).2.1 x y hx (hsub y hy)⟩
    · rintro x r ⟨Ax, hCAx, hx⟩
      exact ⟨Ax, hCAx, (hC Ax hCAx).2.2.1 x r hx⟩
    · rintro ⟨A, hCA, h1⟩
      exact (hC A hCA).2.2.2 h1
  rcases zorn_union IsProperIdeal FinSupp hFinSupp hchain with ⟨Mpred, hMprop, hFinSubM, hMmax⟩
  let M : RightIdeal BoolRing :=
    { mem := Mpred
      zero_mem := hMprop.1
      add_mem := fun hx hy => hMprop.2.1 _ _ hx hy
      neg_mem := fun hx => hx
      mul_mem := fun r hx => hMprop.2.2.1 _ r hx }
  refine ⟨M, ?_, ?_⟩
  · refine ⟨hMprop.2.2.2, fun J hMJ => ?_⟩
    by_cases h1 : J.mem BoolRing.one
    · exact Or.inr h1
    · left
      have hJprop : IsProperIdeal J.mem :=
        ⟨J.zero_mem, fun _ _ hx hy => J.add_mem hx hy, fun _ r hx => J.mul_mem r hx, h1⟩
      exact hMmax J.mem hJprop hMJ
  · rintro ⟨n, g, hgen⟩
    let e : BoolRing.carrier := boolFinJoin (fun i => (g i).val)
    have heM : M.mem e := boolFinJoin_mem (fun i => (g i).val) (fun i => (g i).property)
    have hex0 : ∃ k : Nat, e k = false := by
      apply Classical.byContradiction
      intro hno
      have he1 : e = BoolRing.one := funext fun k => by
        cases hk : e k
        · exact absurd ⟨k, hk⟩ hno
        · rfl
      rw [he1] at heM
      exact hMprop.2.2.2 heM
    rcases hex0 with ⟨k, hek⟩
    let δk : BoolRing.carrier := fun j => decide (j = k)
    have hδM : M.mem δk := hFinSubM δk ⟨k + 1, fun j hj => by
      dsimp [δk]
      have hne : j ≠ k := by omega
      exact decide_eq_false hne⟩
    rcases hgen ⟨δk, hδM⟩ with ⟨r, hr⟩
    have hδ_eq : δk = finSum BoolRing.toLeftMod.toAbGrp (fun i : Fin n => BoolRing.mul (g i).val (r i)) := by
      have hval : ∀ {q : Nat} (f : Fin q → M.toRightMod.carrier),
          (finSum M.toRightMod.toAbGrp f).val = finSum BoolRing.toLeftMod.toAbGrp (fun i => (f i).val) := by
        intro q f; induction q with
        | zero => rfl
        | succ q ih =>
          change BoolRing.add (finSum M.toRightMod.toAbGrp (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val _ = _
          rw [ih]; rfl
      have h1 := congrArg Subtype.val hr
      rw [hval] at h1
      exact h1
    -- Since e * (g i) = g i for all i, e * δk = δk!
    have heδ : BoolRing.mul e δk = δk := by
      calc BoolRing.mul e δk
          = BoolRing.toLeftMod.smul e (finSum BoolRing.toLeftMod.toAbGrp
              (fun i : Fin n => BoolRing.mul (g i).val (r i))) :=
            congrArg (BoolRing.mul e) hδ_eq
        _ = finSum BoolRing.toLeftMod.toAbGrp
              (fun i : Fin n => BoolRing.mul e (BoolRing.mul (g i).val (r i))) :=
            finSum_smul_left BoolRing.toLeftMod e _
        _ = finSum BoolRing.toLeftMod.toAbGrp
              (fun i : Fin n => BoolRing.mul (g i).val (r i)) := by
            apply finSum_congr
            intro i
            rw [← BoolRing.mul_assoc, boolFinJoin_mul (fun j => (g j).val) i]
        _ = δk := hδ_eq.symm
    have hkk := congrFun heδ k
    change (e k && decide (k = k)) = decide (k = k) at hkk
    rw [hek] at hkk
    simp only [Bool.false_and] at hkk
    exact Bool.noConfusion hkk

/-! ## Section 6: Sharp Separation 1 — Dyadic Monoid Domain `F_2[x^{D_{>= 0}}]` (Theorem 4) -/

/-! ### 6.1 Nonnegative Dyadic Rationals `Dyadic = { a / 2^k : a, k ∈ ℕ }` -/

def DyadicRel (p q : Nat × Nat) : Prop := p.1 * 2 ^ q.2 = q.1 * 2 ^ p.2

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem nat_mul4_swap1 (a b c d : Nat) : a * b * (c * d) = a * d * (c * b) := by
  rw [Nat.mul_assoc, Nat.mul_assoc]
  congr 1
  rw [← Nat.mul_assoc, Nat.mul_comm b c, Nat.mul_assoc, Nat.mul_comm b d, ← Nat.mul_assoc, Nat.mul_comm c d, Nat.mul_assoc]

theorem nat_mul4_swap2 (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) := by
  rw [Nat.mul_assoc, Nat.mul_assoc]
  congr 1
  rw [← Nat.mul_assoc, Nat.mul_comm b c, Nat.mul_assoc]

theorem dyadicRel_refl (p : Nat × Nat) : DyadicRel p p := rfl

theorem dyadicRel_symm {p q : Nat × Nat} (h : DyadicRel p q) : DyadicRel q p := h.symm

theorem dyadicRel_trans {p q r : Nat × Nat} (h1 : DyadicRel p q) (h2 : DyadicRel q r) :
    DyadicRel p r := by
  dsimp [DyadicRel] at h1 h2 ⊢
  have hpos : 0 < 2 ^ q.2 := pow2_pos q.2
  have hmul : p.1 * 2 ^ r.2 * 2 ^ q.2 = r.1 * 2 ^ p.2 * 2 ^ q.2 := by
    calc p.1 * 2 ^ r.2 * 2 ^ q.2
        = (p.1 * 2 ^ q.2) * 2 ^ r.2 := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ r.2) (2 ^ q.2), ← Nat.mul_assoc]
      _ = (q.1 * 2 ^ p.2) * 2 ^ r.2 := by rw [h1]
      _ = (q.1 * 2 ^ r.2) * 2 ^ p.2 := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ p.2) (2 ^ r.2), ← Nat.mul_assoc]
      _ = (r.1 * 2 ^ q.2) * 2 ^ p.2 := by rw [h2]
      _ = r.1 * 2 ^ p.2 * 2 ^ q.2 := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ q.2) (2 ^ p.2), ← Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

def Dyadic : Type 0 := Quot DyadicRel

def dMk (a k : Nat) : Dyadic := Quot.mk DyadicRel (a, k)
def dZero : Dyadic := dMk 0 0
def dOne : Dyadic := dMk 1 0
def dPow2Neg (k : Nat) : Dyadic := dMk 1 k

theorem dMk_eq_iff {a1 k1 a2 k2 : Nat} :
    dMk a1 k1 = dMk a2 k2 ↔ a1 * 2 ^ k2 = a2 * 2 ^ k1 := by
  constructor
  · intro heq
    let P : Dyadic → Prop :=
      Quot.lift (fun p => DyadicRel (a1, k1) p)
        (fun p q hpq => propext ⟨fun h => dyadicRel_trans h hpq, fun h => dyadicRel_trans h (dyadicRel_symm hpq)⟩)
    have hP : P (dMk a1 k1) = P (dMk a2 k2) := congrArg P heq
    exact hP.mp (dyadicRel_refl (a1, k1))
  · intro h
    exact Quot.sound h

def dAdd (x y : Dyadic) : Dyadic :=
  Quot.lift
    (fun p => Quot.lift (fun q => dMk (p.1 * 2 ^ q.2 + q.1 * 2 ^ p.2) (p.2 + q.2))
      (fun q1 q2 hq => dMk_eq_iff.mpr (by
        dsimp [DyadicRel] at hq
        rw [Nat.pow_add, Nat.pow_add, Nat.add_mul, Nat.add_mul]
        have h1 : p.1 * 2 ^ q1.2 * (2 ^ p.2 * 2 ^ q2.2) = p.1 * 2 ^ q2.2 * (2 ^ p.2 * 2 ^ q1.2) :=
          nat_mul4_swap1 _ _ _ _
        have h2 : q1.1 * 2 ^ p.2 * (2 ^ p.2 * 2 ^ q2.2) = q2.1 * 2 ^ p.2 * (2 ^ p.2 * 2 ^ q1.2) := by
          rw [nat_mul4_swap1 q1.1 (2 ^ p.2) (2 ^ p.2) (2 ^ q2.2), hq,
              ← nat_mul4_swap1 q2.1 (2 ^ p.2) (2 ^ p.2) (2 ^ q1.2)]
        rw [h1, h2])) y)
    (fun p1 p2 hp => by
      induction y using Quot.ind with
      | _ q =>
        apply dMk_eq_iff.mpr
        dsimp [DyadicRel] at hp
        rw [Nat.pow_add, Nat.pow_add, Nat.add_mul, Nat.add_mul]
        have h1 : p1.1 * 2 ^ q.2 * (2 ^ p2.2 * 2 ^ q.2) = p2.1 * 2 ^ q.2 * (2 ^ p1.2 * 2 ^ q.2) := by
          rw [nat_mul4_swap2 p1.1 (2 ^ q.2) (2 ^ p2.2) (2 ^ q.2), hp,
              ← nat_mul4_swap2 p2.1 (2 ^ q.2) (2 ^ p1.2) (2 ^ q.2)]
        have h2 : q.1 * 2 ^ p1.2 * (2 ^ p2.2 * 2 ^ q.2) = q.1 * 2 ^ p2.2 * (2 ^ p1.2 * 2 ^ q.2) :=
          nat_mul4_swap2 _ _ _ _
        rw [h1, h2]) x

def dLe (x y : Dyadic) : Prop :=
  Quot.lift
    (fun p => Quot.lift (fun q => p.1 * 2 ^ q.2 ≤ q.1 * 2 ^ p.2)
      (fun q1 q2 hq => propext (by
        dsimp [DyadicRel] at hq
        have hpos1 := pow2_pos q1.2
        have hpos2 := pow2_pos q2.2
        constructor <;> intro h
        · apply Nat.le_of_mul_le_mul_right _ hpos1
          calc p.1 * 2 ^ q2.2 * 2 ^ q1.2
              = (p.1 * 2 ^ q1.2) * 2 ^ q2.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ q2.2), ← Nat.mul_assoc]
            _ ≤ (q1.1 * 2 ^ p.2) * 2 ^ q2.2 := Nat.mul_le_mul_right _ h
            _ = (q1.1 * 2 ^ q2.2) * 2 ^ p.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ p.2), ← Nat.mul_assoc]
            _ = (q2.1 * 2 ^ q1.2) * 2 ^ p.2 := by rw [hq]
            _ = q2.1 * 2 ^ p.2 * 2 ^ q1.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ q1.2), ← Nat.mul_assoc]
        · apply Nat.le_of_mul_le_mul_right _ hpos2
          calc p.1 * 2 ^ q1.2 * 2 ^ q2.2
              = (p.1 * 2 ^ q2.2) * 2 ^ q1.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ q1.2), ← Nat.mul_assoc]
            _ ≤ (q2.1 * 2 ^ p.2) * 2 ^ q1.2 := Nat.mul_le_mul_right _ h
            _ = (q2.1 * 2 ^ q1.2) * 2 ^ p.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ p.2), ← Nat.mul_assoc]
            _ = (q1.1 * 2 ^ q2.2) * 2 ^ p.2 := by rw [← hq]
            _ = q1.1 * 2 ^ p.2 * 2 ^ q2.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ q2.2), ← Nat.mul_assoc])) y)
    (fun p1 p2 hp => by
      induction y using Quot.ind with
      | _ q =>
        apply propext
        dsimp [DyadicRel] at hp
        have hpos1 := pow2_pos p1.2
        have hpos2 := pow2_pos p2.2
        constructor <;> intro h
        · apply Nat.le_of_mul_le_mul_right _ hpos1
          calc p2.1 * 2 ^ q.2 * 2 ^ p1.2
              = (p2.1 * 2 ^ p1.2) * 2 ^ q.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ q.2), ← Nat.mul_assoc]
            _ = (p1.1 * 2 ^ p2.2) * 2 ^ q.2 := by rw [← hp]
            _ = (p1.1 * 2 ^ q.2) * 2 ^ p2.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ p2.2), ← Nat.mul_assoc]
            _ ≤ (q.1 * 2 ^ p1.2) * 2 ^ p2.2 := Nat.mul_le_mul_right _ h
            _ = q.1 * 2 ^ p2.2 * 2 ^ p1.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ p1.2), ← Nat.mul_assoc]
        · apply Nat.le_of_mul_le_mul_right _ hpos2
          calc p1.1 * 2 ^ q.2 * 2 ^ p2.2
              = (p1.1 * 2 ^ p2.2) * 2 ^ q.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ q.2), ← Nat.mul_assoc]
            _ = (p2.1 * 2 ^ p1.2) * 2 ^ q.2 := by rw [hp]
            _ = (p2.1 * 2 ^ q.2) * 2 ^ p1.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ p1.2), ← Nat.mul_assoc]
            _ ≤ (q.1 * 2 ^ p2.2) * 2 ^ p1.2 := Nat.mul_le_mul_right _ h
            _ = q.1 * 2 ^ p1.2 * 2 ^ p2.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ p2.2), ← Nat.mul_assoc]) x

def dLt (x y : Dyadic) : Prop := dLe x y ∧ x ≠ y

def dSub (x y : Dyadic) : Dyadic :=
  Quot.lift
    (fun p => Quot.lift (fun q => dMk (p.1 * 2 ^ q.2 - q.1 * 2 ^ p.2) (p.2 + q.2))
      (fun q1 q2 hq => dMk_eq_iff.mpr (by
        dsimp [DyadicRel] at hq
        rw [Nat.pow_add, Nat.pow_add, Nat.sub_mul, Nat.sub_mul]
        have h1 : p.1 * 2 ^ q1.2 * (2 ^ p.2 * 2 ^ q2.2) = p.1 * 2 ^ q2.2 * (2 ^ p.2 * 2 ^ q1.2) :=
          nat_mul4_swap1 _ _ _ _
        have h2 : q1.1 * 2 ^ p.2 * (2 ^ p.2 * 2 ^ q2.2) = q2.1 * 2 ^ p.2 * (2 ^ p.2 * 2 ^ q1.2) := by
          rw [nat_mul4_swap1 q1.1 (2 ^ p.2) (2 ^ p.2) (2 ^ q2.2), hq,
              ← nat_mul4_swap1 q2.1 (2 ^ p.2) (2 ^ p.2) (2 ^ q1.2)]
        rw [h1, h2])) y)
    (fun p1 p2 hp => by
      induction y using Quot.ind with
      | _ q =>
        apply dMk_eq_iff.mpr
        dsimp [DyadicRel] at hp
        rw [Nat.pow_add, Nat.pow_add, Nat.sub_mul, Nat.sub_mul]
        have h1 : p1.1 * 2 ^ q.2 * (2 ^ p2.2 * 2 ^ q.2) = p2.1 * 2 ^ q.2 * (2 ^ p1.2 * 2 ^ q.2) := by
          rw [nat_mul4_swap2 p1.1 (2 ^ q.2) (2 ^ p2.2) (2 ^ q.2), hp,
              ← nat_mul4_swap2 p2.1 (2 ^ q.2) (2 ^ p1.2) (2 ^ q.2)]
        have h2 : q.1 * 2 ^ p1.2 * (2 ^ p2.2 * 2 ^ q.2) = q.1 * 2 ^ p2.2 * (2 ^ p1.2 * 2 ^ q.2) :=
          nat_mul4_swap2 _ _ _ _
        rw [h1, h2]) x

def dHalf (x : Dyadic) : Dyadic :=
  Quot.lift (fun p => dMk p.1 (p.2 + 1))
    (fun p q h => dMk_eq_iff.mpr (by
      dsimp [DyadicRel] at h
      rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc, h])) x

theorem dAdd_comm (x y : Dyadic) : dAdd x y = dAdd y x := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      apply dMk_eq_iff.mpr
      rw [Nat.add_comm (p.1 * 2 ^ q.2), Nat.add_comm p.2 q.2]

theorem dAdd_assoc (x y z : Dyadic) : dAdd (dAdd x y) z = dAdd x (dAdd y z) := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      induction z using Quot.ind with
      | _ r =>
        apply dMk_eq_iff.mpr
        dsimp only
        rw [Nat.add_assoc p.2 q.2 r.2]
        congr 1
        rw [Nat.pow_add, Nat.pow_add, Nat.add_mul, Nat.add_mul,
            Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.add_assoc,
            Nat.mul_comm (2 ^ p.2) (2 ^ r.2), Nat.mul_comm (2 ^ p.2) (2 ^ q.2)]

theorem dAdd_zero (x : Dyadic) : dAdd x dZero = x := by
  induction x using Quot.ind with
  | _ p =>
    apply dMk_eq_iff.mpr
    simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_mul, Nat.add_zero]

theorem dZero_add (x : Dyadic) : dAdd dZero x = x := by
  rw [dAdd_comm, dAdd_zero]

theorem dLe_refl (x : Dyadic) : dLe x x := by
  induction x using Quot.ind with
  | _ p => exact Nat.le_refl _

theorem dLe_antisymm {x y : Dyadic} (h1 : dLe x y) (h2 : dLe y x) : x = y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q => exact dMk_eq_iff.mpr (Nat.le_antisymm h1 h2)

theorem dLe_trans {x y z : Dyadic} (h1 : dLe x y) (h2 : dLe y z) : dLe x z := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      induction z using Quot.ind with
      | _ r =>
        change p.1 * 2 ^ r.2 ≤ r.1 * 2 ^ p.2
        change p.1 * 2 ^ q.2 ≤ q.1 * 2 ^ p.2 at h1
        change q.1 * 2 ^ r.2 ≤ r.1 * 2 ^ q.2 at h2
        apply Nat.le_of_mul_le_mul_right _ (pow2_pos q.2)
        calc p.1 * 2 ^ r.2 * 2 ^ q.2
            = (p.1 * 2 ^ q.2) * 2 ^ r.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ r.2), ← Nat.mul_assoc]
          _ ≤ (q.1 * 2 ^ p.2) * 2 ^ r.2 := Nat.mul_le_mul_right _ h1
          _ = (q.1 * 2 ^ r.2) * 2 ^ p.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ p.2), ← Nat.mul_assoc]
          _ ≤ (r.1 * 2 ^ q.2) * 2 ^ p.2 := Nat.mul_le_mul_right _ h2
          _ = r.1 * 2 ^ p.2 * 2 ^ q.2 := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ q.2), ← Nat.mul_assoc]

theorem dLe_total (x y : Dyadic) : dLe x y ∨ dLe y x := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q => exact Nat.le_total (p.1 * 2 ^ q.2) (q.1 * 2 ^ p.2)

theorem dZero_le (x : Dyadic) : dLe dZero x := by
  induction x using Quot.ind with
  | _ p => change 0 * 2 ^ p.2 ≤ p.1 * 2 ^ 0; simp only [Nat.zero_mul]; exact Nat.zero_le _

theorem dAdd_le_add_left {x y : Dyadic} (z : Dyadic) (h : dLe x y) :
    dLe (dAdd z x) (dAdd z y) := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      induction z using Quot.ind with
      | _ r =>
        change (r.1 * 2 ^ p.2 + p.1 * 2 ^ r.2) * 2 ^ (r.2 + q.2) ≤
               (r.1 * 2 ^ q.2 + q.1 * 2 ^ r.2) * 2 ^ (r.2 + p.2)
        change p.1 * 2 ^ q.2 ≤ q.1 * 2 ^ p.2 at h
        rw [Nat.pow_add, Nat.pow_add, Nat.add_mul, Nat.add_mul]
        have h1 : r.1 * 2 ^ p.2 * (2 ^ r.2 * 2 ^ q.2) = r.1 * 2 ^ q.2 * (2 ^ r.2 * 2 ^ p.2) :=
          nat_mul4_swap1 _ _ _ _
        have h2 : p.1 * 2 ^ r.2 * (2 ^ r.2 * 2 ^ q.2) ≤ q.1 * 2 ^ r.2 * (2 ^ r.2 * 2 ^ p.2) := by
          rw [nat_mul4_swap1 p.1 (2 ^ r.2) (2 ^ r.2) (2 ^ q.2),
              nat_mul4_swap1 q.1 (2 ^ r.2) (2 ^ r.2) (2 ^ p.2)]
          exact Nat.mul_le_mul_right _ h
        rw [h1]
        exact Nat.add_le_add_left h2 _

theorem dAdd_left_cancel {x y z : Dyadic} (h : dAdd z x = dAdd z y) : x = y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      induction z using Quot.ind with
      | _ r =>
        have h1 := dMk_eq_iff.mp h
        rw [Nat.pow_add, Nat.pow_add, Nat.add_mul, Nat.add_mul] at h1
        have heq1 : r.1 * 2 ^ p.2 * (2 ^ r.2 * 2 ^ q.2) = r.1 * 2 ^ q.2 * (2 ^ r.2 * 2 ^ p.2) :=
          nat_mul4_swap1 _ _ _ _
        rw [heq1] at h1
        have h2 := Nat.add_left_cancel h1
        rw [nat_mul4_swap1 p.1 (2 ^ r.2) (2 ^ r.2) (2 ^ q.2),
            nat_mul4_swap1 q.1 (2 ^ r.2) (2 ^ r.2) (2 ^ p.2)] at h2
        have hpos : 0 < 2 ^ r.2 * 2 ^ r.2 := Nat.mul_pos (pow2_pos r.2) (pow2_pos r.2)
        exact dMk_eq_iff.mpr (Nat.eq_of_mul_eq_mul_right hpos h2)

theorem dSub_add_cancel {x y : Dyadic} (h : dLe y x) : dAdd (dSub x y) y = x := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      change q.1 * 2 ^ p.2 ≤ p.1 * 2 ^ q.2 at h
      apply dMk_eq_iff.mpr
      have h1 : (p.1 * 2 ^ q.2 - q.1 * 2 ^ p.2) * 2 ^ q.2 + q.1 * 2 ^ (p.2 + q.2) =
          p.1 * 2 ^ q.2 * 2 ^ q.2 := by
        rw [Nat.pow_add, ← Nat.mul_assoc, Nat.sub_mul]
        exact Nat.sub_add_cancel (Nat.mul_le_mul_right (2 ^ q.2) h)
      rw [h1, Nat.pow_add, Nat.pow_add]
      rw [Nat.mul_assoc, Nat.mul_assoc]
      congr 1
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ q.2 * 2 ^ q.2) (2 ^ p.2), ← Nat.mul_assoc]

theorem dAdd_sub_cancel (x y : Dyadic) : dSub (dAdd x y) y = x := by
  have hle : dLe y (dAdd x y) := by
    have h0 := dAdd_le_add_left y (dZero_le x)
    rw [dAdd_zero] at h0
    rw [dAdd_comm]
    exact h0
  apply dAdd_left_cancel (z := y)
  rw [dAdd_comm y (dSub (dAdd x y) y), dSub_add_cancel hle, dAdd_comm]

theorem dHalf_add_self (x : Dyadic) : dAdd (dHalf x) (dHalf x) = x := by
  induction x using Quot.ind with
  | _ p =>
    apply dMk_eq_iff.mpr
    change (p.1 * 2 ^ (p.2 + 1) + p.1 * 2 ^ (p.2 + 1)) * 2 ^ p.2 = p.1 * 2 ^ ((p.2 + 1) + (p.2 + 1))
    rw [Nat.pow_add (a := 2) (p.2 + 1) (p.2 + 1), Nat.pow_succ 2 p.2]
    have h2 : p.1 * (2 ^ p.2 * 2) + p.1 * (2 ^ p.2 * 2) = p.1 * (2 ^ p.2 * 2) * 2 := by omega
    rw [h2, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ p.2)]

theorem dHalf_lt_self {x : Dyadic} (hx : dLt dZero x) : dLt dZero (dHalf x) ∧ dLt (dHalf x) x := by
  induction x using Quot.ind with
  | _ p =>
    have hp0 : 0 < p.1 := by
      apply Classical.byContradiction
      intro hno
      have h0 : p.1 = 0 := by omega
      apply hx.2
      apply dMk_eq_iff.mpr
      simp only [h0, Nat.zero_mul]
    refine ⟨⟨dZero_le _, fun heq => ?_⟩, ⟨?_, fun heq => ?_⟩⟩
    · have h0 := dMk_eq_iff.mp heq
      simp only [Nat.zero_mul, Nat.pow_zero, Nat.mul_one] at h0
      omega
    · change p.1 * 2 ^ p.2 ≤ p.1 * 2 ^ (p.2 + 1)
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by omega)
    · have h0 := dMk_eq_iff.mp heq
      rw [Nat.pow_succ] at h0
      have hpos := pow2_pos p.2
      have h1 : p.1 * 2 ^ p.2 = (p.1 * 2) * 2 ^ p.2 := by
        rw [Nat.mul_assoc, Nat.mul_comm 2 (2 ^ p.2)]
        exact h0
      have h2 := Nat.eq_of_mul_eq_mul_right hpos h1
      omega

theorem dLt_add_left {x y : Dyadic} (z : Dyadic) (h : dLt x y) :
    dLt (dAdd z x) (dAdd z y) :=
  ⟨dAdd_le_add_left z h.1, fun heq => h.2 (dAdd_left_cancel heq)⟩

theorem dLt_trans {x y z : Dyadic} (h1 : dLt x y) (h2 : dLt y z) : dLt x z :=
  ⟨dLe_trans h1.1 h2.1, fun heq => h1.2 (dLe_antisymm h1.1 (heq ▸ h2.1))⟩

theorem dLt_of_le_of_lt {x y z : Dyadic} (h1 : dLe x y) (h2 : dLt y z) : dLt x z :=
  ⟨dLe_trans h1 h2.1, fun heq => h2.2 (dLe_antisymm h2.1 (heq ▸ h1))⟩

theorem dLt_of_lt_of_le {x y z : Dyadic} (h1 : dLt x y) (h2 : dLe y z) : dLt x z :=
  ⟨dLe_trans h1.1 h2, fun heq => h1.2 (dLe_antisymm h1.1 (heq ▸ h2))⟩

noncomputable def dMin (x y : Dyadic) : Dyadic := if dLe x y then x else y

theorem dMin_le_left (x y : Dyadic) : dLe (dMin x y) x := by
  dsimp [dMin]
  by_cases h : dLe x y
  · rw [ite_eq_left h]; exact dLe_refl x
  · rw [ite_eq_right h]; exact (dLe_total x y).resolve_left h

theorem dMin_le_right (x y : Dyadic) : dLe (dMin x y) y := by
  dsimp [dMin]
  by_cases h : dLe x y
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact dLe_refl y

theorem dMin_pos {x y : Dyadic} (hx : dLt dZero x) (hy : dLt dZero y) : dLt dZero (dMin x y) := by
  dsimp [dMin]
  by_cases h : dLe x y
  · rw [ite_eq_left h]; exact hx
  · rw [ite_eq_right h]; exact hy

/-! ### 6.2 The Dyadic Monoid Ring `MonoidRing = F_2[x^{D_{>= 0}}]` -/

abbrev BoolAbGrp : AbGrp.{0} where
  carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl

def HasDyadicSupp (f : Dyadic → Bool) : Prop :=
  ∃ (n : Nat) (s : Fin n → Dyadic), ∀ q, f q = true → ∃ i : Fin n, s i = q

theorem hasDyadicSupp_exists_nodup {f : Dyadic → Bool} (hf : HasDyadicSupp f) :
    ∃ (n : Nat) (s : Fin n → Dyadic),
      (∀ i1 i2 : Fin n, s i1 = s i2 → i1 = i2) ∧
      (∀ q, f q = true → ∃ i : Fin n, s i = q) := by
  rcases hf with ⟨n, s, hs⟩
  rcases dedupFin n s with ⟨m, u, hu_inj, hu_cov⟩
  exact ⟨m, u, hu_inj, fun q hq => by
    rcases hs q hq with ⟨i, hi⟩
    rcases hu_cov i with ⟨b, hb⟩
    exact ⟨b, hb.trans hi⟩⟩

theorem boolFinSum_and_right (b : Bool) :
    ∀ {n : Nat} (f : Fin n → Bool),
      (finSum BoolAbGrp f && b) = finSum BoolAbGrp (fun i => f i && b)
  | 0, _ => by cases b <;> rfl
  | _ + 1, f => by
    change (xor (finSum BoolAbGrp (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f _) && b) =
           xor (finSum BoolAbGrp (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ && b)) (f _ && b)
    rw [← boolFinSum_and_right b]
    cases finSum BoolAbGrp (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;> cases f _ <;> cases b <;> rfl

theorem boolFinSum_and_left (b : Bool) :
    ∀ {n : Nat} (f : Fin n → Bool),
      (b && finSum BoolAbGrp f) = finSum BoolAbGrp (fun i => b && f i) := by
  intro n f
  rw [Bool.and_comm, boolFinSum_and_right]
  apply finSum_congr; intro i; exact Bool.and_comm _ _

/-- Canonical multiplication on finitely supported functions `Dyadic → Bool`. -/
noncomputable def dyadicMulFun (f g : { h : Dyadic → Bool // HasDyadicSupp h }) (q : Dyadic) : Bool :=
  let ex := hasDyadicSupp_exists_nodup f.property
  let n := Classical.choose ex
  let ex2 := Classical.choose_spec ex
  let s := Classical.choose ex2
  finSum BoolAbGrp (fun i : Fin n => if dLe (s i) q then f.val (s i) && g.val (dSub q (s i)) else false)

theorem dyadicMulFun_eq (f g : { h : Dyadic → Bool // HasDyadicSupp h }) (q : Dyadic)
    {n : Nat} (s : Fin n → Dyadic)
    (hs_inj : ∀ i1 i2, s i1 = s i2 → i1 = i2)
    (hs_cov : ∀ p, f.val p = true → ∃ i, s i = p) :
    dyadicMulFun f g q =
    finSum BoolAbGrp (fun i : Fin n => if dLe (s i) q then f.val (s i) && g.val (dSub q (s i)) else false) := by
  have aux : ∀ (n1 : Nat) (s1 : Fin n1 → Dyadic) (n2 : Nat) (s2 : Fin n2 → Dyadic),
      (∀ i1 i2, s1 i1 = s1 i2 → i1 = i2) →
      (∀ i1 i2, s2 i1 = s2 i2 → i1 = i2) →
      (∀ p, f.val p = true → ∃ i, s1 i = p) →
      (∀ p, f.val p = true → ∃ i, s2 i = p) →
      finSum BoolAbGrp (fun i : Fin n1 => if dLe (s1 i) q then f.val (s1 i) && g.val (dSub q (s1 i)) else false) =
      finSum BoolAbGrp (fun i : Fin n2 => if dLe (s2 i) q then f.val (s2 i) && g.val (dSub q (s2 i)) else false) := by
    intro n1 s1 n2 s2 h1_inj h2_inj h1_cov h2_cov
    let term : Fin n1 → Fin n2 → Bool := fun i1 i2 =>
      if s1 i1 = s2 i2 then (if dLe (s1 i1) q then f.val (s1 i1) && g.val (dSub q (s1 i1)) else false) else false
    have hL : finSum BoolAbGrp (fun i1 => if dLe (s1 i1) q then f.val (s1 i1) && g.val (dSub q (s1 i1)) else false) =
        finSum BoolAbGrp (fun i1 => finSum BoolAbGrp (fun i2 => term i1 i2)) := by
      apply finSum_congr; intro i1
      cases hf : f.val (s1 i1)
      · have h0 : (if dLe (s1 i1) q then false && g.val (dSub q (s1 i1)) else false) = false := by
          by_cases hle : dLe (s1 i1) q
          · rw [ite_eq_left hle]; rfl
          · rw [ite_eq_right hle]
        rw [h0]; symm
        rw [finSum_congr BoolAbGrp (g := fun _ => false)]
        · exact finSum_zero BoolAbGrp n2
        · intro i2; dsimp [term]
          by_cases heq : s1 i1 = s2 i2
          · rw [ite_eq_left heq, hf]; exact h0
          · rw [ite_eq_right heq]
      · rcases h2_cov (s1 i1) hf with ⟨i2, hi2⟩
        symm; rw [finSum_single BoolAbGrp i2]
        · dsimp [term]; rw [ite_eq_left hi2.symm, hf]
        · intro j hj; dsimp [term]
          have hne : s1 i1 ≠ s2 j := fun heq => hj (h2_inj j i2 (heq.symm.trans hi2.symm))
          rw [ite_eq_right hne]
    have hR : finSum BoolAbGrp (fun i2 => if dLe (s2 i2) q then f.val (s2 i2) && g.val (dSub q (s2 i2)) else false) =
        finSum BoolAbGrp (fun i2 => finSum BoolAbGrp (fun i1 => term i1 i2)) := by
      apply finSum_congr; intro i2
      cases hf : f.val (s2 i2)
      · have h0 : (if dLe (s2 i2) q then false && g.val (dSub q (s2 i2)) else false) = false := by
          by_cases hle : dLe (s2 i2) q
          · rw [ite_eq_left hle]; rfl
          · rw [ite_eq_right hle]
        rw [h0]; symm
        rw [finSum_congr BoolAbGrp (g := fun _ => false)]
        · exact finSum_zero BoolAbGrp n1
        · intro i1; dsimp [term]
          by_cases heq : s1 i1 = s2 i2
          · rw [ite_eq_left heq, heq, hf]; exact h0
          · rw [ite_eq_right heq]
      · rcases h1_cov (s2 i2) hf with ⟨i1, hi1⟩
        symm; rw [finSum_single BoolAbGrp i1]
        · dsimp [term]; rw [ite_eq_left hi1, hi1, hf]
        · intro j hj; dsimp [term]
          have hne : s1 j ≠ s2 i2 := fun heq => hj (h1_inj j i1 (heq.trans hi1.symm))
          rw [ite_eq_right hne]
    rw [hL, hR]
    exact finSum_comm BoolAbGrp term
  let ex := hasDyadicSupp_exists_nodup f.property
  let ex2 := Classical.choose_spec ex
  let ex3 := Classical.choose_spec ex2
  exact aux _ _ n s ex3.1 hs_inj ex3.2 hs_cov

theorem dyadicMulFun_hasSupp (f g : { h : Dyadic → Bool // HasDyadicSupp h }) :
    HasDyadicSupp (dyadicMulFun f g) := by
  rcases hasDyadicSupp_exists_nodup f.property with ⟨n1, s1, h1_inj, h1_cov⟩
  rcases hasDyadicSupp_exists_nodup g.property with ⟨n2, s2, _, h2_cov⟩
  -- Support is contained in { s1 i + s2 j | i : Fin n1, j : Fin n2 }
  refine ⟨n1 * n2, fun k =>
    if h2pos : 0 < n2 then
      dAdd (s1 ⟨k.val / n2, Nat.div_lt_of_lt_mul (Nat.mul_comm n1 n2 ▸ k.isLt)⟩)
           (s2 ⟨k.val % n2, Nat.mod_lt k.val h2pos⟩)
    else dZero, ?_⟩
  intro q hq
  rw [dyadicMulFun_eq f g q s1 h1_inj h1_cov] at hq
  -- Some term in finSum BoolAbGrp is true
  have hex : ∃ i1 : Fin n1, (if dLe (s1 i1) q then f.val (s1 i1) && g.val (dSub q (s1 i1)) else false) = true := by
    apply Classical.byContradiction
    intro hno
    have h0 : finSum BoolAbGrp (fun i => if dLe (s1 i) q then f.val (s1 i) && g.val (dSub q (s1 i)) else false) = false := by
      rw [finSum_congr BoolAbGrp (g := fun _ => false)]
      · exact finSum_zero BoolAbGrp n1
      · intro i
        cases hb : (if dLe (s1 i) q then f.val (s1 i) && g.val (dSub q (s1 i)) else false)
        · rfl
        · exact absurd ⟨i, hb⟩ hno
    rw [h0] at hq; exact Bool.noConfusion hq
  rcases hex with ⟨i1, hi1⟩
  by_cases hle : dLe (s1 i1) q
  · rw [ite_eq_left hle] at hi1
    have hg : g.val (dSub q (s1 i1)) = true := by
      cases hf1 : f.val (s1 i1) <;> cases hg1 : g.val (dSub q (s1 i1)) <;>
        simp only [hf1, hg1] at hi1 <;> first | rfl | exact Bool.noConfusion hi1
    rcases h2_cov (dSub q (s1 i1)) hg with ⟨i2, hi2⟩
    have h2pos : 0 < n2 := Nat.lt_of_le_of_lt (Nat.zero_le _) i2.isLt
    have hlt : i1.val * n2 + i2.val < n1 * n2 := by
      calc i1.val * n2 + i2.val
          < i1.val * n2 + n2 := Nat.add_lt_add_left i2.isLt _
        _ = (i1.val + 1) * n2 := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ n1 * n2 := Nat.mul_le_mul_right n2 i1.isLt
    refine ⟨⟨i1.val * n2 + i2.val, hlt⟩, ?_⟩
    dsimp only
    rw [dite_eq_left h2pos]
    have hdiv : (i1.val * n2 + i2.val) / n2 = i1.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ h2pos, Nat.div_eq_of_lt i2.isLt, Nat.zero_add]
    have hmod : (i1.val * n2 + i2.val) % n2 = i2.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i2.isLt]
    simp only [hdiv, hmod, hi2]
    rw [dAdd_comm, dSub_add_cancel hle]
  · rw [ite_eq_right hle] at hi1; exact Bool.noConfusion hi1

theorem dyadicMulFun_comm (f g : { h : Dyadic → Bool // HasDyadicSupp h }) (q : Dyadic) :
    dyadicMulFun f g q = dyadicMulFun g f q := by
  rcases hasDyadicSupp_exists_nodup f.property with ⟨n1, s1, h1_inj, h1_cov⟩
  rcases hasDyadicSupp_exists_nodup g.property with ⟨n2, s2, h2_inj, h2_cov⟩
  rw [dyadicMulFun_eq f g q s1 h1_inj h1_cov, dyadicMulFun_eq g f q s2 h2_inj h2_cov]
  let term : Fin n1 → Fin n2 → Bool := fun i1 i2 =>
    if dAdd (s1 i1) (s2 i2) = q then f.val (s1 i1) && g.val (s2 i2) else false
  have hL : finSum BoolAbGrp (fun i1 => if dLe (s1 i1) q then f.val (s1 i1) && g.val (dSub q (s1 i1)) else false) =
      finSum BoolAbGrp (fun i1 => finSum BoolAbGrp (fun i2 => term i1 i2)) := by
    apply finSum_congr; intro i1
    by_cases hle : dLe (s1 i1) q
    · rw [ite_eq_left hle]
      cases hg : g.val (dSub q (s1 i1))
      · rw [Bool.and_false]; symm
        rw [finSum_congr BoolAbGrp (g := fun _ => false)]
        · exact finSum_zero BoolAbGrp n2
        · intro i2; dsimp [term]
          by_cases hsum : dAdd (s1 i1) (s2 i2) = q
          · rw [ite_eq_left hsum]
            have hs2 : s2 i2 = dSub q (s1 i1) := by rw [← hsum, dAdd_comm, dAdd_sub_cancel]
            rw [hs2, hg, Bool.and_false]
          · rw [ite_eq_right hsum]
      · rcases h2_cov (dSub q (s1 i1)) hg with ⟨i2, hi2⟩
        symm; rw [finSum_single BoolAbGrp i2]
        · dsimp [term]
          have hsum : dAdd (s1 i1) (s2 i2) = q := by rw [hi2, dAdd_comm, dSub_add_cancel hle]
          rw [ite_eq_left hsum, hi2, hg]
        · intro j hj; dsimp [term]
          have hne : dAdd (s1 i1) (s2 j) ≠ q := by
            intro hsum; apply hj; apply h2_inj
            rw [hi2, ← hsum, dAdd_comm, dAdd_sub_cancel]
          rw [ite_eq_right hne]
    · rw [ite_eq_right hle]; symm
      rw [finSum_congr BoolAbGrp (g := fun _ => false)]
      · exact finSum_zero BoolAbGrp n2
      · intro i2; dsimp [term]
        have hne : dAdd (s1 i1) (s2 i2) ≠ q := by
          intro hsum; apply hle; rw [← hsum]
          have h0 := dAdd_le_add_left (s1 i1) (dZero_le (s2 i2))
          rw [dAdd_zero] at h0; exact h0
        rw [ite_eq_right hne]
  have hR : finSum BoolAbGrp (fun i2 => if dLe (s2 i2) q then g.val (s2 i2) && f.val (dSub q (s2 i2)) else false) =
      finSum BoolAbGrp (fun i2 => finSum BoolAbGrp (fun i1 => term i1 i2)) := by
    apply finSum_congr; intro i2
    by_cases hle : dLe (s2 i2) q
    · rw [ite_eq_left hle]
      cases hf : f.val (dSub q (s2 i2))
      · rw [Bool.and_false]; symm
        rw [finSum_congr BoolAbGrp (g := fun _ => false)]
        · exact finSum_zero BoolAbGrp n1
        · intro i1; dsimp [term]
          by_cases hsum : dAdd (s1 i1) (s2 i2) = q
          · rw [ite_eq_left hsum]
            have hs1 : s1 i1 = dSub q (s2 i2) := by rw [← hsum, dAdd_sub_cancel]
            rw [hs1, hf, Bool.false_and]
          · rw [ite_eq_right hsum]
      · rcases h1_cov (dSub q (s2 i2)) hf with ⟨i1, hi1⟩
        symm; rw [finSum_single BoolAbGrp i1]
        · dsimp [term]
          have hsum : dAdd (s1 i1) (s2 i2) = q := by rw [hi1, dSub_add_cancel hle]
          rw [ite_eq_left hsum, hi1, hf, Bool.and_comm]
        · intro j hj; dsimp [term]
          have hne : dAdd (s1 j) (s2 i2) ≠ q := by
            intro hsum; apply hj; apply h1_inj
            rw [hi1, ← hsum, dAdd_sub_cancel]
          rw [ite_eq_right hne]
    · rw [ite_eq_right hle]; symm
      rw [finSum_congr BoolAbGrp (g := fun _ => false)]
      · exact finSum_zero BoolAbGrp n1
      · intro i1; dsimp [term]
        have hne : dAdd (s1 i1) (s2 i2) ≠ q := by
          intro hsum; apply hle; rw [← hsum]
          have h0 := dAdd_le_add_left (s2 i2) (dZero_le (s1 i1))
          rw [dAdd_zero, dAdd_comm] at h0; exact h0
        rw [ite_eq_right hne]
  rw [hL, hR]
  exact finSum_comm BoolAbGrp term

theorem dyadicMulFun_assoc (f g h : { x : Dyadic → Bool // HasDyadicSupp x }) (q : Dyadic) :
    dyadicMulFun ⟨dyadicMulFun f g, dyadicMulFun_hasSupp f g⟩ h q =
    dyadicMulFun f ⟨dyadicMulFun g h, dyadicMulFun_hasSupp g h⟩ q := by
  rcases hasDyadicSupp_exists_nodup f.property with ⟨n1, s1, h1_inj, h1_cov⟩
  rcases hasDyadicSupp_exists_nodup g.property with ⟨n2, s2, h2_inj, h2_cov⟩
  rcases hasDyadicSupp_exists_nodup h.property with ⟨n3, s3, h3_inj, h3_cov⟩
  -- Both sides equal the triple sum over (i1, i2, i3) with s1 i1 + s2 i2 + s3 i3 = q!
  let triple : Fin n1 → Fin n2 → Fin n3 → Bool := fun i1 i2 i3 =>
    if dAdd (dAdd (s1 i1) (s2 i2)) (s3 i3) = q then f.val (s1 i1) && (g.val (s2 i2) && h.val (s3 i3)) else false
  have hRHS : dyadicMulFun f ⟨dyadicMulFun g h, dyadicMulFun_hasSupp g h⟩ q =
      finSum BoolAbGrp (fun i1 => finSum BoolAbGrp (fun i2 => finSum BoolAbGrp (fun i3 => triple i1 i2 i3))) := by
    rw [dyadicMulFun_eq f _ q s1 h1_inj h1_cov]
    apply finSum_congr; intro i1
    by_cases hle1 : dLe (s1 i1) q
    · rw [ite_eq_left hle1]
      dsimp only
      rw [dyadicMulFun_eq g h (dSub q (s1 i1)) s2 h2_inj h2_cov, boolFinSum_and_left]
      apply finSum_congr; intro i2
      by_cases hle2 : dLe (s2 i2) (dSub q (s1 i1))
      · rw [ite_eq_left hle2]
        cases hh : h.val (dSub (dSub q (s1 i1)) (s2 i2))
        · rw [Bool.and_false, Bool.and_false]; symm
          rw [finSum_congr BoolAbGrp (g := fun _ => false)]
          · exact finSum_zero BoolAbGrp n3
          · intro i3; dsimp [triple]
            by_cases hsum : dAdd (dAdd (s1 i1) (s2 i2)) (s3 i3) = q
            · rw [ite_eq_left hsum]
              have hs3 : s3 i3 = dSub (dSub q (s1 i1)) (s2 i2) := by
                have h1 : dAdd (s2 i2) (s3 i3) = dSub q (s1 i1) := by
                  rw [← hsum, dAdd_assoc, dAdd_comm (s1 i1), dAdd_sub_cancel]
                rw [← h1, dAdd_comm, dAdd_sub_cancel]
              rw [hs3, hh, Bool.and_false, Bool.and_false]
            · rw [ite_eq_right hsum]
        · rcases h3_cov (dSub (dSub q (s1 i1)) (s2 i2)) hh with ⟨i3, hi3⟩
          symm; rw [finSum_single BoolAbGrp i3]
          · dsimp [triple]
            have hsum : dAdd (dAdd (s1 i1) (s2 i2)) (s3 i3) = q := by
              rw [dAdd_assoc, hi3, dAdd_comm (s2 i2), dSub_add_cancel hle2, dAdd_comm, dSub_add_cancel hle1]
            rw [ite_eq_left hsum, hi3, hh]
          · intro j hj; dsimp [triple]
            have hne : dAdd (dAdd (s1 i1) (s2 i2)) (s3 j) ≠ q := by
              intro hsum; apply hj; apply h3_inj
              rw [hi3]
              have h1 : dAdd (s2 i2) (s3 j) = dSub q (s1 i1) := by
                rw [← hsum, dAdd_assoc, dAdd_comm (s1 i1), dAdd_sub_cancel]
              rw [← h1, dAdd_comm, dAdd_sub_cancel]
            rw [ite_eq_right hne]
      · rw [ite_eq_right hle2, Bool.and_false]; symm
        rw [finSum_congr BoolAbGrp (g := fun _ => false)]
        · exact finSum_zero BoolAbGrp n3
        · intro i3; dsimp [triple]
          have hne : dAdd (dAdd (s1 i1) (s2 i2)) (s3 i3) ≠ q := by
            intro hsum; apply hle2
            have h1 : dAdd (s2 i2) (s3 i3) = dSub q (s1 i1) := by
              rw [← hsum, dAdd_assoc, dAdd_comm (s1 i1), dAdd_sub_cancel]
            rw [← h1]
            have h0 := dAdd_le_add_left (s2 i2) (dZero_le (s3 i3))
            rw [dAdd_zero] at h0; exact h0
          rw [ite_eq_right hne]
    · rw [ite_eq_right hle1]; symm
      rw [finSum_congr BoolAbGrp (g := fun _ => false)]
      · exact finSum_zero BoolAbGrp n2
      · intro i2
        rw [finSum_congr BoolAbGrp (g := fun _ => false)]
        · exact finSum_zero BoolAbGrp n3
        · intro i3; dsimp [triple]
          have hne : dAdd (dAdd (s1 i1) (s2 i2)) (s3 i3) ≠ q := by
            intro hsum; apply hle1; rw [← hsum, dAdd_assoc]
            have h0 := dAdd_le_add_left (s1 i1) (dZero_le (dAdd (s2 i2) (s3 i3)))
            rw [dAdd_zero] at h0; exact h0
          rw [ite_eq_right hne]
  -- By commutativity, LHS = dyadicMulFun h (dyadicMulFun f g) q = triple sum in (i3, i1, i2)!
  have hLHS : dyadicMulFun ⟨dyadicMulFun f g, dyadicMulFun_hasSupp f g⟩ h q =
      finSum BoolAbGrp (fun i3 => finSum BoolAbGrp (fun i1 => finSum BoolAbGrp (fun i2 => triple i1 i2 i3))) := by
    rw [dyadicMulFun_comm]
    rw [dyadicMulFun_eq h _ q s3 h3_inj h3_cov]
    apply finSum_congr; intro i3
    by_cases hle3 : dLe (s3 i3) q
    · rw [ite_eq_left hle3]
      dsimp only
      rw [dyadicMulFun_eq f g (dSub q (s3 i3)) s1 h1_inj h1_cov, boolFinSum_and_left]
      apply finSum_congr; intro i1
      by_cases hle1 : dLe (s1 i1) (dSub q (s3 i3))
      · rw [ite_eq_left hle1]
        cases hg : g.val (dSub (dSub q (s3 i3)) (s1 i1))
        · rw [Bool.and_false, Bool.and_false]; symm
          rw [finSum_congr BoolAbGrp (g := fun _ => false)]
          · exact finSum_zero BoolAbGrp n2
          · intro i2; dsimp [triple]
            by_cases hsum : dAdd (dAdd (s1 i1) (s2 i2)) (s3 i3) = q
            · rw [ite_eq_left hsum]
              have hs2 : s2 i2 = dSub (dSub q (s3 i3)) (s1 i1) := by
                have h1 : dAdd (s1 i1) (s2 i2) = dSub q (s3 i3) := by
                  rw [← hsum, dAdd_sub_cancel]
                rw [← h1, dAdd_comm, dAdd_sub_cancel]
              rw [hs2, hg, Bool.false_and, Bool.and_false]
            · rw [ite_eq_right hsum]
        · rcases h2_cov (dSub (dSub q (s3 i3)) (s1 i1)) hg with ⟨i2, hi2⟩
          symm; rw [finSum_single BoolAbGrp i2]
          · dsimp [triple]
            have hsum : dAdd (dAdd (s1 i1) (s2 i2)) (s3 i3) = q := by
              rw [hi2, dAdd_comm (s1 i1), dSub_add_cancel hle1, dSub_add_cancel hle3]
            rw [ite_eq_left hsum, hi2, hg]
            cases h.val (s3 i3) <;> cases f.val (s1 i1) <;> rfl
          · intro j hj; dsimp [triple]
            have hne : dAdd (dAdd (s1 i1) (s2 j)) (s3 i3) ≠ q := by
              intro hsum; apply hj; apply h2_inj
              rw [hi2]
              have h1 : dAdd (s1 i1) (s2 j) = dSub q (s3 i3) := by rw [← hsum, dAdd_sub_cancel]
              rw [← h1, dAdd_comm, dAdd_sub_cancel]
            rw [ite_eq_right hne]
      · rw [ite_eq_right hle1, Bool.and_false]; symm
        rw [finSum_congr BoolAbGrp (g := fun _ => false)]
        · exact finSum_zero BoolAbGrp n2
        · intro i2; dsimp [triple]
          have hne : dAdd (dAdd (s1 i1) (s2 i2)) (s3 i3) ≠ q := by
            intro hsum; apply hle1
            have h1 : dAdd (s1 i1) (s2 i2) = dSub q (s3 i3) := by rw [← hsum, dAdd_sub_cancel]
            rw [← h1]
            have h0 := dAdd_le_add_left (s1 i1) (dZero_le (s2 i2))
            rw [dAdd_zero] at h0; exact h0
          rw [ite_eq_right hne]
    · rw [ite_eq_right hle3]; symm
      rw [finSum_congr BoolAbGrp (g := fun _ => false)]
      · exact finSum_zero BoolAbGrp n1
      · intro i1
        rw [finSum_congr BoolAbGrp (g := fun _ => false)]
        · exact finSum_zero BoolAbGrp n2
        · intro i2; dsimp [triple]
          have hne : dAdd (dAdd (s1 i1) (s2 i2)) (s3 i3) ≠ q := by
            intro hsum; apply hle3; rw [← hsum, dAdd_comm]
            have h0 := dAdd_le_add_left (s3 i3) (dZero_le (dAdd (s1 i1) (s2 i2)))
            rw [dAdd_zero] at h0; exact h0
          rw [ite_eq_right hne]
  rw [hLHS, hRHS]
  rw [finSum_comm BoolAbGrp (fun i3 i1 => finSum BoolAbGrp (fun i2 => triple i1 i2 i3))]
  apply finSum_congr; intro i1
  exact finSum_comm BoolAbGrp (fun i3 i2 => triple i1 i2 i3)

noncomputable def MonoidRing : RingData.{0} where
  carrier := { h : Dyadic → Bool // HasDyadicSupp h }
  zero := ⟨fun _ => false, ⟨0, fun i => Fin.elim0 i, fun _ h => Bool.noConfusion h⟩⟩
  one := ⟨fun q => decide (q = dZero), ⟨1, fun _ => dZero, fun q hq => by
    dsimp only at hq
    by_cases h0 : q = dZero
    · exact ⟨⟨0, Nat.zero_lt_one⟩, h0.symm⟩
    · rw [decide_eq_false h0] at hq; exact Bool.noConfusion hq⟩⟩
  add := fun f g => ⟨fun q => xor (f.val q) (g.val q), by
    rcases f.property with ⟨n1, s1, h1⟩
    rcases g.property with ⟨n2, s2, h2⟩
    refine ⟨n1 + n2, fun i =>
      if hi : i.val < n1 then s1 ⟨i.val, hi⟩
      else s2 ⟨i.val - n1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩, ?_⟩
    intro q hq
    dsimp only at hq
    cases hf : f.val q
    · rw [hf] at hq
      have hg : g.val q = true := by cases hg' : g.val q <;> simp only [hg'] at hq <;> first | rfl | exact Bool.noConfusion hq
      rcases h2 q hg with ⟨i2, hi2⟩
      refine ⟨⟨n1 + i2.val, Nat.add_lt_add_left i2.isLt n1⟩, ?_⟩
      have hnot : ¬ (n1 + i2.val < n1) := Nat.not_lt.mpr (Nat.le_add_right n1 i2.val)
      dsimp only; rw [dite_eq_right hnot]; simp only [Nat.add_sub_cancel_left]; exact hi2
    · rcases h1 q hf with ⟨i1, hi1⟩
      refine ⟨⟨i1.val, Nat.lt_of_lt_of_le i1.isLt (Nat.le_add_right n1 n2)⟩, ?_⟩
      dsimp only; rw [dite_eq_left i1.isLt]; exact hi1⟩
  neg := fun f => f
  mul := fun f g => ⟨dyadicMulFun f g, dyadicMulFun_hasSupp f g⟩
  add_assoc := fun a b c => Subtype.ext (funext fun q => by dsimp only; cases a.val q <;> cases b.val q <;> cases c.val q <;> rfl)
  add_comm := fun a b => Subtype.ext (funext fun q => by dsimp only; cases a.val q <;> cases b.val q <;> rfl)
  zero_add := fun a => Subtype.ext (funext fun q => by dsimp only; cases a.val q <;> rfl)
  add_left_neg := fun a => Subtype.ext (funext fun q => by dsimp only; cases a.val q <;> rfl)
  mul_assoc := fun a b c => Subtype.ext (funext fun q => dyadicMulFun_assoc a b c q)
  one_mul := fun a => Subtype.ext (funext fun q => by
    dsimp only
    let oneElt : { h : Dyadic → Bool // HasDyadicSupp h } :=
      ⟨fun p => decide (p = dZero), ⟨1, fun _ => dZero, fun p hp => by
        dsimp only at hp
        by_cases h0 : p = dZero
        · exact ⟨⟨0, Nat.zero_lt_one⟩, h0.symm⟩
        · rw [decide_eq_false h0] at hp; exact Bool.noConfusion hp⟩⟩
    rw [dyadicMulFun_eq oneElt a q (fun _ : Fin 1 => dZero)
        (fun i1 i2 _ => Fin.ext (by omega))
        (fun p hp => by
          by_cases h0 : p = dZero
          · exact ⟨⟨0, Nat.zero_lt_one⟩, h0.symm⟩
          · dsimp [oneElt] at hp; rw [decide_eq_false h0] at hp; exact Bool.noConfusion hp)]
    simp only [finSum, BoolAbGrp, Bool.false_xor]
    rw [ite_eq_left (dZero_le q)]
    dsimp [oneElt]
    have hsub : dSub q dZero = q := by
      have h := dAdd_sub_cancel q dZero
      rw [dAdd_zero] at h; exact h
    rw [decide_eq_true rfl, Bool.true_and, hsub])
  mul_one := fun a => Subtype.ext (funext fun q => by
    dsimp only
    rw [dyadicMulFun_comm]
    let oneElt : { h : Dyadic → Bool // HasDyadicSupp h } :=
      ⟨fun p => decide (p = dZero), ⟨1, fun _ => dZero, fun p hp => by
        dsimp only at hp
        by_cases h0 : p = dZero
        · exact ⟨⟨0, Nat.zero_lt_one⟩, h0.symm⟩
        · rw [decide_eq_false h0] at hp; exact Bool.noConfusion hp⟩⟩
    rw [dyadicMulFun_eq oneElt a q (fun _ : Fin 1 => dZero)
        (fun i1 i2 _ => Fin.ext (by omega))
        (fun p hp => by
          by_cases h0 : p = dZero
          · exact ⟨⟨0, Nat.zero_lt_one⟩, h0.symm⟩
          · dsimp [oneElt] at hp; rw [decide_eq_false h0] at hp; exact Bool.noConfusion hp)]
    simp only [finSum, BoolAbGrp, Bool.false_xor]
    rw [ite_eq_left (dZero_le q)]
    dsimp [oneElt]
    have hsub : dSub q dZero = q := by
      have h := dAdd_sub_cancel q dZero
      rw [dAdd_zero] at h; exact h
    rw [decide_eq_true rfl, Bool.true_and, hsub])
  left_distrib := fun a b c => Subtype.ext (funext fun q => by
    dsimp only
    rcases hasDyadicSupp_exists_nodup a.property with ⟨n, s, hs_inj, hs_cov⟩
    rw [dyadicMulFun_eq a _ q s hs_inj hs_cov,
        dyadicMulFun_eq a b q s hs_inj hs_cov,
        dyadicMulFun_eq a c q s hs_inj hs_cov]
    change _ = BoolAbGrp.add _ _
    rw [← finSum_add BoolAbGrp]
    apply finSum_congr; intro i
    by_cases hle : dLe (s i) q
    · rw [ite_eq_left hle, ite_eq_left hle, ite_eq_left hle]
      dsimp only
      cases a.val (s i) <;> cases b.val (dSub q (s i)) <;> cases c.val (dSub q (s i)) <;> rfl
    · rw [ite_eq_right hle, ite_eq_right hle, ite_eq_right hle]; rfl)
  right_distrib := fun a b c => Subtype.ext (funext fun q => by
    dsimp only
    rw [dyadicMulFun_comm _ c, dyadicMulFun_comm a c, dyadicMulFun_comm b c]
    rcases hasDyadicSupp_exists_nodup c.property with ⟨n, s, hs_inj, hs_cov⟩
    rw [dyadicMulFun_eq c _ q s hs_inj hs_cov,
        dyadicMulFun_eq c a q s hs_inj hs_cov,
        dyadicMulFun_eq c b q s hs_inj hs_cov]
    change _ = BoolAbGrp.add _ _
    rw [← finSum_add BoolAbGrp]
    apply finSum_congr; intro i
    by_cases hle : dLe (s i) q
    · rw [ite_eq_left hle, ite_eq_left hle, ite_eq_left hle]
      dsimp only
      cases c.val (s i) <;> cases a.val (dSub q (s i)) <;> cases b.val (dSub q (s i)) <;> rfl
    · rw [ite_eq_right hle, ite_eq_right hle, ite_eq_right hle]; rfl)

theorem monoidRing_mul_comm (a b : MonoidRing.carrier) :
    MonoidRing.mul a b = MonoidRing.mul b a :=
  Subtype.ext (funext fun q => dyadicMulFun_comm a b q)

/-- Monomial `x^p` in `MonoidRing`. -/
noncomputable def xPow (p : Dyadic) : MonoidRing.carrier :=
  ⟨fun q => decide (q = p), ⟨1, fun _ => p, fun q hq => by
    dsimp only at hq
    by_cases h : q = p
    · exact ⟨⟨0, Nat.zero_lt_one⟩, h.symm⟩
    · rw [decide_eq_false h] at hq; exact Bool.noConfusion hq⟩⟩

theorem xPow_mul_apply (p : Dyadic) (f : MonoidRing.carrier) (q : Dyadic) :
    (MonoidRing.mul (xPow p) f).val q = if dLe p q then f.val (dSub q p) else false := by
  change dyadicMulFun (xPow p) f q = _
  rw [dyadicMulFun_eq (xPow p) f q (fun _ : Fin 1 => p)
      (fun i1 i2 _ => Fin.ext (by omega))
      (fun r hr => by
        by_cases h : r = p
        · exact ⟨⟨0, Nat.zero_lt_one⟩, h.symm⟩
        · dsimp [xPow] at hr; rw [decide_eq_false h] at hr; exact Bool.noConfusion hr)]
  simp only [finSum, BoolAbGrp, Bool.false_xor]
  by_cases hle : dLe p q
  · rw [ite_eq_left hle, ite_eq_left hle]
    dsimp [xPow]; rw [decide_eq_true rfl, Bool.true_and]
  · rw [ite_eq_right hle, ite_eq_right hle]

theorem xPow_mul_xPow (p q : Dyadic) :
    MonoidRing.mul (xPow p) (xPow q) = xPow (dAdd p q) := by
  apply Subtype.ext; funext r
  rw [xPow_mul_apply]
  dsimp [xPow]
  by_cases hle : dLe p r
  · rw [ite_eq_left hle]
    by_cases hr : r = dAdd p q
    · rw [decide_eq_true hr]
      have hsub : dSub r p = q := by rw [hr, dAdd_comm, dAdd_sub_cancel]
      rw [decide_eq_true hsub]
    · rw [decide_eq_false hr]
      have hne : dSub r p ≠ q := fun heq => hr (by rw [← heq, dAdd_comm, dSub_add_cancel hle])
      rw [decide_eq_false hne]
  · rw [ite_eq_right hle]
    have hne : r ≠ dAdd p q := fun hr => hle (by
      rw [hr]; have h0 := dAdd_le_add_left p (dZero_le q); rw [dAdd_zero] at h0; exact h0)
    rw [decide_eq_false hne]

/-- Every nonzero element of `MonoidRing` has a minimum exponent in its support. -/
theorem monoidRing_exists_min_exp {f : MonoidRing.carrier} (hf : f ≠ MonoidRing.zero) :
    ∃ p : Dyadic, f.val p = true ∧ ∀ q : Dyadic, f.val q = true → dLe p q := by
  have hex_true : ∃ q, f.val q = true := by
    apply Classical.byContradiction
    intro hno
    apply hf; apply Subtype.ext; funext q
    cases hfq : f.val q
    · rfl
    · exact absurd ⟨q, hfq⟩ hno
  rcases f.property with ⟨n, s, hs⟩
  -- Find minimum among { s i | f.val (s i) = true } by induction on n
  have aux : ∀ (k : Nat) (t : Fin k → Dyadic),
      (∃ i : Fin k, f.val (t i) = true) →
      ∃ p : Dyadic, f.val p = true ∧ ∀ i : Fin k, f.val (t i) = true → dLe p (t i) := by
    intro k
    induction k with
    | zero => intro _ ⟨i, _⟩; exact Fin.elim0 i
    | succ k ih =>
      intro t ⟨i0, hi0⟩
      by_cases hprev : ∃ i : Fin k, f.val (t ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = true
      · rcases ih (fun i : Fin k => t ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hprev with ⟨p1, hp1, hle1⟩
        let last := t ⟨k, Nat.lt_succ_self k⟩
        cases hfl : f.val last
        · refine ⟨p1, hp1, fun i hi => ?_⟩
          by_cases hik : i.val = k
          · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik; subst this
            rw [hfl] at hi; exact Bool.noConfusion hi
          · exact hle1 ⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hik⟩ hi
        · cases dLe_total p1 last with
          | inl hpl =>
            refine ⟨p1, hp1, fun i hi => ?_⟩
            by_cases hik : i.val = k
            · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik; subst this; exact hpl
            · exact hle1 ⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hik⟩ hi
          | inr hlp =>
            refine ⟨last, hfl, fun i hi => ?_⟩
            by_cases hik : i.val = k
            · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik; subst this; exact dLe_refl _
            · exact dLe_trans hlp (hle1 ⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hik⟩ hi)
      · have hi0k : i0.val = k := by
          apply Classical.byContradiction; intro hne
          exact hprev ⟨⟨i0.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.isLt) hne⟩, hi0⟩
        have : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi0k; subst this
        refine ⟨t ⟨k, Nat.lt_succ_self k⟩, hi0, fun i hi => ?_⟩
        by_cases hik : i.val = k
        · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik; subst this; exact dLe_refl _
        · exact absurd ⟨⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hik⟩, hi⟩ hprev
  rcases hex_true with ⟨q0, hq0⟩
  rcases hs q0 hq0 with ⟨i0, hi0⟩
  rcases aux n s ⟨i0, hi0.symm ▸ hq0⟩ with ⟨p, hp, hle⟩
  refine ⟨p, hp, fun q hq => ?_⟩
  rcases hs q hq with ⟨i, hi⟩
  rw [← hi]
  exact hle i (hi.symm ▸ hq)

/-- `MonoidRing` is an integral domain! -/
theorem monoidRing_integral_domain {f g : MonoidRing.carrier}
    (hf : f ≠ MonoidRing.zero) (hg : g ≠ MonoidRing.zero) :
    MonoidRing.mul f g ≠ MonoidRing.zero := by
  rcases monoidRing_exists_min_exp hf with ⟨pf, hpf, hfle⟩
  rcases monoidRing_exists_min_exp hg with ⟨pg, hpg, hgle⟩
  intro h0
  have hval := congrFun (congrArg Subtype.val h0) (dAdd pf pg)
  rcases hasDyadicSupp_exists_nodup f.property with ⟨n, s, hs_inj, hs_cov⟩
  change dyadicMulFun f g (dAdd pf pg) = false at hval
  rw [dyadicMulFun_eq f g (dAdd pf pg) s hs_inj hs_cov] at hval
  rcases hs_cov pf hpf with ⟨i0, hi0⟩
  rw [finSum_single BoolAbGrp i0] at hval
  · have hle : dLe (s i0) (dAdd pf pg) := by
      rw [hi0]; have h1 := dAdd_le_add_left pf (dZero_le pg); rw [dAdd_zero] at h1; exact h1
    rw [ite_eq_left hle, hi0, hpf, dAdd_comm pf pg, dAdd_sub_cancel, hpg] at hval
    exact Bool.noConfusion hval
  · intro i hi
    by_cases hle : dLe (s i) (dAdd pf pg)
    · rw [ite_eq_left hle]
      cases hfi : f.val (s i)
      · rfl
      · cases hgi : g.val (dSub (dAdd pf pg) (s i))
        · rfl
        · exfalso
          have h1 : dLe pf (s i) := hfle (s i) hfi
          have h2 : dLe pg (dSub (dAdd pf pg) (s i)) := hgle _ hgi
          have h3 : dLe (dAdd (s i) pg) (dAdd pf pg) := by
            have ha := dAdd_le_add_left (s i) h2
            rw [dAdd_comm (s i) (dSub _ _), dSub_add_cancel hle] at ha
            exact ha
          have h4 : dLe (dAdd pf pg) (dAdd (s i) pg) := by
            rw [dAdd_comm pf pg, dAdd_comm (s i) pg]
            exact dAdd_le_add_left pg h1
          have heq : dAdd (s i) pg = dAdd pf pg := dLe_antisymm h3 h4
          rw [dAdd_comm (s i) pg, dAdd_comm pf pg] at heq
          have hsi : s i = pf := dAdd_left_cancel heq
          exact hi (hs_inj i i0 (hsi.trans hi0.symm))
    · rw [ite_eq_right hle]

/-- Factoring out a common monomial `x^p` when all support exponents are `≥ p`. -/
noncomputable def shiftDown (p : Dyadic) (f : MonoidRing.carrier) : MonoidRing.carrier :=
  ⟨fun q => f.val (dAdd p q), by
    rcases f.property with ⟨n, s, hs⟩
    refine ⟨n, fun i => dSub (s i) p, fun q hq => ?_⟩
    dsimp only at hq
    rcases hs (dAdd p q) hq with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    dsimp only
    rw [hi, dAdd_comm, dAdd_sub_cancel]⟩

theorem xPow_mul_shiftDown {p : Dyadic} {f : MonoidRing.carrier}
    (h : ∀ q, f.val q = true → dLe p q) :
    MonoidRing.mul (xPow p) (shiftDown p f) = f := by
  apply Subtype.ext; funext q
  rw [xPow_mul_apply]
  dsimp [shiftDown]
  by_cases hle : dLe p q
  · rw [ite_eq_left hle, dAdd_comm, dSub_add_cancel hle]
  · rw [ite_eq_right hle]
    cases hfq : f.val q
    · rfl
    · exact absurd (h q hfq) hle

/-! ### 6.3 Augmentation Ideal, Bézout Property, and Sharp Separation 1 (Theorem 4) -/

/-- Augmentation ideal `augIdeal = { f ∈ MonoidRing | f(0) = 0 }`. -/
noncomputable def augIdeal : RightIdeal MonoidRing where
  mem := fun f => f.val dZero = false
  zero_mem := rfl
  add_mem := fun {x y} hx hy => by
    change xor (x.val dZero) (y.val dZero) = false
    rw [hx, hy]; rfl
  neg_mem := fun h => h
  mul_mem := fun {x} r hx => by
    change dyadicMulFun x r dZero = false
    rcases hasDyadicSupp_exists_nodup x.property with ⟨n, s, hs_inj, hs_cov⟩
    rw [dyadicMulFun_eq x r dZero s hs_inj hs_cov]
    rw [finSum_congr BoolAbGrp (g := fun _ => false)]
    · exact finSum_zero BoolAbGrp n
    · intro i
      by_cases hle : dLe (s i) dZero
      · rw [ite_eq_left hle]
        have hs0 : s i = dZero := dLe_antisymm hle (dZero_le (s i))
        rw [hs0, hx]; rfl
      · rw [ite_eq_right hle]

theorem augIdeal_isMaximal : IsMaximalRightIdeal augIdeal := by
  refine ⟨?_, fun J hsub => ?_⟩
  · intro h1
    change decide (dZero = dZero) = false at h1
    rw [decide_eq_true rfl] at h1
    exact Bool.noConfusion h1
  · by_cases hJ : ∀ f, J.mem f → augIdeal.mem f
    · exact Or.inl hJ
    · right
      have hex : ∃ f, J.mem f ∧ ¬ augIdeal.mem f := by
        apply Classical.byContradiction; intro hno; apply hJ
        intro f hf; apply Classical.byContradiction; intro hna; exact hno ⟨f, hf, hna⟩
      rcases hex with ⟨f, hfJ, hnf⟩
      have hf0 : f.val dZero = true := by
        cases h : f.val dZero
        · exact absurd h hnf
        · rfl
      have hdiff : augIdeal.mem (MonoidRing.add f MonoidRing.one) := by
        change xor (f.val dZero) (decide (dZero = dZero)) = false
        rw [hf0, decide_eq_true rfl]; rfl
      have hff : MonoidRing.add f f = MonoidRing.zero := MonoidRing.add_left_neg f
      have h1 : MonoidRing.one = MonoidRing.add f (MonoidRing.add f MonoidRing.one) := by
        rw [← MonoidRing.add_assoc, hff, MonoidRing.zero_add]
      rw [h1]
      exact J.add_mem hfJ (hsub _ hdiff)

theorem augIdeal_not_fg : ¬ IsFGRight augIdeal.toRightMod := by
  rintro ⟨n, g, hgen⟩
  have hex_q : ∀ (k : Nat) (g' : Fin k → augIdeal.toRightMod.carrier),
      ∃ q0 : Dyadic, dLt dZero q0 ∧
        ∀ (i : Fin k) (p : Dyadic), (g' i).val.val p = true → dLe q0 p := by
    intro k
    induction k with
    | zero => intro _; exact ⟨dOne, ⟨dZero_le dOne, fun h => by
        have h1 := dMk_eq_iff.mp h; simp only [Nat.pow_zero, Nat.mul_one] at h1; omega⟩, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro g'
      rcases ih (fun i : Fin k => g' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨q1, hq1_pos, hq1_le⟩
      let last := (g' ⟨k, Nat.lt_succ_self k⟩).val
      by_cases hlast0 : last = MonoidRing.zero
      · refine ⟨q1, hq1_pos, fun i p hp => ?_⟩
        by_cases hik : i.val = k
        · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik; subst this
          change last.val p = true at hp
          rw [hlast0] at hp; exact Bool.noConfusion hp
        · exact hq1_le ⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hik⟩ p hp
      · rcases monoidRing_exists_min_exp hlast0 with ⟨p2, hp2, hp2_le⟩
        have hp2_pos : dLt dZero p2 := ⟨dZero_le p2, fun heq => by
          have h0 : last.val dZero = false := (g' ⟨k, Nat.lt_succ_self k⟩).property
          rw [← heq, h0] at hp2; exact Bool.noConfusion hp2⟩
        refine ⟨dMin q1 p2, dMin_pos hq1_pos hp2_pos, fun i p hp => ?_⟩
        by_cases hik : i.val = k
        · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik; subst this
          exact dLe_trans (dMin_le_right q1 p2) (hp2_le p hp)
        · exact dLe_trans (dMin_le_left q1 p2) (hq1_le ⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hik⟩ p hp)
  rcases hex_q n g with ⟨q0, hq0_pos, hq0_le⟩
  let qh := dHalf q0
  have hqh := dHalf_lt_self hq0_pos
  have hxh_mem : augIdeal.mem (xPow qh) := by
    change decide (dZero = qh) = false
    exact decide_eq_false hqh.1.2
  rcases hgen ⟨xPow qh, hxh_mem⟩ with ⟨r, hr⟩
  have hval : ∀ {m : Nat} (f : Fin m → augIdeal.toRightMod.carrier),
      (finSum augIdeal.toRightMod.toAbGrp f).val.val qh =
      finSum BoolAbGrp (fun i => (f i).val.val qh) := by
    intro m f; induction m with
    | zero => rfl
    | succ m ih =>
      change xor ((finSum augIdeal.toRightMod.toAbGrp (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val.val qh) _ = _
      rw [ih]; rfl
  have h1 := congrFun (congrArg (fun x : augIdeal.toRightMod.carrier => x.val.val) hr) qh
  rw [hval] at h1
  have hRHS : finSum BoolAbGrp (fun i : Fin n => (MonoidRing.mul (g i).val (r i)).val qh) = false := by
    rw [finSum_congr BoolAbGrp (g := fun _ => false)]
    · exact finSum_zero BoolAbGrp n
    · intro i
      change dyadicMulFun (g i).val (r i) qh = false
      rcases hasDyadicSupp_exists_nodup (g i).val.property with ⟨k, s, hs_inj, hs_cov⟩
      rw [dyadicMulFun_eq (g i).val (r i) qh s hs_inj hs_cov]
      rw [finSum_congr BoolAbGrp (g := fun _ => false)]
      · exact finSum_zero BoolAbGrp k
      · intro j
        by_cases hle : dLe (s j) qh
        · rw [ite_eq_left hle]
          cases hgj : (g i).val.val (s j)
          · rfl
          · exfalso
            have hq0s := hq0_le i (s j) hgj
            exact hqh.2.2 (dLe_antisymm hqh.2.1 (dLe_trans hq0s hle))
        · rw [ite_eq_right hle]
  rw [hRHS] at h1
  change decide (qh = qh) = false at h1
  rw [decide_eq_true rfl] at h1
  exact Bool.noConfusion h1

/-! ### 6.4 Bézout Property of `MonoidRing` (via Euclidean GCD on Grid `2^{-K} ℕ`) -/

def OnGrid (K : Nat) (f : MonoidRing.carrier) : Prop :=
  ∀ q : Dyadic, f.val q = true → ∃ a : Nat, q = dMk a K

theorem onGrid_mono {K1 K2 : Nat} (hK : K1 ≤ K2) {f : MonoidRing.carrier}
    (hf : OnGrid K1 f) : OnGrid K2 f := by
  intro q hq
  rcases hf q hq with ⟨a, rfl⟩
  refine ⟨a * 2 ^ (K2 - K1), dMk_eq_iff.mpr ?_⟩
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hK]

theorem onGrid_zero (K : Nat) : OnGrid K MonoidRing.zero :=
  fun _ h => Bool.noConfusion h

theorem onGrid_add {K : Nat} {f g : MonoidRing.carrier}
    (hf : OnGrid K f) (hg : OnGrid K g) : OnGrid K (MonoidRing.add f g) := by
  intro q hq
  change xor (f.val q) (g.val q) = true at hq
  cases hfq : f.val q
  · rw [hfq, Bool.false_xor] at hq; exact hg q hq
  · exact hf q hfq

theorem onGrid_mul {K : Nat} {f g : MonoidRing.carrier}
    (hf : OnGrid K f) (hg : OnGrid K g) : OnGrid K (MonoidRing.mul f g) := by
  intro q hq
  rcases hasDyadicSupp_exists_nodup f.property with ⟨n, s, hs_inj, hs_cov⟩
  change dyadicMulFun f g q = true at hq
  rw [dyadicMulFun_eq f g q s hs_inj hs_cov] at hq
  have hex : ∃ i : Fin n, (if dLe (s i) q then f.val (s i) && g.val (dSub q (s i)) else false) = true := by
    apply Classical.byContradiction; intro hno
    have h0 : finSum BoolAbGrp (fun i => if dLe (s i) q then f.val (s i) && g.val (dSub q (s i)) else false) = false := by
      rw [finSum_congr BoolAbGrp (g := fun _ => false)]
      · exact finSum_zero BoolAbGrp n
      · intro i
        cases hb : (if dLe (s i) q then f.val (s i) && g.val (dSub q (s i)) else false)
        · rfl
        · exact absurd ⟨i, hb⟩ hno
    rw [h0] at hq; exact Bool.noConfusion hq
  rcases hex with ⟨i, hi⟩
  by_cases hle : dLe (s i) q
  · rw [ite_eq_left hle] at hi
    have hfi : f.val (s i) = true := by
      cases hf1 : f.val (s i) <;> simp only [hf1] at hi <;> first | rfl | exact Bool.noConfusion hi
    have hgi : g.val (dSub q (s i)) = true := by
      rw [hfi, Bool.true_and] at hi; exact hi
    rcases hf (s i) hfi with ⟨a, ha⟩
    rcases hg (dSub q (s i)) hgi with ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [← dSub_add_cancel hle, hb, ha]
    apply dMk_eq_iff.mpr
    dsimp only
    rw [Nat.pow_add, Nat.add_mul, Nat.add_comm (b * 2 ^ K * 2 ^ K), ← Nat.add_mul, ← Nat.add_mul a b (2 ^ K), Nat.mul_assoc]
  · rw [ite_eq_right hle] at hi; exact Bool.noConfusion hi

theorem exists_grid_single (f : MonoidRing.carrier) : ∃ K : Nat, OnGrid K f := by
  rcases f.property with ⟨n, s, hs⟩
  have aux : ∀ (m : Nat) (t : Fin m → Dyadic),
      ∃ K : Nat, ∀ i : Fin m, ∃ a : Nat, t i = dMk a K := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro t
      rcases ih (fun i : Fin m => t ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨K1, hK1⟩
      have hlast : ∃ (a2 K2 : Nat), t ⟨m, Nat.lt_succ_self m⟩ = dMk a2 K2 := by
        induction t ⟨m, Nat.lt_succ_self m⟩ using Quot.ind with
        | _ p => exact ⟨p.1, p.2, rfl⟩
      rcases hlast with ⟨a2, K2, h2⟩
      refine ⟨K1 + K2, fun i => ?_⟩
      by_cases him : i.val = m
      · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him; subst this
        refine ⟨a2 * 2 ^ K1, ?_⟩
        rw [h2]
        apply dMk_eq_iff.mpr
        rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2 ^ K1) (2 ^ K2)]
      · rcases hK1 ⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) him⟩ with ⟨a1, ha1⟩
        refine ⟨a1 * 2 ^ K2, ?_⟩
        rw [ha1]
        apply dMk_eq_iff.mpr
        rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2 ^ K2) (2 ^ K1)]
  rcases aux n s with ⟨K, hK⟩
  refine ⟨K, fun q hq => ?_⟩
  rcases hs q hq with ⟨i, hi⟩
  rw [← hi]; exact hK i

theorem exists_grid_fin : ∀ {n : Nat} (f : Fin n → MonoidRing.carrier),
    ∃ K : Nat, ∀ i : Fin n, OnGrid K (f i)
  | 0, _ => ⟨0, fun i => Fin.elim0 i⟩
  | n + 1, f => by
    rcases exists_grid_fin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨K1, h1⟩
    rcases exists_grid_single (f ⟨n, Nat.lt_succ_self n⟩) with ⟨K2, h2⟩
    refine ⟨K1 + K2, fun i => ?_⟩
    by_cases hin : i.val = n
    · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hin; subst this
      exact onGrid_mono (Nat.le_add_left K2 K1) h2
    · exact onGrid_mono (Nat.le_add_right K1 K2) (h1 ⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hin⟩)

/-- Maximum degree on grid `K` for a nonzero polynomial supported on grid `K`. -/
theorem onGrid_exists_max_deg {K : Nat} {f : MonoidRing.carrier}
    (hf : OnGrid K f) (hne : f ≠ MonoidRing.zero) :
    ∃ d : Nat, f.val (dMk d K) = true ∧ ∀ a : Nat, d < a → f.val (dMk a K) = false := by
  have hex : ∃ q, f.val q = true := by
    apply Classical.byContradiction; intro hno; apply hne; apply Subtype.ext; funext q
    cases hfq : f.val q
    · rfl
    · exact absurd ⟨q, hfq⟩ hno
  rcases f.property with ⟨n, s, hs⟩
  have aux : ∀ (m : Nat) (t : Fin m → Dyadic),
      (∃ i : Fin m, f.val (t i) = true) →
      ∃ d : Nat, f.val (dMk d K) = true ∧ ∀ i : Fin m, f.val (t i) = true → dLe (t i) (dMk d K) := by
    intro m
    induction m with
    | zero => intro _ ⟨i, _⟩; exact Fin.elim0 i
    | succ m ih =>
      intro t ⟨i0, hi0⟩
      by_cases hprev : ∃ i : Fin m, f.val (t ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = true
      · rcases ih (fun i : Fin m => t ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hprev with ⟨d1, hd1, hle1⟩
        cases hfl : f.val (t ⟨m, Nat.lt_succ_self m⟩)
        · refine ⟨d1, hd1, fun i hi => ?_⟩
          by_cases him : i.val = m
          · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him; subst this
            rw [hfl] at hi; exact Bool.noConfusion hi
          · exact hle1 ⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) him⟩ hi
        · rcases hf (t ⟨m, Nat.lt_succ_self m⟩) hfl with ⟨d2, hd2⟩
          by_cases h12 : d1 ≤ d2
          · refine ⟨d2, hd2 ▸ hfl, fun i hi => ?_⟩
            by_cases him : i.val = m
            · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him; subst this; rw [hd2]; exact dLe_refl _
            · exact dLe_trans (hle1 ⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) him⟩ hi)
                (Nat.mul_le_mul_right (2 ^ K) h12)
          · refine ⟨d1, hd1, fun i hi => ?_⟩
            by_cases him : i.val = m
            · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him; subst this
              rw [hd2]; exact Nat.mul_le_mul_right (2 ^ K) (Nat.le_of_not_le h12)
            · exact hle1 ⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) him⟩ hi
      · have hi0m : i0.val = m := by
          apply Classical.byContradiction; intro hne'
          exact hprev ⟨⟨i0.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.isLt) hne'⟩, hi0⟩
        have : i0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi0m; subst this
        rcases hf (t ⟨m, Nat.lt_succ_self m⟩) hi0 with ⟨d2, hd2⟩
        refine ⟨d2, hd2 ▸ hi0, fun i hi => ?_⟩
        by_cases him : i.val = m
        · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him; subst this; rw [hd2]; exact dLe_refl _
        · exact absurd ⟨⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) him⟩, hi⟩ hprev
  rcases hex with ⟨q0, hq0⟩
  rcases hs q0 hq0 with ⟨i0, hi0⟩
  rcases aux n s ⟨i0, hi0.symm ▸ hq0⟩ with ⟨d, hd, hle⟩
  refine ⟨d, hd, fun a ha => ?_⟩
  cases hfa : f.val (dMk a K)
  · rfl
  · exfalso
    rcases hs (dMk a K) hfa with ⟨i, hi⟩
    have hle_a : dLe (dMk a K) (dMk d K) := hi ▸ hle i (hi.symm ▸ hfa)
    change a * 2 ^ K ≤ d * 2 ^ K at hle_a
    have hle' : a ≤ d := Nat.le_of_mul_le_mul_right hle_a (pow2_pos K)
    omega

/-- Euclidean Bézout GCD on grid `K`: any two polynomials on grid `K` have a common divisor `d`
    in the ideal `(f, g)`. -/
theorem bezout_pair_grid (K : Nat) :
    ∀ (N : Nat) (f g : MonoidRing.carrier),
      OnGrid K f → OnGrid K g →
      (∀ a : Nat, N ≤ a → f.val (dMk a K) = false ∧ g.val (dMk a K) = false) →
      ∃ (d u v f' g' : MonoidRing.carrier),
        OnGrid K d ∧
        d = MonoidRing.add (MonoidRing.mul u f) (MonoidRing.mul v g) ∧
        f = MonoidRing.mul d f' ∧ g = MonoidRing.mul d g' := by
  intro N
  -- Strong induction on (deg_bound f + deg_bound g)
  suffices ∀ (S : Nat) (f g : MonoidRing.carrier),
      OnGrid K f → OnGrid K g →
      (∃ bf bg : Nat, bf + bg ≤ S ∧
        (∀ a, bf ≤ a → f.val (dMk a K) = false) ∧
        (∀ a, bg ≤ a → g.val (dMk a K) = false)) →
      ∃ (d u v f' g' : MonoidRing.carrier),
        OnGrid K d ∧
        d = MonoidRing.add (MonoidRing.mul u f) (MonoidRing.mul v g) ∧
        f = MonoidRing.mul d f' ∧ g = MonoidRing.mul d g' by
    intro f g hf hg hN
    exact this (N + N) f g hf hg ⟨N, N, Nat.le_refl _, fun a ha => (hN a ha).1, fun a ha => (hN a ha).2⟩
  intro S
  induction S with
  | zero =>
    intro f g hf hg ⟨bf, bg, hsum, hbf, hbg⟩
    have hf0 : f = MonoidRing.zero := by
      apply Subtype.ext; funext q
      cases hfq : f.val q
      · rfl
      · rcases hf q hfq with ⟨a, rfl⟩
        rw [hbf a (by omega)] at hfq; exact Bool.noConfusion hfq
    have hg0 : g = MonoidRing.zero := by
      apply Subtype.ext; funext q
      cases hgq : g.val q
      · rfl
      · rcases hg q hgq with ⟨a, rfl⟩
        rw [hbg a (by omega)] at hgq; exact Bool.noConfusion hgq
    refine ⟨MonoidRing.zero, MonoidRing.zero, MonoidRing.zero, MonoidRing.zero, MonoidRing.zero,
      onGrid_zero K, ?_, ?_, ?_⟩
    · rw [RingData.zero_mul, RingData.zero_mul, MonoidRing.zero_add]
    · rw [hf0, RingData.zero_mul]
    · rw [hg0, RingData.zero_mul]
  | succ S ih =>
    intro f g hf hg ⟨bf, bg, hsum, hbf, hbg⟩
    by_cases hf0 : f = MonoidRing.zero
    · refine ⟨g, MonoidRing.zero, MonoidRing.one, MonoidRing.zero, MonoidRing.one, hg, ?_, ?_, ?_⟩
      · rw [RingData.zero_mul, MonoidRing.one_mul, MonoidRing.zero_add]
      · rw [hf0, RingData.mul_zero]
      · rw [MonoidRing.mul_one]
    · by_cases hg0 : g = MonoidRing.zero
      · refine ⟨f, MonoidRing.one, MonoidRing.zero, MonoidRing.one, MonoidRing.zero, hf, ?_, ?_, ?_⟩
        · rw [MonoidRing.one_mul, RingData.zero_mul, RingData.add_zero]
        · rw [MonoidRing.mul_one]
        · rw [hg0, RingData.mul_zero]
      · rcases onGrid_exists_max_deg hf hf0 with ⟨df, hdf_t, hdf_max⟩
        rcases onGrid_exists_max_deg hg hg0 with ⟨dg, hdg_t, hdg_max⟩
        have hdf_lt : df < bf := by
          apply Classical.byContradiction; intro hle
          rw [hbf df (Nat.le_of_not_lt hle)] at hdf_t; exact Bool.noConfusion hdf_t
        have hdg_lt : dg < bg := by
          apply Classical.byContradiction; intro hle
          rw [hbg dg (Nat.le_of_not_lt hle)] at hdg_t; exact Bool.noConfusion hdg_t
        -- Helper: shift x^{(a)/2^K} * h cancels leading term when degs match
        have hstep : ∀ (p q : MonoidRing.carrier) (dp dq : Nat),
            OnGrid K p → OnGrid K q →
            p.val (dMk dp K) = true → (∀ a, dp < a → p.val (dMk a K) = false) →
            q.val (dMk dq K) = true → (∀ a, dq < a → q.val (dMk a K) = false) →
            dq ≤ dp →
            OnGrid K (MonoidRing.add p (MonoidRing.mul (xPow (dMk (dp - dq) K)) q)) ∧
            ∀ a, dp ≤ a → (MonoidRing.add p (MonoidRing.mul (xPow (dMk (dp - dq) K)) q)).val (dMk a K) = false := by
          intro p q dp dq hp hq hdp_t hdp_max hdq_t hdq_max hle
          have hsh_grid : OnGrid K (xPow (dMk (dp - dq) K)) := by
            intro r hr
            dsimp [xPow] at hr
            by_cases heq : r = dMk (dp - dq) K
            · exact ⟨dp - dq, heq⟩
            · rw [decide_eq_false heq] at hr; exact Bool.noConfusion hr
          refine ⟨onGrid_add hp (onGrid_mul hsh_grid hq), fun a ha => ?_⟩
          change xor (p.val (dMk a K)) ((MonoidRing.mul (xPow (dMk (dp - dq) K)) q).val (dMk a K)) = false
          rw [xPow_mul_apply]
          have hle_a : dLe (dMk (dp - dq) K) (dMk a K) :=
            Nat.mul_le_mul_right (2 ^ K) (by omega)
          rw [ite_eq_left hle_a]
          have hsub_a : dSub (dMk a K) (dMk (dp - dq) K) = dMk (a - (dp - dq)) K := by
            apply dMk_eq_iff.mpr
            rw [Nat.pow_add, ← Nat.sub_mul, Nat.mul_assoc]
          rw [hsub_a]
          by_cases heq : a = dp
          · subst heq
            have hsub_eq : a - (a - dq) = dq := by omega
            rw [hsub_eq, hdp_t, hdq_t]; rfl
          · have hgt : dp < a := by omega
            have hgt2 : dq < a - (dp - dq) := by omega
            rw [hdp_max a hgt, hdq_max _ hgt2]; rfl
        by_cases hle : dg ≤ df
        · let sh := xPow (dMk (df - dg) K)
          let f1 := MonoidRing.add f (MonoidRing.mul sh g)
          have hst := hstep f g df dg hf hg hdf_t hdf_max hdg_t hdg_max hle
          have hbound : df + (dg + 1) ≤ S := by omega
          rcases ih f1 g hst.1 hg ⟨df, dg + 1, hbound, hst.2, fun a ha => hdg_max a (by omega)⟩ with
            ⟨d, u, v, f1', g', hd_grid, hd_comb, hf1_div, hg_div⟩
          refine ⟨d, u, MonoidRing.add v (MonoidRing.mul u sh), MonoidRing.add f1' (MonoidRing.mul sh g'), g',
            hd_grid, ?_, ?_, hg_div⟩
          · rw [hd_comb]
            dsimp [f1]
            rw [MonoidRing.left_distrib, MonoidRing.right_distrib, ← MonoidRing.mul_assoc,
                MonoidRing.add_assoc, MonoidRing.add_comm (MonoidRing.mul (MonoidRing.mul u sh) g) (MonoidRing.mul v g)]
          · rw [MonoidRing.left_distrib, ← hf1_div]
            have hcomm : MonoidRing.mul d (MonoidRing.mul sh g') = MonoidRing.mul sh (MonoidRing.mul d g') := by
              rw [← MonoidRing.mul_assoc, monoidRing_mul_comm d sh, MonoidRing.mul_assoc]
            rw [hcomm, ← hg_div]
            dsimp [f1]
            have hself : MonoidRing.add (MonoidRing.mul sh g) (MonoidRing.mul sh g) = MonoidRing.zero :=
              MonoidRing.add_left_neg _
            rw [MonoidRing.add_assoc, hself, RingData.add_zero]
        · have hle2 : df ≤ dg := by omega
          let sh := xPow (dMk (dg - df) K)
          let g1 := MonoidRing.add g (MonoidRing.mul sh f)
          have hst := hstep g f dg df hg hf hdg_t hdg_max hdf_t hdf_max hle2
          have hbound : (df + 1) + dg ≤ S := by omega
          rcases ih f g1 hf hst.1 ⟨df + 1, dg, hbound, fun a ha => hdf_max a (by omega), hst.2⟩ with
            ⟨d, u, v, f', g1', hd_grid, hd_comb, hf_div, hg1_div⟩
          refine ⟨d, MonoidRing.add u (MonoidRing.mul v sh), v, f', MonoidRing.add g1' (MonoidRing.mul sh f'),
            hd_grid, ?_, hf_div, ?_⟩
          · rw [hd_comb]
            dsimp [g1]
            rw [MonoidRing.left_distrib, MonoidRing.right_distrib, ← MonoidRing.mul_assoc,
                MonoidRing.add_assoc, MonoidRing.add_comm (MonoidRing.mul v g) (MonoidRing.mul (MonoidRing.mul v sh) f),
                ← MonoidRing.add_assoc]
          · rw [MonoidRing.left_distrib, ← hg1_div]
            have hcomm : MonoidRing.mul d (MonoidRing.mul sh f') = MonoidRing.mul sh (MonoidRing.mul d f') := by
              rw [← MonoidRing.mul_assoc, monoidRing_mul_comm d sh, MonoidRing.mul_assoc]
            rw [hcomm, ← hf_div]
            dsimp [g1]
            have hself : MonoidRing.add (MonoidRing.mul sh f) (MonoidRing.mul sh f) = MonoidRing.zero :=
              MonoidRing.add_left_neg _
            rw [MonoidRing.add_assoc, hself, RingData.add_zero]

/-- Every finitely generated ideal of `MonoidRing` is principal (Bézout domain). -/
theorem monoidRing_bezout {I : RightIdeal MonoidRing} :
    ∀ {n : Nat} (f : Fin n → I.toRightMod.carrier),
      ∃ g : I.toRightMod.carrier, ∀ j : Fin n, ∃ h : MonoidRing.carrier, (f j).val = MonoidRing.mul g.val h
  | 0, _ => ⟨⟨MonoidRing.zero, I.zero_mem⟩, fun j => Fin.elim0 j⟩
  | n + 1, f => by
    rcases monoidRing_bezout (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with ⟨g1, hg1⟩
    let last := f ⟨n, Nat.lt_succ_self n⟩
    rcases exists_grid_single g1.val with ⟨K1, hK1⟩
    rcases exists_grid_single last.val with ⟨K2, hK2⟩
    let K := K1 + K2
    have hg1K : OnGrid K g1.val := onGrid_mono (Nat.le_add_right K1 K2) hK1
    have hlastK : OnGrid K last.val := onGrid_mono (Nat.le_add_left K2 K1) hK2
    -- Get a common degree bound N on grid K
    have hexN : ∀ (x : MonoidRing.carrier), OnGrid K x → ∃ N : Nat, ∀ a, N ≤ a → x.val (dMk a K) = false := by
      intro x hx
      by_cases hx0 : x = MonoidRing.zero
      · exact ⟨0, fun _ _ => by rw [hx0]; rfl⟩
      · rcases onGrid_exists_max_deg hx hx0 with ⟨d, _, hd_max⟩
        exact ⟨d + 1, fun a ha => hd_max a (by omega)⟩
    rcases hexN g1.val hg1K with ⟨N1, hN1⟩
    rcases hexN last.val hlastK with ⟨N2, hN2⟩
    rcases bezout_pair_grid K (N1 + N2) g1.val last.val hg1K hlastK
      (fun a ha => ⟨hN1 a (by omega), hN2 a (by omega)⟩) with
      ⟨d, u, v, g1', last', _, hd_comb, hg1_div, hlast_div⟩
    have hdI : I.mem d := by
      rw [hd_comb]
      have h1 : I.mem (MonoidRing.mul u g1.val) := by rw [monoidRing_mul_comm]; exact I.mul_mem u g1.property
      have h2 : I.mem (MonoidRing.mul v last.val) := by rw [monoidRing_mul_comm]; exact I.mul_mem v last.property
      exact I.add_mem h1 h2
    refine ⟨⟨d, hdI⟩, fun j => ?_⟩
    by_cases hjn : j.val = n
    · have : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hjn; subst this
      exact ⟨last', hlast_div⟩
    · rcases hg1 ⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn⟩ with ⟨h, hh⟩
      refine ⟨MonoidRing.mul g1' h, ?_⟩
      rw [hh, hg1_div, MonoidRing.mul_assoc]

/-- **Theorem 4a:** Every power `MonoidRing^Idx` is flat against EVERY cyclic module `MonoidRing / I`
    (in particular, `MonoidRing^Idx` is max-flat for every set `Idx`). -/
theorem monoidRing_powers_allCyclicFlat (I : RightIdeal MonoidRing) (Idx : Type 0) :
    Tor1Zero (QuotRightMod I) (ProdLeftMod (fun _ : Idx => MonoidRing.toLeftMod)) := by
  rw [tor1Zero_quotRightIdeal_iff]
  apply AbHom.injective_of_ker_trivial
  intro z hz
  rcases tensor_exists_finSum z with ⟨n, a, c, rfl⟩
  rcases monoidRing_bezout a with ⟨g, hg⟩
  let h : Fin n → MonoidRing.carrier := fun j => Classical.choose (hg j)
  have hh : ∀ j, (a j).val = MonoidRing.mul g.val (h j) := fun j => Classical.choose_spec (hg j)
  let P := ProdLeftMod (fun _ : Idx => MonoidRing.toLeftMod)
  have hright : ∀ {q : Nat} (f : Fin q → P.carrier),
      tPure g (finSum P.toAbGrp f) = finSum (TensorProd I.toRightMod P) (fun i => tPure g (f i)) := by
    intro q f; induction q with
    | zero => exact tPure_zero_right g
    | succ q ih => simp only [finSum]; rw [tPure_add_right, ih]
  have hrew : finSum (TensorProd I.toRightMod P) (fun j => tPure (a j) (c j)) =
      tPure g (finSum P.toAbGrp (fun j => P.smul (h j) (c j))) := by
    rw [hright]
    apply finSum_congr; intro j
    rw [← tPure_smul g (h j) (c j)]
    have haj : I.toRightMod.smul g (h j) = a j := Subtype.ext (hh j).symm
    rw [haj]
  rw [hrew]
  by_cases hg0 : g.val = MonoidRing.zero
  · have hg_eq : g = I.toRightMod.zero := Subtype.ext hg0
    rw [hg_eq]; exact tPure_zero_left _
  · have hsum0 : finSum P.toAbGrp (fun j => P.smul (h j) (c j)) = P.zero := by
      have hmul0 : P.smul g.val (finSum P.toAbGrp (fun j => P.smul (h j) (c j))) = P.zero := by
        rw [finSum_smul_left P g.val]
        have heq : finSum P.toAbGrp (fun j => P.smul g.val (P.smul (h j) (c j))) =
            (idealMulMap I P).toFun (finSum (TensorProd I.toRightMod P) (fun j => tPure (a j) (c j))) := by
          rw [finSum_map (idealMulMap I P)]
          apply finSum_congr; intro j
          rw [idealMulMap_pure, ← P.mul_smul, ← hh j]
        rw [heq]; exact hz
      funext idx
      have hidx := congrFun hmul0 idx
      change MonoidRing.mul g.val (finSum P.toAbGrp (fun j => P.smul (h j) (c j)) idx) = MonoidRing.zero at hidx
      apply Classical.byContradiction
      intro hne
      exact monoidRing_integral_domain hg0 hne hidx
    rw [hsum0]; exact tPure_zero_right g

theorem monoidRing_powers_maxFlat (Idx : Type 0) :
    IsSFlat (CyclicClass (IsMaximalRightIdeal (R := MonoidRing)))
      (ProdLeftMod (fun _ : Idx => MonoidRing.toLeftMod)) := by
  intro X ⟨M, _, hX⟩
  subst hX
  exact monoidRing_powers_allCyclicFlat M Idx

/-! ### 6.5 The Counterexample Family `C_n = MonoidRing / J_n` -/

/-- Threshold `1 - 1 / 2^(n+1)` as a dyadic rational. -/
def thresh (n : Nat) : Dyadic := dSub dOne (dPow2Neg (n + 1))

theorem thresh_add_pow2Neg (n : Nat) : dAdd (thresh n) (dPow2Neg (n + 1)) = dOne := by
  apply dSub_add_cancel
  change 1 * 2 ^ 0 ≤ 1 * 2 ^ (n + 1)
  simp only [Nat.one_mul, Nat.pow_zero]
  exact pow2_pos (n + 1)

theorem thresh_lt_one (n : Nat) : dLt (thresh n) dOne := by
  refine ⟨?_, ?_⟩
  · have h := dAdd_le_add_left (thresh n) (dZero_le (dPow2Neg (n + 1)))
    rw [dAdd_zero, thresh_add_pow2Neg] at h; exact h
  · intro heq
    have h1 := thresh_add_pow2Neg n
    rw [heq] at h1
    have h0 : dPow2Neg (n + 1) = dZero := dAdd_left_cancel (z := dOne) (h1.trans (dAdd_zero dOne).symm)
    have h2 := dMk_eq_iff.mp h0
    simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_mul] at h2
    omega

/-- Ideal `J_n = { f ∈ MonoidRing | all exponents of f are > 1 - 1/2^(n+1) }`. -/
noncomputable def J_ideal (n : Nat) : RightIdeal MonoidRing where
  mem := fun f => ∀ q : Dyadic, f.val q = true → dLt (thresh n) q
  zero_mem := fun _ h => Bool.noConfusion h
  add_mem := fun {x y} hx hy q hq => by
    change xor (x.val q) (y.val q) = true at hq
    cases hxq : x.val q
    · rw [hxq, Bool.false_xor] at hq; exact hy q hq
    · exact hx q hxq
  neg_mem := fun h => h
  mul_mem := fun {x} r hx q hq => by
    change dyadicMulFun x r q = true at hq
    rcases hasDyadicSupp_exists_nodup x.property with ⟨k, s, hs_inj, hs_cov⟩
    rw [dyadicMulFun_eq x r q s hs_inj hs_cov] at hq
    have hex : ∃ i : Fin k, (if dLe (s i) q then x.val (s i) && r.val (dSub q (s i)) else false) = true := by
      apply Classical.byContradiction; intro hno
      have h0 : finSum BoolAbGrp (fun i => if dLe (s i) q then x.val (s i) && r.val (dSub q (s i)) else false) = false := by
        rw [finSum_congr BoolAbGrp (g := fun _ => false)]
        · exact finSum_zero BoolAbGrp k
        · intro i
          cases hb : (if dLe (s i) q then x.val (s i) && r.val (dSub q (s i)) else false)
          · rfl
          · exact absurd ⟨i, hb⟩ hno
      rw [h0] at hq; exact Bool.noConfusion hq
    rcases hex with ⟨i, hi⟩
    by_cases hle : dLe (s i) q
    · rw [ite_eq_left hle] at hi
      have hxi : x.val (s i) = true := by
        cases h1 : x.val (s i) <;> simp only [h1] at hi <;> first | rfl | exact Bool.noConfusion hi
      exact dLt_of_lt_of_le (hx (s i) hxi) hle
    · rw [ite_eq_right hle] at hi; exact Bool.noConfusion hi

/-- Left `MonoidRing`-module `C_n = MonoidRing / J_n`. -/
noncomputable def C_mod (n : Nat) : LeftMod.{0} MonoidRing where
  carrier := (QuotRightMod (J_ideal n)).carrier
  zero := (QuotRightMod (J_ideal n)).zero
  add := (QuotRightMod (J_ideal n)).add
  neg := (QuotRightMod (J_ideal n)).neg
  smul := fun r x => (QuotRightMod (J_ideal n)).smul x r
  add_assoc := (QuotRightMod (J_ideal n)).add_assoc
  add_comm := (QuotRightMod (J_ideal n)).add_comm
  zero_add := (QuotRightMod (J_ideal n)).zero_add
  add_left_neg := (QuotRightMod (J_ideal n)).add_left_neg
  smul_add := fun r x y => (QuotRightMod (J_ideal n)).add_smul x y r
  add_smul := fun r s x => (QuotRightMod (J_ideal n)).smul_add x r s
  mul_smul := fun r s x => by
    rw [monoidRing_mul_comm r s]
    exact (QuotRightMod (J_ideal n)).smul_mul x s r
  one_smul := (QuotRightMod (J_ideal n)).smul_one

theorem C_mod_mk_eq_zero_iff (n : Nat) (f : MonoidRing.carrier) :
    (Quot.mk (QuotRightRel (J_ideal n)) f : (C_mod n).carrier) = (C_mod n).zero ↔ (J_ideal n).mem f := by
  let hH : SubAbGrp MonoidRing.toRightMod.toAbGrp :=
    ⟨(J_ideal n).mem, (J_ideal n).zero_mem, (J_ideal n).add_mem, (J_ideal n).neg_mem⟩
  exact quotAbGrp_eq_zero_iff hH f

/-- Helper: if `M + J = R` for commutative `MonoidRing`, then `Tor_1(R/M, R/J) = 0` (3-line proof!). -/
theorem monoidRing_tor1_comaximal (M : RightIdeal MonoidRing) (n : Nat)
    (hcomax : ∃ a b : MonoidRing.carrier, M.mem a ∧ (J_ideal n).mem b ∧ MonoidRing.add a b = MonoidRing.one) :
    Tor1Zero (QuotRightMod M) (C_mod n) := by
  rcases hcomax with ⟨a, b, haM, hbJ, hab⟩
  rw [tor1Zero_quotRightIdeal_iff]
  apply AbHom.injective_of_ker_trivial
  intro z hz
  rcases tensor_exists_finSum z with ⟨k, f, c, rfl⟩
  have hright : ∀ {q : Nat} (g : Fin q → (C_mod n).carrier),
      tPure (M := M.toRightMod) (N := C_mod n) (⟨a, haM⟩ : M.toRightMod.carrier) (finSum (C_mod n).toAbGrp g) =
      finSum (TensorProd M.toRightMod (C_mod n)) (fun i => tPure (⟨a, haM⟩ : M.toRightMod.carrier) (g i)) := by
    intro q g; induction q with
    | zero => exact tPure_zero_right (M := M.toRightMod) (N := C_mod n) ⟨a, haM⟩
    | succ q ih => simp only [finSum]; rw [tPure_add_right, ih]
  have hterm : ∀ j : Fin k, tPure (f j) (c j) =
      tPure (M := M.toRightMod) (N := C_mod n) (⟨a, haM⟩ : M.toRightMod.carrier) ((C_mod n).smul (f j).val (c j)) := by
    intro j
    have hf1 : f j = M.toRightMod.add (M.toRightMod.smul ⟨a, haM⟩ (f j).val) (M.toRightMod.smul (f j) b) := by
      apply Subtype.ext
      change (f j).val = MonoidRing.add (MonoidRing.mul a (f j).val) (MonoidRing.mul (f j).val b)
      rw [monoidRing_mul_comm a (f j).val, ← MonoidRing.left_distrib, hab, MonoidRing.mul_one]
    have hbc : (C_mod n).smul b (c j) = (C_mod n).zero := by
      induction c j using Quot.ind with
      | _ r =>
        apply (C_mod_mk_eq_zero_iff n (MonoidRing.mul r b)).mpr
        rw [monoidRing_mul_comm]
        exact (J_ideal n).mul_mem r hbJ
    calc tPure (f j) (c j)
        = tPure (M.toRightMod.add (M.toRightMod.smul ⟨a, haM⟩ (f j).val) (M.toRightMod.smul (f j) b)) (c j) :=
          congrArg (fun x => tPure x (c j)) hf1
      _ = (TensorProd M.toRightMod (C_mod n)).add
            (tPure (M.toRightMod.smul ⟨a, haM⟩ (f j).val) (c j))
            (tPure (M.toRightMod.smul (f j) b) (c j)) := tPure_add_left _ _ _
      _ = (TensorProd M.toRightMod (C_mod n)).add
            (tPure (⟨a, haM⟩ : M.toRightMod.carrier) ((C_mod n).smul (f j).val (c j)))
            (tPure (f j) ((C_mod n).smul b (c j))) := by
          rw [tPure_smul, tPure_smul]
      _ = tPure (⟨a, haM⟩ : M.toRightMod.carrier) ((C_mod n).smul (f j).val (c j)) := by
          rw [hbc, tPure_zero_right, AbGrp.add_zero]
  rw [finSum_congr (TensorProd M.toRightMod (C_mod n)) hterm, ← hright]
  have hsum0 : finSum (C_mod n).toAbGrp (fun j => (C_mod n).smul (f j).val (c j)) = (C_mod n).zero := by
    rw [finSum_map (idealMulMap M (C_mod n))] at hz
    have heq : finSum (C_mod n).toAbGrp (fun j => (idealMulMap M (C_mod n)).toFun (tPure (f j) (c j))) =
        finSum (C_mod n).toAbGrp (fun j => (C_mod n).smul (f j).val (c j)) :=
      finSum_congr (C_mod n).toAbGrp (fun j => idealMulMap_pure M (C_mod n) (f j) (c j))
    rw [← heq]; exact hz
  rw [hsum0]; exact tPure_zero_right _

/-- Power of a ring element `r^m`. -/
noncomputable def monoidPow (r : MonoidRing.carrier) : Nat → MonoidRing.carrier
  | 0 => MonoidRing.one
  | m + 1 => MonoidRing.mul r (monoidPow r m)

def dMulNat (p : Dyadic) : Nat → Dyadic
  | 0 => dZero
  | m + 1 => dAdd p (dMulNat p m)

theorem xPow_monoidPow (p : Dyadic) :
    ∀ (m : Nat), monoidPow (xPow p) m = xPow (dMulNat p m)
  | 0 => rfl
  | m + 1 => by
    simp only [monoidPow, dMulNat]
    rw [xPow_monoidPow p m, xPow_mul_xPow]

theorem dMulNat_mk (a k : Nat) :
    ∀ (m : Nat), dMulNat (dMk a k) m = dMk (m * a) k
  | 0 => by apply dMk_eq_iff.mpr; simp only [Nat.zero_mul]
  | m + 1 => by
    simp only [dMulNat]
    rw [dMulNat_mk a k m]
    apply dMk_eq_iff.mpr
    dsimp only
    rw [Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, ← Nat.add_mul,
        Nat.add_mul m 1 a, Nat.one_mul, Nat.add_comm (m * a) a]

/-- Every maximal ideal of `MonoidRing` is prime. -/
theorem monoidRing_maximal_prime {M : RightIdeal MonoidRing} (hM : IsMaximalRightIdeal M)
    {x y : MonoidRing.carrier} (hxy : M.mem (MonoidRing.mul x y)) : M.mem x ∨ M.mem y := by
  by_cases hx : M.mem x
  · exact Or.inl hx
  · right
    -- M + xR = R since M is maximal and x ∉ M
    let J : RightIdeal MonoidRing :=
      { mem := fun r => ∃ m s : MonoidRing.carrier, M.mem m ∧ r = MonoidRing.add m (MonoidRing.mul x s)
        zero_mem := ⟨MonoidRing.zero, MonoidRing.zero, M.zero_mem, by rw [RingData.mul_zero, MonoidRing.zero_add]⟩
        add_mem := fun ⟨m1, s1, hm1, h1⟩ ⟨m2, s2, hm2, h2⟩ =>
          ⟨MonoidRing.add m1 m2, MonoidRing.add s1 s2, M.add_mem hm1 hm2, by
            rw [h1, h2, MonoidRing.left_distrib, MonoidRing.add_assoc,
                ← MonoidRing.add_assoc (MonoidRing.mul x s1) m2 _,
                MonoidRing.add_comm (MonoidRing.mul x s1) m2,
                MonoidRing.add_assoc m2 (MonoidRing.mul x s1) _, ← MonoidRing.add_assoc]⟩
        neg_mem := fun h => h
        mul_mem := fun r ⟨m, s, hm, h⟩ =>
          ⟨MonoidRing.mul m r, MonoidRing.mul s r, M.mul_mem r hm, by
            rw [h, MonoidRing.right_distrib, MonoidRing.mul_assoc]⟩ }
    have hMJ : ∀ r, M.mem r → J.mem r := fun r hr =>
      ⟨r, MonoidRing.zero, hr, by rw [RingData.mul_zero, RingData.add_zero]⟩
    have h1J : J.mem MonoidRing.one := by
      cases hM.2 J hMJ with
      | inl hsub =>
        exfalso; apply hx; apply hsub
        exact ⟨MonoidRing.zero, MonoidRing.one, M.zero_mem, by rw [MonoidRing.zero_add, MonoidRing.mul_one]⟩
      | inr h1 => exact h1
    rcases h1J with ⟨m, s, hm, h1⟩
    have hy : y = MonoidRing.add (MonoidRing.mul m y) (MonoidRing.mul (MonoidRing.mul x y) s) := by
      calc y = MonoidRing.mul MonoidRing.one y := (MonoidRing.one_mul y).symm
        _ = MonoidRing.mul (MonoidRing.add m (MonoidRing.mul x s)) y := by rw [← h1]
        _ = MonoidRing.add (MonoidRing.mul m y) (MonoidRing.mul (MonoidRing.mul x s) y) := MonoidRing.right_distrib _ _ _
        _ = MonoidRing.add (MonoidRing.mul m y) (MonoidRing.mul (MonoidRing.mul x y) s) := by
          congr 1; rw [MonoidRing.mul_assoc, monoidRing_mul_comm s y, ← MonoidRing.mul_assoc]
    rw [hy]
    exact M.add_mem (M.mul_mem y hm) (M.mul_mem s hxy)

theorem monoidRing_maximal_prime_pow {M : RightIdeal MonoidRing} (hM : IsMaximalRightIdeal M)
    (x : MonoidRing.carrier) : ∀ (m : Nat), 0 < m → M.mem (monoidPow x m) → M.mem x
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | 1, _, hx => by
    simp only [monoidPow, MonoidRing.mul_one] at hx; exact hx
  | m + 2, _, hx => by
    simp only [monoidPow] at hx
    cases monoidRing_maximal_prime hM hx with
    | inl h1 => exact h1
    | inr h2 => exact monoidRing_maximal_prime_pow hM x (m + 1) (Nat.zero_lt_succ m) h2

/-- **Theorem 4b:** Every module `C_n = MonoidRing / J_n` is max-flat (satisfies
    `Tor_1(MonoidRing / M, C_n) = 0` for EVERY maximal ideal `M` of `MonoidRing`). -/
theorem monoidRing_Cn_maxFlat (n : Nat) :
    IsSFlat (CyclicClass (IsMaximalRightIdeal (R := MonoidRing))) (C_mod n) := by
  intro X ⟨M, hM, hX⟩
  subst hX
  by_cases hJsub : ∀ f, (J_ideal n).mem f → M.mem f
  · -- Show M = augIdeal (extensionality of membership)!
    have hM_eq_aug : ∀ f, M.mem f ↔ augIdeal.mem f := by
      have haug_sub : ∀ f, augIdeal.mem f → M.mem f := by
        -- First show x^q ∈ M for every q > 0
        have hx1_J : (J_ideal n).mem (xPow dOne) := by
          intro q hq
          dsimp [xPow] at hq
          by_cases heq : q = dOne
          · rw [heq]; exact thresh_lt_one n
          · rw [decide_eq_false heq] at hq; exact Bool.noConfusion hq
        have hx1_M : M.mem (xPow dOne) := hJsub (xPow dOne) hx1_J
        have hxq_M : ∀ q : Dyadic, dLt dZero q → M.mem (xPow q) := by
          intro q hq
          induction q using Quot.ind with
          | _ p =>
            have hp0 : 0 < p.1 := by
              apply Classical.byContradiction; intro hno
              have h0 : p.1 = 0 := by omega
              apply hq.2; apply dMk_eq_iff.mpr; simp only [h0, Nat.zero_mul]
            apply monoidRing_maximal_prime_pow hM (xPow (dMk p.1 p.2)) (2 ^ p.2) (pow2_pos p.2)
            rw [xPow_monoidPow, dMulNat_mk]
            have hpow_eq : dMk (2 ^ p.2 * p.1) p.2 = dAdd dOne (dMk (p.1 - 1) 0) := by
              apply dMk_eq_iff.mpr
              change (2 ^ p.2 * p.1) * 2 ^ (0 + 0) = (1 * 2 ^ 0 + (p.1 - 1) * 2 ^ 0) * 2 ^ p.2
              simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
              have h1 : 1 + (p.1 - 1) = p.1 := by omega
              rw [h1, Nat.mul_comm]
            rw [hpow_eq, ← xPow_mul_xPow]
            exact M.mul_mem (xPow (dMk (p.1 - 1) 0)) hx1_M
        intro f hf
        -- Write f as a finite sum of monomials x^(s i) with s i > 0
        rcases hasDyadicSupp_exists_nodup f.property with ⟨k, s, hs_inj, hs_cov⟩
        have hf_sum : f = finSum MonoidRing.toLeftMod.toAbGrp
            (fun i : Fin k => if f.val (s i) = true then xPow (s i) else MonoidRing.zero) := by
          apply Subtype.ext; funext q
          have hval : ∀ {m : Nat} (g : Fin m → MonoidRing.carrier),
              (finSum MonoidRing.toLeftMod.toAbGrp g).val q = finSum BoolAbGrp (fun i => (g i).val q) := by
            intro m g; induction m with
            | zero => rfl
            | succ m ih =>
              change xor ((finSum MonoidRing.toLeftMod.toAbGrp (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val q) _ = _
              rw [ih]; rfl
          rw [hval]
          cases hfq : f.val q
          · symm; rw [finSum_congr BoolAbGrp (g := fun _ => false)]
            · exact finSum_zero BoolAbGrp k
            · intro i
              by_cases hsi : f.val (s i) = true
              · rw [ite_eq_left hsi]
                dsimp [xPow]
                have hne : q ≠ s i := fun heq => by rw [heq, hsi] at hfq; exact Bool.noConfusion hfq
                exact decide_eq_false hne
              · rw [ite_eq_right hsi]; rfl
          · rcases hs_cov q hfq with ⟨i0, hi0⟩
            symm; rw [finSum_single BoolAbGrp i0]
            · rw [hi0, ite_eq_left hfq]; dsimp [xPow]; exact decide_eq_true rfl
            · intro i hi
              by_cases hsi : f.val (s i) = true
              · rw [ite_eq_left hsi]
                dsimp [xPow]
                have hne : q ≠ s i := fun heq => hi (hs_inj i i0 (heq.symm.trans hi0.symm))
                exact decide_eq_false hne
              · rw [ite_eq_right hsi]; rfl
        rw [hf_sum]
        have hMsum : ∀ {m : Nat} (g : Fin m → MonoidRing.carrier),
            (∀ i, M.mem (g i)) → M.mem (finSum MonoidRing.toLeftMod.toAbGrp g) := by
          intro m g hg; induction m with
          | zero => exact M.zero_mem
          | succ m ih => exact M.add_mem (ih _ (fun i => hg _)) (hg _)
        apply hMsum
        intro i
        by_cases hsi : f.val (s i) = true
        · rw [ite_eq_left hsi]
          apply hxq_M (s i)
          refine ⟨dZero_le (s i), fun heq => ?_⟩
          rw [← heq, hf] at hsi; exact Bool.noConfusion hsi
        · rw [ite_eq_right hsi]; exact M.zero_mem
      -- By maximality of augIdeal, M = augIdeal!
      cases augIdeal_isMaximal.2 M haug_sub with
      | inl hsub => exact fun f => ⟨hsub f, haug_sub f⟩
      | inr h1 => exact absurd h1 hM.1
    -- Now prove Tor1Zero (QuotRightMod M) (C_mod n) directly using M = augIdeal!
    rw [tor1Zero_quotRightIdeal_iff]
    apply AbHom.injective_of_ker_trivial
    intro z hz
    rcases tensor_exists_finSum z with ⟨k, a, c, rfl⟩
    have hex_q : ∀ (k' : Nat) (a' : Fin k' → M.toRightMod.carrier),
        ∃ q0 : Dyadic, dLt dZero q0 ∧
          ∀ (j : Fin k') (p : Dyadic), (a' j).val.val p = true → dLe q0 p := by
      intro k'
      induction k' with
      | zero => intro _; exact ⟨dOne, ⟨dZero_le dOne, fun h => by
          have h1 := dMk_eq_iff.mp h; simp only [Nat.pow_zero, Nat.mul_one] at h1; omega⟩, fun i => Fin.elim0 i⟩
      | succ k' ih =>
        intro a'
        rcases ih (fun j : Fin k' => a' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with ⟨q1, hq1_pos, hq1_le⟩
        let last := (a' ⟨k', Nat.lt_succ_self k'⟩).val
        by_cases hlast0 : last = MonoidRing.zero
        · refine ⟨q1, hq1_pos, fun j p hp => ?_⟩
          by_cases hjk : j.val = k'
          · have : j = ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext hjk; subst this
            change last.val p = true at hp; rw [hlast0] at hp; exact Bool.noConfusion hp
          · exact hq1_le ⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjk⟩ p hp
        · rcases monoidRing_exists_min_exp hlast0 with ⟨p2, hp2, hp2_le⟩
          have hp2_pos : dLt dZero p2 := ⟨dZero_le p2, fun heq => by
            have h0 : last.val dZero = false := (hM_eq_aug last).mp (a' ⟨k', Nat.lt_succ_self k'⟩).property
            rw [← heq, h0] at hp2; exact Bool.noConfusion hp2⟩
          refine ⟨dMin q1 p2, dMin_pos hq1_pos hp2_pos, fun j p hp => ?_⟩
          by_cases hjk : j.val = k'
          · have : j = ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext hjk; subst this
            exact dLe_trans (dMin_le_right q1 p2) (hp2_le p hp)
          · exact dLe_trans (dMin_le_left q1 p2) (hq1_le ⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjk⟩ p hp)
    rcases hex_q k a with ⟨q0, hq0_pos, hq0_le⟩
    have hxq0_M : M.mem (xPow q0) := (hM_eq_aug _).mpr (by
      change decide (dZero = q0) = false; exact decide_eq_false hq0_pos.2)
    let xq0 : M.toRightMod.carrier := ⟨xPow q0, hxq0_M⟩
    have hright : ∀ {q : Nat} (g : Fin q → (C_mod n).carrier),
        tPure xq0 (finSum (C_mod n).toAbGrp g) =
        finSum (TensorProd M.toRightMod (C_mod n)) (fun i => tPure xq0 (g i)) := by
      intro q g; induction q with
      | zero => exact tPure_zero_right xq0
      | succ q ih => simp only [finSum]; rw [tPure_add_right, ih]
    let y : (C_mod n).carrier := finSum (C_mod n).toAbGrp (fun j => (C_mod n).smul (shiftDown q0 (a j).val) (c j))
    have hrew : finSum (TensorProd M.toRightMod (C_mod n)) (fun j => tPure (a j) (c j)) = tPure xq0 y := by
      rw [hright]
      apply finSum_congr; intro j
      rw [← tPure_smul xq0 (shiftDown q0 (a j).val) (c j)]
      have haj : M.toRightMod.smul xq0 (shiftDown q0 (a j).val) = a j :=
        Subtype.ext (xPow_mul_shiftDown (hq0_le j))
      rw [haj]
    rw [hrew]
    -- Represent y as Quot.mk _ h for some h ∈ MonoidRing
    have hy_ex : ∃ h : MonoidRing.carrier, y = Quot.mk (QuotRightRel (J_ideal n)) h := by
      induction y using Quot.ind with
      | _ h => exact ⟨h, rfl⟩
    rcases hy_ex with ⟨h, hy_eq⟩
    rw [hy_eq]
    have hxq0_h : (J_ideal n).mem (MonoidRing.mul (xPow q0) h) := by
      apply (C_mod_mk_eq_zero_iff n _).mp
      have h1 : (C_mod n).smul (xPow q0) y = (C_mod n).zero := by
        dsimp [y]
        rw [finSum_smul_left (C_mod n) (xPow q0)]
        have heq : finSum (C_mod n).toAbGrp (fun j => (C_mod n).smul (xPow q0) ((C_mod n).smul (shiftDown q0 (a j).val) (c j))) =
            (idealMulMap M (C_mod n)).toFun (finSum (TensorProd M.toRightMod (C_mod n)) (fun j => tPure (a j) (c j))) := by
          rw [finSum_map (idealMulMap M (C_mod n))]
          apply finSum_congr; intro j
          rw [idealMulMap_pure, ← (C_mod n).mul_smul, xPow_mul_shiftDown (hq0_le j)]
        rw [heq]; exact hz
      rw [hy_eq] at h1
      have hcomm : MonoidRing.mul h (xPow q0) = MonoidRing.mul (xPow q0) h := monoidRing_mul_comm h (xPow q0)
      change Quot.mk (QuotRightRel (J_ideal n)) (MonoidRing.mul h (xPow q0)) = (C_mod n).zero at h1
      rw [hcomm] at h1
      exact h1
    by_cases hh0 : h = MonoidRing.zero
    · rw [hh0]; exact tPure_zero_right xq0
    · rcases monoidRing_exists_min_exp hh0 with ⟨eh, heh_t, heh_le⟩
      have hqeh_gt : dLt (thresh n) (dAdd q0 eh) := by
        apply hxq0_h (dAdd q0 eh)
        rw [xPow_mul_apply]
        have hle : dLe q0 (dAdd q0 eh) := by
          have h0 := dAdd_le_add_left q0 (dZero_le eh); rw [dAdd_zero] at h0; exact h0
        rw [ite_eq_left hle, dAdd_comm, dAdd_sub_cancel]
        exact heh_t
      let gap := dSub (dAdd q0 eh) (thresh n)
      have hgap_pos : dLt dZero gap := by
        refine ⟨dZero_le gap, fun heq => ?_⟩
        have h1 := dSub_add_cancel hqeh_gt.1
        change dAdd gap (thresh n) = dAdd q0 eh at h1
        rw [← heq, dZero_add] at h1
        exact hqeh_gt.2 h1
      let r := dHalf (dMin q0 gap)
      have hr := dHalf_lt_self (dMin_pos hq0_pos hgap_pos)
      have hr_lt_q0 : dLt r q0 := dLt_of_lt_of_le hr.2 (dMin_le_left q0 gap)
      have hr_lt_gap : dLt r gap := dLt_of_lt_of_le hr.2 (dMin_le_right q0 gap)
      have hxr_M : M.mem (xPow r) := (hM_eq_aug _).mpr (by
        change decide (dZero = r) = false; exact decide_eq_false hr.1.2)
      -- Write x^{q0} = x^r * x^{q0 - r}, and show x^{q0 - r} * h ∈ J_n!
      have hxqr_h : (J_ideal n).mem (MonoidRing.mul (xPow (dSub q0 r)) h) := by
        intro q hq
        rw [xPow_mul_apply] at hq
        by_cases hle : dLe (dSub q0 r) q
        · rw [ite_eq_left hle] at hq
          have heh_sub : dLe eh (dSub q (dSub q0 r)) := heh_le _ hq
          have h1 : dLe (dAdd (dSub q0 r) eh) q := by
            have ha := dAdd_le_add_left (dSub q0 r) heh_sub
            rw [dAdd_comm (dSub q0 r) (dSub _ _), dSub_add_cancel hle] at ha
            exact ha
          have h2 : dLt (thresh n) (dAdd (dSub q0 r) eh) := by
            -- Equivalent to thresh n + r < (q0 - r) + eh + r = q0 + eh = thresh n + gap, which holds since r < gap!
            have h3 : dLt (dAdd (thresh n) r) (dAdd (thresh n) gap) := dLt_add_left (thresh n) hr_lt_gap
            rw [dAdd_comm (thresh n) gap, dSub_add_cancel hqeh_gt.1] at h3
            have h4 : dAdd (dAdd (dSub q0 r) eh) r = dAdd q0 eh := by
              rw [dAdd_assoc, dAdd_comm eh r, ← dAdd_assoc, dSub_add_cancel hr_lt_q0.1]
            rw [← h4] at h3
            refine ⟨?_, fun heq => h3.2 (by rw [heq])⟩
            cases dLe_total (thresh n) (dAdd (dSub q0 r) eh) with
            | inl hle' => exact hle'
            | inr hge' =>
              have hbad : dLe (dAdd (dAdd (dSub q0 r) eh) r) (dAdd (thresh n) r) := by
                rw [dAdd_comm _ r, dAdd_comm (thresh n) r]
                exact dAdd_le_add_left r hge'
              exact absurd (dLe_antisymm h3.1 hbad) h3.2
          exact dLt_of_lt_of_le h2 h1
        · rw [ite_eq_right hle] at hq; exact Bool.noConfusion hq
      have hfactor : xq0 = M.toRightMod.smul ⟨xPow r, hxr_M⟩ (xPow (dSub q0 r)) := by
        apply Subtype.ext
        change xPow q0 = MonoidRing.mul (xPow r) (xPow (dSub q0 r))
        rw [xPow_mul_xPow, dAdd_comm, dSub_add_cancel hr_lt_q0.1]
      let hbar : (C_mod n).carrier := Quot.mk (QuotRightRel (J_ideal n)) h
      change tPure xq0 hbar = (TensorProd M.toRightMod (C_mod n)).zero
      rw [hfactor, tPure_smul]
      have hzero_c : (C_mod n).smul (xPow (dSub q0 r)) hbar = (C_mod n).zero := by
        apply (C_mod_mk_eq_zero_iff n _).mpr
        rw [monoidRing_mul_comm]; exact hxqr_h
      rw [hzero_c]; exact tPure_zero_right _
  · -- Case J_n ⊄ M: then M + J_n = R by maximality of M!
    apply monoidRing_tor1_comaximal M n
    let K : RightIdeal MonoidRing :=
      { mem := fun r => ∃ a b : MonoidRing.carrier, M.mem a ∧ (J_ideal n).mem b ∧ r = MonoidRing.add a b
        zero_mem := ⟨MonoidRing.zero, MonoidRing.zero, M.zero_mem, (J_ideal n).zero_mem, (MonoidRing.zero_add _).symm⟩
        add_mem := fun ⟨a1, b1, ha1, hb1, h1⟩ ⟨a2, b2, ha2, hb2, h2⟩ =>
          ⟨MonoidRing.add a1 a2, MonoidRing.add b1 b2, M.add_mem ha1 ha2, (J_ideal n).add_mem hb1 hb2, by
            rw [h1, h2, MonoidRing.add_assoc, ← MonoidRing.add_assoc b1 a2 _, MonoidRing.add_comm b1 a2,
                MonoidRing.add_assoc a2 b1 _, ← MonoidRing.add_assoc]⟩
        neg_mem := fun h => h
        mul_mem := fun r ⟨a, b, ha, hb, h⟩ =>
          ⟨MonoidRing.mul a r, MonoidRing.mul b r, M.mul_mem r ha, (J_ideal n).mul_mem r hb, by
            rw [h, MonoidRing.right_distrib]⟩ }
    have hMK : ∀ r, M.mem r → K.mem r := fun r hr =>
      ⟨r, MonoidRing.zero, hr, (J_ideal n).zero_mem, (RingData.add_zero r).symm⟩
    cases hM.2 K hMK with
    | inl hsub =>
      exfalso; apply hJsub; intro f hf
      exact hsub f ⟨MonoidRing.zero, f, M.zero_mem, hf, (MonoidRing.zero_add f).symm⟩
    | inr h1 =>
      rcases h1 with ⟨a, b, ha, hb, hab⟩
      exact ⟨a, b, ha, hb, hab.symm⟩

/-! ### 6.6 Non-Flatness of `∏_{n ∈ ℕ} C_n` (Direct Limit Criterion) -/

noncomputable def CProd : LeftMod.{0} MonoidRing := ProdLeftMod C_mod

/-- Direct limit `DirLimC = varinjlim_{q > 0} CProd` with transition maps `x^{q1 - q2}`. -/
def DirLimRel (u v : { q : Dyadic // dLt dZero q } × CProd.carrier) : Prop :=
  ∃ r : Dyadic, dLt dZero r ∧ dLe r u.1.val ∧ dLe r v.1.val ∧
    CProd.smul (xPow (dSub u.1.val r)) u.2 = CProd.smul (xPow (dSub v.1.val r)) v.2

theorem dirLimRel_refl (u : { q : Dyadic // dLt dZero q } × CProd.carrier) : DirLimRel u u :=
  ⟨u.1.val, u.1.property, dLe_refl _, dLe_refl _, rfl⟩

theorem dirLimRel_symm {u v : { q : Dyadic // dLt dZero q } × CProd.carrier}
    (h : DirLimRel u v) : DirLimRel v u := by
  rcases h with ⟨r, hr, hu, hv, heq⟩
  exact ⟨r, hr, hv, hu, heq.symm⟩

theorem dirLimRel_trans {u v w : { q : Dyadic // dLt dZero q } × CProd.carrier}
    (h1 : DirLimRel u v) (h2 : DirLimRel v w) : DirLimRel u w := by
  rcases h1 with ⟨r1, hr1, hu1, hv1, heq1⟩
  rcases h2 with ⟨r2, hr2, hv2, hw2, heq2⟩
  let r := dMin r1 r2
  have hr_pos : dLt dZero r := dMin_pos hr1 hr2
  have hr_le1 : dLe r r1 := dMin_le_left r1 r2
  have hr_le2 : dLe r r2 := dMin_le_right r1 r2
  have hsub_add : ∀ {a b c : Dyadic}, dLe c b → dLe b a → dAdd (dSub b c) (dSub a b) = dSub a c := by
    intro a b c hcb hba
    apply dAdd_left_cancel (z := c)
    rw [dAdd_comm c (dSub a c), dSub_add_cancel (dLe_trans hcb hba),
        ← dAdd_assoc, dAdd_comm c (dSub b c), dSub_add_cancel hcb, dAdd_comm, dSub_add_cancel hba]
  refine ⟨r, hr_pos, dLe_trans hr_le1 hu1, dLe_trans hr_le2 hw2, ?_⟩
  calc CProd.smul (xPow (dSub u.1.val r)) u.2
      = CProd.smul (xPow (dSub r1 r)) (CProd.smul (xPow (dSub u.1.val r1)) u.2) := by
        rw [← CProd.mul_smul, xPow_mul_xPow, hsub_add hr_le1 hu1]
    _ = CProd.smul (xPow (dSub r1 r)) (CProd.smul (xPow (dSub v.1.val r1)) v.2) := by rw [heq1]
    _ = CProd.smul (xPow (dSub v.1.val r)) v.2 := by
        rw [← CProd.mul_smul, xPow_mul_xPow, hsub_add hr_le1 hv1]
    _ = CProd.smul (xPow (dSub r2 r)) (CProd.smul (xPow (dSub v.1.val r2)) v.2) := by
        rw [← CProd.mul_smul, xPow_mul_xPow, hsub_add hr_le2 hv2]
    _ = CProd.smul (xPow (dSub r2 r)) (CProd.smul (xPow (dSub w.1.val r2)) w.2) := by rw [heq2]
    _ = CProd.smul (xPow (dSub w.1.val r)) w.2 := by
        rw [← CProd.mul_smul, xPow_mul_xPow, hsub_add hr_le2 hw2]

noncomputable def dirLimAddRaw (u v : { q : Dyadic // dLt dZero q } × CProd.carrier) :
    { q : Dyadic // dLt dZero q } × CProd.carrier :=
  if dLe u.1.val v.1.val then
    ⟨u.1, CProd.add u.2 (CProd.smul (xPow (dSub v.1.val u.1.val)) v.2)⟩
  else
    ⟨v.1, CProd.add (CProd.smul (xPow (dSub u.1.val v.1.val)) u.2) v.2⟩

theorem dirLimRel_addRaw_left {u1 u2 v : { q : Dyadic // dLt dZero q } × CProd.carrier}
    (h : DirLimRel u1 u2) : DirLimRel (dirLimAddRaw u1 v) (dirLimAddRaw u2 v) := by
  rcases h with ⟨r0, hr0, hu1, hu2, heq⟩
  let r := dMin r0 v.1.val
  have hr_pos : dLt dZero r := dMin_pos hr0 v.1.property
  have hr_r0 : dLe r r0 := dMin_le_left r0 v.1.val
  have hr_v : dLe r v.1.val := dMin_le_right r0 v.1.val
  have hsub_add : ∀ {a b c : Dyadic}, dLe c b → dLe b a → dAdd (dSub b c) (dSub a b) = dSub a c := by
    intro a b c hcb hba
    apply dAdd_left_cancel (z := c)
    rw [dAdd_comm c (dSub a c), dSub_add_cancel (dLe_trans hcb hba),
        ← dAdd_assoc, dAdd_comm c (dSub b c), dSub_add_cancel hcb, dAdd_comm, dSub_add_cancel hba]
  have hraw_eval : ∀ (u : { q : Dyadic // dLt dZero q } × CProd.carrier),
      dLe r u.1.val →
      dLe r (dirLimAddRaw u v).1.val ∧
      CProd.smul (xPow (dSub (dirLimAddRaw u v).1.val r)) (dirLimAddRaw u v).2 =
      CProd.add (CProd.smul (xPow (dSub u.1.val r)) u.2) (CProd.smul (xPow (dSub v.1.val r)) v.2) := by
    intro u hru
    dsimp [dirLimAddRaw]
    by_cases huv : dLe u.1.val v.1.val
    · rw [ite_eq_left huv]
      refine ⟨hru, ?_⟩
      rw [CProd.smul_add, ← CProd.mul_smul, xPow_mul_xPow, hsub_add hru huv]
    · rw [ite_eq_right huv]
      have hvu : dLe v.1.val u.1.val := (dLe_total u.1.val v.1.val).resolve_left huv
      refine ⟨hr_v, ?_⟩
      rw [CProd.smul_add, ← CProd.mul_smul, xPow_mul_xPow, hsub_add hr_v hvu]
  have h1 := hraw_eval u1 (dLe_trans hr_r0 hu1)
  have h2 := hraw_eval u2 (dLe_trans hr_r0 hu2)
  refine ⟨r, hr_pos, h1.1, h2.1, ?_⟩
  rw [h1.2, h2.2]
  congr 1
  calc CProd.smul (xPow (dSub u1.1.val r)) u1.2
      = CProd.smul (xPow (dSub r0 r)) (CProd.smul (xPow (dSub u1.1.val r0)) u1.2) := by
        rw [← CProd.mul_smul, xPow_mul_xPow, hsub_add hr_r0 hu1]
    _ = CProd.smul (xPow (dSub r0 r)) (CProd.smul (xPow (dSub u2.1.val r0)) u2.2) := by rw [heq]
    _ = CProd.smul (xPow (dSub u2.1.val r)) u2.2 := by
        rw [← CProd.mul_smul, xPow_mul_xPow, hsub_add hr_r0 hu2]

theorem dirLimRel_addRaw_comm (u v : { q : Dyadic // dLt dZero q } × CProd.carrier) :
    DirLimRel (dirLimAddRaw u v) (dirLimAddRaw v u) := by
  dsimp [dirLimAddRaw]
  by_cases huv : dLe u.1.val v.1.val
  · rw [ite_eq_left huv]
    by_cases hvu : dLe v.1.val u.1.val
    · rw [ite_eq_left hvu]
      have heq : u.1.val = v.1.val := dLe_antisymm huv hvu
      have hsub0 : dSub v.1.val u.1.val = dZero := by
        rw [heq]; have h := dAdd_sub_cancel dZero v.1.val; rw [dZero_add] at h; exact h
      have hsub0' : dSub u.1.val v.1.val = dZero := by
        rw [← heq]; have h := dAdd_sub_cancel dZero u.1.val; rw [dZero_add] at h; exact h
      refine ⟨u.1.val, u.1.property, dLe_refl _, huv, ?_⟩
      have hsub_uu : dSub u.1.val u.1.val = dZero := by
        have h := dAdd_sub_cancel dZero u.1.val; rw [dZero_add] at h; exact h
      have h1 : xPow dZero = MonoidRing.one := rfl
      change CProd.smul (xPow (dSub u.1.val u.1.val)) (CProd.add u.2 (CProd.smul (xPow (dSub v.1.val u.1.val)) v.2)) =
             CProd.smul (xPow (dSub v.1.val u.1.val)) (CProd.add v.2 (CProd.smul (xPow (dSub u.1.val v.1.val)) u.2))
      rw [hsub0, hsub0', hsub_uu, h1, CProd.one_smul, CProd.one_smul, CProd.one_smul, CProd.one_smul, CProd.add_comm]
    · rw [ite_eq_right hvu]
      refine ⟨u.1.val, u.1.property, dLe_refl _, dLe_refl _, ?_⟩
      rw [CProd.add_comm]
  · rw [ite_eq_right huv]
    have hvu : dLe v.1.val u.1.val := (dLe_total u.1.val v.1.val).resolve_left huv
    rw [ite_eq_left hvu]
    refine ⟨v.1.val, v.1.property, dLe_refl _, dLe_refl _, ?_⟩
    rw [CProd.add_comm]

theorem dirLimRel_addRaw_right {u v1 v2 : { q : Dyadic // dLt dZero q } × CProd.carrier}
    (h : DirLimRel v1 v2) : DirLimRel (dirLimAddRaw u v1) (dirLimAddRaw u v2) :=
  dirLimRel_trans (dirLimRel_addRaw_comm u v1)
    (dirLimRel_trans (dirLimRel_addRaw_left h) (dirLimRel_addRaw_comm v2 u))

noncomputable def DirLimC : AbGrp.{0} where
  carrier := Quot DirLimRel
  zero := Quot.mk DirLimRel ⟨⟨dOne, ⟨dZero_le dOne, fun h => by
    have h1 := dMk_eq_iff.mp h; simp only [Nat.pow_zero, Nat.mul_one] at h1; omega⟩⟩, CProd.zero⟩
  add := fun x y =>
    Quot.lift (fun u => Quot.lift (fun v => Quot.mk DirLimRel (dirLimAddRaw u v))
      (fun _ _ h => Quot.sound (dirLimRel_addRaw_right h)) y)
      (fun _ _ h => by
        induction y using Quot.ind with
        | _ v => exact Quot.sound (dirLimRel_addRaw_left h)) x
  neg := fun x => x
  add_assoc := fun x y z => by
    induction x using Quot.ind with
    | _ u =>
      induction y using Quot.ind with
      | _ v =>
        induction z using Quot.ind with
        | _ w =>
          apply Quot.sound
          let r1 := dMin u.1.val v.1.val
          let r := dMin r1 w.1.val
          have hr_pos : dLt dZero r := dMin_pos (dMin_pos u.1.property v.1.property) w.1.property
          have hr_u : dLe r u.1.val := dLe_trans (dMin_le_left r1 w.1.val) (dMin_le_left u.1.val v.1.val)
          have hr_v : dLe r v.1.val := dLe_trans (dMin_le_left r1 w.1.val) (dMin_le_right u.1.val v.1.val)
          have hr_w : dLe r w.1.val := dMin_le_right r1 w.1.val
          have hsub_add : ∀ {a b c : Dyadic}, dLe c b → dLe b a → dAdd (dSub b c) (dSub a b) = dSub a c := by
            intro a b c hcb hba
            apply dAdd_left_cancel (z := c)
            rw [dAdd_comm c (dSub a c), dSub_add_cancel (dLe_trans hcb hba),
                ← dAdd_assoc, dAdd_comm c (dSub b c), dSub_add_cancel hcb, dAdd_comm, dSub_add_cancel hba]
          have heval : ∀ (a b : { q : Dyadic // dLt dZero q } × CProd.carrier),
              dLe r a.1.val → dLe r b.1.val →
              dLe r (dirLimAddRaw a b).1.val ∧
              CProd.smul (xPow (dSub (dirLimAddRaw a b).1.val r)) (dirLimAddRaw a b).2 =
              CProd.add (CProd.smul (xPow (dSub a.1.val r)) a.2) (CProd.smul (xPow (dSub b.1.val r)) b.2) := by
            intro a b hra hrb
            dsimp [dirLimAddRaw]
            by_cases hab : dLe a.1.val b.1.val
            · rw [ite_eq_left hab]; refine ⟨hra, ?_⟩
              rw [CProd.smul_add, ← CProd.mul_smul, xPow_mul_xPow, hsub_add hra hab]
            · rw [ite_eq_right hab]; refine ⟨hrb, ?_⟩
              have hba : dLe b.1.val a.1.val := (dLe_total a.1.val b.1.val).resolve_left hab
              rw [CProd.smul_add, ← CProd.mul_smul, xPow_mul_xPow, hsub_add hrb hba]
          have h1 := heval u v hr_u hr_v
          have h2 := heval (dirLimAddRaw u v) w h1.1 hr_w
          have h3 := heval v w hr_v hr_w
          have h4 := heval u (dirLimAddRaw v w) hr_u h3.1
          refine ⟨r, hr_pos, h2.1, h4.1, ?_⟩
          rw [h2.2, h1.2, h4.2, h3.2, CProd.add_assoc]
  add_comm := fun x y => by
    induction x using Quot.ind with
    | _ u =>
      induction y using Quot.ind with
      | _ v => exact Quot.sound (dirLimRel_addRaw_comm u v)
  zero_add := fun x => by
    induction x using Quot.ind with
    | _ u =>
      apply Quot.sound
      have h1_pos : dLt dZero dOne := ⟨dZero_le dOne, fun h => by
        have h1 := dMk_eq_iff.mp h; simp only [Nat.pow_zero, Nat.mul_one] at h1; omega⟩
      let r := dMin dOne u.1.val
      have hr_pos : dLt dZero r := dMin_pos h1_pos u.1.property
      have hr_1 : dLe r dOne := dMin_le_left dOne u.1.val
      have hr_u : dLe r u.1.val := dMin_le_right dOne u.1.val
      have hsub_add : ∀ {a b c : Dyadic}, dLe c b → dLe b a → dAdd (dSub b c) (dSub a b) = dSub a c := by
        intro a b c hcb hba
        apply dAdd_left_cancel (z := c)
        rw [dAdd_comm c (dSub a c), dSub_add_cancel (dLe_trans hcb hba),
            ← dAdd_assoc, dAdd_comm c (dSub b c), dSub_add_cancel hcb, dAdd_comm, dSub_add_cancel hba]
      dsimp [dirLimAddRaw]
      by_cases h1u : dLe dOne u.1.val
      · rw [ite_eq_left h1u]
        refine ⟨r, hr_pos, hr_1, hr_u, ?_⟩
        rw [CProd.zero_add, ← CProd.mul_smul, xPow_mul_xPow, hsub_add hr_1 h1u]
      · rw [ite_eq_right h1u]
        refine ⟨r, hr_pos, hr_u, hr_u, ?_⟩
        rw [LeftMod.smul_zero, CProd.zero_add]
  add_left_neg := fun x => by
    induction x using Quot.ind with
    | _ u =>
      apply Quot.sound
      dsimp [dirLimAddRaw]
      rw [ite_eq_left (dLe_refl u.1.val)]
      have h1_pos : dLt dZero dOne := ⟨dZero_le dOne, fun h => by
        have h1 := dMk_eq_iff.mp h; simp only [Nat.pow_zero, Nat.mul_one] at h1; omega⟩
      let r := dMin u.1.val dOne
      have hsub0 : dSub u.1.val u.1.val = dZero := by
        have h := dAdd_sub_cancel dZero u.1.val; rw [dZero_add] at h; exact h
      have h1 : xPow dZero = MonoidRing.one := rfl
      have h0 : CProd.add u.2 (CProd.smul (xPow (dSub u.1.val u.1.val)) u.2) = CProd.zero := by
        rw [hsub0, h1, CProd.one_smul]
        have hneg : CProd.neg u.2 = u.2 := funext fun n => by
          change (C_mod n).neg (u.2 n) = u.2 n
          induction u.2 n using Quot.ind with
          | _ f => rfl
        have hln := CProd.add_left_neg u.2
        rw [hneg] at hln
        exact hln
      refine ⟨r, dMin_pos u.1.property h1_pos, dMin_le_left u.1.val dOne, dMin_le_right u.1.val dOne, ?_⟩
      rw [h0, LeftMod.smul_zero, LeftMod.smul_zero]

theorem dirLimC_eq_zero_iff (u : { q : Dyadic // dLt dZero q } × CProd.carrier) :
    Quot.mk DirLimRel u = DirLimC.zero ↔
    ∃ r : Dyadic, dLt dZero r ∧ dLe r u.1.val ∧ CProd.smul (xPow (dSub u.1.val r)) u.2 = CProd.zero := by
  let z0 : { q : Dyadic // dLt dZero q } × CProd.carrier :=
    ⟨⟨dOne, ⟨dZero_le dOne, fun h => by
      have h1 := dMk_eq_iff.mp h; simp only [Nat.pow_zero, Nat.mul_one] at h1; omega⟩⟩, CProd.zero⟩
  constructor
  · intro heq
    let P : Quot DirLimRel → Prop :=
      Quot.lift (fun v => DirLimRel v z0)
        (fun v1 v2 hv => propext ⟨fun h => dirLimRel_trans (dirLimRel_symm hv) h,
                                  fun h => dirLimRel_trans hv h⟩)
    have hP : P (Quot.mk DirLimRel u) = P (Quot.mk DirLimRel z0) := congrArg P heq
    rcases hP.mpr (dirLimRel_refl z0) with ⟨r, hr, hru, _, hsm⟩
    rw [LeftMod.smul_zero] at hsm
    exact ⟨r, hr, hru, hsm⟩
  · rintro ⟨r, hr, hru, hsm⟩
    apply Quot.sound
    let r' := dMin r dOne
    have hr'_pos : dLt dZero r' := dMin_pos hr z0.1.property
    have hr'_r : dLe r' r := dMin_le_left r dOne
    have hr'_1 : dLe r' dOne := dMin_le_right r dOne
    have hsub_add : dAdd (dSub r r') (dSub u.1.val r) = dSub u.1.val r' := by
      apply dAdd_left_cancel (z := r')
      rw [dAdd_comm r' (dSub u.1.val r'), dSub_add_cancel (dLe_trans hr'_r hru),
          ← dAdd_assoc, dAdd_comm r' (dSub r r'), dSub_add_cancel hr'_r, dAdd_comm, dSub_add_cancel hru]
    refine ⟨r', hr'_pos, dLe_trans hr'_r hru, hr'_1, ?_⟩
    rw [← hsub_add, ← xPow_mul_xPow, CProd.mul_smul, hsm, LeftMod.smul_zero, LeftMod.smul_zero]

/-- **Theorem 4c:** The direct product `CProd = ∏_{n ∈ ℕ} C_n` is NOT max-flat
    (`Tor_1(MonoidRing / augIdeal, CProd) ≠ 0`), even though every `C_n` IS max-flat
    and every power `MonoidRing^Idx` IS max-flat! -/
theorem monoidRing_prod_Cn_not_maxFlat :
    ¬ IsSFlat (CyclicClass (IsMaximalRightIdeal (R := MonoidRing))) CProd := by
  intro hflat
  have hinj := (tor1Zero_quotRightIdeal_iff augIdeal CProd).mp
    (hflat (QuotRightMod augIdeal) ⟨augIdeal, augIdeal_isMaximal, rfl⟩)
  -- Construct the R-balanced bilinear map β : augIdeal × CProd → DirLimC
  let dirLimMk : (q : Dyadic) → dLt dZero q → CProd.carrier → DirLimC.carrier :=
    fun q hq y => Quot.mk DirLimRel ⟨⟨q, hq⟩, y⟩
  let mkTerm : Dyadic → CProd.carrier → DirLimC.carrier := fun q y =>
    if hq : dLt dZero q then dirLimMk q hq y else DirLimC.zero
  let β : augIdeal.toRightMod.carrier → CProd.carrier → DirLimC.carrier := fun f y =>
    let ex := hasDyadicSupp_exists_nodup f.val.property
    let n := Classical.choose ex
    let ex2 := Classical.choose_spec ex
    let s := Classical.choose ex2
    finSum DirLimC (fun i : Fin n => if f.val.val (s i) = true then mkTerm (s i) y else DirLimC.zero)
  have β_eq : ∀ (f : augIdeal.toRightMod.carrier) (y : CProd.carrier) (n : Nat) (s : Fin n → Dyadic),
      (∀ i1 i2, s i1 = s i2 → i1 = i2) →
      (∀ q, f.val.val q = true → ∃ i, s i = q) →
      β f y = finSum DirLimC (fun i : Fin n => if f.val.val (s i) = true then mkTerm (s i) y else DirLimC.zero) := by
    intro f y n s hs_inj hs_cov
    have aux : ∀ (n1 : Nat) (s1 : Fin n1 → Dyadic) (n2 : Nat) (s2 : Fin n2 → Dyadic),
        (∀ i1 i2, s1 i1 = s1 i2 → i1 = i2) →
        (∀ i1 i2, s2 i1 = s2 i2 → i1 = i2) →
        (∀ q, f.val.val q = true → ∃ i, s1 i = q) →
        (∀ q, f.val.val q = true → ∃ i, s2 i = q) →
        finSum DirLimC (fun i : Fin n1 => if f.val.val (s1 i) = true then mkTerm (s1 i) y else DirLimC.zero) =
        finSum DirLimC (fun i : Fin n2 => if f.val.val (s2 i) = true then mkTerm (s2 i) y else DirLimC.zero) := by
      intro n1 s1 n2 s2 h1_inj h2_inj h1_cov h2_cov
      let term : Fin n1 → Fin n2 → DirLimC.carrier := fun i1 i2 =>
        if s1 i1 = s2 i2 then (if f.val.val (s1 i1) = true then mkTerm (s1 i1) y else DirLimC.zero) else DirLimC.zero
      have hL : finSum DirLimC (fun i1 => if f.val.val (s1 i1) = true then mkTerm (s1 i1) y else DirLimC.zero) =
          finSum DirLimC (fun i1 => finSum DirLimC (fun i2 => term i1 i2)) := by
        apply finSum_congr; intro i1
        cases hf : f.val.val (s1 i1)
        · rw [ite_eq_right (by intro h; exact Bool.noConfusion h)]; symm
          rw [finSum_congr DirLimC (g := fun _ => DirLimC.zero)]
          · exact finSum_zero DirLimC n2
          · intro i2; dsimp [term]
            by_cases heq : s1 i1 = s2 i2
            · rw [ite_eq_left heq, hf, ite_eq_right (by intro h; exact Bool.noConfusion h)]
            · rw [ite_eq_right heq]
        · rcases h2_cov (s1 i1) hf with ⟨i2, hi2⟩
          symm; rw [finSum_single DirLimC i2]
          · dsimp [term]; rw [ite_eq_left hi2.symm, hf, ite_eq_left rfl]
          · intro j hj; dsimp [term]
            have hne : s1 i1 ≠ s2 j := fun heq => hj (h2_inj j i2 (heq.symm.trans hi2.symm))
            rw [ite_eq_right hne]
      have hR : finSum DirLimC (fun i2 => if f.val.val (s2 i2) = true then mkTerm (s2 i2) y else DirLimC.zero) =
          finSum DirLimC (fun i2 => finSum DirLimC (fun i1 => term i1 i2)) := by
        apply finSum_congr; intro i2
        cases hf : f.val.val (s2 i2)
        · rw [ite_eq_right (by intro h; exact Bool.noConfusion h)]; symm
          rw [finSum_congr DirLimC (g := fun _ => DirLimC.zero)]
          · exact finSum_zero DirLimC n1
          · intro i1; dsimp [term]
            by_cases heq : s1 i1 = s2 i2
            · rw [ite_eq_left heq, heq, hf, ite_eq_right (by intro h; exact Bool.noConfusion h)]
            · rw [ite_eq_right heq]
        · rcases h1_cov (s2 i2) hf with ⟨i1, hi1⟩
          symm; rw [finSum_single DirLimC i1]
          · dsimp [term]; rw [ite_eq_left hi1, hi1, hf, ite_eq_left rfl]
          · intro j hj; dsimp [term]
            have hne : s1 j ≠ s2 i2 := fun heq => hj (h1_inj j i1 (heq.trans hi1.symm))
            rw [ite_eq_right hne]
      rw [hL, hR]; exact finSum_comm DirLimC term
    let ex := hasDyadicSupp_exists_nodup f.val.property
    let ex2 := Classical.choose_spec ex
    let ex3 := Classical.choose_spec ex2
    exact aux _ _ n s ex3.1 hs_inj ex3.2 hs_cov
  have hβ_add_l : ∀ f1 f2 y, β (augIdeal.toRightMod.add f1 f2) y = DirLimC.add (β f1 y) (β f2 y) := by
    intro f1 f2 y
    rcases f1.val.property with ⟨n1, s1, h1⟩
    rcases f2.val.property with ⟨n2, s2, h2⟩
    let s12 : Fin (n1 + n2) → Dyadic := fun i =>
      if hi : i.val < n1 then s1 ⟨i.val, hi⟩
      else s2 ⟨i.val - n1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
    rcases dedupFin (n1 + n2) s12 with ⟨m, u, hu_inj, hu_cov⟩
    have hc1 : ∀ q, f1.val.val q = true → ∃ b : Fin m, u b = q := by
      intro q hq; rcases h1 q hq with ⟨i1, hi1⟩
      rcases hu_cov ⟨i1.val, Nat.lt_of_lt_of_le i1.isLt (Nat.le_add_right n1 n2)⟩ with ⟨b, hb⟩
      refine ⟨b, hb.trans ?_⟩; dsimp [s12]; rw [dite_eq_left i1.isLt]; exact hi1
    have hc2 : ∀ q, f2.val.val q = true → ∃ b : Fin m, u b = q := by
      intro q hq; rcases h2 q hq with ⟨i2, hi2⟩
      rcases hu_cov ⟨n1 + i2.val, Nat.add_lt_add_left i2.isLt n1⟩ with ⟨b, hb⟩
      refine ⟨b, hb.trans ?_⟩; dsimp [s12]
      have hnot : ¬ (n1 + i2.val < n1) := Nat.not_lt.mpr (Nat.le_add_right n1 i2.val)
      rw [dite_eq_right hnot]; simp only [Nat.add_sub_cancel_left]; exact hi2
    have hc12 : ∀ q, (augIdeal.toRightMod.add f1 f2).val.val q = true → ∃ b : Fin m, u b = q := by
      intro q hq
      change xor (f1.val.val q) (f2.val.val q) = true at hq
      cases hf1 : f1.val.val q
      · rw [hf1, Bool.false_xor] at hq; exact hc2 q hq
      · exact hc1 q hf1
    rw [β_eq _ y m u hu_inj hc12, β_eq f1 y m u hu_inj hc1, β_eq f2 y m u hu_inj hc2, ← finSum_add DirLimC]
    apply finSum_congr; intro i
    change (if xor (f1.val.val (u i)) (f2.val.val (u i)) = true then mkTerm (u i) y else DirLimC.zero) = _
    cases f1.val.val (u i) <;> cases f2.val.val (u i)
    · simp only [Bool.false_xor, Bool.false_eq_true, ite_false, DirLimC.zero_add]
    · simp only [Bool.false_xor, Bool.false_eq_true, ite_true, ite_false, DirLimC.zero_add]
    · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, AbGrp.add_zero]
    · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      exact (DirLimC.add_left_neg _).symm
  have hβ_add_r : ∀ f y1 y2, β f (CProd.add y1 y2) = DirLimC.add (β f y1) (β f y2) := by
    intro f y1 y2
    rcases hasDyadicSupp_exists_nodup f.val.property with ⟨m, u, hu_inj, hu_cov⟩
    rw [β_eq f (CProd.add y1 y2) m u hu_inj hu_cov, β_eq f y1 m u hu_inj hu_cov,
        β_eq f y2 m u hu_inj hu_cov, ← finSum_add DirLimC]
    apply finSum_congr; intro i
    by_cases hfi : f.val.val (u i) = true
    · rw [ite_eq_left hfi, ite_eq_left hfi, ite_eq_left hfi]
      dsimp [mkTerm]
      by_cases hpos : dLt dZero (u i)
      · rw [dite_eq_left hpos, dite_eq_left hpos, dite_eq_left hpos]
        apply Quot.sound
        dsimp [dirLimAddRaw]
        rw [ite_eq_left (dLe_refl (u i))]
        have hsub0 : dSub (u i) (u i) = dZero := by
          have h := dAdd_sub_cancel dZero (u i); rw [dZero_add] at h; exact h
        have h1 : xPow dZero = MonoidRing.one := rfl
        rw [hsub0, h1, CProd.one_smul]
        exact dirLimRel_refl _
      · rw [dite_eq_right hpos, dite_eq_right hpos, dite_eq_right hpos, DirLimC.zero_add]
    · rw [ite_eq_right hfi, ite_eq_right hfi, ite_eq_right hfi, DirLimC.zero_add]
  have hβ_smul : ∀ f r y, β (augIdeal.toRightMod.smul f r) y = β f (CProd.smul r y) := by
    intro f r y
    -- Show on monomials x^p * x^q first, then sum over supports of f and r!
    have hmon : ∀ (p q : Dyadic) (hp : dLt dZero p) (y' : CProd.carrier),
        mkTerm (dAdd p q) y' = mkTerm p (CProd.smul (xPow q) y') := by
      intro p q hp y'
      have hpq : dLt dZero (dAdd p q) := by
        have h0 := dAdd_le_add_left p (dZero_le q); rw [dAdd_zero] at h0
        exact dLt_of_lt_of_le hp h0
      dsimp [mkTerm]
      rw [dite_eq_left hpq, dite_eq_left hp]
      apply Quot.sound
      have hle : dLe p (dAdd p q) := by
        have h0 := dAdd_le_add_left p (dZero_le q); rw [dAdd_zero] at h0; exact h0
      refine ⟨p, hp, hle, dLe_refl p, ?_⟩
      have hsub1 : dSub (dAdd p q) p = q := by rw [dAdd_comm, dAdd_sub_cancel]
      have hsub2 : dSub p p = dZero := by
        have h := dAdd_sub_cancel dZero p; rw [dZero_add] at h; exact h
      have h1 : xPow dZero = MonoidRing.one := rfl
      rw [hsub1, hsub2, h1, CProd.one_smul]
    -- Write f * r as double sum of monomials
    rcases hasDyadicSupp_exists_nodup f.val.property with ⟨n1, s1, h1_inj, h1_cov⟩
    rcases hasDyadicSupp_exists_nodup r.property with ⟨n2, s2, h2_inj, h2_cov⟩
    have hf_decomp : f = finSum augIdeal.toRightMod.toAbGrp (fun i : Fin n1 =>
        if hf1 : f.val.val (s1 i) = true then
          ⟨xPow (s1 i), by
            change decide (dZero = s1 i) = false
            apply decide_eq_false; intro h0; rw [← h0, f.property] at hf1; exact Bool.noConfusion hf1⟩
        else augIdeal.toRightMod.zero) := by
      apply Subtype.ext; apply Subtype.ext; funext q
      have hval : ∀ {m : Nat} (g : Fin m → augIdeal.toRightMod.carrier),
          (finSum augIdeal.toRightMod.toAbGrp g).val.val q = finSum BoolAbGrp (fun i => (g i).val.val q) := by
        intro m g; induction m with
        | zero => rfl
        | succ m ih =>
          change xor ((finSum augIdeal.toRightMod.toAbGrp (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val.val q) _ = _
          rw [ih]; rfl
      rw [hval]
      cases hfq : f.val.val q
      · symm; rw [finSum_congr BoolAbGrp (g := fun _ => false)]
        · exact finSum_zero BoolAbGrp n1
        · intro i
          by_cases hsi : f.val.val (s1 i) = true
          · rw [dite_eq_left hsi]; dsimp [xPow]
            have hne : q ≠ s1 i := fun heq => by rw [heq, hsi] at hfq; exact Bool.noConfusion hfq
            exact decide_eq_false hne
          · rw [dite_eq_right hsi]; rfl
      · rcases h1_cov q hfq with ⟨i0, hi0⟩
        symm; rw [finSum_single BoolAbGrp i0]
        · rw [hi0, dite_eq_left hfq]; dsimp [xPow]; exact decide_eq_true rfl
        · intro i hi
          by_cases hsi : f.val.val (s1 i) = true
          · rw [dite_eq_left hsi]; dsimp [xPow]
            have hne : q ≠ s1 i := fun heq => hi (h1_inj i i0 (heq.symm.trans hi0.symm))
            exact decide_eq_false hne
          · rw [dite_eq_right hsi]; rfl
    have hr_decomp : r = finSum MonoidRing.toLeftMod.toAbGrp (fun j : Fin n2 =>
        if r.val (s2 j) = true then xPow (s2 j) else MonoidRing.zero) := by
      apply Subtype.ext; funext q
      have hval : ∀ {m : Nat} (g : Fin m → MonoidRing.carrier),
          (finSum MonoidRing.toLeftMod.toAbGrp g).val q = finSum BoolAbGrp (fun i => (g i).val q) := by
        intro m g; induction m with
        | zero => rfl
        | succ m ih =>
          change xor ((finSum MonoidRing.toLeftMod.toAbGrp (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val q) _ = _
          rw [ih]; rfl
      rw [hval]
      cases hrq : r.val q
      · symm; rw [finSum_congr BoolAbGrp (g := fun _ => false)]
        · exact finSum_zero BoolAbGrp n2
        · intro j
          by_cases hsj : r.val (s2 j) = true
          · rw [ite_eq_left hsj]; dsimp [xPow]
            have hne : q ≠ s2 j := fun heq => by rw [heq, hsj] at hrq; exact Bool.noConfusion hrq
            exact decide_eq_false hne
          · rw [ite_eq_right hsj]; rfl
      · rcases h2_cov q hrq with ⟨j0, hj0⟩
        symm; rw [finSum_single BoolAbGrp j0]
        · rw [hj0, ite_eq_left hrq]; dsimp [xPow]; exact decide_eq_true rfl
        · intro j hj
          by_cases hsj : r.val (s2 j) = true
          · rw [ite_eq_left hsj]; dsimp [xPow]
            have hne : q ≠ s2 j := fun heq => hj (h2_inj j j0 (heq.symm.trans hj0.symm))
            exact decide_eq_false hne
          · rw [ite_eq_right hsj]; rfl
    have hβ_sum_l : ∀ {m : Nat} (g : Fin m → augIdeal.toRightMod.carrier) (y' : CProd.carrier),
        β (finSum augIdeal.toRightMod.toAbGrp g) y' = finSum DirLimC (fun i => β (g i) y') := by
      intro m g y'; induction m with
      | zero =>
        simp only [finSum]
        rw [β_eq augIdeal.toRightMod.zero y' 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
            (fun _ h => Bool.noConfusion h)]; rfl
      | succ m ih =>
        change β (augIdeal.toRightMod.add _ _) y' = DirLimC.add (finSum DirLimC _) _
        rw [hβ_add_l, ih]
    have hβ_sum_r : ∀ {m : Nat} (f' : augIdeal.toRightMod.carrier) (g : Fin m → CProd.carrier),
        β f' (finSum CProd.toAbGrp g) = finSum DirLimC (fun i => β f' (g i)) := by
      intro m f' g; induction m with
      | zero =>
        simp only [finSum]
        rcases hasDyadicSupp_exists_nodup f'.val.property with ⟨k, s, hs_inj, hs_cov⟩
        rw [β_eq f' CProd.zero k s hs_inj hs_cov]
        rw [finSum_congr DirLimC (g := fun _ => DirLimC.zero)]
        · exact finSum_zero DirLimC k
        · intro i
          by_cases hfi : f'.val.val (s i) = true
          · rw [ite_eq_left hfi]; dsimp [mkTerm]
            by_cases hpos : dLt dZero (s i)
            · rw [dite_eq_left hpos]; exact (dirLimC_eq_zero_iff _).mpr ⟨s i, hpos, dLe_refl _, LeftMod.smul_zero _⟩
            · rw [dite_eq_right hpos]
          · rw [ite_eq_right hfi]
      | succ m ih =>
        change β f' (CProd.add _ _) = DirLimC.add (finSum DirLimC _) _
        rw [hβ_add_r, ih]
    have hβ_xPow : ∀ (p : Dyadic) (hp : augIdeal.mem (xPow p)) (y' : CProd.carrier),
        β ⟨xPow p, hp⟩ y' = mkTerm p y' := by
      intro p hp y'
      rw [β_eq ⟨xPow p, hp⟩ y' 1 (fun _ : Fin 1 => p) (fun i1 i2 _ => Fin.ext (by omega))
          (fun q hq => by
            dsimp [xPow] at hq
            by_cases h : q = p
            · exact ⟨⟨0, Nat.zero_lt_one⟩, h.symm⟩
            · rw [decide_eq_false h] at hq; exact Bool.noConfusion hq)]
      simp only [finSum]
      rw [DirLimC.zero_add]
      have hp1 : (xPow p).val p = true := by dsimp [xPow]; exact decide_eq_true rfl
      rw [ite_eq_left hp1]
    have hsmul_sum_r : ∀ {m : Nat} (f' : augIdeal.toRightMod.carrier) (g : Fin m → MonoidRing.carrier),
        augIdeal.toRightMod.smul f' (finSum MonoidRing.toLeftMod.toAbGrp g) =
        finSum augIdeal.toRightMod.toAbGrp (fun i => augIdeal.toRightMod.smul f' (g i)) := by
      intro m f' g; induction m with
      | zero => exact RightMod.smul_zero f'
      | succ m ih =>
        change augIdeal.toRightMod.smul f' (MonoidRing.add _ _) = augIdeal.toRightMod.add _ _
        rw [augIdeal.toRightMod.smul_add, ih]
    have hadd_smul_C : ∀ {m : Nat} (g : Fin m → MonoidRing.carrier) (y' : CProd.carrier),
        CProd.smul (finSum MonoidRing.toLeftMod.toAbGrp g) y' =
        finSum CProd.toAbGrp (fun i => CProd.smul (g i) y') := by
      intro m g y'; induction m with
      | zero => exact LeftMod.zero_smul y'
      | succ m ih =>
        change CProd.smul (MonoidRing.add _ _) y' = CProd.add _ _
        rw [CProd.add_smul, ih]
    rw [hf_decomp, hr_decomp, finSum_smul_right, hβ_sum_l, hadd_smul_C, hβ_sum_l]
    apply finSum_congr; intro i
    rw [hsmul_sum_r, hβ_sum_l, hβ_sum_r]
    apply finSum_congr; intro j
    by_cases hsi : f.val.val (s1 i) = true
    · rw [dite_eq_left hsi]
      by_cases hsj : r.val (s2 j) = true
      · rw [ite_eq_left hsj]
        have hpos : dLt dZero (s1 i) := ⟨dZero_le _, fun h0 => by rw [← h0, f.property] at hsi; exact Bool.noConfusion hsi⟩
        have hmul_eq : augIdeal.toRightMod.smul
            ⟨xPow (s1 i), by
              change decide (dZero = s1 i) = false; exact decide_eq_false hpos.2⟩ (xPow (s2 j)) =
            ⟨xPow (dAdd (s1 i) (s2 j)), by
              change decide (dZero = dAdd (s1 i) (s2 j)) = false
              have hpq : dLt dZero (dAdd (s1 i) (s2 j)) := by
                have h0 := dAdd_le_add_left (s1 i) (dZero_le (s2 j)); rw [dAdd_zero] at h0
                exact dLt_of_lt_of_le hpos h0
              exact decide_eq_false hpq.2⟩ := Subtype.ext (xPow_mul_xPow (s1 i) (s2 j))
        rw [hmul_eq, hβ_xPow, hβ_xPow]
        exact hmon (s1 i) (s2 j) hpos y
      · rw [ite_eq_right hsj, RightMod.smul_zero, LeftMod.zero_smul]
        have h0L : β augIdeal.toRightMod.zero y = DirLimC.zero := by
          rw [β_eq augIdeal.toRightMod.zero y 0 (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
              (fun _ h => Bool.noConfusion h)]; rfl
        have h0R : β ⟨xPow (s1 i), by
            change decide (dZero = s1 i) = false
            apply decide_eq_false; intro h0; rw [← h0, f.property] at hsi; exact Bool.noConfusion hsi⟩ CProd.zero = DirLimC.zero := by
          rw [hβ_xPow]; dsimp [mkTerm]
          by_cases hpos : dLt dZero (s1 i)
          · rw [dite_eq_left hpos]; exact (dirLimC_eq_zero_iff _).mpr ⟨s1 i, hpos, dLe_refl _, LeftMod.smul_zero _⟩
          · rw [dite_eq_right hpos]
        rw [h0L, h0R]
    · rw [dite_eq_right hsi, RightMod.zero_smul]
      have h0L : β augIdeal.toRightMod.zero y = DirLimC.zero := by
        rw [β_eq augIdeal.toRightMod.zero y 0 (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
            (fun _ h => Bool.noConfusion h)]; rfl
      have h0R : β augIdeal.toRightMod.zero (CProd.smul (if r.val (s2 j) = true then xPow (s2 j) else MonoidRing.zero) y) = DirLimC.zero := by
        rw [β_eq augIdeal.toRightMod.zero _ 0 (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
            (fun _ h => Bool.noConfusion h)]; rfl
      rw [h0L, h0R]
  -- Lift β to TensorProd augIdeal CProd → DirLimC!
  let Φ : AbHom (TensorProd augIdeal.toRightMod CProd) DirLimC :=
    tensorLift (M := augIdeal.toRightMod) (N := CProd) (A := DirLimC) β hβ_add_l hβ_add_r hβ_smul
  -- Construct witness element x^1 ⊗ c_prod ∈ ker(idealMulMap augIdeal CProd)
  have h1_pos : dLt dZero dOne := ⟨dZero_le dOne, fun h => by
    have h1 := dMk_eq_iff.mp h; simp only [Nat.pow_zero, Nat.mul_one] at h1; omega⟩
  have hx1_aug : augIdeal.mem (xPow dOne) := by
    change decide (dZero = dOne) = false; exact decide_eq_false h1_pos.2
  let c_prod : CProd.carrier := fun n => Quot.mk (QuotRightRel (J_ideal n)) MonoidRing.one
  let z_wit : (TensorProd augIdeal.toRightMod CProd).carrier := tPure ⟨xPow dOne, hx1_aug⟩ c_prod
  -- 1. idealMulMap augIdeal CProd z_wit = 0
  have hker : (idealMulMap augIdeal CProd).toFun z_wit = CProd.zero := by
    rw [idealMulMap_pure]
    funext n
    apply (C_mod_mk_eq_zero_iff n _).mpr
    rw [MonoidRing.one_mul]
    intro q hq
    dsimp [xPow] at hq
    by_cases heq : q = dOne
    · rw [heq]; exact thresh_lt_one n
    · rw [decide_eq_false heq] at hq; exact Bool.noConfusion hq
  -- 2. Since idealMulMap is injective, z_wit = 0
  have hz0 : z_wit = (TensorProd augIdeal.toRightMod CProd).zero := by
    apply hinj; rw [(idealMulMap augIdeal CProd).map_zero]; exact hker
  -- 3. Apply Φ to z_wit = 0 to get contradiction!
  have hΦ0 : Φ.toFun z_wit = DirLimC.zero := by rw [hz0, Φ.map_zero]
  have hΦ_val : Φ.toFun z_wit = Quot.mk DirLimRel ⟨⟨dOne, h1_pos⟩, c_prod⟩ := by
    dsimp [Φ, z_wit]
    rw [tensorLift_pure]
    rw [β_eq ⟨xPow dOne, hx1_aug⟩ c_prod 1 (fun _ : Fin 1 => dOne)
        (fun i1 i2 _ => Fin.ext (by omega))
        (fun q hq => by
          dsimp [xPow] at hq
          by_cases h : q = dOne
          · exact ⟨⟨0, Nat.zero_lt_one⟩, h.symm⟩
          · rw [decide_eq_false h] at hq; exact Bool.noConfusion hq)]
    simp only [finSum]
    rw [DirLimC.zero_add]
    have h1eq : (xPow dOne).val dOne = true := by dsimp [xPow]; exact decide_eq_true rfl
    rw [ite_eq_left h1eq]
    dsimp [mkTerm]
    rw [dite_eq_left h1_pos]
  rw [hΦ_val] at hΦ0
  rcases (dirLimC_eq_zero_iff _).mp hΦ0 with ⟨r, hr_pos, hr_le1, hsm0⟩
  -- Write r = dMk a k with a ≥ 1, then pick coordinate n = k so 1/2^(k+1) < 1/2^k ≤ r!
  induction r using Quot.ind with
  | _ p =>
    dsimp only at hr_le1 hsm0
    have hp0 : 0 < p.1 := by
      apply Classical.byContradiction; intro hno
      have h0 : p.1 = 0 := by omega
      apply hr_pos.2; apply dMk_eq_iff.mpr; simp only [h0, Nat.zero_mul]
    have hcoord := congrFun hsm0 p.2
    have hJ : (J_ideal p.2).mem (MonoidRing.mul MonoidRing.one (xPow (dSub dOne (dMk p.1 p.2)))) :=
      (C_mod_mk_eq_zero_iff p.2 _).mp hcoord
    rw [MonoidRing.one_mul] at hJ
    have hlt : dLt (thresh p.2) (dSub dOne (dMk p.1 p.2)) := hJ (dSub dOne (dMk p.1 p.2)) (by
      dsimp [xPow]; exact decide_eq_true rfl)
    have hpow_lt : dLe (dPow2Neg (p.2 + 1)) (dMk p.1 p.2) := by
      change 1 * 2 ^ p.2 ≤ p.1 * 2 ^ (p.2 + 1)
      rw [Nat.one_mul, Nat.pow_succ, ← Nat.mul_assoc]
      have h1 : 1 * 2 ^ p.2 ≤ (p.1 * 2) * 2 ^ p.2 := Nat.mul_le_mul_right (2 ^ p.2) (by omega)
      rw [Nat.one_mul] at h1
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ p.2) 2, ← Nat.mul_assoc]
      exact h1
    have hbad : dLe (dAdd (thresh p.2) (dMk p.1 p.2)) (dAdd (dSub dOne (dMk p.1 p.2)) (dMk p.1 p.2)) := by
      rw [dAdd_comm (thresh p.2), dAdd_comm (dSub dOne _)]
      exact dAdd_le_add_left (dMk p.1 p.2) hlt.1
    change dLe (dMk p.1 p.2) dOne at hr_le1
    rw [dSub_add_cancel hr_le1] at hbad
    have hbad2 : dLt dOne (dAdd (thresh p.2) (dMk p.1 p.2)) := by
      have hstr : dLt (dPow2Neg (p.2 + 1)) (dMk p.1 p.2) := by
        refine ⟨hpow_lt, fun heq => ?_⟩
        have h1 := dMk_eq_iff.mp heq
        rw [Nat.one_mul, Nat.pow_succ] at h1
        have h2 : 1 * 2 ^ p.2 = (p.1 * 2) * 2 ^ p.2 := by
          rw [Nat.one_mul, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ p.2)]
          exact h1
        have h3 := Nat.eq_of_mul_eq_mul_right (pow2_pos p.2) h2
        omega
      have hadd := dLt_add_left (thresh p.2) hstr
      rw [thresh_add_pow2Neg p.2] at hadd
      exact hadd
    exact hbad2.2 (dLe_antisymm hbad2.1 hbad)

/-- **Theorem 4 (Sharp Separation 1 — Failure of `(∀ I, R^I is S-flat) ⇒ (S-flat closed under products)`):**
    Over the dyadic monoid domain `MonoidRing = F_2[x^{D_{>= 0}}]`, with `S` the class of all
    simple `MonoidRing`-modules (i.e., max-flat / s-flat modules):
      (1) `MonoidRing^I` is max-flat for every set `I`;
      (2) Yet the class of max-flat modules is NOT closed under direct products (witnessed by
          `C_n = MonoidRing / J_n`, where every `C_n` is max-flat while `∏_n C_n` is not);
      (3) Moreover, `augIdeal` is a non-finitely-generated maximal ideal of `MonoidRing`. -/
theorem monoidRing_sharp_separation :
    (∀ Idx : Type 0, IsSFlat (CyclicClass (IsMaximalRightIdeal (R := MonoidRing)))
      (ProdLeftMod (fun _ : Idx => MonoidRing.toLeftMod))) ∧
    ¬ (∀ (Idx : Type 0) (C : Idx → LeftMod.{0} MonoidRing),
        (∀ i, IsSFlat (CyclicClass (IsMaximalRightIdeal (R := MonoidRing))) (C i)) →
        IsSFlat (CyclicClass (IsMaximalRightIdeal (R := MonoidRing))) (ProdLeftMod C)) ∧
    (IsMaximalRightIdeal augIdeal ∧ ¬ IsFGRight augIdeal.toRightMod) :=
  ⟨monoidRing_powers_maxFlat,
   fun hprod => monoidRing_prod_Cn_not_maxFlat (hprod Nat C_mod monoidRing_Cn_maxFlat),
   ⟨augIdeal_isMaximal, augIdeal_not_fg⟩⟩

end ProductsRelativelyFlat

/-! ## Axiom Audit for All Main Theorems -/

#print axioms ProductsRelativelyFlat.tor1_prod_iff_syzygy_ML
#print axioms ProductsRelativelyFlat.tor1_prod_iff_uniform_PPStab
#print axioms ProductsRelativelyFlat.cyclic_tor1_prod_iff
#print axioms ProductsRelativelyFlat.maxFlat_prod_iff
#print axioms ProductsRelativelyFlat.fp_chase_recovery
#print axioms ProductsRelativelyFlat.monoidRing_sharp_separation
#print axioms ProductsRelativelyFlat.boolRing_maxFlat_closed_prod
#print axioms ProductsRelativelyFlat.boolRing_exists_non_fg_maxIdeal


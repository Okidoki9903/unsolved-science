/-
  Complete Negative Resolution of Question 29 (`q:universal`) from:
    I. Kaygorodov, C. Martín González, and A. Viruel,
    "Evolution algebras: a survey of results and a list of open problems",
    arXiv:2610.22248 (October 2026).

  Verbatim statement of Question 29 (`q:universal`):
    "Is the category of (perfect) evolution k-algebras algebraically universal
     in the sense of Pultr and Trnková? Is there at least a full embedding of
     the category of graphs into it?"

  Answer: NO to both questions, over every field k, for both the category
  Evo_k of all evolution k-algebras and the full subcategory PerfEvo_k of
  perfect evolution k-algebras (and in fact for any full subcategory of
  k-algebras).

  We formalize:
    1. Master categorical obstructions for any full subcategory of k-algebras:
       (a) Empty hom-set obstruction (every hom-set of k-algebras contains the
           zero homomorphism).
       (b) Rigid-object obstruction (a k-algebra has unique endomorphism iff it
           is the zero algebra, which has unique morphism to every k-algebra).
    2. Complete negative answer to the full-embedding question for all four
       standard categories of graphs:
         - SGra (simple loopless undirected graphs),
         - Gra = Rel(2) (Pultr-Trnková directed graphs allowing loops),
         - DiGra (loopless directed graphs),
         - ReflGra (reflexive graphs, where every hom-set is non-empty).
    3. Complete negative answer to algebraic universality in the sense of
       Pultr and Trnková (no full embedding of the category Alg(1) of unary
       universal algebras).
    4. Two structural strengthenings ruling out natural workarounds:
       (a) Non-zero homomorphisms of perfect evolution k-algebras are not closed
           under composition (explicit 1-dim and 2-dim perfect evolution
           algebras over any field k).
       (b) For any simple k-algebra A (finite- or infinite-dimensional), every
           non-zero endomorphism is injective and hence left-cancellative; thus
           even the 2-element idempotent monoid {1, z} (z^2 = z) cannot be
           realized as End(A) \ {0}.

  Standalone pure Lean 4 (v4.36.0), Init-only, zero external imports,
  standard axioms only.
-/

namespace EvolutionAlgebraUniversality

universe u v

/-! ## Section 1: Fields and k-Algebras -/

structure FieldStruct (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  one_ne_zero : one ≠ zero
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace FieldStruct

variable {K : Type u} (F : FieldStruct K)

theorem add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem neg_add (a : K) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

theorem add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h1 : F.add (F.neg a) (F.add a b) = F.add (F.neg a) (F.add a c) :=
    congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.add_zero, F.add_zero]
  exact F.add_left_cancel h

theorem zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

end FieldStruct

structure KAlgebra (K : Type u) (F : FieldStruct K) where
  Carrier : Type v
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : K → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  one_smul : ∀ x, smul F.one x = x
  mul_smul : ∀ a b x, smul (F.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (F.add a b) x = add (smul a x) (smul b x)
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  add_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  smul_mul : ∀ a x y, mul (smul a x) y = smul a (mul x y)
  mul_smul_right : ∀ a x y, mul x (smul a y) = smul a (mul x y)

namespace KAlgebra

variable {K : Type u} {F : FieldStruct K} (A : KAlgebra.{u, v} K F)

theorem add_zero (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

theorem neg_add (x : A.Carrier) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg]

theorem add_left_cancel {x y z : A.Carrier} (h : A.add x y = A.add x z) : y = z := by
  have h1 : A.add (A.neg x) (A.add x y) = A.add (A.neg x) (A.add x z) :=
    congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add, A.zero_add, A.zero_add] at h1
  exact h1

theorem smul_zero (a : K) : A.smul a A.zero = A.zero := by
  have h : A.add (A.smul a A.zero) (A.smul a A.zero) = A.add (A.smul a A.zero) A.zero := by
    rw [← A.smul_add, A.add_zero, A.add_zero]
  exact A.add_left_cancel h

theorem zero_smul (x : A.Carrier) : A.smul F.zero x = A.zero := by
  have h : A.add (A.smul F.zero x) (A.smul F.zero x) = A.add (A.smul F.zero x) A.zero := by
    rw [← A.add_smul, F.add_zero, A.add_zero]
  exact A.add_left_cancel h

theorem mul_zero (x : A.Carrier) : A.mul x A.zero = A.zero := by
  have h : A.add (A.mul x A.zero) (A.mul x A.zero) = A.add (A.mul x A.zero) A.zero := by
    rw [← A.mul_add, A.add_zero, A.add_zero]
  exact A.add_left_cancel h

theorem zero_mul (x : A.Carrier) : A.mul A.zero x = A.zero := by
  have h : A.add (A.mul A.zero x) (A.mul A.zero x) = A.add (A.mul A.zero x) A.zero := by
    rw [← A.add_mul, A.add_zero, A.add_zero]
  exact A.add_left_cancel h

theorem neg_eq_neg_one_smul (x : A.Carrier) : A.neg x = A.smul (F.neg F.one) x := by
  apply A.add_left_cancel (x := x)
  rw [A.add_neg]
  have h1 : A.add x (A.smul (F.neg F.one) x) = A.add (A.smul F.one x) (A.smul (F.neg F.one) x) := by
    rw [A.one_smul]
  rw [h1, ← A.add_smul, F.add_neg, A.zero_smul]

end KAlgebra

structure AlgHom {K : Type u} {F : FieldStruct K} (A B : KAlgebra.{u, v} K F) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (A.smul a x) = B.smul a (toFun x)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

namespace AlgHom

variable {K : Type u} {F : FieldStruct K}

theorem ext {A B : KAlgebra.{u, v} K F} {f g : AlgHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  have hf : _ = _ := funext h
  cases hf
  rfl

def id (A : KAlgebra.{u, v} K F) : AlgHom A A where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_mul := fun _ _ => rfl

def comp {A B C : KAlgebra.{u, v} K F} (g : AlgHom B C) (f : AlgHom A B) : AlgHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun a x => by rw [f.map_smul, g.map_smul]
  map_mul := fun x y => by rw [f.map_mul, g.map_mul]

def zero (A B : KAlgebra.{u, v} K F) : AlgHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl
  map_add := fun _ _ => (B.zero_add B.zero).symm
  map_smul := fun a _ => (B.smul_zero a).symm
  map_mul := fun _ _ => (B.zero_mul B.zero).symm

theorem map_neg {A B : KAlgebra.{u, v} K F} (f : AlgHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  rw [A.neg_eq_neg_one_smul, B.neg_eq_neg_one_smul, f.map_smul]

theorem id_comp {A B : KAlgebra.{u, v} K F} (f : AlgHom A B) : comp (id B) f = f := by
  apply ext; intro _; rfl

theorem comp_id {A B : KAlgebra.{u, v} K F} (f : AlgHom A B) : comp f (id A) = f := by
  apply ext; intro _; rfl

theorem comp_assoc {A B C D : KAlgebra.{u, v} K F}
    (h : AlgHom C D) (g : AlgHom B C) (f : AlgHom A B) :
    comp (comp h g) f = comp h (comp g f) := by
  apply ext; intro _; rfl

theorem zero_comp {A B C : KAlgebra.{u, v} K F} (f : AlgHom A B) :
    comp (zero B C) f = zero A C := by
  apply ext; intro _; rfl

theorem comp_zero {A B C : KAlgebra.{u, v} K F} (g : AlgHom B C) :
    comp g (zero A B) = zero A C := by
  apply ext; intro _; exact g.map_zero

theorem id_ne_zero_of_nontrivial {A : KAlgebra.{u, v} K F} (x : A.Carrier) (hx : x ≠ A.zero) :
    id A ≠ zero A A := by
  intro h
  have h1 : (id A).toFun x = (zero A A).toFun x := congrArg (fun φ => φ.toFun x) h
  exact hx h1

theorem eq_of_trivial_dom {A B : KAlgebra.{u, v} K F} (hA : ∀ x : A.Carrier, x = A.zero)
    (f g : AlgHom A B) : f = g := by
  apply ext
  intro x
  rw [hA x, f.map_zero, g.map_zero]

end AlgHom

/-! ## Section 2: Evolution Algebras and Perfect Evolution Algebras -/

def evalLinComb {K : Type u} {F : FieldStruct K} {A : KAlgebra.{u, v} K F} {I : Type v}
    (e : I → A.Carrier) : List (I × K) → A.Carrier
  | [] => A.zero
  | (i, c) :: rest => A.add (A.smul c (e i)) (evalLinComb e rest)

def DistinctKeys {I : Type v} {K : Type u} : List (I × K) → Prop
  | [] => True
  | (i, _) :: rest => (∀ p ∈ rest, p.1 ≠ i) ∧ DistinctKeys rest

def AllZeroCoeffs {I : Type v} {K : Type u} (F : FieldStruct K) : List (I × K) → Prop
  | [] => True
  | (_, c) :: rest => c = F.zero ∧ AllZeroCoeffs F rest

/-- An evolution k-algebra is a k-algebra possessing a natural basis
    `{e_i}_{i ∈ I}` with `e_i * e_j = 0` for all `i ≠ j`. -/
def IsEvolutionAlgebra {K : Type u} {F : FieldStruct K} (A : KAlgebra.{u, v} K F) : Prop :=
  ∃ (I : Type v) (e : I → A.Carrier),
    (∀ i j, i ≠ j → A.mul (e i) (e j) = A.zero) ∧
    (∀ x : A.Carrier, ∃ l : List (I × K), DistinctKeys l ∧ evalLinComb e l = x) ∧
    (∀ l : List (I × K), DistinctKeys l → evalLinComb e l = A.zero → AllZeroCoeffs F l)

def evalProdSum {K : Type u} {F : FieldStruct K} (A : KAlgebra.{u, v} K F) :
    List (A.Carrier × A.Carrier) → A.Carrier
  | [] => A.zero
  | (x, y) :: rest => A.add (A.mul x y) (evalProdSum A rest)

/-- A k-algebra A is perfect if A^2 = A (every element is a finite sum of products). -/
def IsPerfect {K : Type u} {F : FieldStruct K} (A : KAlgebra.{u, v} K F) : Prop :=
  ∀ x : A.Carrier, ∃ l : List (A.Carrier × A.Carrier), evalProdSum A l = x

def IsPerfectEvolutionAlgebra {K : Type u} {F : FieldStruct K} (A : KAlgebra.{u, v} K F) : Prop :=
  IsEvolutionAlgebra.{u, v} A ∧ IsPerfect.{u, v} A

/-! ## Section 3: Categories, Full Embeddings, and Master Obstructions -/

structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

structure FullFaithfulFunctor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)
  faithful : ∀ {X Y} {f g : C.Hom X Y}, map f = map g → f = g
  full : ∀ {X Y} (h : D.Hom (obj X) (obj Y)), ∃ f : C.Hom X Y, map f = h

/-- Any full subcategory of k-algebras defined by a predicate `P`. -/
def FullSubAlgCat (K : Type u) (F : FieldStruct K) (P : KAlgebra.{u, v} K F → Prop) : Cat where
  Obj := { A : KAlgebra.{u, v} K F // P A }
  Hom := fun A B => AlgHom A.1 B.1
  id := fun A => AlgHom.id A.1
  comp := fun g f => AlgHom.comp g f
  id_comp := fun f => AlgHom.id_comp f
  comp_id := fun f => AlgHom.comp_id f
  comp_assoc := fun h g f => AlgHom.comp_assoc h g f

/-- The category Evo_k of all evolution k-algebras. -/
def EvoCat (K : Type u) (F : FieldStruct K) : Cat :=
  FullSubAlgCat.{u, v} K F IsEvolutionAlgebra.{u, v}

/-- The category PerfEvo_k of all perfect evolution k-algebras. -/
def PerfEvoCat (K : Type u) (F : FieldStruct K) : Cat :=
  FullSubAlgCat.{u, v} K F IsPerfectEvolutionAlgebra.{u, v}

/-- Master Obstruction 1: No category containing an empty hom-set can be fully
    embedded into any full subcategory of k-algebras, because every hom-set of
    k-algebras contains the zero homomorphism. -/
theorem no_full_embedding_if_empty_hom
    {K : Type u} {F : FieldStruct K} {P : KAlgebra.{u, v} K F → Prop}
    {C : Cat} (X Y : C.Obj) (hempty : C.Hom X Y → False) :
    FullFaithfulFunctor C (FullSubAlgCat.{u, v} K F P) → False := by
  intro Φ
  have hfull := Φ.full (X := X) (Y := Y) (AlgHom.zero (Φ.obj X).1 (Φ.obj Y).1)
  cases hfull with
  | intro f _ => exact hempty f

/-- Master Obstruction 2: No category containing a rigid object X (unique
    endomorphism) with at least two distinct morphisms into some object Y
    can be fully embedded into any full subcategory of k-algebras.
    This rules out even categories where all hom-sets are non-empty (such as
    reflexive graphs ReflGra or unary universal algebras Alg(1)). -/
theorem no_full_embedding_if_rigid_with_two_homs
    {K : Type u} {F : FieldStruct K} {P : KAlgebra.{u, v} K F → Prop}
    {C : Cat} (X Y : C.Obj)
    (hRigid : ∀ f g : C.Hom X X, f = g)
    (h1 h2 : C.Hom X Y) (hne : h1 ≠ h2) :
    FullFaithfulFunctor C (FullSubAlgCat.{u, v} K F P) → False := by
  intro Φ
  have hTriv : ∀ x : (Φ.obj X).1.Carrier, x = (Φ.obj X).1.zero := by
    intro x
    by_cases hx : x = (Φ.obj X).1.zero
    · exact hx
    · exfalso
      have hneAlg : AlgHom.id (Φ.obj X).1 ≠ AlgHom.zero (Φ.obj X).1 (Φ.obj X).1 :=
        AlgHom.id_ne_zero_of_nontrivial x hx
      have hfull0 := Φ.full (X := X) (Y := X) (AlgHom.zero (Φ.obj X).1 (Φ.obj X).1)
      cases hfull0 with
      | intro f0 hf0 =>
        have hEq : C.id X = f0 := hRigid (C.id X) f0
        have hMapEq : Φ.map (C.id X) = Φ.map f0 := congrArg Φ.map hEq
        rw [Φ.map_id X, hf0] at hMapEq
        exact hneAlg hMapEq
  have hMapEq : Φ.map h1 = Φ.map h2 :=
    AlgHom.eq_of_trivial_dom hTriv (Φ.map h1) (Φ.map h2)
  exact hne (Φ.faithful hMapEq)

/-! ## Section 4: Concrete Graph Categories and Universal Algebra Categories -/

/-! ### 4.1 Simple (loopless undirected) graphs SGra -/

structure SimpleGraph where
  V : Type
  Adj : V → V → Prop
  irrefl : ∀ v, ¬ Adj v v
  symm : ∀ u v, Adj u v → Adj v u

structure SimpleGraphHom (G H : SimpleGraph) where
  toFun : G.V → H.V
  map_adj : ∀ u v, G.Adj u v → H.Adj (toFun u) (toFun v)

theorem SimpleGraphHom.ext {G H : SimpleGraph} {f g : SimpleGraphHom G H}
    (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g; have hf := funext h; cases hf; rfl

def SimpleGraphCat : Cat where
  Obj := SimpleGraph
  Hom := SimpleGraphHom
  id := fun _ => ⟨fun v => v, fun _ _ h => h⟩
  comp := fun g f => ⟨fun v => g.toFun (f.toFun v), fun u v h => g.map_adj _ _ (f.map_adj u v h)⟩
  id_comp := fun _ => SimpleGraphHom.ext (fun _ => rfl)
  comp_id := fun _ => SimpleGraphHom.ext (fun _ => rfl)
  comp_assoc := fun _ _ _ => SimpleGraphHom.ext (fun _ => rfl)

def K3 : SimpleGraph where
  V := Fin 3
  Adj := fun u v => u ≠ v
  irrefl := fun _ h => h rfl
  symm := fun _ _ h => h.symm

def K2 : SimpleGraph where
  V := Fin 2
  Adj := fun u v => u ≠ v
  irrefl := fun _ h => h rfl
  symm := fun _ _ h => h.symm

theorem no_hom_K3_K2 : SimpleGraphHom K3 K2 → False := by
  intro f
  have h01 : f.toFun ⟨0, by decide⟩ ≠ f.toFun ⟨1, by decide⟩ :=
    f.map_adj ⟨0, by decide⟩ ⟨1, by decide⟩ (fun h => by cases h)
  have h02 : f.toFun ⟨0, by decide⟩ ≠ f.toFun ⟨2, by decide⟩ :=
    f.map_adj ⟨0, by decide⟩ ⟨2, by decide⟩ (fun h => by cases h)
  have h12 : f.toFun ⟨1, by decide⟩ ≠ f.toFun ⟨2, by decide⟩ :=
    f.map_adj ⟨1, by decide⟩ ⟨2, by decide⟩ (fun h => by cases h)
  have fin2_trich : ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    omega
  rcases fin2_trich (f.toFun ⟨0, by decide⟩) (f.toFun ⟨1, by decide⟩) (f.toFun ⟨2, by decide⟩) with
    h | h | h
  · exact h01 h
  · exact h02 h
  · exact h12 h

/-! ### 4.2 Directed graphs allowing loops Gra = Rel(2) (Pultr-Trnková) -/

structure RelGraph where
  V : Type
  Edge : V → V → Prop

structure RelGraphHom (G H : RelGraph) where
  toFun : G.V → H.V
  map_edge : ∀ u v, G.Edge u v → H.Edge (toFun u) (toFun v)

theorem RelGraphHom.ext {G H : RelGraph} {f g : RelGraphHom G H}
    (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g; have hf := funext h; cases hf; rfl

def RelGraphCat : Cat where
  Obj := RelGraph
  Hom := RelGraphHom
  id := fun _ => ⟨fun v => v, fun _ _ h => h⟩
  comp := fun g f => ⟨fun v => g.toFun (f.toFun v), fun u v h => g.map_edge _ _ (f.map_edge u v h)⟩
  id_comp := fun _ => RelGraphHom.ext (fun _ => rfl)
  comp_id := fun _ => RelGraphHom.ext (fun _ => rfl)
  comp_assoc := fun _ _ _ => RelGraphHom.ext (fun _ => rfl)

def L1 : RelGraph where
  V := Unit
  Edge := fun _ _ => True

def E1 : RelGraph where
  V := Unit
  Edge := fun _ _ => False

theorem no_hom_L1_E1 : RelGraphHom L1 E1 → False := by
  intro f
  exact f.map_edge () () trivial

/-! ### 4.3 Loopless directed graphs DiGra -/

structure DiGraph where
  V : Type
  Edge : V → V → Prop
  irrefl : ∀ v, ¬ Edge v v

structure DiGraphHom (G H : DiGraph) where
  toFun : G.V → H.V
  map_edge : ∀ u v, G.Edge u v → H.Edge (toFun u) (toFun v)

theorem DiGraphHom.ext {G H : DiGraph} {f g : DiGraphHom G H}
    (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g; have hf := funext h; cases hf; rfl

def DiGraphCat : Cat where
  Obj := DiGraph
  Hom := DiGraphHom
  id := fun _ => ⟨fun v => v, fun _ _ h => h⟩
  comp := fun g f => ⟨fun v => g.toFun (f.toFun v), fun u v h => g.map_edge _ _ (f.map_edge u v h)⟩
  id_comp := fun _ => DiGraphHom.ext (fun _ => rfl)
  comp_id := fun _ => DiGraphHom.ext (fun _ => rfl)
  comp_assoc := fun _ _ _ => DiGraphHom.ext (fun _ => rfl)

def DirEdge2 : DiGraph where
  V := Bool
  Edge := fun u v => u = false ∧ v = true
  irrefl := fun _ ⟨h1, h2⟩ => by rw [h1] at h2; cases h2

def EmptyDiGraph1 : DiGraph where
  V := Unit
  Edge := fun _ _ => False
  irrefl := fun _ h => h

theorem no_hom_DirEdge2_EmptyDiGraph1 : DiGraphHom DirEdge2 EmptyDiGraph1 → False := by
  intro f
  exact f.map_edge false true ⟨rfl, rfl⟩

/-! ### 4.4 Reflexive graphs ReflGra (all hom-sets non-empty!) -/

structure ReflGraph where
  V : Type
  Edge : V → V → Prop
  refl : ∀ v, Edge v v

structure ReflGraphHom (G H : ReflGraph) where
  toFun : G.V → H.V
  map_edge : ∀ u v, G.Edge u v → H.Edge (toFun u) (toFun v)

theorem ReflGraphHom.ext {G H : ReflGraph} {f g : ReflGraphHom G H}
    (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g; have hf := funext h; cases hf; rfl

def ReflGraphCat : Cat where
  Obj := ReflGraph
  Hom := ReflGraphHom
  id := fun _ => ⟨fun v => v, fun _ _ h => h⟩
  comp := fun g f => ⟨fun v => g.toFun (f.toFun v), fun u v h => g.map_edge _ _ (f.map_edge u v h)⟩
  id_comp := fun _ => ReflGraphHom.ext (fun _ => rfl)
  comp_id := fun _ => ReflGraphHom.ext (fun _ => rfl)
  comp_assoc := fun _ _ _ => ReflGraphHom.ext (fun _ => rfl)

def R1 : ReflGraph where
  V := Unit
  Edge := fun _ _ => True
  refl := fun _ => trivial

def R2 : ReflGraph where
  V := Bool
  Edge := fun u v => u = v
  refl := fun _ => rfl

def reflHomFalse : ReflGraphHom R1 R2 := ⟨fun _ => false, fun _ _ _ => rfl⟩
def reflHomTrue : ReflGraphHom R1 R2 := ⟨fun _ => true, fun _ _ _ => rfl⟩

theorem R1_rigid (f g : ReflGraphHom R1 R1) : f = g := by
  apply ReflGraphHom.ext
  intro u
  cases f.toFun u
  cases g.toFun u
  rfl

theorem reflHomFalse_ne_True : reflHomFalse ≠ reflHomTrue := by
  intro h
  have h1 : reflHomFalse.toFun () = reflHomTrue.toFun () :=
    congrArg (fun φ => φ.toFun ()) h
  cases h1

/-! ### 4.5 Universal algebras of type (1): Alg(1) -/

structure UnaryAlg where
  Carrier : Type
  op : Carrier → Carrier

structure UnaryAlgHom (A B : UnaryAlg) where
  toFun : A.Carrier → B.Carrier
  map_op : ∀ x, toFun (A.op x) = B.op (toFun x)

theorem UnaryAlgHom.ext {A B : UnaryAlg} {f g : UnaryAlgHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; have hf := funext h; cases hf; rfl

def UnaryAlgCat : Cat where
  Obj := UnaryAlg
  Hom := UnaryAlgHom
  id := fun _ => ⟨fun x => x, fun _ => rfl⟩
  comp := fun g f => ⟨fun x => g.toFun (f.toFun x), fun x => by rw [f.map_op, g.map_op]⟩
  id_comp := fun _ => UnaryAlgHom.ext (fun _ => rfl)
  comp_id := fun _ => UnaryAlgHom.ext (fun _ => rfl)
  comp_assoc := fun _ _ _ => UnaryAlgHom.ext (fun _ => rfl)

def U1 : UnaryAlg := ⟨Unit, fun _ => ()⟩
def U2 : UnaryAlg := ⟨Bool, fun b => b⟩

def unaryHomFalse : UnaryAlgHom U1 U2 := ⟨fun _ => false, fun _ => rfl⟩
def unaryHomTrue : UnaryAlgHom U1 U2 := ⟨fun _ => true, fun _ => rfl⟩

theorem U1_rigid (f g : UnaryAlgHom U1 U1) : f = g := by
  apply UnaryAlgHom.ext
  intro u
  cases f.toFun u
  cases g.toFun u
  rfl

theorem unaryHomFalse_ne_True : unaryHomFalse ≠ unaryHomTrue := by
  intro h
  have h1 : unaryHomFalse.toFun () = unaryHomTrue.toFun () :=
    congrArg (fun φ => φ.toFun ()) h
  cases h1

/-! ## Section 5: Complete Negative Resolution of Question 29 (`q:universal`) -/

/-- No full embedding of simple graphs SGra into Evo_k. -/
theorem question29_no_full_embedding_SGra_evo
    (K : Type u) (F : FieldStruct K) :
    FullFaithfulFunctor SimpleGraphCat (EvoCat.{u, v} K F) → False :=
  no_full_embedding_if_empty_hom K3 K2 no_hom_K3_K2

/-- No full embedding of simple graphs SGra into PerfEvo_k. -/
theorem question29_no_full_embedding_SGra_perf_evo
    (K : Type u) (F : FieldStruct K) :
    FullFaithfulFunctor SimpleGraphCat (PerfEvoCat.{u, v} K F) → False :=
  no_full_embedding_if_empty_hom K3 K2 no_hom_K3_K2

/-- No full embedding of Pultr-Trnková graphs Gra = Rel(2) into Evo_k. -/
theorem question29_no_full_embedding_Gra_evo
    (K : Type u) (F : FieldStruct K) :
    FullFaithfulFunctor RelGraphCat (EvoCat.{u, v} K F) → False :=
  no_full_embedding_if_empty_hom L1 E1 no_hom_L1_E1

/-- No full embedding of Pultr-Trnková graphs Gra = Rel(2) into PerfEvo_k. -/
theorem question29_no_full_embedding_Gra_perf_evo
    (K : Type u) (F : FieldStruct K) :
    FullFaithfulFunctor RelGraphCat (PerfEvoCat.{u, v} K F) → False :=
  no_full_embedding_if_empty_hom L1 E1 no_hom_L1_E1

/-- No full embedding of loopless digraphs DiGra into Evo_k. -/
theorem question29_no_full_embedding_DiGra_evo
    (K : Type u) (F : FieldStruct K) :
    FullFaithfulFunctor DiGraphCat (EvoCat.{u, v} K F) → False :=
  no_full_embedding_if_empty_hom DirEdge2 EmptyDiGraph1 no_hom_DirEdge2_EmptyDiGraph1

/-- No full embedding of loopless digraphs DiGra into PerfEvo_k. -/
theorem question29_no_full_embedding_DiGra_perf_evo
    (K : Type u) (F : FieldStruct K) :
    FullFaithfulFunctor DiGraphCat (PerfEvoCat.{u, v} K F) → False :=
  no_full_embedding_if_empty_hom DirEdge2 EmptyDiGraph1 no_hom_DirEdge2_EmptyDiGraph1

/-- Even for reflexive graphs ReflGra (where every hom-set is non-empty),
    no full embedding into Evo_k exists. -/
theorem question29_no_full_embedding_ReflGra_evo
    (K : Type u) (F : FieldStruct K) :
    FullFaithfulFunctor ReflGraphCat (EvoCat.{u, v} K F) → False :=
  no_full_embedding_if_rigid_with_two_homs R1 R2 R1_rigid
    reflHomFalse reflHomTrue reflHomFalse_ne_True

/-- Even for reflexive graphs ReflGra (where every hom-set is non-empty),
    no full embedding into PerfEvo_k exists. -/
theorem question29_no_full_embedding_ReflGra_perf_evo
    (K : Type u) (F : FieldStruct K) :
    FullFaithfulFunctor ReflGraphCat (PerfEvoCat.{u, v} K F) → False :=
  no_full_embedding_if_rigid_with_two_homs R1 R2 R1_rigid
    reflHomFalse reflHomTrue reflHomFalse_ne_True

/-- Evo_k is not algebraically universal in the sense of Pultr and Trnková:
    there is no full embedding of the category Alg(1) of unary algebras into Evo_k. -/
theorem question29_not_alg_universal_evo
    (K : Type u) (F : FieldStruct K) :
    FullFaithfulFunctor UnaryAlgCat (EvoCat.{u, v} K F) → False :=
  no_full_embedding_if_rigid_with_two_homs U1 U2 U1_rigid
    unaryHomFalse unaryHomTrue unaryHomFalse_ne_True

/-- PerfEvo_k is not algebraically universal in the sense of Pultr and Trnková:
    there is no full embedding of the category Alg(1) of unary algebras into PerfEvo_k. -/
theorem question29_not_alg_universal_perf_evo
    (K : Type u) (F : FieldStruct K) :
    FullFaithfulFunctor UnaryAlgCat (PerfEvoCat.{u, v} K F) → False :=
  no_full_embedding_if_rigid_with_two_homs U1 U2 U1_rigid
    unaryHomFalse unaryHomTrue unaryHomFalse_ne_True

/-! ## Section 6: Strengthenings Beyond the Zero-Morphism Obstruction -/

/-! ### 6.1 Non-zero homomorphisms of perfect evolution algebras do not form a category -/

/-- The 1-dimensional perfect evolution algebra A1 = k*e with e^2 = e. -/
def OneDimPerfEvo (K : Type) (F : FieldStruct K) : KAlgebra.{0, 0} K F where
  Carrier := K
  zero := F.zero
  add := F.add
  neg := F.neg
  smul := F.mul
  mul := F.mul
  add_assoc := F.add_assoc
  add_comm := F.add_comm
  zero_add := F.zero_add
  add_neg := F.add_neg
  one_smul := F.one_mul
  mul_smul := F.mul_assoc
  smul_add := F.left_distrib
  add_smul := F.right_distrib
  mul_add := F.left_distrib
  add_mul := F.right_distrib
  smul_mul := F.mul_assoc
  mul_smul_right := fun a x y => by
    rw [← F.mul_assoc, F.mul_comm x a, F.mul_assoc]

/-- The 2-dimensional perfect evolution algebra A2 = k*e1 ⊕ k*e2
    with e1^2 = e1, e2^2 = e2, e1*e2 = 0. -/
def TwoDimPerfEvo (K : Type) (F : FieldStruct K) : KAlgebra.{0, 0} K F where
  Carrier := K × K
  zero := (F.zero, F.zero)
  add := fun p q => (F.add p.1 q.1, F.add p.2 q.2)
  neg := fun p => (F.neg p.1, F.neg p.2)
  smul := fun a p => (F.mul a p.1, F.mul a p.2)
  mul := fun p q => (F.mul p.1 q.1, F.mul p.2 q.2)
  add_assoc := fun p q r => by
    simp [F.add_assoc]
  add_comm := fun p q => by
    simp [F.add_comm]
  zero_add := fun p => by
    cases p; simp [F.zero_add]
  add_neg := fun p => by
    cases p; simp [F.add_neg]
  one_smul := fun p => by
    cases p; simp [F.one_mul]
  mul_smul := fun a b p => by
    cases p; simp [F.mul_assoc]
  smul_add := fun a p q => by
    cases p; cases q; simp [F.left_distrib]
  add_smul := fun a b p => by
    cases p; simp [F.right_distrib]
  mul_add := fun p q r => by
    cases p; cases q; cases r; simp [F.left_distrib]
  add_mul := fun p q r => by
    cases p; cases q; cases r; simp [F.right_distrib]
  smul_mul := fun a p q => by
    cases p; cases q; simp [F.mul_assoc]
  mul_smul_right := fun a p q => by
    cases p; cases q
    show (F.mul _ (F.mul a _), F.mul _ (F.mul a _)) = (F.mul a (F.mul _ _), F.mul a (F.mul _ _))
    have h1 : ∀ x y, F.mul x (F.mul a y) = F.mul a (F.mul x y) := fun x y => by
      rw [← F.mul_assoc, F.mul_comm x a, F.mul_assoc]
    rw [h1, h1]

theorem OneDimPerfEvo_is_perf_evo (K : Type) (F : FieldStruct K) :
    IsPerfectEvolutionAlgebra.{0, 0} (OneDimPerfEvo K F) := by
  constructor
  · refine ⟨Unit, fun _ => F.one, ?_, ?_, ?_⟩
    · intro i j hij
      cases i; cases j; exact (hij rfl).elim
    · intro (x : K)
      refine ⟨[((), x)], ⟨(fun _ h => by cases h), trivial⟩, ?_⟩
      change F.add (F.mul x F.one) F.zero = x
      rw [F.mul_one, F.add_zero]
    · intro l hdk hev
      cases l with
      | nil => trivial
      | cons p rest =>
        cases p with
        | mk u c =>
          cases rest with
          | nil =>
            refine ⟨?_, trivial⟩
            change F.add (F.mul c F.one) F.zero = F.zero at hev
            rw [F.mul_one, F.add_zero] at hev
            exact hev
          | cons q rest2 =>
            exfalso
            have hne := hdk.1 q (List.Mem.head rest2)
            cases u; cases q.1; exact hne rfl
  · intro (x : K)
    refine ⟨[(x, F.one)], ?_⟩
    change F.add (F.mul x F.one) F.zero = x
    rw [F.mul_one, F.add_zero]

theorem TwoDimPerfEvo_is_perf_evo (K : Type) (F : FieldStruct K) :
    IsPerfectEvolutionAlgebra.{0, 0} (TwoDimPerfEvo K F) := by
  constructor
  · refine ⟨Bool, fun b => if b then (F.one, F.zero) else (F.zero, F.one), ?_, ?_, ?_⟩
    · intro i j hij
      cases i <;> cases j
      · exact (hij rfl).elim
      · change (F.mul F.zero F.one, F.mul F.one F.zero) = (F.zero, F.zero)
        rw [F.zero_mul, F.mul_zero]
      · change (F.mul F.one F.zero, F.mul F.zero F.one) = (F.zero, F.zero)
        rw [F.mul_zero, F.zero_mul]
      · exact (hij rfl).elim
    · intro x
      cases x with
      | mk x1 x2 =>
        refine ⟨[(true, x1), (false, x2)], ?_, ?_⟩
        · refine ⟨?_, ?_, trivial⟩
          · intro p hp
            cases hp with
            | head => exact fun h => by cases h
            | tail _ hp2 => cases hp2
          · intro _ h; cases h
        · change (F.add (F.mul x1 F.one) (F.add (F.mul x2 F.zero) F.zero),
                  F.add (F.mul x1 F.zero) (F.add (F.mul x2 F.one) F.zero)) = (x1, x2)
          rw [F.mul_one, F.mul_zero, F.mul_zero, F.mul_one,
              F.add_zero, F.add_zero, F.add_zero, F.zero_add]
    · intro l hdk hev
      cases l with
      | nil => trivial
      | cons p1 rest1 =>
        cases p1 with
        | mk b1 c1 =>
          cases rest1 with
          | nil =>
            refine ⟨?_, trivial⟩
            cases b1
            · change (F.add (F.mul c1 F.zero) F.zero, F.add (F.mul c1 F.one) F.zero) =
                (F.zero, F.zero) at hev
              rw [F.mul_zero, F.mul_one, F.add_zero, F.add_zero] at hev
              exact congrArg Prod.snd hev
            · change (F.add (F.mul c1 F.one) F.zero, F.add (F.mul c1 F.zero) F.zero) =
                (F.zero, F.zero) at hev
              rw [F.mul_one, F.mul_zero, F.add_zero, F.add_zero] at hev
              exact congrArg Prod.fst hev
          | cons p2 rest2 =>
            cases p2 with
            | mk b2 c2 =>
              cases rest2 with
              | nil =>
                have h12 : b2 ≠ b1 := hdk.1 (b2, c2) (List.Mem.head [])
                cases b1 <;> cases b2
                · exact (h12 rfl).elim
                · change (F.add (F.mul c1 F.zero) (F.add (F.mul c2 F.one) F.zero),
                          F.add (F.mul c1 F.one) (F.add (F.mul c2 F.zero) F.zero)) =
                    (F.zero, F.zero) at hev
                  rw [F.mul_zero, F.mul_one, F.mul_one, F.mul_zero,
                      F.add_zero, F.add_zero, F.zero_add, F.add_zero] at hev
                  exact ⟨congrArg Prod.snd hev, ⟨congrArg Prod.fst hev, trivial⟩⟩
                · change (F.add (F.mul c1 F.one) (F.add (F.mul c2 F.zero) F.zero),
                          F.add (F.mul c1 F.zero) (F.add (F.mul c2 F.one) F.zero)) =
                    (F.zero, F.zero) at hev
                  rw [F.mul_one, F.mul_zero, F.mul_zero, F.mul_one,
                      F.add_zero, F.add_zero, F.add_zero, F.zero_add] at hev
                  exact ⟨congrArg Prod.fst hev, ⟨congrArg Prod.snd hev, trivial⟩⟩
                · exact (h12 rfl).elim
              | cons p3 rest3 =>
                exfalso
                have h21 : b2 ≠ b1 := hdk.1 (b2, c2) (List.Mem.head _)
                have h31 : p3.1 ≠ b1 := hdk.1 p3 (List.Mem.tail _ (List.Mem.head _))
                have h32 : p3.1 ≠ b2 := hdk.2.1 p3 (List.Mem.head _)
                cases b1 <;> cases b2 <;> cases hp3 : p3.1
                all_goals first | exact h21 rfl | exact h31 hp3 | exact h32 hp3
  · intro x
    cases x with
    | mk x1 x2 =>
      refine ⟨[((x1, x2), (F.one, F.one))], ?_⟩
      change (F.add (F.mul x1 F.one) F.zero, F.add (F.mul x2 F.one) F.zero) = (x1, x2)
      rw [F.mul_one, F.mul_one, F.add_zero, F.add_zero]

/-- Explicit witness that non-zero homomorphisms of perfect evolution k-algebras
    are not closed under composition over any field k. -/
theorem nonzero_perf_evo_homs_not_closed_under_comp (K : Type) (F : FieldStruct K) :
    ∃ (A B C : { X : KAlgebra.{0, 0} K F // IsPerfectEvolutionAlgebra.{0, 0} X })
      (f : AlgHom A.1 B.1) (g : AlgHom B.1 C.1),
      f ≠ AlgHom.zero A.1 B.1 ∧
      g ≠ AlgHom.zero B.1 C.1 ∧
      AlgHom.comp g f = AlgHom.zero A.1 C.1 := by
  let A : { X : KAlgebra.{0, 0} K F // IsPerfectEvolutionAlgebra.{0, 0} X } :=
    ⟨OneDimPerfEvo K F, OneDimPerfEvo_is_perf_evo K F⟩
  let B : { X : KAlgebra.{0, 0} K F // IsPerfectEvolutionAlgebra.{0, 0} X } :=
    ⟨TwoDimPerfEvo K F, TwoDimPerfEvo_is_perf_evo K F⟩
  let f : AlgHom A.1 B.1 :=
    { toFun := fun x => (x, F.zero)
      map_zero := rfl
      map_add := fun x y => by
        change (F.add x y, F.zero) = (F.add x y, F.add F.zero F.zero)
        rw [F.zero_add]
      map_smul := fun a x => by
        change (F.mul a x, F.zero) = (F.mul a x, F.mul a F.zero)
        rw [F.mul_zero]
      map_mul := fun x y => by
        change (F.mul x y, F.zero) = (F.mul x y, F.mul F.zero F.zero)
        rw [F.zero_mul] }
  let g : AlgHom B.1 A.1 :=
    { toFun := fun p => p.2
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_mul := fun _ _ => rfl }
  refine ⟨A, B, A, f, g, ?_, ?_, ?_⟩
  · intro hf
    have h1 : f.toFun F.one = (AlgHom.zero A.1 B.1).toFun F.one :=
      congrArg (fun φ => φ.toFun F.one) hf
    exact F.one_ne_zero (congrArg Prod.fst h1)
  · intro hg
    have h1 : g.toFun (F.zero, F.one) = (AlgHom.zero B.1 A.1).toFun (F.zero, F.one) :=
      congrArg (fun φ => φ.toFun (F.zero, F.one)) hg
    exact F.one_ne_zero h1
  · apply AlgHom.ext
    intro _
    rfl

/-! ### 6.2 Simple k-algebras: non-zero endomorphisms are left-cancellative -/

structure IsIdeal {K : Type u} {F : FieldStruct K} (A : KAlgebra.{u, v} K F)
    (S : A.Carrier → Prop) : Prop where
  zero_mem : S A.zero
  add_mem : ∀ {x y}, S x → S y → S (A.add x y)
  smul_mem : ∀ a {x}, S x → S (A.smul a x)
  mul_left : ∀ x {y}, S y → S (A.mul x y)
  mul_right : ∀ {x} y, S x → S (A.mul x y)

/-- A k-algebra A is simple if it is non-zero and has no proper non-zero two-sided ideals. -/
def IsSimple {K : Type u} {F : FieldStruct K} (A : KAlgebra.{u, v} K F) : Prop :=
  (∃ x : A.Carrier, x ≠ A.zero) ∧
  ∀ S : A.Carrier → Prop, IsIdeal A S → (∀ x, S x → x = A.zero) ∨ (∀ x, S x)

theorem kernel_is_ideal {K : Type u} {F : FieldStruct K} {A B : KAlgebra.{u, v} K F}
    (f : AlgHom A B) : IsIdeal A (fun x => f.toFun x = B.zero) where
  zero_mem := f.map_zero
  add_mem := fun hx hy => by rw [f.map_add, hx, hy, B.zero_add]
  smul_mem := fun a _ hx => by rw [f.map_smul, hx, B.smul_zero]
  mul_left := fun _ _ hy => by rw [f.map_mul, hy, B.mul_zero]
  mul_right := fun _ hx => by rw [f.map_mul, hx, B.zero_mul]

/-- Every non-zero endomorphism of a simple k-algebra (finite- or
    infinite-dimensional) is injective. -/
theorem simple_alg_nonzero_end_injective {K : Type u} {F : FieldStruct K}
    {A : KAlgebra.{u, v} K F} (hS : IsSimple A)
    (f : AlgHom A A) (hf : f ≠ AlgHom.zero A A) :
    ∀ x y : A.Carrier, f.toFun x = f.toFun y → x = y := by
  have hKer := hS.2 (fun z => f.toFun z = A.zero) (kernel_is_ideal f)
  rcases hKer with hTrivKer | hAllKer
  · intro x y hxy
    have hdiff : f.toFun (A.add x (A.neg y)) = A.zero := by
      rw [f.map_add, f.map_neg, hxy, A.add_neg]
    have hzero : A.add x (A.neg y) = A.zero := hTrivKer _ hdiff
    have h1 : A.add (A.add x (A.neg y)) y = A.add A.zero y := congrArg (fun z => A.add z y) hzero
    rw [A.add_assoc, A.neg_add, A.add_zero, A.zero_add] at h1
    exact h1
  · exfalso
    apply hf
    apply AlgHom.ext
    intro x
    exact hAllKer x

/-- Every non-zero endomorphism of a simple k-algebra is left-cancellative. -/
theorem simple_alg_nonzero_end_left_cancellative {K : Type u} {F : FieldStruct K}
    {A : KAlgebra.{u, v} K F} (hS : IsSimple A)
    (f g h : AlgHom A A) (hf : f ≠ AlgHom.zero A A)
    (heq : AlgHom.comp f g = AlgHom.comp f h) : g = h := by
  apply AlgHom.ext
  intro x
  have hx : f.toFun (g.toFun x) = f.toFun (h.toFun x) :=
    congrArg (fun φ => φ.toFun x) heq
  exact simple_alg_nonzero_end_injective hS f hf (g.toFun x) (h.toFun x) hx

/-- Even the 2-element idempotent monoid {1, z} (represented by Bool with `&&`,
    so `true` is the identity and `false * false = false = false * true`) cannot
    be realized as End(A) \ {0} for any simple k-algebra A. -/
theorem simple_alg_cannot_realize_two_elem_idempotent_monoid
    {K : Type u} {F : FieldStruct K} {A : KAlgebra.{u, v} K F} (hS : IsSimple A) :
    ¬ ∃ (ψ : Bool → { f : AlgHom A A // f ≠ AlgHom.zero A A }),
        (∀ a b, ψ a = ψ b → a = b) ∧
        (∀ a b, (ψ (a && b)).1 = AlgHom.comp (ψ a).1 (ψ b).1) := by
  rintro ⟨ψ, hinj, hmul⟩
  have h1 : AlgHom.comp (ψ false).1 (ψ true).1 = AlgHom.comp (ψ false).1 (ψ false).1 := by
    rw [← hmul false true, ← hmul false false]
    rfl
  have h2 : (ψ true).1 = (ψ false).1 :=
    simple_alg_nonzero_end_left_cancellative hS (ψ false).1 (ψ true).1 (ψ false).1
      (ψ false).2 h1
  have h3 : ψ true = ψ false := by
    cases ht : ψ true
    cases hf : ψ false
    rw [ht, hf] at h2
    simp at h2
    subst h2
    rfl
  have h4 : true = false := hinj true false h3
  cases h4

end EvolutionAlgebraUniversality

#print axioms EvolutionAlgebraUniversality.question29_no_full_embedding_SGra_evo
#print axioms EvolutionAlgebraUniversality.question29_no_full_embedding_SGra_perf_evo
#print axioms EvolutionAlgebraUniversality.question29_no_full_embedding_Gra_evo
#print axioms EvolutionAlgebraUniversality.question29_no_full_embedding_Gra_perf_evo
#print axioms EvolutionAlgebraUniversality.question29_no_full_embedding_DiGra_evo
#print axioms EvolutionAlgebraUniversality.question29_no_full_embedding_DiGra_perf_evo
#print axioms EvolutionAlgebraUniversality.question29_no_full_embedding_ReflGra_evo
#print axioms EvolutionAlgebraUniversality.question29_no_full_embedding_ReflGra_perf_evo
#print axioms EvolutionAlgebraUniversality.question29_not_alg_universal_evo
#print axioms EvolutionAlgebraUniversality.question29_not_alg_universal_perf_evo
#print axioms EvolutionAlgebraUniversality.nonzero_perf_evo_homs_not_closed_under_comp
#print axioms EvolutionAlgebraUniversality.simple_alg_nonzero_end_left_cancellative
#print axioms EvolutionAlgebraUniversality.simple_alg_cannot_realize_two_elem_idempotent_monoid

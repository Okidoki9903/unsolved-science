/-!
# Characterization of τ-Prüfer Rings for the Goldie, Lambek, and Dickson Torsion Theories

Standalone pure Lean 4 (Init-only, zero external imports, zero custom axioms)
resolution of Problem 11.2 (first part) of:
  R. J. Pandey and A. K. Pandey,
  "Purity in Module Theory and Its Relatives: A Survey of Foundations,
   Recent Advances and Open Problems",
  Scholars Journal of Physics, Mathematics and Statistics 13(10) (2026), 331-349,
  DOI: https://doi.org/10.36347/sjpms.2026.v13i10.002.
-/

set_option autoImplicit false

namespace TauPrufer

universe u v

/-! ## Section 0: Quotient Helpers (Init-only) -/

inductive EqvGen {α : Type u} (r : α → α → Prop) : α → α → Prop
  | rel (x y : α) : r x y → EqvGen r x y
  | refl (x : α) : EqvGen r x x
  | symm (x y : α) : EqvGen r x y → EqvGen r y x
  | trans (x y z : α) : EqvGen r x y → EqvGen r y z → EqvGen r x z

theorem eqvGen_equivalence {α : Type u} (r : α → α → Prop) : Equivalence (EqvGen r) where
  refl := EqvGen.refl
  symm := fun h => EqvGen.symm _ _ h
  trans := fun h1 h2 => EqvGen.trans _ _ _ h1 h2

theorem quot_exact {α : Type u} {r : α → α → Prop} {a b : α}
    (h : Quot.mk r a = Quot.mk r b) : EqvGen r a b := by
  let S : Setoid α := ⟨EqvGen r, eqvGen_equivalence r⟩
  let f : Quot r → Quotient S := Quot.lift (Quotient.mk S) (fun x y hxy => Quotient.sound (EqvGen.rel x y hxy))
  have hf : f (Quot.mk r a) = f (Quot.mk r b) := congrArg f h
  exact Quotient.exact hf

def quot_lift₂ {α : Type u} {β : Type v} {γ : Sort _}
    {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β → γ)
    (hr : ∀ a b₁ b₂, s b₁ b₂ → f a b₁ = f a b₂)
    (hl : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b) :
    Quot r → Quot s → γ :=
  Quot.lift
    (fun a => Quot.lift (f a) (hr a))
    (fun a₁ a₂ ha => funext (fun q => by
      induction q using Quot.ind with
      | _ b => exact hl a₁ a₂ b ha))

/-! ## Section 1: Core Algebra (Rings, Modules, Submodules, Ideals, Quotients, Direct Products) -/

structure Ring where
  carrier : Type u
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

namespace Ring

def sub (R : Ring.{u}) (a b : R.carrier) : R.carrier := R.add a (R.neg b)

theorem neg_add (R : Ring.{u}) (a : R.carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm]; exact R.add_neg a

theorem add_left_cancel (R : Ring.{u}) {a b c : R.carrier} (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) := by rw [h]
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add, R.zero_add, R.zero_add] at h1
  exact h1

theorem add_right_cancel (R : Ring.{u}) {a b c : R.carrier} (h : R.add b a = R.add c a) : b = c := by
  apply R.add_left_cancel (a := a)
  rw [R.add_comm a b, R.add_comm a c]
  exact h

theorem neg_zero (R : Ring.{u}) : R.neg R.zero = R.zero := by
  apply R.add_left_cancel (a := R.zero)
  rw [R.add_neg, R.add_zero]

theorem neg_neg (R : Ring.{u}) (a : R.carrier) : R.neg (R.neg a) = a := by
  apply R.add_left_cancel (a := R.neg a)
  rw [R.add_neg, R.neg_add]

theorem neg_add_rev (R : Ring.{u}) (a b : R.carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply R.add_left_cancel (a := R.add a b)
  rw [R.add_neg]
  symm
  calc R.add (R.add a b) (R.add (R.neg a) (R.neg b))
      = R.add (R.add a (R.neg a)) (R.add b (R.neg b)) := by
        rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc (R.neg a),
            ← R.add_assoc]
    _ = R.zero := by rw [R.add_neg, R.add_neg, R.add_zero]

theorem mul_zero (R : Ring.{u}) (a : R.carrier) : R.mul a R.zero = R.zero := by
  apply R.add_left_cancel (a := R.mul a R.zero)
  rw [← R.left_distrib, R.add_zero, R.add_zero]

theorem zero_mul (R : Ring.{u}) (a : R.carrier) : R.mul R.zero a = R.zero := by
  apply R.add_left_cancel (a := R.mul R.zero a)
  rw [← R.right_distrib, R.add_zero, R.add_zero]

theorem mul_neg (R : Ring.{u}) (a b : R.carrier) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply R.add_left_cancel (a := R.mul a b)
  rw [← R.left_distrib, R.add_neg, R.mul_zero, R.add_neg]

theorem neg_mul (R : Ring.{u}) (a b : R.carrier) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply R.add_left_cancel (a := R.mul a b)
  rw [← R.right_distrib, R.add_neg, R.zero_mul, R.add_neg]

theorem sub_self (R : Ring.{u}) (a : R.carrier) : R.sub a a = R.zero := R.add_neg a

theorem sub_eq_zero (R : Ring.{u}) {a b : R.carrier} : R.sub a b = R.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : R.add (R.sub a b) b = R.add R.zero b := by rw [h]
    unfold Ring.sub at h1
    rw [R.add_assoc, R.neg_add, R.add_zero, R.zero_add] at h1
    exact h1
  · intro h; subst h; exact R.add_neg a

end Ring

structure LModule (R : Ring.{u}) where
  carrier : Type u
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

namespace LModule

def sub {R : Ring.{u}} (M : LModule R) (x y : M.carrier) : M.carrier := M.add x (M.neg y)

theorem neg_add {R : Ring.{u}} (M : LModule R) (x : M.carrier) : M.add (M.neg x) x = M.zero := by
  rw [M.add_comm]; exact M.add_neg x

theorem add_left_cancel {R : Ring.{u}} (M : LModule R) {x y z : M.carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 : M.add (M.neg x) (M.add x y) = M.add (M.neg x) (M.add x z) := by rw [h]
  rw [← M.add_assoc, ← M.add_assoc, M.neg_add, M.zero_add, M.zero_add] at h1
  exact h1

theorem neg_zero {R : Ring.{u}} (M : LModule R) : M.neg M.zero = M.zero := by
  apply M.add_left_cancel (x := M.zero)
  rw [M.add_neg, M.add_zero]

theorem neg_neg {R : Ring.{u}} (M : LModule R) (x : M.carrier) : M.neg (M.neg x) = x := by
  apply M.add_left_cancel (x := M.neg x)
  rw [M.add_neg, M.neg_add]

theorem neg_add_rev {R : Ring.{u}} (M : LModule R) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply M.add_left_cancel (x := M.add x y)
  rw [M.add_neg]
  symm
  calc M.add (M.add x y) (M.add (M.neg x) (M.neg y))
      = M.add (M.add x (M.neg x)) (M.add y (M.neg y)) := by
        rw [M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc (M.neg x),
            ← M.add_assoc]
    _ = M.zero := by rw [M.add_neg, M.add_neg, M.add_zero]

theorem smul_zero {R : Ring.{u}} (M : LModule R) (r : R.carrier) : M.smul r M.zero = M.zero := by
  apply M.add_left_cancel (x := M.smul r M.zero)
  rw [← M.smul_add, M.add_zero, M.add_zero]

theorem zero_smul {R : Ring.{u}} (M : LModule R) (x : M.carrier) : M.smul R.zero x = M.zero := by
  apply M.add_left_cancel (x := M.smul R.zero x)
  rw [← M.add_smul, R.add_zero, M.add_zero]

theorem smul_neg {R : Ring.{u}} (M : LModule R) (r : R.carrier) (x : M.carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply M.add_left_cancel (x := M.smul r x)
  rw [← M.smul_add, M.add_neg, M.smul_zero, M.add_neg]

theorem neg_smul {R : Ring.{u}} (M : LModule R) (r : R.carrier) (x : M.carrier) :
    M.smul (R.neg r) x = M.neg (M.smul r x) := by
  apply M.add_left_cancel (x := M.smul r x)
  rw [← M.add_smul, R.add_neg, M.zero_smul, M.add_neg]

theorem sub_eq_zero {R : Ring.{u}} (M : LModule R) {x y : M.carrier} :
    M.sub x y = M.zero ↔ x = y := by
  constructor
  · intro h
    have h1 : M.add (M.sub x y) y = M.add M.zero y := by rw [h]
    unfold LModule.sub at h1
    rw [M.add_assoc, M.neg_add, M.add_zero, M.zero_add] at h1
    exact h1
  · intro h; subst h; exact M.add_neg x

theorem sub_add_sub {R : Ring.{u}} (M : LModule R) (x y z : M.carrier) :
    M.add (M.sub x y) (M.sub y z) = M.sub x z := by
  unfold LModule.sub
  rw [M.add_assoc, ← M.add_assoc (M.neg y), M.neg_add, M.zero_add]

theorem neg_sub {R : Ring.{u}} (M : LModule R) (x y : M.carrier) :
    M.neg (M.sub x y) = M.sub y x := by
  unfold LModule.sub
  rw [M.neg_add_rev, M.neg_neg, M.add_comm]

theorem smul_sub {R : Ring.{u}} (M : LModule R) (r : R.carrier) (x y : M.carrier) :
    M.smul r (M.sub x y) = M.sub (M.smul r x) (M.smul r y) := by
  unfold LModule.sub
  rw [M.smul_add, M.smul_neg]

end LModule

/-- A ring `R` viewed as a left module over itself. -/
abbrev Ring.selfLModule (R : Ring.{u}) : LModule R where
  carrier := R.carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_neg := R.add_neg
  add_comm := R.add_comm
  smul_add := R.left_distrib
  add_smul := R.right_distrib
  mul_smul := R.mul_assoc
  one_smul := R.one_mul

/-- Left `R`-linear maps. -/
structure LinMap {R : Ring.{u}} (M N : LModule R) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

namespace LinMap

theorem map_zero {R : Ring.{u}} {M N : LModule R} (f : LinMap M N) :
    f.toFun M.zero = N.zero := by
  apply N.add_left_cancel (x := f.toFun M.zero)
  rw [← f.map_add, M.add_zero, N.add_zero]

theorem map_neg {R : Ring.{u}} {M N : LModule R} (f : LinMap M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply N.add_left_cancel (x := f.toFun x)
  rw [← f.map_add, M.add_neg, f.map_zero, N.add_neg]

theorem map_sub {R : Ring.{u}} {M N : LModule R} (f : LinMap M N) (x y : M.carrier) :
    f.toFun (M.sub x y) = N.sub (f.toFun x) (f.toFun y) := by
  unfold LModule.sub
  rw [f.map_add, f.map_neg]

def id {R : Ring.{u}} (M : LModule R) : LinMap M M where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def comp {R : Ring.{u}} {M N P : LModule R} (g : LinMap N P) (f : LinMap M N) : LinMap M P where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]

def zero {R : Ring.{u}} (M N : LModule R) : LinMap M N where
  toFun := fun _ => N.zero
  map_add := fun _ _ => (N.add_zero N.zero).symm
  map_smul := fun r _ => (N.smul_zero r).symm

theorem ext {R : Ring.{u}} {M N : LModule R} {f g : LinMap M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [LinMap.mk.injEq]; exact funext h

end LinMap

/-- Submodules of a left `R`-module. -/
structure Submodule {R : Ring.{u}} (M : LModule R) where
  mem : M.carrier → Prop
  zero_mem : mem M.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (M.add x y)
  neg_mem : ∀ {x}, mem x → mem (M.neg x)
  smul_mem : ∀ (r : R.carrier) {x}, mem x → mem (M.smul r x)

namespace Submodule

theorem sub_mem {R : Ring.{u}} {M : LModule R} (N : Submodule M) {x y : M.carrier}
    (hx : N.mem x) (hy : N.mem y) : N.mem (M.sub x y) :=
  N.add_mem hx (N.neg_mem hy)

def toLModule {R : Ring.{u}} {M : LModule R} (N : Submodule M) : LModule R where
  carrier := { x : M.carrier // N.mem x }
  zero := ⟨M.zero, N.zero_mem⟩
  add := fun x y => ⟨M.add x.1 y.1, N.add_mem x.2 y.2⟩
  neg := fun x => ⟨M.neg x.1, N.neg_mem x.2⟩
  smul := fun r x => ⟨M.smul r x.1, N.smul_mem r x.2⟩
  add_assoc := fun x y z => Subtype.ext (M.add_assoc x.1 y.1 z.1)
  zero_add := fun x => Subtype.ext (M.zero_add x.1)
  add_zero := fun x => Subtype.ext (M.add_zero x.1)
  add_neg := fun x => Subtype.ext (M.add_neg x.1)
  add_comm := fun x y => Subtype.ext (M.add_comm x.1 y.1)
  smul_add := fun r x y => Subtype.ext (M.smul_add r x.1 y.1)
  add_smul := fun r s x => Subtype.ext (M.add_smul r s x.1)
  mul_smul := fun r s x => Subtype.ext (M.mul_smul r s x.1)
  one_smul := fun x => Subtype.ext (M.one_smul x.1)

def incl {R : Ring.{u}} {M : LModule R} (N : Submodule M) : LinMap N.toLModule M where
  toFun := fun x => x.1
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

theorem ext {R : Ring.{u}} {M : LModule R} {N₁ N₂ : Submodule M}
    (h : ∀ x, N₁.mem x ↔ N₂.mem x) : N₁ = N₂ := by
  cases N₁; cases N₂; simp only [Submodule.mk.injEq]
  exact funext (fun x => propext (h x))

end Submodule

abbrev LeftIdeal (R : Ring.{u}) := Submodule R.selfLModule

structure RightIdeal (R : Ring.{u}) where
  mem : R.carrier → Prop
  zero_mem : mem R.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (R.add x y)
  neg_mem : ∀ {x}, mem x → mem (R.neg x)
  mul_right_mem : ∀ {x} (r : R.carrier), mem x → mem (R.mul x r)

structure TwoSidedIdeal (R : Ring.{u}) extends LeftIdeal R where
  mul_right_mem : ∀ {x} (r : R.carrier), mem x → mem (R.mul x r)

/-- Quotient of a left `R`-module `M` by a submodule `N`. -/
def QuotRel {R : Ring.{u}} {M : LModule R} (N : Submodule M) (x y : M.carrier) : Prop :=
  N.mem (M.sub x y)

def QuotCarrier {R : Ring.{u}} {M : LModule R} (N : Submodule M) : Type u :=
  Quot (QuotRel N)

namespace QuotientModule

variable {R : Ring.{u}} {M : LModule R} (N : Submodule M)

def mk (x : M.carrier) : QuotCarrier N := Quot.mk (QuotRel N) x

theorem sound {x y : M.carrier} (h : N.mem (M.sub x y)) : mk N x = mk N y :=
  Quot.sound h

theorem rel_refl (x : M.carrier) : QuotRel N x x := by
  unfold QuotRel LModule.sub; rw [M.add_neg]; exact N.zero_mem

theorem rel_symm {x y : M.carrier} (h : QuotRel N x y) : QuotRel N y x := by
  unfold QuotRel at h ⊢
  rw [← M.neg_sub]
  exact N.neg_mem h

theorem rel_trans {x y z : M.carrier} (h1 : QuotRel N x y) (h2 : QuotRel N y z) :
    QuotRel N x z := by
  unfold QuotRel at h1 h2 ⊢
  rw [← M.sub_add_sub x y z]
  exact N.add_mem h1 h2

theorem exact {x y : M.carrier} (h : mk N x = mk N y) : N.mem (M.sub x y) := by
  have hrel : EqvGen (QuotRel N) x y := quot_exact h
  clear h
  induction hrel with
  | rel _ _ h' => exact h'
  | refl a => exact rel_refl N a
  | symm _ _ _ ih => exact rel_symm N ih
  | trans _ _ _ _ _ ih1 ih2 => exact rel_trans N ih1 ih2

theorem sound_zero {x : M.carrier} (h : N.mem x) : mk N x = mk N M.zero := by
  apply sound; unfold LModule.sub; rw [M.neg_zero, M.add_zero]; exact h

theorem exact_zero {x : M.carrier} (h : mk N x = mk N M.zero) : N.mem x := by
  have h1 := exact N h; unfold LModule.sub at h1; rw [M.neg_zero, M.add_zero] at h1; exact h1

def add : QuotCarrier N → QuotCarrier N → QuotCarrier N :=
  quot_lift₂ (fun x y => mk N (M.add x y))
    (fun a b₁ b₂ h => by
      apply sound
      have heq : M.sub (M.add a b₁) (M.add a b₂) = M.sub b₁ b₂ := by
        unfold LModule.sub
        rw [M.neg_add_rev, M.add_assoc, ← M.add_assoc b₁, M.add_comm b₁ (M.neg a),
            ← M.add_assoc a, ← M.add_assoc a, M.add_neg, M.zero_add]
      rw [heq]; exact h)
    (fun a₁ a₂ b h => by
      apply sound
      have heq : M.sub (M.add a₁ b) (M.add a₂ b) = M.sub a₁ a₂ := by
        unfold LModule.sub
        rw [M.neg_add_rev, M.add_assoc, ← M.add_assoc b, M.add_comm b (M.neg a₂),
            M.add_assoc (M.neg a₂), M.add_neg, M.add_zero]
      rw [heq]; exact h)

def neg : QuotCarrier N → QuotCarrier N :=
  Quot.lift (fun x => mk N (M.neg x))
    (fun a b h => by
      apply sound
      have heq : M.sub (M.neg a) (M.neg b) = M.neg (M.sub a b) := by
        unfold LModule.sub; rw [M.neg_add_rev]
      rw [heq]; exact N.neg_mem h)

def smul (r : R.carrier) : QuotCarrier N → QuotCarrier N :=
  Quot.lift (fun x => mk N (M.smul r x))
    (fun a b h => by
      apply sound
      rw [← M.smul_sub]
      exact N.smul_mem r h)

abbrev toLModule : LModule R where
  carrier := QuotCarrier N
  zero := mk N M.zero
  add := add N
  neg := neg N
  smul := smul N
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (mk N) (M.add_assoc a b c)
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (mk N) (M.zero_add a)
  add_zero := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (mk N) (M.add_zero a)
  add_neg := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (mk N) (M.add_neg a)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (mk N) (M.add_comm a b)
  smul_add := fun r x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (mk N) (M.smul_add r a b)
  add_smul := fun r s x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (mk N) (M.add_smul r s a)
  mul_smul := fun r s x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (mk N) (M.mul_smul r s a)
  one_smul := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (mk N) (M.one_smul a)

def proj : LinMap M (toLModule N) where
  toFun := mk N
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

end QuotientModule

namespace QuotientRing

variable {R : Ring.{u}} (I : TwoSidedIdeal R)

def mk (x : R.carrier) : QuotCarrier I.toSubmodule := QuotientModule.mk I.toSubmodule x

def mul : QuotCarrier I.toSubmodule → QuotCarrier I.toSubmodule → QuotCarrier I.toSubmodule :=
  quot_lift₂ (fun x y => mk I (R.mul x y))
    (fun a b₁ b₂ h => by
      apply QuotientModule.sound
      have heq : R.selfLModule.sub (R.mul a b₁) (R.mul a b₂) = R.mul a (R.sub b₁ b₂) := by
        unfold LModule.sub Ring.sub Ring.selfLModule
        dsimp only
        rw [R.left_distrib, R.mul_neg]
      rw [heq]
      exact I.smul_mem a h)
    (fun a₁ a₂ b h => by
      apply QuotientModule.sound
      have heq : R.selfLModule.sub (R.mul a₁ b) (R.mul a₂ b) = R.mul (R.sub a₁ a₂) b := by
        unfold LModule.sub Ring.sub Ring.selfLModule
        dsimp only
        rw [R.right_distrib, R.neg_mul]
      rw [heq]
      exact I.mul_right_mem b h)

abbrev toRing : Ring.{u} where
  carrier := QuotCarrier I.toSubmodule
  zero := mk I R.zero
  one := mk I R.one
  add := QuotientModule.add I.toSubmodule
  neg := QuotientModule.neg I.toSubmodule
  mul := mul I
  add_assoc := (QuotientModule.toLModule I.toSubmodule).add_assoc
  zero_add := (QuotientModule.toLModule I.toSubmodule).zero_add
  add_zero := (QuotientModule.toLModule I.toSubmodule).add_zero
  add_neg := (QuotientModule.toLModule I.toSubmodule).add_neg
  add_comm := (QuotientModule.toLModule I.toSubmodule).add_comm
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (mk I) (R.mul_assoc a b c)
  one_mul := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (mk I) (R.one_mul a)
  mul_one := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (mk I) (R.mul_one a)
  left_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (mk I) (R.left_distrib a b c)
  right_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (mk I) (R.right_distrib a b c)

/-- Restriction of scalars of a left `(R/I)`-module to a left `R`-module. -/
abbrev restrictLModule (M : LModule (toRing I)) : LModule R where
  carrier := M.carrier
  zero := M.zero
  add := M.add
  neg := M.neg
  smul := fun r x => M.smul (mk I r) x
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  add_neg := M.add_neg
  add_comm := M.add_comm
  smul_add := fun r x y => M.smul_add (mk I r) x y
  add_smul := fun r s x => M.add_smul (mk I r) (mk I s) x
  mul_smul := fun r s x => M.mul_smul (mk I r) (mk I s) x
  one_smul := M.one_smul

/-- Lifting a left `R`-module killed by `I` to a left `(R/I)`-module. -/
def liftLModule (M : LModule R) (hkill : ∀ r, I.mem r → ∀ x, M.smul r x = M.zero) :
    LModule (toRing I) where
  carrier := M.carrier
  zero := M.zero
  add := M.add
  neg := M.neg
  smul := fun q x =>
    Quot.lift (fun r => M.smul r x)
      (fun a b hab => by
        apply (M.sub_eq_zero).mp
        have heq : M.sub (M.smul a x) (M.smul b x) = M.smul (R.sub a b) x := by
          unfold LModule.sub Ring.sub
          rw [M.add_smul, M.neg_smul]
        rw [heq]
        exact hkill (R.sub a b) hab x) q
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  add_neg := M.add_neg
  add_comm := M.add_comm
  smul_add := fun q x y => by
    induction q using Quot.ind with | _ r =>
    exact M.smul_add r x y
  add_smul := fun q₁ q₂ x => by
    induction q₁ using Quot.ind with | _ r =>
    induction q₂ using Quot.ind with | _ s =>
    exact M.add_smul r s x
  mul_smul := fun q₁ q₂ x => by
    induction q₁ using Quot.ind with | _ r =>
    induction q₂ using Quot.ind with | _ s =>
    exact M.mul_smul r s x
  one_smul := M.one_smul

end QuotientRing

/-- Arbitrary direct product of left `R`-modules (indexed by `ι : Type u`). -/
def DirectProduct (R : Ring.{u}) (ι : Type u) (F : ι → LModule R) : LModule R where
  carrier := (i : ι) → (F i).carrier
  zero := fun i => (F i).zero
  add := fun x y i => (F i).add (x i) (y i)
  neg := fun x i => (F i).neg (x i)
  smul := fun r x i => (F i).smul r (x i)
  add_assoc := fun x y z => funext (fun i => (F i).add_assoc (x i) (y i) (z i))
  zero_add := fun x => funext (fun i => (F i).zero_add (x i))
  add_zero := fun x => funext (fun i => (F i).add_zero (x i))
  add_neg := fun x => funext (fun i => (F i).add_neg (x i))
  add_comm := fun x y => funext (fun i => (F i).add_comm (x i) (y i))
  smul_add := fun r x y => funext (fun i => (F i).smul_add r (x i) (y i))
  add_smul := fun r s x => funext (fun i => (F i).add_smul r s (x i))
  mul_smul := fun r s x => funext (fun i => (F i).mul_smul r s (x i))
  one_smul := fun x => funext (fun i => (F i).one_smul (x i))

/-- Finite power `M^n` as a left `R`-module in universe `u`. -/
def FinPower {R : Ring.{u}} (n : Nat) (M : LModule R) : LModule R where
  carrier := Fin n → M.carrier
  zero := fun _ => M.zero
  add := fun x y i => M.add (x i) (y i)
  neg := fun x i => M.neg (x i)
  smul := fun r x i => M.smul r (x i)
  add_assoc := fun x y z => funext (fun i => M.add_assoc (x i) (y i) (z i))
  zero_add := fun x => funext (fun i => M.zero_add (x i))
  add_zero := fun x => funext (fun i => M.add_zero (x i))
  add_neg := fun x => funext (fun i => M.add_neg (x i))
  add_comm := fun x y => funext (fun i => M.add_comm (x i) (y i))
  smul_add := fun r x y => funext (fun i => M.smul_add r (x i) (y i))
  add_smul := fun r s x => funext (fun i => M.add_smul r s (x i))
  mul_smul := fun r s x => funext (fun i => M.mul_smul r s (x i))
  one_smul := fun x => funext (fun i => M.one_smul (x i))

/-! ### Finite Sums -/

def finSum {R : Ring.{u}} (M : LModule R) : {n : Nat} → (Fin n → M.carrier) → M.carrier
  | 0, _ => M.zero
  | n + 1, f => M.add (finSum M (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

def finSumR (R : Ring.{u}) : {n : Nat} → (Fin n → R.carrier) → R.carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (finSumR R (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSumR_eq_finSum (R : Ring.{u}) :
    ∀ {n : Nat} (f : Fin n → R.carrier), finSumR R f = finSum R.selfLModule f
  | 0, _ => rfl
  | n + 1, f => by
    simp only [finSumR, finSum, Ring.selfLModule]
    rw [finSumR_eq_finSum R]

theorem finSum_zero {R : Ring.{u}} (M : LModule R) :
    ∀ (n : Nat), finSum M (fun _ : Fin n => M.zero) = M.zero
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_zero M n, M.add_zero]

theorem finSumR_zero (R : Ring.{u}) (n : Nat) :
    finSumR R (fun _ : Fin n => R.zero) = R.zero := by
  rw [finSumR_eq_finSum]; exact finSum_zero R.selfLModule n

theorem finSum_congr {R : Ring.{u}} (M : LModule R) :
    ∀ {n : Nat} {f g : Fin n → M.carrier}, (∀ i, f i = g i) → finSum M f = finSum M g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum]
    rw [finSum_congr M (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSumR_congr (R : Ring.{u}) {n : Nat} {f g : Fin n → R.carrier}
    (h : ∀ i, f i = g i) : finSumR R f = finSumR R g := by
  rw [finSumR_eq_finSum, finSumR_eq_finSum]; exact finSum_congr R.selfLModule h

theorem finSum_add {R : Ring.{u}} (M : LModule R) :
    ∀ {n : Nat} (f g : Fin n → M.carrier),
      finSum M (fun i => M.add (f i) (g i)) = M.add (finSum M f) (finSum M g)
  | 0, _, _ => (M.add_zero M.zero).symm
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add M (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                     (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    rw [M.add_assoc, ← M.add_assoc (finSum M (fun i : Fin n => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)),
        M.add_comm (finSum M (fun i : Fin n => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨n, Nat.lt_succ_self n⟩),
        M.add_assoc (f ⟨n, Nat.lt_succ_self n⟩), ← M.add_assoc]

theorem finSumR_add (R : Ring.{u}) {n : Nat} (f g : Fin n → R.carrier) :
    finSumR R (fun i => R.add (f i) (g i)) = R.add (finSumR R f) (finSumR R g) := by
  rw [finSumR_eq_finSum, finSumR_eq_finSum, finSumR_eq_finSum]
  exact finSum_add R.selfLModule f g

theorem finSum_neg {R : Ring.{u}} (M : LModule R) :
    ∀ {n : Nat} (f : Fin n → M.carrier),
      M.neg (finSum M f) = finSum M (fun i => M.neg (f i))
  | 0, _ => M.neg_zero
  | n + 1, f => by
    simp only [finSum]
    rw [M.neg_add_rev, finSum_neg M]

theorem finSumR_neg (R : Ring.{u}) {n : Nat} (f : Fin n → R.carrier) :
    R.neg (finSumR R f) = finSumR R (fun i => R.neg (f i)) := by
  rw [finSumR_eq_finSum, finSumR_eq_finSum]
  exact finSum_neg R.selfLModule f

theorem finSum_smul {R : Ring.{u}} (M : LModule R) (r : R.carrier) :
    ∀ {n : Nat} (f : Fin n → M.carrier),
      M.smul r (finSum M f) = finSum M (fun i => M.smul r (f i))
  | 0, _ => M.smul_zero r
  | n + 1, f => by
    simp only [finSum]
    rw [M.smul_add, finSum_smul M r (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]

theorem finSumR_mul_left (R : Ring.{u}) (r : R.carrier) {n : Nat} (f : Fin n → R.carrier) :
    R.mul r (finSumR R f) = finSumR R (fun i => R.mul r (f i)) := by
  rw [finSumR_eq_finSum, finSumR_eq_finSum]
  exact finSum_smul R.selfLModule r f

theorem finSumR_mul_right (R : Ring.{u}) (s : R.carrier) :
    ∀ {n : Nat} (f : Fin n → R.carrier),
      R.mul (finSumR R f) s = finSumR R (fun i => R.mul (f i) s)
  | 0, _ => R.zero_mul s
  | n + 1, f => by
    simp only [finSumR]
    rw [R.right_distrib, finSumR_mul_right R s]

theorem finSum_smul_right {R : Ring.{u}} (M : LModule R) (x : M.carrier) :
    ∀ {n : Nat} (f : Fin n → R.carrier),
      M.smul (finSumR R f) x = finSum M (fun i => M.smul (f i) x)
  | 0, _ => M.zero_smul x
  | n + 1, f => by
    simp only [finSumR, finSum]
    rw [M.add_smul, finSum_smul_right M x (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]

theorem finSum_map {R : Ring.{u}} {M N : LModule R} (φ : LinMap M N) :
    ∀ {n : Nat} (f : Fin n → M.carrier),
      φ.toFun (finSum M f) = finSum N (fun i => φ.toFun (f i))
  | 0, _ => φ.map_zero
  | n + 1, f => by
    simp only [finSum]
    rw [φ.map_add, finSum_map φ (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]

theorem finSum_swap {R : Ring.{u}} (M : LModule R) :
    ∀ {n m : Nat} (f : Fin n → Fin m → M.carrier),
      finSum M (fun i => finSum M (fun j => f i j)) =
      finSum M (fun j => finSum M (fun i => f i j))
  | 0, m, _ => (finSum_zero M m).symm
  | n + 1, m, f => by
    simp only [finSum]
    rw [finSum_swap M (fun i j => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j)]
    rw [← finSum_add M]

theorem finSumR_swap (R : Ring.{u}) {n m : Nat} (f : Fin n → Fin m → R.carrier) :
    finSumR R (fun i => finSumR R (fun j => f i j)) =
    finSumR R (fun j => finSumR R (fun i => f i j)) := by
  have h1 : (fun i => finSumR R (fun j => f i j)) = (fun i => finSum R.selfLModule (fun j => f i j)) :=
    funext (fun i => finSumR_eq_finSum R (fun j => f i j))
  have h2 : (fun j => finSumR R (fun i => f i j)) = (fun j => finSum R.selfLModule (fun i => f i j)) :=
    funext (fun j => finSumR_eq_finSum R (fun i => f i j))
  rw [finSumR_eq_finSum, finSumR_eq_finSum, h1, h2]
  exact finSum_swap R.selfLModule f

theorem finSum_eval_prod {R : Ring.{u}} {ι : Type u} {F : ι → LModule R} (k : ι) :
    ∀ {n : Nat} (f : Fin n → (DirectProduct R ι F).carrier),
      (finSum (DirectProduct R ι F) f) k = finSum (F k) (fun i => f i k)
  | 0, _ => rfl
  | n + 1, f => by
    change (F k).add (finSum (DirectProduct R ι F) (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) k)
                     (f ⟨n, Nat.lt_succ_self n⟩ k) =
           (F k).add (finSum (F k) (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ k))
                     (f ⟨n, Nat.lt_succ_self n⟩ k)
    rw [finSum_eval_prod k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]

theorem finSum_eval_finPower {R : Ring.{u}} {m : Nat} {M : LModule R} (k : Fin m) :
    ∀ {n : Nat} (f : Fin n → (FinPower m M).carrier),
      (finSum (FinPower m M) f) k = finSum M (fun i => f i k)
  | 0, _ => rfl
  | n + 1, f => by
    change M.add (finSum (FinPower m M) (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) k)
                 (f ⟨n, Nat.lt_succ_self n⟩ k) =
           M.add (finSum M (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ k))
                 (f ⟨n, Nat.lt_succ_self n⟩ k)
    rw [finSum_eval_finPower k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]

theorem finSum_single {R : Ring.{u}} (M : LModule R) :
    ∀ {n : Nat} (i₀ : Fin n) (x : M.carrier),
      finSum M (fun i : Fin n => if i = i₀ then x else M.zero) = x
  | 0, i₀, _ => nomatch i₀
  | n + 1, ⟨k, hk⟩, x => by
    simp only [finSum]
    by_cases hkn : k = n
    · have h1 : finSum M (fun i : Fin n =>
          if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = ⟨k, hk⟩ then x else M.zero) = M.zero := by
        rw [finSum_congr M (g := fun _ => M.zero)]
        · exact finSum_zero M n
        · intro i
          have hne : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ≠ ⟨k, hk⟩ := by
            intro heq
            have hval : i.1 = k := congrArg Fin.val heq
            rw [hkn] at hval
            exact Nat.ne_of_lt i.2 hval
          simp [hne]
      rw [h1, M.zero_add]
      have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = ⟨k, hk⟩ := Fin.ext hkn.symm
      simp [heq]
    · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkn
      have h2 : (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = ⟨k, hk⟩ then x else M.zero) = M.zero := by
        have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨k, hk⟩ := by
          intro heq; exact hkn (congrArg Fin.val heq).symm
        simp [hne]
      rw [h2, M.add_zero]
      have h1 : finSum M (fun i : Fin n =>
          if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = ⟨k, hk⟩ then x else M.zero) =
          finSum M (fun i : Fin n => if i = ⟨k, hlt⟩ then x else M.zero) := by
        apply finSum_congr M
        intro i
        have hiff : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = ⟨k, hk⟩ ↔ i = ⟨k, hlt⟩ := by
          constructor
          · intro h; exact Fin.ext (show i.1 = k from congrArg Fin.val h)
          · intro h; exact Fin.ext (show i.1 = k from congrArg Fin.val h)
        by_cases hi : i = ⟨k, hlt⟩
        · simp only [hi, ite_true]
        · simp only [show ¬ (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = ⟨k, hk⟩ from fun h => hi (hiff.mp h), hi, ite_false]
      rw [h1]
      exact finSum_single M ⟨k, hlt⟩ x

theorem finSumR_single (R : Ring.{u}) {n : Nat} (i₀ : Fin n) (x : R.carrier) :
    finSumR R (fun i : Fin n => if i = i₀ then x else R.zero) = x := by
  rw [finSumR_eq_finSum]; exact finSum_single R.selfLModule i₀ x

/-! ## Section 2: Equational Flatness, Tensor Flatness, and Weak Global Dimension ≤ 1 -/

/-- Equational criterion for flatness of a left `R`-module (Bourbaki / Lam Thm 4.24). -/
def IsFlat {R : Ring.{u}} (M : LModule R) : Prop :=
  ∀ (n : Nat) (r : Fin n → R.carrier) (m : Fin n → M.carrier),
    finSum M (fun i => M.smul (r i) (m i)) = M.zero →
    ∃ (k : Nat) (a : Fin n → Fin k → R.carrier) (y : Fin k → M.carrier),
      (∀ i, m i = finSum M (fun j => M.smul (a i j) (y j))) ∧
      (∀ j, finSumR R (fun i => R.mul (r i) (a i j)) = R.zero)

/-- Right-ideal tensor product `J ⊗_R M` constructed as a quotient of formal sums `List (J × M)`. -/
inductive TensorRel {R : Ring.{u}} (J : RightIdeal R) (M : LModule R) :
    List ({ r : R.carrier // J.mem r } × M.carrier) →
    List ({ r : R.carrier // J.mem r } × M.carrier) → Prop
  | add_left (a b : { r : R.carrier // J.mem r }) (m : M.carrier) (l₁ l₂) :
      TensorRel J M
        (l₁ ++ (⟨R.add a.1 b.1, J.add_mem a.2 b.2⟩, m) :: l₂)
        (l₁ ++ (a, m) :: (b, m) :: l₂)
  | add_right (a : { r : R.carrier // J.mem r }) (m₁ m₂ : M.carrier) (l₁ l₂) :
      TensorRel J M
        (l₁ ++ (a, M.add m₁ m₂) :: l₂)
        (l₁ ++ (a, m₁) :: (a, m₂) :: l₂)
  | bal (a : { r : R.carrier // J.mem r }) (r : R.carrier) (m : M.carrier) (l₁ l₂) :
      TensorRel J M
        (l₁ ++ (⟨R.mul a.1 r, J.mul_right_mem r a.2⟩, m) :: l₂)
        (l₁ ++ (a, M.smul r m) :: l₂)
  | zero_left (m : M.carrier) (l₁ l₂) :
      TensorRel J M (l₁ ++ (⟨R.zero, J.zero_mem⟩, m) :: l₂) (l₁ ++ l₂)
  | zero_right (a : { r : R.carrier // J.mem r }) (l₁ l₂) :
      TensorRel J M (l₁ ++ (a, M.zero) :: l₂) (l₁ ++ l₂)
  | perm (p q : { r : R.carrier // J.mem r } × M.carrier) (l₁ l₂) :
      TensorRel J M (l₁ ++ p :: q :: l₂) (l₁ ++ q :: p :: l₂)

def TensorProd {R : Ring.{u}} (J : RightIdeal R) (M : LModule R) : Type u :=
  Quot (TensorRel J M)

def listMulSum {R : Ring.{u}} (J : RightIdeal R) (M : LModule R) :
    List ({ r : R.carrier // J.mem r } × M.carrier) → M.carrier
  | [] => M.zero
  | (a, m) :: rest => M.add (M.smul a.1 m) (listMulSum J M rest)

theorem listMulSum_append {R : Ring.{u}} (J : RightIdeal R) (M : LModule R) :
    ∀ l₁ l₂, listMulSum J M (l₁ ++ l₂) = M.add (listMulSum J M l₁) (listMulSum J M l₂)
  | [], l₂ => (M.zero_add _).symm
  | (a, m) :: l₁, l₂ => by
    simp only [List.cons_append, listMulSum]
    rw [listMulSum_append J M l₁ l₂, M.add_assoc]

def tensorMulMap {R : Ring.{u}} (J : RightIdeal R) (M : LModule R) :
    TensorProd J M → M.carrier :=
  Quot.lift (listMulSum J M) (by
    intro l₁ l₂ h
    cases h with
    | add_left a b m u v =>
      simp only [listMulSum_append, listMulSum]
      rw [M.add_smul, M.add_assoc]
    | add_right a m₁ m₂ u v =>
      simp only [listMulSum_append, listMulSum]
      rw [M.smul_add, M.add_assoc]
    | bal a r m u v =>
      simp only [listMulSum_append, listMulSum]
      rw [M.mul_smul]
    | zero_left m u v =>
      simp only [listMulSum_append, listMulSum]
      rw [M.zero_smul, M.zero_add]
    | zero_right a u v =>
      simp only [listMulSum_append, listMulSum]
      rw [M.smul_zero, M.zero_add]
    | perm p q u v =>
      rcases p with ⟨a, m₁⟩; rcases q with ⟨b, m₂⟩
      simp only [listMulSum_append, listMulSum]
      rw [← M.add_assoc (M.smul a.1 m₁), M.add_comm (M.smul a.1 m₁), M.add_assoc])

/-- Tensor flatness criterion: for every right ideal `J`, `J ⊗_R M → M` is injective. -/
def IsTensorFlat {R : Ring.{u}} (M : LModule R) : Prop :=
  ∀ (J : RightIdeal R) (x y : TensorProd J M),
    tensorMulMap J M x = tensorMulMap J M y → x = y

/-- Weak global dimension ≤ 1: every left ideal of `R` is flat. -/
def WeakGlDimLeOne (R : Ring.{u}) : Prop :=
  ∀ (I : LeftIdeal R), IsFlat I.toLModule

namespace TensorProd

variable {R : Ring.{u}} {J : RightIdeal R} {M : LModule R}

def mk (l : List ({ r : R.carrier // J.mem r } × M.carrier)) : TensorProd J M :=
  Quot.mk (TensorRel J M) l

def zero : TensorProd J M := mk []

theorem append_congr_right (l : List ({ r : R.carrier // J.mem r } × M.carrier))
    {a b : List ({ r : R.carrier // J.mem r } × M.carrier)}
    (h : mk a = mk b) : mk (l ++ a) = mk (l ++ b) := by
  have hrel : EqvGen (TensorRel J M) a b := quot_exact h
  clear h
  induction hrel with
  | rel u v huv =>
    apply Quot.sound
    cases huv with
    | add_left x y m l₁ l₂ =>
      simpa only [List.append_assoc] using TensorRel.add_left x y m (l ++ l₁) l₂
    | add_right x m₁ m₂ l₁ l₂ =>
      simpa only [List.append_assoc] using TensorRel.add_right x m₁ m₂ (l ++ l₁) l₂
    | bal x r m l₁ l₂ =>
      simpa only [List.append_assoc] using TensorRel.bal x r m (l ++ l₁) l₂
    | zero_left m l₁ l₂ =>
      simpa only [List.append_assoc] using TensorRel.zero_left m (l ++ l₁) l₂
    | zero_right x l₁ l₂ =>
      simpa only [List.append_assoc] using TensorRel.zero_right x (l ++ l₁) l₂
    | perm p q l₁ l₂ =>
      simpa only [List.append_assoc] using TensorRel.perm p q (l ++ l₁) l₂
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem append_congr_left {a b : List ({ r : R.carrier // J.mem r } × M.carrier)}
    (l : List ({ r : R.carrier // J.mem r } × M.carrier))
    (h : mk a = mk b) : mk (a ++ l) = mk (b ++ l) := by
  have hrel : EqvGen (TensorRel J M) a b := quot_exact h
  clear h
  induction hrel with
  | rel u v huv =>
    apply Quot.sound
    cases huv with
    | add_left x y m l₁ l₂ =>
      simpa only [List.append_assoc, List.cons_append] using TensorRel.add_left x y m l₁ (l₂ ++ l)
    | add_right x m₁ m₂ l₁ l₂ =>
      simpa only [List.append_assoc, List.cons_append] using TensorRel.add_right x m₁ m₂ l₁ (l₂ ++ l)
    | bal x r m l₁ l₂ =>
      simpa only [List.append_assoc, List.cons_append] using TensorRel.bal x r m l₁ (l₂ ++ l)
    | zero_left m l₁ l₂ =>
      simpa only [List.append_assoc, List.cons_append] using TensorRel.zero_left m l₁ (l₂ ++ l)
    | zero_right x l₁ l₂ =>
      simpa only [List.append_assoc, List.cons_append] using TensorRel.zero_right x l₁ (l₂ ++ l)
    | perm p q l₁ l₂ =>
      simpa only [List.append_assoc, List.cons_append] using TensorRel.perm p q l₁ (l₂ ++ l)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

def add : TensorProd J M → TensorProd J M → TensorProd J M :=
  quot_lift₂ (fun l₁ l₂ => mk (l₁ ++ l₂))
    (fun a _ _ h => append_congr_right a (Quot.sound h))
    (fun _ _ b h => append_congr_left b (Quot.sound h))

theorem add_assoc (x y z : TensorProd J M) : add (add x y) z = add x (add y z) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  exact congrArg mk (List.append_assoc a b c)

theorem zero_add (x : TensorProd J M) : add zero x = x := by
  induction x using Quot.ind with | _ _ => rfl

theorem add_zero (x : TensorProd J M) : add x zero = x := by
  induction x using Quot.ind with | _ a =>
  exact congrArg mk (List.append_nil a)

theorem pure_add_left (a b : { r : R.carrier // J.mem r }) (m : M.carrier) :
    mk [(⟨R.add a.1 b.1, J.add_mem a.2 b.2⟩, m)] = add (mk [(a, m)]) (mk [(b, m)]) :=
  Quot.sound (TensorRel.add_left a b m [] [])

theorem pure_add_right (a : { r : R.carrier // J.mem r }) (m₁ m₂ : M.carrier) :
    mk [(a, M.add m₁ m₂)] = add (mk [(a, m₁)]) (mk [(a, m₂)]) :=
  Quot.sound (TensorRel.add_right a m₁ m₂ [] [])

theorem pure_bal (a : { r : R.carrier // J.mem r }) (r : R.carrier) (m : M.carrier) :
    mk [(⟨R.mul a.1 r, J.mul_right_mem r a.2⟩, m)] = mk [(a, M.smul r m)] :=
  Quot.sound (TensorRel.bal a r m [] [])

theorem pure_zero_left (m : M.carrier) :
    mk (J := J) (M := M) [(⟨R.zero, J.zero_mem⟩, m)] = zero :=
  Quot.sound (TensorRel.zero_left m [] [])

theorem pure_zero_right (a : { r : R.carrier // J.mem r }) :
    mk (J := J) (M := M) [(a, M.zero)] = zero :=
  Quot.sound (TensorRel.zero_right a [] [])

theorem add_comm_cons (p : { r : R.carrier // J.mem r } × M.carrier)
    (l : List ({ r : R.carrier // J.mem r } × M.carrier)) :
    mk (p :: l) = mk (l ++ [p]) := by
  induction l with
  | nil => rfl
  | cons q rest ih =>
    have h1 : mk (p :: q :: rest) = mk (q :: p :: rest) :=
      Quot.sound (TensorRel.perm p q [] rest)
    have h2 : mk (q :: p :: rest) = mk ([q] ++ (p :: rest)) := rfl
    have h3 : mk ([q] ++ (p :: rest)) = mk ([q] ++ (rest ++ [p])) :=
      append_congr_right [q] ih
    exact h1.trans (h2.trans h3)

theorem add_comm (x y : TensorProd J M) : add x y = add y x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction a with
  | nil =>
    change mk b = mk (b ++ [])
    rw [List.append_nil]
  | cons p rest ih =>
    have h1 : mk ((p :: rest) ++ b) = mk (p :: (rest ++ b)) := rfl
    have h2 : mk (p :: (rest ++ b)) = mk ((rest ++ b) ++ [p]) := add_comm_cons p (rest ++ b)
    have h3 : mk ((rest ++ b) ++ [p]) = mk ((b ++ rest) ++ [p]) := append_congr_left [p] ih
    have h4 : mk ((b ++ rest) ++ [p]) = mk (b ++ (rest ++ [p])) := congrArg mk (List.append_assoc b rest [p])
    have h5 : mk (b ++ (rest ++ [p])) = mk (b ++ (p :: rest)) :=
      append_congr_right b (add_comm_cons p rest).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

def negList : List ({ r : R.carrier // J.mem r } × M.carrier) →
    List ({ r : R.carrier // J.mem r } × M.carrier)
  | [] => []
  | (a, m) :: rest => (a, M.neg m) :: negList rest

theorem add_negList (l : List ({ r : R.carrier // J.mem r } × M.carrier)) :
    add (mk l) (mk (negList l)) = zero := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, m⟩
    have hstep : add (mk ((a, m) :: rest)) (mk ((a, M.neg m) :: negList rest)) =
        add (add (mk [(a, m)]) (mk [(a, M.neg m)])) (add (mk rest) (mk (negList rest))) := by
      have hL : mk ((a, m) :: rest) = add (mk [(a, m)]) (mk rest) := rfl
      have hR : mk ((a, M.neg m) :: negList rest) = add (mk [(a, M.neg m)]) (mk (negList rest)) := rfl
      rw [hL, hR, add_assoc, ← add_assoc (mk rest), add_comm (mk rest) (mk [(a, M.neg m)]),
          add_assoc (mk [(a, M.neg m)]), ← add_assoc]
    change add (mk ((a, m) :: rest)) (mk ((a, M.neg m) :: negList rest)) = zero
    rw [hstep, ih, add_zero, ← pure_add_right, M.add_neg, pure_zero_right]

def tFinSum : {n : Nat} → (Fin n → TensorProd J M) → TensorProd J M
  | 0, _ => zero
  | n + 1, f => add (tFinSum (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                    (f ⟨n, Nat.lt_succ_self n⟩)

theorem tFinSum_zero : ∀ n, tFinSum (J := J) (M := M) (fun _ : Fin n => zero) = zero
  | 0 => rfl
  | n + 1 => by simp only [tFinSum]; rw [tFinSum_zero n, add_zero]

theorem tFinSum_add : ∀ {n : Nat} (f g : Fin n → TensorProd J M),
    tFinSum (fun i => add (f i) (g i)) = add (tFinSum f) (tFinSum g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [tFinSum]
    rw [tFinSum_add]
    rw [add_assoc, ← add_assoc (tFinSum (fun i : Fin n => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)),
        add_comm (tFinSum (fun i : Fin n => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨n, Nat.lt_succ_self n⟩),
        add_assoc (f ⟨n, Nat.lt_succ_self n⟩), ← add_assoc]

theorem tFinSum_swap : ∀ {n k : Nat} (f : Fin n → Fin k → TensorProd J M),
    tFinSum (fun i => tFinSum (fun j => f i j)) = tFinSum (fun j => tFinSum (fun i => f i j))
  | 0, k, _ => (tFinSum_zero k).symm
  | n + 1, k, f => by
    simp only [tFinSum]
    rw [tFinSum_swap (fun i j => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j), ← tFinSum_add]

theorem pure_finSum_right (a : { r : R.carrier // J.mem r }) :
    ∀ {n : Nat} (f : Fin n → M.carrier),
      mk [(a, finSum M f)] = tFinSum (fun i => mk [(a, f i)])
  | 0, _ => pure_zero_right a
  | n + 1, f => by
    simp only [finSum, tFinSum]
    rw [pure_add_right, pure_finSum_right a (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]

theorem finSumR_mem_rightIdeal (J : RightIdeal R) :
    ∀ {n : Nat} (f : Fin n → { r : R.carrier // J.mem r }),
      J.mem (finSumR R (fun i => (f i).1))
  | 0, _ => J.zero_mem
  | n + 1, f => J.add_mem (finSumR_mem_rightIdeal J (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                          (f ⟨n, Nat.lt_succ_self n⟩).2

theorem pure_finSum_left (m : M.carrier) :
    ∀ {n : Nat} (f : Fin n → { r : R.carrier // J.mem r }),
      mk [(⟨finSumR R (fun i => (f i).1), finSumR_mem_rightIdeal J f⟩, m)] =
      tFinSum (fun i => mk [(f i, m)])
  | 0, _ => pure_zero_left m
  | n + 1, f => by
    simp only [finSumR, tFinSum]
    rw [pure_add_left ⟨finSumR R (fun i : Fin n => (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1),
          finSumR_mem_rightIdeal J (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)⟩
          (f ⟨n, Nat.lt_succ_self n⟩) m]
    rw [pure_finSum_left m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]

end TensorProd

/-! ### Direction 1: `IsFlat → IsTensorFlat` -/

theorem isFlat_implies_isTensorFlat {R : Ring.{u}} {M : LModule R} (hflat : IsFlat M) :
    IsTensorFlat M := by
  intro J x y hxy
  suffices hzero : ∀ (l : List ({ r : R.carrier // J.mem r } × M.carrier)),
      listMulSum J M l = M.zero → TensorProd.mk l = TensorProd.zero by
    induction x using Quot.ind with | _ l₁ =>
    induction y using Quot.ind with | _ l₂ =>
    have hdiff : listMulSum J M (l₁ ++ TensorProd.negList l₂) = M.zero := by
      rw [listMulSum_append]
      have hneg : ∀ l, listMulSum J M (TensorProd.negList l) = M.neg (listMulSum J M l) := by
        intro l; induction l with
        | nil => exact M.neg_zero.symm
        | cons p rest ih =>
          rcases p with ⟨a, m⟩
          simp only [TensorProd.negList, listMulSum]
          rw [ih, M.smul_neg, M.neg_add_rev]
      rw [hneg l₂]
      change M.add (listMulSum J M l₁) (M.neg (listMulSum J M l₂)) = M.zero
      have hxy' : listMulSum J M l₁ = listMulSum J M l₂ := hxy
      rw [hxy', M.add_neg]
    have hz := hzero (l₁ ++ TensorProd.negList l₂) hdiff
    calc TensorProd.mk l₁
        = TensorProd.add (TensorProd.mk l₁) TensorProd.zero := (TensorProd.add_zero _).symm
      _ = TensorProd.add (TensorProd.mk l₁) (TensorProd.add (TensorProd.mk l₂) (TensorProd.mk (TensorProd.negList l₂))) := by
          rw [TensorProd.add_negList]
      _ = TensorProd.add (TensorProd.add (TensorProd.mk l₁) (TensorProd.mk (TensorProd.negList l₂))) (TensorProd.mk l₂) := by
          rw [TensorProd.add_comm (TensorProd.mk l₂), ← TensorProd.add_assoc]
      _ = TensorProd.add (TensorProd.mk (l₁ ++ TensorProd.negList l₂)) (TensorProd.mk l₂) := rfl
      _ = TensorProd.add TensorProd.zero (TensorProd.mk l₂) := by rw [hz]
      _ = TensorProd.mk l₂ := TensorProd.zero_add _
  intro l hl
  let n := l.length
  let r : Fin n → R.carrier := fun i => (l.get i).1.1
  let rmem : ∀ i : Fin n, J.mem (r i) := fun i => (l.get i).1.2
  let m : Fin n → M.carrier := fun i => (l.get i).2
  have hsum_eq : ∀ (xs : List ({ r : R.carrier // J.mem r } × M.carrier)),
      listMulSum J M xs = finSum M (fun i : Fin xs.length => M.smul (xs.get i).1.1 (xs.get i).2) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨a, m₀⟩
      have hfin_cons : ∀ {k : Nat} (f : Fin (k + 1) → M.carrier),
          finSum M f = M.add (f ⟨0, Nat.zero_lt_succ k⟩)
                             (finSum M (fun i : Fin k => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) := by
        intro k
        induction k with
        | zero =>
          intro f; simp only [finSum, M.zero_add, M.add_zero]
        | succ k ihk =>
          intro f
          change M.add (finSum M (fun i : Fin (k + 1) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                       (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = _
          rw [ihk, M.add_assoc]; rfl
      simp only [listMulSum]
      rw [hfin_cons]
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [ih]; rfl
  have htsum_eq : ∀ (xs : List ({ r : R.carrier // J.mem r } × M.carrier)),
      TensorProd.mk xs = TensorProd.tFinSum (fun i : Fin xs.length => TensorProd.mk [xs.get i]) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons p rest ih =>
      have htfin_cons : ∀ {k : Nat} (f : Fin (k + 1) → TensorProd J M),
          TensorProd.tFinSum f = TensorProd.add (f ⟨0, Nat.zero_lt_succ k⟩)
            (TensorProd.tFinSum (fun i : Fin k => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) := by
        intro k; induction k with
        | zero => intro f; simp only [TensorProd.tFinSum, TensorProd.zero_add, TensorProd.add_zero]
        | succ k ihk =>
          intro f
          change TensorProd.add (TensorProd.tFinSum (fun i : Fin (k + 1) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                                (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = _
          rw [ihk, TensorProd.add_assoc]; rfl
      rw [htfin_cons]
      have h1 : TensorProd.mk (p :: rest) = TensorProd.add (TensorProd.mk [p]) (TensorProd.mk rest) := rfl
      rw [h1, ih]; rfl
  have hrel0 : finSum M (fun i => M.smul (r i) (m i)) = M.zero := by
    rw [← hsum_eq l]; exact hl
  obtain ⟨k, a, y, hm, hra⟩ := hflat n r m hrel0
  rw [htsum_eq l]
  have htcongr : ∀ {d : Nat} {f g : Fin d → TensorProd J M},
      (∀ i, f i = g i) → TensorProd.tFinSum f = TensorProd.tFinSum g := by
    intro d; induction d with
    | zero => intros; rfl
    | succ d ihd =>
      intro f g hfg; simp only [TensorProd.tFinSum]
      rw [ihd (fun i => hfg ⟨i.1, Nat.lt_succ_of_lt i.2⟩), hfg ⟨d, Nat.lt_succ_self d⟩]
  have h1 : TensorProd.tFinSum (fun i : Fin n => TensorProd.mk [l.get i]) =
      TensorProd.tFinSum (fun i : Fin n =>
        TensorProd.tFinSum (fun j : Fin k =>
          TensorProd.mk [(⟨R.mul (r i) (a i j), J.mul_right_mem (a i j) (rmem i)⟩, y j)])) := by
    apply htcongr; intro i
    have hpair : l.get i = (⟨r i, rmem i⟩, m i) := rfl
    rw [hpair, hm i, TensorProd.pure_finSum_right]
    apply htcongr; intro j
    exact (TensorProd.pure_bal ⟨r i, rmem i⟩ (a i j) (y j)).symm
  rw [h1, TensorProd.tFinSum_swap]
  have h2 : ∀ j : Fin k,
      TensorProd.tFinSum (fun i : Fin n =>
        TensorProd.mk [(⟨R.mul (r i) (a i j), J.mul_right_mem (a i j) (rmem i)⟩, y j)]) =
      TensorProd.zero := by
    intro j
    rw [← TensorProd.pure_finSum_left (y j)
        (fun i : Fin n => ⟨R.mul (r i) (a i j), J.mul_right_mem (a i j) (rmem i)⟩)]
    have hsub : (⟨finSumR R (fun i => R.mul (r i) (a i j)),
        TensorProd.finSumR_mem_rightIdeal J
          (fun i : Fin n => ⟨R.mul (r i) (a i j), J.mul_right_mem (a i j) (rmem i)⟩)⟩ :
        { x : R.carrier // J.mem x }) = ⟨R.zero, J.zero_mem⟩ :=
      Subtype.ext (hra j)
    rw [hsub]
    exact TensorProd.pure_zero_left (y j)
  rw [htcongr h2, TensorProd.tFinSum_zero]

/-! ### Direction 2: `IsTensorFlat → IsFlat` -/

theorem isTensorFlat_implies_isFlat {R : Ring.{u}} {M : LModule R} (htf : IsTensorFlat M) :
    IsFlat M := by
  intro n r m hsum
  let J : RightIdeal R := {
    mem := fun x => ∃ b : Fin n → R.carrier, x = finSumR R (fun i => R.mul (r i) (b i))
    zero_mem := ⟨fun _ => R.zero, by
      rw [finSumR_congr R (g := fun _ => R.zero) (fun i => R.mul_zero (r i)), finSumR_zero]⟩
    add_mem := fun ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ => ⟨fun i => R.add (b₁ i) (b₂ i), by
      rw [hb₁, hb₂, ← finSumR_add R]
      apply finSumR_congr R; intro i; exact (R.left_distrib (r i) (b₁ i) (b₂ i)).symm⟩
    neg_mem := fun ⟨b, hb⟩ => ⟨fun i => R.neg (b i), by
      rw [hb, finSumR_neg R]
      apply finSumR_congr R; intro i; exact (R.mul_neg (r i) (b i)).symm⟩
    mul_right_mem := fun s ⟨b, hb⟩ => ⟨fun i => R.mul (b i) s, by
      rw [hb, finSumR_mul_right R s]
      apply finSumR_congr R; intro i; exact R.mul_assoc (r i) (b i) s⟩
  }
  have hr_mem : ∀ i : Fin n, J.mem (r i) := fun i =>
    ⟨fun j => if j = i then R.one else R.zero, by
      have h1 : finSumR R (fun j => R.mul (r j) (if j = i then R.one else R.zero)) =
          finSumR R (fun j => if j = i then r i else R.zero) := by
        apply finSumR_congr R; intro j
        by_cases hj : j = i
        · subst hj; simp [R.mul_one]
        · simp [hj, R.mul_zero]
      rw [h1, finSumR_single R i (r i)]⟩
  let Mn : LModule R := FinPower n M
  let inS : Mn.carrier → Prop := fun v =>
    ∃ (k : Nat) (a : Fin n → Fin k → R.carrier) (y : Fin k → M.carrier),
      (∀ i, v i = finSum M (fun j => M.smul (a i j) (y j))) ∧
      (∀ j, finSumR R (fun i => R.mul (r i) (a i j)) = R.zero)
  have S_zero : inS Mn.zero :=
    ⟨0, fun _ j => Fin.elim0 j, fun j => Fin.elim0 j, fun _ => rfl, fun j => Fin.elim0 j⟩
  have S_add : ∀ {v₁ v₂}, inS v₁ → inS v₂ → inS (Mn.add v₁ v₂) := by
    intro v₁ v₂ ⟨k₁, a₁, y₁, hv₁, ha₁⟩ ⟨k₂, a₂, y₂, hv₂, ha₂⟩
    refine ⟨k₁ + k₂,
      fun i j => if h : j.1 < k₁ then a₁ i ⟨j.1, h⟩
                 else a₂ i ⟨j.1 - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.2⟩,
      fun j => if h : j.1 < k₁ then y₁ ⟨j.1, h⟩
               else y₂ ⟨j.1 - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.2⟩,
      ?_, ?_⟩
    · have hsplit : ∀ {d₁ d₂ : Nat} (N : LModule R) (f : Fin (d₁ + d₂) → N.carrier),
          finSum N f = N.add
            (finSum N (fun j : Fin d₁ => f ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right d₁ d₂)⟩))
            (finSum N (fun j : Fin d₂ => f ⟨d₁ + j.1, Nat.add_lt_add_left j.2 d₁⟩)) := by
        intro d₁ d₂ N; induction d₂ with
        | zero => intro f; simp only [finSum, N.add_zero]; rfl
        | succ d₂ ih =>
          intro f
          change N.add (finSum N (fun j : Fin (d₁ + d₂) => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
                       (f ⟨d₁ + d₂, Nat.lt_succ_self (d₁ + d₂)⟩) = _
          rw [ih, N.add_assoc]; rfl
      intro i; rw [hsplit M]
      have hL : finSum M (fun j : Fin k₁ =>
          M.smul (if h : j.1 < k₁ then a₁ i ⟨j.1, h⟩
                  else a₂ i ⟨j.1 - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.lt_of_lt_of_le j.2 (Nat.le_add_right k₁ k₂))⟩)
                 (if h : j.1 < k₁ then y₁ ⟨j.1, h⟩
                  else y₂ ⟨j.1 - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.lt_of_lt_of_le j.2 (Nat.le_add_right k₁ k₂))⟩)) = v₁ i := by
        rw [hv₁ i]; apply finSum_congr M; intro j; simp [j.2]
      have hR : finSum M (fun j : Fin k₂ =>
          M.smul (if h : k₁ + j.1 < k₁ then a₁ i ⟨k₁ + j.1, h⟩
                  else a₂ i ⟨k₁ + j.1 - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.add_lt_add_left j.2 k₁)⟩)
                 (if h : k₁ + j.1 < k₁ then y₁ ⟨k₁ + j.1, h⟩
                  else y₂ ⟨k₁ + j.1 - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.add_lt_add_left j.2 k₁)⟩)) = v₂ i := by
        rw [hv₂ i]; apply finSum_congr M; intro j
        have hnot : ¬ (k₁ + j.1 < k₁) := Nat.not_lt.mpr (Nat.le_add_right k₁ j.1)
        simp only [hnot, dite_false]
        have hsub : k₁ + j.1 - k₁ = j.1 := Nat.add_sub_cancel_left k₁ j.1
        congr 1
        · congr 1; exact Fin.ext hsub
        · congr 1; exact Fin.ext hsub
      rw [hL, hR]; rfl
    · intro j
      by_cases h : j.1 < k₁
      · simp only [h, dite_true]; exact ha₁ ⟨j.1, h⟩
      · simp only [h, dite_false]; exact ha₂ ⟨j.1 - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.2⟩
  have S_neg : ∀ {v}, inS v → inS (Mn.neg v) := by
    intro v ⟨k, a, y, hv, ha⟩
    refine ⟨k, a, fun j => M.neg (y j), ?_, ha⟩
    intro i; change M.neg (v i) = _
    rw [hv i, finSum_neg M]
    apply finSum_congr M; intro j; exact (M.smul_neg (a i j) (y j)).symm
  let QRel : Mn.carrier → Mn.carrier → Prop := fun u v => inS (Mn.sub u v)
  let Q := Quot QRel
  let qmk : Mn.carrier → Q := Quot.mk QRel
  have qrel_refl : ∀ u, QRel u u := fun u => by
    unfold QRel LModule.sub; rw [Mn.add_neg]; exact S_zero
  have qrel_symm : ∀ {u v}, QRel u v → QRel v u := fun h => by
    unfold QRel at h ⊢; rw [← Mn.neg_sub]; exact S_neg h
  have qrel_trans : ∀ {u v w}, QRel u v → QRel v w → QRel u w := by
    intro u v w h1 h2
    unfold QRel at h1 h2 ⊢; rw [← Mn.sub_add_sub u v w]; exact S_add h1 h2
  have q_exact : ∀ {u v}, qmk u = qmk v → inS (Mn.sub u v) := by
    intro u v h
    have hrel : EqvGen QRel u v := quot_exact h
    clear h
    induction hrel with
    | rel _ _ h' => exact h'
    | refl a => exact qrel_refl a
    | symm _ _ _ ih => exact qrel_symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact qrel_trans ih1 ih2
  have syz_inS : ∀ (b : Fin n → R.carrier) (x : M.carrier),
      finSumR R (fun i => R.mul (r i) (b i)) = R.zero →
      inS (fun i => M.smul (b i) x) := by
    intro b x hb
    refine ⟨1, fun i _ => b i, fun _ => x, ?_, ?_⟩
    · intro i; simp only [finSum, M.zero_add]
    · intro _; exact hb
  let pairVal (a : { x : R.carrier // J.mem x }) (x : M.carrier) : Mn.carrier :=
    let b := Classical.choose a.2
    fun i => M.smul (b i) x
  have pairVal_indep : ∀ (a : { x : R.carrier // J.mem x }) (b : Fin n → R.carrier) (x : M.carrier),
      a.1 = finSumR R (fun i => R.mul (r i) (b i)) →
      qmk (pairVal a x) = qmk (fun i => M.smul (b i) x) := by
    intro a b x hb
    apply Quot.sound
    let b₀ := Classical.choose a.2
    have hb₀ : a.1 = finSumR R (fun i => R.mul (r i) (b₀ i)) := Classical.choose_spec a.2
    have hdiff : finSumR R (fun i => R.mul (r i) (R.sub (b₀ i) (b i))) = R.zero := by
      have h1 : finSumR R (fun i => R.mul (r i) (R.sub (b₀ i) (b i))) =
          R.sub (finSumR R (fun i => R.mul (r i) (b₀ i)))
                (finSumR R (fun i => R.mul (r i) (b i))) := by
        unfold Ring.sub
        rw [finSumR_neg R, ← finSumR_add R]
        apply finSumR_congr R; intro i; rw [R.left_distrib, R.mul_neg]
      rw [h1, ← hb₀, ← hb, R.sub_self]
    have hEq : Mn.sub (pairVal a x) (fun i => M.smul (b i) x) =
        fun i => M.smul (R.sub (b₀ i) (b i)) x := by
      funext i; change M.sub (M.smul (b₀ i) x) (M.smul (b i) x) = _
      unfold LModule.sub Ring.sub; rw [M.add_smul, M.neg_smul]
    change inS (Mn.sub (pairVal a x) (fun i => M.smul (b i) x))
    rw [hEq]
    exact syz_inS (fun i => R.sub (b₀ i) (b i)) x hdiff
  let listVal : List ({ x : R.carrier // J.mem x } × M.carrier) → Mn.carrier :=
    List.foldr (fun p acc => Mn.add (pairVal p.1 p.2) acc) Mn.zero
  have listVal_nil : listVal [] = Mn.zero := rfl
  have listVal_cons : ∀ p rest, listVal (p :: rest) = Mn.add (pairVal p.1 p.2) (listVal rest) :=
    fun _ _ => rfl
  have listVal_append : ∀ l₁ l₂, listVal (l₁ ++ l₂) = Mn.add (listVal l₁) (listVal l₂) := by
    intro l₁ l₂; induction l₁ with
    | nil => exact (Mn.zero_add _).symm
    | cons p rest ih =>
      simp only [List.cons_append, listVal_cons]; rw [ih, Mn.add_assoc]
  have qadd_congr : ∀ {u₁ u₂ v₁ v₂}, qmk u₁ = qmk u₂ → qmk v₁ = qmk v₂ →
      qmk (Mn.add u₁ v₁) = qmk (Mn.add u₂ v₂) := by
    intro u₁ u₂ v₁ v₂ hu hv
    apply Quot.sound
    have heq : Mn.sub (Mn.add u₁ v₁) (Mn.add u₂ v₂) = Mn.add (Mn.sub u₁ u₂) (Mn.sub v₁ v₂) := by
      unfold LModule.sub
      rw [Mn.neg_add_rev, Mn.add_assoc, ← Mn.add_assoc v₁, Mn.add_comm v₁ (Mn.neg u₂),
          Mn.add_assoc (Mn.neg u₂), ← Mn.add_assoc]
    change inS (Mn.sub (Mn.add u₁ v₁) (Mn.add u₂ v₂))
    rw [heq]; exact S_add (q_exact hu) (q_exact hv)
  let Φ : TensorProd J M → Q :=
    Quot.lift (fun l => qmk (listVal l)) (by
      intro l₁ l₂ h
      cases h with
      | add_left a b x u v =>
        simp only [listVal_append, listVal_cons]
        apply qadd_congr rfl; rw [← Mn.add_assoc]; apply qadd_congr _ rfl
        let ba := Classical.choose a.2
        let bb := Classical.choose b.2
        have hab : R.add a.1 b.1 = finSumR R (fun i => R.mul (r i) (R.add (ba i) (bb i))) := by
          rw [Classical.choose_spec a.2, Classical.choose_spec b.2, ← finSumR_add R]
          apply finSumR_congr R; intro i; exact (R.left_distrib (r i) (ba i) (bb i)).symm
        rw [pairVal_indep ⟨R.add a.1 b.1, J.add_mem a.2 b.2⟩ (fun i => R.add (ba i) (bb i)) x hab]
        congr 1; funext i; exact M.add_smul (ba i) (bb i) x
      | add_right a x₁ x₂ u v =>
        simp only [listVal_append, listVal_cons]
        apply qadd_congr rfl; rw [← Mn.add_assoc]; apply qadd_congr _ rfl
        congr 1; funext i; exact M.smul_add (Classical.choose a.2 i) x₁ x₂
      | bal a s x u v =>
        simp only [listVal_append, listVal_cons]
        apply qadd_congr rfl; apply qadd_congr _ rfl
        let ba := Classical.choose a.2
        have has : R.mul a.1 s = finSumR R (fun i => R.mul (r i) (R.mul (ba i) s)) := by
          rw [Classical.choose_spec a.2, finSumR_mul_right R s]
          apply finSumR_congr R; intro i; exact R.mul_assoc (r i) (ba i) s
        rw [pairVal_indep ⟨R.mul a.1 s, J.mul_right_mem s a.2⟩ (fun i => R.mul (ba i) s) x has]
        congr 1; funext i; exact M.mul_smul (ba i) s x
      | zero_left x u v =>
        simp only [listVal_append, listVal_cons]
        apply qadd_congr rfl
        have hz : R.zero = finSumR R (fun i => R.mul (r i) R.zero) := by
          rw [finSumR_congr R (g := fun _ => R.zero) (fun i => R.mul_zero (r i)), finSumR_zero]
        have hpz : qmk (pairVal ⟨R.zero, J.zero_mem⟩ x) = qmk Mn.zero := by
          rw [pairVal_indep ⟨R.zero, J.zero_mem⟩ (fun _ => R.zero) x hz]
          congr 1; funext i; exact M.zero_smul x
        rw [qadd_congr hpz rfl, Mn.zero_add]
      | zero_right a u v =>
        simp only [listVal_append, listVal_cons]
        apply qadd_congr rfl
        have hpz : pairVal a M.zero = Mn.zero := funext (fun i => M.smul_zero _)
        rw [hpz, Mn.zero_add]
      | perm p q u v =>
        rcases p with ⟨a, x₁⟩; rcases q with ⟨b, x₂⟩
        simp only [listVal_append, listVal_cons]
        rw [← Mn.add_assoc (pairVal a x₁), Mn.add_comm (pairVal a x₁), Mn.add_assoc])
  let z : TensorProd J M :=
    TensorProd.tFinSum (fun i : Fin n => TensorProd.mk [(⟨r i, hr_mem i⟩, m i)])
  have hmul_tFinSum : ∀ {d : Nat} (f : Fin d → TensorProd J M),
      tensorMulMap J M (TensorProd.tFinSum f) = finSum M (fun i => tensorMulMap J M (f i)) := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ihd =>
      intro f; simp only [TensorProd.tFinSum, finSum]
      have hadd_mul : ∀ x y, tensorMulMap J M (TensorProd.add x y) =
          M.add (tensorMulMap J M x) (tensorMulMap J M y) := by
        intro x y
        induction x using Quot.ind with | _ l₁ =>
        induction y using Quot.ind with | _ l₂ =>
        exact listMulSum_append J M l₁ l₂
      rw [hadd_mul, ihd]
  have hz_zero : z = TensorProd.zero := by
    apply htf J z TensorProd.zero
    rw [hmul_tFinSum]
    have h1 : finSum M (fun i => tensorMulMap J M (TensorProd.mk [(⟨r i, hr_mem i⟩, m i)])) =
        finSum M (fun i => M.smul (r i) (m i)) := by
      apply finSum_congr M; intro i
      change M.add (M.smul (r i) (m i)) M.zero = _; exact M.add_zero _
    rw [h1, hsum]; rfl
  have hΦ_add : ∀ x y u v, Φ x = qmk u → Φ y = qmk v → Φ (TensorProd.add x y) = qmk (Mn.add u v) := by
    intro x y
    induction x using Quot.ind with | _ l₁ =>
    induction y using Quot.ind with | _ l₂ =>
    intro u v hu hv
    change qmk (listVal (l₁ ++ l₂)) = qmk (Mn.add u v)
    rw [listVal_append]; exact qadd_congr hu hv
  have hΦ_tFinSum : ∀ {d : Nat} (f : Fin d → TensorProd J M) (g : Fin d → Mn.carrier),
      (∀ i, Φ (f i) = qmk (g i)) → Φ (TensorProd.tFinSum f) = qmk (finSum Mn g) := by
    intro d; induction d with
    | zero => intro _ _ _; rfl
    | succ d ihd =>
      intro f g hfg; simp only [TensorProd.tFinSum, finSum]
      exact hΦ_add _ _ _ _ (ihd _ _ (fun i => hfg ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                           (hfg ⟨d, Nat.lt_succ_self d⟩)
  have hΦ_term : ∀ i : Fin n,
      Φ (TensorProd.mk [(⟨r i, hr_mem i⟩, m i)]) =
      qmk (fun j : Fin n => if j = i then m i else M.zero) := by
    intro i
    change qmk (Mn.add (pairVal ⟨r i, hr_mem i⟩ (m i)) Mn.zero) = _
    rw [Mn.add_zero]
    have hrep : r i = finSumR R (fun j => R.mul (r j) (if j = i then R.one else R.zero)) := by
      have h1 : finSumR R (fun j => R.mul (r j) (if j = i then R.one else R.zero)) =
          finSumR R (fun j => if j = i then r i else R.zero) := by
        apply finSumR_congr R; intro j
        by_cases hj : j = i
        · subst hj; simp [R.mul_one]
        · simp [hj, R.mul_zero]
      rw [h1, finSumR_single R i (r i)]
    rw [pairVal_indep ⟨r i, hr_mem i⟩ (fun j => if j = i then R.one else R.zero) (m i) hrep]
    congr 1; funext j
    by_cases hj : j = i
    · subst hj; simp [M.one_smul]
    · simp [hj, M.zero_smul]
  have hΦz : Φ z = qmk m := by
    rw [hΦ_tFinSum _ (fun i j => if j = i then m i else M.zero) hΦ_term]
    congr 1; funext j
    have heval := finSum_eval_finPower (m := n) (M := M) j
      (fun i : Fin n => fun j' : Fin n => if j' = i then m i else M.zero)
    rw [heval]
    have h1 : finSum M (fun i : Fin n => if j = i then m i else M.zero) =
        finSum M (fun i : Fin n => if i = j then m j else M.zero) := by
      apply finSum_congr M; intro i
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h; simp [h, h']
    rw [h1, finSum_single M j (m j)]
  have hqm : qmk m = qmk Mn.zero := by rw [← hΦz, hz_zero]; rfl
  have hm_inS := q_exact hqm
  have hsub0 : Mn.sub m Mn.zero = m := by
    funext i; change M.sub (m i) M.zero = m i; unfold LModule.sub; rw [M.neg_zero, M.add_zero]
  rw [hsub0] at hm_inS
  exact hm_inS

theorem isFlat_iff_isTensorFlat {R : Ring.{u}} (M : LModule R) :
    IsFlat M ↔ IsTensorFlat M :=
  ⟨isFlat_implies_isTensorFlat, isTensorFlat_implies_isFlat⟩

/-! ### Weak Global Dimension ≤ 1: Submodules of Flat Modules are Flat -/

def IsRightFlat {R : Ring.{u}} (J : RightIdeal R) : Prop :=
  ∀ (n : Nat) (x : Fin n → { r : R.carrier // J.mem r }) (r : Fin n → R.carrier),
    finSumR R (fun i => R.mul (x i).1 (r i)) = R.zero →
    ∃ (k : Nat) (y : Fin k → { r : R.carrier // J.mem r }) (a : Fin k → Fin n → R.carrier),
      (∀ i, (x i).1 = finSumR R (fun j => R.mul (y j).1 (a j i))) ∧
      (∀ j, finSumR R (fun i => R.mul (a j i) (r i)) = R.zero)

theorem weakGlDimLeOne_rightIdeal_flat {R : Ring.{u}} (hw : WeakGlDimLeOne R) (J : RightIdeal R) :
    IsRightFlat J := by
  intro n x r hsum
  let I : LeftIdeal R := {
    mem := fun t => ∃ b : Fin n → R.carrier, t = finSumR R (fun i => R.mul (b i) (r i))
    zero_mem := ⟨fun _ => R.zero, by
      rw [finSumR_congr R (g := fun _ => R.zero) (fun i => R.zero_mul (r i)), finSumR_zero]⟩
    add_mem := fun ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ => ⟨fun i => R.add (b₁ i) (b₂ i), by
      change R.add _ _ = _
      rw [hb₁, hb₂, ← finSumR_add R]
      apply finSumR_congr R; intro i; exact (R.right_distrib (b₁ i) (b₂ i) (r i)).symm⟩
    neg_mem := fun ⟨b, hb⟩ => ⟨fun i => R.neg (b i), by
      change R.neg _ = _
      rw [hb, finSumR_neg R]
      apply finSumR_congr R; intro i; exact (R.neg_mul (b i) (r i)).symm⟩
    smul_mem := fun s {_} ⟨b, hb⟩ => ⟨fun i => R.mul s (b i), by
      change R.mul s _ = _
      rw [hb, finSumR_mul_left R s]
      apply finSumR_congr R; intro i; exact (R.mul_assoc s (b i) (r i)).symm⟩
  }
  have hr_mem : ∀ i : Fin n, I.mem (r i) := fun i =>
    ⟨fun j => if j = i then R.one else R.zero, by
      have h1 : finSumR R (fun j => R.mul (if j = i then R.one else R.zero) (r j)) =
          finSumR R (fun j => if j = i then r i else R.zero) := by
        apply finSumR_congr R; intro j
        by_cases hj : j = i
        · subst hj; simp [R.one_mul]
        · simp [hj, R.zero_mul]
      rw [h1, finSumR_single R i (r i)]⟩
  have hsumI : finSum I.toLModule (fun i => I.toLModule.smul (x i).1 ⟨r i, hr_mem i⟩) =
      I.toLModule.zero := by
    apply Subtype.ext
    have hval : ∀ {d : Nat} (f : Fin d → I.toLModule.carrier),
        (finSum I.toLModule f).1 = finSumR R (fun i => (f i).1) := by
      intro d; induction d with
      | zero => intro _; rfl
      | succ d ihd =>
        intro f
        change R.add (finSum I.toLModule (fun i : Fin d => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).1 (f ⟨d, Nat.lt_succ_self d⟩).1 = _
        rw [ihd]; rfl
    rw [hval]; exact hsum
  have htfI : IsTensorFlat I.toLModule := isFlat_implies_isTensorFlat (hw I)
  let z : TensorProd J I.toLModule :=
    TensorProd.tFinSum (fun i : Fin n => TensorProd.mk [(x i, ⟨r i, hr_mem i⟩)])
  have hmul_tFinSum : ∀ {d : Nat} (f : Fin d → TensorProd J I.toLModule),
      tensorMulMap J I.toLModule (TensorProd.tFinSum f) =
      finSum I.toLModule (fun i => tensorMulMap J I.toLModule (f i)) := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ihd =>
      intro f; simp only [TensorProd.tFinSum, finSum]
      have hadd_mul : ∀ u v, tensorMulMap J I.toLModule (TensorProd.add u v) =
          I.toLModule.add (tensorMulMap J I.toLModule u) (tensorMulMap J I.toLModule v) := by
        intro u v
        induction u using Quot.ind with | _ l₁ =>
        induction v using Quot.ind with | _ l₂ =>
        exact listMulSum_append J I.toLModule l₁ l₂
      rw [hadd_mul, ihd]
  have hz_zero : z = TensorProd.zero := by
    apply htfI J z TensorProd.zero
    rw [hmul_tFinSum]
    have h1 : finSum I.toLModule (fun i => tensorMulMap J I.toLModule (TensorProd.mk [(x i, ⟨r i, hr_mem i⟩)])) =
        finSum I.toLModule (fun i => I.toLModule.smul (x i).1 ⟨r i, hr_mem i⟩) := by
      apply finSum_congr I.toLModule; intro i
      change I.toLModule.add (I.toLModule.smul (x i).1 ⟨r i, hr_mem i⟩) I.toLModule.zero = _
      exact I.toLModule.add_zero _
    rw [h1, hsumI]; rfl
  let Jn := Fin n → { t : R.carrier // J.mem t }
  let Jzero : Jn := fun _ => ⟨R.zero, J.zero_mem⟩
  let Jadd : Jn → Jn → Jn := fun u v i => ⟨R.add (u i).1 (v i).1, J.add_mem (u i).2 (v i).2⟩
  let Jneg : Jn → Jn := fun u i => ⟨R.neg (u i).1, J.neg_mem (u i).2⟩
  let Jsub : Jn → Jn → Jn := fun u v => Jadd u (Jneg v)
  let inK : Jn → Prop := fun v =>
    ∃ (k : Nat) (y : Fin k → { t : R.carrier // J.mem t }) (a : Fin k → Fin n → R.carrier),
      (∀ i, (v i).1 = finSumR R (fun j => R.mul (y j).1 (a j i))) ∧
      (∀ j, finSumR R (fun i => R.mul (a j i) (r i)) = R.zero)
  have K_zero : inK Jzero :=
    ⟨0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun _ => rfl, fun j => Fin.elim0 j⟩
  have K_add : ∀ {v₁ v₂}, inK v₁ → inK v₂ → inK (Jadd v₁ v₂) := by
    intro v₁ v₂ ⟨k₁, y₁, a₁, hv₁, ha₁⟩ ⟨k₂, y₂, a₂, hv₂, ha₂⟩
    refine ⟨k₁ + k₂,
      fun j => if h : j.1 < k₁ then y₁ ⟨j.1, h⟩
               else y₂ ⟨j.1 - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.2⟩,
      fun j i => if h : j.1 < k₁ then a₁ ⟨j.1, h⟩ i
                 else a₂ ⟨j.1 - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.2⟩ i,
      ?_, ?_⟩
    · have hsplit : ∀ {d₁ d₂ : Nat} (f : Fin (d₁ + d₂) → R.carrier),
          finSumR R f = R.add
            (finSumR R (fun j : Fin d₁ => f ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right d₁ d₂)⟩))
            (finSumR R (fun j : Fin d₂ => f ⟨d₁ + j.1, Nat.add_lt_add_left j.2 d₁⟩)) := by
        intro d₁ d₂; induction d₂ with
        | zero => intro f; simp only [finSumR, R.add_zero]; rfl
        | succ d₂ ih =>
          intro f
          change R.add (finSumR R (fun j : Fin (d₁ + d₂) => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
                       (f ⟨d₁ + d₂, Nat.lt_succ_self (d₁ + d₂)⟩) = _
          rw [ih, R.add_assoc]; rfl
      intro i; rw [hsplit]
      have hL : finSumR R (fun j : Fin k₁ =>
          R.mul (if h : j.1 < k₁ then y₁ ⟨j.1, h⟩
                 else y₂ ⟨j.1 - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.lt_of_lt_of_le j.2 (Nat.le_add_right k₁ k₂))⟩).1
                (if h : j.1 < k₁ then a₁ ⟨j.1, h⟩ i
                 else a₂ ⟨j.1 - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.lt_of_lt_of_le j.2 (Nat.le_add_right k₁ k₂))⟩ i)) = (v₁ i).1 := by
        rw [hv₁ i]; apply finSumR_congr R; intro j; simp [j.2]
      have hR : finSumR R (fun j : Fin k₂ =>
          R.mul (if h : k₁ + j.1 < k₁ then y₁ ⟨k₁ + j.1, h⟩
                 else y₂ ⟨k₁ + j.1 - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.add_lt_add_left j.2 k₁)⟩).1
                (if h : k₁ + j.1 < k₁ then a₁ ⟨k₁ + j.1, h⟩ i
                 else a₂ ⟨k₁ + j.1 - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.add_lt_add_left j.2 k₁)⟩ i)) = (v₂ i).1 := by
        rw [hv₂ i]; apply finSumR_congr R; intro j
        have hnot : ¬ (k₁ + j.1 < k₁) := Nat.not_lt.mpr (Nat.le_add_right k₁ j.1)
        simp only [hnot, dite_false]
        have hsub : k₁ + j.1 - k₁ = j.1 := Nat.add_sub_cancel_left k₁ j.1
        congr 1
        · congr 1; congr 1; exact Fin.ext hsub
        · congr 1; exact Fin.ext hsub
      rw [hL, hR]
    · intro j
      by_cases h : j.1 < k₁
      · simp only [h, dite_true]; exact ha₁ ⟨j.1, h⟩
      · simp only [h, dite_false]; exact ha₂ ⟨j.1 - k₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.2⟩
  have K_neg : ∀ {v}, inK v → inK (Jneg v) := by
    intro v ⟨k, y, a, hv, ha⟩
    refine ⟨k, fun j => ⟨R.neg (y j).1, J.neg_mem (y j).2⟩, a, ?_, ha⟩
    intro i; change R.neg (v i).1 = _
    rw [hv i, finSumR_neg R]
    apply finSumR_congr R; intro j; exact (R.neg_mul (y j).1 (a j i)).symm
  let QRel : Jn → Jn → Prop := fun u v => inK (Jsub u v)
  let Q := Quot QRel
  let qmk : Jn → Q := Quot.mk QRel
  have q_exact : ∀ {u v}, qmk u = qmk v → inK (Jsub u v) := by
    intro u v h
    have hrel : EqvGen QRel u v := quot_exact h
    clear h
    induction hrel with
    | rel _ _ h' => exact h'
    | refl a =>
      have h0 : Jsub a a = Jzero := funext (fun i => Subtype.ext (R.add_neg (a i).1))
      rw [h0]; exact K_zero
    | symm a b _ ih =>
      have hns : Jsub b a = Jneg (Jsub a b) :=
        funext (fun i => Subtype.ext (by
          change R.add (b i).1 (R.neg (a i).1) = R.neg (R.add (a i).1 (R.neg (b i).1))
          rw [R.neg_add_rev, R.neg_neg, R.add_comm]))
      rw [hns]; exact K_neg ih
    | trans a b c _ _ ih1 ih2 =>
      have htr : Jsub a c = Jadd (Jsub a b) (Jsub b c) :=
        funext (fun i => Subtype.ext (by
          change R.add (a i).1 (R.neg (c i).1) =
            R.add (R.add (a i).1 (R.neg (b i).1)) (R.add (b i).1 (R.neg (c i).1))
          rw [R.add_assoc, ← R.add_assoc (R.neg (b i).1), R.neg_add, R.zero_add]))
      rw [htr]; exact K_add ih1 ih2
  have qadd_congr : ∀ {u₁ u₂ v₁ v₂}, qmk u₁ = qmk u₂ → qmk v₁ = qmk v₂ →
      qmk (Jadd u₁ v₁) = qmk (Jadd u₂ v₂) := by
    intro u₁ u₂ v₁ v₂ hu hv
    apply Quot.sound
    have heq : Jsub (Jadd u₁ v₁) (Jadd u₂ v₂) = Jadd (Jsub u₁ u₂) (Jsub v₁ v₂) :=
      funext (fun i => Subtype.ext (by
        change R.add (R.add (u₁ i).1 (v₁ i).1) (R.neg (R.add (u₂ i).1 (v₂ i).1)) =
          R.add (R.add (u₁ i).1 (R.neg (u₂ i).1)) (R.add (v₁ i).1 (R.neg (v₂ i).1))
        rw [R.neg_add_rev, R.add_assoc, ← R.add_assoc (v₁ i).1, R.add_comm (v₁ i).1 (R.neg (u₂ i).1),
            R.add_assoc (R.neg (u₂ i).1), ← R.add_assoc]))
    change inK (Jsub (Jadd u₁ v₁) (Jadd u₂ v₂))
    rw [heq]; exact K_add (q_exact hu) (q_exact hv)
  let pairVal (a : { t : R.carrier // J.mem t }) (w : I.toLModule.carrier) : Jn :=
    let b := Classical.choose w.2
    fun i => ⟨R.mul a.1 (b i), J.mul_right_mem (b i) a.2⟩
  have pairVal_indep : ∀ (a : { t : R.carrier // J.mem t }) (w : I.toLModule.carrier)
      (b : Fin n → R.carrier),
      w.1 = finSumR R (fun i => R.mul (b i) (r i)) →
      qmk (pairVal a w) = qmk (fun i => ⟨R.mul a.1 (b i), J.mul_right_mem (b i) a.2⟩) := by
    intro a w b hb
    apply Quot.sound
    let b₀ := Classical.choose w.2
    have hb₀ := Classical.choose_spec w.2
    have hdiff : finSumR R (fun i => R.mul (R.sub (b₀ i) (b i)) (r i)) = R.zero := by
      have h1 : finSumR R (fun i => R.mul (R.sub (b₀ i) (b i)) (r i)) =
          R.sub (finSumR R (fun i => R.mul (b₀ i) (r i)))
                (finSumR R (fun i => R.mul (b i) (r i))) := by
        unfold Ring.sub; rw [finSumR_neg R, ← finSumR_add R]
        apply finSumR_congr R; intro i; rw [R.right_distrib, R.neg_mul]
      rw [h1, ← hb₀, ← hb, R.sub_self]
    refine ⟨1, fun _ => a, fun _ i => R.sub (b₀ i) (b i), ?_, ?_⟩
    · intro i
      simp only [finSumR, R.zero_add]
      change R.add (R.mul a.1 (b₀ i)) (R.neg (R.mul a.1 (b i))) = R.mul a.1 (R.add (b₀ i) (R.neg (b i)))
      rw [R.left_distrib, R.mul_neg]
    · intro _; exact hdiff
  let listVal : List ({ t : R.carrier // J.mem t } × I.toLModule.carrier) → Jn :=
    List.foldr (fun p acc => Jadd (pairVal p.1 p.2) acc) Jzero
  have listVal_cons : ∀ p rest, listVal (p :: rest) = Jadd (pairVal p.1 p.2) (listVal rest) :=
    fun _ _ => rfl
  have listVal_append : ∀ l₁ l₂, listVal (l₁ ++ l₂) = Jadd (listVal l₁) (listVal l₂) := by
    intro l₁ l₂; induction l₁ with
    | nil => exact funext (fun i => Subtype.ext (R.zero_add _).symm)
    | cons p rest ih =>
      simp only [List.cons_append, listVal_cons]
      rw [ih]; exact funext (fun i => Subtype.ext (R.add_assoc _ _ _).symm)
  have Jadd_assoc : ∀ u v w, Jadd (Jadd u v) w = Jadd u (Jadd v w) :=
    fun u v w => funext (fun i => Subtype.ext (R.add_assoc _ _ _))
  have Jadd_comm : ∀ u v, Jadd u v = Jadd v u :=
    fun u v => funext (fun i => Subtype.ext (R.add_comm _ _))
  have Jzero_add : ∀ u, Jadd Jzero u = u :=
    fun u => funext (fun i => Subtype.ext (R.zero_add _))
  have Jadd_zero : ∀ u, Jadd u Jzero = u :=
    fun u => funext (fun i => Subtype.ext (R.add_zero _))
  let Ψ : TensorProd J I.toLModule → Q :=
    Quot.lift (fun l => qmk (listVal l)) (by
      intro l₁ l₂ h
      cases h with
      | add_left a b w u v =>
        simp only [listVal_append, listVal_cons]
        apply qadd_congr rfl; rw [← Jadd_assoc]; apply qadd_congr _ rfl
        congr 1; funext i; exact Subtype.ext (R.right_distrib a.1 b.1 (Classical.choose w.2 i))
      | add_right a w₁ w₂ u v =>
        simp only [listVal_append, listVal_cons]
        apply qadd_congr rfl; rw [← Jadd_assoc]; apply qadd_congr _ rfl
        let b₁ := Classical.choose w₁.2
        let b₂ := Classical.choose w₂.2
        have hw12 : (I.toLModule.add w₁ w₂).1 = finSumR R (fun i => R.mul (R.add (b₁ i) (b₂ i)) (r i)) := by
          change R.add w₁.1 w₂.1 = _
          rw [Classical.choose_spec w₁.2, Classical.choose_spec w₂.2, ← finSumR_add R]
          apply finSumR_congr R; intro i; exact (R.right_distrib (b₁ i) (b₂ i) (r i)).symm
        rw [pairVal_indep a (I.toLModule.add w₁ w₂) (fun i => R.add (b₁ i) (b₂ i)) hw12]
        congr 1; funext i; exact Subtype.ext (R.left_distrib a.1 (b₁ i) (b₂ i))
      | bal a s w u v =>
        simp only [listVal_append, listVal_cons]
        apply qadd_congr rfl; apply qadd_congr _ rfl
        let bw := Classical.choose w.2
        have hsw : (I.toLModule.smul s w).1 = finSumR R (fun i => R.mul (R.mul s (bw i)) (r i)) := by
          change R.mul s w.1 = _
          rw [Classical.choose_spec w.2, finSumR_mul_left R s]
          apply finSumR_congr R; intro i; exact (R.mul_assoc s (bw i) (r i)).symm
        rw [pairVal_indep a (I.toLModule.smul s w) (fun i => R.mul s (bw i)) hsw]
        congr 1; funext i; exact Subtype.ext (R.mul_assoc a.1 s (bw i))
      | zero_left w u v =>
        simp only [listVal_append, listVal_cons]
        apply qadd_congr rfl
        have hpz : pairVal ⟨R.zero, J.zero_mem⟩ w = Jzero :=
          funext (fun i => Subtype.ext (R.zero_mul _))
        rw [hpz, Jzero_add]
      | zero_right a u v =>
        simp only [listVal_append, listVal_cons]
        apply qadd_congr rfl
        have hz : I.toLModule.zero.1 = finSumR R (fun i => R.mul R.zero (r i)) := by
          rw [finSumR_congr R (g := fun _ => R.zero) (fun i => R.zero_mul (r i)), finSumR_zero]; rfl
        have hpz : qmk (pairVal a I.toLModule.zero) = qmk Jzero := by
          rw [pairVal_indep a I.toLModule.zero (fun _ => R.zero) hz]
          congr 1; funext i; exact Subtype.ext (R.mul_zero a.1)
        rw [qadd_congr hpz rfl, Jzero_add]
      | perm p q u v =>
        rcases p with ⟨a, w₁⟩; rcases q with ⟨b, w₂⟩
        simp only [listVal_append, listVal_cons]
        rw [← Jadd_assoc (pairVal a w₁), Jadd_comm (pairVal a w₁), Jadd_assoc])
  have hΨ_add : ∀ u v a b, Ψ u = qmk a → Ψ v = qmk b → Ψ (TensorProd.add u v) = qmk (Jadd a b) := by
    intro u v
    induction u using Quot.ind with | _ l₁ =>
    induction v using Quot.ind with | _ l₂ =>
    intro a b ha hb
    change qmk (listVal (l₁ ++ l₂)) = qmk (Jadd a b)
    rw [listVal_append]; exact qadd_congr ha hb
  let jFinSum : {d : Nat} → (Fin d → Jn) → Jn := fun {d} f =>
    fun i => ⟨finSumR R (fun k => (f k i).1),
      TensorProd.finSumR_mem_rightIdeal J (fun k => f k i)⟩
  have hΨ_tFinSum : ∀ {d : Nat} (f : Fin d → TensorProd J I.toLModule) (g : Fin d → Jn),
      (∀ i, Ψ (f i) = qmk (g i)) → Ψ (TensorProd.tFinSum f) = qmk (jFinSum g) := by
    intro d; induction d with
    | zero => intro _ _ _; rfl
    | succ d ihd =>
      intro f g hfg; simp only [TensorProd.tFinSum]
      exact hΨ_add _ _ _ _ (ihd _ _ (fun i => hfg ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                           (hfg ⟨d, Nat.lt_succ_self d⟩)
  have hΨ_term : ∀ i : Fin n,
      Ψ (TensorProd.mk [(x i, ⟨r i, hr_mem i⟩)]) =
      qmk (fun j : Fin n => if j = i then x i else ⟨R.zero, J.zero_mem⟩) := by
    intro i
    change qmk (Jadd (pairVal (x i) ⟨r i, hr_mem i⟩) Jzero) = _
    rw [Jadd_zero]
    have hrep : r i = finSumR R (fun j => R.mul (if j = i then R.one else R.zero) (r j)) := by
      have h1 : finSumR R (fun j => R.mul (if j = i then R.one else R.zero) (r j)) =
          finSumR R (fun j => if j = i then r i else R.zero) := by
        apply finSumR_congr R; intro j
        by_cases hj : j = i
        · subst hj; simp [R.one_mul]
        · simp [hj, R.zero_mul]
      rw [h1, finSumR_single R i (r i)]
    rw [pairVal_indep (x i) ⟨r i, hr_mem i⟩ (fun j => if j = i then R.one else R.zero) hrep]
    congr 1; funext j; apply Subtype.ext
    by_cases hj : j = i
    · subst hj; simp [R.mul_one]
    · simp [hj, R.mul_zero]
  have hΨz : Ψ z = qmk x := by
    rw [hΨ_tFinSum _ (fun i j => if j = i then x i else ⟨R.zero, J.zero_mem⟩) hΨ_term]
    congr 1; funext j; apply Subtype.ext
    change finSumR R (fun i => (if j = i then x i else ⟨R.zero, J.zero_mem⟩).1) = (x j).1
    have h1 : finSumR R (fun i => (if j = i then x i else ⟨R.zero, J.zero_mem⟩).1) =
        finSumR R (fun i => if i = j then (x j).1 else R.zero) := by
      apply finSumR_congr R; intro i
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h; simp [h, h']
    rw [h1, finSumR_single R j (x j).1]
  have hqx : qmk x = qmk Jzero := by rw [← hΨz, hz_zero]; rfl
  have hx_inK := q_exact hqx
  have hsub0 : Jsub x Jzero = x := funext (fun i => Subtype.ext (by
    change R.add (x i).1 (R.neg R.zero) = (x i).1; rw [R.neg_zero, R.add_zero]))
  rw [hsub0] at hx_inK
  exact hx_inK

/-- If `w.gl.dim(R) ≤ 1`, then every submodule of a flat left `R`-module is flat. -/
theorem weakGlDimLeOne_submodule_flat {R : Ring.{u}} (hw : WeakGlDimLeOne R)
    {M : LModule R} (N : Submodule M) (hM : IsFlat M) : IsFlat N.toLModule := by
  apply isTensorFlat_implies_isFlat
  intro J u v huv
  suffices hzero : ∀ (l : List ({ t : R.carrier // J.mem t } × N.toLModule.carrier)),
      listMulSum J N.toLModule l = N.toLModule.zero →
      TensorProd.mk l = TensorProd.zero by
    induction u using Quot.ind with | _ l₁ =>
    induction v using Quot.ind with | _ l₂ =>
    have hdiff : listMulSum J N.toLModule (l₁ ++ TensorProd.negList l₂) = N.toLModule.zero := by
      rw [listMulSum_append]
      have hneg : ∀ l, listMulSum J N.toLModule (TensorProd.negList l) =
          N.toLModule.neg (listMulSum J N.toLModule l) := by
        intro l; induction l with
        | nil => exact N.toLModule.neg_zero.symm
        | cons p rest ih =>
          rcases p with ⟨a, m⟩
          simp only [TensorProd.negList, listMulSum]
          rw [ih, N.toLModule.smul_neg, N.toLModule.neg_add_rev]
      rw [hneg l₂]
      change N.toLModule.add (listMulSum J N.toLModule l₁) (N.toLModule.neg (listMulSum J N.toLModule l₂)) = _
      have huv' : listMulSum J N.toLModule l₁ = listMulSum J N.toLModule l₂ := huv
      rw [huv', N.toLModule.add_neg]
    have hz := hzero (l₁ ++ TensorProd.negList l₂) hdiff
    calc TensorProd.mk l₁
        = TensorProd.add (TensorProd.mk l₁) TensorProd.zero := (TensorProd.add_zero _).symm
      _ = TensorProd.add (TensorProd.mk l₁)
            (TensorProd.add (TensorProd.mk l₂) (TensorProd.mk (TensorProd.negList l₂))) := by
          rw [TensorProd.add_negList]
      _ = TensorProd.add (TensorProd.add (TensorProd.mk l₁) (TensorProd.mk (TensorProd.negList l₂)))
            (TensorProd.mk l₂) := by
          rw [TensorProd.add_comm (TensorProd.mk l₂), ← TensorProd.add_assoc]
      _ = TensorProd.add TensorProd.zero (TensorProd.mk l₂) := by rw [← hz]; rfl
      _ = TensorProd.mk l₂ := TensorProd.zero_add _
  intro l hl
  have hRF : IsRightFlat J := weakGlDimLeOne_rightIdeal_flat hw J
  have hRF_sys : ∀ (q : Nat) (p : Nat) (a : Fin p → { t : R.carrier // J.mem t })
      (c : Fin p → Fin q → R.carrier),
      (∀ j : Fin q, finSumR R (fun i => R.mul (a i).1 (c i j)) = R.zero) →
      ∃ (k : Nat) (b : Fin k → { t : R.carrier // J.mem t }) (d : Fin k → Fin p → R.carrier),
        (∀ i, (a i).1 = finSumR R (fun s => R.mul (b s).1 (d s i))) ∧
        (∀ s j, finSumR R (fun i => R.mul (d s i) (c i j)) = R.zero) := by
    intro q; induction q with
    | zero =>
      intro p a _ _
      refine ⟨p, a, fun s i => if s = i then R.one else R.zero, ?_, fun _ j => nomatch j⟩
      intro i
      have h1 : finSumR R (fun s => R.mul (a s).1 (if s = i then R.one else R.zero)) =
          finSumR R (fun s => if s = i then (a i).1 else R.zero) := by
        apply finSumR_congr R; intro s
        by_cases hs : s = i
        · subst hs; simp [R.mul_one]
        · simp [hs, R.mul_zero]
      rw [h1, finSumR_single R i (a i).1]
    | succ q ihq =>
      intro p a c hc
      obtain ⟨k₁, b₁, d₁, ha₁, hd₁⟩ := ihq p a
        (fun i j => c i ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        (fun j => hc ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      let e : Fin k₁ → R.carrier := fun s =>
        finSumR R (fun i => R.mul (d₁ s i) (c i ⟨q, Nat.lt_succ_self q⟩))
      have he : finSumR R (fun s => R.mul (b₁ s).1 (e s)) = R.zero := by
        have h1 : finSumR R (fun s => R.mul (b₁ s).1 (e s)) =
            finSumR R (fun s => finSumR R (fun i => R.mul (R.mul (b₁ s).1 (d₁ s i)) (c i ⟨q, Nat.lt_succ_self q⟩))) := by
          apply finSumR_congr R; intro s
          rw [finSumR_mul_left R (b₁ s).1]
          apply finSumR_congr R; intro i; exact (R.mul_assoc _ _ _).symm
        rw [h1, finSumR_swap R]
        have h2 : finSumR R (fun i => finSumR R (fun s => R.mul (R.mul (b₁ s).1 (d₁ s i)) (c i ⟨q, Nat.lt_succ_self q⟩))) =
            finSumR R (fun i => R.mul (a i).1 (c i ⟨q, Nat.lt_succ_self q⟩)) := by
          apply finSumR_congr R; intro i
          rw [ha₁ i, ← finSumR_mul_right R]
        rw [h2]; exact hc ⟨q, Nat.lt_succ_self q⟩
      obtain ⟨k₂, b₂, d₂, hb₁, hd₂⟩ := hRF k₁ b₁ e he
      refine ⟨k₂, b₂, fun u i => finSumR R (fun s => R.mul (d₂ u s) (d₁ s i)), ?_, ?_⟩
      · intro i
        rw [ha₁ i]
        have h1 : finSumR R (fun s => R.mul (b₁ s).1 (d₁ s i)) =
            finSumR R (fun s => finSumR R (fun u => R.mul (b₂ u).1 (R.mul (d₂ u s) (d₁ s i)))) := by
          apply finSumR_congr R; intro s
          rw [hb₁ s, finSumR_mul_right R]
          apply finSumR_congr R; intro u; exact R.mul_assoc _ _ _
        rw [h1, finSumR_swap R]
        apply finSumR_congr R; intro u
        exact (finSumR_mul_left R (b₂ u).1 _).symm
      · intro u j
        have h1 : finSumR R (fun i => R.mul (finSumR R (fun s => R.mul (d₂ u s) (d₁ s i))) (c i j)) =
            finSumR R (fun s => R.mul (d₂ u s) (finSumR R (fun i => R.mul (d₁ s i) (c i j)))) := by
          have h1a : finSumR R (fun i => R.mul (finSumR R (fun s => R.mul (d₂ u s) (d₁ s i))) (c i j)) =
              finSumR R (fun i => finSumR R (fun s => R.mul (d₂ u s) (R.mul (d₁ s i) (c i j)))) := by
            apply finSumR_congr R; intro i
            rw [finSumR_mul_right R]
            apply finSumR_congr R; intro s; exact R.mul_assoc _ _ _
          rw [h1a, finSumR_swap R]
          apply finSumR_congr R; intro s
          exact (finSumR_mul_left R (d₂ u s) _).symm
        rw [h1]
        by_cases hj : j.1 < q
        · have hj' : j = ⟨j.1, Nat.lt_succ_of_lt hj⟩ := Fin.ext rfl
          rw [hj']
          have h2 : finSumR R (fun s => R.mul (d₂ u s) (finSumR R (fun i => R.mul (d₁ s i) (c i ⟨j.1, Nat.lt_succ_of_lt hj⟩)))) =
              finSumR R (fun _ : Fin k₁ => R.zero) := by
            apply finSumR_congr R; intro s
            rw [hd₁ s ⟨j.1, hj⟩, R.mul_zero]
          rw [h2, finSumR_zero]
        · have hjq : j = ⟨q, Nat.lt_succ_self q⟩ :=
            Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.2) (Nat.le_of_not_lt hj))
          rw [hjq]; exact hd₂ u
  let p := l.length
  let a : Fin p → { t : R.carrier // J.mem t } := fun i => (l.get i).1
  let z : Fin p → N.toLModule.carrier := fun i => (l.get i).2
  have hsum_eq : ∀ (xs : List ({ t : R.carrier // J.mem t } × N.toLModule.carrier)),
      listMulSum J N.toLModule xs =
      finSum N.toLModule (fun i : Fin xs.length => N.toLModule.smul (xs.get i).1.1 (xs.get i).2) := by
    intro xs; induction xs with
    | nil => rfl
    | cons hd rest ih =>
      have hfin_cons : ∀ {d : Nat} (f : Fin (d + 1) → N.toLModule.carrier),
          finSum N.toLModule f = N.toLModule.add (f ⟨0, Nat.zero_lt_succ d⟩)
            (finSum N.toLModule (fun i : Fin d => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) := by
        intro d; induction d with
        | zero => intro f; simp only [finSum, N.toLModule.zero_add, N.toLModule.add_zero]
        | succ d ihd =>
          intro f
          change N.toLModule.add (finSum N.toLModule (fun i : Fin (d + 1) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                                 (f ⟨d + 1, Nat.lt_succ_self (d + 1)⟩) = _
          rw [ihd, N.toLModule.add_assoc]; rfl
      rcases hd with ⟨a₀, z₀⟩; simp only [listMulSum]; rw [hfin_cons, ih]; rfl
  have htsum_eq : ∀ (xs : List ({ t : R.carrier // J.mem t } × N.toLModule.carrier)),
      TensorProd.mk xs = TensorProd.tFinSum (fun i : Fin xs.length => TensorProd.mk [xs.get i]) := by
    intro xs; induction xs with
    | nil => rfl
    | cons hd rest ih =>
      have htfin_cons : ∀ {d : Nat} (f : Fin (d + 1) → TensorProd J N.toLModule),
          TensorProd.tFinSum f = TensorProd.add (f ⟨0, Nat.zero_lt_succ d⟩)
            (TensorProd.tFinSum (fun i : Fin d => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) := by
        intro d; induction d with
        | zero => intro f; simp only [TensorProd.tFinSum, TensorProd.zero_add, TensorProd.add_zero]
        | succ d ihd =>
          intro f
          change TensorProd.add (TensorProd.tFinSum (fun i : Fin (d + 1) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                                (f ⟨d + 1, Nat.lt_succ_self (d + 1)⟩) = _
          rw [ihd, TensorProd.add_assoc]; rfl
      rw [htfin_cons]; exact congrArg (TensorProd.add (TensorProd.mk [hd])) ih
  have hsumM_l : finSum M (fun i : Fin p => M.smul (a i).1 (z i).1) = M.zero := by
    have hval : ∀ {d : Nat} (f : Fin d → N.toLModule.carrier),
        (finSum N.toLModule f).1 = finSum M (fun i => (f i).1) := by
      intro d; induction d with
      | zero => intro _; rfl
      | succ d ihd =>
        intro f
        change M.add (finSum N.toLModule (fun i : Fin d => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).1 (f ⟨d, Nat.lt_succ_self d⟩).1 = _
        rw [ihd]; rfl
    change finSum M (fun i : Fin p => (N.toLModule.smul (a i).1 (z i)).1) = M.zero
    rw [← hval, ← hsum_eq l, hl]; rfl
  obtain ⟨q, c, y, hz_eq, hac⟩ := hM p (fun i => (a i).1) (fun i => (z i).1) hsumM_l
  obtain ⟨k, b, d, ha_eq, hdc⟩ := hRF_sys q p a c hac
  have hdz : ∀ s : Fin k, finSum N.toLModule (fun i => N.toLModule.smul (d s i) (z i)) = N.toLModule.zero := by
    intro s; apply Subtype.ext
    have hval : ∀ {t : Nat} (f : Fin t → N.toLModule.carrier),
        (finSum N.toLModule f).1 = finSum M (fun i => (f i).1) := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t iht =>
        intro f
        change M.add (finSum N.toLModule (fun i : Fin t => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).1 (f ⟨t, Nat.lt_succ_self t⟩).1 = _
        rw [iht]; rfl
    rw [hval]
    change finSum M (fun i => M.smul (d s i) (z i).1) = M.zero
    have h1 : finSum M (fun i => M.smul (d s i) (z i).1) =
        finSum M (fun i => finSum M (fun j => M.smul (R.mul (d s i) (c i j)) (y j))) := by
      apply finSum_congr M; intro i
      rw [hz_eq i, finSum_smul M (d s i)]
      apply finSum_congr M; intro j; exact (M.mul_smul (d s i) (c i j) (y j)).symm
    rw [h1, finSum_swap M]
    have h2 : finSum M (fun j => finSum M (fun i => M.smul (R.mul (d s i) (c i j)) (y j))) =
        finSum M (fun _ : Fin q => M.zero) := by
      apply finSum_congr M; intro j
      rw [← finSum_smul_right M (y j), hdc s j, M.zero_smul]
    rw [h2, finSum_zero]
  rw [htsum_eq l]
  have htcongr : ∀ {t : Nat} {f g : Fin t → TensorProd J N.toLModule},
      (∀ i, f i = g i) → TensorProd.tFinSum f = TensorProd.tFinSum g := by
    intro t; induction t with
    | zero => intros; rfl
    | succ t iht =>
      intro f g hfg; simp only [TensorProd.tFinSum]
      rw [iht (fun i => hfg ⟨i.1, Nat.lt_succ_of_lt i.2⟩), hfg ⟨t, Nat.lt_succ_self t⟩]
  have hstep1 : TensorProd.tFinSum (fun i : Fin p => TensorProd.mk [l.get i]) =
      TensorProd.tFinSum (fun i : Fin p =>
        TensorProd.tFinSum (fun s : Fin k =>
          TensorProd.mk [(b s, N.toLModule.smul (d s i) (z i))])) := by
    apply htcongr; intro i
    have hpair : l.get i = (a i, z i) := rfl
    rw [hpair]
    have hsub : a i = ⟨finSumR R (fun s => R.mul (b s).1 (d s i)),
        TensorProd.finSumR_mem_rightIdeal J
          (fun s => ⟨R.mul (b s).1 (d s i), J.mul_right_mem (d s i) (b s).2⟩)⟩ :=
      Subtype.ext (ha_eq i)
    rw [hsub, TensorProd.pure_finSum_left (z i)
        (fun s => ⟨R.mul (b s).1 (d s i), J.mul_right_mem (d s i) (b s).2⟩)]
    apply htcongr; intro s
    exact TensorProd.pure_bal (b s) (d s i) (z i)
  rw [hstep1, TensorProd.tFinSum_swap]
  have hstep2 : ∀ s : Fin k,
      TensorProd.tFinSum (fun i : Fin p => TensorProd.mk [(b s, N.toLModule.smul (d s i) (z i))]) =
      TensorProd.zero := by
    intro s
    rw [← TensorProd.pure_finSum_right (b s), hdz s, TensorProd.pure_zero_right]
  rw [htcongr hstep2, TensorProd.tFinSum_zero]

/-! ## Section 3: Right Coherence and Chase's Theorem -/

/-- A ring `R` is right coherent iff every finite right syzygy module is finitely generated. -/
def RightCoherent (R : Ring.{u}) : Prop :=
  ∀ (n : Nat) (r : Fin n → R.carrier),
    ∃ (k : Nat) (v : Fin k → Fin n → R.carrier),
      (∀ j, finSumR R (fun i => R.mul (r i) (v j i)) = R.zero) ∧
      (∀ (a : Fin n → R.carrier),
        finSumR R (fun i => R.mul (r i) (a i)) = R.zero →
        ∃ c : Fin k → R.carrier, ∀ i, a i = finSumR R (fun j => R.mul (v j i) (c j)))

theorem rightCoherent_implies_prod_flat {R : Ring.{u}} (hcoh : RightCoherent R)
    (ι : Type u) (F : ι → LModule R) (hF : ∀ α, IsFlat (F α)) :
    IsFlat (DirectProduct R ι F) := by
  intro n r m hsum
  obtain ⟨k, v, hv_syz, hv_gen⟩ := hcoh n r
  have hcoord : ∀ α : ι, ∃ yα : Fin k → (F α).carrier,
      ∀ i : Fin n, m i α = finSum (F α) (fun j => (F α).smul (v j i) (yα j)) := by
    intro α
    have hsumα : finSum (F α) (fun i => (F α).smul (r i) (m i α)) = (F α).zero := by
      have h1 := congrFun hsum α
      rw [finSum_eval_prod α] at h1
      exact h1
    obtain ⟨t, a, w, hmα, hra⟩ := hF α n r (fun i => m i α) hsumα
    have hc : ∀ l : Fin t, ∃ cl : Fin k → R.carrier,
        ∀ i, a i l = finSumR R (fun j => R.mul (v j i) (cl j)) :=
      fun l => hv_gen (fun i => a i l) (hra l)
    let c : Fin t → Fin k → R.carrier := fun l => Classical.choose (hc l)
    have hc_spec : ∀ l i, a i l = finSumR R (fun j => R.mul (v j i) (c l j)) :=
      fun l => Classical.choose_spec (hc l)
    refine ⟨fun j => finSum (F α) (fun l => (F α).smul (c l j) (w l)), ?_⟩
    intro i
    rw [hmα i]
    have h1 : finSum (F α) (fun l => (F α).smul (a i l) (w l)) =
        finSum (F α) (fun l => finSum (F α) (fun j => (F α).smul (v j i) ((F α).smul (c l j) (w l)))) := by
      apply finSum_congr (F α); intro l
      rw [hc_spec l i, finSum_smul_right (F α) (w l)]
      apply finSum_congr (F α); intro j; exact (F α).mul_smul (v j i) (c l j) (w l)
    rw [h1, finSum_swap (F α)]
    apply finSum_congr (F α); intro j
    exact (finSum_smul (F α) (v j i) _).symm
  let y : Fin k → (DirectProduct R ι F).carrier := fun j α => Classical.choose (hcoord α) j
  refine ⟨k, fun i j => v j i, y, ?_, hv_syz⟩
  intro i; funext α
  rw [finSum_eval_prod α]
  exact Classical.choose_spec (hcoord α) i

theorem prod_self_flat_implies_rightCoherent {R : Ring.{u}}
    (hprod : ∀ (ι : Type u), IsFlat (DirectProduct R ι (fun _ => R.selfLModule))) :
    RightCoherent R := by
  intro n r
  let Syz : Type u := { a : Fin n → R.carrier // finSumR R (fun i => R.mul (r i) (a i)) = R.zero }
  let P := DirectProduct R Syz (fun _ => R.selfLModule)
  let m : Fin n → P.carrier := fun i s => s.1 i
  have hsum : finSum P (fun i => P.smul (r i) (m i)) = P.zero := by
    funext s
    rw [finSum_eval_prod s]
    dsimp only [P, DirectProduct, m]
    rw [← finSumR_eq_finSum R]
    exact s.2
  obtain ⟨k, a, y, hm, hra⟩ := hprod Syz n r m hsum
  refine ⟨k, fun j i => a i j, hra, ?_⟩
  intro b hb
  let s : Syz := ⟨b, hb⟩
  refine ⟨fun j => y j s, ?_⟩
  intro i
  have hi := congrFun (hm i) s
  rw [finSum_eval_prod s] at hi
  dsimp only [P, DirectProduct, m, s] at hi
  rw [← finSumR_eq_finSum R] at hi
  exact hi

theorem selfLModule_flat (R : Ring.{u}) : IsFlat R.selfLModule := by
  intro n r m hsum
  refine ⟨1, fun i _ => m i, fun _ => R.one, ?_, ?_⟩
  · intro i
    simp only [finSum, R.zero_add]
    exact (R.mul_one (m i)).symm
  · intro _; rw [finSumR_eq_finSum]; exact hsum

theorem chase_theorem (R : Ring.{u}) :
    RightCoherent R ↔
    (∀ (ι : Type u) (F : ι → LModule R), (∀ α, IsFlat (F α)) → IsFlat (DirectProduct R ι F)) :=
  ⟨fun h ι F hF => rightCoherent_implies_prod_flat h ι F hF,
   fun h => prod_self_flat_implies_rightCoherent (fun ι => h ι (fun _ => R.selfLModule) (fun _ => selfLModule_flat R))⟩

/-! ## Section 4: Zorn's Lemma, Baer's Criterion, and Injective Hulls -/

section Zorn

/-- Subset inclusion on predicates `α → Prop`. -/
def SubSet {α : Type u} (A B : α → Prop) : Prop := ∀ x, A x → B x

/-- Strict subset inclusion. -/
def StrictSubSet {α : Type u} (A B : α → Prop) : Prop := SubSet A B ∧ A ≠ B

/-- Union of a family of subsets. -/
def UnionSet {α : Type u} (C : (α → Prop) → Prop) : α → Prop :=
  fun x => ∃ A, C A ∧ A x

/-- A family `C` of subsets is a chain if any two members are comparable by inclusion. -/
def IsChain {α : Type u} (C : (α → Prop) → Prop) : Prop :=
  ∀ A B, C A → C B → SubSet A B ∨ SubSet B A

theorem subset_antisymm {α : Type u} {A B : α → Prop} (h1 : SubSet A B) (h2 : SubSet B A) :
    A = B :=
  funext (fun x => propext ⟨h1 x, h2 x⟩)

/-- Zorn's Lemma for families of subsets closed under arbitrary chain unions (including empty chain). -/
theorem zorn_subset {α : Type u} (P : (α → Prop) → Prop)
    (hchain : ∀ C, IsChain C → (∀ A, C A → P A) → P (UnionSet C)) :
    ∃ M, P M ∧ ∀ N, P N → SubSet M N → M = N := by
  -- Proof by contradiction (Bourbaki-Witt tower argument).
  apply Classical.byContradiction
  intro hno
  have hstep : ∀ A, P A → ∃ B, P B ∧ StrictSubSet A B := by
    intro A hA
    apply Classical.byContradiction
    intro hne
    apply hno
    refine ⟨A, hA, fun N hN hAN => ?_⟩
    apply Classical.byContradiction
    intro hneAN
    exact hne ⟨N, hN, hAN, hneAN⟩
  let f : (α → Prop) → (α → Prop) := fun A =>
    @dite _ (P A) (Classical.propDecidable (P A)) (fun h => Classical.choose (hstep A h)) (fun _ => A)
  have hf_P : ∀ A, P A → P (f A) := by
    intro A hA
    change P (@dite _ (P A) (Classical.propDecidable (P A)) (fun h => Classical.choose (hstep A h)) (fun _ => A))
    simp only [hA, dite_true]
    exact (Classical.choose_spec (hstep A hA)).1
  have hf_strict : ∀ A, P A → StrictSubSet A (f A) := by
    intro A hA
    change StrictSubSet A (@dite _ (P A) (Classical.propDecidable (P A)) (fun h => Classical.choose (hstep A h)) (fun _ => A))
    simp only [hA, dite_true]
    exact (Classical.choose_spec (hstep A hA)).2
  let IsTower (T : (α → Prop) → Prop) : Prop :=
    (∀ A, T A → P A) ∧
    (∀ C, IsChain C → (∀ A, C A → T A) → T (UnionSet C)) ∧
    (∀ A, T A → T (f A))
  let T₀ : (α → Prop) → Prop := fun A => ∀ T, IsTower T → T A
  have hT₀ : IsTower T₀ := by
    refine ⟨fun A hA => hA P ⟨fun _ h => h, hchain, hf_P⟩,
            fun C hC hCT T hT => hT.2.1 C hC (fun A hA => hCT A hA T hT),
            fun A hA T hT => hT.2.2 A (hA T hT)⟩
  let IsBase (A : α → Prop) : Prop :=
    ∀ X, T₀ X → StrictSubSet X A → SubSet (f X) A
  have hBase_dichot : ∀ A, T₀ A → IsBase A → ∀ X, T₀ X → SubSet X A ∨ SubSet (f A) X := by
    intro A hA hbaseA
    let U : (α → Prop) → Prop := fun X => T₀ X ∧ (SubSet X A ∨ SubSet (f A) X)
    have hU : IsTower U := by
      refine ⟨fun X hX => hT₀.1 X hX.1, ?_, ?_⟩
      · intro C hC hCU
        refine ⟨hT₀.2.1 C hC (fun X hX => (hCU X hX).1), ?_⟩
        by_cases hall : ∀ X, C X → SubSet X A
        · left; intro x ⟨X, hXC, hx⟩; exact hall X hXC x hx
        · right
          have hex : ∃ X, C X ∧ ¬ SubSet X A := by
            apply Classical.byContradiction
            intro hnoX; apply hall; intro X hX
            apply Classical.byContradiction; intro hn; exact hnoX ⟨X, hX, hn⟩
          obtain ⟨X, hXC, hnXA⟩ := hex
          cases (hCU X hXC).2 with
          | inl h => exact absurd h hnXA
          | inr hfAX => intro x hx; exact ⟨X, hXC, hfAX x hx⟩
      · intro X hX
        refine ⟨hT₀.2.2 X hX.1, ?_⟩
        cases hX.2 with
        | inl hXA =>
          by_cases heq : X = A
          · right; subst heq; exact fun _ h => h
          · left; exact hbaseA X hX.1 ⟨hXA, heq⟩
        | inr hfAX =>
          right; intro x hx; exact (hf_strict X (hT₀.1 X hX.1)).1 x (hfAX x hx)
    intro X hX
    exact (hX U hU).2
  let B : (α → Prop) → Prop := fun A => T₀ A ∧ IsBase A
  have hB : IsTower B := by
    refine ⟨fun A hA => hT₀.1 A hA.1, ?_, ?_⟩
    · intro C hC hCB
      refine ⟨hT₀.2.1 C hC (fun A hA => (hCB A hA).1), ?_⟩
      intro X hX hXlt
      have hex : ∃ Y, C Y ∧ ¬ SubSet Y X := by
        apply Classical.byContradiction
        intro hnoY
        apply hXlt.2
        apply subset_antisymm hXlt.1
        intro x ⟨Y, hYC, hx⟩
        have hYX : SubSet Y X := Classical.byContradiction (fun hn => hnoY ⟨Y, hYC, hn⟩)
        exact hYX x hx
      obtain ⟨Y, hYC, hnYX⟩ := hex
      have hY := hCB Y hYC
      cases hBase_dichot Y hY.1 hY.2 X hX with
      | inl hXY =>
        have hne : X ≠ Y := fun heq => hnYX (by rw [heq]; exact fun _ h => h)
        have hfXY : SubSet (f X) Y := hY.2 X hX ⟨hXY, hne⟩
        intro x hx; exact ⟨Y, hYC, hfXY x hx⟩
      | inr hfYX =>
        exact absurd (fun x hx => hfYX x ((hf_strict Y (hT₀.1 Y hY.1)).1 x hx)) hnYX
    · intro A hA
      refine ⟨hT₀.2.2 A hA.1, ?_⟩
      intro X hX hXlt
      cases hBase_dichot A hA.1 hA.2 X hX with
      | inl hXA =>
        by_cases heq : X = A
        · subst heq; exact fun _ h => h
        · intro x hx
          exact (hf_strict A (hT₀.1 A hA.1)).1 x (hA.2 X hX ⟨hXA, heq⟩ x hx)
      | inr hfAX =>
        exact absurd (subset_antisymm hXlt.1 hfAX) hXlt.2
  have hT₀_chain : IsChain T₀ := by
    intro A Y hA hY
    cases hBase_dichot A hA (hA B hB).2 Y hY with
    | inl hYA => exact Or.inr hYA
    | inr hfAY => exact Or.inl (fun x hx => hfAY x ((hf_strict A (hT₀.1 A hA)).1 x hx))
  let M := UnionSet T₀
  have hMT₀ : T₀ M := hT₀.2.1 T₀ hT₀_chain (fun _ h => h)
  have hfMT₀ : T₀ (f M) := hT₀.2.2 M hMT₀
  have hfM_sub : SubSet (f M) M := fun x hx => ⟨f M, hfMT₀, hx⟩
  have hst := hf_strict M (hT₀.1 M hMT₀)
  exact hst.2 (subset_antisymm hst.1 hfM_sub)

/-- Zorn's Lemma for families with a base element `S₀` closed under nonempty chain unions. -/
theorem zorn_subset_nonempty {α : Type u} (P : (α → Prop) → Prop) (S₀ : α → Prop) (hS₀ : P S₀)
    (hchain : ∀ C, (∃ A, C A) → IsChain C → (∀ A, C A → P A) → P (UnionSet C)) :
    ∃ M, P M ∧ SubSet S₀ M ∧ ∀ N, P N → SubSet M N → M = N := by
  let Q : (α → Prop) → Prop := fun X => P (fun x => X x ∨ S₀ x)
  have hQchain : ∀ C, IsChain C → (∀ A, C A → Q A) → Q (UnionSet C) := by
    intro C hC hCQ
    by_cases hne : ∃ A, C A
    · let C' : (α → Prop) → Prop := fun Y => ∃ A, C A ∧ Y = (fun x => A x ∨ S₀ x)
      have hne' : ∃ Y, C' Y := let ⟨A, hA⟩ := hne; ⟨_, A, hA, rfl⟩
      have hC' : IsChain C' := by
        intro Y₁ Y₂ ⟨A₁, hA₁, h1⟩ ⟨A₂, hA₂, h2⟩
        subst h1; subst h2
        cases hC A₁ A₂ hA₁ hA₂ with
        | inl h => exact Or.inl (fun x hx => hx.elim (fun hx1 => Or.inl (h x hx1)) Or.inr)
        | inr h => exact Or.inr (fun x hx => hx.elim (fun hx2 => Or.inl (h x hx2)) Or.inr)
      have hP' : ∀ Y, C' Y → P Y := by
        intro Y ⟨A, hA, hY⟩; subst hY; exact hCQ A hA
      have heq : (fun x => UnionSet C x ∨ S₀ x) = UnionSet C' := by
        funext x; apply propext; constructor
        · intro hx
          cases hx with
          | inl h =>
            rcases h with ⟨A, hAC, hxA⟩
            exact ⟨fun y => A y ∨ S₀ y, ⟨A, hAC, rfl⟩, Or.inl hxA⟩
          | inr h =>
            rcases hne with ⟨A, hAC⟩
            exact ⟨fun y => A y ∨ S₀ y, ⟨A, hAC, rfl⟩, Or.inr h⟩
        · intro ⟨Y, ⟨A, hAC, hY⟩, hxY⟩
          rw [hY] at hxY
          cases hxY with
          | inl hxA => exact Or.inl ⟨A, hAC, hxA⟩
          | inr hx0 => exact Or.inr hx0
      change P (fun x => UnionSet C x ∨ S₀ x)
      rw [heq]
      exact hchain C' hne' hC' hP'
    · have heq : (fun x => UnionSet C x ∨ S₀ x) = S₀ := by
        funext x; apply propext; constructor
        · intro hx
          cases hx with
          | inl h => rcases h with ⟨A, hAC, _⟩; exact absurd ⟨A, hAC⟩ hne
          | inr h => exact h
        · intro hx; exact Or.inr hx
      change P (fun x => UnionSet C x ∨ S₀ x)
      rw [heq]; exact hS₀
  obtain ⟨M₀, hM₀Q, hM₀max⟩ := zorn_subset Q hQchain
  let M : α → Prop := fun x => M₀ x ∨ S₀ x
  refine ⟨M, hM₀Q, fun x hx => Or.inr hx, ?_⟩
  intro N hN hMN
  have hNQ : Q N := by
    have heq : (fun x => N x ∨ S₀ x) = N :=
      funext (fun x => propext ⟨fun hx => hx.elim id (fun h0 => hMN x (Or.inr h0)), Or.inl⟩)
    change P (fun x => N x ∨ S₀ x); rw [heq]; exact hN
  have hM₀N : SubSet M₀ N := fun x hx => hMN x (Or.inl hx)
  have hEq0 : M₀ = N := hM₀max N hNQ hM₀N
  apply subset_antisymm hMN
  intro x hx; rw [← hEq0] at hx; exact Or.inl hx

end Zorn

/-! ### Injective Modules and Baer's Criterion -/

/-- A left `R`-module `E` is injective if every linear map from a submodule extends. -/
def IsInjective {R : Ring.{u}} (E : LModule R) : Prop :=
  ∀ (A B : LModule R) (ι : LinMap A B),
    (∀ a₁ a₂, ι.toFun a₁ = ι.toFun a₂ → a₁ = a₂) →
    ∀ (g : LinMap A E), ∃ (h : LinMap B E), ∀ a, h.toFun (ι.toFun a) = g.toFun a

/-- Baer's criterion for injectivity of a left `R`-module `E`. -/
def BaerCondition {R : Ring.{u}} (E : LModule R) : Prop :=
  ∀ (I : LeftIdeal R) (g : LinMap I.toLModule E),
    ∃ e : E.carrier, ∀ x : I.toLModule.carrier, g.toFun x = E.smul x.1 e

theorem isInjective_implies_baer {R : Ring.{u}} {E : LModule R} (hinj : IsInjective E) :
    BaerCondition E := by
  intro I g
  obtain ⟨h, hh⟩ := hinj I.toLModule R.selfLModule I.incl (fun _ _ hEq => Subtype.ext hEq) g
  refine ⟨h.toFun R.one, ?_⟩
  intro x
  rw [← hh x]
  change h.toFun x.1 = E.smul x.1 (h.toFun R.one)
  rw [← h.map_smul]
  exact congrArg h.toFun (R.mul_one x.1).symm

theorem baer_implies_isInjective {R : Ring.{u}} {E : LModule R} (hbaer : BaerCondition E) :
    IsInjective E := by
  intro A B ι hinj g
  let IsPartExt (S : B.carrier × E.carrier → Prop) : Prop :=
    (∀ b e₁ e₂, S (b, e₁) → S (b, e₂) → e₁ = e₂) ∧
    S (B.zero, E.zero) ∧
    (∀ b₁ e₁ b₂ e₂, S (b₁, e₁) → S (b₂, e₂) → S (B.add b₁ b₂, E.add e₁ e₂)) ∧
    (∀ b e, S (b, e) → S (B.neg b, E.neg e)) ∧
    (∀ r b e, S (b, e) → S (B.smul r b, E.smul r e)) ∧
    (∀ a, S (ι.toFun a, g.toFun a))
  let S₀ : B.carrier × E.carrier → Prop := fun p => ∃ a : A.carrier, p = (ι.toFun a, g.toFun a)
  have hS₀ : IsPartExt S₀ := by
    refine ⟨?_, ⟨A.zero, by rw [ι.map_zero, g.map_zero]⟩, ?_, ?_, ?_, fun a => ⟨a, rfl⟩⟩
    · intro b e₁ e₂ ⟨a₁, h1⟩ ⟨a₂, h2⟩
      rcases Prod.mk.inj h1 with ⟨hb1, he1⟩
      rcases Prod.mk.inj h2 with ⟨hb2, he2⟩
      have ha : a₁ = a₂ := hinj a₁ a₂ (hb1.symm.trans hb2)
      rw [he1, he2, ha]
    · intro b₁ e₁ b₂ e₂ ⟨a₁, h1⟩ ⟨a₂, h2⟩
      rcases Prod.mk.inj h1 with ⟨hb1, he1⟩
      rcases Prod.mk.inj h2 with ⟨hb2, he2⟩
      refine ⟨A.add a₁ a₂, ?_⟩
      rw [ι.map_add, g.map_add, hb1, hb2, he1, he2]
    · intro b e ⟨a, h⟩
      rcases Prod.mk.inj h with ⟨hb, he⟩
      refine ⟨A.neg a, ?_⟩
      rw [ι.map_neg, g.map_neg, hb, he]
    · intro r b e ⟨a, h⟩
      rcases Prod.mk.inj h with ⟨hb, he⟩
      refine ⟨A.smul r a, ?_⟩
      rw [ι.map_smul, g.map_smul, hb, he]
  have hchain : ∀ C, (∃ S, C S) → IsChain C → (∀ S, C S → IsPartExt S) → IsPartExt (UnionSet C) := by
    intro C ⟨S₁, hS₁⟩ hC hCP
    refine ⟨?_, ⟨S₁, hS₁, (hCP S₁ hS₁).2.1⟩, ?_, ?_, ?_, fun a => ⟨S₁, hS₁, (hCP S₁ hS₁).2.2.2.2.2 a⟩⟩
    · intro b e₁ e₂ ⟨T₁, hT₁, h1⟩ ⟨T₂, hT₂, h2⟩
      cases hC T₁ T₂ hT₁ hT₂ with
      | inl h12 => exact (hCP T₂ hT₂).1 b e₁ e₂ (h12 _ h1) h2
      | inr h21 => exact (hCP T₁ hT₁).1 b e₁ e₂ h1 (h21 _ h2)
    · intro b₁ e₁ b₂ e₂ ⟨T₁, hT₁, h1⟩ ⟨T₂, hT₂, h2⟩
      cases hC T₁ T₂ hT₁ hT₂ with
      | inl h12 => exact ⟨T₂, hT₂, (hCP T₂ hT₂).2.2.1 b₁ e₁ b₂ e₂ (h12 _ h1) h2⟩
      | inr h21 => exact ⟨T₁, hT₁, (hCP T₁ hT₁).2.2.1 b₁ e₁ b₂ e₂ h1 (h21 _ h2)⟩
    · intro b e ⟨T, hT, hbe⟩
      exact ⟨T, hT, (hCP T hT).2.2.2.1 b e hbe⟩
    · intro r b e ⟨T, hT, hbe⟩
      exact ⟨T, hT, (hCP T hT).2.2.2.2.1 r b e hbe⟩
  obtain ⟨M, hM, _, hMmax⟩ := zorn_subset_nonempty IsPartExt S₀ hS₀ hchain
  -- Show M is defined on all of B
  have hdom : ∀ b : B.carrier, ∃ e : E.carrier, M (b, e) := by
    intro b
    let I : LeftIdeal R := {
      mem := fun r => ∃ e : E.carrier, M (B.smul r b, e)
      zero_mem := ⟨E.zero, by rw [B.zero_smul]; exact hM.2.1⟩
      add_mem := fun ⟨e₁, h1⟩ ⟨e₂, h2⟩ => ⟨E.add e₁ e₂, by
        change M (B.smul (R.add _ _) b, E.add e₁ e₂)
        rw [B.add_smul]; exact hM.2.2.1 _ _ _ _ h1 h2⟩
      neg_mem := fun ⟨e, h⟩ => ⟨E.neg e, by
        change M (B.smul (R.neg _) b, E.neg e)
        rw [B.neg_smul]; exact hM.2.2.2.1 _ _ h⟩
      smul_mem := fun s {_} ⟨e, h⟩ => ⟨E.smul s e, by
        change M (B.smul (R.mul s _) b, E.smul s e)
        rw [B.mul_smul]; exact hM.2.2.2.2.1 s _ _ h⟩
    }
    let φ : LinMap I.toLModule E := {
      toFun := fun x => Classical.choose x.2
      map_add := fun x y => by
        have hx := Classical.choose_spec x.2
        have hy := Classical.choose_spec y.2
        have hxy := Classical.choose_spec (I.toLModule.add x y).2
        have hsum : M (B.smul (R.add x.1 y.1) b, E.add (Classical.choose x.2) (Classical.choose y.2)) := by
          rw [B.add_smul]; exact hM.2.2.1 _ _ _ _ hx hy
        exact hM.1 _ _ _ hxy hsum
      map_smul := fun s x => by
        have hx := Classical.choose_spec x.2
        have hsx := Classical.choose_spec (I.toLModule.smul s x).2
        have hsm : M (B.smul (R.mul s x.1) b, E.smul s (Classical.choose x.2)) := by
          rw [B.mul_smul]; exact hM.2.2.2.2.1 s _ _ hx
        exact hM.1 _ _ _ hsx hsm
    }
    obtain ⟨e₀, he₀⟩ := hbaer I φ
    let M' : B.carrier × E.carrier → Prop := fun p =>
      ∃ (x : B.carrier) (ex : E.carrier) (r : R.carrier),
        M (x, ex) ∧ p = (B.add x (B.smul r b), E.add ex (E.smul r e₀))
    have hMM' : SubSet M M' := fun ⟨x, ex⟩ hx =>
      ⟨x, ex, R.zero, hx, by rw [B.zero_smul, E.zero_smul, B.add_zero, E.add_zero]⟩
    have hM'P : IsPartExt M' := by
      refine ⟨?_, hMM' _ hM.2.1, ?_, ?_, ?_, fun a => hMM' _ (hM.2.2.2.2.2 a)⟩
      · intro y e₁ e₂ ⟨x₁, ex₁, r₁, hx₁, h1⟩ ⟨x₂, ex₂, r₂, hx₂, h2⟩
        rcases Prod.mk.inj h1 with ⟨hy1, he1⟩
        rcases Prod.mk.inj h2 with ⟨hy2, he2⟩
        have hdiffB : B.smul (R.sub r₁ r₂) b = B.sub x₂ x₁ := by
          unfold LModule.sub Ring.sub
          rw [B.add_smul, B.neg_smul]
          apply B.add_left_cancel (x := x₁)
          rw [← B.add_assoc, ← hy1, hy2]
          have hL : B.add (B.add x₂ (B.smul r₂ b)) (B.neg (B.smul r₂ b)) = x₂ := by
            rw [B.add_assoc, B.add_neg, B.add_zero]
          have hR : B.add x₁ (B.add x₂ (B.neg x₁)) = x₂ := by
            rw [B.add_comm x₂ (B.neg x₁), ← B.add_assoc, B.add_neg, B.zero_add]
          rw [hL, hR]
        have hMsub : M (B.sub x₂ x₁, E.sub ex₂ ex₁) :=
          hM.2.2.1 x₂ ex₂ (B.neg x₁) (E.neg ex₁) hx₂ (hM.2.2.2.1 x₁ ex₁ hx₁)
        have hmemI : I.mem (R.sub r₁ r₂) := ⟨E.sub ex₂ ex₁, by rw [hdiffB]; exact hMsub⟩
        have hφeq : φ.toFun ⟨R.sub r₁ r₂, hmemI⟩ = E.sub ex₂ ex₁ := by
          have hc : M (B.smul (R.sub r₁ r₂) b, Classical.choose hmemI) := Classical.choose_spec hmemI
          have hc' : M (B.sub x₂ x₁, Classical.choose hmemI) := hdiffB ▸ hc
          exact hM.1 _ _ _ hc' hMsub
        have hsubE : E.sub ex₂ ex₁ = E.smul (R.sub r₁ r₂) e₀ := by
          rw [← hφeq]; exact he₀ ⟨R.sub r₁ r₂, hmemI⟩
        rw [he1, he2]
        apply (E.sub_eq_zero).mp
        have hcalc : E.sub (E.add ex₁ (E.smul r₁ e₀)) (E.add ex₂ (E.smul r₂ e₀)) =
            E.sub (E.smul (R.sub r₁ r₂) e₀) (E.sub ex₂ ex₁) := by
          unfold LModule.sub Ring.sub
          rw [E.neg_add_rev, E.neg_add_rev, E.neg_neg, E.add_smul, E.neg_smul]
          rw [E.add_assoc, E.add_comm ex₁, E.add_assoc (E.smul r₁ e₀),
              E.add_comm (E.neg ex₂) (E.neg (E.smul r₂ e₀)),
              E.add_assoc (E.neg (E.smul r₂ e₀)), ← E.add_assoc (E.smul r₁ e₀)]
        rw [hcalc, hsubE]; exact E.add_neg _
      · intro b₁ e₁ b₂ e₂ ⟨x₁, ex₁, r₁, hx₁, h1⟩ ⟨x₂, ex₂, r₂, hx₂, h2⟩
        rcases Prod.mk.inj h1 with ⟨hb1, he1⟩
        rcases Prod.mk.inj h2 with ⟨hb2, he2⟩
        refine ⟨B.add x₁ x₂, E.add ex₁ ex₂, R.add r₁ r₂, hM.2.2.1 _ _ _ _ hx₁ hx₂, ?_⟩
        rw [hb1, hb2, he1, he2, B.add_smul, E.add_smul]
        congr 1
        · rw [B.add_assoc, ← B.add_assoc (B.smul r₁ b), B.add_comm (B.smul r₁ b) x₂,
              B.add_assoc x₂, ← B.add_assoc]
        · rw [E.add_assoc, ← E.add_assoc (E.smul r₁ e₀), E.add_comm (E.smul r₁ e₀) ex₂,
              E.add_assoc ex₂, ← E.add_assoc]
      · intro y e ⟨x, ex, r, hx, h⟩
        rcases Prod.mk.inj h with ⟨hy, he⟩
        refine ⟨B.neg x, E.neg ex, R.neg r, hM.2.2.2.1 _ _ hx, ?_⟩
        rw [hy, he, B.neg_add_rev, E.neg_add_rev, B.neg_smul, E.neg_smul]
      · intro s y e ⟨x, ex, r, hx, h⟩
        rcases Prod.mk.inj h with ⟨hy, he⟩
        refine ⟨B.smul s x, E.smul s ex, R.mul s r, hM.2.2.2.2.1 s _ _ hx, ?_⟩
        rw [hy, he, B.smul_add, E.smul_add, B.mul_smul, E.mul_smul]
    have hEq := hMmax M' hM'P hMM'
    refine ⟨e₀, ?_⟩
    rw [hEq]
    exact ⟨B.zero, E.zero, R.one, hM.2.1, by rw [B.one_smul, E.one_smul, B.zero_add, E.zero_add]⟩
  refine ⟨{
    toFun := fun b => Classical.choose (hdom b)
    map_add := fun b₁ b₂ => by
      have h1 := Classical.choose_spec (hdom b₁)
      have h2 := Classical.choose_spec (hdom b₂)
      have h12 := Classical.choose_spec (hdom (B.add b₁ b₂))
      exact hM.1 _ _ _ h12 (hM.2.2.1 _ _ _ _ h1 h2)
    map_smul := fun r b => by
      have h1 := Classical.choose_spec (hdom b)
      have h12 := Classical.choose_spec (hdom (B.smul r b))
      exact hM.1 _ _ _ h12 (hM.2.2.2.2.1 r _ _ h1)
  }, ?_⟩
  intro a
  exact hM.1 _ _ _ (Classical.choose_spec (hdom (ι.toFun a))) (hM.2.2.2.2.2 a)

theorem baer_criterion {R : Ring.{u}} (E : LModule R) : IsInjective E ↔ BaerCondition E :=
  ⟨isInjective_implies_baer, baer_implies_isInjective⟩

/-! ## Section 5: General Flatness Reduction for Quotient Rings -/

theorem restrict_flat_implies_quot_flat {R : Ring.{u}} (I : TwoSidedIdeal R)
    (M : LModule (QuotientRing.toRing I)) (hflat : IsFlat (QuotientRing.restrictLModule I M)) :
    IsFlat M := by
  intro n q m hsum
  let r : Fin n → R.carrier := fun i => Classical.choose (Quot.exists_rep (q i))
  have hr : ∀ i, QuotientRing.mk I (r i) = q i := fun i => Classical.choose_spec (Quot.exists_rep (q i))
  have hsumR : finSum (QuotientRing.restrictLModule I M)
      (fun i => (QuotientRing.restrictLModule I M).smul (r i) (m i)) =
      (QuotientRing.restrictLModule I M).zero := by
    have h1 : finSum (QuotientRing.restrictLModule I M)
        (fun i => (QuotientRing.restrictLModule I M).smul (r i) (m i)) =
        finSum M (fun i => M.smul (q i) (m i)) := by
      have hfin : ∀ {d : Nat} (f : Fin d → M.carrier),
          finSum (QuotientRing.restrictLModule I M) f = finSum M f := by
        intro d; induction d with
        | zero => intro _; rfl
        | succ d ihd =>
          intro f
          change M.add (finSum (QuotientRing.restrictLModule I M) _) _ = _
          rw [ihd]; rfl
      rw [hfin]
      apply finSum_congr M; intro i
      change M.smul (QuotientRing.mk I (r i)) (m i) = M.smul (q i) (m i)
      rw [hr i]
    rw [h1]; exact hsum
  obtain ⟨k, a, y, hm, hra⟩ := hflat n r m hsumR
  refine ⟨k, fun i j => QuotientRing.mk I (a i j), y, ?_, ?_⟩
  · intro i
    have hfin : ∀ {d : Nat} (f : Fin d → M.carrier),
        finSum (QuotientRing.restrictLModule I M) f = finSum M f := by
      intro d; induction d with
      | zero => intro _; rfl
      | succ d ihd =>
        intro f; change M.add (finSum (QuotientRing.restrictLModule I M) _) _ = _; rw [ihd]; rfl
    rw [hm i, hfin]
  · intro j
    have hmk_sum : ∀ {d : Nat} (f : Fin d → R.carrier),
        finSumR (QuotientRing.toRing I) (fun i => QuotientRing.mk I (f i)) =
        QuotientRing.mk I (finSumR R f) := by
      intro d; induction d with
      | zero => intro _; rfl
      | succ d ihd =>
        intro f
        change QuotientModule.add I.toSubmodule
            (finSumR (QuotientRing.toRing I) (fun i : Fin d => QuotientRing.mk I (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)))
            (QuotientRing.mk I (f ⟨d, Nat.lt_succ_self d⟩)) = _
        rw [ihd]; rfl
    have h1 : finSumR (QuotientRing.toRing I)
        (fun i => (QuotientRing.toRing I).mul (q i) (QuotientRing.mk I (a i j))) =
        finSumR (QuotientRing.toRing I)
        (fun i => QuotientRing.mk I (R.mul (r i) (a i j))) := by
      apply finSumR_congr (QuotientRing.toRing I); intro i
      rw [← hr i]; rfl
    rw [h1, hmk_sum, hra j]

theorem quot_flat_implies_restrict_flat {R : Ring.{u}} (I : TwoSidedIdeal R)
    (hRbar : IsFlat (QuotientModule.toLModule I.toSubmodule))
    (M : LModule (QuotientRing.toRing I)) (hflat : IsFlat M) :
    IsFlat (QuotientRing.restrictLModule I M) := by
  intro n r m hsum
  have hfin : ∀ {d : Nat} (f : Fin d → M.carrier),
      finSum (QuotientRing.restrictLModule I M) f = finSum M f := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ihd =>
      intro f; change M.add (finSum (QuotientRing.restrictLModule I M) _) _ = _; rw [ihd]; rfl
  have hsumQ : finSum M (fun i => M.smul (QuotientRing.mk I (r i)) (m i)) = M.zero := by
    rw [← hfin]; exact hsum
  obtain ⟨k, q, y, hm, hrq⟩ := hflat n (fun i => QuotientRing.mk I (r i)) m hsumQ
  have hEqFin : ∀ {d : Nat} (f : Fin d → (QuotientRing.toRing I).carrier),
      finSum (QuotientModule.toLModule I.toSubmodule) f = finSumR (QuotientRing.toRing I) f := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ihd =>
      intro f
      change QuotientModule.add I.toSubmodule
          (finSum (QuotientModule.toLModule I.toSubmodule) (fun i : Fin d => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
          (f ⟨d, Nat.lt_succ_self d⟩) =
        QuotientModule.add I.toSubmodule
          (finSumR (QuotientRing.toRing I) (fun i : Fin d => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
          (f ⟨d, Nat.lt_succ_self d⟩)
      rw [ihd]
  have hfact : ∀ j : Fin k,
      ∃ (t : Nat) (b : Fin n → Fin t → R.carrier) (c : Fin t → (QuotientRing.toRing I).carrier),
        (∀ i, q i j = finSum (QuotientModule.toLModule I.toSubmodule)
            (fun l => (QuotientModule.toLModule I.toSubmodule).smul (b i l) (c l))) ∧
        (∀ l, finSumR R (fun i => R.mul (r i) (b i l)) = R.zero) := by
    intro j
    have hrelj : finSum (QuotientModule.toLModule I.toSubmodule)
        (fun i => (QuotientModule.toLModule I.toSubmodule).smul (r i) (q i j)) =
        (QuotientModule.toLModule I.toSubmodule).zero := by
      rw [hEqFin]
      have hsm : ∀ i, (QuotientModule.toLModule I.toSubmodule).smul (r i) (q i j) =
          (QuotientRing.toRing I).mul (QuotientRing.mk I (r i)) (q i j) := by
        intro i
        induction (q i j) using Quot.ind with | _ a => rfl
      rw [finSumR_congr (QuotientRing.toRing I) hsm]
      exact hrq j
    exact hRbar n r (fun i => q i j) hrelj
  suffices hpack : ∀ (d : Nat) (q' : Fin n → Fin d → (QuotientRing.toRing I).carrier)
      (y' : Fin d → M.carrier),
      (∀ j : Fin d, ∃ (t : Nat) (b : Fin n → Fin t → R.carrier)
          (c : Fin t → (QuotientRing.toRing I).carrier),
        (∀ i, q' i j = finSum (QuotientModule.toLModule I.toSubmodule)
            (fun l => (QuotientModule.toLModule I.toSubmodule).smul (b i l) (c l))) ∧
        (∀ l, finSumR R (fun i => R.mul (r i) (b i l)) = R.zero)) →
      ∃ (K : Nat) (B : Fin n → Fin K → R.carrier) (Y : Fin K → M.carrier),
        (∀ i, finSum M (fun j => M.smul (q' i j) (y' j)) =
              finSum M (fun s => M.smul (QuotientRing.mk I (B i s)) (Y s))) ∧
        (∀ s, finSumR R (fun i => R.mul (r i) (B i s)) = R.zero) by
    obtain ⟨K, B, Y, hBY, hsyz⟩ := hpack k q y hfact
    refine ⟨K, B, Y, ?_, hsyz⟩
    intro i; rw [hfin, hm i, hBY i]
  intro d; induction d with
  | zero =>
    intro _ _ _
    exact ⟨0, fun _ s => Fin.elim0 s, fun s => Fin.elim0 s, fun _ => rfl, fun s => Fin.elim0 s⟩
  | succ d ihd =>
    intro q' y' hq'
    obtain ⟨K₁, B₁, Y₁, hBY₁, hsyz₁⟩ := ihd
      (fun i j => q' i ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      (fun j => y' ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      (fun j => hq' ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
    obtain ⟨t, b, c, hbc, hbsyz⟩ := hq' ⟨d, Nat.lt_succ_self d⟩
    refine ⟨K₁ + t,
      fun i s => if h : s.1 < K₁ then B₁ i ⟨s.1, h⟩
                 else b i ⟨s.1 - K₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) s.2⟩,
      fun s => if h : s.1 < K₁ then Y₁ ⟨s.1, h⟩
               else M.smul (c ⟨s.1 - K₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) s.2⟩)
                           (y' ⟨d, Nat.lt_succ_self d⟩),
      ?_, ?_⟩
    · have hsplit : ∀ {d₁ d₂ : Nat} (f : Fin (d₁ + d₂) → M.carrier),
          finSum M f = M.add
            (finSum M (fun j : Fin d₁ => f ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right d₁ d₂)⟩))
            (finSum M (fun j : Fin d₂ => f ⟨d₁ + j.1, Nat.add_lt_add_left j.2 d₁⟩)) := by
        intro d₁ d₂; induction d₂ with
        | zero => intro f; simp only [finSum, M.add_zero]; rfl
        | succ d₂ ih =>
          intro f
          change M.add (finSum M (fun j : Fin (d₁ + d₂) => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
                       (f ⟨d₁ + d₂, Nat.lt_succ_self (d₁ + d₂)⟩) = _
          rw [ih, M.add_assoc]; rfl
      intro i
      change M.add (finSum M (fun j : Fin d => M.smul (q' i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (y' ⟨j.1, Nat.lt_succ_of_lt j.2⟩)))
                   (M.smul (q' i ⟨d, Nat.lt_succ_self d⟩) (y' ⟨d, Nat.lt_succ_self d⟩)) = _
      rw [hsplit]
      have hL : finSum M (fun j : Fin K₁ =>
          M.smul (QuotientRing.mk I (if h : j.1 < K₁ then B₁ i ⟨j.1, h⟩
                  else b i ⟨j.1 - K₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.lt_of_lt_of_le j.2 (Nat.le_add_right K₁ t))⟩))
                 (if h : j.1 < K₁ then Y₁ ⟨j.1, h⟩
                  else M.smul (c ⟨j.1 - K₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.lt_of_lt_of_le j.2 (Nat.le_add_right K₁ t))⟩)
                              (y' ⟨d, Nat.lt_succ_self d⟩))) =
          finSum M (fun j : Fin K₁ => M.smul (QuotientRing.mk I (B₁ i j)) (Y₁ j)) := by
        apply finSum_congr M; intro j; simp [j.2]
      have hR : finSum M (fun j : Fin t =>
          M.smul (QuotientRing.mk I (if h : K₁ + j.1 < K₁ then B₁ i ⟨K₁ + j.1, h⟩
                  else b i ⟨K₁ + j.1 - K₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.add_lt_add_left j.2 K₁)⟩))
                 (if h : K₁ + j.1 < K₁ then Y₁ ⟨K₁ + j.1, h⟩
                  else M.smul (c ⟨K₁ + j.1 - K₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.add_lt_add_left j.2 K₁)⟩)
                              (y' ⟨d, Nat.lt_succ_self d⟩))) =
          M.smul (q' i ⟨d, Nat.lt_succ_self d⟩) (y' ⟨d, Nat.lt_succ_self d⟩) := by
        have hstep : finSum M (fun j : Fin t =>
            M.smul (QuotientRing.mk I (if h : K₁ + j.1 < K₁ then B₁ i ⟨K₁ + j.1, h⟩
                    else b i ⟨K₁ + j.1 - K₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.add_lt_add_left j.2 K₁)⟩))
                   (if h : K₁ + j.1 < K₁ then Y₁ ⟨K₁ + j.1, h⟩
                    else M.smul (c ⟨K₁ + j.1 - K₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.add_lt_add_left j.2 K₁)⟩)
                                (y' ⟨d, Nat.lt_succ_self d⟩))) =
            finSum M (fun l : Fin t => M.smul (QuotientRing.mk I (b i l)) (M.smul (c l) (y' ⟨d, Nat.lt_succ_self d⟩))) := by
          apply finSum_congr M; intro j
          have hnot : ¬ (K₁ + j.1 < K₁) := Nat.not_lt.mpr (Nat.le_add_right K₁ j.1)
          simp only [hnot, dite_false]
          have hsub : K₁ + j.1 - K₁ = j.1 := Nat.add_sub_cancel_left K₁ j.1
          congr 1
          · congr 1; congr 1; exact Fin.ext hsub
          · congr 1; congr 1; exact Fin.ext hsub
        rw [hstep, hbc i]
        have hEq := hEqFin (fun l => (QuotientModule.toLModule I.toSubmodule).smul (b i l) (c l))
        rw [hEq]
        have hsmr := finSum_smul_right M (y' ⟨d, Nat.lt_succ_self d⟩)
          (fun l => (QuotientModule.toLModule I.toSubmodule).smul (b i l) (c l))
        rw [hsmr]
        apply finSum_congr M; intro l
        have hsm : (QuotientModule.toLModule I.toSubmodule).smul (b i l) (c l) =
            (QuotientRing.toRing I).mul (QuotientRing.mk I (b i l)) (c l) := by
          induction (c l) using Quot.ind with | _ a => rfl
        rw [hsm, M.mul_smul]
      rw [hL, hR, hBY₁ i]
    · intro s
      by_cases h : s.1 < K₁
      · simp only [h, dite_true]; exact hsyz₁ ⟨s.1, h⟩
      · simp only [h, dite_false]; exact hbsyz ⟨s.1 - K₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) s.2⟩

/-! ## Section 5b: `ℚ/ℤ`, Enough Injectives, and Existence of Injective Hulls -/

section InjectiveHulls

/-- Equivalence relation for `ℚ/ℤ` on pairs `(a, d) : Int × Nat` representing `a / (d + 1) mod ℤ`. -/
def QModZRel (p q : Int × Nat) : Prop :=
  ∃ k : Int, p.1 * ((q.2 : Int) + 1) - q.1 * ((p.2 : Int) + 1) =
    k * (((p.2 : Int) + 1) * ((q.2 : Int) + 1))

theorem qmodzRel_refl (p : Int × Nat) : QModZRel p p :=
  ⟨0, by simp [Int.sub_self, Int.zero_mul]⟩

theorem qmodzRel_symm {p q : Int × Nat} (h : QModZRel p q) : QModZRel q p := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, ?_⟩
  have h1 : q.1 * ((p.2 : Int) + 1) - p.1 * ((q.2 : Int) + 1) =
      -(p.1 * ((q.2 : Int) + 1) - q.1 * ((p.2 : Int) + 1)) := by omega
  rw [h1, hk, Int.neg_mul, Int.mul_comm ((q.2 : Int) + 1)]

theorem qmodzRel_trans {p q r : Int × Nat} (h1 : QModZRel p q) (h2 : QModZRel q r) :
    QModZRel p r := by
  obtain ⟨k₁, hk₁⟩ := h1
  obtain ⟨k₂, hk₂⟩ := h2
  refine ⟨k₁ + k₂, ?_⟩
  have haux : ∀ (a b c dp dq dr : Int), dq ≠ 0 →
      a * dq - b * dp = k₁ * (dp * dq) →
      b * dr - c * dq = k₂ * (dq * dr) →
      a * dr - c * dp = (k₁ + k₂) * (dp * dr) := by
    intro a b c dp dq dr hdq h₁ h₂
    apply Int.eq_of_mul_eq_mul_right hdq
    have hL : (a * dr - c * dp) * dq = (a * dq - b * dp) * dr + (b * dr - c * dq) * dp := by
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
      have a1 : a * dr * dq = a * dq * dr := by rw [Int.mul_assoc, Int.mul_comm dr dq, ← Int.mul_assoc]
      have a2 : c * dp * dq = c * dq * dp := by rw [Int.mul_assoc, Int.mul_comm dp dq, ← Int.mul_assoc]
      have a3 : b * dp * dr = b * dr * dp := by rw [Int.mul_assoc, Int.mul_comm dp dr, ← Int.mul_assoc]
      rw [a1, a2, a3]; omega
    rw [hL, h₁, h₂, Int.add_mul, Int.add_mul]
    have b1 : k₁ * (dp * dq) * dr = k₁ * (dp * dr) * dq := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      congr 1; congr 1; exact Int.mul_comm dq dr
    have b2 : k₂ * (dq * dr) * dp = k₂ * (dp * dr) * dq := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      congr 1
      calc dq * (dr * dp) = dq * (dp * dr) := by rw [Int.mul_comm dr dp]
        _ = (dp * dr) * dq := Int.mul_comm dq (dp * dr)
        _ = dp * (dr * dq) := Int.mul_assoc dp dr dq
    rw [b1, b2]
  exact haux p.1 q.1 r.1 ((p.2 : Int) + 1) ((q.2 : Int) + 1) ((r.2 : Int) + 1) (by omega) hk₁ hk₂

def QModZ : Type 0 := Quot QModZRel

namespace QModZ

def mk (a : Int) (d : Nat) : QModZ := Quot.mk QModZRel (a, d)

def zero : QModZ := mk 0 0

theorem exact {p q : Int × Nat} (h : Quot.mk QModZRel p = Quot.mk QModZRel q) : QModZRel p q := by
  have hrel := quot_exact h
  clear h
  induction hrel with
  | rel _ _ h' => exact h'
  | refl a => exact qmodzRel_refl a
  | symm _ _ _ ih => exact qmodzRel_symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact qmodzRel_trans ih1 ih2

def addRaw (p q : Int × Nat) : Int × Nat :=
  (p.1 * ((q.2 : Int) + 1) + q.1 * ((p.2 : Int) + 1), (p.2 + 1) * (q.2 + 1) - 1)

theorem addRaw_den (p q : Int × Nat) :
    (((addRaw p q).2 : Int) + 1) = ((p.2 : Int) + 1) * ((q.2 : Int) + 1) := by
  dsimp only [addRaw]
  have hpos : 1 ≤ (p.2 + 1) * (q.2 + 1) := Nat.mul_pos (Nat.succ_pos p.2) (Nat.succ_pos q.2)
  have hint : (((p.2 + 1) * (q.2 + 1) - 1 : Nat) : Int) + 1 = (((p.2 + 1) * (q.2 + 1) : Nat) : Int) := by
    omega
  rw [hint, Int.natCast_mul, Int.natCast_add, Int.natCast_add]; rfl

theorem addRaw_congr_right (p q₁ q₂ : Int × Nat) (h : QModZRel q₁ q₂) :
    QModZRel (addRaw p q₁) (addRaw p q₂) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rw [addRaw_den p q₁, addRaw_den p q₂]
  dsimp only [addRaw]
  have haux : ∀ (a b₁ b₂ dp d1 d2 : Int),
      b₁ * d2 - b₂ * d1 = k * (d1 * d2) →
      (a * d1 + b₁ * dp) * (dp * d2) - (a * d2 + b₂ * dp) * (dp * d1) =
      k * ((dp * d1) * (dp * d2)) := by
    intro a b₁ b₂ dp d1 d2 hk'
    have hL : (a * d1 + b₁ * dp) * (dp * d2) - (a * d2 + b₂ * dp) * (dp * d1) =
        (b₁ * d2 - b₂ * d1) * (dp * dp) := by
      rw [Int.add_mul, Int.add_mul, Int.sub_mul]
      have t1 : a * d1 * (dp * d2) = a * d2 * (dp * d1) := by
        rw [Int.mul_assoc, Int.mul_assoc]
        congr 1
        calc d1 * (dp * d2) = d1 * (d2 * dp) := by rw [Int.mul_comm dp d2]
          _ = (d1 * d2) * dp := (Int.mul_assoc _ _ _).symm
          _ = (d2 * d1) * dp := by rw [Int.mul_comm d1 d2]
          _ = d2 * (d1 * dp) := Int.mul_assoc _ _ _
          _ = d2 * (dp * d1) := by rw [Int.mul_comm d1 dp]
      have t2 : b₁ * dp * (dp * d2) = b₁ * d2 * (dp * dp) := by
        rw [Int.mul_assoc, Int.mul_assoc]; congr 1
        calc dp * (dp * d2) = (dp * dp) * d2 := (Int.mul_assoc _ _ _).symm
          _ = d2 * (dp * dp) := Int.mul_comm _ _
      have t3 : b₂ * dp * (dp * d1) = b₂ * d1 * (dp * dp) := by
        rw [Int.mul_assoc, Int.mul_assoc]; congr 1
        calc dp * (dp * d1) = (dp * dp) * d1 := (Int.mul_assoc _ _ _).symm
          _ = d1 * (dp * dp) := Int.mul_comm _ _
      rw [t1, t2, t3]; omega
    rw [hL, hk', Int.mul_assoc]
    congr 1
    calc (d1 * d2) * (dp * dp) = d1 * (d2 * (dp * dp)) := Int.mul_assoc _ _ _
      _ = d1 * ((d2 * dp) * dp) := by rw [Int.mul_assoc d2 dp dp]
      _ = d1 * ((dp * d2) * dp) := by rw [Int.mul_comm d2 dp]
      _ = d1 * (dp * (dp * d2)) := by rw [Int.mul_comm (dp * d2) dp]
      _ = (d1 * dp) * (dp * d2) := (Int.mul_assoc _ _ _).symm
      _ = (dp * d1) * (dp * d2) := by rw [Int.mul_comm d1 dp]
  exact haux p.1 q₁.1 q₂.1 ((p.2 : Int) + 1) ((q₁.2 : Int) + 1) ((q₂.2 : Int) + 1) hk

theorem addRaw_comm_rel (p q : Int × Nat) : QModZRel (addRaw p q) (addRaw q p) := by
  refine ⟨0, ?_⟩
  rw [addRaw_den p q, addRaw_den q p, Int.zero_mul]
  dsimp only [addRaw]
  rw [Int.add_comm (p.1 * ((q.2 : Int) + 1)), Int.mul_comm ((q.2 : Int) + 1) ((p.2 : Int) + 1)]
  exact Int.sub_self _

def add : QModZ → QModZ → QModZ :=
  quot_lift₂ (fun p q => Quot.mk QModZRel (addRaw p q))
    (fun p q₁ q₂ h => Quot.sound (addRaw_congr_right p q₁ q₂ h))
    (fun p₁ p₂ q h =>
      (Quot.sound (addRaw_comm_rel p₁ q)).trans
        ((Quot.sound (addRaw_congr_right q p₁ p₂ h)).trans
          (Quot.sound (addRaw_comm_rel q p₂))))

def neg : QModZ → QModZ :=
  Quot.lift (fun p => mk (-p.1) p.2) (fun p q ⟨k, hk⟩ => by
    apply Quot.sound; refine ⟨-k, ?_⟩
    dsimp only; rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
    omega)

theorem add_comm (x y : QModZ) : add x y = add y x := by
  induction x using Quot.ind with | _ p =>
  induction y using Quot.ind with | _ q =>
  exact Quot.sound (addRaw_comm_rel p q)

theorem zero_add (x : QModZ) : add zero x = x := by
  induction x using Quot.ind with | _ p =>
  apply Quot.sound; refine ⟨0, ?_⟩
  rw [addRaw_den (0, 0) p, Int.zero_mul]
  dsimp only [addRaw]
  simp only [Int.zero_mul, Int.zero_add, Int.ofNat_zero, Int.mul_one, Int.one_mul]
  exact Int.sub_self _

theorem add_zero (x : QModZ) : add x zero = x := by
  rw [add_comm]; exact zero_add x

theorem add_neg (x : QModZ) : add x (neg x) = zero := by
  induction x using Quot.ind with | _ p =>
  apply Quot.sound; refine ⟨0, ?_⟩
  rw [addRaw_den p (-p.1, p.2), Int.zero_mul]
  dsimp only [addRaw]
  rw [Int.neg_mul]
  have h0 : p.1 * ((p.2 : Int) + 1) + -(p.1 * ((p.2 : Int) + 1)) = 0 := by omega
  rw [h0, Int.zero_mul, Int.zero_mul, Int.sub_self]

theorem add_assoc (x y z : QModZ) : add (add x y) z = add x (add y z) := by
  induction x using Quot.ind with | _ p =>
  induction y using Quot.ind with | _ q =>
  induction z using Quot.ind with | _ r =>
  apply Quot.sound; refine ⟨0, ?_⟩
  rw [addRaw_den (addRaw p q) r, addRaw_den p q, addRaw_den p (addRaw q r), addRaw_den q r, Int.zero_mul]
  let dp : Int := (p.2 : Int) + 1
  let dq : Int := (q.2 : Int) + 1
  let dr : Int := (r.2 : Int) + 1
  have hden1 : (((addRaw p q).2 : Int) + 1) = dp * dq := addRaw_den p q
  have hden2 : (((addRaw q r).2 : Int) + 1) = dq * dr := addRaw_den q r
  change ((p.1 * dq + q.1 * dp) * dr + r.1 * (((addRaw p q).2 : Int) + 1)) * (dp * (dq * dr)) -
         (p.1 * (((addRaw q r).2 : Int) + 1) + (q.1 * dr + r.1 * dq) * dp) * (dp * dq * dr) = 0
  rw [hden1, hden2]
  have haux : ∀ (a b c dp dq dr : Int),
      ((a * dq + b * dp) * dr + c * (dp * dq)) * (dp * (dq * dr)) -
      (a * (dq * dr) + (b * dr + c * dq) * dp) * (dp * dq * dr) = 0 := by
    intro a b c dp dq dr
    have hD : dp * dq * dr = dp * (dq * dr) := Int.mul_assoc dp dq dr
    have hN : (a * dq + b * dp) * dr + c * (dp * dq) =
              a * (dq * dr) + (b * dr + c * dq) * dp := by
      rw [Int.add_mul, Int.add_mul, Int.mul_assoc a, Int.mul_assoc b, Int.mul_assoc b,
          Int.mul_assoc c, Int.mul_comm dp dr, Int.mul_comm dp dq, Int.add_assoc]
    rw [hD, hN, Int.sub_self]
  exact haux p.1 q.1 r.1 dp dq dr

def nsmul : Nat → QModZ → QModZ
  | 0, _ => zero
  | n + 1, x => add (nsmul n x) x

theorem nsmul_mk (k : Nat) (a : Int) (d : Nat) :
    nsmul k (mk a d) = mk ((k : Int) * a) d := by
  induction k with
  | zero =>
    apply Quot.sound; refine ⟨0, ?_⟩
    simp only [Int.ofNat_zero, Int.zero_mul, Int.sub_self]
  | succ k ih =>
    simp only [nsmul, ih]
    apply Quot.sound; refine ⟨0, ?_⟩
    rw [addRaw_den ((k : Int) * a, d) (a, d), Int.zero_mul]
    dsimp only [addRaw]
    have h1 : (((k + 1 : Nat) : Int) * a) = (k : Int) * a + a := by
      rw [Int.natCast_add, Int.add_mul]; simp [Int.one_mul]
    have haux : ∀ (x y dd : Int), (x * dd + y * dd) * dd - (x + y) * (dd * dd) = 0 := by
      intro x y dd
      rw [Int.add_mul, Int.add_mul, Int.mul_assoc x, Int.mul_assoc y, Int.sub_self]
    change ((k : Int) * a * ((d : Int) + 1) + a * ((d : Int) + 1)) * ((d : Int) + 1) -
           (((k + 1 : Nat) : Int) * a) * (((d : Int) + 1) * ((d : Int) + 1)) = 0
    rw [h1]
    exact haux ((k : Int) * a) a ((d : Int) + 1)

theorem nsmul_add (k : Nat) (x y : QModZ) :
    nsmul k (add x y) = add (nsmul k x) (nsmul k y) := by
  induction k with
  | zero => exact (add_zero zero).symm
  | succ k ih =>
    simp only [nsmul, ih]
    rw [add_assoc, ← add_assoc (nsmul k y), add_comm (nsmul k y) x, add_assoc x, ← add_assoc]

/-- Divisibility of `ℚ/ℤ`: for every `x : QModZ` and `m > 0`, there is `y` with `m • y = x`. -/
theorem divisible (x : QModZ) (m : Nat) (hm : 0 < m) : ∃ y : QModZ, nsmul m y = x := by
  induction x using Quot.ind with | _ p =>
  refine ⟨mk p.1 ((p.2 + 1) * m - 1), ?_⟩
  rw [nsmul_mk]
  apply Quot.sound; refine ⟨0, ?_⟩
  rw [Int.zero_mul]
  have hpos : 1 ≤ (p.2 + 1) * m := Nat.mul_pos (Nat.succ_pos p.2) hm
  have hden : (((p.2 + 1) * m - 1 : Nat) : Int) + 1 = ((p.2 : Int) + 1) * (m : Int) := by
    have h1 : (((p.2 + 1) * m - 1 : Nat) : Int) + 1 = (((p.2 + 1) * m : Nat) : Int) := by omega
    rw [h1, Int.natCast_mul, Int.natCast_add]; rfl
  dsimp only
  rw [hden]
  have hEq : (m : Int) * p.1 * ((p.2 : Int) + 1) = p.1 * (((p.2 : Int) + 1) * (m : Int)) := by
    rw [Int.mul_comm (m : Int) p.1, Int.mul_assoc, Int.mul_comm (m : Int)]
  rw [hEq, Int.sub_self]

theorem mk_one_ne_zero (d : Nat) (hd : 1 ≤ d) : mk 1 d ≠ zero := by
  intro h
  obtain ⟨k, hk⟩ := exact h
  dsimp only at hk
  simp only [Int.ofNat_zero, Int.zero_add, Int.mul_one, Int.zero_mul, Int.sub_zero] at hk
  have hd2 : (d : Int) + 1 ≥ 2 := by omega
  by_cases hk0 : k = 0
  · subst hk0; simp at hk
  · by_cases hkpos : k ≥ 1
    · have : k * ((d : Int) + 1) ≥ 1 * 2 := Int.mul_le_mul hkpos hd2 (by omega) (by omega)
      omega
    · have hkneg : k ≤ -1 := by omega
      have : (-k) * ((d : Int) + 1) ≥ 1 * 2 := Int.mul_le_mul (by omega) hd2 (by omega) (by omega)
      have hneg : (-k) * ((d : Int) + 1) = -(k * ((d : Int) + 1)) := Int.neg_mul k _
      omega

theorem add_left_cancel {x y z : QModZ} (h : add x y = add x z) : y = z := by
  have h1 : add (neg x) (add x y) = add (neg x) (add x z) := by rw [h]
  rw [← add_assoc, ← add_assoc, add_comm (neg x) x, add_neg, zero_add, zero_add] at h1
  exact h1

theorem neg_zero : neg zero = zero := by
  apply add_left_cancel (x := zero); rw [add_neg, add_zero]

theorem neg_add_rev (x y : QModZ) : neg (add x y) = add (neg x) (neg y) := by
  apply add_left_cancel (x := add x y); rw [add_neg]; symm
  calc add (add x y) (add (neg x) (neg y))
      = add (add x (neg x)) (add y (neg y)) := by
        rw [add_assoc, ← add_assoc y, add_comm y (neg x), add_assoc (neg x), ← add_assoc]
    _ = zero := by rw [add_neg, add_neg, add_zero]

def zsmul (k : Int) (x : QModZ) : QModZ :=
  match k with
  | Int.ofNat n => nsmul n x
  | Int.negSucc n => neg (nsmul (n + 1) x)

theorem zsmul_add (k : Int) (x y : QModZ) :
    zsmul k (add x y) = add (zsmul k x) (zsmul k y) := by
  cases k with
  | ofNat n => exact nsmul_add n x y
  | negSucc n => simp only [zsmul]; rw [nsmul_add, neg_add_rev]

theorem nsmul_add_nat (m n : Nat) (x : QModZ) :
    nsmul (m + n) x = add (nsmul m x) (nsmul n x) := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih =>
    change nsmul ((m + n) + 1) x = _
    simp only [nsmul, ih, add_assoc]

theorem zsmul_neg (k : Int) (x : QModZ) : zsmul (-k) x = neg (zsmul k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ n => rfl
  | negSucc n =>
    change nsmul (n + 1) x = neg (neg (nsmul (n + 1) x))
    apply add_left_cancel (x := neg (nsmul (n + 1) x))
    rw [add_neg, add_comm, add_neg]

theorem add_zsmul (k₁ k₂ : Int) (x : QModZ) :
    zsmul (k₁ + k₂) x = add (zsmul k₁ x) (zsmul k₂ x) := by
  have hsub : ∀ a b : Nat, add (nsmul a x) (neg (nsmul b x)) = zsmul ((a : Int) - (b : Int)) x := by
    intro a b
    by_cases h : b ≤ a
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
      have hint : (a : Int) - (b : Int) = Int.ofNat c := by
        change (a : Int) - (b : Int) = (c : Int); omega
      rw [hint, hc, nsmul_add_nat, add_comm (nsmul b x), add_assoc, add_neg, add_zero]; rfl
    · have hlt : a < b := Nat.lt_of_not_le h
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hlt
      have hint : (a : Int) - (b : Int) = Int.negSucc c := by omega
      rw [hint, hc]
      simp only [zsmul]
      have hbc : a + c + 1 = a + (c + 1) := by omega
      rw [hbc, nsmul_add_nat a (c + 1), neg_add_rev, ← add_assoc, add_neg, zero_add]
  cases k₁ with
  | ofNat a =>
    cases k₂ with
    | ofNat b => exact nsmul_add_nat a b x
    | negSucc b =>
      have h : Int.ofNat a + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int) := by
        change (a : Int) + -((b + 1 : Nat) : Int) = (a : Int) - ((b + 1 : Nat) : Int); omega
      rw [h]; exact (hsub a (b + 1)).symm
  | negSucc a =>
    cases k₂ with
    | ofNat b =>
      have h : Int.negSucc a + Int.ofNat b = (b : Int) - ((a + 1 : Nat) : Int) := by
        change -((a + 1 : Nat) : Int) + (b : Int) = (b : Int) - ((a + 1 : Nat) : Int); omega
      rw [h, add_comm]; exact (hsub b (a + 1)).symm
    | negSucc b =>
      have h : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
      rw [h]; simp only [zsmul]
      have h1 : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
      rw [h1, nsmul_add_nat, neg_add_rev]

end QModZ

/-! ### Extending Additive Homomorphisms into `ℚ/ℤ` -/

def abNsmul {R : Ring.{u}} (M : LModule R) : Nat → M.carrier → M.carrier
  | 0, _ => M.zero
  | n + 1, x => M.add (abNsmul M n x) x

def abZsmul {R : Ring.{u}} (M : LModule R) (k : Int) (x : M.carrier) : M.carrier :=
  match k with
  | Int.ofNat n => abNsmul M n x
  | Int.negSucc n => M.neg (abNsmul M (n + 1) x)

theorem abNsmul_add_nat {R : Ring.{u}} (M : LModule R) (m n : Nat) (x : M.carrier) :
    abNsmul M (m + n) x = M.add (abNsmul M m x) (abNsmul M n x) := by
  induction n with
  | zero => exact (M.add_zero _).symm
  | succ n ih =>
    change abNsmul M ((m + n) + 1) x = _
    simp only [abNsmul, ih, M.add_assoc]

theorem abZsmul_neg {R : Ring.{u}} (M : LModule R) (k : Int) (x : M.carrier) :
    abZsmul M (-k) x = M.neg (abZsmul M k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact M.neg_zero.symm
    | succ n => rfl
  | negSucc n => exact (M.neg_neg _).symm

theorem add_abZsmul {R : Ring.{u}} (M : LModule R) (k₁ k₂ : Int) (x : M.carrier) :
    abZsmul M (k₁ + k₂) x = M.add (abZsmul M k₁ x) (abZsmul M k₂ x) := by
  have hsub : ∀ a b : Nat, M.add (abNsmul M a x) (M.neg (abNsmul M b x)) = abZsmul M ((a : Int) - (b : Int)) x := by
    intro a b
    by_cases h : b ≤ a
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
      have hint : (a : Int) - (b : Int) = Int.ofNat c := by
        change (a : Int) - (b : Int) = (c : Int); omega
      rw [hint, hc, abNsmul_add_nat, M.add_comm (abNsmul M b x), M.add_assoc, M.add_neg, M.add_zero]; rfl
    · have hlt : a < b := Nat.lt_of_not_le h
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hlt
      have hint : (a : Int) - (b : Int) = Int.negSucc c := by omega
      rw [hint, hc]; simp only [abZsmul]
      have hbc : a + c + 1 = a + (c + 1) := by omega
      rw [hbc, abNsmul_add_nat M a (c + 1), M.neg_add_rev, ← M.add_assoc, M.add_neg, M.zero_add]
  cases k₁ with
  | ofNat a =>
    cases k₂ with
    | ofNat b => exact abNsmul_add_nat M a b x
    | negSucc b =>
      have h : Int.ofNat a + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int) := by
        change (a : Int) + -((b + 1 : Nat) : Int) = (a : Int) - ((b + 1 : Nat) : Int); omega
      rw [h]; exact (hsub a (b + 1)).symm
  | negSucc a =>
    cases k₂ with
    | ofNat b =>
      have h : Int.negSucc a + Int.ofNat b = (b : Int) - ((a + 1 : Nat) : Int) := by
        change -((a + 1 : Nat) : Int) + (b : Int) = (b : Int) - ((a + 1 : Nat) : Int); omega
      rw [h, M.add_comm]; exact (hsub b (a + 1)).symm
    | negSucc b =>
      have h : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
      rw [h]; simp only [abZsmul]
      have h1 : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
      rw [h1, abNsmul_add_nat, M.neg_add_rev]

theorem abZsmul_mul {R : Ring.{u}} (M : LModule R) (k₁ k₂ : Int) (x : M.carrier) :
    abZsmul M (k₁ * k₂) x = abZsmul M k₁ (abZsmul M k₂ x) := by
  have hnat : ∀ n : Nat, ∀ y : M.carrier, abNsmul M n (M.neg y) = M.neg (abNsmul M n y) := by
    intro n y; induction n with
    | zero => exact M.neg_zero.symm
    | succ n ih => simp only [abNsmul, ih, M.neg_add_rev]
  have hmul_nat : ∀ a b : Nat, ∀ y : M.carrier, abNsmul M (a * b) y = abNsmul M a (abNsmul M b y) := by
    intro a b y; induction a with
    | zero => simp [abNsmul]
    | succ a ih =>
      rw [Nat.succ_mul, abNsmul_add_nat, ih]; rfl
  cases k₁ with
  | ofNat a =>
    cases k₂ with
    | ofNat b => exact hmul_nat a b x
    | negSucc b =>
      have h : Int.ofNat a * Int.negSucc b = -(Int.ofNat (a * (b + 1))) := by
        change (a : Int) * -((b + 1 : Nat) : Int) = -((a * (b + 1) : Nat) : Int)
        rw [Int.mul_neg, Int.natCast_mul]
      rw [h, abZsmul_neg]
      change M.neg (abNsmul M (a * (b + 1)) x) = abNsmul M a (M.neg (abNsmul M (b + 1) x))
      rw [hmul_nat, hnat]
  | negSucc a =>
    cases k₂ with
    | ofNat b =>
      have h : Int.negSucc a * Int.ofNat b = -(Int.ofNat ((a + 1) * b)) := by
        change -((a + 1 : Nat) : Int) * (b : Int) = -(((a + 1) * b : Nat) : Int)
        rw [Int.neg_mul, Int.natCast_mul]
      rw [h, abZsmul_neg]
      change M.neg (abNsmul M ((a + 1) * b) x) = M.neg (abNsmul M (a + 1) (abNsmul M b x))
      rw [hmul_nat]
    | negSucc b =>
      have h : Int.negSucc a * Int.negSucc b = Int.ofNat ((a + 1) * (b + 1)) := by
        change -((a + 1 : Nat) : Int) * -((b + 1 : Nat) : Int) = (((a + 1) * (b + 1) : Nat) : Int)
        rw [Int.neg_mul_neg, Int.natCast_mul]
      rw [h]
      change abNsmul M ((a + 1) * (b + 1)) x = M.neg (abNsmul M (a + 1) (M.neg (abNsmul M (b + 1) x)))
      rw [hmul_nat, hnat, M.neg_neg]

theorem qmodz_zsmul_mul (k₁ k₂ : Int) (x : QModZ) :
    QModZ.zsmul (k₁ * k₂) x = QModZ.zsmul k₁ (QModZ.zsmul k₂ x) := by
  have hnat : ∀ n : Nat, ∀ y : QModZ, QModZ.nsmul n (QModZ.neg y) = QModZ.neg (QModZ.nsmul n y) := by
    intro n y; induction n with
    | zero => exact QModZ.neg_zero.symm
    | succ n ih => simp only [QModZ.nsmul, ih, QModZ.neg_add_rev]
  have hmul_nat : ∀ a b : Nat, ∀ y : QModZ, QModZ.nsmul (a * b) y = QModZ.nsmul a (QModZ.nsmul b y) := by
    intro a b y; induction a with
    | zero => simp [QModZ.nsmul]
    | succ a ih => rw [Nat.succ_mul, QModZ.nsmul_add_nat, ih]; rfl
  have hneg_neg : ∀ y : QModZ, QModZ.neg (QModZ.neg y) = y := by
    intro y; apply QModZ.add_left_cancel (x := QModZ.neg y); rw [QModZ.add_neg, QModZ.add_comm, QModZ.add_neg]
  cases k₁ with
  | ofNat a =>
    cases k₂ with
    | ofNat b => exact hmul_nat a b x
    | negSucc b =>
      have h : Int.ofNat a * Int.negSucc b = -(Int.ofNat (a * (b + 1))) := by
        change (a : Int) * -((b + 1 : Nat) : Int) = -((a * (b + 1) : Nat) : Int)
        rw [Int.mul_neg, Int.natCast_mul]
      rw [h, QModZ.zsmul_neg]
      change QModZ.neg (QModZ.nsmul (a * (b + 1)) x) = QModZ.nsmul a (QModZ.neg (QModZ.nsmul (b + 1) x))
      rw [hmul_nat, hnat]
  | negSucc a =>
    cases k₂ with
    | ofNat b =>
      have h : Int.negSucc a * Int.ofNat b = -(Int.ofNat ((a + 1) * b)) := by
        change -((a + 1 : Nat) : Int) * (b : Int) = -(((a + 1) * b : Nat) : Int)
        rw [Int.neg_mul, Int.natCast_mul]
      rw [h, QModZ.zsmul_neg]
      change QModZ.neg (QModZ.nsmul ((a + 1) * b) x) = QModZ.neg (QModZ.nsmul (a + 1) (QModZ.nsmul b x))
      rw [hmul_nat]
    | negSucc b =>
      have h : Int.negSucc a * Int.negSucc b = Int.ofNat ((a + 1) * (b + 1)) := by
        change -((a + 1 : Nat) : Int) * -((b + 1 : Nat) : Int) = (((a + 1) * (b + 1) : Nat) : Int)
        rw [Int.neg_mul_neg, Int.natCast_mul]
      rw [h]
      change QModZ.nsmul ((a + 1) * (b + 1)) x = QModZ.neg (QModZ.nsmul (a + 1) (QModZ.neg (QModZ.nsmul (b + 1) x)))
      rw [hmul_nat, hnat, hneg_neg]

/-- Well-ordering on `Nat` (classical): any inhabited predicate on `Nat` has a least element. -/
theorem nat_least (P : Nat → Prop) (h : ∃ n, P n) : ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  obtain ⟨n, hn⟩ := h
  suffices ∀ bound, ∀ m ≤ bound, P m → ∃ d, P d ∧ ∀ k, k < d → ¬ P k from this n n (Nat.le_refl n) hn
  intro bound
  induction bound with
  | zero =>
    intro m hm hPm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0; exact ⟨0, hPm, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ bound ih =>
    intro m hm hPm
    by_cases hex : ∃ k ≤ bound, P k
    · obtain ⟨k, hk, hPk⟩ := hex; exact ih k hk hPk
    · refine ⟨m, hPm, fun k hk => ?_⟩
      have hkle : k ≤ bound := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hk hm)
      exact fun hPk => hex ⟨k, hkle, hPk⟩

/-- Additive homomorphism from a left `R`-module into `ℚ/ℤ`. -/
structure AbHom {R : Ring.{u}} (M : LModule R) where
  toFun : M.carrier → QModZ
  map_add : ∀ x y, toFun (M.add x y) = QModZ.add (toFun x) (toFun y)

theorem AbHom.map_zero {R : Ring.{u}} {M : LModule R} (φ : AbHom M) :
    φ.toFun M.zero = QModZ.zero := by
  apply QModZ.add_left_cancel (x := φ.toFun M.zero)
  rw [← φ.map_add, M.add_zero, QModZ.add_zero]

theorem AbHom.map_neg {R : Ring.{u}} {M : LModule R} (φ : AbHom M) (x : M.carrier) :
    φ.toFun (M.neg x) = QModZ.neg (φ.toFun x) := by
  apply QModZ.add_left_cancel (x := φ.toFun x)
  rw [← φ.map_add, M.add_neg, φ.map_zero, QModZ.add_neg]

/-- Extending any partial additive homomorphism into `ℚ/ℤ` to the whole module `M`. -/
theorem ab_extend_qmodz {R : Ring.{u}} (M : LModule R)
    (G₀ : M.carrier × QModZ → Prop)
    (hfun : ∀ x q₁ q₂, G₀ (x, q₁) → G₀ (x, q₂) → q₁ = q₂)
    (hzero : G₀ (M.zero, QModZ.zero))
    (hadd : ∀ x₁ q₁ x₂ q₂, G₀ (x₁, q₁) → G₀ (x₂, q₂) → G₀ (M.add x₁ x₂, QModZ.add q₁ q₂))
    (hneg : ∀ x q, G₀ (x, q) → G₀ (M.neg x, QModZ.neg q)) :
    ∃ φ : AbHom M, ∀ x q, G₀ (x, q) → φ.toFun x = q := by
  let IsPart (S : M.carrier × QModZ → Prop) : Prop :=
    (∀ x q₁ q₂, S (x, q₁) → S (x, q₂) → q₁ = q₂) ∧
    S (M.zero, QModZ.zero) ∧
    (∀ x₁ q₁ x₂ q₂, S (x₁, q₁) → S (x₂, q₂) → S (M.add x₁ x₂, QModZ.add q₁ q₂)) ∧
    (∀ x q, S (x, q) → S (M.neg x, QModZ.neg q))
  have hG₀ : IsPart G₀ := ⟨hfun, hzero, hadd, hneg⟩
  have hchain : ∀ C, (∃ S, C S) → IsChain C → (∀ S, C S → IsPart S) → IsPart (UnionSet C) := by
    intro C ⟨S₁, hS₁⟩ hC hCP
    refine ⟨?_, ⟨S₁, hS₁, (hCP S₁ hS₁).2.1⟩, ?_, ?_⟩
    · intro x q₁ q₂ ⟨T₁, hT₁, h1⟩ ⟨T₂, hT₂, h2⟩
      cases hC T₁ T₂ hT₁ hT₂ with
      | inl h12 => exact (hCP T₂ hT₂).1 x q₁ q₂ (h12 _ h1) h2
      | inr h21 => exact (hCP T₁ hT₁).1 x q₁ q₂ h1 (h21 _ h2)
    · intro x₁ q₁ x₂ q₂ ⟨T₁, hT₁, h1⟩ ⟨T₂, hT₂, h2⟩
      cases hC T₁ T₂ hT₁ hT₂ with
      | inl h12 => exact ⟨T₂, hT₂, (hCP T₂ hT₂).2.2.1 x₁ q₁ x₂ q₂ (h12 _ h1) h2⟩
      | inr h21 => exact ⟨T₁, hT₁, (hCP T₁ hT₁).2.2.1 x₁ q₁ x₂ q₂ h1 (h21 _ h2)⟩
    · intro x q ⟨T, hT, hxq⟩
      exact ⟨T, hT, (hCP T hT).2.2.2 x q hxq⟩
  obtain ⟨S, hS, hG₀S, hSmax⟩ := zorn_subset_nonempty IsPart G₀ hG₀ hchain
  have hS_zsmul : ∀ (k : Int) (x : M.carrier) (q : QModZ), S (x, q) → S (abZsmul M k x, QModZ.zsmul k q) := by
    have hnat : ∀ (n : Nat) (x : M.carrier) (q : QModZ), S (x, q) → S (abNsmul M n x, QModZ.nsmul n q) := by
      intro n x q hxq; induction n with
      | zero => exact hS.2.1
      | succ n ih => exact hS.2.2.1 _ _ _ _ ih hxq
    intro k x q hxq
    cases k with
    | ofNat n => exact hnat n x q hxq
    | negSucc n => exact hS.2.2.2 _ _ (hnat (n + 1) x q hxq)
  have hdom : ∀ y : M.carrier, ∃ q : QModZ, S (y, q) := by
    intro y
    -- Choose q₀ : QModZ for y: if some positive multiple n·y is in dom(S), take least such d and divide!
    have hq₀ : ∃ q₀ : QModZ, ∀ (k : Int) (q : QModZ), S (abZsmul M k y, q) → QModZ.zsmul k q₀ = q := by
      by_cases hex : ∃ n : Nat, 0 < n ∧ ∃ q : QModZ, S (abNsmul M n y, q)
      · obtain ⟨d, ⟨hd_pos, qd, hqd⟩, hd_min⟩ := nat_least (fun n => 0 < n ∧ ∃ q, S (abNsmul M n y, q)) hex
        obtain ⟨q₀, hq₀_eq⟩ := QModZ.divisible qd d hd_pos
        refine ⟨q₀, ?_⟩
        intro k q hkq
        -- Divide k by d: k = (k / d) * d + (k % d), with 0 ≤ k % d < d
        have hd_int_pos : (0 : Int) < (d : Int) := by omega
        let quot_k : Int := k / (d : Int)
        let rem_k : Int := k % (d : Int)
        have hrem_nn : 0 ≤ rem_k := Int.emod_nonneg k (Int.ne_of_gt hd_int_pos)
        have hrem_lt : rem_k < (d : Int) := Int.emod_lt_of_pos k hd_int_pos
        have hdiv_eq : k = (d : Int) * quot_k + rem_k := (Int.mul_ediv_add_emod k (d : Int)).symm
        have hrem_nat_eq : (rem_k.toNat : Int) = rem_k := Int.toNat_of_nonneg hrem_nn
        have hrem_lt_nat : rem_k.toNat < d := by omega
        have hrem_inS : S (abNsmul M rem_k.toNat y, QModZ.add q (QModZ.neg (QModZ.zsmul quot_k qd))) := by
          have h1 : abNsmul M rem_k.toNat y = M.add (abZsmul M k y) (M.neg (abZsmul M quot_k (abNsmul M d y))) := by
            have h2 : abZsmul M rem_k y = abNsmul M rem_k.toNat y := by
              rw [← hrem_nat_eq]; rfl
            rw [← h2]
            have h3 : rem_k = k + -(quot_k * (d : Int)) := by
              have h4 : (d : Int) * quot_k = quot_k * (d : Int) := Int.mul_comm _ _
              omega
            rw [h3, add_abZsmul, abZsmul_neg, abZsmul_mul]; rfl
          rw [h1]
          exact hS.2.2.1 _ _ _ _ hkq (hS.2.2.2 _ _ (hS_zsmul quot_k _ _ hqd))
        have hrem0 : rem_k.toNat = 0 := by
          by_cases h0 : rem_k.toNat = 0
          · exact h0
          · exfalso
            exact hd_min rem_k.toNat hrem_lt_nat ⟨Nat.pos_of_ne_zero h0, _, hrem_inS⟩
        have hrem_int0 : rem_k = 0 := by omega
        have hk_eq : k = quot_k * (d : Int) := by
          have h4 : (d : Int) * quot_k = quot_k * (d : Int) := Int.mul_comm _ _
          omega
        rw [hk_eq, qmodz_zsmul_mul]
        have hq0d : QModZ.zsmul (d : Int) q₀ = qd := hq₀_eq
        rw [hq0d]
        have hS1 : S (abZsmul M k y, QModZ.zsmul quot_k qd) := by
          rw [hk_eq, abZsmul_mul]; exact hS_zsmul quot_k _ _ hqd
        exact hS.1 _ _ _ hS1 hkq
      · refine ⟨QModZ.zero, ?_⟩
        intro k q hkq
        have hk0 : k = 0 := by
          cases k with
          | ofNat n =>
            cases n with
            | zero => rfl
            | succ n => exfalso; exact hex ⟨n + 1, Nat.succ_pos n, q, hkq⟩
          | negSucc n =>
            exfalso
            have hpos : S (abNsmul M (n + 1) y, QModZ.neg q) := by
              have h1 := hS.2.2.2 _ _ hkq
              have h2 : M.neg (abZsmul M (Int.negSucc n) y) = abNsmul M (n + 1) y := M.neg_neg _
              rw [h2] at h1; exact h1
            exact hex ⟨n + 1, Nat.succ_pos n, QModZ.neg q, hpos⟩
        subst hk0
        have h0 : QModZ.zsmul 0 QModZ.zero = QModZ.zero := rfl
        rw [h0]
        exact hS.1 _ _ _ hS.2.1 hkq
    obtain ⟨q₀, hq₀⟩ := hq₀
    let S' : M.carrier × QModZ → Prop := fun p =>
      ∃ (x : M.carrier) (qx : QModZ) (k : Int),
        S (x, qx) ∧ p = (M.add x (abZsmul M k y), QModZ.add qx (QModZ.zsmul k q₀))
    have hSS' : SubSet S S' := fun ⟨x, qx⟩ hx =>
      ⟨x, qx, 0, hx, by
        change (x, qx) = (M.add x M.zero, QModZ.add qx QModZ.zero)
        rw [M.add_zero, QModZ.add_zero]⟩
    have hS'P : IsPart S' := by
      refine ⟨?_, hSS' _ hS.2.1, ?_, ?_⟩
      · intro z q₁ q₂ ⟨x₁, qx₁, k₁, hx₁, h1⟩ ⟨x₂, qx₂, k₂, hx₂, h2⟩
        rcases Prod.mk.inj h1 with ⟨hz1, hq1⟩
        rcases Prod.mk.inj h2 with ⟨hz2, hq2⟩
        have hdiffM : abZsmul M (k₁ - k₂) y = M.sub x₂ x₁ := by
          have hsub_int : k₁ - k₂ = k₁ + -k₂ := rfl
          rw [hsub_int, add_abZsmul, abZsmul_neg]
          apply M.add_left_cancel (x := x₁)
          rw [← M.add_assoc, ← hz1, hz2]
          have hL : M.add (M.add x₂ (abZsmul M k₂ y)) (M.neg (abZsmul M k₂ y)) = x₂ := by
            rw [M.add_assoc, M.add_neg, M.add_zero]
          have hR : M.add x₁ (M.sub x₂ x₁) = x₂ := by
            unfold LModule.sub; rw [M.add_comm x₂ (M.neg x₁), ← M.add_assoc, M.add_neg, M.zero_add]
          rw [hL, hR]
        have hSsub : S (abZsmul M (k₁ - k₂) y, QModZ.add qx₂ (QModZ.neg qx₁)) := by
          rw [hdiffM]
          exact hS.2.2.1 _ _ _ _ hx₂ (hS.2.2.2 _ _ hx₁)
        have hqeq := hq₀ (k₁ - k₂) _ hSsub
        rw [hq1, hq2]
        apply QModZ.add_left_cancel (x := QModZ.neg qx₁)
        rw [← QModZ.add_assoc, QModZ.add_comm (QModZ.neg qx₁) qx₁, QModZ.add_neg, QModZ.zero_add]
        apply QModZ.add_left_cancel (x := QModZ.neg (QModZ.zsmul k₂ q₀))
        rw [QModZ.add_comm (QModZ.neg (QModZ.zsmul k₂ q₀)) (QModZ.zsmul k₁ q₀)]
        have hLHS : QModZ.add (QModZ.zsmul k₁ q₀) (QModZ.neg (QModZ.zsmul k₂ q₀)) =
            QModZ.zsmul (k₁ - k₂) q₀ := by
          have hsub_int : k₁ - k₂ = k₁ + -k₂ := rfl
          rw [hsub_int, QModZ.add_zsmul, QModZ.zsmul_neg]
        rw [hLHS, hqeq]
        rw [QModZ.add_comm (QModZ.neg (QModZ.zsmul k₂ q₀)), QModZ.add_assoc (QModZ.neg qx₁),
            QModZ.add_assoc qx₂, QModZ.add_neg, QModZ.add_zero, QModZ.add_comm]
      · intro z₁ q₁ z₂ q₂ ⟨x₁, qx₁, k₁, hx₁, h1⟩ ⟨x₂, qx₂, k₂, hx₂, h2⟩
        rcases Prod.mk.inj h1 with ⟨hz1, hq1⟩
        rcases Prod.mk.inj h2 with ⟨hz2, hq2⟩
        refine ⟨M.add x₁ x₂, QModZ.add qx₁ qx₂, k₁ + k₂, hS.2.2.1 _ _ _ _ hx₁ hx₂, ?_⟩
        rw [hz1, hz2, hq1, hq2, add_abZsmul, QModZ.add_zsmul]
        congr 1
        · rw [M.add_assoc, ← M.add_assoc (abZsmul M k₁ y), M.add_comm (abZsmul M k₁ y) x₂,
              M.add_assoc x₂, ← M.add_assoc]
        · rw [QModZ.add_assoc, ← QModZ.add_assoc (QModZ.zsmul k₁ q₀),
              QModZ.add_comm (QModZ.zsmul k₁ q₀) qx₂, QModZ.add_assoc qx₂, ← QModZ.add_assoc]
      · intro z q ⟨x, qx, k, hx, h⟩
        rcases Prod.mk.inj h with ⟨hz, hq⟩
        refine ⟨M.neg x, QModZ.neg qx, -k, hS.2.2.2 _ _ hx, ?_⟩
        rw [hz, hq, M.neg_add_rev, QModZ.neg_add_rev, abZsmul_neg, QModZ.zsmul_neg]
    have hEq := hSmax S' hS'P hSS'
    refine ⟨q₀, ?_⟩
    rw [hEq]
    refine ⟨M.zero, QModZ.zero, 1, hS.2.1, ?_⟩
    change (y, q₀) = (M.add M.zero (M.add M.zero y), QModZ.add QModZ.zero (QModZ.add QModZ.zero q₀))
    rw [M.zero_add, M.zero_add, QModZ.zero_add, QModZ.zero_add]
  refine ⟨{
    toFun := fun x => Classical.choose (hdom x)
    map_add := fun x₁ x₂ => by
      have h1 := Classical.choose_spec (hdom x₁)
      have h2 := Classical.choose_spec (hdom x₂)
      have h12 := Classical.choose_spec (hdom (M.add x₁ x₂))
      exact hS.1 _ _ _ h12 (hS.2.2.1 _ _ _ _ h1 h2)
  }, ?_⟩
  intro x q hxq
  exact hS.1 _ _ _ (Classical.choose_spec (hdom x)) (hG₀S _ hxq)

/-- Character separation: every nonzero element of `M` is detected by some `φ : AbHom M`. -/
theorem exists_char_ne_zero {R : Ring.{u}} (M : LModule R) (x : M.carrier) (hx : x ≠ M.zero) :
    ∃ φ : AbHom M, φ.toFun x ≠ QModZ.zero := by
  by_cases htor : ∃ n : Nat, 0 < n ∧ abNsmul M n x = M.zero
  · obtain ⟨d, ⟨hd_pos, hdx⟩, hd_min⟩ := nat_least (fun n => 0 < n ∧ abNsmul M n x = M.zero) htor
    have hd2 : 2 ≤ d := by
      by_cases h1 : d = 1
      · subst h1; exfalso; apply hx
        have : abNsmul M 1 x = x := M.zero_add x
        rw [← this]; exact hdx
      · omega
    let q₀ : QModZ := QModZ.mk 1 (d - 1)
    have hq₀_ne : q₀ ≠ QModZ.zero := QModZ.mk_one_ne_zero (d - 1) (by omega)
    have hq₀_ord : QModZ.nsmul d q₀ = QModZ.zero := by
      rw [QModZ.nsmul_mk]
      apply Quot.sound; refine ⟨1, ?_⟩
      dsimp only
      have hden : ((d - 1 : Nat) : Int) + 1 = (d : Int) := by omega
      rw [hden]; simp [Int.mul_one, Int.zero_mul, Int.one_mul]
    let G₀ : M.carrier × QModZ → Prop := fun p => ∃ k : Int, p = (abZsmul M k x, QModZ.zsmul k q₀)
    have hfun : ∀ z q₁ q₂, G₀ (z, q₁) → G₀ (z, q₂) → q₁ = q₂ := by
      intro z q₁ q₂ ⟨k₁, h1⟩ ⟨k₂, h2⟩
      rcases Prod.mk.inj h1 with ⟨hz1, hq1⟩
      rcases Prod.mk.inj h2 with ⟨hz2, hq2⟩
      have hdiff0 : abZsmul M (k₁ - k₂) x = M.zero := by
        have hsub : k₁ - k₂ = k₁ + -k₂ := rfl
        rw [hsub, add_abZsmul, abZsmul_neg, ← hz1, ← hz2, M.add_neg]
      have hd_int_pos : (0 : Int) < (d : Int) := by omega
      let qk := (k₁ - k₂) / (d : Int)
      let rk := (k₁ - k₂) % (d : Int)
      have hrk_nn : 0 ≤ rk := Int.emod_nonneg _ (Int.ne_of_gt hd_int_pos)
      have hrk_lt : rk < (d : Int) := Int.emod_lt_of_pos _ hd_int_pos
      have hdiv : k₁ - k₂ = (d : Int) * qk + rk := (Int.mul_ediv_add_emod _ _).symm
      have hrk_zero : abNsmul M rk.toNat x = M.zero := by
        have h1 : abZsmul M rk x = abNsmul M rk.toNat x := by
          have : (rk.toNat : Int) = rk := Int.toNat_of_nonneg hrk_nn
          rw [← this]; rfl
        rw [← h1]
        have h2 : rk = (k₁ - k₂) + -(qk * (d : Int)) := by
          have : (d : Int) * qk = qk * (d : Int) := Int.mul_comm _ _
          omega
        rw [h2, add_abZsmul, abZsmul_neg, abZsmul_mul, hdiff0, M.zero_add]
        have hdx' : abZsmul M (d : Int) x = M.zero := hdx
        rw [hdx']
        have hzm : ∀ k : Int, abZsmul M k M.zero = M.zero := by
          have hnm : ∀ n : Nat, abNsmul M n M.zero = M.zero := by
            intro n; induction n with | zero => rfl | succ n ih => simp [abNsmul, ih, M.add_zero]
          intro k; cases k with | ofNat n => exact hnm n | negSucc n => simp [abZsmul, hnm, M.neg_zero]
        rw [hzm, M.neg_zero]
      have hrk_nat0 : rk.toNat = 0 := by
        by_cases h0 : rk.toNat = 0
        · exact h0
        · exfalso; exact hd_min rk.toNat (by omega) ⟨Nat.pos_of_ne_zero h0, hrk_zero⟩
      have hkd : k₁ - k₂ = qk * (d : Int) := by
        have : (d : Int) * qk = qk * (d : Int) := Int.mul_comm _ _
        omega
      rw [hq1, hq2]
      have hqdiff : QModZ.add (QModZ.zsmul k₁ q₀) (QModZ.neg (QModZ.zsmul k₂ q₀)) = QModZ.zero := by
        have hsub : k₁ - k₂ = k₁ + -k₂ := rfl
        rw [← QModZ.zsmul_neg, ← QModZ.add_zsmul, ← hsub, hkd, qmodz_zsmul_mul]
        have hq0d : QModZ.zsmul (d : Int) q₀ = QModZ.zero := hq₀_ord
        rw [hq0d]
        have hzq : ∀ k : Int, QModZ.zsmul k QModZ.zero = QModZ.zero := by
          have hnq : ∀ n : Nat, QModZ.nsmul n QModZ.zero = QModZ.zero := by
            intro n; induction n with | zero => rfl | succ n ih => simp [QModZ.nsmul, ih, QModZ.add_zero]
          intro k; cases k with | ofNat n => exact hnq n | negSucc n => simp [QModZ.zsmul, hnq, QModZ.neg_zero]
        exact hzq qk
      apply QModZ.add_left_cancel (x := QModZ.neg (QModZ.zsmul k₂ q₀))
      rw [QModZ.add_comm (QModZ.neg _), hqdiff, QModZ.add_comm, QModZ.add_neg]
    obtain ⟨φ, hφ⟩ := ab_extend_qmodz M G₀ hfun
      ⟨0, rfl⟩
      (fun _ _ _ _ ⟨k₁, h1⟩ ⟨k₂, h2⟩ => by
        rcases Prod.mk.inj h1 with ⟨hx1, hq1⟩; rcases Prod.mk.inj h2 with ⟨hx2, hq2⟩
        exact ⟨k₁ + k₂, by rw [hx1, hx2, hq1, hq2, add_abZsmul, QModZ.add_zsmul]⟩)
      (fun _ _ ⟨k, h⟩ => by
        rcases Prod.mk.inj h with ⟨hx1, hq1⟩
        exact ⟨-k, by rw [hx1, hq1, abZsmul_neg, QModZ.zsmul_neg]⟩)
    refine ⟨φ, ?_⟩
    have h1 : G₀ (x, q₀) := ⟨1, by
      change (x, q₀) = (M.add M.zero x, QModZ.add QModZ.zero q₀)
      rw [M.zero_add, QModZ.zero_add]⟩
    rw [hφ x q₀ h1]; exact hq₀_ne
  · -- Infinite order case: map k·x ↦ k/2 mod ℤ
    let q₀ : QModZ := QModZ.mk 1 1
    have hq₀_ne : q₀ ≠ QModZ.zero := QModZ.mk_one_ne_zero 1 (Nat.le_refl 1)
    let G₀ : M.carrier × QModZ → Prop := fun p => ∃ k : Int, p = (abZsmul M k x, QModZ.zsmul k q₀)
    have hfun : ∀ z q₁ q₂, G₀ (z, q₁) → G₀ (z, q₂) → q₁ = q₂ := by
      intro z q₁ q₂ ⟨k₁, h1⟩ ⟨k₂, h2⟩
      rcases Prod.mk.inj h1 with ⟨hz1, hq1⟩; rcases Prod.mk.inj h2 with ⟨hz2, hq2⟩
      have hdiff0 : abZsmul M (k₁ - k₂) x = M.zero := by
        have hsub : k₁ - k₂ = k₁ + -k₂ := rfl
        rw [hsub, add_abZsmul, abZsmul_neg, ← hz1, ← hz2, M.add_neg]
      have hk_eq : k₁ = k₂ := by
        have hk0 : k₁ - k₂ = 0 := by
          cases hd : k₁ - k₂ with
          | ofNat n =>
            cases n with
            | zero => rfl
            | succ n => exfalso; rw [hd] at hdiff0; exact htor ⟨n + 1, Nat.succ_pos n, hdiff0⟩
          | negSucc n =>
            exfalso; rw [hd] at hdiff0
            have hneg0 : abNsmul M (n + 1) x = M.zero := by
              have hneg1 : M.neg (M.neg (abNsmul M (n + 1) x)) = M.neg M.zero := congrArg M.neg hdiff0
              rw [M.neg_neg, M.neg_zero] at hneg1; exact hneg1
            exact htor ⟨n + 1, Nat.succ_pos n, hneg0⟩
        omega
      rw [hq1, hq2, hk_eq]
    obtain ⟨φ, hφ⟩ := ab_extend_qmodz M G₀ hfun
      ⟨0, rfl⟩
      (fun _ _ _ _ ⟨k₁, h1⟩ ⟨k₂, h2⟩ => by
        rcases Prod.mk.inj h1 with ⟨hx1, hq1⟩; rcases Prod.mk.inj h2 with ⟨hx2, hq2⟩
        exact ⟨k₁ + k₂, by rw [hx1, hx2, hq1, hq2, add_abZsmul, QModZ.add_zsmul]⟩)
      (fun _ _ ⟨k, h⟩ => by
        rcases Prod.mk.inj h with ⟨hx1, hq1⟩
        exact ⟨-k, by rw [hx1, hq1, abZsmul_neg, QModZ.zsmul_neg]⟩)
    refine ⟨φ, ?_⟩
    have h1 : G₀ (x, q₀) := ⟨1, by
      change (x, q₀) = (M.add M.zero x, QModZ.add QModZ.zero q₀)
      rw [M.zero_add, QModZ.zero_add]⟩
    rw [hφ x q₀ h1]; exact hq₀_ne

/-! ### Coinduced Injective Module `CoInd R M = Hom_ℤ(R, (AbHom M → ℚ/ℤ))` -/

def CoInd (R : Ring.{u}) (M : LModule R) : LModule R where
  carrier := { f : R.carrier → AbHom M → QModZ //
    ∀ r₁ r₂ χ, f (R.add r₁ r₂) χ = QModZ.add (f r₁ χ) (f r₂ χ) }
  zero := ⟨fun _ _ => QModZ.zero, fun _ _ _ => (QModZ.add_zero QModZ.zero).symm⟩
  add := fun f g => ⟨fun r χ => QModZ.add (f.1 r χ) (g.1 r χ), fun r₁ r₂ χ => by
    dsimp only
    rw [f.2 r₁ r₂ χ, g.2 r₁ r₂ χ, QModZ.add_assoc, ← QModZ.add_assoc (f.1 r₂ χ),
        QModZ.add_comm (f.1 r₂ χ) (g.1 r₁ χ), QModZ.add_assoc (g.1 r₁ χ), ← QModZ.add_assoc]⟩
  neg := fun f => ⟨fun r χ => QModZ.neg (f.1 r χ), fun r₁ r₂ χ => by
    dsimp only; rw [f.2 r₁ r₂ χ, QModZ.neg_add_rev]⟩
  smul := fun r f => ⟨fun s χ => f.1 (R.mul s r) χ, fun s₁ s₂ χ => by
    dsimp only; rw [R.right_distrib, f.2]⟩
  add_assoc := fun f g h => Subtype.ext (funext (fun r => funext (fun χ => QModZ.add_assoc _ _ _)))
  zero_add := fun f => Subtype.ext (funext (fun r => funext (fun χ => QModZ.zero_add _)))
  add_zero := fun f => Subtype.ext (funext (fun r => funext (fun χ => QModZ.add_zero _)))
  add_neg := fun f => Subtype.ext (funext (fun r => funext (fun χ => QModZ.add_neg _)))
  add_comm := fun f g => Subtype.ext (funext (fun r => funext (fun χ => QModZ.add_comm _ _)))
  smul_add := fun _ _ _ => Subtype.ext rfl
  add_smul := fun r₁ r₂ f => Subtype.ext (funext (fun s => funext (fun χ => by
    change f.1 (R.mul s (R.add r₁ r₂)) χ = QModZ.add (f.1 (R.mul s r₁) χ) (f.1 (R.mul s r₂) χ)
    rw [R.left_distrib, f.2])))
  mul_smul := fun r₁ r₂ f => Subtype.ext (funext (fun s => funext (fun χ => by
    change f.1 (R.mul s (R.mul r₁ r₂)) χ = f.1 (R.mul (R.mul s r₁) r₂) χ
    rw [R.mul_assoc])))
  one_smul := fun f => Subtype.ext (funext (fun s => funext (fun χ => by
    change f.1 (R.mul s R.one) χ = f.1 s χ; rw [R.mul_one])))

def coIndEmb {R : Ring.{u}} (M : LModule R) : LinMap M (CoInd R M) where
  toFun := fun m => ⟨fun r χ => χ.toFun (M.smul r m), fun r₁ r₂ χ => by
    dsimp only; rw [M.add_smul, χ.map_add]⟩
  map_add := fun m₁ m₂ => Subtype.ext (funext (fun r => funext (fun χ => by
    change χ.toFun (M.smul r (M.add m₁ m₂)) = QModZ.add (χ.toFun (M.smul r m₁)) (χ.toFun (M.smul r m₂))
    rw [M.smul_add, χ.map_add])))
  map_smul := fun r m => Subtype.ext (funext (fun s => funext (fun χ => by
    change χ.toFun (M.smul s (M.smul r m)) = χ.toFun (M.smul (R.mul s r) m)
    rw [M.mul_smul])))

theorem coIndEmb_inj {R : Ring.{u}} (M : LModule R) :
    ∀ m₁ m₂, (coIndEmb M).toFun m₁ = (coIndEmb M).toFun m₂ → m₁ = m₂ := by
  intro m₁ m₂ h
  apply Classical.byContradiction
  intro hne
  have hsub_ne : M.sub m₁ m₂ ≠ M.zero := fun h0 => hne (M.sub_eq_zero.mp h0)
  obtain ⟨χ, hχ⟩ := exists_char_ne_zero M (M.sub m₁ m₂) hsub_ne
  apply hχ
  have h1 : (coIndEmb M).toFun m₁ = (coIndEmb M).toFun m₂ := h
  have hev : χ.toFun (M.smul R.one m₁) = χ.toFun (M.smul R.one m₂) :=
    congrFun (congrFun (congrArg Subtype.val h1) R.one) χ
  rw [M.one_smul, M.one_smul] at hev
  unfold LModule.sub; rw [χ.map_add, χ.map_neg, hev, QModZ.add_neg]

theorem coInd_isInjective {R : Ring.{u}} (M : LModule R) : IsInjective (CoInd R M) := by
  apply baer_implies_isInjective
  intro I g
  have hex : ∀ χ : AbHom M, ∃ φ : AbHom R.selfLModule,
      ∀ x : I.toLModule.carrier, φ.toFun x.1 = (g.toFun x).1 R.one χ := by
    intro χ
    let G₀ : R.carrier × QModZ → Prop := fun p =>
      ∃ x : I.toLModule.carrier, p = (x.1, (g.toFun x).1 R.one χ)
    obtain ⟨φ, hφ⟩ := ab_extend_qmodz R.selfLModule G₀
      (fun _ _ _ ⟨x₁, h1⟩ ⟨x₂, h2⟩ => by
        rcases Prod.mk.inj h1 with ⟨hx1, hq1⟩; rcases Prod.mk.inj h2 with ⟨hx2, hq2⟩
        have hx : x₁ = x₂ := Subtype.ext (hx1.symm.trans hx2)
        rw [hq1, hq2, hx])
      ⟨I.toLModule.zero, by rw [g.map_zero]; rfl⟩
      (fun _ _ _ _ ⟨x₁, h1⟩ ⟨x₂, h2⟩ => by
        rcases Prod.mk.inj h1 with ⟨hx1, hq1⟩; rcases Prod.mk.inj h2 with ⟨hx2, hq2⟩
        refine ⟨I.toLModule.add x₁ x₂, ?_⟩
        rw [g.map_add, hx1, hx2, hq1, hq2]; rfl)
      (fun _ _ ⟨x, h⟩ => by
        rcases Prod.mk.inj h with ⟨hx1, hq1⟩
        refine ⟨I.toLModule.neg x, ?_⟩
        rw [g.map_neg, hx1, hq1]; rfl)
    exact ⟨φ, fun x => hφ x.1 _ ⟨x, rfl⟩⟩
  let e : (CoInd R M).carrier :=
    ⟨fun r χ => (Classical.choose (hex χ)).toFun r,
     fun r₁ r₂ χ => (Classical.choose (hex χ)).map_add r₁ r₂⟩
  refine ⟨e, ?_⟩
  intro x
  apply Subtype.ext; funext s; funext χ
  change (g.toFun x).1 s χ = (Classical.choose (hex χ)).toFun (R.mul s x.1)
  have hspec := Classical.choose_spec (hex χ) (I.toLModule.smul s x)
  change (Classical.choose (hex χ)).toFun (R.mul s x.1) = (g.toFun (I.toLModule.smul s x)).1 R.one χ at hspec
  rw [hspec, g.map_smul]
  change (g.toFun x).1 s χ = (g.toFun x).1 (R.mul R.one s) χ
  rw [R.one_mul]

/-! ### Essential Submodules and Existence of Injective Hulls -/

/-- `N` is an essential submodule of `M` if every nonzero submodule of `M` meets `N` nontrivially. -/
def IsEssentialSub {R : Ring.{u}} {M : LModule R} (N : Submodule M) : Prop :=
  ∀ x : M.carrier, x ≠ M.zero → ∃ r : R.carrier, M.smul r x ≠ M.zero ∧ N.mem (M.smul r x)

/-- An injective hull of `M` is an injective module `E` with an essential embedding `M ↪ E`. -/
structure InjectiveHull {R : Ring.{u}} (M : LModule R) where
  mod : LModule R
  emb : LinMap M mod
  emb_inj : ∀ x y, emb.toFun x = emb.toFun y → x = y
  isInj : IsInjective mod
  isEss : ∀ y : mod.carrier, y ≠ mod.zero →
    ∃ (r : R.carrier) (x : M.carrier), mod.smul r y = emb.toFun x ∧ x ≠ M.zero

/-- Every left `R`-module has an injective hull (in the same universe `u`). -/
theorem exists_injective_hull {R : Ring.{u}} (M : LModule R) : Nonempty (InjectiveHull M) := by
  let Q := CoInd R M
  let ι := coIndEmb M
  have hι_inj := coIndEmb_inj M
  have hQ_inj := coInd_isInjective M
  let imgM : Q.carrier → Prop := fun q => ∃ m : M.carrier, q = ι.toFun m
  -- Submodules E ≤ Q containing imgM in which imgM is essential
  let IsEssExt (S : Q.carrier → Prop) : Prop :=
    S Q.zero ∧
    (∀ x y, S x → S y → S (Q.add x y)) ∧
    (∀ x, S x → S (Q.neg x)) ∧
    (∀ r x, S x → S (Q.smul r x)) ∧
    (∀ m, S (ι.toFun m)) ∧
    (∀ y, S y → y ≠ Q.zero → ∃ (r : R.carrier) (m : M.carrier), Q.smul r y = ι.toFun m ∧ m ≠ M.zero)
  have himgM : IsEssExt imgM := by
    refine ⟨⟨M.zero, ι.map_zero.symm⟩,
      fun _ _ ⟨m₁, h1⟩ ⟨m₂, h2⟩ => ⟨M.add m₁ m₂, by rw [h1, h2, ι.map_add]⟩,
      fun _ ⟨m, h⟩ => ⟨M.neg m, by rw [h, ι.map_neg]⟩,
      fun r _ ⟨m, h⟩ => ⟨M.smul r m, by rw [h, ι.map_smul]⟩,
      fun m => ⟨m, rfl⟩,
      fun y ⟨m, hm⟩ hy => ⟨R.one, m, by rw [Q.one_smul, hm], fun hm0 => hy (by rw [hm, hm0, ι.map_zero])⟩⟩
  have hchainE : ∀ C, (∃ S, C S) → IsChain C → (∀ S, C S → IsEssExt S) → IsEssExt (UnionSet C) := by
    intro C ⟨S₁, hS₁⟩ hC hCP
    refine ⟨⟨S₁, hS₁, (hCP S₁ hS₁).1⟩, ?_, ?_, ?_, fun m => ⟨S₁, hS₁, (hCP S₁ hS₁).2.2.2.2.1 m⟩, ?_⟩
    · intro x y ⟨T₁, hT₁, hx⟩ ⟨T₂, hT₂, hy⟩
      cases hC T₁ T₂ hT₁ hT₂ with
      | inl h12 => exact ⟨T₂, hT₂, (hCP T₂ hT₂).2.1 x y (h12 x hx) hy⟩
      | inr h21 => exact ⟨T₁, hT₁, (hCP T₁ hT₁).2.1 x y hx (h21 y hy)⟩
    · intro x ⟨T, hT, hx⟩; exact ⟨T, hT, (hCP T hT).2.2.1 x hx⟩
    · intro r x ⟨T, hT, hx⟩; exact ⟨T, hT, (hCP T hT).2.2.2.1 r x hx⟩
    · intro y ⟨T, hT, hy⟩ hne; exact (hCP T hT).2.2.2.2.2 y hy hne
  obtain ⟨Eset, hEset, _, hEmax⟩ := zorn_subset_nonempty IsEssExt imgM himgM hchainE
  let Esub : Submodule Q := {
    mem := Eset
    zero_mem := hEset.1
    add_mem := fun hx hy => hEset.2.1 _ _ hx hy
    neg_mem := fun hx => hEset.2.2.1 _ hx
    smul_mem := fun r _ hx => hEset.2.2.2.1 r _ hx
  }
  -- Choose a maximal complement C ≤ Q with E ∩ C = 0
  let IsComp (Cset : Q.carrier → Prop) : Prop :=
    Cset Q.zero ∧
    (∀ x y, Cset x → Cset y → Cset (Q.add x y)) ∧
    (∀ x, Cset x → Cset (Q.neg x)) ∧
    (∀ r x, Cset x → Cset (Q.smul r x)) ∧
    (∀ x, Eset x → Cset x → x = Q.zero)
  let Zset : Q.carrier → Prop := fun x => x = Q.zero
  have hZset : IsComp Zset :=
    ⟨rfl, fun _ _ hx hy => by rw [hx, hy, Q.add_zero],
     fun _ hx => by rw [hx, Q.neg_zero],
     fun r _ hx => by rw [hx, Q.smul_zero],
     fun _ _ hx => hx⟩
  have hchainC : ∀ C, (∃ S, C S) → IsChain C → (∀ S, C S → IsComp S) → IsComp (UnionSet C) := by
    intro C ⟨S₁, hS₁⟩ hC hCP
    refine ⟨⟨S₁, hS₁, (hCP S₁ hS₁).1⟩, ?_, ?_, ?_, ?_⟩
    · intro x y ⟨T₁, hT₁, hx⟩ ⟨T₂, hT₂, hy⟩
      cases hC T₁ T₂ hT₁ hT₂ with
      | inl h12 => exact ⟨T₂, hT₂, (hCP T₂ hT₂).2.1 x y (h12 x hx) hy⟩
      | inr h21 => exact ⟨T₁, hT₁, (hCP T₁ hT₁).2.1 x y hx (h21 y hy)⟩
    · intro x ⟨T, hT, hx⟩; exact ⟨T, hT, (hCP T hT).2.2.1 x hx⟩
    · intro r x ⟨T, hT, hx⟩; exact ⟨T, hT, (hCP T hT).2.2.2.1 r x hx⟩
    · intro x hxE ⟨T, hT, hxT⟩; exact (hCP T hT).2.2.2.2 x hxE hxT
  obtain ⟨Cset, hCset, _, hCmax⟩ := zorn_subset_nonempty IsComp Zset hZset hchainC
  let Csub : Submodule Q := {
    mem := Cset
    zero_mem := hCset.1
    add_mem := fun hx hy => hCset.2.1 _ _ hx hy
    neg_mem := fun hx => hCset.2.2.1 _ hx
    smul_mem := fun r _ hx => hCset.2.2.2.1 r _ hx
  }
  -- Projection j : Esub → Q / Csub is injective and essential
  let QmodC := QuotientModule.toLModule Csub
  let j : LinMap Esub.toLModule QmodC := LinMap.comp (QuotientModule.proj Csub) Esub.incl
  have hj_inj : ∀ e₁ e₂, j.toFun e₁ = j.toFun e₂ → e₁ = e₂ := by
    intro e₁ e₂ h
    have hmemC : Cset (Q.sub e₁.1 e₂.1) := QuotientModule.exact Csub h
    have hmemE : Eset (Q.sub e₁.1 e₂.1) := Esub.sub_mem e₁.2 e₂.2
    exact Subtype.ext (Q.sub_eq_zero.mp (hCset.2.2.2.2 _ hmemE hmemC))
  have hj_ess : ∀ q : QmodC.carrier, q ≠ QmodC.zero →
      ∃ (r : R.carrier) (e : Esub.toLModule.carrier), QmodC.smul r q = j.toFun e ∧ e ≠ Esub.toLModule.zero := by
    intro q hq
    induction q using Quot.ind with | _ x =>
    have hx_notC : ¬ Cset x := fun hxC => hq (QuotientModule.sound Csub (by
      unfold LModule.sub; rw [Q.neg_zero, Q.add_zero]; exact hxC))
    -- By maximality of C, C + Rx meets E nontrivially!
    let C' : Q.carrier → Prop := fun z => ∃ c r, Cset c ∧ z = Q.add c (Q.smul r x)
    have hCC' : SubSet Cset C' := fun c hc => ⟨c, R.zero, hc, by rw [Q.zero_smul, Q.add_zero]⟩
    have hneCC' : Cset ≠ C' := fun hEq => hx_notC (by
      rw [hEq]; exact ⟨Q.zero, R.one, hCset.1, by rw [Q.zero_add, Q.one_smul]⟩)
    have hnotComp : ¬ IsComp C' := fun hComp => hneCC' (hCmax C' hComp hCC')
    have hC'_sub : C' Q.zero ∧ (∀ u v, C' u → C' v → C' (Q.add u v)) ∧
        (∀ u, C' u → C' (Q.neg u)) ∧ (∀ s u, C' u → C' (Q.smul s u)) := by
      refine ⟨hCC' _ hCset.1, ?_, ?_, ?_⟩
      · intro u v ⟨c₁, r₁, hc₁, hu⟩ ⟨c₂, r₂, hc₂, hv⟩
        refine ⟨Q.add c₁ c₂, R.add r₁ r₂, hCset.2.1 _ _ hc₁ hc₂, ?_⟩
        rw [hu, hv, Q.add_smul, Q.add_assoc, ← Q.add_assoc (Q.smul r₁ x),
            Q.add_comm (Q.smul r₁ x) c₂, Q.add_assoc c₂, ← Q.add_assoc]
      · intro u ⟨c, r, hc, hu⟩
        exact ⟨Q.neg c, R.neg r, hCset.2.2.1 _ hc, by rw [hu, Q.neg_add_rev, Q.neg_smul]⟩
      · intro s u ⟨c, r, hc, hu⟩
        exact ⟨Q.smul s c, R.mul s r, hCset.2.2.2.1 s _ hc, by rw [hu, Q.smul_add, Q.mul_smul]⟩
    have hex : ∃ z, Eset z ∧ C' z ∧ z ≠ Q.zero := by
      apply Classical.byContradiction; intro hno
      apply hnotComp
      refine ⟨hC'_sub.1, hC'_sub.2.1, hC'_sub.2.2.1, hC'_sub.2.2.2, fun z hzE hzC' => ?_⟩
      exact Classical.byContradiction (fun hne => hno ⟨z, hzE, hzC', hne⟩)
    obtain ⟨z, hzE, ⟨c, r, hc, hz⟩, hzne⟩ := hex
    refine ⟨r, ⟨z, hzE⟩, ?_, fun h0 => hzne (congrArg Subtype.val h0)⟩
    apply QuotientModule.sound
    have hdiff : Q.sub (Q.smul r x) z = Q.neg c := by
      rw [hz]; unfold LModule.sub; rw [Q.neg_add_rev, Q.add_comm (Q.neg c), ← Q.add_assoc, Q.add_neg, Q.zero_add]
    change Cset (Q.sub (Q.smul r x) z)
    rw [hdiff]; exact hCset.2.2.1 _ hc
  -- Extend Esub.incl along j : Esub → QmodC to π : QmodC → Q using injectivity of Q!
  obtain ⟨π, hπ⟩ := hQ_inj Esub.toLModule QmodC j hj_inj Esub.incl
  have hπ_inj : ∀ q₁ q₂, π.toFun q₁ = π.toFun q₂ → q₁ = q₂ := by
    intro q₁ q₂ h
    apply Classical.byContradiction; intro hne
    have hsub_ne : QmodC.sub q₁ q₂ ≠ QmodC.zero := fun h0 => hne (QmodC.sub_eq_zero.mp h0)
    obtain ⟨r, e, hre, hene⟩ := hj_ess (QmodC.sub q₁ q₂) hsub_ne
    have h0 : π.toFun (QmodC.smul r (QmodC.sub q₁ q₂)) = Q.zero := by
      rw [π.map_smul, π.map_sub, h]
      unfold LModule.sub; rw [Q.add_neg, Q.smul_zero]
    rw [hre, hπ e] at h0
    exact hene (Subtype.ext h0)
  let imπ : Q.carrier → Prop := fun y => ∃ q : QmodC.carrier, y = π.toFun q
  have hE_sub_imπ : SubSet Eset imπ := fun y hy => ⟨j.toFun ⟨y, hy⟩, (hπ ⟨y, hy⟩).symm⟩
  have himπ_ess : IsEssExt imπ := by
    refine ⟨⟨QmodC.zero, π.map_zero.symm⟩,
      fun _ _ ⟨q₁, h1⟩ ⟨q₂, h2⟩ => ⟨QmodC.add q₁ q₂, by rw [h1, h2, π.map_add]⟩,
      fun _ ⟨q, h⟩ => ⟨QmodC.neg q, by rw [h, π.map_neg]⟩,
      fun r _ ⟨q, h⟩ => ⟨QmodC.smul r q, by rw [h, π.map_smul]⟩,
      fun m => hE_sub_imπ _ (hEset.2.2.2.2.1 m), ?_⟩
    intro y ⟨q, hq⟩ hyne
    have hqne : q ≠ QmodC.zero := fun h0 => hyne (by rw [hq, h0, π.map_zero])
    obtain ⟨r₁, e, hr1, hene⟩ := hj_ess q hqne
    have he1_ne : e.1 ≠ Q.zero := fun h0 => hene (Subtype.ext h0)
    obtain ⟨r₂, m, hr2, hmne⟩ := hEset.2.2.2.2.2 e.1 e.2 he1_ne
    refine ⟨R.mul r₂ r₁, m, ?_, hmne⟩
    rw [Q.mul_smul, hq, ← π.map_smul, hr1, hπ e]; exact hr2
  have himπ_eq : Eset = imπ := hEmax imπ himπ_ess hE_sub_imπ
  have hE_inj : IsInjective Esub.toLModule := by
    intro A B f hf g
    obtain ⟨hQ, hhQ⟩ := hQ_inj A B f hf (LinMap.comp Esub.incl g)
    let ret : LinMap Q Esub.toLModule := {
      toFun := fun q => ⟨π.toFun (QuotientModule.mk Csub q), by
        change Eset (π.toFun (QuotientModule.mk Csub q)); rw [himπ_eq]; exact ⟨_, rfl⟩⟩
      map_add := fun x y => Subtype.ext (π.map_add (QuotientModule.mk Csub x) (QuotientModule.mk Csub y))
      map_smul := fun r x => Subtype.ext (π.map_smul r (QuotientModule.mk Csub x))
    }
    refine ⟨LinMap.comp ret hQ, ?_⟩
    intro a
    apply Subtype.ext
    change π.toFun (QuotientModule.mk Csub (hQ.toFun (f.toFun a))) = (g.toFun a).1
    rw [hhQ a]
    exact hπ (g.toFun a)
  exact ⟨{
    mod := Esub.toLModule
    emb := {
      toFun := fun m => ⟨ι.toFun m, hEset.2.2.2.2.1 m⟩
      map_add := fun m₁ m₂ => Subtype.ext (ι.map_add m₁ m₂)
      map_smul := fun r m => Subtype.ext (ι.map_smul r m)
    }
    emb_inj := fun m₁ m₂ h => hι_inj m₁ m₂ (congrArg Subtype.val h)
    isInj := hE_inj
    isEss := fun y hy => by
      have hy1 : y.1 ≠ Q.zero := fun h0 => hy (Subtype.ext h0)
      obtain ⟨r, m, hrm, hmne⟩ := hEset.2.2.2.2.2 y.1 y.2 hy1
      exact ⟨r, m, Subtype.ext hrm, hmne⟩
  }⟩

/-- Noncomputable choice of an injective hull `E(M)` of any left `R`-module `M`. -/
noncomputable def injHull {R : Ring.{u}} (M : LModule R) : InjectiveHull M :=
  Classical.choice (exists_injective_hull M)

end InjectiveHulls

/-! ## Section 6: Theorem 1 — Characterization of Lambek `τ_L`-Prüfer Rings -/

/-- Flatness is preserved under left `R`-module isomorphisms. -/
theorem isFlat_of_iso {R : Ring.{u}} {M N : LModule R} (f : LinMap M N)
    (hinj : ∀ x y, f.toFun x = f.toFun y → x = y)
    (hsurj : ∀ y, ∃ x, f.toFun x = y) (hN : IsFlat N) : IsFlat M := by
  intro n r m hsum
  have hsumN : finSum N (fun i => N.smul (r i) (f.toFun (m i))) = N.zero := by
    have h1 : finSum N (fun i => N.smul (r i) (f.toFun (m i))) =
        f.toFun (finSum M (fun i => M.smul (r i) (m i))) := by
      rw [finSum_map f]
      apply finSum_congr N; intro i; exact (f.map_smul (r i) (m i)).symm
    rw [h1, hsum, f.map_zero]
  obtain ⟨k, a, yN, hmN, hra⟩ := hN n r (fun i => f.toFun (m i)) hsumN
  let y : Fin k → M.carrier := fun j => Classical.choose (hsurj (yN j))
  have hy : ∀ j, f.toFun (y j) = yN j := fun j => Classical.choose_spec (hsurj (yN j))
  refine ⟨k, a, y, ?_, hra⟩
  intro i
  apply hinj
  rw [hmN i, finSum_map f]
  apply finSum_congr N; intro j
  rw [f.map_smul, hy j]

/-- If `w.gl.dim(R) ≤ 1` and `M` embeds into a flat module `N`, then `M` is flat. -/
theorem isFlat_of_emb {R : Ring.{u}} (hw : WeakGlDimLeOne R) {M N : LModule R}
    (f : LinMap M N) (hinj : ∀ x y, f.toFun x = f.toFun y → x = y) (hN : IsFlat N) :
    IsFlat M := by
  let imF : Submodule N := {
    mem := fun y => ∃ x : M.carrier, f.toFun x = y
    zero_mem := ⟨M.zero, f.map_zero⟩
    add_mem := fun ⟨x₁, h1⟩ ⟨x₂, h2⟩ => ⟨M.add x₁ x₂, by rw [f.map_add, h1, h2]⟩
    neg_mem := fun ⟨x, h⟩ => ⟨M.neg x, by rw [f.map_neg, h]⟩
    smul_mem := fun r {_} ⟨x, h⟩ => ⟨M.smul r x, by rw [f.map_smul, h]⟩
  }
  have himF_flat : IsFlat imF.toLModule := weakGlDimLeOne_submodule_flat hw imF hN
  let f' : LinMap M imF.toLModule := {
    toFun := fun x => ⟨f.toFun x, ⟨x, rfl⟩⟩
    map_add := fun x y => Subtype.ext (f.map_add x y)
    map_smul := fun r x => Subtype.ext (f.map_smul r x)
  }
  exact isFlat_of_iso f'
    (fun x y h => hinj x y (congrArg Subtype.val h))
    (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
    himF_flat

/-- A left `R`-module `M` is Lambek torsion-free iff it is cogenerated by `E(R)`. -/
def IsLambekTF {R : Ring.{u}} (M : LModule R) : Prop :=
  ∀ x : M.carrier, x ≠ M.zero → ∃ f : LinMap M (injHull R.selfLModule).mod, f.toFun x ≠ (injHull R.selfLModule).mod.zero

/-- Equivalent orthogonality characterization of Lambek torsion-free modules. -/
theorem isLambekTF_iff_orthogonal {R : Ring.{u}} (M : LModule R) :
    IsLambekTF M ↔
    (∀ (T : LModule R), (∀ g : LinMap T (injHull R.selfLModule).mod, ∀ t, g.toFun t = (injHull R.selfLModule).mod.zero) →
      ∀ h : LinMap T M, ∀ t, h.toFun t = M.zero) := by
  constructor
  · intro hM T hT h t
    apply Classical.byContradiction; intro hne
    obtain ⟨f, hf⟩ := hM (h.toFun t) hne
    exact hf (hT (LinMap.comp f h) t)
  · intro horth x hx
    apply Classical.byContradiction; intro hno
    let K : Submodule M := {
      mem := fun m => ∀ f : LinMap M (injHull R.selfLModule).mod, f.toFun m = (injHull R.selfLModule).mod.zero
      zero_mem := fun f => f.map_zero
      add_mem := fun h1 h2 f => by rw [f.map_add, h1 f, h2 f, (injHull R.selfLModule).mod.add_zero]
      neg_mem := fun h1 f => by rw [f.map_neg, h1 f, (injHull R.selfLModule).mod.neg_zero]
      smul_mem := fun r {_} h1 f => by rw [f.map_smul, h1 f, (injHull R.selfLModule).mod.smul_zero]
    }
    have hxK : K.mem x := fun f => Classical.byContradiction (fun hne => hno ⟨f, hne⟩)
    have hKtor : ∀ g : LinMap K.toLModule (injHull R.selfLModule).mod,
        ∀ t, g.toFun t = (injHull R.selfLModule).mod.zero := by
      intro g t
      obtain ⟨f, hf⟩ := (injHull R.selfLModule).isInj K.toLModule M K.incl (fun _ _ h => Subtype.ext h) g
      rw [← hf t]; exact t.2 f
    exact hx (horth K.toLModule hKtor K.incl ⟨x, hxK⟩)

/-- A ring `R` is Lambek `τ_L`-Prüfer if every Lambek torsion-free left `R`-module is flat. -/
def IsLambekPrufer (R : Ring.{u}) : Prop :=
  ∀ M : LModule R, IsLambekTF M → IsFlat M

/-- Theorem 1 (Lambek `τ_L`-Prüfer Characterization):
    For any associative unital ring `R`, `R` is `τ_L`-Prüfer iff
    `w.gl.dim(R) ≤ 1`, `R` is right coherent, and `E(R)` is flat. -/
theorem lambek_prufer_iff (R : Ring.{u}) :
    IsLambekPrufer R ↔
    WeakGlDimLeOne R ∧ RightCoherent R ∧ IsFlat (injHull R.selfLModule).mod := by
  let ER := injHull R.selfLModule
  constructor
  · intro hL
    have hER_tf : IsLambekTF ER.mod := fun x hx => ⟨LinMap.id ER.mod, hx⟩
    have hER_flat : IsFlat ER.mod := hL ER.mod hER_tf
    have hW : WeakGlDimLeOne R := by
      intro I
      apply hL I.toLModule
      intro x hx
      refine ⟨LinMap.comp ER.emb I.incl, ?_⟩
      intro h0
      have hx0 : x.1 = R.zero := ER.emb_inj x.1 R.zero (h0.trans ER.emb.map_zero.symm)
      exact hx (Subtype.ext hx0)
    have hC : RightCoherent R := by
      apply prod_self_flat_implies_rightCoherent
      intro ι
      apply hL (DirectProduct R ι (fun _ => R.selfLModule))
      intro x hx
      have hex : ∃ i : ι, x i ≠ R.zero := by
        apply Classical.byContradiction; intro hno
        apply hx; funext i
        exact Classical.byContradiction (fun hne => hno ⟨i, hne⟩)
      obtain ⟨i, hi⟩ := hex
      let proj_i : LinMap (DirectProduct R ι (fun _ => R.selfLModule)) ER.mod := {
        toFun := fun y => ER.emb.toFun (y i)
        map_add := fun y₁ y₂ => ER.emb.map_add (y₁ i) (y₂ i)
        map_smul := fun r y => ER.emb.map_smul r (y i)
      }
      refine ⟨proj_i, ?_⟩
      intro h0
      exact hi (ER.emb_inj (x i) R.zero (h0.trans ER.emb.map_zero.symm))
    exact ⟨hW, hC, hER_flat⟩
  · rintro ⟨hW, hC, hER_flat⟩ M hMtf
    -- Embed M into ∏_{f : Hom(M, E(R))} E(R)
    let ι : Type u := LinMap M ER.mod
    let P := DirectProduct R ι (fun _ => ER.mod)
    let ev : LinMap M P := {
      toFun := fun m f => f.toFun m
      map_add := fun m₁ m₂ => funext (fun f => f.map_add m₁ m₂)
      map_smul := fun r m => funext (fun f => f.map_smul r m)
    }
    have hev_inj : ∀ m₁ m₂, ev.toFun m₁ = ev.toFun m₂ → m₁ = m₂ := by
      intro m₁ m₂ h
      apply Classical.byContradiction; intro hne
      have hsub : M.sub m₁ m₂ ≠ M.zero := fun h0 => hne (M.sub_eq_zero.mp h0)
      obtain ⟨f, hf⟩ := hMtf (M.sub m₁ m₂) hsub
      apply hf
      have hfEq : f.toFun m₁ = f.toFun m₂ := congrFun h f
      rw [f.map_sub, hfEq]; exact ER.mod.add_neg _
    have hP_flat : IsFlat P := rightCoherent_implies_prod_flat hC ι (fun _ => ER.mod) (fun _ => hER_flat)
    exact isFlat_of_emb hW ev hev_inj hP_flat

/-! ## Section 7: Theorem 2 — Characterization of Goldie `τ_G`-Prüfer Rings -/

/-- Left annihilator of an element `x ∈ M`. -/
def leftAnn {R : Ring.{u}} (M : LModule R) (x : M.carrier) : LeftIdeal R where
  mem := fun r => M.smul r x = M.zero
  zero_mem := M.zero_smul x
  add_mem := fun h1 h2 => by change M.smul (R.add _ _) x = M.zero; rw [M.add_smul, h1, h2, M.add_zero]
  neg_mem := fun h1 => by change M.smul (R.neg _) x = M.zero; rw [M.neg_smul, h1, M.neg_zero]
  smul_mem := fun s {_} h1 => by change M.smul (R.mul s _) x = M.zero; rw [M.mul_smul, h1, M.smul_zero]

/-- Essential left ideal of `R`. -/
def IsEssentialLeftIdeal (R : Ring.{u}) (I : LeftIdeal R) : Prop :=
  ∀ r : R.carrier, r ≠ R.zero → ∃ s : R.carrier, R.mul s r ≠ R.zero ∧ I.mem (R.mul s r)

/-- An element `x ∈ M` is singular if its left annihilator is an essential left ideal of `R`. -/
def IsSingularElem {R : Ring.{u}} (M : LModule R) (x : M.carrier) : Prop :=
  IsEssentialLeftIdeal R (leftAnn M x)

/-- A left `R`-module `M` is nonsingular (`τ_G`-torsion-free) if it has no nonzero singular elements. -/
def IsNonsingular {R : Ring.{u}} (M : LModule R) : Prop :=
  ∀ x : M.carrier, IsSingularElem M x → x = M.zero

/-- Essential left ideals are closed under finite intersections and left residuals `(I : a)`. -/
theorem essential_inter {R : Ring.{u}} {I J : LeftIdeal R}
    (hI : IsEssentialLeftIdeal R I) (hJ : IsEssentialLeftIdeal R J) :
    IsEssentialLeftIdeal R {
      mem := fun r => I.mem r ∧ J.mem r
      zero_mem := ⟨I.zero_mem, J.zero_mem⟩
      add_mem := fun h1 h2 => ⟨I.add_mem h1.1 h2.1, J.add_mem h1.2 h2.2⟩
      neg_mem := fun h => ⟨I.neg_mem h.1, J.neg_mem h.2⟩
      smul_mem := fun s {_} h => ⟨I.smul_mem s h.1, J.smul_mem s h.2⟩
    } := by
  intro r hr
  obtain ⟨s₁, hs1_ne, hs1_I⟩ := hI r hr
  obtain ⟨s₂, hs2_ne, hs2_J⟩ := hJ (R.mul s₁ r) hs1_ne
  refine ⟨R.mul s₂ s₁, ?_, ?_, ?_⟩
  · rw [R.mul_assoc]; exact hs2_ne
  · rw [R.mul_assoc]; exact I.smul_mem s₂ hs1_I
  · rw [R.mul_assoc]; exact hs2_J

theorem essential_residual {R : Ring.{u}} {I : LeftIdeal R} (hI : IsEssentialLeftIdeal R I)
    (a : R.carrier) :
    IsEssentialLeftIdeal R {
      mem := fun r => I.mem (R.mul r a)
      zero_mem := by change I.mem (R.mul R.zero a); rw [R.zero_mul]; exact I.zero_mem
      add_mem := fun h1 h2 => by change I.mem (R.mul (R.add _ _) a); rw [R.right_distrib]; exact I.add_mem h1 h2
      neg_mem := fun h => by change I.mem (R.mul (R.neg _) a); rw [R.neg_mul]; exact I.neg_mem h
      smul_mem := fun s {_} h => by change I.mem (R.mul (R.mul s _) a); rw [R.mul_assoc]; exact I.smul_mem s h
    } := by
  intro r hr
  by_cases hra : R.mul r a = R.zero
  · refine ⟨R.one, ?_, ?_⟩
    · rw [R.one_mul]; exact hr
    · change I.mem (R.mul (R.mul R.one r) a); rw [R.one_mul, hra]; exact I.zero_mem
  · obtain ⟨s, hs_ne, hs_I⟩ := hI (R.mul r a) hra
    refine ⟨s, ?_, ?_⟩
    · intro hsr; apply hs_ne; rw [← R.mul_assoc, hsr, R.zero_mul]
    · change I.mem (R.mul (R.mul s r) a); rw [R.mul_assoc]; exact hs_I

/-- The singular submodule `Z(M)` of a left `R`-module `M`. -/
def singularSub {R : Ring.{u}} (M : LModule R) : Submodule M where
  mem := IsSingularElem M
  zero_mem := fun r hr => ⟨R.one, by rw [R.one_mul]; exact hr, M.smul_zero _⟩
  add_mem := fun {x y} hx hy r hr => by
    obtain ⟨s, hs_ne, hs1, hs2⟩ := essential_inter hx hy r hr
    refine ⟨s, hs_ne, ?_⟩
    change M.smul (R.mul s r) (M.add x y) = M.zero
    rw [M.smul_add, hs1, hs2, M.add_zero]
  neg_mem := fun {x} hx r hr => by
    obtain ⟨s, hs_ne, hs⟩ := hx r hr
    refine ⟨s, hs_ne, ?_⟩
    change M.smul (R.mul s r) (M.neg x) = M.zero
    rw [M.smul_neg, hs, M.neg_zero]
  smul_mem := fun a {x} hx r hr => by
    obtain ⟨s, hs_ne, hs⟩ := essential_residual hx a r hr
    refine ⟨s, hs_ne, ?_⟩
    change M.smul (R.mul s r) (M.smul a x) = M.zero
    rw [← M.mul_smul]; exact hs

/-- The Goldie torsion radical `Z₂(R)` (preimage of `Z(R/Z(R))` in `R`), as a two-sided ideal. -/
def goldieRadical (R : Ring.{u}) : TwoSidedIdeal R where
  mem := fun x => IsSingularElem (QuotientModule.toLModule (singularSub R.selfLModule))
                    (QuotientModule.mk (singularSub R.selfLModule) x)
  zero_mem := (singularSub (QuotientModule.toLModule (singularSub R.selfLModule))).zero_mem
  add_mem := fun hx hy => (singularSub (QuotientModule.toLModule (singularSub R.selfLModule))).add_mem hx hy
  neg_mem := fun hx => (singularSub (QuotientModule.toLModule (singularSub R.selfLModule))).neg_mem hx
  smul_mem := fun a {_} hx => (singularSub (QuotientModule.toLModule (singularSub R.selfLModule))).smul_mem a hx
  mul_right_mem := fun {x} a hx => by
    -- If r·x ∈ Z(R), then r·(x·a) = (r·x)·a ∈ Z(R) since Z(R) is a two-sided ideal!
    intro r hr
    obtain ⟨s, hs_ne, hs⟩ := hx r hr
    refine ⟨s, hs_ne, ?_⟩
    -- hs : (s*r) • [x] = [0] in R/Z(R), i.e., s*r*x ∈ Z(R)
    have hsrx : IsSingularElem R.selfLModule (R.mul (R.mul s r) x) :=
      QuotientModule.exact_zero (singularSub R.selfLModule) hs
    apply QuotientModule.sound_zero
    intro t ht
    obtain ⟨u, hu_ne, hu⟩ := hsrx t ht
    refine ⟨u, hu_ne, ?_⟩
    change R.mul (R.mul u t) (R.mul (R.mul s r) (R.mul x a)) = R.zero
    rw [← R.mul_assoc (R.mul s r) x a, ← R.mul_assoc (R.mul u t)]
    have hu' : R.mul (R.mul u t) (R.mul (R.mul s r) x) = R.zero := hu
    rw [hu', R.zero_mul]

theorem singularSub_le_goldieRadical (R : Ring.{u}) {x : R.carrier}
    (hx : IsSingularElem R.selfLModule x) : (goldieRadical R).mem x := by
  intro r hr
  refine ⟨R.one, by rw [R.one_mul]; exact hr, ?_⟩
  apply QuotientModule.sound_zero
  exact (singularSub R.selfLModule).smul_mem _ hx

/-- `R / Z₂(R)` is nonsingular as a left `R`-module! -/
theorem quot_goldieRadical_nonsingular_R (R : Ring.{u}) :
    IsNonsingular (QuotientModule.toLModule (goldieRadical R).toSubmodule) := by
  intro q hq
  induction q using Quot.ind with | _ x =>
  apply QuotientModule.sound_zero
  intro r hr
  obtain ⟨s₁, hs1_ne, hs1⟩ := hq r hr
  have hs1_Z2 : (goldieRadical R).mem (R.mul (R.mul s₁ r) x) :=
    QuotientModule.exact_zero (goldieRadical R).toSubmodule hs1
  by_cases hkill : ∀ u : R.carrier,
      QuotientModule.mk (singularSub R.selfLModule) (R.mul u (R.mul (R.mul s₁ r) x)) =
      QuotientModule.mk (singularSub R.selfLModule) R.zero → R.mul u (R.mul s₁ r) = R.zero
  · have hs1r_Z : IsSingularElem R.selfLModule (R.mul s₁ r) := by
      intro t ht
      obtain ⟨u, hu_ne, hu⟩ := hs1_Z2 t ht
      exact ⟨u, hu_ne, hkill (R.mul u t) hu⟩
    refine ⟨s₁, hs1_ne, ?_⟩
    apply QuotientModule.sound_zero
    intro t ht
    obtain ⟨u, hu_ne, hu⟩ := hs1r_Z t ht
    refine ⟨u, hu_ne, ?_⟩
    change R.mul (R.mul u t) (R.mul (R.mul s₁ r) x) = R.zero
    rw [← R.mul_assoc]; have hu' : R.mul (R.mul u t) (R.mul s₁ r) = R.zero := hu; rw [hu', R.zero_mul]
  · have hex : ∃ u : R.carrier,
        QuotientModule.mk (singularSub R.selfLModule) (R.mul u (R.mul (R.mul s₁ r) x)) =
        QuotientModule.mk (singularSub R.selfLModule) R.zero ∧ R.mul u (R.mul s₁ r) ≠ R.zero := by
      apply Classical.byContradiction; intro hno
      apply hkill; intro u hu
      exact Classical.byContradiction (fun hne => hno ⟨u, hu, hne⟩)
    obtain ⟨u, huZ, hu_ne⟩ := hex
    refine ⟨R.mul u s₁, ?_, ?_⟩
    · rw [R.mul_assoc]; exact hu_ne
    · change QuotientModule.mk (singularSub R.selfLModule) (R.mul (R.mul (R.mul u s₁) r) x) =
             QuotientModule.mk (singularSub R.selfLModule) R.zero
      rw [R.mul_assoc u s₁ r, R.mul_assoc u (R.mul s₁ r) x]; exact huZ

/-- Every nonsingular left `R`-module is annihilated by `Z₂(R)`. -/
theorem goldieRadical_kills_nonsingular {R : Ring.{u}} {M : LModule R} (hM : IsNonsingular M) :
    ∀ r, (goldieRadical R).mem r → ∀ x : M.carrier, M.smul r x = M.zero := by
  have hZ : ∀ z, IsSingularElem R.selfLModule z → ∀ x : M.carrier, M.smul z x = M.zero := by
    intro z hz x
    apply hM (M.smul z x)
    intro r hr
    obtain ⟨s, hs_ne, hs⟩ := hz r hr
    refine ⟨s, hs_ne, ?_⟩
    change M.smul (R.mul s r) (M.smul z x) = M.zero
    rw [← M.mul_smul]; have hs' : R.mul (R.mul s r) z = R.zero := hs; rw [hs', M.zero_smul]
  intro r hr x
  apply hM (M.smul r x)
  intro t ht
  obtain ⟨s, hs_ne, hs⟩ := hr t ht
  have hstr_Z : IsSingularElem R.selfLModule (R.mul (R.mul s t) r) :=
    QuotientModule.exact_zero (singularSub R.selfLModule) hs
  refine ⟨s, hs_ne, ?_⟩
  change M.smul (R.mul s t) (M.smul r x) = M.zero
  rw [← M.mul_smul]
  exact hZ (R.mul (R.mul s t) r) hstr_Z x

/-- A left `(R/Z₂(R))`-module is nonsingular over `R/Z₂(R)` iff its restriction is nonsingular over `R`. -/
theorem nonsingular_restrict_iff {R : Ring.{u}}
    (M : LModule (QuotientRing.toRing (goldieRadical R))) :
    IsNonsingular (QuotientRing.restrictLModule (goldieRadical R) M) ↔ IsNonsingular M := by
  let I := goldieRadical R
  let Rbar := QuotientRing.toRing I
  constructor
  · intro hMR x hx
    apply hMR x
    intro r hr
    by_cases hrI : I.mem r
    · refine ⟨R.one, by rw [R.one_mul]; exact hr, ?_⟩
      change M.smul (QuotientRing.mk I (R.mul R.one r)) x = M.zero
      rw [R.one_mul]
      have hq0 : QuotientRing.mk I r = Rbar.zero := QuotientModule.sound_zero I.toSubmodule hrI
      rw [hq0, M.zero_smul]
    · have hqne : QuotientRing.mk I r ≠ Rbar.zero := fun h0 => hrI (QuotientModule.exact_zero I.toSubmodule h0)
      obtain ⟨sq, hsq_ne, hsq_ann⟩ := hx (QuotientRing.mk I r) hqne
      obtain ⟨s, hs⟩ := Quot.exists_rep sq
      subst hs
      refine ⟨s, ?_, hsq_ann⟩
      intro hsr0; apply hsq_ne
      change QuotientRing.mk I (R.mul s r) = Rbar.zero
      rw [hsr0]
  · intro hMQ x hx
    apply hMQ x
    intro q hq
    induction q using Quot.ind with | _ a =>
    have ha_notI : ¬ I.mem a := fun haI => hq (QuotientModule.sound_zero I.toSubmodule haI)
    have hex : ∃ r : R.carrier, M.smul (QuotientRing.mk I (R.mul r a)) x = M.zero ∧ ¬ I.mem (R.mul r a) := by
      apply Classical.byContradiction; intro hno
      have ha_sing : IsSingularElem (QuotientModule.toLModule I.toSubmodule) (QuotientRing.mk I a) := by
        intro t ht
        obtain ⟨s, hs_ne, hs⟩ := essential_residual hx a t ht
        refine ⟨s, hs_ne, ?_⟩
        apply QuotientModule.sound_zero
        exact Classical.byContradiction (fun hnotI => hno ⟨R.mul s t, hs, hnotI⟩)
      exact hq (quot_goldieRadical_nonsingular_R R (QuotientRing.mk I a) ha_sing)
    obtain ⟨r, hr_ann, hr_notI⟩ := hex
    refine ⟨QuotientRing.mk I r, ?_, hr_ann⟩
    intro h0; apply hr_notI
    exact QuotientModule.exact_zero I.toSubmodule h0

/-- `R / Z₂(R)` is left nonsingular as a ring! -/
theorem quot_goldieRadical_left_nonsingular (R : Ring.{u}) :
    IsNonsingular (QuotientRing.toRing (goldieRadical R)).selfLModule :=
  (nonsingular_restrict_iff (QuotientRing.toRing (goldieRadical R)).selfLModule).mp
    (quot_goldieRadical_nonsingular_R R)

/-- Over any left nonsingular ring `S`, Goldie nonsingularity coincides with Lambek torsion-freeness! -/
theorem nonsingular_iff_lambekTF_of_left_nonsingular {S : Ring.{u}}
    (hS : IsNonsingular S.selfLModule) (M : LModule S) :
    IsNonsingular M ↔ IsLambekTF M := by
  let ES := injHull S.selfLModule
  have hES_ns : IsNonsingular ES.mod := by
    intro y hy
    apply Classical.byContradiction; intro hyne
    obtain ⟨r, s, hrs, hsne⟩ := ES.isEss y hyne
    have hs_sing : IsSingularElem S.selfLModule s := by
      intro t ht
      obtain ⟨u, hu_ne, hu⟩ := essential_residual hy r t ht
      refine ⟨u, hu_ne, ?_⟩
      apply ES.emb_inj
      rw [ES.emb.map_smul, ← hrs, ← ES.mod.mul_smul, ES.emb.map_zero]
      exact hu
    exact hsne (hS s hs_sing)
  constructor
  · intro hM x hx
    -- Since x ∉ Z(M), ann(x) is NOT essential in S, so ∃ a ≠ 0 with Sa ∩ ann(x) = 0!
    have hnot_ess : ¬ IsEssentialLeftIdeal S (leftAnn M x) := fun hess => hx (hM x hess)
    have hex_a : ∃ a : S.carrier, a ≠ S.zero ∧ ∀ s : S.carrier, S.mul s a ≠ S.zero → M.smul (S.mul s a) x ≠ M.zero := by
      apply Classical.byContradiction; intro hno
      apply hnot_ess; intro a ha
      apply Classical.byContradiction; intro hno_s
      apply hno; refine ⟨a, ha, fun s hsne h0 => hno_s ⟨s, hsne, h0⟩⟩
    obtain ⟨a, hane, ha_disj⟩ := hex_a
    -- Define K = Sa ≤ S and map g : Kx → ES by (s*a)•x ↦ ES.emb (s*a)
    let Kx : Submodule M := {
      mem := fun m => ∃ s : S.carrier, m = M.smul (S.mul s a) x
      zero_mem := ⟨S.zero, by rw [S.zero_mul, M.zero_smul]⟩
      add_mem := fun ⟨s₁, h1⟩ ⟨s₂, h2⟩ => ⟨S.add s₁ s₂, by rw [h1, h2, S.right_distrib, M.add_smul]⟩
      neg_mem := fun ⟨s, h⟩ => ⟨S.neg s, by rw [h, S.neg_mul, M.neg_smul]⟩
      smul_mem := fun r {_} ⟨s, h⟩ => ⟨S.mul r s, by rw [h, ← M.mul_smul, S.mul_assoc]⟩
    }
    have huniq : ∀ s₁ s₂ : S.carrier, M.smul (S.mul s₁ a) x = M.smul (S.mul s₂ a) x → S.mul s₁ a = S.mul s₂ a := by
      intro s₁ s₂ h
      apply S.sub_eq_zero.mp
      apply Classical.byContradiction; intro hne
      have hdiff : S.sub (S.mul s₁ a) (S.mul s₂ a) = S.mul (S.sub s₁ s₂) a := by
        unfold Ring.sub; rw [S.right_distrib, S.neg_mul]
      rw [hdiff] at hne
      apply ha_disj (S.sub s₁ s₂) hne
      rw [← hdiff]; unfold Ring.sub; rw [M.add_smul, M.neg_smul, h, M.add_neg]
    let g : LinMap Kx.toLModule ES.mod := {
      toFun := fun m => ES.emb.toFun (S.mul (Classical.choose m.2) a)
      map_add := fun m₁ m₂ => by
        change ES.emb.toFun (S.mul (Classical.choose (Kx.toLModule.add m₁ m₂).2) a) =
               ES.mod.add (ES.emb.toFun (S.mul (Classical.choose m₁.2) a))
                          (ES.emb.toFun (S.mul (Classical.choose m₂.2) a))
        rw [← ES.emb.map_add]; congr 1
        change S.mul (Classical.choose (Kx.toLModule.add m₁ m₂).2) a =
               S.add (S.mul (Classical.choose m₁.2) a) (S.mul (Classical.choose m₂.2) a)
        rw [← S.right_distrib]
        apply huniq
        rw [← Classical.choose_spec (Kx.toLModule.add m₁ m₂).2, S.right_distrib, M.add_smul,
            ← Classical.choose_spec m₁.2, ← Classical.choose_spec m₂.2]; rfl
      map_smul := fun r m => by
        change ES.emb.toFun (S.mul (Classical.choose (Kx.toLModule.smul r m).2) a) =
               ES.mod.smul r (ES.emb.toFun (S.mul (Classical.choose m.2) a))
        rw [← ES.emb.map_smul]; congr 1
        change S.mul (Classical.choose (Kx.toLModule.smul r m).2) a =
               S.mul r (S.mul (Classical.choose m.2) a)
        rw [← S.mul_assoc]
        apply huniq
        rw [← Classical.choose_spec (Kx.toLModule.smul r m).2, S.mul_assoc, M.mul_smul,
            ← Classical.choose_spec m.2]; rfl
    }
    obtain ⟨f, hf⟩ := ES.isInj Kx.toLModule M Kx.incl (fun _ _ h => Subtype.ext h) g
    refine ⟨f, ?_⟩
    intro hfx0
    have hax_mem : Kx.mem (M.smul a x) := ⟨S.one, by rw [S.one_mul]⟩
    have hf1 : f.toFun (M.smul a x) = ES.emb.toFun a := by
      have h1 := hf ⟨M.smul a x, hax_mem⟩
      change f.toFun (M.smul a x) = ES.emb.toFun (S.mul (Classical.choose hax_mem) a) at h1
      rw [h1]; congr 1
      have h2 := Classical.choose_spec hax_mem
      have h3 : M.smul (S.mul (Classical.choose hax_mem) a) x = M.smul (S.mul S.one a) x := by
        rw [S.one_mul, ← h2]
      rw [huniq _ _ h3, S.one_mul]
    rw [f.map_smul, hfx0, ES.mod.smul_zero] at hf1
    exact hane (ES.emb_inj a S.zero (hf1.symm.trans ES.emb.map_zero.symm))
  · intro hL x hx
    apply Classical.byContradiction; intro hxne
    obtain ⟨f, hf⟩ := hL x hxne
    apply hf
    apply hES_ns (f.toFun x)
    intro r hr
    obtain ⟨s, hs_ne, hs⟩ := hx r hr
    refine ⟨s, hs_ne, ?_⟩
    change ES.mod.smul (S.mul s r) (f.toFun x) = ES.mod.zero
    rw [← f.map_smul, hs, f.map_zero]

/-- A ring `R` is Goldie `τ_G`-Prüfer if every nonsingular left `R`-module is flat. -/
def IsGoldiePrufer (R : Ring.{u}) : Prop :=
  ∀ M : LModule R, IsNonsingular M → IsFlat M

/-- Theorem 2 (Goldie `τ_G`-Prüfer Characterization):
    For any associative unital ring `R`, letting `R̄ = R / Z₂(R)`, `R` is `τ_G`-Prüfer iff
    `R̄` is flat as a left `R`-module, `w.gl.dim(R̄) ≤ 1`, `R̄` is right coherent,
    and `E(R̄)` is flat over `R̄`. -/
theorem goldie_prufer_iff (R : Ring.{u}) :
    IsGoldiePrufer R ↔
    IsFlat (QuotientModule.toLModule (goldieRadical R).toSubmodule) ∧
    WeakGlDimLeOne (QuotientRing.toRing (goldieRadical R)) ∧
    RightCoherent (QuotientRing.toRing (goldieRadical R)) ∧
    IsFlat (injHull (QuotientRing.toRing (goldieRadical R)).selfLModule).mod := by
  let I := goldieRadical R
  let Rbar := QuotientRing.toRing I
  have hRbar_ns : IsNonsingular Rbar.selfLModule := quot_goldieRadical_left_nonsingular R
  have hbar_iff : IsGoldiePrufer Rbar ↔
      WeakGlDimLeOne Rbar ∧ RightCoherent Rbar ∧ IsFlat (injHull Rbar.selfLModule).mod := by
    rw [← lambek_prufer_iff Rbar]
    constructor
    · intro hG M hL; exact hG M ((nonsingular_iff_lambekTF_of_left_nonsingular hRbar_ns M).mpr hL)
    · intro hL M hG; exact hL M ((nonsingular_iff_lambekTF_of_left_nonsingular hRbar_ns M).mp hG)
  rw [← hbar_iff]
  constructor
  · intro hG
    have hRbar_flat : IsFlat (QuotientModule.toLModule I.toSubmodule) :=
      hG _ (quot_goldieRadical_nonsingular_R R)
    refine ⟨hRbar_flat, ?_⟩
    intro M hM
    exact restrict_flat_implies_quot_flat I M (hG _ ((nonsingular_restrict_iff M).mpr hM))
  · rintro ⟨hRbar_flat, hGbar⟩ M hM
    have hkill := goldieRadical_kills_nonsingular hM
    let Mbar := QuotientRing.liftLModule I M hkill
    have hMbar_ns : IsNonsingular Mbar :=
      (nonsingular_restrict_iff Mbar).mp hM
    exact quot_flat_implies_restrict_flat I hRbar_flat Mbar (hGbar Mbar hMbar_ns)

/-- Corollary: Every Lambek `τ_L`-Prüfer ring is Goldie `τ_G`-Prüfer. -/
theorem lambek_implies_goldie (R : Ring.{u}) (hL : IsLambekPrufer R) : IsGoldiePrufer R := by
  -- Every nonsingular module is Lambek torsion-free!
  intro M hM
  apply hL M
  -- If x ≠ 0 in nonsingular M, ann(x) is not essential, so ∃ a ≠ 0 with Sa ∩ ann(x) = 0;
  -- map (s*a)•x ↦ E(R).emb (s*a) and extend to M → E(R)!
  intro x hx
  have hnot_ess : ¬ IsEssentialLeftIdeal R (leftAnn M x) := fun hess => hx (hM x hess)
  have hex_a : ∃ a : R.carrier, a ≠ R.zero ∧ ∀ s : R.carrier, R.mul s a ≠ R.zero → M.smul (R.mul s a) x ≠ M.zero := by
    apply Classical.byContradiction; intro hno
    apply hnot_ess; intro a ha
    apply Classical.byContradiction; intro hno_s
    apply hno; refine ⟨a, ha, fun s hsne h0 => hno_s ⟨s, hsne, h0⟩⟩
  obtain ⟨a, hane, ha_disj⟩ := hex_a
  let ER := injHull R.selfLModule
  let Kx : Submodule M := {
    mem := fun m => ∃ s : R.carrier, m = M.smul (R.mul s a) x
    zero_mem := ⟨R.zero, by rw [R.zero_mul, M.zero_smul]⟩
    add_mem := fun ⟨s₁, h1⟩ ⟨s₂, h2⟩ => ⟨R.add s₁ s₂, by rw [h1, h2, R.right_distrib, M.add_smul]⟩
    neg_mem := fun ⟨s, h⟩ => ⟨R.neg s, by rw [h, R.neg_mul, M.neg_smul]⟩
    smul_mem := fun r {_} ⟨s, h⟩ => ⟨R.mul r s, by rw [h, ← M.mul_smul, R.mul_assoc]⟩
  }
  have huniq : ∀ s₁ s₂ : R.carrier, M.smul (R.mul s₁ a) x = M.smul (R.mul s₂ a) x → R.mul s₁ a = R.mul s₂ a := by
    intro s₁ s₂ h
    apply R.sub_eq_zero.mp
    apply Classical.byContradiction; intro hne
    have hdiff : R.sub (R.mul s₁ a) (R.mul s₂ a) = R.mul (R.sub s₁ s₂) a := by
      unfold Ring.sub; rw [R.right_distrib, R.neg_mul]
    rw [hdiff] at hne
    apply ha_disj (R.sub s₁ s₂) hne
    rw [← hdiff]; unfold Ring.sub; rw [M.add_smul, M.neg_smul, h, M.add_neg]
  let g : LinMap Kx.toLModule ER.mod := {
    toFun := fun m => ER.emb.toFun (R.mul (Classical.choose m.2) a)
    map_add := fun m₁ m₂ => by
      change ER.emb.toFun (R.mul (Classical.choose (Kx.toLModule.add m₁ m₂).2) a) =
             ER.mod.add (ER.emb.toFun (R.mul (Classical.choose m₁.2) a))
                        (ER.emb.toFun (R.mul (Classical.choose m₂.2) a))
      rw [← ER.emb.map_add]; congr 1
      change R.mul (Classical.choose (Kx.toLModule.add m₁ m₂).2) a =
             R.add (R.mul (Classical.choose m₁.2) a) (R.mul (Classical.choose m₂.2) a)
      rw [← R.right_distrib]; apply huniq
      rw [← Classical.choose_spec (Kx.toLModule.add m₁ m₂).2, R.right_distrib, M.add_smul,
          ← Classical.choose_spec m₁.2, ← Classical.choose_spec m₂.2]; rfl
    map_smul := fun r m => by
      change ER.emb.toFun (R.mul (Classical.choose (Kx.toLModule.smul r m).2) a) =
             ER.mod.smul r (ER.emb.toFun (R.mul (Classical.choose m.2) a))
      rw [← ER.emb.map_smul]; congr 1
      change R.mul (Classical.choose (Kx.toLModule.smul r m).2) a =
             R.mul r (R.mul (Classical.choose m.2) a)
      rw [← R.mul_assoc]; apply huniq
      rw [← Classical.choose_spec (Kx.toLModule.smul r m).2, R.mul_assoc, M.mul_smul,
          ← Classical.choose_spec m.2]; rfl
  }
  obtain ⟨f, hf⟩ := ER.isInj Kx.toLModule M Kx.incl (fun _ _ h => Subtype.ext h) g
  refine ⟨f, ?_⟩
  intro hfx0
  have hax_mem : Kx.mem (M.smul a x) := ⟨R.one, by rw [R.one_mul]⟩
  have hf1 : f.toFun (M.smul a x) = ER.emb.toFun a := by
    have h1 := hf ⟨M.smul a x, hax_mem⟩
    change f.toFun (M.smul a x) = ER.emb.toFun (R.mul (Classical.choose hax_mem) a) at h1
    rw [h1]; congr 1
    have h3 : M.smul (R.mul (Classical.choose hax_mem) a) x = M.smul (R.mul R.one a) x := by
      rw [R.one_mul, ← Classical.choose_spec hax_mem]
    rw [huniq _ _ h3, R.one_mul]
  rw [f.map_smul, hfx0, ER.mod.smul_zero] at hf1
  exact hane (ER.emb_inj a R.zero (hf1.symm.trans ER.emb.map_zero.symm))

/-- Corollary: Over a left nonsingular ring, Goldie `τ_G`-Prüfer coincides with Lambek `τ_L`-Prüfer. -/
theorem nonsingular_goldie_iff_lambek (R : Ring.{u}) (hR : IsNonsingular R.selfLModule) :
    IsGoldiePrufer R ↔ IsLambekPrufer R := by
  constructor
  · intro hG M hL; exact hG M ((nonsingular_iff_lambekTF_of_left_nonsingular hR M).mpr hL)
  · exact lambek_implies_goldie R

/-! ## Section 8: Theorem 3 & 4 — Characterization of Dickson `τ_D`-Prüfer Rings -/

/-- A left `R`-module `S` is simple if it is nonzero and has no proper nonzero submodules. -/
def IsSimple {R : Ring.{u}} (S : LModule R) : Prop :=
  (∃ x : S.carrier, x ≠ S.zero) ∧
  (∀ K : Submodule S, (∀ x, K.mem x → x = S.zero) ∨ (∀ x, K.mem x))

/-- A left `R`-module `M` is Dickson torsion-free iff `Soc(M) = 0` (no simple submodule). -/
def HasZeroSocle {R : Ring.{u}} (M : LModule R) : Prop :=
  ∀ S : Submodule M, ¬ IsSimple S.toLModule

theorem not_hasZeroSocle_of_simple_emb {R : Ring.{u}} {S N : LModule R}
    (hS : IsSimple S) (f : LinMap S N) (hinj : ∀ x y, f.toFun x = f.toFun y → x = y) :
    ¬ HasZeroSocle N := by
  intro hN
  rcases hS with ⟨⟨x₀, hx₀⟩, hSmin⟩
  let fS : Submodule N := {
    mem := fun y => ∃ x : S.carrier, f.toFun x = y
    zero_mem := ⟨S.zero, f.map_zero⟩
    add_mem := fun ⟨x₁, h1⟩ ⟨x₂, h2⟩ => ⟨S.add x₁ x₂, by rw [f.map_add, h1, h2]⟩
    neg_mem := fun ⟨x, h⟩ => ⟨S.neg x, by rw [f.map_neg, h]⟩
    smul_mem := fun r {_} ⟨x, h⟩ => ⟨S.smul r x, by rw [f.map_smul, h]⟩
  }
  apply hN fS
  refine ⟨⟨⟨f.toFun x₀, ⟨x₀, rfl⟩⟩, fun h0 => hx₀ (hinj x₀ S.zero ((congrArg Subtype.val h0).trans f.map_zero.symm))⟩, ?_⟩
  intro K
  let K' : Submodule S := {
    mem := fun x => K.mem ⟨f.toFun x, ⟨x, rfl⟩⟩
    zero_mem := by
      have h0 : (⟨f.toFun S.zero, ⟨S.zero, rfl⟩⟩ : fS.toLModule.carrier) = fS.toLModule.zero :=
        Subtype.ext f.map_zero
      rw [h0]; exact K.zero_mem
    add_mem := fun {x₁ x₂} h1 h2 => by
      have ha : (⟨f.toFun (S.add x₁ x₂), ⟨S.add x₁ x₂, rfl⟩⟩ : fS.toLModule.carrier) =
          fS.toLModule.add ⟨f.toFun x₁, ⟨x₁, rfl⟩⟩ ⟨f.toFun x₂, ⟨x₂, rfl⟩⟩ :=
        Subtype.ext (f.map_add x₁ x₂)
      rw [ha]; exact K.add_mem h1 h2
    neg_mem := fun {x} h => by
      have hn : (⟨f.toFun (S.neg x), ⟨S.neg x, rfl⟩⟩ : fS.toLModule.carrier) =
          fS.toLModule.neg ⟨f.toFun x, ⟨x, rfl⟩⟩ :=
        Subtype.ext (f.map_neg x)
      rw [hn]; exact K.neg_mem h
    smul_mem := fun r {x} h => by
      have hs : (⟨f.toFun (S.smul r x), ⟨S.smul r x, rfl⟩⟩ : fS.toLModule.carrier) =
          fS.toLModule.smul r ⟨f.toFun x, ⟨x, rfl⟩⟩ :=
        Subtype.ext (f.map_smul r x)
      rw [hs]; exact K.smul_mem r h
  }
  cases hSmin K' with
  | inl hzero =>
    left; intro ⟨y, x, hx⟩ hKy
    have hK'x : K'.mem x := by
      change K.mem ⟨f.toFun x, ⟨x, rfl⟩⟩
      have heq : (⟨f.toFun x, ⟨x, rfl⟩⟩ : fS.toLModule.carrier) = ⟨y, x, hx⟩ := Subtype.ext hx
      rw [heq]; exact hKy
    have hx0 := hzero x hK'x
    apply Subtype.ext
    change y = N.zero
    rw [← hx, hx0]; exact f.map_zero
  | inr hall =>
    right; intro ⟨y, x, hx⟩
    have heq : (⟨y, x, hx⟩ : fS.toLModule.carrier) = ⟨f.toFun x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
    rw [heq]; exact hall x

theorem hasZeroSocle_of_emb {R : Ring.{u}} {M N : LModule R}
    (f : LinMap M N) (hinj : ∀ x y, f.toFun x = f.toFun y → x = y)
    (hN : HasZeroSocle N) : HasZeroSocle M := fun S hS =>
  not_hasZeroSocle_of_simple_emb hS (LinMap.comp f S.incl)
    (fun x y h => Subtype.ext (hinj x.1 y.1 h)) hN

theorem hasZeroSocle_prod {R : Ring.{u}} (ι : Type u) (F : ι → LModule R)
    (hF : ∀ i, HasZeroSocle (F i)) : HasZeroSocle (DirectProduct R ι F) := by
  intro S hS
  rcases hS with ⟨⟨x₀, hx₀⟩, hSmin⟩
  have hex : ∃ i : ι, x₀.1 i ≠ (F i).zero := by
    apply Classical.byContradiction; intro hno
    apply hx₀; apply Subtype.ext; funext i
    exact Classical.byContradiction (fun hne => hno ⟨i, hne⟩)
  obtain ⟨i, hi⟩ := hex
  let proj : LinMap S.toLModule (F i) := {
    toFun := fun x => x.1 i
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  let kerP : Submodule S.toLModule := {
    mem := fun x => x.1 i = (F i).zero
    zero_mem := rfl
    add_mem := fun h1 h2 => by change (F i).add _ _ = (F i).zero; rw [h1, h2, (F i).add_zero]
    neg_mem := fun h => by change (F i).neg _ = (F i).zero; rw [h, (F i).neg_zero]
    smul_mem := fun r {_} h => by change (F i).smul r _ = (F i).zero; rw [h, (F i).smul_zero]
  }
  have hproj_inj : ∀ x y : S.toLModule.carrier, proj.toFun x = proj.toFun y → x = y := by
    cases hSmin kerP with
    | inl hzero =>
      intro x y hxy
      have hsub : kerP.mem (S.toLModule.sub x y) := by
        have hxy' : x.1 i = y.1 i := hxy
        change (F i).sub (x.1 i) (y.1 i) = (F i).zero; rw [hxy']; exact (F i).add_neg _
      exact S.toLModule.sub_eq_zero.mp (hzero _ hsub)
    | inr hall => exact absurd (hall x₀) hi
  exact not_hasZeroSocle_of_simple_emb ⟨⟨x₀, hx₀⟩, hSmin⟩ proj hproj_inj (hF i)

/-- `Soc(E(M)) = 0` whenever `Soc(M) = 0`. -/
theorem injHull_hasZeroSocle {R : Ring.{u}} {M : LModule R} (hM : HasZeroSocle M) :
    HasZeroSocle (injHull M).mod := by
  let EM := injHull M
  intro S ⟨⟨y₀, hy₀⟩, hSmin⟩
  have hy₀_ne : y₀.1 ≠ EM.mod.zero := fun h0 => hy₀ (Subtype.ext h0)
  obtain ⟨r, m, hrm, hmne⟩ := EM.isEss y₀.1 hy₀_ne
  let interM : Submodule S.toLModule := {
    mem := fun y => ∃ x : M.carrier, EM.emb.toFun x = y.1
    zero_mem := ⟨M.zero, EM.emb.map_zero⟩
    add_mem := fun ⟨x₁, h1⟩ ⟨x₂, h2⟩ => ⟨M.add x₁ x₂, by rw [EM.emb.map_add, h1, h2]; rfl⟩
    neg_mem := fun ⟨x, h⟩ => ⟨M.neg x, by rw [EM.emb.map_neg, h]; rfl⟩
    smul_mem := fun a {_} ⟨x, h⟩ => ⟨M.smul a x, by rw [EM.emb.map_smul, h]; rfl⟩
  }
  have hall : ∀ y : S.toLModule.carrier, interM.mem y := by
    cases hSmin interM with
    | inl h0 =>
      exfalso
      have hmem : interM.mem (S.toLModule.smul r y₀) := ⟨m, hrm.symm⟩
      have hsm0 := h0 _ hmem
      have hval : EM.emb.toFun m = EM.mod.zero := by
        rw [← hrm]; exact congrArg Subtype.val hsm0
      exact hmne (EM.emb_inj m M.zero (hval.trans EM.emb.map_zero.symm))
    | inr ha => exact ha
  let f : LinMap S.toLModule M := {
    toFun := fun y => Classical.choose (hall y)
    map_add := fun y₁ y₂ => EM.emb_inj _ _ (by
      rw [EM.emb.map_add, Classical.choose_spec (hall y₁), Classical.choose_spec (hall y₂),
          Classical.choose_spec (hall (S.toLModule.add y₁ y₂))]; rfl)
    map_smul := fun a y => EM.emb_inj _ _ (by
      rw [EM.emb.map_smul, Classical.choose_spec (hall y),
          Classical.choose_spec (hall (S.toLModule.smul a y))]; rfl)
  }
  have hf_inj : ∀ y₁ y₂, f.toFun y₁ = f.toFun y₂ → y₁ = y₂ := fun y₁ y₂ h =>
    Subtype.ext (by
      have h1 := Classical.choose_spec (hall y₁)
      have h2 := Classical.choose_spec (hall y₂)
      change EM.emb.toFun (f.toFun y₁) = y₁.1 at h1
      change EM.emb.toFun (f.toFun y₂) = y₂.1 at h2
      rw [← h1, ← h2, h])
  exact not_hasZeroSocle_of_simple_emb ⟨⟨y₀, hy₀⟩, hSmin⟩ f hf_inj hM

/-- The Dickson torsion radical `τ_D(R)` (Loewy ideal): intersection of all left ideals `K`
    such that `Soc(R/K) = 0`. Proved to be a two-sided ideal. -/
def dicksonRadical (R : Ring.{u}) : TwoSidedIdeal R where
  mem := fun x => ∀ K : LeftIdeal R, HasZeroSocle (QuotientModule.toLModule K) → K.mem x
  zero_mem := fun K _ => K.zero_mem
  add_mem := fun hx hy K hK => K.add_mem (hx K hK) (hy K hK)
  neg_mem := fun hx K hK => K.neg_mem (hx K hK)
  smul_mem := fun r {_} hx K hK => K.smul_mem r (hx K hK)
  mul_right_mem := fun {x} r hx K hK => by
    -- Kernel K' = {a : R | a*r ∈ K} satisfies R/K' ↪ R/K, so Soc(R/K') = 0!
    let K' : LeftIdeal R := {
      mem := fun a => K.mem (R.mul a r)
      zero_mem := by change K.mem (R.mul R.zero r); rw [R.zero_mul]; exact K.zero_mem
      add_mem := fun h1 h2 => by change K.mem (R.mul (R.add _ _) r); rw [R.right_distrib]; exact K.add_mem h1 h2
      neg_mem := fun h => by change K.mem (R.mul (R.neg _) r); rw [R.neg_mul]; exact K.neg_mem h
      smul_mem := fun s {_} h => by change K.mem (R.mul (R.mul s _) r); rw [R.mul_assoc]; exact K.smul_mem s h
    }
    let emb : LinMap (QuotientModule.toLModule K') (QuotientModule.toLModule K) := {
      toFun := Quot.lift (fun a => QuotientModule.mk K (R.mul a r)) (fun a b hab => by
        apply QuotientModule.sound
        have heq : R.selfLModule.sub (R.mul a r) (R.mul b r) = R.mul (R.sub a b) r := by
          unfold LModule.sub Ring.sub; rw [R.right_distrib, R.neg_mul]
        rw [heq]; exact hab)
      map_add := fun q₁ q₂ => by
        induction q₁ using Quot.ind with | _ a =>
        induction q₂ using Quot.ind with | _ b =>
        exact congrArg (QuotientModule.mk K) (R.right_distrib a b r)
      map_smul := fun s q => by
        induction q using Quot.ind with | _ a =>
        exact congrArg (QuotientModule.mk K) (R.mul_assoc s a r)
    }
    have hemb_inj : ∀ q₁ q₂, emb.toFun q₁ = emb.toFun q₂ → q₁ = q₂ := by
      intro q₁ q₂ h
      induction q₁ using Quot.ind with | _ a =>
      induction q₂ using Quot.ind with | _ b =>
      apply QuotientModule.sound
      have h1 := QuotientModule.exact K h
      have heq : R.selfLModule.sub (R.mul a r) (R.mul b r) = R.mul (R.sub a b) r := by
        unfold LModule.sub Ring.sub; rw [R.right_distrib, R.neg_mul]
      rw [heq] at h1; exact h1
    exact hx K' (hasZeroSocle_of_emb emb hemb_inj hK)

/-- `R / τ_D(R)` has zero socle! -/
theorem quot_dicksonRadical_zeroSocle (R : Ring.{u}) :
    HasZeroSocle (QuotientModule.toLModule (dicksonRadical R).toSubmodule) := by
  intro S ⟨⟨q₀, hq₀⟩, hSmin⟩
  have hex : ∃ x : R.carrier, QuotientModule.mk (dicksonRadical R).toSubmodule x = q₀.1 ∧ ¬ (dicksonRadical R).mem x := by
    obtain ⟨x, hx⟩ := Quot.exists_rep q₀.1
    refine ⟨x, hx, fun hxD => hq₀ (Subtype.ext (by
      rw [← hx]; exact QuotientModule.sound_zero (dicksonRadical R).toSubmodule hxD))⟩
  obtain ⟨x, hx_eq, hx_notD⟩ := hex
  have hexK : ∃ K : LeftIdeal R, HasZeroSocle (QuotientModule.toLModule K) ∧ ¬ K.mem x := by
    apply Classical.byContradiction; intro hno
    apply hx_notD; intro K hK
    exact Classical.byContradiction (fun hnot => hno ⟨K, hK, hnot⟩)
  obtain ⟨K, hK_zs, hx_notK⟩ := hexK
  let projK : LinMap S.toLModule (QuotientModule.toLModule K) := {
    toFun := fun y => Quot.lift (QuotientModule.mk K) (fun a b hab =>
      QuotientModule.sound K (hab K hK_zs)) y.1
    map_add := fun y₁ y₂ => by
      rcases y₁ with ⟨q₁, _⟩; rcases y₂ with ⟨q₂, _⟩
      induction q₁ using Quot.ind with | _ a =>
      induction q₂ using Quot.ind with | _ b => rfl
    map_smul := fun r y => by
      rcases y with ⟨q, _⟩
      induction q using Quot.ind with | _ a => rfl
  }
  let kerP : Submodule S.toLModule := {
    mem := fun y => projK.toFun y = QuotientModule.mk K R.zero
    zero_mem := projK.map_zero
    add_mem := fun h1 h2 => by change projK.toFun _ = _; rw [projK.map_add, h1, h2]; exact (QuotientModule.toLModule K).add_zero _
    neg_mem := fun h => by change projK.toFun _ = _; rw [projK.map_neg, h]; exact (QuotientModule.toLModule K).neg_zero
    smul_mem := fun r {_} h => by change projK.toFun _ = _; rw [projK.map_smul, h]; exact (QuotientModule.toLModule K).smul_zero r
  }
  have hq0_notker : ¬ kerP.mem q₀ := by
    intro hk
    have h1 : projK.toFun q₀ = QuotientModule.mk K x := by
      rcases q₀ with ⟨q₀v, _⟩
      have hx_eq' : QuotientModule.mk (dicksonRadical R).toSubmodule x = q₀v := hx_eq
      change Quot.lift (QuotientModule.mk K) _ q₀v = QuotientModule.mk K x
      rw [← hx_eq']; rfl
    have hk' : projK.toFun q₀ = QuotientModule.mk K R.zero := hk
    rw [h1] at hk'
    exact hx_notK (QuotientModule.exact_zero K hk')
  have hproj_inj : ∀ y₁ y₂, projK.toFun y₁ = projK.toFun y₂ → y₁ = y₂ := by
    cases hSmin kerP with
    | inl h0 =>
      intro y₁ y₂ hy
      have hsub : kerP.mem (S.toLModule.sub y₁ y₂) := by
        change projK.toFun (S.toLModule.sub y₁ y₂) = _; rw [projK.map_sub, hy]; exact (QuotientModule.toLModule K).add_neg _
      exact S.toLModule.sub_eq_zero.mp (h0 _ hsub)
    | inr hall => exact absurd (hall q₀) hq0_notker
  exact not_hasZeroSocle_of_simple_emb ⟨⟨q₀, hq₀⟩, hSmin⟩ projK hproj_inj hK_zs

/-- Every module with zero socle is annihilated by `τ_D(R)`. -/
theorem dicksonRadical_kills_zeroSocle {R : Ring.{u}} {M : LModule R} (hM : HasZeroSocle M) :
    ∀ r, (dicksonRadical R).mem r → ∀ x : M.carrier, M.smul r x = M.zero := by
  intro r hr x
  -- R / ann(x) embeds into M, so Soc(R / ann(x)) = 0, hence τ_D(R) ⊆ ann(x)!
  let I := leftAnn M x
  let emb : LinMap (QuotientModule.toLModule I) M := {
    toFun := Quot.lift (fun a => M.smul a x) (fun a b hab => by
      apply M.sub_eq_zero.mp
      have heq : M.sub (M.smul a x) (M.smul b x) = M.smul (R.sub a b) x := by
        unfold LModule.sub Ring.sub; rw [M.add_smul, M.neg_smul]
      rw [heq]; exact hab)
    map_add := fun q₁ q₂ => by
      induction q₁ using Quot.ind with | _ a =>
      induction q₂ using Quot.ind with | _ b => exact M.add_smul a b x
    map_smul := fun s q => by
      induction q using Quot.ind with | _ a => exact M.mul_smul s a x
  }
  have hemb_inj : ∀ q₁ q₂, emb.toFun q₁ = emb.toFun q₂ → q₁ = q₂ := by
    intro q₁ q₂ h
    induction q₁ using Quot.ind with | _ a =>
    induction q₂ using Quot.ind with | _ b =>
    apply QuotientModule.sound
    change M.smul (R.sub a b) x = M.zero
    unfold Ring.sub; rw [M.add_smul, M.neg_smul]
    exact M.sub_eq_zero.mpr h
  exact hr I (hasZeroSocle_of_emb emb hemb_inj hM)

/-- For any `(R/τ_D(R))`-module `M`, `Soc_R(M) = 0 ↔ Soc_{R/τ_D(R)}(M) = 0`. -/
theorem hasZeroSocle_restrict_iff {R : Ring.{u}} (I : TwoSidedIdeal R)
    (M : LModule (QuotientRing.toRing I)) :
    HasZeroSocle (QuotientRing.restrictLModule I M) ↔ HasZeroSocle M := by
  -- Submodules of M over R and over R/I are identical!
  have sub_biject : ∀ (S : Submodule M),
      ∃ S' : Submodule (QuotientRing.restrictLModule I M), ∀ x, S'.mem x ↔ S.mem x := fun S =>
    ⟨{ mem := S.mem, zero_mem := S.zero_mem, add_mem := S.add_mem, neg_mem := S.neg_mem,
       smul_mem := fun r {_} hx => S.smul_mem (QuotientRing.mk I r) hx }, fun _ => Iff.rfl⟩
  have sub_biject_rev : ∀ (S : Submodule (QuotientRing.restrictLModule I M)),
      ∃ S' : Submodule M, ∀ x, S'.mem x ↔ S.mem x := fun S =>
    ⟨{ mem := S.mem, zero_mem := S.zero_mem, add_mem := S.add_mem, neg_mem := S.neg_mem,
       smul_mem := fun q {_} hx => by
         induction q using Quot.ind with | _ r => exact S.smul_mem r hx }, fun _ => Iff.rfl⟩
  constructor
  · intro hMR S ⟨⟨x₀, hx₀⟩, hSmin⟩
    obtain ⟨S', hS'⟩ := sub_biject S
    apply hMR S'
    refine ⟨⟨⟨x₀.1, (hS' x₀.1).mpr x₀.2⟩, fun h0 => hx₀ (Subtype.ext (congrArg (fun z : S'.toLModule.carrier => z.1) h0))⟩, ?_⟩
    intro K
    let K' : Submodule S.toLModule := {
      mem := fun x => K.mem ⟨x.1, (hS' x.1).mpr x.2⟩
      zero_mem := K.zero_mem
      add_mem := fun h1 h2 => K.add_mem h1 h2
      neg_mem := fun h => K.neg_mem h
      smul_mem := fun q {_} h => by
        induction q using Quot.ind with | _ r => exact K.smul_mem r h
    }
    cases hSmin K' with
    | inl h0 =>
      left; intro x hx
      have h1 := h0 ⟨x.1, (hS' x.1).mp x.2⟩ hx
      exact Subtype.ext (congrArg (fun z : S.toLModule.carrier => z.1) h1)
    | inr ha => exact Or.inr (fun x => ha ⟨x.1, (hS' x.1).mp x.2⟩)
  · intro hMQ S ⟨⟨x₀, hx₀⟩, hSmin⟩
    obtain ⟨S', hS'⟩ := sub_biject_rev S
    apply hMQ S'
    refine ⟨⟨⟨x₀.1, (hS' x₀.1).mpr x₀.2⟩, fun h0 => hx₀ (Subtype.ext (congrArg (fun z : S'.toLModule.carrier => z.1) h0))⟩, ?_⟩
    intro K
    let K' : Submodule S.toLModule := {
      mem := fun x => K.mem ⟨x.1, (hS' x.1).mpr x.2⟩
      zero_mem := K.zero_mem
      add_mem := fun h1 h2 => K.add_mem h1 h2
      neg_mem := fun h => K.neg_mem h
      smul_mem := fun r {_} h => K.smul_mem (QuotientRing.mk I r) h
    }
    cases hSmin K' with
    | inl h0 =>
      left; intro x hx
      have h1 := h0 ⟨x.1, (hS' x.1).mp x.2⟩ hx
      exact Subtype.ext (congrArg (fun z : S.toLModule.carrier => z.1) h1)
    | inr ha => exact Or.inr (fun x => ha ⟨x.1, (hS' x.1).mp x.2⟩)

/-- A ring `R` is Dickson `τ_D`-Prüfer if every left `R`-module with zero socle is flat. -/
def IsDicksonPrufer (R : Ring.{u}) : Prop :=
  ∀ M : LModule R, HasZeroSocle M → IsFlat M

/-- Theorem 3a (Dickson `τ_D`-Prüfer Characterization — Injective Form):
    For any associative unital ring `R`, letting `R̄ = R / τ_D(R)`, `R` is `τ_D`-Prüfer iff
    `R̄` is flat as a left `R`-module, `w.gl.dim(R̄) ≤ 1`, and every socle-free injective
    left `R̄`-module is flat over `R̄`. -/
theorem dickson_prufer_iff_injective (R : Ring.{u}) :
    IsDicksonPrufer R ↔
    IsFlat (QuotientModule.toLModule (dicksonRadical R).toSubmodule) ∧
    WeakGlDimLeOne (QuotientRing.toRing (dicksonRadical R)) ∧
    (∀ E : LModule (QuotientRing.toRing (dicksonRadical R)),
      IsInjective E → HasZeroSocle E → IsFlat E) := by
  let I := dicksonRadical R
  let Rbar := QuotientRing.toRing I
  have hRbar_zs : HasZeroSocle Rbar.selfLModule :=
    (hasZeroSocle_restrict_iff I Rbar.selfLModule).mp (quot_dicksonRadical_zeroSocle R)
  constructor
  · intro hD
    have hRbar_flat : IsFlat (QuotientModule.toLModule I.toSubmodule) :=
      hD _ (quot_dicksonRadical_zeroSocle R)
    have hDbar : IsDicksonPrufer Rbar := fun M hM =>
      restrict_flat_implies_quot_flat I M (hD _ ((hasZeroSocle_restrict_iff I M).mpr hM))
    refine ⟨hRbar_flat, ?_, fun E _ hEzs => hDbar E hEzs⟩
    intro J
    exact hDbar J.toLModule (hasZeroSocle_of_emb J.incl (fun _ _ h => Subtype.ext h) hRbar_zs)
  · rintro ⟨hRbar_flat, hWbar, hInjFlat⟩ M hM
    have hkill := dicksonRadical_kills_zeroSocle hM
    let Mbar := QuotientRing.liftLModule I M hkill
    have hMbar_zs : HasZeroSocle Mbar := (hasZeroSocle_restrict_iff I Mbar).mp hM
    let EM := injHull Mbar
    have hEM_flat : IsFlat EM.mod := hInjFlat EM.mod EM.isInj (injHull_hasZeroSocle hMbar_zs)
    have hMbar_flat : IsFlat Mbar := isFlat_of_emb hWbar EM.emb EM.emb_inj hEM_flat
    exact quot_flat_implies_restrict_flat I hRbar_flat Mbar hMbar_flat

/-- Theorem 3b (Dickson `τ_D`-Prüfer Characterization — Cyclic Hull & Coherence Form):
    For any associative unital ring `R`, letting `R̄ = R / τ_D(R)`, `R` is `τ_D`-Prüfer iff
    `R̄` is flat as a left `R`-module, `w.gl.dim(R̄) ≤ 1`, `R̄` is right coherent, and
    `E(R̄/K)` is flat over `R̄` for every left ideal `K` of `R̄` with `Soc(R̄/K) = 0`. -/
theorem dickson_prufer_iff (R : Ring.{u}) :
    IsDicksonPrufer R ↔
    IsFlat (QuotientModule.toLModule (dicksonRadical R).toSubmodule) ∧
    WeakGlDimLeOne (QuotientRing.toRing (dicksonRadical R)) ∧
    RightCoherent (QuotientRing.toRing (dicksonRadical R)) ∧
    (∀ K : LeftIdeal (QuotientRing.toRing (dicksonRadical R)),
      HasZeroSocle (QuotientModule.toLModule K) →
      IsFlat (injHull (QuotientModule.toLModule K)).mod) := by
  let I := dicksonRadical R
  let Rbar := QuotientRing.toRing I
  have hRbar_zs : HasZeroSocle Rbar.selfLModule :=
    (hasZeroSocle_restrict_iff I Rbar.selfLModule).mp (quot_dicksonRadical_zeroSocle R)
  constructor
  · intro hD
    have hRbar_flat : IsFlat (QuotientModule.toLModule I.toSubmodule) :=
      hD _ (quot_dicksonRadical_zeroSocle R)
    have hDbar : IsDicksonPrufer Rbar := fun M hM =>
      restrict_flat_implies_quot_flat I M (hD _ ((hasZeroSocle_restrict_iff I M).mpr hM))
    refine ⟨hRbar_flat, ?_, ?_, ?_⟩
    · intro J
      exact hDbar J.toLModule (hasZeroSocle_of_emb J.incl (fun _ _ h => Subtype.ext h) hRbar_zs)
    · apply prod_self_flat_implies_rightCoherent
      intro ι
      exact hDbar _ (hasZeroSocle_prod ι (fun _ => Rbar.selfLModule) (fun _ => hRbar_zs))
    · intro K hK
      exact hDbar _ (injHull_hasZeroSocle hK)
  · rintro ⟨hRbar_flat, hWbar, hCbar, hHullFlat⟩
    apply (dickson_prufer_iff_injective R).mpr
    refine ⟨hRbar_flat, hWbar, ?_⟩
    intro E _ hEzs
    -- Embed E into ∏_{x : E} E(R̄ / ann(x))!
    let F : E.carrier → LModule Rbar := fun x => (injHull (QuotientModule.toLModule (leftAnn E x))).mod
    have hF_flat : ∀ x : E.carrier, IsFlat (F x) := by
      intro x
      let K := leftAnn E x
      let embK : LinMap (QuotientModule.toLModule K) E := {
        toFun := Quot.lift (fun a => E.smul a x) (fun a b hab => by
          apply E.sub_eq_zero.mp
          have heq : E.sub (E.smul a x) (E.smul b x) = E.smul (Rbar.sub a b) x := by
            unfold LModule.sub Ring.sub; rw [E.add_smul, E.neg_smul]
          rw [heq]; exact hab)
        map_add := fun q₁ q₂ => by
          induction q₁ using Quot.ind with | _ a =>
          induction q₂ using Quot.ind with | _ b => exact E.add_smul a b x
        map_smul := fun s q => by
          induction q using Quot.ind with | _ a => exact E.mul_smul s a x
      }
      have hembK_inj : ∀ q₁ q₂, embK.toFun q₁ = embK.toFun q₂ → q₁ = q₂ := by
        intro q₁ q₂ h
        induction q₁ using Quot.ind with | _ a =>
        induction q₂ using Quot.ind with | _ b =>
        apply QuotientModule.sound
        change E.smul (Rbar.sub a b) x = E.zero
        unfold Ring.sub; rw [E.add_smul, E.neg_smul]
        exact E.sub_eq_zero.mpr h
      exact hHullFlat K (hasZeroSocle_of_emb embK hembK_inj hEzs)
    -- For each x : E, extend R̄x ≅ R̄/ann(x) ↪ E(R̄/ann(x)) to a map f_x : E → E(R̄/ann(x))
    have hfx : ∀ x : E.carrier, ∃ f : LinMap E (F x),
        f.toFun x = (injHull (QuotientModule.toLModule (leftAnn E x))).emb.toFun
                      (QuotientModule.mk (leftAnn E x) Rbar.one) := by
      intro x
      let K := leftAnn E x
      let EK := injHull (QuotientModule.toLModule K)
      let Rx : Submodule E := {
        mem := fun y => ∃ r : Rbar.carrier, y = E.smul r x
        zero_mem := ⟨Rbar.zero, (E.zero_smul x).symm⟩
        add_mem := fun ⟨r₁, h1⟩ ⟨r₂, h2⟩ => ⟨Rbar.add r₁ r₂, by rw [h1, h2, E.add_smul]⟩
        neg_mem := fun ⟨r, h⟩ => ⟨Rbar.neg r, by rw [h, E.neg_smul]⟩
        smul_mem := fun s {_} ⟨r, h⟩ => ⟨Rbar.mul s r, by rw [h, E.mul_smul]⟩
      }
      let g : LinMap Rx.toLModule EK.mod := {
        toFun := fun y => EK.emb.toFun (QuotientModule.mk K (Classical.choose y.2))
        map_add := fun y₁ y₂ => by
          rw [← EK.emb.map_add]; congr 1
          apply QuotientModule.sound
          change E.smul (Rbar.sub _ _) x = E.zero
          unfold Ring.sub; rw [E.add_smul, E.neg_smul, ← Classical.choose_spec (Rx.toLModule.add y₁ y₂).2,
              E.add_smul, ← Classical.choose_spec y₁.2, ← Classical.choose_spec y₂.2]
          exact E.add_neg _
        map_smul := fun s y => by
          rw [← EK.emb.map_smul]; congr 1
          apply QuotientModule.sound
          change E.smul (Rbar.sub _ _) x = E.zero
          unfold Ring.sub; rw [E.add_smul, E.neg_smul, ← Classical.choose_spec (Rx.toLModule.smul s y).2,
              E.mul_smul, ← Classical.choose_spec y.2]
          exact E.add_neg _
      }
      obtain ⟨f, hf⟩ := EK.isInj Rx.toLModule E Rx.incl (fun _ _ h => Subtype.ext h) g
      refine ⟨f, ?_⟩
      have hxRx : Rx.mem x := ⟨Rbar.one, (E.one_smul x).symm⟩
      have h1 := hf ⟨x, hxRx⟩
      change f.toFun x = EK.emb.toFun (QuotientModule.mk K (Classical.choose hxRx)) at h1
      rw [h1]; congr 1
      apply QuotientModule.sound
      show E.smul (Rbar.add (Classical.choose hxRx) (Rbar.neg Rbar.one)) x = E.zero
      rw [E.add_smul, E.neg_smul, ← Classical.choose_spec hxRx, E.one_smul]
      exact E.add_neg x
    let P := DirectProduct Rbar E.carrier F
    let embP : LinMap E P := {
      toFun := fun y x => (Classical.choose (hfx x)).toFun y
      map_add := fun y₁ y₂ => funext (fun x => (Classical.choose (hfx x)).map_add y₁ y₂)
      map_smul := fun r y => funext (fun x => (Classical.choose (hfx x)).map_smul r y)
    }
    have hembP_inj : ∀ y₁ y₂, embP.toFun y₁ = embP.toFun y₂ → y₁ = y₂ := by
      intro y₁ y₂ h
      apply Classical.byContradiction; intro hne
      let d := E.sub y₁ y₂
      have hd_ne : d ≠ E.zero := fun h0 => hne (E.sub_eq_zero.mp h0)
      have h0 : (Classical.choose (hfx d)).toFun d = (F d).zero := by
        have hfd : (Classical.choose (hfx d)).toFun y₁ = (Classical.choose (hfx d)).toFun y₂ := congrFun h d
        rw [(Classical.choose (hfx d)).map_sub, hfd]; exact (F d).add_neg _
      rw [Classical.choose_spec (hfx d)] at h0
      let EK := injHull (QuotientModule.toLModule (leftAnn E d))
      have h1 : QuotientModule.mk (leftAnn E d) Rbar.one = QuotientModule.mk (leftAnn E d) Rbar.zero :=
        EK.emb_inj _ _ (h0.trans EK.emb.map_zero.symm)
      have h2 := QuotientModule.exact_zero (leftAnn E d) h1
      have h3 : E.smul Rbar.one d = E.zero := h2
      rw [E.one_smul] at h3
      exact hd_ne h3
    have hP_flat : IsFlat P := rightCoherent_implies_prod_flat hCbar E.carrier F hF_flat
    exact isFlat_of_emb hWbar embP hembP_inj hP_flat

/-- If `Soc(R) = 0`, then every nonsingular left `R`-module has zero socle,
    hence `τ_D`-Prüfer implies `τ_G`-Prüfer. -/
theorem zero_socle_dickson_implies_goldie (R : Ring.{u}) (hR : HasZeroSocle R.selfLModule)
    (hD : IsDicksonPrufer R) : IsGoldiePrufer R := by
  intro M hM
  apply hD M
  intro S ⟨⟨x₀, hx₀⟩, hSmin⟩
  -- Since M is nonsingular and x₀ ≠ 0, ann(x₀) is NOT essential in R, so ∃ a ≠ 0 with Ra ∩ ann(x₀) = 0!
  -- Wait: if S is simple, then Rx₀ = S, so ann(x₀) is a MAXIMAL left ideal of R!
  -- Any non-essential maximal left ideal I has a nonzero complement K ≤ R with I ∩ K = 0,
  -- so K ≅ R/I ≅ S is a simple left ideal of R, contradicting Soc(R) = 0!
  have hx₀_ne : x₀.1 ≠ M.zero := fun h0 => hx₀ (Subtype.ext h0)
  have hnot_ess : ¬ IsEssentialLeftIdeal R (leftAnn M x₀.1) := fun hess => hx₀_ne (hM x₀.1 hess)
  have hex_a : ∃ a : R.carrier, a ≠ R.zero ∧ ∀ s : R.carrier, R.mul s a ≠ R.zero → M.smul (R.mul s a) x₀.1 ≠ M.zero := by
    apply Classical.byContradiction; intro hno
    apply hnot_ess; intro a ha
    apply Classical.byContradiction; intro hno_s
    apply hno; refine ⟨a, ha, fun s hsne h0 => hno_s ⟨s, hsne, h0⟩⟩
  obtain ⟨a, hane, ha_disj⟩ := hex_a
  -- Map f : Ra → S by r*a ↦ (r*a)•x₀; it's injective! Wait: Ra embeds into S, which is simple!
  -- Since Ra ≠ 0, the image of f is a nonzero submodule of S, hence all of S!
  -- So Ra ≅ S is a simple left ideal of R, contradicting HasZeroSocle R.selfLModule!
  let Ra : LeftIdeal R := {
    mem := fun y => ∃ r : R.carrier, y = R.mul r a
    zero_mem := ⟨R.zero, (R.zero_mul a).symm⟩
    add_mem := fun ⟨r₁, h1⟩ ⟨r₂, h2⟩ => ⟨R.add r₁ r₂, by rw [h1, h2, R.right_distrib]⟩
    neg_mem := fun ⟨r, h⟩ => ⟨R.neg r, by rw [h, R.neg_mul]⟩
    smul_mem := fun s {_} ⟨r, h⟩ => ⟨R.mul s r, by rw [h, R.mul_assoc]⟩
  }
  let f : LinMap Ra.toLModule S.toLModule := {
    toFun := fun y => S.toLModule.smul y.1 x₀
    map_add := fun y₁ y₂ => S.toLModule.add_smul y₁.1 y₂.1 x₀
    map_smul := fun s y => S.toLModule.mul_smul s y.1 x₀
  }
  have hf_inj : ∀ y₁ y₂, f.toFun y₁ = f.toFun y₂ → y₁ = y₂ := by
    intro y₁ y₂ h
    rcases y₁ with ⟨v₁, r₁, hr₁⟩; rcases y₂ with ⟨v₂, r₂, hr₂⟩
    apply Subtype.ext; apply R.sub_eq_zero.mp
    apply Classical.byContradiction; intro hne
    have hdiff : R.sub v₁ v₂ = R.mul (R.sub r₁ r₂) a := by
      rw [hr₁, hr₂]; unfold Ring.sub; rw [R.right_distrib, R.neg_mul]
    rw [hdiff] at hne
    apply ha_disj (R.sub r₁ r₂) hne
    rw [← hdiff]; unfold Ring.sub; rw [M.add_smul, M.neg_smul]
    exact M.sub_eq_zero.mpr (congrArg Subtype.val h)
  -- Image of f is nonzero (contains a•x₀ ≠ 0), so by simplicity of S, f is surjective!
  let imF : Submodule S.toLModule := {
    mem := fun z => ∃ y : Ra.toLModule.carrier, f.toFun y = z
    zero_mem := ⟨Ra.toLModule.zero, f.map_zero⟩
    add_mem := fun ⟨y₁, h1⟩ ⟨y₂, h2⟩ => ⟨Ra.toLModule.add y₁ y₂, by rw [f.map_add, h1, h2]⟩
    neg_mem := fun ⟨y, h⟩ => ⟨Ra.toLModule.neg y, by rw [f.map_neg, h]⟩
    smul_mem := fun s {_} ⟨y, h⟩ => ⟨Ra.toLModule.smul s y, by rw [f.map_smul, h]⟩
  }
  have hf_surj : ∀ z : S.toLModule.carrier, imF.mem z := by
    cases hSmin imF with
    | inl h0 =>
      exfalso
      have ha_mem : Ra.mem a := ⟨R.one, (R.one_mul a).symm⟩
      have hfa0 := h0 _ ⟨⟨a, ha_mem⟩, rfl⟩
      have h1 : M.smul (R.mul R.one a) x₀.1 = M.zero := by
        rw [R.one_mul]; exact congrArg Subtype.val hfa0
      exact ha_disj R.one (by rw [R.one_mul]; exact hane) h1
    | inr ha => exact ha
  -- Therefore Ra is simple, contradicting HasZeroSocle R.selfLModule!
  apply hR Ra
  refine ⟨⟨⟨a, ⟨R.one, (R.one_mul a).symm⟩⟩, fun h0 => hane (congrArg Subtype.val h0)⟩, ?_⟩
  intro K
  let fK : Submodule S.toLModule := {
    mem := fun z => ∃ y : Ra.toLModule.carrier, K.mem y ∧ f.toFun y = z
    zero_mem := ⟨Ra.toLModule.zero, K.zero_mem, f.map_zero⟩
    add_mem := fun ⟨y₁, hk1, h1⟩ ⟨y₂, hk2, h2⟩ => ⟨Ra.toLModule.add y₁ y₂, K.add_mem hk1 hk2, by rw [f.map_add, h1, h2]⟩
    neg_mem := fun ⟨y, hk, h⟩ => ⟨Ra.toLModule.neg y, K.neg_mem hk, by rw [f.map_neg, h]⟩
    smul_mem := fun s {_} ⟨y, hk, h⟩ => ⟨Ra.toLModule.smul s y, K.smul_mem s hk, by rw [f.map_smul, h]⟩
  }
  cases hSmin fK with
  | inl h0 =>
    left; intro y hy
    exact hf_inj y Ra.toLModule.zero ((h0 (f.toFun y) ⟨y, hy, rfl⟩).trans f.map_zero.symm)
  | inr ha =>
    right; intro y
    obtain ⟨y', hy'K, hy'eq⟩ := ha (f.toFun y)
    rw [← hf_inj y' y hy'eq]; exact hy'K

/-- Finite powers `R^d` of `R` are flat. -/
theorem finPower_self_flat (R : Ring.{u}) (d : Nat) : IsFlat (FinPower d R.selfLModule) := by
  intro n r m hsum
  -- Factor each coordinate j : Fin d separately using selfLModule_flat!
  refine ⟨d, fun i j => m i j, fun j k => if k = j then R.one else R.zero, ?_, ?_⟩
  · intro i; funext k
    rw [finSum_eval_finPower (m := d) (M := R.selfLModule) k]
    have h1 : finSum R.selfLModule (fun j : Fin d => R.mul (m i j) (if k = j then R.one else R.zero)) =
        finSum R.selfLModule (fun j : Fin d => if j = k then m i k else R.zero) := by
      apply finSum_congr R.selfLModule; intro j
      by_cases hj : j = k
      · subst hj; simp [R.mul_one]
      · have hj' : k ≠ j := Ne.symm hj; simp [hj, hj', R.mul_zero]
    exact (h1.trans (finSum_single R.selfLModule k (m i k))).symm
  · intro j
    have h1 := congrFun hsum j
    rw [finSum_eval_finPower (m := d) (M := R.selfLModule) j] at h1
    rw [finSumR_eq_finSum]; exact h1

/-- Theorem 4 (Commutative Integral Domain Corollary for Dickson `τ_D`-Prüfer):
    Let `R` be a commutative integral domain that is not a field (`HasZeroSocle R.selfLModule`).
    Then `R` is `τ_D`-Prüfer iff `w.gl.dim(R) ≤ 1` (i.e., `R` is Prüfer) and every proper
    nonzero ideal `I` satisfies `Soc(R/I) ≠ 0`. -/
theorem comm_domain_dickson_prufer_iff (R : Ring.{u})
    (hcomm : ∀ a b, R.mul a b = R.mul b a)
    (hdom : ∀ a b, R.mul a b = R.zero → a = R.zero ∨ b = R.zero)
    (hnotfield : HasZeroSocle R.selfLModule) :
    IsDicksonPrufer R ↔
    WeakGlDimLeOne R ∧
    (∀ I : LeftIdeal R, ¬ I.mem R.one → (∃ x, I.mem x ∧ x ≠ R.zero) →
      ¬ HasZeroSocle (QuotientModule.toLModule I)) := by
  constructor
  · intro hD
    refine ⟨fun I => hD I.toLModule (hasZeroSocle_of_emb I.incl (fun _ _ h => Subtype.ext h) hnotfield), ?_⟩
    intro I hproper ⟨a, haI, hane⟩ hI_zs
    have hflat : IsFlat (QuotientModule.toLModule I) := hD _ hI_zs
    have hrel : finSum (QuotientModule.toLModule I)
        (fun _ : Fin 1 => (QuotientModule.toLModule I).smul a (QuotientModule.mk I R.one)) =
        (QuotientModule.toLModule I).zero := by
      simp only [finSum]
      apply QuotientModule.sound_zero
      change I.mem (R.add R.zero (R.mul a R.one)); rw [R.zero_add, R.mul_one]; exact haI
    obtain ⟨k, c, y, hm, hrc⟩ := hflat 1 (fun _ => a) (fun _ => QuotientModule.mk I R.one) hrel
    have hc0 : ∀ j : Fin k, c ⟨0, Nat.zero_lt_one⟩ j = R.zero := by
      intro j
      have hj := hrc j
      simp only [finSumR, R.zero_add] at hj
      cases hdom a (c ⟨0, Nat.zero_lt_one⟩ j) hj with
      | inl ha0 => exact absurd ha0 hane
      | inr hc => exact hc
    have h1_0 : QuotientModule.mk I R.one = QuotientModule.mk I R.zero := by
      rw [hm ⟨0, Nat.zero_lt_one⟩]
      have hzero : finSum (QuotientModule.toLModule I)
          (fun j : Fin k => (QuotientModule.toLModule I).smul (c ⟨0, Nat.zero_lt_one⟩ j) (y j)) =
          finSum (QuotientModule.toLModule I) (fun _ : Fin k => (QuotientModule.toLModule I).zero) := by
        apply finSum_congr (QuotientModule.toLModule I); intro j
        rw [hc0 j, (QuotientModule.toLModule I).zero_smul]
      rw [hzero, finSum_zero]
    exact hproper (QuotientModule.exact_zero I h1_0)
  · rintro ⟨hW, hSoc⟩ M hM
    -- Step 1: M is classically torsion-free (a • x = 0 → a = 0 ∨ x = 0)
    have htf : ∀ (a : R.carrier) (x : M.carrier), M.smul a x = M.zero → a = R.zero ∨ x = M.zero := by
      intro a x hax
      by_cases ha0 : a = R.zero
      · exact Or.inl ha0
      · by_cases hx0 : x = M.zero
        · exact Or.inr hx0
        · exfalso
          let I := leftAnn M x
          have hproper : ¬ I.mem R.one := fun h1 => hx0 (by
            have h1' : M.smul R.one x = M.zero := h1; rw [M.one_smul] at h1'; exact h1')
          have hne : ∃ y, I.mem y ∧ y ≠ R.zero := ⟨a, hax, ha0⟩
          apply hSoc I hproper hne
          let emb : LinMap (QuotientModule.toLModule I) M := {
            toFun := Quot.lift (fun r => M.smul r x) (fun r₁ r₂ hr => by
              apply M.sub_eq_zero.mp
              have heq : M.sub (M.smul r₁ x) (M.smul r₂ x) = M.smul (R.sub r₁ r₂) x := by
                unfold LModule.sub Ring.sub; rw [M.add_smul, M.neg_smul]
              rw [heq]; exact hr)
            map_add := fun q₁ q₂ => by
              induction q₁ using Quot.ind with | _ r₁ =>
              induction q₂ using Quot.ind with | _ r₂ => exact M.add_smul r₁ r₂ x
            map_smul := fun s q => by
              induction q using Quot.ind with | _ r => exact M.mul_smul s r x
          }
          have hemb_inj : ∀ q₁ q₂, emb.toFun q₁ = emb.toFun q₂ → q₁ = q₂ := by
            intro q₁ q₂ h
            induction q₁ using Quot.ind with | _ r₁ =>
            induction q₂ using Quot.ind with | _ r₂ =>
            apply QuotientModule.sound
            change M.smul (R.sub r₁ r₂) x = M.zero
            unfold Ring.sub; rw [M.add_smul, M.neg_smul]; exact M.sub_eq_zero.mpr h
          exact hasZeroSocle_of_emb emb hemb_inj hM
    -- Step 2: Every finitely generated submodule of M embeds into a finite free module R^d, hence is flat!
    -- Prove by induction on n: for any m : Fin n → M.carrier, the submodule N = span(m) embeds into R^d!
    have hfg_emb : ∀ (n : Nat) (m : Fin n → M.carrier),
        ∃ (d : Nat) (N : Submodule M), (∀ i, N.mem (m i)) ∧
          ∃ f : LinMap N.toLModule (FinPower d R.selfLModule),
            ∀ x y, f.toFun x = f.toFun y → x = y := by
      intro n; induction n with
      | zero =>
        intro _
        refine ⟨0, { mem := fun x => x = M.zero, zero_mem := rfl,
                     add_mem := fun h1 h2 => by rw [h1, h2, M.add_zero],
                     neg_mem := fun h => by rw [h, M.neg_zero],
                     smul_mem := fun r {_} h => by rw [h, M.smul_zero] },
                fun i => Fin.elim0 i,
                { toFun := fun _ j => Fin.elim0 j,
                  map_add := fun _ _ => funext (fun j => Fin.elim0 j),
                  map_smul := fun _ _ => funext (fun j => Fin.elim0 j) },
                fun x y _ => Subtype.ext (x.2.trans y.2.symm)⟩
      | succ n ihn =>
        intro m
        obtain ⟨d, N, hNm, f, hf_inj⟩ := ihn (fun i : Fin n => m ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        let x := m ⟨n, Nat.lt_succ_self n⟩
        by_cases hdep : ∃ s : R.carrier, s ≠ R.zero ∧ N.mem (M.smul s x)
        · -- Dependent case: s • x ∈ N with s ≠ 0; N' = N + Rx embeds into R^d via (y + r•x) ↦ f(s•y + r•(s•x))!
          obtain ⟨s, hsne, hsx⟩ := hdep
          let N' : Submodule M := {
            mem := fun z => ∃ y r, N.mem y ∧ z = M.add y (M.smul r x)
            zero_mem := ⟨M.zero, R.zero, N.zero_mem, by rw [M.zero_smul, M.add_zero]⟩
            add_mem := fun ⟨y₁, r₁, hy1, h1⟩ ⟨y₂, r₂, hy2, h2⟩ =>
              ⟨M.add y₁ y₂, R.add r₁ r₂, N.add_mem hy1 hy2, by
                rw [h1, h2, M.add_smul, M.add_assoc, ← M.add_assoc (M.smul r₁ x),
                    M.add_comm (M.smul r₁ x) y₂, M.add_assoc y₂, ← M.add_assoc]⟩
            neg_mem := fun ⟨y, r, hy, h⟩ =>
              ⟨M.neg y, R.neg r, N.neg_mem hy, by rw [h, M.neg_add_rev, M.neg_smul]⟩
            smul_mem := fun a {_} ⟨y, r, hy, h⟩ =>
              ⟨M.smul a y, R.mul a r, N.smul_mem a hy, by rw [h, M.smul_add, M.mul_smul]⟩
          }
          have hsN' : ∀ z : N'.toLModule.carrier, N.mem (M.smul s z.1) := by
            intro ⟨z, y, r, hy, hz⟩
            dsimp only
            rw [hz, M.smul_add, ← M.mul_smul, hcomm s r, M.mul_smul]
            exact N.add_mem (N.smul_mem s hy) (N.smul_mem r hsx)
          let f' : LinMap N'.toLModule (FinPower d R.selfLModule) := {
            toFun := fun z => f.toFun ⟨M.smul s z.1, hsN' z⟩
            map_add := fun z₁ z₂ => by
              have h1 : (⟨M.smul s (M.add z₁.1 z₂.1), hsN' (N'.toLModule.add z₁ z₂)⟩ : N.toLModule.carrier) =
                  N.toLModule.add ⟨M.smul s z₁.1, hsN' z₁⟩ ⟨M.smul s z₂.1, hsN' z₂⟩ :=
                Subtype.ext (M.smul_add s z₁.1 z₂.1)
              exact (congrArg f.toFun h1).trans (f.map_add ⟨M.smul s z₁.1, hsN' z₁⟩ ⟨M.smul s z₂.1, hsN' z₂⟩)
            map_smul := fun a z => by
              have h1 : (⟨M.smul s (M.smul a z.1), hsN' (N'.toLModule.smul a z)⟩ : N.toLModule.carrier) =
                  N.toLModule.smul a ⟨M.smul s z.1, hsN' z⟩ := by
                apply Subtype.ext
                change M.smul s (M.smul a z.1) = M.smul a (M.smul s z.1)
                rw [← M.mul_smul, hcomm s a, M.mul_smul]
              exact (congrArg f.toFun h1).trans (f.map_smul a ⟨M.smul s z.1, hsN' z⟩)
          }
          refine ⟨d, N', ?_, f', ?_⟩
          · intro i
            by_cases hi : i.1 < n
            · refine ⟨m i, R.zero, ?_, by rw [M.zero_smul, M.add_zero]⟩
              have hi' : i = ⟨i.1, Nat.lt_succ_of_lt hi⟩ := Fin.ext rfl
              rw [hi']; exact hNm ⟨i.1, hi⟩
            · have hin : i = ⟨n, Nat.lt_succ_self n⟩ :=
                Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.le_of_not_lt hi))
              rw [hin]; exact ⟨M.zero, R.one, N.zero_mem, by rw [M.zero_add, M.one_smul]⟩
          · intro z₁ z₂ h
            have h1 : M.smul s z₁.1 = M.smul s z₂.1 := congrArg Subtype.val (hf_inj _ _ h)
            have hsub : M.smul s (M.sub z₁.1 z₂.1) = M.zero := by
              rw [M.smul_sub, h1]; exact M.add_neg _
            cases htf s (M.sub z₁.1 z₂.1) hsub with
            | inl hs0 => exact absurd hs0 hsne
            | inr hz0 => exact Subtype.ext (M.sub_eq_zero.mp hz0)
        · -- Independent case: N ∩ Rx = 0; N' = N ⊕ Rx embeds into R^(d + 1)!
          let N' : Submodule M := {
            mem := fun z => ∃ y r, N.mem y ∧ z = M.add y (M.smul r x)
            zero_mem := ⟨M.zero, R.zero, N.zero_mem, by rw [M.zero_smul, M.add_zero]⟩
            add_mem := fun ⟨y₁, r₁, hy1, h1⟩ ⟨y₂, r₂, hy2, h2⟩ =>
              ⟨M.add y₁ y₂, R.add r₁ r₂, N.add_mem hy1 hy2, by
                rw [h1, h2, M.add_smul, M.add_assoc, ← M.add_assoc (M.smul r₁ x),
                    M.add_comm (M.smul r₁ x) y₂, M.add_assoc y₂, ← M.add_assoc]⟩
            neg_mem := fun ⟨y, r, hy, h⟩ =>
              ⟨M.neg y, R.neg r, N.neg_mem hy, by rw [h, M.neg_add_rev, M.neg_smul]⟩
            smul_mem := fun a {_} ⟨y, r, hy, h⟩ =>
              ⟨M.smul a y, R.mul a r, N.smul_mem a hy, by rw [h, M.smul_add, M.mul_smul]⟩
          }
          have huniq : ∀ y₁ r₁ y₂ r₂, N.mem y₁ → N.mem y₂ →
              M.add y₁ (M.smul r₁ x) = M.add y₂ (M.smul r₂ x) → y₁ = y₂ ∧ r₁ = r₂ := by
            intro y₁ r₁ y₂ r₂ hy1 hy2 heq
            have hdiff : M.smul (R.sub r₁ r₂) x = M.sub y₂ y₁ := by
              unfold LModule.sub Ring.sub; rw [M.add_smul, M.neg_smul]
              apply M.add_left_cancel (x := y₁)
              rw [← M.add_assoc, heq]
              have hL : M.add (M.add y₂ (M.smul r₂ x)) (M.neg (M.smul r₂ x)) = y₂ := by
                rw [M.add_assoc, M.add_neg, M.add_zero]
              have hR : M.add y₁ (M.add y₂ (M.neg y₁)) = y₂ := by
                rw [M.add_comm y₂ (M.neg y₁), ← M.add_assoc, M.add_neg, M.zero_add]
              rw [hL, hR]
            have hr0 : R.sub r₁ r₂ = R.zero := Classical.byContradiction (fun hne =>
              hdep ⟨R.sub r₁ r₂, hne, hdiff ▸ N.sub_mem hy2 hy1⟩)
            have hrEq : r₁ = r₂ := R.sub_eq_zero.mp hr0
            rw [hr0, M.zero_smul] at hdiff
            exact ⟨(M.sub_eq_zero.mp hdiff.symm).symm, hrEq⟩
          let getY (z : N'.toLModule.carrier) : N.toLModule.carrier :=
            ⟨Classical.choose z.2, (Classical.choose_spec (Classical.choose_spec z.2)).1⟩
          let getR (z : N'.toLModule.carrier) : R.carrier :=
            Classical.choose (Classical.choose_spec z.2)
          have hget : ∀ z : N'.toLModule.carrier, z.1 = M.add (getY z).1 (M.smul (getR z) x) :=
            fun z => (Classical.choose_spec (Classical.choose_spec z.2)).2
          let f' : LinMap N'.toLModule (FinPower (d + 1) R.selfLModule) := {
            toFun := fun z j => if h : j.1 < d then f.toFun (getY z) ⟨j.1, h⟩ else getR z
            map_add := fun z₁ z₂ => funext (fun j => by
              have hpair := huniq _ _ _ _ (getY (N'.toLModule.add z₁ z₂)).2
                (N.add_mem (getY z₁).2 (getY z₂).2)
                (by
                  rw [← hget (N'.toLModule.add z₁ z₂)]
                  change M.add z₁.1 z₂.1 = _
                  rw [hget z₁, hget z₂, M.add_smul, M.add_assoc, ← M.add_assoc (M.smul (getR z₁) x),
                      M.add_comm (M.smul (getR z₁) x) (getY z₂).1, M.add_assoc (getY z₂).1, ← M.add_assoc])
              by_cases hj : j.1 < d
              · dsimp only [FinPower]; simp only [hj, dite_true]
                have hyEq : getY (N'.toLModule.add z₁ z₂) = N.toLModule.add (getY z₁) (getY z₂) :=
                  Subtype.ext hpair.1
                rw [hyEq, f.map_add]; rfl
              · dsimp only [FinPower]; simp only [hj, dite_false]; exact hpair.2)
            map_smul := fun a z => funext (fun j => by
              have hpair := huniq _ _ _ _ (getY (N'.toLModule.smul a z)).2
                (N.smul_mem a (getY z).2)
                (by
                  rw [← hget (N'.toLModule.smul a z)]
                  change M.smul a z.1 = _
                  rw [hget z, M.smul_add, M.mul_smul])
              by_cases hj : j.1 < d
              · dsimp only [FinPower]; simp only [hj, dite_true]
                have hyEq : getY (N'.toLModule.smul a z) = N.toLModule.smul a (getY z) :=
                  Subtype.ext hpair.1
                rw [hyEq, f.map_smul]; rfl
              · dsimp only [FinPower]; simp only [hj, dite_false]; exact hpair.2)
          }
          refine ⟨d + 1, N', ?_, f', ?_⟩
          · intro i
            by_cases hi : i.1 < n
            · refine ⟨m i, R.zero, ?_, by rw [M.zero_smul, M.add_zero]⟩
              have hi' : i = ⟨i.1, Nat.lt_succ_of_lt hi⟩ := Fin.ext rfl
              rw [hi']; exact hNm ⟨i.1, hi⟩
            · have hin : i = ⟨n, Nat.lt_succ_self n⟩ :=
                Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.le_of_not_lt hi))
              rw [hin]; exact ⟨M.zero, R.one, N.zero_mem, by rw [M.zero_add, M.one_smul]⟩
          · intro z₁ z₂ h
            have hfEq : f.toFun (getY z₁) = f.toFun (getY z₂) := funext (fun j => by
              have hj := congrFun h ⟨j.1, Nat.lt_succ_of_lt j.2⟩
              simp only [f', j.2, dite_true] at hj; exact hj)
            have hyEq : getY z₁ = getY z₂ := hf_inj _ _ hfEq
            have hrEq : getR z₁ = getR z₂ := by
              have hj := congrFun h ⟨d, Nat.lt_succ_self d⟩
              have hnot : ¬ (d < d) := Nat.lt_irrefl d
              simp only [f', hnot, dite_false] at hj; exact hj
            apply Subtype.ext; rw [hget z₁, hget z₂, hyEq, hrEq]
    -- Step 3: Prove M is flat!
    intro n r m hsum
    obtain ⟨d, N, hNm, f, hf_inj⟩ := hfg_emb n m
    have hN_flat : IsFlat N.toLModule := isFlat_of_emb hW f hf_inj (finPower_self_flat R d)
    have hsumN : finSum N.toLModule (fun i => N.toLModule.smul (r i) ⟨m i, hNm i⟩) = N.toLModule.zero := by
      apply Subtype.ext
      have hval : ∀ {t : Nat} (g : Fin t → N.toLModule.carrier),
          (finSum N.toLModule g).1 = finSum M (fun i => (g i).1) := by
        intro t; induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro g
          change M.add (finSum N.toLModule (fun i : Fin t => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).1 (g ⟨t, Nat.lt_succ_self t⟩).1 = _
          rw [iht]; rfl
      rw [hval]; exact hsum
    obtain ⟨k, a, y, hmN, hra⟩ := hN_flat n r (fun i => ⟨m i, hNm i⟩) hsumN
    refine ⟨k, a, fun j => (y j).1, ?_, hra⟩
    intro i
    have h1 := congrArg Subtype.val (hmN i)
    have hval : ∀ {t : Nat} (g : Fin t → N.toLModule.carrier),
        (finSum N.toLModule g).1 = finSum M (fun j => (g j).1) := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t iht =>
        intro g
        change M.add (finSum N.toLModule (fun j : Fin t => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).1 (g ⟨t, Nat.lt_succ_self t⟩).1 = _
        rw [iht]; rfl
    rw [hval] at h1; exact h1

/-!
================================================================================
SECTION 9: Concrete Separating Examples & Axiom Audit
================================================================================
We construct four concrete associative unital rings demonstrating that all
inclusions and hypotheses in Theorems 1–4 are strict:

1. `F2` (`𝔽₂`): `τ_L`-Prüfer, `τ_G`-Prüfer, and `τ_D`-Prüfer.
2. `ZMod4` (`ℤ/4ℤ`): `τ_G`-Prüfer and `τ_D`-Prüfer (since `Z₂ = τ_D = R`),
   but NOT `τ_L`-Prüfer (the ideal `{0, 2}` is not flat).
   Separates Goldie from Lambek.
3. `CommSqAlg` (9-dimensional `𝔽₂`-algebra of the commutative square quiver
   `1 → 2 → 4`, `1 → 3 → 4` with `ca = db = p`):
   left nonsingular (`Z(R) = 0`), `τ_D`-Prüfer (finite-dimensional / Artinian),
   yet NEITHER `τ_G`-Prüfer NOR `τ_L`-Prüfer (`rad(P₁) = span{a,b,p}` is not flat).
   Separates Dickson from Goldie and Lambek even for left nonsingular rings!
4. `ZTrivZ2` (`ℤ ⋉ ℤ/2ℤ`): the quotient `R / ({0} × ℤ/2ℤ) ≅ ℤ` is nonsingular
   and socle-free as an `R`-module, yet NOT flat over `R`.
   Hence `ZTrivZ2` is NEITHER `τ_G`-Prüfer NOR `τ_D`-Prüfer NOR `τ_L`-Prüfer,
   demonstrating that flatness of `R̄` as a left `R`-module in Theorems 2 and 3
   is strictly necessary.
-/

/-- Helper: every zero module is flat. -/
theorem isFlat_of_all_zero {R : Ring.{u}} {M : LModule R}
    (h0 : ∀ x : M.carrier, x = M.zero) : IsFlat M := by
  intro n _ x _
  refine ⟨0, fun _ j => Fin.elim0 j, fun j => Fin.elim0 j, ?_, ?_⟩
  · intro i; exact h0 (x i)
  · intro j; exact Fin.elim0 j

/-! ### Example 1: `F2` (`𝔽₂`) -/

def F2 : Ring.{0} where
  carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-- Every left `𝔽₂`-module is flat (elementary, choice-free proof). -/
theorem f2_every_module_flat (M : LModule F2) : IsFlat M := by
  have hchar2 : ∀ x : M.carrier, M.add x x = M.zero := by
    intro x
    have h1 : M.add (M.smul F2.one x) (M.smul F2.one x) = M.smul (F2.add F2.one F2.one) x :=
      (M.add_smul F2.one F2.one x).symm
    rw [M.one_smul] at h1
    have h11 : F2.add F2.one F2.one = F2.zero := rfl
    rw [h11, M.zero_smul] at h1; exact h1
  intro n a x hsum
  by_cases hex : ∃ i₀ : Fin n, a i₀ = F2.one
  · obtain ⟨i₀, hi₀⟩ := hex
    let c : Fin n → Fin n → F2.carrier := fun i j =>
      if i = i₀ then (if j = i₀ then F2.zero else a j)
      else (if j = i then F2.one else F2.zero)
    let y : Fin n → M.carrier := fun j => if j = i₀ then M.zero else x j
    refine ⟨n, c, y, ?_, ?_⟩
    · intro i
      by_cases hi : i = i₀
      · rw [hi]
        have hstep : finSum M (fun j : Fin n => M.smul (c i₀ j) (y j)) =
            finSum M (fun j : Fin n => if j = i₀ then M.zero else M.smul (a j) (x j)) := by
          apply finSum_congr M; intro j
          by_cases hj : j = i₀
          · simp only [c, y, hj, ite_true, M.zero_smul]
          · simp only [c, y, hj, ite_true, ite_false]
        rw [hstep]
        have hsplit : finSum M (fun j : Fin n => M.smul (a j) (x j)) =
            M.add (finSum M (fun j : Fin n => if j = i₀ then M.zero else M.smul (a j) (x j)))
                  (M.smul (a i₀) (x i₀)) := by
          have h1 : finSum M (fun j : Fin n => M.smul (a j) (x j)) =
              finSum M (fun j : Fin n => M.add
                (if j = i₀ then M.zero else M.smul (a j) (x j))
                (if j = i₀ then M.smul (a i₀) (x i₀) else M.zero)) := by
            apply finSum_congr M; intro j
            by_cases hj : j = i₀
            · rw [hj]; simp only [ite_true, M.zero_add]
            · simp only [hj, ite_false, M.add_zero]
          rw [h1, finSum_add M, finSum_single M i₀ (M.smul (a i₀) (x i₀))]
        rw [hi₀, M.one_smul, hsum] at hsplit
        have h2 : M.add (finSum M (fun j : Fin n => if j = i₀ then M.zero else M.smul (a j) (x j)))
                        (x i₀) = M.zero := hsplit.symm
        calc x i₀ = M.add M.zero (x i₀) := (M.zero_add _).symm
          _ = M.add (M.add (finSum M (fun j : Fin n => if j = i₀ then M.zero else M.smul (a j) (x j))) (x i₀)) (x i₀) := by rw [h2]
          _ = M.add (finSum M (fun j : Fin n => if j = i₀ then M.zero else M.smul (a j) (x j))) (M.add (x i₀) (x i₀)) := M.add_assoc _ _ _
          _ = M.add (finSum M (fun j : Fin n => if j = i₀ then M.zero else M.smul (a j) (x j))) M.zero := by rw [hchar2]
          _ = finSum M (fun j : Fin n => if j = i₀ then M.zero else M.smul (a j) (x j)) := M.add_zero _
      · have hstep : finSum M (fun j : Fin n => M.smul (c i j) (y j)) =
            finSum M (fun j : Fin n => if j = i then x i else M.zero) := by
          apply finSum_congr M; intro j
          by_cases hj : j = i
          · rw [hj]; simp only [c, y, hi, ite_false, ite_true, M.one_smul]
          · simp only [c, hi, hj, ite_false, M.zero_smul]
        rw [hstep, finSum_single M i (x i)]
    · intro j
      rw [finSumR_eq_finSum]
      by_cases hj : j = i₀
      · rw [hj]
        have h0 : finSum F2.selfLModule (fun i : Fin n => F2.mul (a i) (c i i₀)) =
            finSum F2.selfLModule (fun _ : Fin n => F2.zero) := by
          apply finSum_congr F2.selfLModule; intro i
          by_cases hi : i = i₀
          · simp only [c, hi, ite_true]; exact F2.mul_zero _
          · have hne : i₀ ≠ i := Ne.symm hi
            simp only [c, hi, hne, ite_false]; exact F2.mul_zero _
        rw [h0, finSum_zero F2.selfLModule]
      · have h1 : finSum F2.selfLModule (fun i : Fin n => F2.mul (a i) (c i j)) =
            finSum F2.selfLModule (fun i : Fin n =>
              F2.add (if i = i₀ then a j else F2.zero) (if i = j then a j else F2.zero)) := by
          apply finSum_congr F2.selfLModule; intro i
          by_cases hi1 : i = i₀
          · have hne : i₀ ≠ j := Ne.symm hj
            rw [hi1]; simp only [c, hi₀, hj, hne, ite_true, ite_false]
            rw [F2.one_mul, F2.add_zero]
          · by_cases hi2 : i = j
            · rw [hi2]; simp only [c, hj, ite_false, ite_true]
              rw [F2.mul_one, F2.zero_add]
            · have hne : j ≠ i := Ne.symm hi2
              simp only [c, hi1, hi2, hne, ite_false]
              rw [F2.mul_zero, F2.zero_add]
        rw [h1, finSum_add F2.selfLModule, finSum_single F2.selfLModule i₀ (a j),
            finSum_single F2.selfLModule j (a j)]
        change xor (a j) (a j) = false
        exact Bool.xor_self (a j)
  · -- All a i = F2.zero
    refine ⟨n, fun i j => if j = i then F2.one else F2.zero, x, ?_, ?_⟩
    · intro i
      have h1 : finSum M (fun j : Fin n => M.smul (if j = i then F2.one else F2.zero) (x j)) =
          finSum M (fun j : Fin n => if j = i then x i else M.zero) := by
        apply finSum_congr M; intro j
        by_cases hj : j = i
        · rw [hj]; simp only [ite_true, M.one_smul]
        · simp only [hj, ite_false, M.zero_smul]
      rw [h1, finSum_single M i (x i)]
    · intro j
      rw [finSumR_eq_finSum]
      have h0 : finSum F2.selfLModule (fun i : Fin n => F2.mul (a i) (if j = i then F2.one else F2.zero)) =
          finSum F2.selfLModule (fun _ : Fin n => F2.zero) := by
        apply finSum_congr F2.selfLModule; intro i
        have hai : a i = F2.zero := by
          cases h : a i with
          | false => rfl
          | true => exact absurd ⟨i, h⟩ hex
        rw [hai]; exact F2.zero_mul _
      rw [h0, finSum_zero F2.selfLModule]

theorem f2_lambek_prufer : IsLambekPrufer F2 := fun M _ => f2_every_module_flat M
theorem f2_goldie_prufer : IsGoldiePrufer F2 := fun M _ => f2_every_module_flat M
theorem f2_dickson_prufer : IsDicksonPrufer F2 := fun M _ => f2_every_module_flat M

/-! ### Example 2: `ZMod4` (`ℤ/4ℤ`) -/

abbrev ZMod4 : Ring.{0} where
  carrier := Fin 4
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add := fun a b => ⟨(a.1 + b.1) % 4, Nat.mod_lt _ (by omega)⟩
  neg := fun a => ⟨(4 - a.1) % 4, Nat.mod_lt _ (by omega)⟩
  mul := fun a b => ⟨(a.1 * b.1) % 4, Nat.mod_lt _ (by omega)⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- `ℤ/4ℤ` is Goldie `τ_G`-Prüfer (every nonsingular `ℤ/4ℤ`-module is zero). -/
theorem zmod4_goldie_prufer : IsGoldiePrufer ZMod4 := by
  intro M hM
  let two : ZMod4.carrier := ⟨2, by omega⟩
  have htwo_ess : ∀ x : M.carrier, M.smul two x = M.zero → IsEssentialLeftIdeal ZMod4 (leftAnn M x) := by
    intro x h2x ⟨r, hr⟩ hne
    have hr0 : r ≠ 0 := fun h0 => hne (Fin.ext h0)
    match r, hr, hr0 with
    | 1, _, _ =>
      refine ⟨⟨2, by omega⟩, by intro h; have h1 := congrArg Fin.val h; dsimp only at h1; omega, ?_⟩
      change M.smul (ZMod4.mul ⟨2, by omega⟩ ⟨1, _⟩) x = M.zero
      have heq : ZMod4.mul ⟨2, by omega⟩ ⟨1, by omega⟩ = two := by apply Fin.ext; rfl
      rw [heq]; exact h2x
    | 2, _, _ =>
      refine ⟨⟨1, by omega⟩, by intro h; have h1 := congrArg Fin.val h; dsimp only at h1; omega, ?_⟩
      change M.smul (ZMod4.mul ⟨1, by omega⟩ ⟨2, _⟩) x = M.zero
      have heq : ZMod4.mul ⟨1, by omega⟩ ⟨2, by omega⟩ = two := by apply Fin.ext; rfl
      rw [heq]; exact h2x
    | 3, _, _ =>
      refine ⟨⟨2, by omega⟩, by intro h; have h1 := congrArg Fin.val h; dsimp only at h1; omega, ?_⟩
      change M.smul (ZMod4.mul ⟨2, by omega⟩ ⟨3, _⟩) x = M.zero
      have heq : ZMod4.mul ⟨2, by omega⟩ ⟨3, by omega⟩ = two := by apply Fin.ext; change (2 * 3) % 4 = 2; decide
      rw [heq]; exact h2x
  apply isFlat_of_all_zero
  intro x
  have h2x : M.smul two x = M.zero := by
    apply hM (M.smul two x)
    apply htwo_ess (M.smul two x)
    rw [← M.mul_smul]
    have h4 : ZMod4.mul two two = ZMod4.zero := by decide
    rw [h4, M.zero_smul]
  exact hM x (htwo_ess x h2x)

/-- `ℤ/4ℤ` is Dickson `τ_D`-Prüfer (every socle-free `ℤ/4ℤ`-module is zero). -/
theorem zmod4_dickson_prufer : IsDicksonPrufer ZMod4 := by
  intro M hM
  let two : ZMod4.carrier := ⟨2, by omega⟩
  have hsimple_of_two : ∀ y : M.carrier, y ≠ M.zero → M.smul two y = M.zero → False := by
    intro y hy h2y
    let S : Submodule M := {
      mem := fun z => z = M.zero ∨ z = y
      zero_mem := Or.inl rfl
      add_mem := fun h1 h2 => by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · rw [h1, h2]; exact Or.inl (M.add_zero _)
        · rw [h1, h2]; exact Or.inr (M.zero_add _)
        · rw [h1, h2]; exact Or.inr (M.add_zero _)
        · rw [h1, h2]; left
          have h11 : ZMod4.add ZMod4.one ZMod4.one = two := rfl
          rw [← M.one_smul y, ← M.add_smul, h11]; exact h2y
      neg_mem := fun h => by
        rcases h with h | h
        · rw [h]; exact Or.inl M.neg_zero
        · rw [h]; right
          have h3 : ZMod4.neg ZMod4.one = ZMod4.add ZMod4.one two := rfl
          calc M.neg y = M.neg (M.smul ZMod4.one y) := by rw [M.one_smul]
            _ = M.smul (ZMod4.neg ZMod4.one) y := (M.neg_smul _ _).symm
            _ = M.smul (ZMod4.add ZMod4.one two) y := by rw [h3]
            _ = M.add (M.smul ZMod4.one y) (M.smul two y) := M.add_smul _ _ _
            _ = M.add y M.zero := by rw [M.one_smul, h2y]
            _ = y := M.add_zero y
      smul_mem := fun ⟨r, hr⟩ {_} h => by
        rcases h with h | h
        · rw [h]; exact Or.inl (M.smul_zero _)
        · rw [h]
          match r, hr with
          | 0, _ => exact Or.inl (M.zero_smul _)
          | 1, _ => exact Or.inr (M.one_smul _)
          | 2, _ => exact Or.inl h2y
          | 3, _ =>
            right
            have h3 : (⟨3, by omega⟩ : ZMod4.carrier) = ZMod4.add ZMod4.one two := rfl
            rw [h3, M.add_smul, M.one_smul, h2y, M.add_zero]
    }
    apply hM S
    refine ⟨⟨⟨y, Or.inr rfl⟩, fun h0 => hy (congrArg (fun z : S.toLModule.carrier => z.1) h0)⟩, ?_⟩
    intro K
    by_cases hKy : K.mem ⟨y, Or.inr rfl⟩
    · right; intro ⟨z, hz⟩
      rcases hz with rfl | rfl
      · exact K.zero_mem
      · exact hKy
    · left; intro ⟨z, hz⟩ hKz
      rcases hz with rfl | rfl
      · rfl
      · exact absurd hKz hKy
  apply isFlat_of_all_zero
  intro x
  apply Classical.byContradiction; intro hx
  by_cases h2x : M.smul two x = M.zero
  · exact hsimple_of_two x hx h2x
  · apply hsimple_of_two (M.smul two x) h2x
    rw [← M.mul_smul]
    have h4 : ZMod4.mul two two = ZMod4.zero := by decide
    rw [h4, M.zero_smul]

/-- `ℤ/4ℤ` is NOT Lambek `τ_L`-Prüfer (the ideal `{0, 2}` is not flat). -/
theorem zmod4_not_lambek_prufer : ¬ IsLambekPrufer ZMod4 := by
  intro hL
  have hW : WeakGlDimLeOne ZMod4 := (lambek_prufer_iff ZMod4).mp hL |>.1
  let two : ZMod4.carrier := ⟨2, by omega⟩
  let I : LeftIdeal ZMod4 := {
    mem := fun x => x = ZMod4.zero ∨ x = two
    zero_mem := Or.inl rfl
    add_mem := fun h1 h2 => by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide
    neg_mem := fun h => by
      rcases h with h | h <;> rw [h] <;> decide
    smul_mem := fun ⟨r, hr⟩ {_} h => by
      rcases h with h | h
      · rw [h]; left; exact ZMod4.mul_zero _
      · rw [h]
        match r, hr with
        | 0, _ => left; apply Fin.ext; change (0 * 2) % 4 = 0; decide
        | 1, _ => right; apply Fin.ext; change (1 * 2) % 4 = 2; decide
        | 2, _ => left; apply Fin.ext; change (2 * 2) % 4 = 0; decide
        | 3, _ => right; apply Fin.ext; change (3 * 2) % 4 = 2; decide
  }
  have hI_flat : IsFlat I.toLModule := hW I
  have hrel : finSum I.toLModule (fun _ : Fin 1 => I.toLModule.smul two ⟨two, Or.inr rfl⟩) = I.toLModule.zero := by
    apply Subtype.ext; decide
  obtain ⟨k, c, y, hm, hrc⟩ := hI_flat 1 (fun _ => two) (fun _ => ⟨two, Or.inr rfl⟩) hrel
  have hm0 := congrArg (fun z : I.toLModule.carrier => z.1) (hm ⟨0, Nat.zero_lt_one⟩)
  have hval : ∀ {t : Nat} (g : Fin t → I.toLModule.carrier),
      (finSum I.toLModule g).1 = finSum ZMod4.selfLModule (fun j => (g j).1) := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ t iht =>
      intro g
      change ZMod4.add (finSum I.toLModule (fun j : Fin t => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).1 (g ⟨t, Nat.lt_succ_self t⟩).1 = _
      rw [iht]; rfl
  rw [hval] at hm0
  have hterm0 : ∀ j : Fin k, ZMod4.mul (c ⟨0, Nat.zero_lt_one⟩ j) (y j).1 = ZMod4.zero := by
    intro j
    have hj : (0 + 2 * (c ⟨0, Nat.zero_lt_one⟩ j).1 % 4) % 4 = 0 := congrArg Fin.val (hrc j)
    have hv : (c ⟨0, Nat.zero_lt_one⟩ j).1 < 4 := (c ⟨0, Nat.zero_lt_one⟩ j).2
    have hc_even : (c ⟨0, Nat.zero_lt_one⟩ j).1 = 0 ∨ (c ⟨0, Nat.zero_lt_one⟩ j).1 = 2 := by omega
    apply Fin.ext
    rcases (y j).2 with hy0 | hy2
    · rw [hy0]; change ((c ⟨0, Nat.zero_lt_one⟩ j).1 * 0) % 4 = 0; omega
    · rw [hy2]; change ((c ⟨0, Nat.zero_lt_one⟩ j).1 * 2) % 4 = 0; rcases hc_even with hc | hc <;> omega
  have hsum0 : finSum ZMod4.selfLModule (fun j : Fin k => ZMod4.mul (c ⟨0, Nat.zero_lt_one⟩ j) (y j).1) = ZMod4.zero := by
    rw [finSum_congr ZMod4.selfLModule hterm0, finSum_zero ZMod4.selfLModule]
  have hm0' : two = finSum ZMod4.selfLModule (fun j : Fin k => ZMod4.mul (c ⟨0, Nat.zero_lt_one⟩ j) (y j).1) := hm0
  rw [hsum0] at hm0'
  exact absurd hm0' (by decide)

/-! ### Example 3: `CommSqAlg` (9-dimensional `𝔽₂`-algebra of the commutative square quiver) -/

/-- Elements of the 9-dimensional `𝔽₂`-algebra of the commutative square quiver
    `1 → 2 → 4`, `1 → 3 → 4` with relation `ca = db = p`. -/
structure CommSq where
  e1 : Bool
  e2 : Bool
  e3 : Bool
  e4 : Bool
  a  : Bool
  b  : Bool
  c  : Bool
  d  : Bool
  p  : Bool
  deriving DecidableEq

namespace CommSq

def zero : CommSq := ⟨false, false, false, false, false, false, false, false, false⟩
def one  : CommSq := ⟨true, true, true, true, false, false, false, false, false⟩

def add (x y : CommSq) : CommSq :=
  ⟨xor x.e1 y.e1, xor x.e2 y.e2, xor x.e3 y.e3, xor x.e4 y.e4,
   xor x.a y.a, xor x.b y.b, xor x.c y.c, xor x.d y.d, xor x.p y.p⟩

def mul (x y : CommSq) : CommSq :=
  ⟨x.e1 && y.e1,
   x.e2 && y.e2,
   x.e3 && y.e3,
   x.e4 && y.e4,
   xor (x.e2 && y.a) (x.a && y.e1),
   xor (x.e3 && y.b) (x.b && y.e1),
   xor (x.e4 && y.c) (x.c && y.e2),
   xor (x.e4 && y.d) (x.d && y.e3),
   xor (xor (x.e4 && y.p) (x.p && y.e1)) (xor (x.c && y.a) (x.d && y.b))⟩

-- Basis elements
def be1 : CommSq := ⟨true,  false, false, false, false, false, false, false, false⟩
def be2 : CommSq := ⟨false, true,  false, false, false, false, false, false, false⟩
def be3 : CommSq := ⟨false, false, true,  false, false, false, false, false, false⟩
def be4 : CommSq := ⟨false, false, false, true,  false, false, false, false, false⟩
def ba  : CommSq := ⟨false, false, false, false, true,  false, false, false, false⟩
def bb  : CommSq := ⟨false, false, false, false, false, true,  false, false, false⟩
def bc  : CommSq := ⟨false, false, false, false, false, false, true,  false, false⟩
def bd  : CommSq := ⟨false, false, false, false, false, false, false, true,  false⟩
def bp  : CommSq := ⟨false, false, false, false, false, false, false, false, true ⟩

theorem bool_xor_assoc (u v w : Bool) : xor (xor u v) w = xor u (xor v w) := by
  cases u <;> cases v <;> cases w <;> rfl

theorem bool_xor_comm (u v : Bool) : xor u v = xor v u := by
  cases u <;> cases v <;> rfl

theorem bool_and_xor_left (u v w : Bool) : (u && xor v w) = xor (u && v) (u && w) := by
  cases u <;> cases v <;> cases w <;> rfl

theorem bool_and_xor_right (u v w : Bool) : (xor u v && w) = xor (u && w) (v && w) := by
  cases u <;> cases v <;> cases w <;> rfl

theorem bool_and_assoc (u v w : Bool) : ((u && v) && w) = (u && (v && w)) := by
  cases u <;> cases v <;> cases w <;> rfl

theorem bool_xor4_rearrange (u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : Bool) :
    xor (xor (xor u₁ u₂) (xor u₃ u₄)) (xor (xor v₁ v₂) (xor v₃ v₄)) =
    xor (xor (xor u₁ v₁) (xor u₂ v₂)) (xor (xor u₃ v₃) (xor u₄ v₄)) := by
  cases u₁ <;> cases u₂ <;> cases u₃ <;> cases u₄ <;>
  cases v₁ <;> cases v₂ <;> cases v₃ <;> cases v₄ <;> rfl

theorem bool_assoc_p (xe4 xc xd xp ye4 ye2 ye3 ye1 yc yd ya yb yp ze1 za zb zp : Bool) :
    xor (xor ((xe4 && ye4) && zp) (xor (xor (xe4 && yp) (xp && ye1)) (xor (xc && ya) (xd && yb)) && ze1))
        (xor (xor (xe4 && yc) (xc && ye2) && za) (xor (xe4 && yd) (xd && ye3) && zb)) =
    xor (xor (xe4 && xor (xor (ye4 && zp) (yp && ze1)) (xor (yc && za) (yd && zb))) (xp && (ye1 && ze1)))
        (xor (xc && xor (ye2 && za) (ya && ze1)) (xd && xor (ye3 && zb) (yb && ze1))) := by
  simp only [bool_and_xor_left, bool_and_xor_right, bool_and_assoc]
  -- Normalize both sides into flat right-associated xor of 6 terms:
  -- t1 = xe4 && (ye4 && zp), t2 = xe4 && (yp && ze1), t3 = xp && (ye1 && ze1),
  -- t4 = xc && (ya && ze1),  t5 = xd && (yb && ze1),  t6 = xe4 && (yc && za),
  -- t7 = xc && (ye2 && za),  t8 = xe4 && (yd && zb),  t9 = xd && (ye3 && zb).
  generalize (xe4 && (ye4 && zp)) = t1
  generalize (xe4 && (yp && ze1)) = t2
  generalize (xp && (ye1 && ze1)) = t3
  generalize (xc && (ya && ze1)) = t4
  generalize (xd && (yb && ze1)) = t5
  generalize (xe4 && (yc && za)) = t6
  generalize (xc && (ye2 && za)) = t7
  generalize (xe4 && (yd && zb)) = t8
  generalize (xd && (ye3 && zb)) = t9
  cases t1 <;> cases t2 <;> cases t3 <;> cases t4 <;> cases t5 <;>
  cases t6 <;> cases t7 <;> cases t8 <;> cases t9 <;> rfl

theorem ext {x y : CommSq}
    (h1 : x.e1 = y.e1) (h2 : x.e2 = y.e2) (h3 : x.e3 = y.e3) (h4 : x.e4 = y.e4)
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) (hp : x.p = y.p) :
    x = y := by
  cases x; cases y; simp only at *; subst_vars; rfl

end CommSq

abbrev CommSqAlg : Ring.{0} where
  carrier := CommSq
  zero := CommSq.zero
  one := CommSq.one
  add := CommSq.add
  neg := id
  mul := CommSq.mul
  add_assoc := by
    intro x y z; apply CommSq.ext <;> exact CommSq.bool_xor_assoc _ _ _
  add_comm := by
    intro x y; apply CommSq.ext <;> exact CommSq.bool_xor_comm _ _
  zero_add := by
    intro x; apply CommSq.ext <;> simp only [CommSq.add, CommSq.zero, Bool.false_xor]
  add_zero := by
    intro x; apply CommSq.ext <;> simp only [CommSq.add, CommSq.zero, Bool.xor_false]
  add_neg := by
    intro x; apply CommSq.ext <;> simp only [CommSq.add, CommSq.zero, id, Bool.xor_self]
  mul_assoc := by
    intro x y z; apply CommSq.ext
    · exact CommSq.bool_and_assoc _ _ _
    · exact CommSq.bool_and_assoc _ _ _
    · exact CommSq.bool_and_assoc _ _ _
    · exact CommSq.bool_and_assoc _ _ _
    · simp only [CommSq.mul, CommSq.bool_and_xor_left, CommSq.bool_and_xor_right,
                 CommSq.bool_and_assoc, CommSq.bool_xor_assoc]
    · simp only [CommSq.mul, CommSq.bool_and_xor_left, CommSq.bool_and_xor_right,
                 CommSq.bool_and_assoc, CommSq.bool_xor_assoc]
    · simp only [CommSq.mul, CommSq.bool_and_xor_left, CommSq.bool_and_xor_right,
                 CommSq.bool_and_assoc, CommSq.bool_xor_assoc]
    · simp only [CommSq.mul, CommSq.bool_and_xor_left, CommSq.bool_and_xor_right,
                 CommSq.bool_and_assoc, CommSq.bool_xor_assoc]
    · exact CommSq.bool_assoc_p x.e4 x.c x.d x.p y.e4 y.e2 y.e3 y.e1 y.c y.d y.a y.b y.p z.e1 z.a z.b z.p
  one_mul := by
    intro x; apply CommSq.ext <;>
    simp only [CommSq.mul, CommSq.one, Bool.true_and, Bool.false_and, Bool.xor_false]
  mul_one := by
    intro x; apply CommSq.ext <;>
    simp only [CommSq.mul, CommSq.one, Bool.and_true, Bool.and_false, Bool.false_xor, Bool.xor_false]
  left_distrib := by
    intro x y z; apply CommSq.ext
    · exact CommSq.bool_and_xor_left _ _ _
    · exact CommSq.bool_and_xor_left _ _ _
    · exact CommSq.bool_and_xor_left _ _ _
    · exact CommSq.bool_and_xor_left _ _ _
    · simp only [CommSq.mul, CommSq.add, CommSq.bool_and_xor_left]
      generalize (x.e2 && y.a) = u1; generalize (x.e2 && z.a) = u2
      generalize (x.a && y.e1) = v1; generalize (x.a && z.e1) = v2
      cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl
    · simp only [CommSq.mul, CommSq.add, CommSq.bool_and_xor_left]
      generalize (x.e3 && y.b) = u1; generalize (x.e3 && z.b) = u2
      generalize (x.b && y.e1) = v1; generalize (x.b && z.e1) = v2
      cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl
    · simp only [CommSq.mul, CommSq.add, CommSq.bool_and_xor_left]
      generalize (x.e4 && y.c) = u1; generalize (x.e4 && z.c) = u2
      generalize (x.c && y.e2) = v1; generalize (x.c && z.e2) = v2
      cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl
    · simp only [CommSq.mul, CommSq.add, CommSq.bool_and_xor_left]
      generalize (x.e4 && y.d) = u1; generalize (x.e4 && z.d) = u2
      generalize (x.d && y.e3) = v1; generalize (x.d && z.e3) = v2
      cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl
    · simp only [CommSq.mul, CommSq.add, CommSq.bool_and_xor_left]
      exact (CommSq.bool_xor4_rearrange _ _ _ _ _ _ _ _).symm
  right_distrib := by
    intro x y z; apply CommSq.ext
    · exact CommSq.bool_and_xor_right _ _ _
    · exact CommSq.bool_and_xor_right _ _ _
    · exact CommSq.bool_and_xor_right _ _ _
    · exact CommSq.bool_and_xor_right _ _ _
    · simp only [CommSq.mul, CommSq.add, CommSq.bool_and_xor_right]
      generalize (x.e2 && z.a) = u1; generalize (y.e2 && z.a) = u2
      generalize (x.a && z.e1) = v1; generalize (y.a && z.e1) = v2
      cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl
    · simp only [CommSq.mul, CommSq.add, CommSq.bool_and_xor_right]
      generalize (x.e3 && z.b) = u1; generalize (y.e3 && z.b) = u2
      generalize (x.b && z.e1) = v1; generalize (y.b && z.e1) = v2
      cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl
    · simp only [CommSq.mul, CommSq.add, CommSq.bool_and_xor_right]
      generalize (x.e4 && z.c) = u1; generalize (y.e4 && z.c) = u2
      generalize (x.c && z.e2) = v1; generalize (y.c && z.e2) = v2
      cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl
    · simp only [CommSq.mul, CommSq.add, CommSq.bool_and_xor_right]
      generalize (x.e4 && z.d) = u1; generalize (y.e4 && z.d) = u2
      generalize (x.d && z.e3) = v1; generalize (y.d && z.e3) = v2
      cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl
    · simp only [CommSq.mul, CommSq.add, CommSq.bool_and_xor_right]
      exact (CommSq.bool_xor4_rearrange _ _ _ _ _ _ _ _).symm

/-- `CommSqAlg` is Dickson `τ_D`-Prüfer (every socle-free module is zero). -/
theorem commSqAlg_dickson_prufer : IsDicksonPrufer CommSqAlg := by
  intro M hM
  -- Helper: if y ≠ 0 and ∀ r, r•y = 0 ∨ r•y = y, then {0, y} is simple, contradicting hM.
  have hno_2elem : ∀ y : M.carrier, y ≠ M.zero →
      (∀ r : CommSq, M.smul r y = M.zero ∨ M.smul r y = y) → False := by
    intro y hy hact
    have hchar2 : M.add y y = M.zero := by
      have h1 : M.add (M.smul CommSq.one y) (M.smul CommSq.one y) =
          M.smul (CommSqAlg.add CommSq.one CommSq.one) y := (M.add_smul _ _ _).symm
      rw [M.one_smul] at h1
      have h2 : CommSqAlg.add CommSq.one CommSq.one = CommSqAlg.zero := rfl
      rw [h2, M.zero_smul] at h1; exact h1
    let S : Submodule M := {
      mem := fun z => z = M.zero ∨ z = y
      zero_mem := Or.inl rfl
      add_mem := fun h1 h2 => by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · rw [h1, h2]; exact Or.inl (M.add_zero _)
        · rw [h1, h2]; exact Or.inr (M.zero_add _)
        · rw [h1, h2]; exact Or.inr (M.add_zero _)
        · rw [h1, h2]; exact Or.inl hchar2
      neg_mem := fun h => by
        rcases h with h | h
        · rw [h]; exact Or.inl M.neg_zero
        · rw [h]; right
          calc M.neg y = M.add (M.neg y) M.zero := (M.add_zero _).symm
            _ = M.add (M.neg y) (M.add y y) := by rw [← hchar2]
            _ = M.add (M.add (M.neg y) y) y := (M.add_assoc _ _ _).symm
            _ = M.add M.zero y := by rw [M.add_comm (M.neg y) y, M.add_neg]
            _ = y := M.zero_add y
      smul_mem := fun r {_} h => by
        rcases h with h | h
        · rw [h]; exact Or.inl (M.smul_zero _)
        · rw [h]; exact hact r
    }
    apply hM S
    refine ⟨⟨⟨y, Or.inr rfl⟩, fun h0 => hy (congrArg (fun z : S.toLModule.carrier => z.1) h0)⟩, ?_⟩
    intro K
    by_cases hKy : K.mem ⟨y, Or.inr rfl⟩
    · right; intro ⟨z, hz⟩
      rcases hz with rfl | rfl
      · exact K.zero_mem
      · exact hKy
    · left; intro ⟨z, hz⟩ hKz
      rcases hz with rfl | rfl
      · rfl
      · exact absurd hKz hKy
  -- Step 1: e4 kills M
  have he4 : ∀ z : M.carrier, M.smul CommSq.be4 z = M.zero := by
    intro z; apply Classical.byContradiction; intro hne
    apply hno_2elem (M.smul CommSq.be4 z) hne
    intro r; rw [← M.mul_smul]
    cases hre4 : r.e4
    · left
      have h0 : CommSqAlg.mul r CommSq.be4 = CommSqAlg.zero := by
        apply CommSq.ext <;> simp only [CommSq.mul, CommSq.be4, CommSq.zero, hre4,
          Bool.and_false, Bool.and_true, Bool.xor_false]
      rw [h0, M.zero_smul]
    · right
      have h1 : CommSqAlg.mul r CommSq.be4 = CommSq.be4 := by
        apply CommSq.ext <;> simp only [CommSq.mul, CommSq.be4, hre4,
          Bool.and_false, Bool.and_true, Bool.xor_false]
      rw [h1]
  have hc0 : ∀ z : M.carrier, M.smul CommSq.bc z = M.zero := by
    intro z
    have h : CommSq.bc = CommSqAlg.mul CommSq.be4 CommSq.bc := rfl
    rw [h, M.mul_smul]; exact he4 _
  have hd0 : ∀ z : M.carrier, M.smul CommSq.bd z = M.zero := by
    intro z
    have h : CommSq.bd = CommSqAlg.mul CommSq.be4 CommSq.bd := rfl
    rw [h, M.mul_smul]; exact he4 _
  have hp0 : ∀ z : M.carrier, M.smul CommSq.bp z = M.zero := by
    intro z
    have h : CommSq.bp = CommSqAlg.mul CommSq.be4 CommSq.bp := rfl
    rw [h, M.mul_smul]; exact he4 _
  -- Step 2: e2 and e3 kill M
  have he2 : ∀ z : M.carrier, M.smul CommSq.be2 z = M.zero := by
    intro z; apply Classical.byContradiction; intro hne
    apply hno_2elem (M.smul CommSq.be2 z) hne
    intro r; rw [← M.mul_smul]
    have hdecomp : CommSqAlg.mul r CommSq.be2 =
        CommSqAlg.add (if r.e2 then CommSq.be2 else CommSqAlg.zero)
                      (if r.c then CommSq.bc else CommSqAlg.zero) := by
      cases h1 : r.e2 <;> cases h2 : r.c <;>
      (apply CommSq.ext <;> simp [CommSq.mul, CommSq.add, CommSq.be2, CommSq.bc, CommSq.zero, h1, h2])
    rw [hdecomp, M.add_smul]
    have h2 : M.smul (if r.c then CommSq.bc else CommSqAlg.zero) z = M.zero := by
      cases r.c
      · exact M.zero_smul z
      · exact hc0 z
    rw [h2, M.add_zero]
    cases r.e2
    · exact Or.inl (M.zero_smul z)
    · exact Or.inr rfl
  have he3 : ∀ z : M.carrier, M.smul CommSq.be3 z = M.zero := by
    intro z; apply Classical.byContradiction; intro hne
    apply hno_2elem (M.smul CommSq.be3 z) hne
    intro r; rw [← M.mul_smul]
    have hdecomp : CommSqAlg.mul r CommSq.be3 =
        CommSqAlg.add (if r.e3 then CommSq.be3 else CommSqAlg.zero)
                      (if r.d then CommSq.bd else CommSqAlg.zero) := by
      cases h1 : r.e3 <;> cases h2 : r.d <;>
      (apply CommSq.ext <;> simp [CommSq.mul, CommSq.add, CommSq.be3, CommSq.bd, CommSq.zero, h1, h2])
    rw [hdecomp, M.add_smul]
    have h2 : M.smul (if r.d then CommSq.bd else CommSqAlg.zero) z = M.zero := by
      cases r.d
      · exact M.zero_smul z
      · exact hd0 z
    rw [h2, M.add_zero]
    cases r.e3
    · exact Or.inl (M.zero_smul z)
    · exact Or.inr rfl
  have ha0 : ∀ z : M.carrier, M.smul CommSq.ba z = M.zero := by
    intro z
    have h : CommSq.ba = CommSqAlg.mul CommSq.be2 CommSq.ba := rfl
    rw [h, M.mul_smul]; exact he2 _
  have hb0 : ∀ z : M.carrier, M.smul CommSq.bb z = M.zero := by
    intro z
    have h : CommSq.bb = CommSqAlg.mul CommSq.be3 CommSq.bb := rfl
    rw [h, M.mul_smul]; exact he3 _
  -- Step 3: e1 kills M
  have he1 : ∀ z : M.carrier, M.smul CommSq.be1 z = M.zero := by
    intro z; apply Classical.byContradiction; intro hne
    apply hno_2elem (M.smul CommSq.be1 z) hne
    intro r; rw [← M.mul_smul]
    have hdecomp : CommSqAlg.mul r CommSq.be1 =
        CommSqAlg.add (CommSqAlg.add (if r.e1 then CommSq.be1 else CommSqAlg.zero)
                                     (if r.a then CommSq.ba else CommSqAlg.zero))
                      (CommSqAlg.add (if r.b then CommSq.bb else CommSqAlg.zero)
                                     (if r.p then CommSq.bp else CommSqAlg.zero)) := by
      cases h1 : r.e1 <;> cases h2 : r.a <;> cases h3 : r.b <;> cases h4 : r.p <;>
      (apply CommSq.ext <;> simp [CommSq.mul, CommSq.add, CommSq.be1, CommSq.ba, CommSq.bb,
        CommSq.bp, CommSq.zero, h1, h2, h3, h4])
    rw [hdecomp, M.add_smul, M.add_smul, M.add_smul]
    have ha' : M.smul (if r.a then CommSq.ba else CommSqAlg.zero) z = M.zero := by
      cases r.a; exact M.zero_smul z; exact ha0 z
    have hb' : M.smul (if r.b then CommSq.bb else CommSqAlg.zero) z = M.zero := by
      cases r.b; exact M.zero_smul z; exact hb0 z
    have hp' : M.smul (if r.p then CommSq.bp else CommSqAlg.zero) z = M.zero := by
      cases r.p; exact M.zero_smul z; exact hp0 z
    rw [ha', hb', hp', M.add_zero, M.add_zero, M.add_zero]
    cases r.e1
    · exact Or.inl (M.zero_smul z)
    · exact Or.inr rfl
  -- Step 4: 1 = e1 + e2 + e3 + e4 kills M
  apply isFlat_of_all_zero
  intro z
  have h1 : CommSqAlg.one = CommSqAlg.add (CommSqAlg.add CommSq.be1 CommSq.be2) (CommSqAlg.add CommSq.be3 CommSq.be4) := rfl
  calc z = M.smul CommSqAlg.one z := (M.one_smul z).symm
    _ = M.add (M.add (M.smul CommSq.be1 z) (M.smul CommSq.be2 z))
              (M.add (M.smul CommSq.be3 z) (M.smul CommSq.be4 z)) := by
        rw [h1, M.add_smul, M.add_smul, M.add_smul]
    _ = M.zero := by rw [he1 z, he2 z, he3 z, he4 z, M.add_zero, M.add_zero]

/-- `CommSqAlg` is left nonsingular (`Z(R) = 0`). -/
theorem commSqAlg_left_nonsingular : IsNonsingular CommSqAlg.selfLModule := by
  intro x hx
  -- Helper: for any b ∈ {be4, bc, bd, bp}, every left multiple s*b is either 0 or b, so b*x = 0.
  have hkill_e4 : CommSq.mul CommSq.be4 x = CommSq.zero := by
    obtain ⟨s, hsne, hs0⟩ := hx CommSq.be4 (by decide)
    have hse4 : s.e4 = true := by
      cases h : s.e4
      · exfalso; apply hsne; apply CommSq.ext <;>
        simp only [CommSq.mul, CommSq.be4, CommSq.zero, h, Bool.and_false, Bool.and_true, Bool.xor_false]
      · rfl
    have heq : CommSq.mul s CommSq.be4 = CommSq.be4 := by
      apply CommSq.ext <;>
      simp only [CommSq.mul, CommSq.be4, hse4, Bool.and_false, Bool.and_true, Bool.xor_false]
    change CommSq.mul (CommSq.mul s CommSq.be4) x = CommSq.zero at hs0
    rw [heq] at hs0; exact hs0
  have hkill_c : CommSq.mul CommSq.bc x = CommSq.zero := by
    obtain ⟨s, hsne, hs0⟩ := hx CommSq.bc (by decide)
    have hse4 : s.e4 = true := by
      cases h : s.e4
      · exfalso; apply hsne; apply CommSq.ext <;>
        simp only [CommSq.mul, CommSq.bc, CommSq.zero, h, Bool.and_false, Bool.and_true, Bool.xor_false]
      · rfl
    have heq : CommSq.mul s CommSq.bc = CommSq.bc := by
      apply CommSq.ext <;>
      simp only [CommSq.mul, CommSq.bc, hse4, Bool.and_false, Bool.and_true, Bool.xor_false]
    change CommSq.mul (CommSq.mul s CommSq.bc) x = CommSq.zero at hs0
    rw [heq] at hs0; exact hs0
  have hkill_d : CommSq.mul CommSq.bd x = CommSq.zero := by
    obtain ⟨s, hsne, hs0⟩ := hx CommSq.bd (by decide)
    have hse4 : s.e4 = true := by
      cases h : s.e4
      · exfalso; apply hsne; apply CommSq.ext <;>
        simp only [CommSq.mul, CommSq.bd, CommSq.zero, h, Bool.and_false, Bool.and_true, Bool.xor_false]
      · rfl
    have heq : CommSq.mul s CommSq.bd = CommSq.bd := by
      apply CommSq.ext <;>
      simp only [CommSq.mul, CommSq.bd, hse4, Bool.and_false, Bool.and_true, Bool.xor_false]
    change CommSq.mul (CommSq.mul s CommSq.bd) x = CommSq.zero at hs0
    rw [heq] at hs0; exact hs0
  have hkill_p : CommSq.mul CommSq.bp x = CommSq.zero := by
    obtain ⟨s, hsne, hs0⟩ := hx CommSq.bp (by decide)
    have hse4 : s.e4 = true := by
      cases h : s.e4
      · exfalso; apply hsne; apply CommSq.ext <;>
        simp only [CommSq.mul, CommSq.bp, CommSq.zero, h, Bool.and_false, Bool.and_true, Bool.xor_false]
      · rfl
    have heq : CommSq.mul s CommSq.bp = CommSq.bp := by
      apply CommSq.ext <;>
      simp only [CommSq.mul, CommSq.bp, hse4, Bool.and_false, Bool.and_true, Bool.xor_false]
    change CommSq.mul (CommSq.mul s CommSq.bp) x = CommSq.zero at hs0
    rw [heq] at hs0; exact hs0
  -- Extract all 9 coordinates from these four equations!
  have hx_e4 : x.e4 = false := by
    have h := congrArg CommSq.e4 hkill_e4
    simp only [CommSq.mul, CommSq.be4, CommSq.zero, Bool.true_and] at h; exact h
  have hx_c : x.c = false := by
    have h := congrArg CommSq.c hkill_e4
    simp only [CommSq.mul, CommSq.be4, CommSq.zero, Bool.true_and, Bool.false_and, Bool.xor_false] at h; exact h
  have hx_d : x.d = false := by
    have h := congrArg CommSq.d hkill_e4
    simp only [CommSq.mul, CommSq.be4, CommSq.zero, Bool.true_and, Bool.false_and, Bool.xor_false] at h; exact h
  have hx_p : x.p = false := by
    have h := congrArg CommSq.p hkill_e4
    simp only [CommSq.mul, CommSq.be4, CommSq.zero, Bool.true_and, Bool.false_and, Bool.xor_false] at h; exact h
  have hx_e2 : x.e2 = false := by
    have h := congrArg CommSq.c hkill_c
    simp only [CommSq.mul, CommSq.bc, CommSq.zero, Bool.true_and, Bool.false_and, Bool.false_xor] at h; exact h
  have hx_a : x.a = false := by
    have h := congrArg CommSq.p hkill_c
    simp only [CommSq.mul, CommSq.bc, CommSq.zero, Bool.true_and, Bool.false_and,
      Bool.false_xor, Bool.xor_false] at h; exact h
  have hx_e3 : x.e3 = false := by
    have h := congrArg CommSq.d hkill_d
    simp only [CommSq.mul, CommSq.bd, CommSq.zero, Bool.true_and, Bool.false_and, Bool.false_xor] at h; exact h
  have hx_b : x.b = false := by
    have h := congrArg CommSq.p hkill_d
    simp only [CommSq.mul, CommSq.bd, CommSq.zero, Bool.true_and, Bool.false_and,
      Bool.false_xor, Bool.xor_false] at h; exact h
  have hx_e1 : x.e1 = false := by
    have h := congrArg CommSq.p hkill_p
    simp only [CommSq.mul, CommSq.bp, CommSq.zero, Bool.true_and, Bool.false_and,
      Bool.false_xor, Bool.xor_false] at h; exact h
  exact CommSq.ext hx_e1 hx_e2 hx_e3 hx_e4 hx_a hx_b hx_c hx_d hx_p

/-- `w.gl.dim(CommSqAlg) > 1`: the left ideal `rad(P₁) = span{a, b, p}` is not flat. -/
theorem commSqAlg_not_weakGlDimLeOne : ¬ WeakGlDimLeOne CommSqAlg := by
  intro hW
  let I : LeftIdeal CommSqAlg := {
    mem := fun x => x.e1 = false ∧ x.e2 = false ∧ x.e3 = false ∧ x.e4 = false ∧ x.c = false ∧ x.d = false
    zero_mem := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    add_mem := fun ⟨h1, h2, h3, h4, hc, hd⟩ ⟨g1, g2, g3, g4, gc, gd⟩ =>
      ⟨by simp [CommSq.add, h1, g1], by simp [CommSq.add, h2, g2], by simp [CommSq.add, h3, g3],
       by simp [CommSq.add, h4, g4], by simp [CommSq.add, hc, gc], by simp [CommSq.add, hd, gd]⟩
    neg_mem := fun h => h
    smul_mem := fun r {_} ⟨h1, h2, h3, h4, hc, hd⟩ =>
      ⟨by simp [CommSq.mul, h1], by simp [CommSq.mul, h2], by simp [CommSq.mul, h3],
       by simp [CommSq.mul, h4], by simp [CommSq.mul, hc, h2], by simp [CommSq.mul, hd, h3]⟩
  }
  have hI_flat : IsFlat I.toLModule := hW I
  let r : Fin 2 → CommSq := fun i => if i.1 = 0 then CommSq.bc else CommSq.bd
  let m : Fin 2 → I.toLModule.carrier := fun i =>
    if i.1 = 0 then ⟨CommSq.ba, rfl, rfl, rfl, rfl, rfl, rfl⟩
    else ⟨CommSq.bb, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrel : finSum I.toLModule (fun i => I.toLModule.smul (r i) (m i)) = I.toLModule.zero := by
    apply Subtype.ext; decide
  obtain ⟨k, u, y, hm, hru⟩ := hI_flat 2 r m hrel
  -- For every j, (u 0 j).e2 = false (from c-coordinate of c*(u 0 j) + d*(u 1 j) = 0)
  have hue2 : ∀ j : Fin k, (u ⟨0, by omega⟩ j).e2 = false := by
    intro j
    have hj : xor (xor false (CommSq.mul CommSq.bc (u ⟨0, by omega⟩ j)).c)
                  (CommSq.mul CommSq.bd (u ⟨1, by omega⟩ j)).c = false :=
      congrArg CommSq.c (hru j)
    simp only [CommSq.mul, CommSq.bc, CommSq.bd, Bool.false_and, Bool.true_and,
      Bool.false_xor, Bool.xor_false] at hj
    exact hj
  -- Hence for every j, ((u 0 j) * (y j)).a = false
  have hterm_a : ∀ j : Fin k, (CommSq.mul (u ⟨0, by omega⟩ j) (y j).1).a = false := by
    intro j
    have hy1 : (y j).1.e1 = false := (y j).2.1
    simp only [CommSq.mul, hue2 j, hy1, Bool.false_and, Bool.and_false, Bool.xor_false]
  -- By induction on k, the a-coordinate of the sum is false, contradicting ba.a = true!
  have hsum_a : ∀ {t : Nat} (g : Fin t → I.toLModule.carrier),
      (∀ j, (g j).1.a = false) → (finSum I.toLModule g).1.a = false := by
    intro t; induction t with
    | zero => intro _ _; rfl
    | succ t iht =>
      intro g hg
      change xor (finSum I.toLModule (fun j : Fin t => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).1.a
                 (g ⟨t, Nat.lt_succ_self t⟩).1.a = false
      rw [iht _ (fun j => hg _), hg ⟨t, Nat.lt_succ_self t⟩]; rfl
  have hm0 := congrArg (fun z : I.toLModule.carrier => z.1.a) (hm ⟨0, by omega⟩)
  have hfalse : (finSum I.toLModule (fun j : Fin k => I.toLModule.smul (u ⟨0, by omega⟩ j) (y j))).1.a = false :=
    hsum_a _ hterm_a
  rw [hfalse] at hm0
  exact absurd hm0 (by decide)

theorem commSqAlg_not_lambek_prufer : ¬ IsLambekPrufer CommSqAlg :=
  fun hL => commSqAlg_not_weakGlDimLeOne ((lambek_prufer_iff CommSqAlg).mp hL).1

theorem commSqAlg_not_goldie_prufer : ¬ IsGoldiePrufer CommSqAlg :=
  fun hG => commSqAlg_not_lambek_prufer
    ((nonsingular_goldie_iff_lambek CommSqAlg commSqAlg_left_nonsingular).mp hG)

/-! ### Example 4: `ZTrivZ2` (`ℤ ⋉ ℤ/2ℤ`) -/

/-- Parity of an integer as a `Bool` (`true` iff odd). -/
def oddB (a : Int) : Bool := decide (a % 2 = 1)

theorem oddB_zero : oddB 0 = false := by decide
theorem oddB_one : oddB 1 = true := by decide
theorem oddB_neg (a : Int) : oddB (-a) = oddB a := by
  unfold oddB
  by_cases h : a % 2 = 1
  · have h1 : (-a) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (-a) % 2 ≠ 1 := by omega
    simp [h]

theorem oddB_add (a b : Int) : oddB (a + b) = xor (oddB a) (oddB b) := by
  unfold oddB
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have h : (a + b) % 2 = 0 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 = 1 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 = 1 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 = 0 := by omega
    simp [ha, hb, h]

theorem oddB_mul (a b : Int) : oddB (a * b) = (oddB a && oddB b) := by
  unfold oddB
  have hmod : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Int.mul_emod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
  rw [hmod, ha, hb] <;> decide

/-- Trivial extension ring `ℤ ⋉ ℤ/2ℤ` on `Int × Bool`. -/
abbrev ZTrivZ2 : Ring.{0} where
  carrier := Int × Bool
  zero := (0, false)
  one := (1, false)
  add := fun x y => (x.1 + y.1, xor x.2 y.2)
  neg := fun x => (-x.1, x.2)
  mul := fun x y => (x.1 * y.1, xor (oddB x.1 && y.2) (x.2 && oddB y.1))
  add_assoc := by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    exact Prod.ext (Int.add_assoc a c e) (CommSq.bool_xor_assoc b d f)
  add_comm := by
    intro ⟨a, b⟩ ⟨c, d⟩
    exact Prod.ext (Int.add_comm a c) (CommSq.bool_xor_comm b d)
  zero_add := by
    intro ⟨a, b⟩
    exact Prod.ext (Int.zero_add a) (Bool.false_xor b)
  add_zero := by
    intro ⟨a, b⟩
    exact Prod.ext (Int.add_zero a) (Bool.xor_false b)
  add_neg := by
    intro ⟨a, b⟩
    exact Prod.ext (Int.add_right_neg a) (Bool.xor_self b)
  mul_assoc := by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    apply Prod.ext
    · exact Int.mul_assoc a c e
    · dsimp only
      rw [oddB_mul a c, oddB_mul c e, CommSq.bool_and_xor_left, CommSq.bool_and_xor_right,
          CommSq.bool_and_assoc, CommSq.bool_and_assoc, CommSq.bool_and_assoc, CommSq.bool_xor_assoc]
  one_mul := by
    intro ⟨a, b⟩
    apply Prod.ext
    · exact Int.one_mul a
    · simp only [oddB_one, Bool.true_and, Bool.false_and, Bool.xor_false]
  mul_one := by
    intro ⟨a, b⟩
    apply Prod.ext
    · exact Int.mul_one a
    · simp only [oddB_one, Bool.and_true, Bool.and_false, Bool.false_xor]
  left_distrib := by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    apply Prod.ext
    · exact Int.mul_add a c e
    · dsimp only
      rw [oddB_add c e, CommSq.bool_and_xor_left, CommSq.bool_and_xor_left]
      generalize (oddB a && d) = u1; generalize (oddB a && f) = u2
      generalize (b && oddB c) = v1; generalize (b && oddB e) = v2
      cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl
  right_distrib := by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    apply Prod.ext
    · exact Int.add_mul a c e
    · dsimp only
      rw [oddB_add a c, CommSq.bool_and_xor_right, CommSq.bool_and_xor_right]
      generalize (oddB a && f) = u1; generalize (oddB c && f) = u2
      generalize (b && oddB e) = v1; generalize (d && oddB e) = v2
      cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl

/-- The quotient `R / ({0} × ℤ/2ℤ) ≅ ℤ` viewed as a left `(ℤ ⋉ ℤ/2ℤ)`-module. -/
abbrev ZTrivZ2ModZ : LModule ZTrivZ2 where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := fun r x => r.1 * x
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  smul_add := fun r x y => Int.mul_add r.1 x y
  add_smul := fun r s x => Int.add_mul r.1 s.1 x
  mul_smul := fun r s x => Int.mul_assoc r.1 s.1 x
  one_smul := Int.one_mul

theorem zTrivZ2ModZ_nonsingular : IsNonsingular ZTrivZ2ModZ := by
  intro x hx
  apply Classical.byContradiction; intro hx0
  obtain ⟨⟨s₁, s₂⟩, hsne, hsann⟩ := hx (2, false) (by intro h; exact absurd (congrArg Prod.fst h) (by decide))
  have h2even : oddB 2 = false := by decide
  have hmul : ZTrivZ2.mul (s₁, s₂) (2, false) = (s₁ * 2, false) := by
    apply Prod.ext
    · rfl
    · simp only [h2even, Bool.and_false, Bool.xor_false]
  change (ZTrivZ2.mul (s₁, s₂) (2, false)).1 * x = 0 at hsann
  rw [hmul] at hsann
  have hs2 : s₁ * 2 = 0 := by
    cases Int.mul_eq_zero.mp hsann with
    | inl h => exact h
    | inr h => exact absurd h hx0
  apply hsne
  rw [hmul, hs2]

theorem zTrivZ2ModZ_hasZeroSocle : HasZeroSocle ZTrivZ2ModZ := by
  intro S ⟨⟨x₀, hx₀⟩, hSmin⟩
  have hx₀_ne : x₀.1 ≠ 0 := fun h => hx₀ (Subtype.ext h)
  let K : Submodule S.toLModule := {
    mem := fun y => ∃ a : Int, y.1 = (2 * a) * x₀.1
    zero_mem := ⟨0, by change (0 : Int) = (2 * 0) * x₀.1; simp [Int.zero_mul]⟩
    add_mem := fun {u v} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by
      change u.1 + v.1 = (2 * (a + b)) * x₀.1
      rw [ha, hb, ← Int.add_mul, ← Int.mul_add]⟩
    neg_mem := fun {u} ⟨a, ha⟩ => ⟨-a, by
      change -u.1 = (2 * -a) * x₀.1
      rw [ha, Int.mul_neg, Int.neg_mul]⟩
    smul_mem := fun r {u} ⟨a, ha⟩ => ⟨r.1 * a, by
      change r.1 * u.1 = (2 * (r.1 * a)) * x₀.1
      rw [ha, ← Int.mul_assoc, ← Int.mul_assoc]
      congr 1; rw [Int.mul_comm r.1 2, Int.mul_assoc]⟩
  }
  have h2x₀ : S.mem (2 * x₀.1) := S.smul_mem (2, false) x₀.2
  cases hSmin K with
  | inl hzero =>
    have h1 := hzero ⟨2 * x₀.1, h2x₀⟩ ⟨1, by simp [Int.mul_one]⟩
    have h2 : (2 : Int) * x₀.1 = 0 := congrArg (fun z : S.toLModule.carrier => z.1) h1
    cases Int.mul_eq_zero.mp h2 with
    | inl h => omega
    | inr h => exact hx₀_ne h
  | inr hall =>
    obtain ⟨a, ha⟩ := hall x₀
    have hdiff : (1 - 2 * a) * x₀.1 = 0 := by
      rw [Int.sub_mul, Int.one_mul, ← ha, Int.sub_self]
    cases Int.mul_eq_zero.mp hdiff with
    | inl h1 => omega
    | inr h2 => exact hx₀_ne h2

theorem zTrivZ2ModZ_not_flat : ¬ IsFlat ZTrivZ2ModZ := by
  intro hflat
  have hrel : finSum ZTrivZ2ModZ (fun _ : Fin 1 => ZTrivZ2ModZ.smul (0, true) (1 : Int)) = 0 := by
    simp only [finSum]; rfl
  obtain ⟨k, c, y, hm, hrc⟩ := hflat 1 (fun _ => (0, true)) (fun _ => (1 : Int)) hrel
  have heven : ∀ j : Fin k, (c ⟨0, Nat.zero_lt_one⟩ j).1 % 2 = 0 := by
    intro j
    have hj := congrArg Prod.snd (hrc j)
    simp only [finSumR, oddB_zero, Bool.false_and, Bool.true_and, Bool.false_xor] at hj
    unfold oddB at hj
    have hmod : (c ⟨0, Nat.zero_lt_one⟩ j).1 % 2 = 0 ∨ (c ⟨0, Nat.zero_lt_one⟩ j).1 % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · exact h0
    · simp only [decide_eq_false_iff_not] at hj
      exact absurd h1 hj
  have hsum_even : ∀ {t : Nat} (g : Fin t → Int),
      (∀ j, g j % 2 = 0) → (finSum ZTrivZ2ModZ g) % 2 = 0 := by
    intro t; induction t with
    | zero => intro _ _; rfl
    | succ t iht =>
      intro g hg
      have h1 := iht (fun j : Fin t => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (fun j => hg _)
      have h2 := hg ⟨t, Nat.lt_succ_self t⟩
      change (finSum ZTrivZ2ModZ (fun j : Fin t => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩) + g ⟨t, Nat.lt_succ_self t⟩) % 2 = 0
      rw [Int.add_emod, h1, h2]; rfl
  have hm0 := hm ⟨0, Nat.zero_lt_one⟩
  have h0 := hsum_even (fun j : Fin k => (c ⟨0, Nat.zero_lt_one⟩ j).1 * y j) (fun j => by
    have he := heven j
    rw [Int.mul_emod, he, Int.zero_mul]; rfl)
  rw [← hm0] at h0
  exact absurd h0 (by decide)

theorem zTrivZ2_not_goldie_prufer : ¬ IsGoldiePrufer ZTrivZ2 :=
  fun hG => zTrivZ2ModZ_not_flat (hG ZTrivZ2ModZ zTrivZ2ModZ_nonsingular)

theorem zTrivZ2_not_dickson_prufer : ¬ IsDicksonPrufer ZTrivZ2 :=
  fun hD => zTrivZ2ModZ_not_flat (hD ZTrivZ2ModZ zTrivZ2ModZ_hasZeroSocle)

theorem zTrivZ2_not_lambek_prufer : ¬ IsLambekPrufer ZTrivZ2 :=
  fun hL => zTrivZ2_not_goldie_prufer (lambek_implies_goldie ZTrivZ2 hL)

/-! ### Axiom Audit -/

#print axioms isFlat_iff_isTensorFlat
#print axioms weakGlDimLeOne_submodule_flat
#print axioms chase_theorem
#print axioms baer_criterion
#print axioms exists_injective_hull
#print axioms lambek_prufer_iff
#print axioms goldie_prufer_iff
#print axioms lambek_implies_goldie
#print axioms nonsingular_goldie_iff_lambek
#print axioms dickson_prufer_iff_injective
#print axioms dickson_prufer_iff
#print axioms zero_socle_dickson_implies_goldie
#print axioms comm_domain_dickson_prufer_iff
#print axioms f2_lambek_prufer
#print axioms f2_goldie_prufer
#print axioms f2_dickson_prufer
#print axioms zmod4_goldie_prufer
#print axioms zmod4_dickson_prufer
#print axioms zmod4_not_lambek_prufer
#print axioms commSqAlg_dickson_prufer
#print axioms commSqAlg_left_nonsingular
#print axioms commSqAlg_not_goldie_prufer
#print axioms commSqAlg_not_lambek_prufer
#print axioms zTrivZ2_not_goldie_prufer
#print axioms zTrivZ2_not_dickson_prufer
#print axioms zTrivZ2_not_lambek_prufer

end TauPrufer

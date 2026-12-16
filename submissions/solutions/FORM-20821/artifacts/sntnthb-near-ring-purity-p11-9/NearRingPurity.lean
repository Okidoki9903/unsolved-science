/-
  NearRingPurity.lean
  Standalone pure Lean 4 (v4.36.0, Init-only) formalization of
  Problem 11.9 (Purity for Near-Ring Modules) from:
  R. J. Pandey and A. K. Pandey, "Purity in Module Theory and Its Relatives:
  A Survey of Foundations, Recent Advances and Open Problems",
  Scholars Journal of Physics, Mathematics and Statistics 13(10) (2026), 331-349.
-/

namespace NearRingPurity

/-! ## Section 1: Additive Groups, Zero-Symmetric Right Near-Rings, and Unital N-Groups -/

class AddGrp (G : Type u) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  zero_add : ∀ a : G, add zero a = a
  add_zero : ∀ a : G, add a zero = a
  add_left_neg : ∀ a : G, add (neg a) a = zero
  add_right_neg : ∀ a : G, add a (neg a) = zero

namespace AddGrp

variable {G : Type u} [AddGrp G]

def sub (a b : G) : G := add a (neg b)

theorem add_left_cancel {a b c : G} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : G} (h : add a c = add b c) : a = b := by
  have h1 : add (add a c) (neg c) = add (add b c) (neg c) := congrArg (fun x => add x (neg c)) h
  rw [add_assoc, add_assoc, add_right_neg, add_zero, add_zero] at h1
  exact h1

theorem neg_zero : neg (zero : G) = zero := by
  have h : add (neg (zero : G)) zero = add zero zero := by
    rw [add_left_neg, zero_add]
  exact add_right_cancel h

theorem neg_neg (a : G) : neg (neg a) = a := by
  have h : add (neg (neg a)) (neg a) = add a (neg a) := by
    rw [add_left_neg, add_right_neg]
  exact add_right_cancel h

theorem sub_self (a : G) : sub a a = zero := add_right_neg a

theorem sub_eq_zero_iff (a b : G) : sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 : add (add a (neg b)) b = add zero b := congrArg (fun x => add x b) h
    rw [add_assoc, add_left_neg, add_zero, zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self a

theorem neg_add_rev (a b : G) : neg (add a b) = add (neg b) (neg a) := by
  apply add_left_cancel (a := add a b)
  rw [add_right_neg]
  have h : add (add a b) (add (neg b) (neg a)) = zero := by
    rw [add_assoc, ← add_assoc b, add_right_neg, zero_add, add_right_neg]
  exact h.symm

end AddGrp

class RightNearRing (N : Type u) extends AddGrp N where
  one : N
  mul : N → N → N
  mul_assoc : ∀ a b c : N, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : N, mul one a = a
  mul_one : ∀ a : N, mul a one = a
  right_distrib : ∀ a b c : N, mul (add a b) c = add (mul a c) (mul b c)
  mul_zero : ∀ a : N, mul a zero = zero

namespace RightNearRing

variable {N : Type u} [RightNearRing N]

theorem zero_mul (a : N) : mul AddGrp.zero a = AddGrp.zero := by
  have h : AddGrp.add (mul AddGrp.zero a) (mul AddGrp.zero a) =
           AddGrp.add (mul AddGrp.zero a) AddGrp.zero := by
    rw [← right_distrib, AddGrp.zero_add, AddGrp.add_zero]
  exact AddGrp.add_left_cancel h

theorem neg_mul (a b : N) : mul (AddGrp.neg a) b = AddGrp.neg (mul a b) := by
  have h : AddGrp.add (mul (AddGrp.neg a) b) (mul a b) =
           AddGrp.add (AddGrp.neg (mul a b)) (mul a b) := by
    rw [← right_distrib, AddGrp.add_left_neg, zero_mul, AddGrp.add_left_neg]
  exact AddGrp.add_right_cancel h

end RightNearRing

class CommRingWithOne (R : Type u) extends RightNearRing R where
  add_comm : ∀ a b : R, AddGrp.add a b = AddGrp.add b a
  mul_comm : ∀ a b : R, RightNearRing.mul a b = RightNearRing.mul b a

namespace CommRingWithOne

variable {R : Type u} [CommRingWithOne R]

theorem left_distrib (a b c : R) :
    RightNearRing.mul a (AddGrp.add b c) =
      AddGrp.add (RightNearRing.mul a b) (RightNearRing.mul a c) := by
  rw [mul_comm, RightNearRing.right_distrib, mul_comm b a, mul_comm c a]

theorem mul_neg (a b : R) :
    RightNearRing.mul a (AddGrp.neg b) = AddGrp.neg (RightNearRing.mul a b) := by
  rw [mul_comm, RightNearRing.neg_mul, mul_comm]

theorem neg_add (a b : R) :
    AddGrp.neg (AddGrp.add a b) = AddGrp.add (AddGrp.neg a) (AddGrp.neg b) := by
  rw [AddGrp.neg_add_rev, add_comm]

end CommRingWithOne

class FieldWithOne (F : Type u) extends CommRingWithOne F where
  one_ne_zero : (RightNearRing.one : F) ≠ AddGrp.zero
  exists_mul_inv : ∀ a : F, a ≠ AddGrp.zero → ∃ b : F, RightNearRing.mul a b = RightNearRing.one

namespace FieldWithOne

variable {F : Type u} [FieldWithOne F]

theorem mul_eq_zero_iff {a b : F} :
    RightNearRing.mul a b = AddGrp.zero ↔ a = AddGrp.zero ∨ b = AddGrp.zero := by
  constructor
  · intro h
    cases Classical.em (a = AddGrp.zero) with
    | inl ha => exact Or.inl ha
    | inr ha =>
      right
      obtain ⟨c, hc⟩ := exists_mul_inv a ha
      have h1 : RightNearRing.mul c (RightNearRing.mul a b) = RightNearRing.mul c AddGrp.zero :=
        congrArg (RightNearRing.mul c) h
      rw [← RightNearRing.mul_assoc, CommRingWithOne.mul_comm c a, hc, RightNearRing.one_mul,
          RightNearRing.mul_zero] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => rw [ha, RightNearRing.zero_mul]
    | inr hb => rw [hb, RightNearRing.mul_zero]

end FieldWithOne

/-- A unital zero-symmetric left N-group structure on an additive group Γ. -/
class NAction (N : Type u) [RightNearRing N] (Γ : Type v) [AddGrp Γ] where
  smul : N → Γ → Γ
  add_smul : ∀ (n₁ n₂ : N) (x : Γ), smul (AddGrp.add n₁ n₂) x = AddGrp.add (smul n₁ x) (smul n₂ x)
  mul_smul : ∀ (n₁ n₂ : N) (x : Γ), smul (RightNearRing.mul n₁ n₂) x = smul n₁ (smul n₂ x)
  one_smul : ∀ x : Γ, smul RightNearRing.one x = x
  smul_zero : ∀ n : N, smul n AddGrp.zero = AddGrp.zero

namespace NAction

variable {N : Type u} [RightNearRing N] {Γ : Type v} [AddGrp Γ] [NAction N Γ]

theorem zero_smul (x : Γ) : smul (AddGrp.zero : N) x = AddGrp.zero := by
  have h : AddGrp.add (smul (AddGrp.zero : N) x) (smul (AddGrp.zero : N) x) =
           AddGrp.add (smul (AddGrp.zero : N) x) AddGrp.zero := by
    rw [← add_smul, AddGrp.zero_add, AddGrp.add_zero]
  exact AddGrp.add_left_cancel h

theorem neg_smul (n : N) (x : Γ) : smul (AddGrp.neg n) x = AddGrp.neg (smul n x) := by
  have h : AddGrp.add (smul (AddGrp.neg n) x) (smul n x) =
           AddGrp.add (AddGrp.neg (smul n x)) (smul n x) := by
    rw [← add_smul, AddGrp.add_left_neg, zero_smul, AddGrp.add_left_neg]
  exact AddGrp.add_right_cancel h

/-- Every zero-symmetric right near-ring N is a unital zero-symmetric left N-group over itself. -/
instance regular (N : Type u) [RightNearRing N] : NAction N N where
  smul := RightNearRing.mul
  add_smul := RightNearRing.right_distrib
  mul_smul := RightNearRing.mul_assoc
  one_smul := RightNearRing.one_mul
  smul_zero := RightNearRing.mul_zero

end NAction

/-- Homomorphism of unital zero-symmetric N-groups. -/
structure NGroupHom (N : Type u) [RightNearRing N] (Γ₁ : Type v) (Γ₂ : Type w)
    [AddGrp Γ₁] [NAction N Γ₁] [AddGrp Γ₂] [NAction N Γ₂] where
  toFun : Γ₁ → Γ₂
  map_add : ∀ x y : Γ₁, toFun (AddGrp.add x y) = AddGrp.add (toFun x) (toFun y)
  map_smul : ∀ (n : N) (x : Γ₁), toFun (NAction.smul n x) = NAction.smul n (toFun x)

namespace NGroupHom

variable {N : Type u} [RightNearRing N] {Γ₁ : Type v} {Γ₂ : Type w}
  [AddGrp Γ₁] [NAction N Γ₁] [AddGrp Γ₂] [NAction N Γ₂]

theorem map_zero (f : NGroupHom N Γ₁ Γ₂) : f.toFun AddGrp.zero = AddGrp.zero := by
  have h : AddGrp.add (f.toFun AddGrp.zero) (f.toFun AddGrp.zero) =
           AddGrp.add (f.toFun AddGrp.zero) AddGrp.zero := by
    rw [← f.map_add, AddGrp.zero_add, AddGrp.add_zero]
  exact AddGrp.add_left_cancel h

theorem map_neg (f : NGroupHom N Γ₁ Γ₂) (x : Γ₁) :
    f.toFun (AddGrp.neg x) = AddGrp.neg (f.toFun x) := by
  have h : AddGrp.add (f.toFun (AddGrp.neg x)) (f.toFun x) =
           AddGrp.add (AddGrp.neg (f.toFun x)) (f.toFun x) := by
    rw [← f.map_add, AddGrp.add_left_neg, f.map_zero, AddGrp.add_left_neg]
  exact AddGrp.add_right_cancel h

def comp {Γ₃ : Type z} [AddGrp Γ₃] [NAction N Γ₃]
    (g : NGroupHom N Γ₂ Γ₃) (f : NGroupHom N Γ₁ Γ₂) : NGroupHom N Γ₁ Γ₃ where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun n x => by rw [f.map_smul, g.map_smul]

end NGroupHom

/-- Unital homomorphism of zero-symmetric right near-rings. -/
structure NearRingHom (N : Type u) (M : Type v) [RightNearRing N] [RightNearRing M] where
  toFun : N → M
  map_add : ∀ a b : N, toFun (AddGrp.add a b) = AddGrp.add (toFun a) (toFun b)
  map_mul : ∀ a b : N, toFun (RightNearRing.mul a b) = RightNearRing.mul (toFun a) (toFun b)
  map_one : toFun RightNearRing.one = RightNearRing.one

namespace NearRingHom

variable {N : Type u} {M : Type v} [RightNearRing N] [RightNearRing M]

theorem map_zero (f : NearRingHom N M) : f.toFun AddGrp.zero = AddGrp.zero := by
  have h : AddGrp.add (f.toFun AddGrp.zero) (f.toFun AddGrp.zero) =
           AddGrp.add (f.toFun AddGrp.zero) AddGrp.zero := by
    rw [← f.map_add, AddGrp.zero_add, AddGrp.add_zero]
  exact AddGrp.add_left_cancel h

/-- Pullback of an M-action along a unital near-ring homomorphism N → M. -/
@[instance_reducible]
def pullbackAction (f : NearRingHom N M) (Γ : Type w) [AddGrp Γ] [inst : NAction M Γ] :
    NAction N Γ where
  smul := fun n x => inst.smul (f.toFun n) x
  add_smul := fun n₁ n₂ x => by rw [f.map_add, inst.add_smul]
  mul_smul := fun n₁ n₂ x => by rw [f.map_mul, inst.mul_smul]
  one_smul := fun x => by rw [f.map_one, inst.one_smul]
  smul_zero := fun n => inst.smul_zero (f.toFun n)

end NearRingHom

/-- An N-subgroup of an N-group Γ. -/
structure NSubgroup (N : Type u) [RightNearRing N] (Γ : Type v) [AddGrp Γ] [NAction N Γ] where
  carrier : Γ → Prop
  zero_mem : carrier AddGrp.zero
  add_mem : ∀ {x y : Γ}, carrier x → carrier y → carrier (AddGrp.add x y)
  neg_mem : ∀ {x : Γ}, carrier x → carrier (AddGrp.neg x)
  smul_mem : ∀ (n : N) {x : Γ}, carrier x → carrier (NAction.smul n x)

/-- An N-ideal of an N-group Γ (kernel of an N-group homomorphism). -/
structure NIdeal (N : Type u) [RightNearRing N] (Γ : Type v) [AddGrp Γ] [NAction N Γ]
    extends NSubgroup N Γ where
  normal_mem : ∀ (g : Γ) {k : Γ}, carrier k →
    carrier (AddGrp.add (AddGrp.add g k) (AddGrp.neg g))
  ideal_smul : ∀ (n : N) (g : Γ) {k : Γ}, carrier k →
    carrier (AddGrp.add (NAction.smul n (AddGrp.add g k)) (AddGrp.neg (NAction.smul n g)))

/-- A two-sided ideal of a zero-symmetric right near-ring N. -/
structure TwoSidedIdeal (N : Type u) [RightNearRing N] extends NIdeal N N where
  mul_right_mem : ∀ {i : N} (n : N), carrier i → carrier (RightNearRing.mul i n)

/-! ## Section 2: Positive-Primitive Purity (P3) and Homomorphic Purity (P2) -/

/-- Exact syntax of N-group terms in k unknowns and r parameters. -/
inductive NTerm (N : Type u) (k r : Nat) : Type u where
  | var : Fin k → NTerm N k r
  | param : Fin r → NTerm N k r
  | zero : NTerm N k r
  | add : NTerm N k r → NTerm N k r → NTerm N k r
  | neg : NTerm N k r → NTerm N k r
  | smul : N → NTerm N k r → NTerm N k r

def evalTerm {N : Type u} [RightNearRing N] {Γ : Type v} [AddGrp Γ] [NAction N Γ] {k r : Nat}
    (t : NTerm N k r) (xs : Fin k → Γ) (ps : Fin r → Γ) : Γ :=
  match t with
  | NTerm.var i => xs i
  | NTerm.param j => ps j
  | NTerm.zero => AddGrp.zero
  | NTerm.add t₁ t₂ => AddGrp.add (evalTerm t₁ xs ps) (evalTerm t₂ xs ps)
  | NTerm.neg t₁ => AddGrp.neg (evalTerm t₁ xs ps)
  | NTerm.smul n t₁ => NAction.smul n (evalTerm t₁ xs ps)

theorem evalTerm_hom {N : Type u} [RightNearRing N] {Γ₁ : Type v} {Γ₂ : Type w}
    [AddGrp Γ₁] [NAction N Γ₁] [AddGrp Γ₂] [NAction N Γ₂] {k r : Nat}
    (f : NGroupHom N Γ₁ Γ₂) (t : NTerm N k r) (xs : Fin k → Γ₁) (ps : Fin r → Γ₁) :
    f.toFun (evalTerm t xs ps) = evalTerm t (fun i => f.toFun (xs i)) (fun j => f.toFun (ps j)) := by
  induction t with
  | var i => rfl
  | param j => rfl
  | zero => exact f.map_zero
  | add t₁ t₂ ih₁ ih₂ =>
    change f.toFun (AddGrp.add (evalTerm t₁ xs ps) (evalTerm t₂ xs ps)) =
      AddGrp.add (evalTerm t₁ _ _) (evalTerm t₂ _ _)
    rw [f.map_add, ih₁, ih₂]
  | neg t₁ ih =>
    change f.toFun (AddGrp.neg (evalTerm t₁ xs ps)) = AddGrp.neg (evalTerm t₁ _ _)
    rw [f.map_neg, ih]
  | smul n t₁ ih =>
    change f.toFun (NAction.smul n (evalTerm t₁ xs ps)) = NAction.smul n (evalTerm t₁ _ _)
    rw [f.map_smul, ih]

/-- Universal-algebraic positive-primitive purity (P3) for an N-subgroup H ≤ Γ. -/
def IsPPPure {N : Type u} [RightNearRing N] {Γ : Type v} [AddGrp Γ] [NAction N Γ]
    (H : NSubgroup N Γ) : Prop :=
  ∀ (k r m : Nat) (sys : Fin m → NTerm N k r) (ps : Fin r → Γ),
    (∀ j : Fin r, H.carrier (ps j)) →
    (∃ xs : Fin k → Γ, ∀ i : Fin m, evalTerm (sys i) xs ps = AddGrp.zero) →
    (∃ ys : Fin k → Γ, (∀ l : Fin k, H.carrier (ys l)) ∧
      ∀ i : Fin m, evalTerm (sys i) ys ps = AddGrp.zero)

/-- An N-subgroup H ≤ Γ is a retract if there is an N-group endomorphism projecting Γ onto H. -/
def IsRetract {N : Type u} [RightNearRing N] {Γ : Type v} [AddGrp Γ] [NAction N Γ]
    (H : NSubgroup N Γ) : Prop :=
  ∃ ρ : NGroupHom N Γ Γ, (∀ g : Γ, H.carrier (ρ.toFun g)) ∧ (∀ h : Γ, H.carrier h → ρ.toFun h = h)

/-- Theorem 2.1: Every N-group retract is pp-pure. -/
theorem retract_isPPPure {N : Type u} [RightNearRing N] {Γ : Type v} [AddGrp Γ] [NAction N Γ]
    {H : NSubgroup N Γ} (hret : IsRetract H) : IsPPPure H := by
  obtain ⟨ρ, hρ_mem, hρ_id⟩ := hret
  intro k r m sys ps hps ⟨xs, hxs⟩
  refine ⟨fun l => ρ.toFun (xs l), fun l => hρ_mem (xs l), fun i => ?_⟩
  have hps_eq : (fun j => ρ.toFun (ps j)) = ps := funext (fun j => hρ_id (ps j) (hps j))
  have h1 := evalTerm_hom ρ (sys i) xs ps
  rw [hps_eq, hxs i, ρ.map_zero] at h1
  exact h1.symm

/-- Theorem 2.2a: Descent of pp-purity to intermediate N-subgroups. -/
theorem isPPPure_of_le_of_isPPPure {N : Type u} [RightNearRing N] {Γ : Type v} [AddGrp Γ] [NAction N Γ]
    {K H : NSubgroup N Γ}
    (hK : IsPPPure K) :
    ∀ (k r m : Nat) (sys : Fin m → NTerm N k r) (ps : Fin r → Γ),
      (∀ j, K.carrier (ps j)) →
      (∃ xs : Fin k → Γ, (∀ l, H.carrier (xs l)) ∧ ∀ i, evalTerm (sys i) xs ps = AddGrp.zero) →
      (∃ ys : Fin k → Γ, (∀ l, K.carrier (ys l)) ∧ ∀ i, evalTerm (sys i) ys ps = AddGrp.zero) := by
  intro k r m sys ps hps ⟨xs, _, hxs⟩
  exact hK k r m sys ps hps ⟨xs, hxs⟩

/-- Theorem 2.2b: Transitivity of pp-purity. -/
theorem isPPPure_trans {N : Type u} [RightNearRing N] {Γ : Type v} [AddGrp Γ] [NAction N Γ]
    {K H : NSubgroup N Γ} (hle : ∀ g, K.carrier g → H.carrier g)
    (hH : IsPPPure H)
    (hKH : ∀ (k r m : Nat) (sys : Fin m → NTerm N k r) (ps : Fin r → Γ),
      (∀ j, K.carrier (ps j)) →
      (∃ xs : Fin k → Γ, (∀ l, H.carrier (xs l)) ∧ ∀ i, evalTerm (sys i) xs ps = AddGrp.zero) →
      (∃ ys : Fin k → Γ, (∀ l, K.carrier (ys l)) ∧ ∀ i, evalTerm (sys i) ys ps = AddGrp.zero)) :
    IsPPPure K := by
  intro k r m sys ps hps hsol
  have hpsH : ∀ j, H.carrier (ps j) := fun j => hle (ps j) (hps j)
  have hsolH := hH k r m sys ps hpsH hsol
  exact hKH k r m sys ps hps hsolH

/-- Theorem 2.3: Every pp-pure N-subgroup H ≤ Γ satisfies RD-purity H ∩ nΓ = nH. -/
theorem isPPPure_rd_pure {N : Type u} [RightNearRing N] {Γ : Type v} [AddGrp Γ] [NAction N Γ]
    {H : NSubgroup N Γ} (hpure : IsPPPure H) (n : N) {g : Γ}
    (hmem : H.carrier (NAction.smul n g)) :
    ∃ h : Γ, H.carrier h ∧ NAction.smul n h = NAction.smul n g := by
  let t : NTerm N 1 1 := NTerm.add (NTerm.smul n (NTerm.var ⟨0, by decide⟩))
                                   (NTerm.neg (NTerm.param ⟨0, by decide⟩))
  let sys : Fin 1 → NTerm N 1 1 := fun _ => t
  let ps : Fin 1 → Γ := fun _ => NAction.smul n g
  have hps : ∀ j : Fin 1, H.carrier (ps j) := fun _ => hmem
  have hsol : ∃ xs : Fin 1 → Γ, ∀ i : Fin 1, evalTerm (sys i) xs ps = AddGrp.zero := by
    refine ⟨fun _ => g, fun _ => ?_⟩
    exact AddGrp.add_right_neg (NAction.smul n g)
  obtain ⟨ys, hys_mem, hys_sol⟩ := hpure 1 1 1 sys ps hps hsol
  refine ⟨ys ⟨0, by decide⟩, hys_mem ⟨0, by decide⟩, ?_⟩
  have h0 := hys_sol ⟨0, by decide⟩
  exact (AddGrp.sub_eq_zero_iff (NAction.smul n (ys ⟨0, by decide⟩)) (NAction.smul n g)).mp h0

/-- Theorem 2.4a: Every pp-pure N-subgroup H of the regular N-group N is right s-unital
    (∀ h ∈ H, ∃ u ∈ H, h * u = h), hence idempotent (H² = H). -/
theorem isPPPure_right_s_unital {N : Type u} [RightNearRing N]
    {H : NSubgroup N N} (hpure : IsPPPure H)
    {h : N} (hh : H.carrier h) :
    ∃ u : N, H.carrier u ∧ RightNearRing.mul h u = h := by
  have hmem : H.carrier (NAction.smul h (RightNearRing.one : N)) := by
    change H.carrier (RightNearRing.mul h RightNearRing.one)
    rw [RightNearRing.mul_one]; exact hh
  obtain ⟨u, hu, heq⟩ := isPPPure_rd_pure hpure h hmem
  refine ⟨u, hu, ?_⟩
  change RightNearRing.mul h u = RightNearRing.mul h RightNearRing.one at heq
  rw [RightNearRing.mul_one] at heq
  exact heq

/-- Theorem 2.4b: For any pp-pure N-subgroup H of N and any right N-subset I of N,
    I ∩ H = I · H. -/
theorem isPPPure_ideal_inter_eq_mul {N : Type u} [RightNearRing N]
    {H : NSubgroup N N} (hpure : IsPPPure H)
    (I : N → Prop) (hI_right : ∀ {a : N} (n : N), I a → I (RightNearRing.mul a n))
    (x : N) :
    (I x ∧ H.carrier x) ↔ ∃ a b : N, I a ∧ H.carrier b ∧ RightNearRing.mul a b = x := by
  constructor
  · intro ⟨hxI, hxH⟩
    obtain ⟨u, huH, hxu⟩ := isPPPure_right_s_unital hpure hxH
    exact ⟨x, u, hxI, huH, hxu⟩
  · intro ⟨a, b, haI, hbH, hab⟩
    subst hab
    exact ⟨hI_right b haI, H.smul_mem a hbH⟩

/-- An N-ideal K ≤ Γ is split if Γ → Q with kernel K has an N-homomorphic section σ : Q → Γ. -/
def IsSplitNIdeal {N : Type u} [RightNearRing N] {Γ : Type v} [AddGrp Γ] [NAction N Γ]
    (K : NIdeal N Γ) : Prop :=
  ∃ (Q : Type v) (_ : AddGrp Q) (_ : NAction N Q) (π : NGroupHom N Γ Q) (σ : NGroupHom N Q Γ),
    (∀ g : Γ, π.toFun g = AddGrp.zero ↔ K.carrier g) ∧
    (∀ q : Q, π.toFun (σ.toFun q) = q)

/-- Homomorphic purity (P2) for an N-ideal K with quotient projection π : Γ → Q:
    every N-homomorphism from any test N-group F into Q lifts to Γ. -/
def IsHomPure {N : Type u} [RightNearRing N] {Γ : Type v} {Q : Type v}
    [AddGrp Γ] [NAction N Γ] [AddGrp Q] [NAction N Q] (π : NGroupHom N Γ Q) : Prop :=
  ∀ (F : Type v) [AddGrp F] [NAction N F] (φ : NGroupHom N F Q),
    ∃ ψ : NGroupHom N F Γ, ∀ x : F, π.toFun (ψ.toFun x) = φ.toFun x

/-- Every split N-ideal satisfies (P2) for ALL test N-groups F (hence all finitely presented ones). -/
theorem splitNIdeal_isHomPure {N : Type u} [RightNearRing N] {Γ : Type v} [AddGrp Γ] [NAction N Γ]
    {K : NIdeal N Γ} (hsplit : IsSplitNIdeal K) :
    ∃ (Q : Type v) (_ : AddGrp Q) (_ : NAction N Q) (π : NGroupHom N Γ Q),
      (∀ g : Γ, π.toFun g = AddGrp.zero ↔ K.carrier g) ∧ IsHomPure π := by
  obtain ⟨Q, instG, instA, π, σ, hker, hsec⟩ := hsplit
  refine ⟨Q, instG, instA, π, hker, ?_⟩
  intro F _ _ φ
  refine ⟨NGroupHom.comp σ φ, fun x => ?_⟩
  exact hsec (φ.toFun x)

/-! ## Section 3: Exact Separation of (P2) and (P3) for N-Ideals -/

/-- The 4-element Boolean ring F₂ × F₂. -/
abbrev B4 := Bool × Bool

instance instCommRingB4 : CommRingWithOne B4 where
  zero := (false, false)
  one := (true, true)
  add := fun a b => (xor a.1 b.1, xor a.2 b.2)
  neg := fun a => a
  mul := fun a b => (a.1 && b.1, a.2 && b.2)
  add_assoc := by intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  zero_add := by intro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  add_zero := by intro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  add_left_neg := by intro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  add_right_neg := by intro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_assoc := by intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul := by intro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_one := by intro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  right_distrib := by intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  mul_zero := by intro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  add_comm := by intro ⟨a1, a2⟩ ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  mul_comm := by intro ⟨a1, a2⟩ ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

/-- The 4-element abelian twisted B4-group Γ₄ = V₄:
    on (x, false), (a, b) acts via a; on (x, true), (a, b) acts via b. -/
structure Gamma4 where
  fst : Bool
  snd : Bool
deriving DecidableEq

instance instAddGrpGamma4 : AddGrp Gamma4 where
  zero := ⟨false, false⟩
  add := fun x y => ⟨xor x.fst y.fst, xor x.snd y.snd⟩
  neg := fun x => x
  add_assoc := by intro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
  zero_add := by intro ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl
  add_zero := by intro ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl
  add_left_neg := by intro ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl
  add_right_neg := by intro ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl

instance instNActionGamma4 : NAction B4 Gamma4 where
  smul := fun r x =>
    if x.snd then ⟨r.2 && x.fst, r.2⟩ else ⟨r.1 && x.fst, false⟩
  add_smul := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨x1, x2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases x1 <;> cases x2 <;> rfl
  mul_smul := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨x1, x2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases x1 <;> cases x2 <;> rfl
  one_smul := by intro ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl
  smul_zero := by intro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

/-- The 2-element B4-ideal K₄ = {(x, false)} ◁ Γ₄. -/
def K4 : NIdeal B4 Gamma4 where
  carrier := fun g => g.snd = false
  zero_mem := rfl
  add_mem := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩ hx hy
    change x2 = false at hx; change y2 = false at hy
    subst hx; subst hy; rfl
  neg_mem := fun hx => hx
  smul_mem := by
    intro ⟨a1, a2⟩ ⟨x1, x2⟩ hx
    change x2 = false at hx; subst hx; rfl
  normal_mem := by
    intro ⟨g1, g2⟩ ⟨k1, k2⟩ hk
    change k2 = false at hk; subst hk
    cases g1 <;> cases g2 <;> cases k1 <;> rfl
  ideal_smul := by
    intro ⟨a1, a2⟩ ⟨g1, g2⟩ ⟨k1, k2⟩ hk
    change k2 = false at hk; subst hk
    cases a1 <;> cases a2 <;> cases g1 <;> cases g2 <;> cases k1 <;> rfl

/-- The 2-element quotient B4-group Q₂ where (a, b) acts via b. -/
structure Q2 where
  val : Bool
deriving DecidableEq

instance instAddGrpQ2 : AddGrp Q2 where
  zero := ⟨false⟩
  add := fun x y => ⟨xor x.val y.val⟩
  neg := fun x => x
  add_assoc := by intro ⟨x⟩ ⟨y⟩ ⟨z⟩; cases x <;> cases y <;> cases z <;> rfl
  zero_add := by intro ⟨x⟩; cases x <;> rfl
  add_zero := by intro ⟨x⟩; cases x <;> rfl
  add_left_neg := by intro ⟨x⟩; cases x <;> rfl
  add_right_neg := by intro ⟨x⟩; cases x <;> rfl

instance instNActionQ2 : NAction B4 Q2 where
  smul := fun r x => ⟨r.2 && x.val⟩
  add_smul := by intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨x⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases x <;> rfl
  mul_smul := by intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨x⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases x <;> rfl
  one_smul := by intro ⟨x⟩; cases x <;> rfl
  smul_zero := by intro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

/-- Theorem 3.1a: K₄ is a split B4-ideal of Γ₄, hence satisfies (P2) for all B4-groups. -/
theorem K4_isSplitNIdeal : IsSplitNIdeal K4 := by
  let π : NGroupHom B4 Gamma4 Q2 := {
    toFun := fun g => ⟨g.snd⟩
    map_add := fun _ _ => rfl
    map_smul := by
      intro ⟨a1, a2⟩ ⟨x1, x2⟩
      cases a1 <;> cases a2 <;> cases x1 <;> cases x2 <;> rfl
  }
  let σ : NGroupHom B4 Q2 Gamma4 := {
    toFun := fun q => ⟨false, q.val⟩
    map_add := fun _ _ => rfl
    map_smul := by
      intro ⟨a1, a2⟩ ⟨x⟩
      cases a1 <;> cases a2 <;> cases x <;> rfl
  }
  refine ⟨Q2, instAddGrpQ2, instNActionQ2, π, σ, ?_, ?_⟩
  · intro ⟨x1, x2⟩
    constructor
    · intro h; injection h
    · intro h; change x2 = false at h; subst h; rfl
  · intro ⟨q⟩; rfl

/-- Theorem 3.1b: K₄ is NOT pp-pure in Γ₄ (fails (P3)), witnessing (P2) ⇏ (P3) for N-ideals
    even for an abelian N-group of order 4 over the commutative Boolean ring F₂ × F₂. -/
theorem K4_not_isPPPure : ¬ IsPPPure K4.toNSubgroup := by
  intro hpure
  let e1 : B4 := (true, false)
  let t : NTerm B4 2 1 :=
    NTerm.add
      (NTerm.add (NTerm.smul e1 (NTerm.add (NTerm.var ⟨0, by decide⟩) (NTerm.var ⟨1, by decide⟩)))
                 (NTerm.neg (NTerm.smul e1 (NTerm.var ⟨0, by decide⟩))))
      (NTerm.add (NTerm.neg (NTerm.smul e1 (NTerm.var ⟨1, by decide⟩)))
                 (NTerm.neg (NTerm.param ⟨0, by decide⟩)))
  let sys : Fin 1 → NTerm B4 2 1 := fun _ => t
  let ps : Fin 1 → Gamma4 := fun _ => ⟨true, false⟩
  have hps : ∀ j : Fin 1, K4.toNSubgroup.carrier (ps j) := fun _ => rfl
  have hsol : ∃ xs : Fin 2 → Gamma4, ∀ i : Fin 1, evalTerm (sys i) xs ps = AddGrp.zero := by
    refine ⟨fun l => if l.1 = 0 then ⟨true, true⟩ else ⟨false, true⟩, fun _ => rfl⟩
  obtain ⟨ys, hys_mem, hys_sol⟩ := hpure 2 1 1 sys ps hps hsol
  have hy0 : (ys ⟨0, by decide⟩).snd = false := hys_mem ⟨0, by decide⟩
  have hy1 : (ys ⟨1, by decide⟩).snd = false := hys_mem ⟨1, by decide⟩
  have h0 := hys_sol ⟨0, by decide⟩
  cases h_y0 : ys ⟨0, by decide⟩ with
  | mk a0 b0 =>
    rw [h_y0] at hy0
    cases h_y1 : ys ⟨1, by decide⟩ with
    | mk a1 b1 =>
      rw [h_y1] at hy1
      subst hy0; subst hy1
      simp only [sys, t, ps, e1, evalTerm, h_y0, h_y1, AddGrp.add, AddGrp.neg, NAction.smul, AddGrp.zero] at h0
      cases a0 <;> cases a1 <;> cases h0

/-! ## Section 4: Near-Ring Fieldhouse Theorem and Obstructions -/

/-- Von Neumann regularity for a zero-symmetric right near-ring N: ∀ n, ∃ a, n * a * n = n. -/
def IsVonNeumannRegular (N : Type u) [RightNearRing N] : Prop :=
  ∀ n : N, ∃ a : N, RightNearRing.mul (RightNearRing.mul n a) n = n

/-- Principal left N-subgroup N·n of the regular N-group N. -/
def principalNSubgroup {N : Type u} [RightNearRing N] (n : N) : NSubgroup N N where
  carrier := fun x => ∃ a : N, RightNearRing.mul a n = x
  zero_mem := ⟨AddGrp.zero, RightNearRing.zero_mul n⟩
  add_mem := by
    intro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨AddGrp.add a b, ?_⟩
    rw [RightNearRing.right_distrib, ha, hb]
  neg_mem := by
    intro x ⟨a, ha⟩
    refine ⟨AddGrp.neg a, ?_⟩
    rw [RightNearRing.neg_mul, ha]
  smul_mem := by
    intro r x ⟨a, ha⟩
    refine ⟨RightNearRing.mul r a, ?_⟩
    change RightNearRing.mul (RightNearRing.mul r a) n = RightNearRing.mul r x
    rw [RightNearRing.mul_assoc, ha]

/-- Theorem 4.1 (Near-Ring Fieldhouse Necessity):
    For any zero-symmetric right near-ring N with 1, if every N-subgroup of N is pp-pure in N,
    then N is von Neumann regular. -/
theorem all_NSubgroups_pure_implies_VNR {N : Type u} [RightNearRing N]
    (hall : ∀ H : NSubgroup N N, IsPPPure H) : IsVonNeumannRegular N := by
  intro n
  have hpure := hall (principalNSubgroup n)
  have hn_mem : (principalNSubgroup n).carrier n := ⟨RightNearRing.one, RightNearRing.one_mul n⟩
  obtain ⟨u, ⟨a, ha⟩, hnu⟩ := isPPPure_right_s_unital hpure hn_mem
  refine ⟨a, ?_⟩
  rw [RightNearRing.mul_assoc, ha, hnu]

/-- Helper: if a map f preserves 0, +, -, • on a subgroup S containing xs and ps,
    then f commutes with evalTerm. -/
private theorem evalTerm_map_on {N : Type u} [RightNearRing N] {Γ : Type v} [AddGrp Γ] [NAction N Γ]
    {k r : Nat} (S : NSubgroup N Γ) (f : Γ → Γ)
    (hf0 : f AddGrp.zero = AddGrp.zero)
    (hfadd : ∀ x y, S.carrier x → S.carrier y → f (AddGrp.add x y) = AddGrp.add (f x) (f y))
    (hfneg : ∀ x, S.carrier x → f (AddGrp.neg x) = AddGrp.neg (f x))
    (hfsmul : ∀ (n : N) (x : Γ), S.carrier x → f (NAction.smul n x) = NAction.smul n (f x))
    (t : NTerm N k r) (xs : Fin k → Γ) (ps : Fin r → Γ)
    (hxs : ∀ i, S.carrier (xs i)) (hps : ∀ j, S.carrier (ps j)) :
    S.carrier (evalTerm t xs ps) ∧
      f (evalTerm t xs ps) = evalTerm t (fun i => f (xs i)) (fun j => f (ps j)) := by
  induction t with
  | var i => exact ⟨hxs i, rfl⟩
  | param j => exact ⟨hps j, rfl⟩
  | zero => exact ⟨S.zero_mem, hf0⟩
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨hm₁, he₁⟩ := ih₁
    obtain ⟨hm₂, he₂⟩ := ih₂
    refine ⟨S.add_mem hm₁ hm₂, ?_⟩
    change f (AddGrp.add (evalTerm t₁ xs ps) (evalTerm t₂ xs ps)) =
      AddGrp.add (evalTerm t₁ _ _) (evalTerm t₂ _ _)
    rw [hfadd _ _ hm₁ hm₂, he₁, he₂]
  | neg t₁ ih =>
    obtain ⟨hm, he⟩ := ih
    refine ⟨S.neg_mem hm, ?_⟩
    change f (AddGrp.neg (evalTerm t₁ xs ps)) = AddGrp.neg (evalTerm t₁ _ _)
    rw [hfneg _ hm, he]
  | smul n t₁ ih =>
    obtain ⟨hm, he⟩ := ih
    refine ⟨S.smul_mem n hm, ?_⟩
    change f (NAction.smul n (evalTerm t₁ xs ps)) = NAction.smul n (evalTerm t₁ _ _)
    rw [hfsmul n _ hm, he]

/-- Helper for |N| ≤ 2: if every element of Γ has order 2 (g + g = 0), then Γ is abelian
    and every N-subgroup H can be retracted from H + ⟨x⟩ onto H. -/
private theorem char2_add_comm {Γ : Type v} [AddGrp Γ]
    (h2 : ∀ g : Γ, AddGrp.add g g = AddGrp.zero) (a b : Γ) :
    AddGrp.add a b = AddGrp.add b a := by
  have hneg : ∀ g : Γ, AddGrp.neg g = g := fun g =>
    AddGrp.add_right_cancel (by rw [AddGrp.add_left_neg, h2 g])
  have h1 : AddGrp.add (AddGrp.add a b) (AddGrp.add b a) = AddGrp.zero := by
    rw [AddGrp.add_assoc, ← AddGrp.add_assoc b b a, h2 b, AddGrp.zero_add, h2 a]
  have h2' : AddGrp.add (AddGrp.add a b) (AddGrp.add a b) = AddGrp.zero := h2 (AddGrp.add a b)
  exact (AddGrp.add_left_cancel (h2'.trans h1.symm))

private theorem char2_step_retract {N : Type u} [RightNearRing N] {Γ : Type v} [AddGrp Γ] [NAction N Γ]
    (hle2 : ∀ n : N, n = AddGrp.zero ∨ n = RightNearRing.one)
    (h2 : ∀ g : Γ, AddGrp.add g g = AddGrp.zero)
    (H : NSubgroup N Γ) (x : Γ) :
    ∃ (H' : NSubgroup N Γ) (ρ : Γ → Γ),
      (∀ g, H.carrier g → H'.carrier g) ∧
      H'.carrier x ∧
      (∀ g, H'.carrier g → H.carrier (ρ g)) ∧
      (∀ g, H.carrier g → ρ g = g) ∧
      ρ AddGrp.zero = AddGrp.zero ∧
      (∀ a b, H'.carrier a → H'.carrier b → ρ (AddGrp.add a b) = AddGrp.add (ρ a) (ρ b)) ∧
      (∀ a, H'.carrier a → ρ (AddGrp.neg a) = AddGrp.neg (ρ a)) ∧
      (∀ (n : N) (a : Γ), H'.carrier a → ρ (NAction.smul n a) = NAction.smul n (ρ a)) := by
  have hneg : ∀ g : Γ, AddGrp.neg g = g := fun g =>
    AddGrp.add_right_cancel (by rw [AddGrp.add_left_neg, h2 g])
  have hcomm := char2_add_comm h2
  cases Classical.em (H.carrier x) with
  | inl hx =>
    refine ⟨H, id, fun _ h => h, hx, fun _ h => h, fun _ _ => rfl, rfl,
            fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | inr hnx =>
    let H' : NSubgroup N Γ := {
      carrier := fun g => H.carrier g ∨ H.carrier (AddGrp.add g x)
      zero_mem := Or.inl H.zero_mem
      add_mem := by
        intro a b ha hb
        cases ha with
        | inl ha =>
          cases hb with
          | inl hb => exact Or.inl (H.add_mem ha hb)
          | inr hb =>
            right
            rw [AddGrp.add_assoc]
            exact H.add_mem ha hb
        | inr ha =>
          cases hb with
          | inl hb =>
            right
            rw [hcomm a b, AddGrp.add_assoc]
            exact H.add_mem hb ha
          | inr hb =>
            left
            have heq : AddGrp.add a b = AddGrp.add (AddGrp.add a x) (AddGrp.add b x) := by
              rw [AddGrp.add_assoc a x, ← AddGrp.add_assoc x b x, hcomm x b,
                  AddGrp.add_assoc b x x, h2 x, AddGrp.add_zero]
            rw [heq]
            exact H.add_mem ha hb
      neg_mem := by
        intro a ha; rw [hneg a]; exact ha
      smul_mem := by
        intro n a ha
        cases hle2 n with
        | inl hn0 => rw [hn0, NAction.zero_smul]; exact Or.inl H.zero_mem
        | inr hn1 => rw [hn1, NAction.one_smul]; exact ha
    }
    have hdisj : ∀ g, H.carrier g → H.carrier (AddGrp.add g x) → False := by
      intro g hg hgx
      have hx' : H.carrier x := by
        have heq : x = AddGrp.add g (AddGrp.add g x) := by
          rw [← AddGrp.add_assoc, h2 g, AddGrp.zero_add]
        rw [heq]; exact H.add_mem hg hgx
      exact hnx hx'
    letI : DecidablePred H.carrier := fun g => Classical.propDecidable (H.carrier g)
    let ρ : Γ → Γ := fun g => if H.carrier g then g else AddGrp.add g x
    have hρ_H : ∀ g, H.carrier g → ρ g = g := fun g hg => by simp only [ρ, hg, ↓reduceIte]
    have hρ_nH : ∀ g, ¬ H.carrier g → ρ g = AddGrp.add g x := fun g hng => by simp only [ρ, hng, ↓reduceIte]
    refine ⟨H', ρ, fun _ h => Or.inl h, Or.inr (by rw [h2 x]; exact H.zero_mem), ?_, hρ_H,
            hρ_H AddGrp.zero H.zero_mem, ?_, ?_, ?_⟩
    · intro g hg
      cases hg with
      | inl hg => rw [hρ_H g hg]; exact hg
      | inr hgx =>
        have hng : ¬ H.carrier g := fun hg => hdisj g hg hgx
        rw [hρ_nH g hng]; exact hgx
    · intro a b ha hb
      cases ha with
      | inl ha =>
        cases hb with
        | inl hb =>
          rw [hρ_H a ha, hρ_H b hb, hρ_H _ (H.add_mem ha hb)]
        | inr hbx =>
          have hnb : ¬ H.carrier b := fun hb => hdisj b hb hbx
          have habx : H.carrier (AddGrp.add (AddGrp.add a b) x) := by
            rw [AddGrp.add_assoc]; exact H.add_mem ha hbx
          have hnab : ¬ H.carrier (AddGrp.add a b) := fun hab => hdisj _ hab habx
          rw [hρ_H a ha, hρ_nH b hnb, hρ_nH _ hnab, AddGrp.add_assoc]
      | inr hax =>
        have hna : ¬ H.carrier a := fun ha => hdisj a ha hax
        cases hb with
        | inl hb =>
          have habx : H.carrier (AddGrp.add (AddGrp.add a b) x) := by
            rw [hcomm a b, AddGrp.add_assoc]; exact H.add_mem hb hax
          have hnab : ¬ H.carrier (AddGrp.add a b) := fun hab => hdisj _ hab habx
          rw [hρ_nH a hna, hρ_H b hb, hρ_nH _ hnab]
          rw [AddGrp.add_assoc a x b, hcomm x b, ← AddGrp.add_assoc]
        | inr hbx =>
          have hnb : ¬ H.carrier b := fun hb => hdisj b hb hbx
          have heq : AddGrp.add a b = AddGrp.add (AddGrp.add a x) (AddGrp.add b x) := by
            rw [AddGrp.add_assoc a x, ← AddGrp.add_assoc x b x, hcomm x b,
                AddGrp.add_assoc b x x, h2 x, AddGrp.add_zero]
          have hab : H.carrier (AddGrp.add a b) := by rw [heq]; exact H.add_mem hax hbx
          rw [hρ_nH a hna, hρ_nH b hnb, hρ_H _ hab, heq]
    · intro a ha
      rw [hneg a, hneg (ρ a)]
    · intro n a ha
      cases hle2 n with
      | inl hn0 => rw [hn0, NAction.zero_smul, NAction.zero_smul, hρ_H AddGrp.zero H.zero_mem]
      | inr hn1 => rw [hn1, NAction.one_smul, NAction.one_smul]

private theorem char2_fin_retract {N : Type u} [RightNearRing N] {Γ : Type v} [AddGrp Γ] [NAction N Γ]
    (hle2 : ∀ n : N, n = AddGrp.zero ∨ n = RightNearRing.one)
    (h2 : ∀ g : Γ, AddGrp.add g g = AddGrp.zero)
    (k : Nat) (H : NSubgroup N Γ) (xs : Fin k → Γ) :
    ∃ (S : NSubgroup N Γ) (ρ : Γ → Γ),
      (∀ g, H.carrier g → S.carrier g) ∧
      (∀ l : Fin k, S.carrier (xs l)) ∧
      (∀ g, S.carrier g → H.carrier (ρ g)) ∧
      (∀ g, H.carrier g → ρ g = g) ∧
      ρ AddGrp.zero = AddGrp.zero ∧
      (∀ a b, S.carrier a → S.carrier b → ρ (AddGrp.add a b) = AddGrp.add (ρ a) (ρ b)) ∧
      (∀ a, S.carrier a → ρ (AddGrp.neg a) = AddGrp.neg (ρ a)) ∧
      (∀ (n : N) (a : Γ), S.carrier a → ρ (NAction.smul n a) = NAction.smul n (ρ a)) := by
  induction k generalizing H with
  | zero =>
    refine ⟨H, id, fun _ h => h, fun l => Fin.elim0 l, fun _ h => h, fun _ _ => rfl, rfl,
            fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨H₁, ρ₁, hH_H₁, hx0, hρ₁_mem, hρ₁_id, hρ₁_0, hρ₁_add, hρ₁_neg, hρ₁_smul⟩ :=
      char2_step_retract hle2 h2 H (xs ⟨0, Nat.zero_lt_succ k⟩)
    obtain ⟨S, ρ₂, hH₁_S, hxs', hρ₂_mem, hρ₂_id, hρ₂_0, hρ₂_add, hρ₂_neg, hρ₂_smul⟩ :=
      ih H₁ (fun i => xs i.succ)
    refine ⟨S, fun g => ρ₁ (ρ₂ g), fun g hg => hH₁_S g (hH_H₁ g hg), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      cases l using Fin.cases with
      | zero => exact hH₁_S _ hx0
      | succ i => exact hxs' i
    · intro g hg; exact hρ₁_mem _ (hρ₂_mem g hg)
    · intro g hg; dsimp only; rw [hρ₂_id g (hH_H₁ g hg), hρ₁_id g hg]
    · dsimp only; rw [hρ₂_0, hρ₁_0]
    · intro a b ha hb
      dsimp only; rw [hρ₂_add a b ha hb, hρ₁_add _ _ (hρ₂_mem a ha) (hρ₂_mem b hb)]
    · intro a ha
      dsimp only; rw [hρ₂_neg a ha, hρ₁_neg _ (hρ₂_mem a ha)]
    · intro n a ha
      dsimp only; rw [hρ₂_smul n a ha, hρ₁_smul n _ (hρ₂_mem a ha)]

/-- Theorem 4.2 (Near-Ring Fieldhouse Sufficiency for |N| ≤ 2):
    If every element of a zero-symmetric right near-ring N with 1 is 0 or 1
    (i.e. N ≅ {0} or N ≅ F₂), then every N-subgroup of every unital zero-symmetric N-group
    is pp-pure. -/
theorem card_le_two_implies_all_NSubgroups_pure {N : Type u} [RightNearRing N]
    (hle2 : ∀ n : N, n = AddGrp.zero ∨ n = RightNearRing.one)
    {Γ : Type v} [AddGrp Γ] [NAction N Γ] (H : NSubgroup N Γ) : IsPPPure H := by
  cases Classical.em ((RightNearRing.one : N) = AddGrp.zero) with
  | inl h10 =>
    intro k r m sys ps _ ⟨xs, hxs⟩
    refine ⟨xs, fun l => ?_, hxs⟩
    have h0 : xs l = AddGrp.zero := by
      rw [← NAction.one_smul (N := N) (xs l), h10, NAction.zero_smul]
    rw [h0]; exact H.zero_mem
  | inr h10 =>
    have h11 : AddGrp.add (RightNearRing.one : N) RightNearRing.one = AddGrp.zero := by
      cases hle2 (AddGrp.add RightNearRing.one RightNearRing.one) with
      | inl h => exact h
      | inr h =>
        have h' : AddGrp.add (RightNearRing.one : N) RightNearRing.one =
                  AddGrp.add RightNearRing.one AddGrp.zero := by rw [h, AddGrp.add_zero]
        exact False.elim (h10 (AddGrp.add_left_cancel h'))
    have h2 : ∀ g : Γ, AddGrp.add g g = AddGrp.zero := fun g => by
      have h := NAction.add_smul (RightNearRing.one : N) RightNearRing.one g
      rw [h11, NAction.zero_smul, NAction.one_smul] at h
      exact h.symm
    intro k r m sys ps hps ⟨xs, hxs⟩
    obtain ⟨S, ρ, hH_S, hxs_S, hρ_mem, hρ_id, hρ_0, hρ_add, hρ_neg, hρ_smul⟩ :=
      char2_fin_retract hle2 h2 k H xs
    refine ⟨fun l => ρ (xs l), fun l => hρ_mem _ (hxs_S l), fun i => ?_⟩
    have hps_S : ∀ j, S.carrier (ps j) := fun j => hH_S _ (hps j)
    have hps_eq : (fun j => ρ (ps j)) = ps := funext (fun j => hρ_id (ps j) (hps j))
    have h1 := (evalTerm_map_on S ρ hρ_0 hρ_add hρ_neg hρ_smul (sys i) xs ps hxs_S hps_S).2
    rw [hps_eq, hxs i, hρ_0] at h1
    exact h1.symm

/-- Pullback of a non-pp-pure M-subgroup along a surjective near-ring homomorphism N → M. -/
theorem pullback_not_isPPPure {N : Type u} {M : Type v} [RightNearRing N] [RightNearRing M]
    (f : NearRingHom N M) (hsurj : ∀ m : M, ∃ n : N, f.toFun n = m)
    {Γ : Type w} [AddGrp Γ] [instM : NAction M Γ]
    (H : NSubgroup M Γ) (hnp : ¬ IsPPPure H) :
    letI : NAction N Γ := NearRingHom.pullbackAction f Γ
    ∃ H' : NSubgroup N Γ, ¬ IsPPPure H' := by
  letI instN : NAction N Γ := NearRingHom.pullbackAction f Γ
  let H' : NSubgroup N Γ := {
    carrier := H.carrier
    zero_mem := H.zero_mem
    add_mem := H.add_mem
    neg_mem := H.neg_mem
    smul_mem := fun n _ hx => H.smul_mem (f.toFun n) hx
  }
  refine ⟨H', fun hpureN => hnp ?_⟩
  have liftTerm : ∀ {k r : Nat} (t : NTerm M k r),
      ∃ t' : NTerm N k r, ∀ (xs : Fin k → Γ) (ps : Fin r → Γ),
        @evalTerm N _ Γ _ instN k r t' xs ps = @evalTerm M _ Γ _ instM k r t xs ps := by
    intro k r t
    induction t with
    | var i => exact ⟨NTerm.var i, fun _ _ => rfl⟩
    | param j => exact ⟨NTerm.param j, fun _ _ => rfl⟩
    | zero => exact ⟨NTerm.zero, fun _ _ => rfl⟩
    | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨t₁', h₁⟩ := ih₁
      obtain ⟨t₂', h₂⟩ := ih₂
      exact ⟨NTerm.add t₁' t₂', fun xs ps => by
        change AddGrp.add (@evalTerm N _ Γ _ instN _ _ t₁' xs ps) (@evalTerm N _ Γ _ instN _ _ t₂' xs ps) =
               AddGrp.add (@evalTerm M _ Γ _ instM _ _ t₁ xs ps) (@evalTerm M _ Γ _ instM _ _ t₂ xs ps)
        rw [h₁, h₂]⟩
    | neg t₁ ih =>
      obtain ⟨t₁', h₁⟩ := ih
      exact ⟨NTerm.neg t₁', fun xs ps => by
        change AddGrp.neg (@evalTerm N _ Γ _ instN _ _ t₁' xs ps) =
               AddGrp.neg (@evalTerm M _ Γ _ instM _ _ t₁ xs ps)
        rw [h₁]⟩
    | smul m t₁ ih =>
      obtain ⟨t₁', h₁⟩ := ih
      obtain ⟨n, hn⟩ := hsurj m
      exact ⟨NTerm.smul n t₁', fun xs ps => by
        change instM.smul (f.toFun n) (@evalTerm N _ Γ _ instN _ _ t₁' xs ps) =
               instM.smul m (@evalTerm M _ Γ _ instM _ _ t₁ xs ps)
        rw [hn, h₁]⟩
  intro k r m sys ps hps ⟨xs, hxs⟩
  let sys' : Fin m → NTerm N k r := fun i => Classical.choose (liftTerm (sys i))
  have hsys' : ∀ i xs ps, @evalTerm N _ Γ _ instN k r (sys' i) xs ps =
                          @evalTerm M _ Γ _ instM k r (sys i) xs ps :=
    fun i => Classical.choose_spec (liftTerm (sys i))
  have hsolN : ∃ xs : Fin k → Γ, ∀ i : Fin m, @evalTerm N _ Γ _ instN k r (sys' i) xs ps = AddGrp.zero :=
    ⟨xs, fun i => by rw [hsys' i xs ps]; exact hxs i⟩
  obtain ⟨ys, hys_mem, hys_sol⟩ := hpureN k r m sys' ps hps hsolN
  exact ⟨ys, hys_mem, fun i => by rw [← hsys' i ys ps]; exact hys_sol i⟩

/-! ### Obstruction 1: Heisenberg Group H₃(F) for Fields of Characteristic ≠ 2 -/

structure Heisenberg3 (F : Type u) where
  x : F
  y : F
  z : F

section HeisenbergSection

variable {F : Type u} [FieldWithOne F]

private def h3Add (p q : Heisenberg3 F) : Heisenberg3 F :=
  ⟨AddGrp.add p.x q.x, AddGrp.add p.y q.y,
   AddGrp.add (AddGrp.add p.z q.z) (RightNearRing.mul p.x q.y)⟩

private def h3Neg (p : Heisenberg3 F) : Heisenberg3 F :=
  ⟨AddGrp.neg p.x, AddGrp.neg p.y,
   AddGrp.add (AddGrp.neg p.z) (RightNearRing.mul p.x p.y)⟩

instance instAddGrpHeisenberg3 : AddGrp (Heisenberg3 F) where
  zero := ⟨AddGrp.zero, AddGrp.zero, AddGrp.zero⟩
  add := h3Add
  neg := h3Neg
  add_assoc := by
    intro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ ⟨x3, y3, z3⟩
    simp only [h3Add, AddGrp.add_assoc, RightNearRing.right_distrib, CommRingWithOne.left_distrib]
    congr 1; congr 1; congr 1
    rw [CommRingWithOne.add_comm (RightNearRing.mul x1 y2),
        AddGrp.add_assoc z3,
        CommRingWithOne.add_comm (AddGrp.add (RightNearRing.mul x1 y3) (RightNearRing.mul x2 y3)) (RightNearRing.mul x1 y2),
        ← AddGrp.add_assoc (RightNearRing.mul x1 y2) (RightNearRing.mul x1 y3),
        CommRingWithOne.add_comm (AddGrp.add (RightNearRing.mul x1 y2) (RightNearRing.mul x1 y3)) (RightNearRing.mul x2 y3)]
  zero_add := by
    intro ⟨x, y, z⟩
    simp only [h3Add, AddGrp.zero_add, RightNearRing.zero_mul, AddGrp.add_zero]
  add_zero := by
    intro ⟨x, y, z⟩
    simp only [h3Add, AddGrp.add_zero, RightNearRing.mul_zero]
  add_left_neg := by
    intro ⟨x, y, z⟩
    simp only [h3Add, h3Neg, AddGrp.add_left_neg, RightNearRing.neg_mul]
    congr 1
    rw [AddGrp.add_assoc (AddGrp.neg z) (RightNearRing.mul x y) z,
        CommRingWithOne.add_comm (RightNearRing.mul x y) z,
        ← AddGrp.add_assoc (AddGrp.neg z) z, AddGrp.add_left_neg, AddGrp.zero_add,
        AddGrp.add_right_neg]
  add_right_neg := by
    intro ⟨x, y, z⟩
    simp only [h3Add, h3Neg, AddGrp.add_right_neg, CommRingWithOne.mul_neg]
    congr 1
    rw [← AddGrp.add_assoc z (AddGrp.neg z), AddGrp.add_right_neg, AddGrp.zero_add,
        AddGrp.add_right_neg]

/-- Unital zero-symmetric F-action on H₃(F) when char(F) ≠ 2. -/
@[instance_reducible]
def heisenbergNAction (inv2 : F)
    (hinv2 : RightNearRing.mul (AddGrp.add (RightNearRing.one : F) RightNearRing.one) inv2 = RightNearRing.one) :
    NAction F (Heisenberg3 F) where
  smul := fun r p =>
    ⟨RightNearRing.mul r p.x, RightNearRing.mul r p.y,
     AddGrp.add (RightNearRing.mul r p.z)
       (RightNearRing.mul (RightNearRing.mul (RightNearRing.mul r (AddGrp.sub r RightNearRing.one)) inv2)
         (RightNearRing.mul p.x p.y))⟩
  add_smul := by
    intro r s ⟨x, y, z⟩
    change Heisenberg3.mk _ _ _ = Heisenberg3.mk _ _ _
    congr 1
    · exact RightNearRing.right_distrib r s x
    · exact RightNearRing.right_distrib r s y
    · rw [RightNearRing.right_distrib r s z]
      have hcoeff :
          RightNearRing.mul (RightNearRing.mul (AddGrp.add r s) (AddGrp.sub (AddGrp.add r s) RightNearRing.one)) inv2 =
          AddGrp.add
            (AddGrp.add (RightNearRing.mul (RightNearRing.mul r (AddGrp.sub r RightNearRing.one)) inv2)
                        (RightNearRing.mul (RightNearRing.mul s (AddGrp.sub s RightNearRing.one)) inv2))
            (RightNearRing.mul r s) := by
        have h2rs : RightNearRing.mul (AddGrp.add (RightNearRing.mul r s) (RightNearRing.mul r s)) inv2 =
                    RightNearRing.mul r s := by
          have h1 : AddGrp.add (RightNearRing.mul r s) (RightNearRing.mul r s) =
                    RightNearRing.mul (AddGrp.add (RightNearRing.one : F) RightNearRing.one) (RightNearRing.mul r s) := by
            rw [RightNearRing.right_distrib, RightNearRing.one_mul]
          rw [h1, CommRingWithOne.mul_comm (AddGrp.add (RightNearRing.one : F) RightNearRing.one),
              RightNearRing.mul_assoc, CommRingWithOne.mul_comm (AddGrp.add (RightNearRing.one : F) RightNearRing.one),
              CommRingWithOne.mul_comm inv2, hinv2, RightNearRing.mul_one]
        rw [← h2rs, ← RightNearRing.right_distrib, ← RightNearRing.right_distrib]
        apply congrArg (fun t => RightNearRing.mul t inv2)
        simp only [AddGrp.sub, RightNearRing.right_distrib, CommRingWithOne.left_distrib,
                   CommRingWithOne.mul_neg, RightNearRing.mul_one, CommRingWithOne.neg_add]
        rw [CommRingWithOne.mul_comm s r]
        have hrearr2 : ∀ a b c d e f : F,
            AddGrp.add (AddGrp.add (AddGrp.add a b) (AddGrp.add d e)) (AddGrp.add c f) =
            AddGrp.add (AddGrp.add (AddGrp.add a c) (AddGrp.add e f)) (AddGrp.add b d) := by
          intro a b c d e f
          have h4 : ∀ p q u v : F,
              AddGrp.add (AddGrp.add p q) (AddGrp.add u v) =
              AddGrp.add (AddGrp.add p u) (AddGrp.add q v) := fun p q u v => by
            rw [AddGrp.add_assoc p q, ← AddGrp.add_assoc q u v, CommRingWithOne.add_comm q u,
                AddGrp.add_assoc u q v, ← AddGrp.add_assoc p u]
          calc
            AddGrp.add (AddGrp.add (AddGrp.add a b) (AddGrp.add d e)) (AddGrp.add c f)
              = AddGrp.add (AddGrp.add (AddGrp.add a b) (AddGrp.add e d)) (AddGrp.add c f) := by
                rw [CommRingWithOne.add_comm d e]
            _ = AddGrp.add (AddGrp.add (AddGrp.add a e) (AddGrp.add b d)) (AddGrp.add c f) := by
                rw [h4 a b e d]
            _ = AddGrp.add (AddGrp.add (AddGrp.add a e) (AddGrp.add c f)) (AddGrp.add b d) := by
                rw [AddGrp.add_assoc (AddGrp.add a e), CommRingWithOne.add_comm (AddGrp.add b d),
                    ← AddGrp.add_assoc (AddGrp.add a e)]
            _ = AddGrp.add (AddGrp.add (AddGrp.add a c) (AddGrp.add e f)) (AddGrp.add b d) := by
                rw [h4 a e c f]
        exact hrearr2 (RightNearRing.mul r r) (RightNearRing.mul r s) (AddGrp.neg r)
                      (RightNearRing.mul r s) (RightNearRing.mul s s) (AddGrp.neg s)
      rw [hcoeff, RightNearRing.right_distrib, RightNearRing.right_distrib]
      have hxy : RightNearRing.mul (RightNearRing.mul r s) (RightNearRing.mul x y) =
                 RightNearRing.mul (RightNearRing.mul r x) (RightNearRing.mul s y) := by
        rw [RightNearRing.mul_assoc r s, ← RightNearRing.mul_assoc s x y,
            CommRingWithOne.mul_comm s x, RightNearRing.mul_assoc x s y, ← RightNearRing.mul_assoc]
      rw [hxy, ← AddGrp.add_assoc (AddGrp.add (RightNearRing.mul r z) (RightNearRing.mul s z))]
      congr 1
      rw [AddGrp.add_assoc (RightNearRing.mul r z) (RightNearRing.mul s z),
          ← AddGrp.add_assoc (RightNearRing.mul s z),
          CommRingWithOne.add_comm (RightNearRing.mul s z),
          AddGrp.add_assoc _ (RightNearRing.mul s z),
          ← AddGrp.add_assoc]
  mul_smul := by
    intro r s ⟨x, y, z⟩
    change Heisenberg3.mk _ _ _ = Heisenberg3.mk _ _ _
    congr 1
    · exact RightNearRing.mul_assoc r s x
    · exact RightNearRing.mul_assoc r s y
    · rw [CommRingWithOne.left_distrib, RightNearRing.mul_assoc r s z, AddGrp.add_assoc]
      congr 1
      have h2 : RightNearRing.mul (RightNearRing.mul (RightNearRing.mul r (AddGrp.sub r RightNearRing.one)) inv2)
                  (RightNearRing.mul (RightNearRing.mul s x) (RightNearRing.mul s y)) =
                RightNearRing.mul (RightNearRing.mul (RightNearRing.mul (RightNearRing.mul r (AddGrp.sub r RightNearRing.one))
                  (RightNearRing.mul s s)) inv2) (RightNearRing.mul x y) := by
        have hsxy : RightNearRing.mul (RightNearRing.mul s x) (RightNearRing.mul s y) =
                    RightNearRing.mul (RightNearRing.mul s s) (RightNearRing.mul x y) := by
          rw [RightNearRing.mul_assoc s x, ← RightNearRing.mul_assoc x s y,
              CommRingWithOne.mul_comm x s, RightNearRing.mul_assoc s x y, ← RightNearRing.mul_assoc]
        rw [hsxy, ← RightNearRing.mul_assoc,
            RightNearRing.mul_assoc (RightNearRing.mul r (AddGrp.sub r RightNearRing.one)) inv2 (RightNearRing.mul s s),
            CommRingWithOne.mul_comm inv2 (RightNearRing.mul s s),
            ← RightNearRing.mul_assoc (RightNearRing.mul r (AddGrp.sub r RightNearRing.one)) (RightNearRing.mul s s) inv2]
      have h1 : RightNearRing.mul r (RightNearRing.mul (RightNearRing.mul (RightNearRing.mul s (AddGrp.sub s RightNearRing.one)) inv2)
                  (RightNearRing.mul x y)) =
                RightNearRing.mul (RightNearRing.mul (RightNearRing.mul r (RightNearRing.mul s (AddGrp.sub s RightNearRing.one))) inv2)
                  (RightNearRing.mul x y) := by
        rw [← RightNearRing.mul_assoc r, ← RightNearRing.mul_assoc r]
      rw [h1, h2, ← RightNearRing.right_distrib, ← RightNearRing.right_distrib]
      congr 2
      simp only [AddGrp.sub, RightNearRing.right_distrib, CommRingWithOne.left_distrib,
                 CommRingWithOne.mul_neg, RightNearRing.mul_one]
      have hrs1 : RightNearRing.mul (RightNearRing.mul r s) (RightNearRing.mul r s) =
                  RightNearRing.mul (RightNearRing.mul r r) (RightNearRing.mul s s) := by
        rw [RightNearRing.mul_assoc r s, ← RightNearRing.mul_assoc s r s,
            CommRingWithOne.mul_comm s r, RightNearRing.mul_assoc r s s, ← RightNearRing.mul_assoc]
      rw [hrs1, RightNearRing.neg_mul,
          CommRingWithOne.add_comm (RightNearRing.mul r (RightNearRing.mul s s)) (AddGrp.neg (RightNearRing.mul r s)),
          AddGrp.add_assoc (AddGrp.neg (RightNearRing.mul r s)),
          CommRingWithOne.add_comm (RightNearRing.mul (RightNearRing.mul r r) (RightNearRing.mul s s))
            (AddGrp.neg (RightNearRing.mul r (RightNearRing.mul s s))),
          ← AddGrp.add_assoc (RightNearRing.mul r (RightNearRing.mul s s)),
          AddGrp.add_right_neg, AddGrp.zero_add, CommRingWithOne.add_comm]
  one_smul := by
    intro ⟨x, y, z⟩
    simp only [RightNearRing.one_mul, AddGrp.sub_self, RightNearRing.zero_mul, AddGrp.add_zero]
  smul_zero := by
    intro r
    simp only [AddGrp.zero, RightNearRing.mul_zero, AddGrp.add_zero]

/-- Theorem 4.3: Over any field F with char(F) ≠ 2, the center Z(H₃(F)) is an F-ideal
    of the unital F-group H₃(F) that is NOT pp-pure. -/
theorem heisenberg_center_not_isPPPure (h2 : AddGrp.add (RightNearRing.one : F) RightNearRing.one ≠ AddGrp.zero) :
    ∃ (instA : NAction F (Heisenberg3 F)) (Z : @NIdeal F _ (Heisenberg3 F) instAddGrpHeisenberg3 instA),
      ¬ @IsPPPure F _ (Heisenberg3 F) instAddGrpHeisenberg3 instA Z.toNSubgroup := by
  obtain ⟨inv2, hinv2⟩ := FieldWithOne.exists_mul_inv (AddGrp.add (RightNearRing.one : F) RightNearRing.one) h2
  letI instA : NAction F (Heisenberg3 F) := heisenbergNAction inv2 hinv2
  let Z : NIdeal F (Heisenberg3 F) := {
    carrier := fun p => p.x = AddGrp.zero ∧ p.y = AddGrp.zero
    zero_mem := ⟨rfl, rfl⟩
    add_mem := by
      intro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
      change x1 = AddGrp.zero at hx1; change y1 = AddGrp.zero at hy1
      change x2 = AddGrp.zero at hx2; change y2 = AddGrp.zero at hy2
      subst hx1; subst hy1; subst hx2; subst hy2
      exact ⟨AddGrp.zero_add _, AddGrp.zero_add _⟩
    neg_mem := by
      intro ⟨x, y, z⟩ ⟨hx, hy⟩
      change x = AddGrp.zero at hx; change y = AddGrp.zero at hy
      subst hx; subst hy
      exact ⟨AddGrp.neg_zero, AddGrp.neg_zero⟩
    smul_mem := by
      intro r ⟨x, y, z⟩ ⟨hx, hy⟩
      change x = AddGrp.zero at hx; change y = AddGrp.zero at hy
      subst hx; subst hy
      exact ⟨RightNearRing.mul_zero r, RightNearRing.mul_zero r⟩
    normal_mem := by
      intro ⟨gx, gy, gz⟩ ⟨kx, ky, kz⟩ ⟨hkx, hky⟩
      change kx = AddGrp.zero at hkx; change ky = AddGrp.zero at hky
      subst hkx; subst hky
      exact ⟨by change AddGrp.add (AddGrp.add gx AddGrp.zero) (AddGrp.neg gx) = AddGrp.zero
                rw [AddGrp.add_zero, AddGrp.add_right_neg],
             by change AddGrp.add (AddGrp.add gy AddGrp.zero) (AddGrp.neg gy) = AddGrp.zero
                rw [AddGrp.add_zero, AddGrp.add_right_neg]⟩
    ideal_smul := by
      intro r ⟨gx, gy, gz⟩ ⟨kx, ky, kz⟩ ⟨hkx, hky⟩
      change kx = AddGrp.zero at hkx; change ky = AddGrp.zero at hky
      subst hkx; subst hky
      exact ⟨by change AddGrp.add (RightNearRing.mul r (AddGrp.add gx AddGrp.zero)) (AddGrp.neg (RightNearRing.mul r gx)) = AddGrp.zero
                rw [AddGrp.add_zero, AddGrp.add_right_neg],
             by change AddGrp.add (RightNearRing.mul r (AddGrp.add gy AddGrp.zero)) (AddGrp.neg (RightNearRing.mul r gy)) = AddGrp.zero
                rw [AddGrp.add_zero, AddGrp.add_right_neg]⟩
  }
  refine ⟨instA, Z, fun hpure => ?_⟩
  let t : NTerm F 2 1 :=
    NTerm.add
      (NTerm.add (NTerm.add (NTerm.var ⟨0, by decide⟩) (NTerm.var ⟨1, by decide⟩))
                 (NTerm.add (NTerm.neg (NTerm.var ⟨0, by decide⟩)) (NTerm.neg (NTerm.var ⟨1, by decide⟩))))
      (NTerm.neg (NTerm.param ⟨0, by decide⟩))
  let sys : Fin 1 → NTerm F 2 1 := fun _ => t
  let p0 : Heisenberg3 F := ⟨AddGrp.zero, AddGrp.zero, RightNearRing.one⟩
  let ps : Fin 1 → Heisenberg3 F := fun _ => p0
  have hps : ∀ j : Fin 1, Z.toNSubgroup.carrier (ps j) := fun _ => ⟨rfl, rfl⟩
  have hsol : ∃ xs : Fin 2 → Heisenberg3 F, ∀ i : Fin 1, evalTerm (sys i) xs ps = AddGrp.zero := by
    let u : Heisenberg3 F := ⟨RightNearRing.one, AddGrp.zero, AddGrp.zero⟩
    let v : Heisenberg3 F := ⟨AddGrp.zero, RightNearRing.one, AddGrp.zero⟩
    refine ⟨fun l => if l.1 = 0 then u else v, fun _ => ?_⟩
    change AddGrp.add (AddGrp.add (AddGrp.add u v) (AddGrp.add (AddGrp.neg u) (AddGrp.neg v))) (AddGrp.neg p0) = AddGrp.zero
    simp only [p0, u, v, AddGrp.add, AddGrp.neg, AddGrp.zero, h3Add, h3Neg,
               AddGrp.zero_add, AddGrp.add_zero, RightNearRing.mul_zero, RightNearRing.zero_mul,
               RightNearRing.neg_mul, CommRingWithOne.mul_neg, AddGrp.neg_neg,
               RightNearRing.one_mul, AddGrp.neg_zero, AddGrp.add_assoc, AddGrp.add_right_neg]
  obtain ⟨ys, hys_mem, hys_sol⟩ := hpure 2 1 1 sys ps hps hsol
  have hy0 := hys_mem ⟨0, by decide⟩
  have hy1 := hys_mem ⟨1, by decide⟩
  have h0 := hys_sol ⟨0, by decide⟩
  cases h_y0 : ys ⟨0, by decide⟩ with
  | mk x0 y0 z0 =>
    rw [h_y0] at hy0
    cases h_y1 : ys ⟨1, by decide⟩ with
    | mk x1 y1 z1 =>
      rw [h_y1] at hy1
      obtain ⟨hx0, hy0'⟩ := hy0
      obtain ⟨hx1, hy1'⟩ := hy1
      change x0 = AddGrp.zero at hx0; change y0 = AddGrp.zero at hy0'
      change x1 = AddGrp.zero at hx1; change y1 = AddGrp.zero at hy1'
      subst hx0; subst hy0'; subst hx1; subst hy1'
      simp only [sys, t, ps, p0, evalTerm, h_y0, h_y1, AddGrp.add, AddGrp.neg, AddGrp.zero,
                 h3Add, h3Neg, AddGrp.add_zero, RightNearRing.mul_zero, AddGrp.neg_zero] at h0
      have hz := congrArg Heisenberg3.z h0
      simp only at hz
      have hcomm_z : AddGrp.add (AddGrp.add z0 z1) (AddGrp.add (AddGrp.neg z0) (AddGrp.neg z1)) = AddGrp.zero := by
        rw [AddGrp.add_assoc z0 z1, ← AddGrp.add_assoc z1 (AddGrp.neg z0),
            CommRingWithOne.add_comm z1 (AddGrp.neg z0), AddGrp.add_assoc (AddGrp.neg z0) z1,
            AddGrp.add_right_neg, AddGrp.add_zero, AddGrp.add_right_neg]
      rw [hcomm_z, AddGrp.zero_add] at hz
      have h10 : (RightNearRing.one : F) = AddGrp.zero := by
        have h := congrArg AddGrp.neg hz
        rw [AddGrp.neg_neg, AddGrp.neg_zero] at h
        exact h
      exact FieldWithOne.one_ne_zero h10

end HeisenbergSection

/-! ### Obstruction 2: Frobenius Twist Γ_Frob(F) for Fields of Characteristic 2 with |F| ≥ 4 -/

structure FrobTwist (F : Type u) where
  fst : F
  snd : F

section FrobSection

variable {F : Type u} [FieldWithOne F]

instance instAddGrpFrobTwist : AddGrp (FrobTwist F) where
  zero := ⟨AddGrp.zero, AddGrp.zero⟩
  add := fun p q => ⟨AddGrp.add p.fst q.fst, AddGrp.add p.snd q.snd⟩
  neg := fun p => ⟨AddGrp.neg p.fst, AddGrp.neg p.snd⟩
  add_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    simp only [AddGrp.add_assoc]
  zero_add := fun ⟨a1, a2⟩ => by simp only [AddGrp.zero_add]
  add_zero := fun ⟨a1, a2⟩ => by simp only [AddGrp.add_zero]
  add_left_neg := fun ⟨a1, a2⟩ => by simp only [AddGrp.add_left_neg]
  add_right_neg := fun ⟨a1, a2⟩ => by simp only [AddGrp.add_right_neg]

/-- Unital zero-symmetric F-action on F × F using the Frobenius endomorphism r ↦ r²
    for any field F of characteristic 2. -/
@[instance_reducible]
noncomputable def frobNAction
    (hchar2 : AddGrp.add (RightNearRing.one : F) RightNearRing.one = AddGrp.zero) :
    NAction F (FrobTwist F) := by
  letI : DecidableEq F := fun a b => Classical.propDecidable (a = b)
  have h2x : ∀ a : F, AddGrp.add a a = AddGrp.zero := fun a => by
    have h := RightNearRing.right_distrib (RightNearRing.one : F) RightNearRing.one a
    rw [hchar2, RightNearRing.zero_mul, RightNearRing.one_mul] at h
    exact h.symm
  have hfrob_add : ∀ r s : F,
      RightNearRing.mul (AddGrp.add r s) (AddGrp.add r s) =
      AddGrp.add (RightNearRing.mul r r) (RightNearRing.mul s s) := fun r s => by
    rw [RightNearRing.right_distrib, CommRingWithOne.left_distrib, CommRingWithOne.left_distrib,
        CommRingWithOne.mul_comm s r, AddGrp.add_assoc (RightNearRing.mul r r),
        ← AddGrp.add_assoc (RightNearRing.mul r s) (RightNearRing.mul r s),
        h2x (RightNearRing.mul r s), AddGrp.zero_add]
  exact {
    smul := fun r p =>
      if p.snd = AddGrp.zero then ⟨RightNearRing.mul r p.fst, AddGrp.zero⟩
      else ⟨RightNearRing.mul (RightNearRing.mul r r) p.fst,
            RightNearRing.mul (RightNearRing.mul r r) p.snd⟩
    add_smul := by
      intro r s ⟨x, y⟩
      simp only
      split
      · simp only [AddGrp.add, RightNearRing.right_distrib, AddGrp.zero_add]
      · simp only [AddGrp.add, hfrob_add, RightNearRing.right_distrib]
    mul_smul := by
      intro r s ⟨x, y⟩
      simp only
      split
      · rename_i hy
        simp only [↓reduceIte, RightNearRing.mul_assoc]
      · rename_i hy
        have hsq : RightNearRing.mul (RightNearRing.mul r s) (RightNearRing.mul r s) =
                   RightNearRing.mul (RightNearRing.mul r r) (RightNearRing.mul s s) := by
          rw [RightNearRing.mul_assoc r s, ← RightNearRing.mul_assoc s r s,
              CommRingWithOne.mul_comm s r, RightNearRing.mul_assoc r s s, ← RightNearRing.mul_assoc]
        split
        · rename_i hs2y
          have hs0 : s = AddGrp.zero := by
            rcases FieldWithOne.mul_eq_zero_iff.mp hs2y with hs2 | hy0
            · rcases FieldWithOne.mul_eq_zero_iff.mp hs2 with h | h <;> exact h
            · exact False.elim (hy hy0)
          subst hs0
          simp only [RightNearRing.mul_zero, RightNearRing.zero_mul]
        · simp only [hsq, RightNearRing.mul_assoc]
    one_smul := by
      intro ⟨x, y⟩
      simp only
      split
      · rename_i hy; subst hy; simp only [RightNearRing.one_mul]
      · simp only [RightNearRing.one_mul]
    smul_zero := by
      intro r
      simp only [AddGrp.zero, ↓reduceIte, RightNearRing.mul_zero]
  }

/-- Theorem 4.4: Over any field F with char(F) = 2 and |F| ≥ 4 (∃ a ∉ {0, 1}),
    the F-subgroup F × {0} of FrobTwist F is NOT pp-pure. -/
theorem frobTwist_not_isPPPure
    (hchar2 : AddGrp.add (RightNearRing.one : F) RightNearRing.one = AddGrp.zero)
    (a : F) (ha0 : a ≠ AddGrp.zero) (ha1 : a ≠ RightNearRing.one) :
    ∃ (instA : NAction F (FrobTwist F)) (H : @NSubgroup F _ (FrobTwist F) instAddGrpFrobTwist instA),
      ¬ @IsPPPure F _ (FrobTwist F) instAddGrpFrobTwist instA H := by
  letI : DecidableEq F := fun a b => Classical.propDecidable (a = b)
  letI instA : NAction F (FrobTwist F) := frobNAction hchar2
  have h2x : ∀ z : F, AddGrp.add z z = AddGrp.zero := fun z => by
    have h := RightNearRing.right_distrib (RightNearRing.one : F) RightNearRing.one z
    rw [hchar2, RightNearRing.zero_mul, RightNearRing.one_mul] at h
    exact h.symm
  have hneg : ∀ z : F, AddGrp.neg z = z := fun z =>
    AddGrp.add_right_cancel (by rw [AddGrp.add_left_neg, h2x z])
  let H : NSubgroup F (FrobTwist F) := {
    carrier := fun p => p.snd = AddGrp.zero
    zero_mem := rfl
    add_mem := by
      intro ⟨x1, y1⟩ ⟨x2, y2⟩ hy1 hy2
      change y1 = AddGrp.zero at hy1; change y2 = AddGrp.zero at hy2
      subst hy1; subst hy2; exact AddGrp.zero_add _
    neg_mem := by
      intro ⟨x, y⟩ hy; change y = AddGrp.zero at hy; subst hy; exact AddGrp.neg_zero
    smul_mem := by
      intro r ⟨x, y⟩ hy
      change y = AddGrp.zero at hy; subst hy
      change FrobTwist.snd (if (AddGrp.zero : F) = AddGrp.zero then
        FrobTwist.mk (RightNearRing.mul r x) AddGrp.zero else _) = AddGrp.zero
      simp only [↓reduceIte]
  }
  refine ⟨instA, H, fun hpure => ?_⟩
  let d : F := AddGrp.add a (RightNearRing.mul a a)
  have hd0 : d ≠ AddGrp.zero := by
    intro hd
    have haa : RightNearRing.mul a a = a := by
      have h1 : AddGrp.add a (AddGrp.add a (RightNearRing.mul a a)) = AddGrp.add a AddGrp.zero :=
        congrArg (AddGrp.add a) hd
      rw [← AddGrp.add_assoc, h2x a, AddGrp.zero_add, AddGrp.add_zero] at h1
      exact h1
    have hfac : RightNearRing.mul a (AddGrp.add a RightNearRing.one) = AddGrp.zero := by
      rw [CommRingWithOne.left_distrib, RightNearRing.mul_one, haa, h2x a]
    rcases FieldWithOne.mul_eq_zero_iff.mp hfac with h | h
    · exact ha0 h
    · have h1 : a = RightNearRing.one := by
        have h' := congrArg (fun t => AddGrp.add t RightNearRing.one) h
        rw [AddGrp.add_assoc, hchar2, AddGrp.add_zero, AddGrp.zero_add] at h'
        exact h'
      exact ha1 h1
  let t : NTerm F 2 1 :=
    NTerm.add
      (NTerm.add (NTerm.smul a (NTerm.add (NTerm.var ⟨0, by decide⟩) (NTerm.var ⟨1, by decide⟩)))
                 (NTerm.neg (NTerm.smul a (NTerm.var ⟨0, by decide⟩))))
      (NTerm.add (NTerm.neg (NTerm.smul a (NTerm.var ⟨1, by decide⟩)))
                 (NTerm.neg (NTerm.param ⟨0, by decide⟩)))
  let sys : Fin 1 → NTerm F 2 1 := fun _ => t
  let ps : Fin 1 → FrobTwist F := fun _ => ⟨d, AddGrp.zero⟩
  have hps : ∀ j : Fin 1, H.carrier (ps j) := fun _ => rfl
  have hsmul0 : ∀ (r x : F), NAction.smul r (FrobTwist.mk x AddGrp.zero) =
      FrobTwist.mk (RightNearRing.mul r x) AddGrp.zero := fun r x => by
    change (if (AddGrp.zero : F) = AddGrp.zero then _ else _) = _
    simp only [↓reduceIte]
  have hsmul1 : ∀ (r x y : F), y ≠ AddGrp.zero → NAction.smul r (FrobTwist.mk x y) =
      FrobTwist.mk (RightNearRing.mul (RightNearRing.mul r r) x)
                   (RightNearRing.mul (RightNearRing.mul r r) y) := fun r x y hy => by
    change (if y = AddGrp.zero then _ else _) = _
    simp only [hy, ↓reduceIte]
  have hsol : ∃ xs : Fin 2 → FrobTwist F, ∀ i : Fin 1, evalTerm (sys i) xs ps = AddGrp.zero := by
    let u : FrobTwist F := ⟨RightNearRing.one, RightNearRing.one⟩
    let v : FrobTwist F := ⟨AddGrp.zero, RightNearRing.one⟩
    refine ⟨fun l => if l.1 = 0 then u else v, fun _ => ?_⟩
    have h10 : (RightNearRing.one : F) ≠ AddGrp.zero := FieldWithOne.one_ne_zero
    change AddGrp.add
      (AddGrp.add (NAction.smul a (AddGrp.add u v)) (AddGrp.neg (NAction.smul a u)))
      (AddGrp.add (AddGrp.neg (NAction.smul a v)) (AddGrp.neg (FrobTwist.mk d AddGrp.zero))) =
      AddGrp.zero
    have huv : AddGrp.add u v = FrobTwist.mk RightNearRing.one AddGrp.zero := by
      change FrobTwist.mk (AddGrp.add RightNearRing.one AddGrp.zero)
                          (AddGrp.add RightNearRing.one RightNearRing.one) = _
      rw [AddGrp.add_zero, hchar2]
    rw [huv, hsmul0, hsmul1 a RightNearRing.one RightNearRing.one h10,
        hsmul1 a AddGrp.zero RightNearRing.one h10]
    change FrobTwist.mk _ _ = FrobTwist.mk AddGrp.zero AddGrp.zero
    simp only [AddGrp.add, AddGrp.neg, d, RightNearRing.mul_one, RightNearRing.mul_zero, hneg,
               AddGrp.add_zero, AddGrp.zero_add, h2x]
  obtain ⟨ys, hys_mem, hys_sol⟩ := hpure 2 1 1 sys ps hps hsol
  have hy0 : (ys ⟨0, by decide⟩).snd = AddGrp.zero := hys_mem ⟨0, by decide⟩
  have hy1 : (ys ⟨1, by decide⟩).snd = AddGrp.zero := hys_mem ⟨1, by decide⟩
  have h0 := hys_sol ⟨0, by decide⟩
  cases h_y0 : ys ⟨0, by decide⟩ with
  | mk x0 y0 =>
    rw [h_y0] at hy0
    cases h_y1 : ys ⟨1, by decide⟩ with
    | mk x1 y1 =>
      rw [h_y1] at hy1
      subst hy0; subst hy1
      change AddGrp.add
        (AddGrp.add (NAction.smul a (AddGrp.add (ys ⟨0, by decide⟩) (ys ⟨1, by decide⟩)))
                    (AddGrp.neg (NAction.smul a (ys ⟨0, by decide⟩))))
        (AddGrp.add (AddGrp.neg (NAction.smul a (ys ⟨1, by decide⟩)))
                    (AddGrp.neg (FrobTwist.mk d AddGrp.zero))) = AddGrp.zero at h0
      rw [h_y0, h_y1] at h0
      have hadd0 : AddGrp.add (FrobTwist.mk x0 AddGrp.zero) (FrobTwist.mk x1 AddGrp.zero) =
                   FrobTwist.mk (AddGrp.add x0 x1) AddGrp.zero := by
        change FrobTwist.mk (AddGrp.add x0 x1) (AddGrp.add AddGrp.zero AddGrp.zero) = _
        rw [AddGrp.zero_add]
      rw [hadd0, hsmul0, hsmul0, hsmul0] at h0
      have hfst := congrArg FrobTwist.fst h0
      change AddGrp.add
        (AddGrp.add (RightNearRing.mul a (AddGrp.add x0 x1)) (AddGrp.neg (RightNearRing.mul a x0)))
        (AddGrp.add (AddGrp.neg (RightNearRing.mul a x1)) (AddGrp.neg d)) = AddGrp.zero at hfst
      simp only [hneg] at hfst
      rw [CommRingWithOne.left_distrib, AddGrp.add_assoc (RightNearRing.mul a x0),
          CommRingWithOne.add_comm (RightNearRing.mul a x1) (RightNearRing.mul a x0),
          ← AddGrp.add_assoc (RightNearRing.mul a x0) (RightNearRing.mul a x0),
          h2x (RightNearRing.mul a x0), AddGrp.zero_add,
          ← AddGrp.add_assoc (RightNearRing.mul a x1) (RightNearRing.mul a x1),
          h2x (RightNearRing.mul a x1), AddGrp.zero_add] at hfst
      exact hd0 hfst

end FrobSection

/-! ### Complete Fieldhouse Characterization for All Commutative Rings as Near-Rings -/

section CommRingFieldhouse

/-- Subset order on predicates α → Prop. -/
private def SubPred {α : Type u} (A B : α → Prop) : Prop := ∀ x, A x → B x

private theorem subPred_refl {α : Type u} (A : α → Prop) : SubPred A A := fun _ h => h

private theorem subPred_trans {α : Type u} {A B C : α → Prop}
    (h1 : SubPred A B) (h2 : SubPred B C) : SubPred A C := fun x hx => h2 x (h1 x hx)

private theorem subPred_antisymm {α : Type u} {A B : α → Prop}
    (h1 : SubPred A B) (h2 : SubPred B A) : A = B :=
  funext fun x => propext ⟨h1 x, h2 x⟩

/-- Zorn's Lemma for predicates on α (Bourbaki-Witt tower proof, Init-only). -/
private theorem zorn_pred {α : Type u} (P : (α → Prop) → Prop) (I₀ : α → Prop) (hI₀ : P I₀)
    (hchain : ∀ C : (α → Prop) → Prop,
      (∀ A, C A → P A) →
      (∃ A, C A) →
      (∀ A B, C A → C B → SubPred A B ∨ SubPred B A) →
      P (fun x => ∃ A, C A ∧ A x)) :
    ∃ M : α → Prop, P M ∧ SubPred I₀ M ∧ ∀ B, P B → SubPred M B → B = M := by
  apply Classical.byContradiction; intro hno
  have hstep_ex : ∀ A, P A → SubPred I₀ A → ∃ B, P B ∧ SubPred A B ∧ B ≠ A := by
    intro A hPA hI₀A
    apply Classical.byContradiction; intro hmax
    apply hno
    refine ⟨A, hPA, hI₀A, fun B hPB hAB => ?_⟩
    apply Classical.byContradiction; intro hne
    exact hmax ⟨B, hPB, hAB, hne⟩
  letI : ∀ A, Decidable (P A ∧ SubPred I₀ A) := fun A => Classical.propDecidable _
  let f : (α → Prop) → (α → Prop) := fun A =>
    if h : P A ∧ SubPred I₀ A then Classical.choose (hstep_ex A h.1 h.2) else A
  have hf_spec : ∀ A, P A → SubPred I₀ A → P (f A) ∧ SubPred A (f A) ∧ f A ≠ A := by
    intro A hPA hI₀A
    have h : P A ∧ SubPred I₀ A := ⟨hPA, hI₀A⟩
    simp only [f, h]
    exact Classical.choose_spec (hstep_ex A hPA hI₀A)
  -- Define the Bourbaki-Witt tower inductively
  let Reach : (α → Prop) → Prop := fun X =>
    ∀ W : (α → Prop) → Prop,
      W I₀ →
      (∀ A, W A → W (f A)) →
      (∀ C : (α → Prop) → Prop, (∀ A, C A → W A) → (∃ A, C A) →
        (∀ A B, C A → C B → SubPred A B ∨ SubPred B A) → W (fun x => ∃ A, C A ∧ A x)) →
      W X
  have hReach_base : Reach I₀ := fun _ h0 _ _ => h0
  have hReach_step : ∀ {A}, Reach A → Reach (f A) := fun hA W h0 hs hl => hs _ (hA W h0 hs hl)
  have hReach_lim : ∀ {C : (α → Prop) → Prop},
      (∀ A, C A → Reach A) → (∃ A, C A) →
      (∀ A B, C A → C B → SubPred A B ∨ SubPred B A) →
      Reach (fun x => ∃ A, C A ∧ A x) :=
    fun {C} hC hne hch W h0 hs hl => hl C (fun A hA => hC A hA W h0 hs hl) hne hch
  have hReach_P : ∀ {A}, Reach A → P A ∧ SubPred I₀ A := by
    intro A hA
    exact hA (fun X => P X ∧ SubPred I₀ X) ⟨hI₀, subPred_refl I₀⟩
      (fun B ⟨hPB, hI₀B⟩ =>
        let ⟨hPf, hBf, _⟩ := hf_spec B hPB hI₀B
        ⟨hPf, subPred_trans hI₀B hBf⟩)
      (fun C hC hne hch =>
        ⟨hchain C (fun B hB => (hC B hB).1) hne hch,
         fun x hx => let ⟨B, hB⟩ := hne; ⟨B, hB, (hC B hB).2 x hx⟩⟩)
  -- Key lemma: every element of Reach is a "normal" (comparable) element
  have hcomp_of_piv : ∀ {A}, Reach A →
      (∀ B, Reach B → SubPred B A → B = A ∨ SubPred (f B) A) →
      ∀ B, Reach B → SubPred B A ∨ SubPred (f A) B := by
    intro A hA hApiv B hB
    have h := hB (fun X => Reach X ∧ (SubPred X A ∨ SubPred (f A) X))
      ⟨hReach_base, Or.inl (hReach_P hA).2⟩
      (fun X ⟨hRX, hX⟩ => ⟨hReach_step hRX, by
        cases hX with
        | inl hXA =>
          cases hApiv X hRX hXA with
          | inl hEq => subst hEq; exact Or.inr (subPred_refl (f X))
          | inr hfXA => exact Or.inl hfXA
        | inr hfAX =>
          have ⟨hPX, hI₀X⟩ := hReach_P hRX
          exact Or.inr (subPred_trans hfAX (hf_spec X hPX hI₀X).2.1)⟩)
      (fun C hC hne hch => ⟨hReach_lim (fun X hX => (hC X hX).1) hne hch, by
        cases Classical.em (∀ X, C X → SubPred X A) with
        | inl hall => exact Or.inl (fun x ⟨X, hCX, hx⟩ => hall X hCX x hx)
        | inr hnotall =>
          right
          have hex : ∃ X, C X ∧ ¬ SubPred X A := by
            apply Classical.byContradiction; intro h1
            apply hnotall; intro X hCX
            apply Classical.byContradiction; intro h2
            exact h1 ⟨X, hCX, h2⟩
          obtain ⟨X, hCX, hnXA⟩ := hex
          cases (hC X hCX).2 with
          | inl hXA => exact False.elim (hnXA hXA)
          | inr hfAX => exact fun x hx => ⟨X, hCX, hfAX x hx⟩⟩)
    exact h.2
  have hall_piv : ∀ A, Reach A → ∀ B, Reach B → SubPred B A → B = A ∨ SubPred (f B) A := by
    intro A hA
    have h := hA (fun X => Reach X ∧ ∀ B, Reach B → SubPred B X → B = X ∨ SubPred (f B) X)
      ⟨hReach_base, fun B hRB hBI₀ => Or.inl (subPred_antisymm hBI₀ (hReach_P hRB).2)⟩
      (fun X ⟨hRX, hXpiv⟩ => ⟨hReach_step hRX, fun B hRB hBfX => by
        cases hcomp_of_piv hRX hXpiv B hRB with
        | inl hBX =>
          cases hXpiv B hRB hBX with
          | inl hEq => subst hEq; exact Or.inr (subPred_refl (f B))
          | inr hfBX =>
            have ⟨hPX, hI₀X⟩ := hReach_P hRX
            exact Or.inr (subPred_trans hfBX (hf_spec X hPX hI₀X).2.1)
        | inr hfXB =>
          exact Or.inl (subPred_antisymm hBfX hfXB)⟩)
      (fun C hC hne hch => ⟨hReach_lim (fun X hX => (hC X hX).1) hne hch, fun B hRB hBU => by
        cases Classical.em (∃ X, C X ∧ SubPred B X) with
        | inl hex =>
          obtain ⟨X, hCX, hBX⟩ := hex
          have hRX := (hC X hCX).1
          have hXpiv := (hC X hCX).2
          have hXU : SubPred X (fun x => ∃ Y, C Y ∧ Y x) := fun x hx => ⟨X, hCX, hx⟩
          cases hXpiv B hRB hBX with
          | inl hEq =>
            subst hEq
            cases Classical.em (SubPred (f B) (fun x => ∃ Y, C Y ∧ Y x)) with
            | inl hfBU => exact Or.inr hfBU
            | inr hnfBU =>
              left
              apply subPred_antisymm hBU
              intro x ⟨Y, hCY, hxY⟩
              cases hcomp_of_piv hRB hXpiv Y (hC Y hCY).1 with
              | inl hYB => exact hYB x hxY
              | inr hfBY =>
                exact False.elim (hnfBU (fun z hz => ⟨Y, hCY, hfBY z hz⟩))
          | inr hfBX => exact Or.inr (subPred_trans hfBX hXU)
        | inr hnoX =>
          left
          apply subPred_antisymm hBU
          intro x ⟨X, hCX, hxX⟩
          have hRX := (hC X hCX).1
          have hXpiv := (hC X hCX).2
          cases hcomp_of_piv hRX hXpiv B hRB with
          | inl hBX => exact False.elim (hnoX ⟨X, hCX, hBX⟩)
          | inr hfXB =>
            have ⟨hPX, hI₀X⟩ := hReach_P hRX
            exact hfXB x ((hf_spec X hPX hI₀X).2.1 x hxX)⟩)
    exact h.2
  -- Therefore Reach is a nonempty chain, so its union U is in Reach, contradicting f U ⊆ U
  have hReach_chain : ∀ A B, Reach A → Reach B → SubPred A B ∨ SubPred B A := by
    intro A B hRA hRB
    cases hcomp_of_piv hRA (hall_piv A hRA) B hRB with
    | inl hBA => exact Or.inr hBA
    | inr hfAB =>
      have ⟨hPA, hI₀A⟩ := hReach_P hRA
      exact Or.inl (subPred_trans (hf_spec A hPA hI₀A).2.1 hfAB)
  let U : α → Prop := fun x => ∃ A, Reach A ∧ A x
  have hRU : Reach U := hReach_lim (fun _ h => h) ⟨I₀, hReach_base⟩ hReach_chain
  have ⟨hPU, hI₀U⟩ := hReach_P hRU
  have hRfU : Reach (f U) := hReach_step hRU
  have hfU_sub_U : SubPred (f U) U := fun x hx => ⟨f U, hRfU, hx⟩
  have hU_sub_fU : SubPred U (f U) := (hf_spec U hPU hI₀U).2.1
  exact (hf_spec U hPU hI₀U).2.2 (subPred_antisymm hfU_sub_U hU_sub_fU)

/-- A proper ideal predicate in a commutative ring R with 1. -/
private def IsProperCommIdeal {R : Type u} [CommRingWithOne R] (I : R → Prop) : Prop :=
  I AddGrp.zero ∧
  (∀ a b, I a → I b → I (AddGrp.add a b)) ∧
  (∀ r a, I a → I (RightNearRing.mul r a)) ∧
  ¬ I RightNearRing.one

/-- Every proper ideal I₀ of a commutative ring R is contained in a maximal ideal M. -/
private theorem exists_maximal_ideal_containing {R : Type u} [CommRingWithOne R]
    (I₀ : R → Prop) (hI₀ : IsProperCommIdeal I₀) :
    ∃ M : R → Prop, IsProperCommIdeal M ∧ SubPred I₀ M ∧
      ∀ B, IsProperCommIdeal B → SubPred M B → B = M := by
  apply zorn_pred IsProperCommIdeal I₀ hI₀
  intro C hC ⟨A₀, hA₀⟩ hch
  refine ⟨⟨A₀, hA₀, (hC A₀ hA₀).1⟩, ?_, ?_, ?_⟩
  · intro a b ⟨A, hCA, ha⟩ ⟨B, hCB, hb⟩
    cases hch A B hCA hCB with
    | inl hAB => exact ⟨B, hCB, (hC B hCB).2.1 a b (hAB a ha) hb⟩
    | inr hBA => exact ⟨A, hCA, (hC A hCA).2.1 a b ha (hBA b hb)⟩
  · intro r a ⟨A, hCA, ha⟩
    exact ⟨A, hCA, (hC A hCA).2.2.1 r a ha⟩
  · intro ⟨A, hCA, h1⟩
    exact (hC A hCA).2.2.2 h1

/-- Equivalence relation induced by an ideal M of a commutative ring R. -/
private def idealRel {R : Type u} [CommRingWithOne R] (M : R → Prop) (a b : R) : Prop :=
  M (AddGrp.sub a b)

/-- Quotient of a commutative ring R by a maximal ideal M is a FieldWithOne. -/
private theorem quotient_by_maximal_ideal {R : Type u} [CommRingWithOne R]
    (M : R → Prop) (hM : IsProperCommIdeal M)
    (hmax : ∀ B, IsProperCommIdeal B → SubPred M B → B = M) :
    ∃ (F : Type u) (_ : FieldWithOne F) (q : NearRingHom R F),
      (∀ y : F, ∃ x : R, q.toFun x = y) ∧
      (∀ x : R, q.toFun x = AddGrp.zero ↔ M x) := by
  have hM_neg : ∀ a, M a → M (AddGrp.neg a) := fun a ha => by
    have h : AddGrp.neg a = RightNearRing.mul (AddGrp.neg RightNearRing.one) a := by
      rw [RightNearRing.neg_mul, RightNearRing.one_mul]
    rw [h]; exact hM.2.2.1 _ _ ha
  have hrel_refl : ∀ a, idealRel M a a := fun a => by
    change M (AddGrp.sub a a); rw [AddGrp.sub_self]; exact hM.1
  have hrel_symm : ∀ {a b}, idealRel M a b → idealRel M b a := fun {a b} h => by
    change M (AddGrp.sub b a)
    have heq : AddGrp.sub b a = AddGrp.neg (AddGrp.sub a b) := by
      simp only [AddGrp.sub, CommRingWithOne.neg_add, AddGrp.neg_neg, CommRingWithOne.add_comm]
    rw [heq]; exact hM_neg _ h
  have hrel_trans : ∀ {a b c}, idealRel M a b → idealRel M b c → idealRel M a c := fun {a b c} h1 h2 => by
    change M (AddGrp.sub a c)
    have heq : AddGrp.sub a c = AddGrp.add (AddGrp.sub a b) (AddGrp.sub b c) := by
      simp only [AddGrp.sub]
      rw [AddGrp.add_assoc a (AddGrp.neg b), ← AddGrp.add_assoc (AddGrp.neg b) b,
          AddGrp.add_left_neg, AddGrp.zero_add]
    rw [heq]; exact hM.2.1 _ _ h1 h2
  let setoidM : Setoid R := ⟨idealRel M, ⟨hrel_refl, hrel_symm, hrel_trans⟩⟩
  let Q := Quotient setoidM
  let qmk : R → Q := Quotient.mk setoidM
  have hadd_wd : ∀ a₁ a₂ b₁ b₂, idealRel M a₁ a₂ → idealRel M b₁ b₂ →
      idealRel M (AddGrp.add a₁ b₁) (AddGrp.add a₂ b₂) := by
    intro a₁ a₂ b₁ b₂ h1 h2
    change M (AddGrp.sub (AddGrp.add a₁ b₁) (AddGrp.add a₂ b₂))
    have heq : AddGrp.sub (AddGrp.add a₁ b₁) (AddGrp.add a₂ b₂) =
               AddGrp.add (AddGrp.sub a₁ a₂) (AddGrp.sub b₁ b₂) := by
      simp only [AddGrp.sub, CommRingWithOne.neg_add]
      rw [AddGrp.add_assoc a₁ b₁, ← AddGrp.add_assoc b₁ (AddGrp.neg a₂),
          CommRingWithOne.add_comm b₁ (AddGrp.neg a₂), AddGrp.add_assoc (AddGrp.neg a₂) b₁,
          ← AddGrp.add_assoc a₁ (AddGrp.neg a₂)]
    rw [heq]; exact hM.2.1 _ _ h1 h2
  have hneg_wd : ∀ a₁ a₂, idealRel M a₁ a₂ → idealRel M (AddGrp.neg a₁) (AddGrp.neg a₂) := by
    intro a₁ a₂ h1
    change M (AddGrp.sub (AddGrp.neg a₁) (AddGrp.neg a₂))
    have heq : AddGrp.sub (AddGrp.neg a₁) (AddGrp.neg a₂) = AddGrp.neg (AddGrp.sub a₁ a₂) := by
      simp only [AddGrp.sub, CommRingWithOne.neg_add]
    rw [heq]; exact hM_neg _ h1
  have hmul_wd : ∀ a₁ a₂ b₁ b₂, idealRel M a₁ a₂ → idealRel M b₁ b₂ →
      idealRel M (RightNearRing.mul a₁ b₁) (RightNearRing.mul a₂ b₂) := by
    intro a₁ a₂ b₁ b₂ h1 h2
    change M (AddGrp.sub (RightNearRing.mul a₁ b₁) (RightNearRing.mul a₂ b₂))
    have heq : AddGrp.sub (RightNearRing.mul a₁ b₁) (RightNearRing.mul a₂ b₂) =
               AddGrp.add (RightNearRing.mul b₁ (AddGrp.sub a₁ a₂))
                          (RightNearRing.mul a₂ (AddGrp.sub b₁ b₂)) := by
      simp only [AddGrp.sub, CommRingWithOne.left_distrib, CommRingWithOne.mul_neg]
      rw [CommRingWithOne.mul_comm b₁ a₁, CommRingWithOne.mul_comm b₁ a₂,
          CommRingWithOne.mul_comm a₂ b₁, AddGrp.add_assoc,
          ← AddGrp.add_assoc (AddGrp.neg (RightNearRing.mul b₁ a₂)) (RightNearRing.mul b₁ a₂),
          AddGrp.add_left_neg, AddGrp.zero_add]
    rw [heq]
    exact hM.2.1 _ _ (hM.2.2.1 b₁ _ h1) (hM.2.2.1 a₂ _ h2)
  let qadd : Q → Q → Q := Quotient.lift₂ (fun a b => qmk (AddGrp.add a b))
    (fun _ _ _ _ h1 h2 => Quotient.sound (hadd_wd _ _ _ _ h1 h2))
  let qneg : Q → Q := Quotient.lift (fun a => qmk (AddGrp.neg a))
    (fun _ _ h => Quotient.sound (hneg_wd _ _ h))
  let qmul : Q → Q → Q := Quotient.lift₂ (fun a b => qmk (RightNearRing.mul a b))
    (fun _ _ _ _ h1 h2 => Quotient.sound (hmul_wd _ _ _ _ h1 h2))
  let instF : FieldWithOne Q := {
    zero := qmk AddGrp.zero
    one := qmk RightNearRing.one
    add := qadd
    neg := qneg
    mul := qmul
    add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
      congrArg qmk (AddGrp.add_assoc a b c)
    zero_add := fun x => Quotient.inductionOn x fun a => congrArg qmk (AddGrp.zero_add a)
    add_zero := fun x => Quotient.inductionOn x fun a => congrArg qmk (AddGrp.add_zero a)
    add_left_neg := fun x => Quotient.inductionOn x fun a => congrArg qmk (AddGrp.add_left_neg a)
    add_right_neg := fun x => Quotient.inductionOn x fun a => congrArg qmk (AddGrp.add_right_neg a)
    mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
      congrArg qmk (RightNearRing.mul_assoc a b c)
    one_mul := fun x => Quotient.inductionOn x fun a => congrArg qmk (RightNearRing.one_mul a)
    mul_one := fun x => Quotient.inductionOn x fun a => congrArg qmk (RightNearRing.mul_one a)
    right_distrib := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
      congrArg qmk (RightNearRing.right_distrib a b c)
    mul_zero := fun x => Quotient.inductionOn x fun a => congrArg qmk (RightNearRing.mul_zero a)
    add_comm := fun x y => Quotient.inductionOn₂ x y fun a b => congrArg qmk (CommRingWithOne.add_comm a b)
    mul_comm := fun x y => Quotient.inductionOn₂ x y fun a b => congrArg qmk (CommRingWithOne.mul_comm a b)
    one_ne_zero := by
      intro h
      have hrel : idealRel M RightNearRing.one AddGrp.zero := Quotient.exact h
      change M (AddGrp.sub RightNearRing.one AddGrp.zero) at hrel
      simp only [AddGrp.sub, AddGrp.neg_zero, AddGrp.add_zero] at hrel
      exact hM.2.2.2 hrel
    exists_mul_inv := by
      intro x hx
      refine Quotient.inductionOn x (fun a ha => ?_) hx
      have hna : ¬ M a := by
        intro hMa
        apply ha
        apply Quotient.sound
        change M (AddGrp.sub a AddGrp.zero)
        simp only [AddGrp.sub, AddGrp.neg_zero, AddGrp.add_zero]
        exact hMa
      let B : R → Prop := fun y => ∃ m r : R, M m ∧ y = AddGrp.add m (RightNearRing.mul r a)
      have hB_sub : SubPred M B := fun m hm => ⟨m, AddGrp.zero, hm, by rw [RightNearRing.zero_mul, AddGrp.add_zero]⟩
      have hB_a : B a := ⟨AddGrp.zero, RightNearRing.one, hM.1, by rw [AddGrp.zero_add, RightNearRing.one_mul]⟩
      have hB_1 : B RightNearRing.one := by
        apply Classical.byContradiction; intro h1
        have hBp : IsProperCommIdeal B := by
          refine ⟨⟨AddGrp.zero, AddGrp.zero, hM.1, by rw [RightNearRing.zero_mul, AddGrp.zero_add]⟩,
                  ?_, ?_, h1⟩
          · intro u v ⟨m1, r1, hm1, hu⟩ ⟨m2, r2, hm2, hv⟩
            refine ⟨AddGrp.add m1 m2, AddGrp.add r1 r2, hM.2.1 _ _ hm1 hm2, ?_⟩
            rw [hu, hv, RightNearRing.right_distrib]
            rw [AddGrp.add_assoc m1, ← AddGrp.add_assoc (RightNearRing.mul r1 a) m2,
                CommRingWithOne.add_comm (RightNearRing.mul r1 a) m2,
                AddGrp.add_assoc m2 (RightNearRing.mul r1 a), ← AddGrp.add_assoc m1 m2]
          · intro s u ⟨m, r, hm, hu⟩
            refine ⟨RightNearRing.mul s m, RightNearRing.mul s r, hM.2.2.1 s m hm, ?_⟩
            rw [hu, CommRingWithOne.left_distrib, RightNearRing.mul_assoc]
        have hEq := hmax B hBp hB_sub
        rw [hEq] at hB_a
        exact hna hB_a
      obtain ⟨m, r, hm, h1⟩ := hB_1
      refine ⟨qmk r, ?_⟩
      apply Quotient.sound
      change M (AddGrp.sub (RightNearRing.mul a r) RightNearRing.one)
      have heq : AddGrp.sub (RightNearRing.mul a r) RightNearRing.one = AddGrp.neg m := by
        rw [h1, CommRingWithOne.mul_comm a r, AddGrp.sub, CommRingWithOne.neg_add,
            CommRingWithOne.add_comm (AddGrp.neg m), ← AddGrp.add_assoc,
            AddGrp.add_right_neg, AddGrp.zero_add]
      rw [heq]; exact hM_neg m hm
  }
  let q : NearRingHom R Q := {
    toFun := qmk
    map_add := fun _ _ => rfl
    map_mul := fun _ _ => rfl
    map_one := rfl
  }
  refine ⟨Q, instF, q, fun y => Quotient.inductionOn y (fun a => ⟨a, rfl⟩), fun x => ?_⟩
  constructor
  · intro h
    have hrel : idealRel M x AddGrp.zero := Quotient.exact h
    change M (AddGrp.sub x AddGrp.zero) at hrel
    simp only [AddGrp.sub, AddGrp.neg_zero, AddGrp.add_zero] at hrel
    exact hrel
  · intro hMx
    apply Quotient.sound
    change M (AddGrp.sub x AddGrp.zero)
    simp only [AddGrp.sub, AddGrp.neg_zero, AddGrp.add_zero]
    exact hMx

/-- Theorem 4.5 (Complete Near-Ring Fieldhouse Characterization for All Commutative Rings):
    For any commutative ring R with 1 (finite or infinite, arbitrary characteristic),
    every R-subgroup of every unital zero-symmetric R-group is pp-pure if and only if
    |R| ≤ 2 (i.e., R ≅ {0} or R ≅ F₂). -/
theorem commRing_fieldhouse_iff (R : Type u) [CommRingWithOne R] :
    (∀ (Γ : Type u) [AddGrp Γ] [NAction R Γ] (H : NSubgroup R Γ), IsPPPure H) ↔
    (∀ x : R, x = AddGrp.zero ∨ x = RightNearRing.one) := by
  constructor
  · intro hall
    have hvnr : IsVonNeumannRegular R := all_NSubgroups_pure_implies_VNR (fun H => hall R H)
    apply Classical.byContradiction; intro hnotle2
    have hex_a : ∃ a : R, a ≠ AddGrp.zero ∧ a ≠ RightNearRing.one := by
      apply Classical.byContradiction; intro h
      apply hnotle2
      intro x
      cases Classical.em (x = AddGrp.zero) with
      | inl h0 => exact Or.inl h0
      | inr h0 =>
        cases Classical.em (x = RightNearRing.one) with
        | inl h1 => exact Or.inr h1
        | inr h1 => exact False.elim (h ⟨x, h0, h1⟩)
    obtain ⟨a, ha0, ha1⟩ := hex_a
    have h10 : (RightNearRing.one : R) ≠ AddGrp.zero := by
      intro h10
      have ha_eq : a = AddGrp.zero := by
        rw [← RightNearRing.one_mul a, h10, RightNearRing.zero_mul]
      exact ha0 ha_eq
    -- Helper: any maximal ideal M of R must have R/M ≅ F₂
    have hquot_F2 : ∀ (M : R → Prop), IsProperCommIdeal M →
        (∀ B, IsProperCommIdeal B → SubPred M B → B = M) →
        ∀ x : R, M x ∨ M (AddGrp.sub x RightNearRing.one) := by
      intro M hM hmax x
      obtain ⟨F, instF, q, hsurj, hker⟩ := quotient_by_maximal_ideal M hM hmax
      cases Classical.em (AddGrp.add (RightNearRing.one : F) RightNearRing.one = AddGrp.zero) with
      | inr h2ne =>
        obtain ⟨instA, Z, hnp⟩ := heisenberg_center_not_isPPPure h2ne
        have ⟨H', hnp'⟩ := pullback_not_isPPPure q hsurj Z.toNSubgroup hnp
        exact False.elim (hnp' (@hall (Heisenberg3 F) instAddGrpHeisenberg3 (NearRingHom.pullbackAction q (Heisenberg3 F)) H'))
      | inl hchar2 =>
        cases Classical.em (q.toFun x = AddGrp.zero) with
        | inl hx0 => exact Or.inl ((hker x).mp hx0)
        | inr hx0 =>
          cases Classical.em (q.toFun x = RightNearRing.one) with
          | inl hx1 =>
            right
            rw [← hker]
            have hqneg : q.toFun (AddGrp.neg RightNearRing.one) = AddGrp.neg RightNearRing.one := by
              have h : AddGrp.add (q.toFun (AddGrp.neg RightNearRing.one)) (q.toFun RightNearRing.one) =
                       AddGrp.add (AddGrp.neg RightNearRing.one) RightNearRing.one := by
                rw [← q.map_add, AddGrp.add_left_neg, q.map_zero, AddGrp.add_left_neg]
              rw [q.map_one] at h
              exact AddGrp.add_right_cancel h
            change q.toFun (AddGrp.add x (AddGrp.neg RightNearRing.one)) = AddGrp.zero
            rw [q.map_add, hx1, hqneg, AddGrp.add_right_neg]
          | inr hx1 =>
            obtain ⟨instA, H, hnp⟩ := frobTwist_not_isPPPure hchar2 (q.toFun x) hx0 hx1
            have ⟨H', hnp'⟩ := pullback_not_isPPPure q hsurj H hnp
            exact False.elim (hnp' (@hall (FrobTwist F) instAddGrpFrobTwist (NearRingHom.pullbackAction q (FrobTwist F)) H'))
    -- Helper: a nontrivial idempotent e (e² = e, e ≠ 0, e ≠ 1) yields a contradiction via B4 → Gamma4
    have hcontra_idem : ∀ (e : R), RightNearRing.mul e e = e → e ≠ AddGrp.zero → e ≠ RightNearRing.one → False := by
      intro e' he'2 he'0 he'1
      let I₁ : R → Prop := fun x => ∃ r, x = RightNearRing.mul r e'
      have hI₁ : IsProperCommIdeal I₁ := by
        refine ⟨⟨AddGrp.zero, (RightNearRing.zero_mul e').symm⟩,
                fun _ _ ⟨r1, h1⟩ ⟨r2, h2⟩ => ⟨AddGrp.add r1 r2, by rw [h1, h2, RightNearRing.right_distrib]⟩,
                fun s _ ⟨r, h⟩ => ⟨RightNearRing.mul s r, by rw [h, RightNearRing.mul_assoc]⟩,
                fun ⟨r, hr⟩ => he'1 ?_⟩
        have h1 : RightNearRing.mul RightNearRing.one e' = RightNearRing.mul (RightNearRing.mul r e') e' :=
          congrArg (fun t => RightNearRing.mul t e') hr
        rw [RightNearRing.one_mul, RightNearRing.mul_assoc, he'2, ← hr] at h1
        exact h1
      let f' : R := AddGrp.sub RightNearRing.one e'
      have hf'2 : RightNearRing.mul f' f' = f' := by
        simp only [f', AddGrp.sub, RightNearRing.right_distrib, CommRingWithOne.left_distrib,
                   RightNearRing.one_mul, RightNearRing.mul_one, RightNearRing.neg_mul,
                   CommRingWithOne.mul_neg, he'2, AddGrp.add_right_neg, AddGrp.neg_zero, AddGrp.add_zero]
      have hf'1 : f' ≠ RightNearRing.one := by
        intro h
        have h' : AddGrp.add (AddGrp.sub RightNearRing.one e') e' = AddGrp.add RightNearRing.one e' :=
          congrArg (fun t => AddGrp.add t e') h
        simp only [AddGrp.sub] at h'
        rw [AddGrp.add_assoc, AddGrp.add_left_neg, AddGrp.add_zero] at h'
        have h'' : AddGrp.add RightNearRing.one AddGrp.zero = AddGrp.add RightNearRing.one e' := by
          rw [AddGrp.add_zero]; exact h'
        exact he'0 (AddGrp.add_left_cancel h'').symm
      let I₂ : R → Prop := fun x => ∃ r, x = RightNearRing.mul r f'
      have hI₂ : IsProperCommIdeal I₂ := by
        refine ⟨⟨AddGrp.zero, (RightNearRing.zero_mul f').symm⟩,
                fun _ _ ⟨r1, h1⟩ ⟨r2, h2⟩ => ⟨AddGrp.add r1 r2, by rw [h1, h2, RightNearRing.right_distrib]⟩,
                fun s _ ⟨r, h⟩ => ⟨RightNearRing.mul s r, by rw [h, RightNearRing.mul_assoc]⟩,
                fun ⟨r, hr⟩ => hf'1 ?_⟩
        have h1 : RightNearRing.mul RightNearRing.one f' = RightNearRing.mul (RightNearRing.mul r f') f' :=
          congrArg (fun t => RightNearRing.mul t f') hr
        rw [RightNearRing.one_mul, RightNearRing.mul_assoc, hf'2, ← hr] at h1
        exact h1
      obtain ⟨M₁, hM₁, hI₁M₁, hmax₁⟩ := exists_maximal_ideal_containing I₁ hI₁
      obtain ⟨M₂, hM₂, hI₂M₂, hmax₂⟩ := exists_maximal_ideal_containing I₂ hI₂
      have he'_M₁ : M₁ e' := hI₁M₁ e' ⟨RightNearRing.one, (RightNearRing.one_mul e').symm⟩
      have hf'_M₂ : M₂ f' := hI₂M₂ f' ⟨RightNearRing.one, (RightNearRing.one_mul f').symm⟩
      have he'_nM₂ : ¬ M₂ e' := by
        intro h
        have h1 : RightNearRing.one = AddGrp.add f' e' := by
          simp only [f', AddGrp.sub, AddGrp.add_assoc, AddGrp.add_left_neg, AddGrp.add_zero]
        exact hM₂.2.2.2 (by rw [h1]; exact hM₂.2.1 f' e' hf'_M₂ h)
      have hf'_nM₁ : ¬ M₁ f' := by
        intro h
        have h1 : RightNearRing.one = AddGrp.add f' e' := by
          simp only [f', AddGrp.sub, AddGrp.add_assoc, AddGrp.add_left_neg, AddGrp.add_zero]
        exact hM₁.2.2.2 (by rw [h1]; exact hM₁.2.1 f' e' h he'_M₁)
      letI : DecidablePred M₁ := fun x => Classical.propDecidable (M₁ x)
      letI : DecidablePred M₂ := fun x => Classical.propDecidable (M₂ x)
      have hF2_hom : ∀ (M : R → Prop) (hM : IsProperCommIdeal M)
          (hmax : ∀ B, IsProperCommIdeal B → SubPred M B → B = M),
          ∀ (x y : R),
            (¬ M (AddGrp.add x y) ↔ ((¬ M x ∧ M y) ∨ (M x ∧ ¬ M y))) ∧
            (¬ M (RightNearRing.mul x y) ↔ (¬ M x ∧ ¬ M y)) := by
        intro M hM hmax x y
        have hM_neg : ∀ z, M z → M (AddGrp.neg z) := fun z hz => by
          have h : AddGrp.neg z = RightNearRing.mul (AddGrp.neg (RightNearRing.one : R)) z := by
            rw [RightNearRing.neg_mul, RightNearRing.one_mul]
          rw [h]; exact hM.2.2.1 _ _ hz
        have h2M : M (AddGrp.add RightNearRing.one RightNearRing.one) := by
          cases hquot_F2 M hM hmax (AddGrp.add RightNearRing.one RightNearRing.one) with
          | inl h => exact h
          | inr h =>
            have heq : AddGrp.sub (AddGrp.add (RightNearRing.one : R) RightNearRing.one) RightNearRing.one = RightNearRing.one := by
              simp only [AddGrp.sub, AddGrp.add_assoc, AddGrp.add_right_neg, AddGrp.add_zero]
            rw [heq] at h; exact False.elim (hM.2.2.2 h)
        have hadd_case : ∀ u v, M (AddGrp.sub u RightNearRing.one) → M (AddGrp.sub v RightNearRing.one) → M (AddGrp.add u v) := by
          intro u v hu hv
          have heq : AddGrp.add u v = AddGrp.add (AddGrp.add (AddGrp.sub u RightNearRing.one) (AddGrp.sub v RightNearRing.one))
                                                 (AddGrp.add RightNearRing.one RightNearRing.one) := by
            simp only [AddGrp.sub]
            rw [AddGrp.add_assoc (AddGrp.add u (AddGrp.neg RightNearRing.one)),
                AddGrp.add_assoc v (AddGrp.neg RightNearRing.one),
                ← AddGrp.add_assoc (AddGrp.neg RightNearRing.one) RightNearRing.one,
                AddGrp.add_left_neg, AddGrp.zero_add,
                AddGrp.add_assoc u (AddGrp.neg RightNearRing.one),
                CommRingWithOne.add_comm v RightNearRing.one,
                ← AddGrp.add_assoc (AddGrp.neg RightNearRing.one) RightNearRing.one v,
                AddGrp.add_left_neg, AddGrp.zero_add]
          rw [heq]; exact hM.2.1 _ _ (hM.2.1 _ _ hu hv) h2M
        have hsub_add : ∀ u v, M u → ¬ M v → ¬ M (AddGrp.add u v) := by
          intro u v hu hnv huv
          apply hnv
          have heq : v = AddGrp.add (AddGrp.add u v) (AddGrp.neg u) := by
            rw [CommRingWithOne.add_comm u v, AddGrp.add_assoc, AddGrp.add_right_neg, AddGrp.add_zero]
          rw [heq]; exact hM.2.1 _ _ huv (hM_neg u hu)
        constructor
        · cases hquot_F2 M hM hmax x with
          | inl hMx =>
            cases hquot_F2 M hM hmax y with
            | inl hMy =>
              have hMxy := hM.2.1 x y hMx hMy
              constructor
              · intro h; exact False.elim (h hMxy)
              · intro h; cases h with
                | inl h1 => exact False.elim (h1.1 hMx)
                | inr h2 => exact False.elim (h2.2 hMy)
            | inr hMy1 =>
              have hnMy : ¬ M y := fun hMy => by
                have h1 : RightNearRing.one = AddGrp.add y (AddGrp.neg (AddGrp.sub y RightNearRing.one)) := by
                  simp only [AddGrp.sub, CommRingWithOne.neg_add, AddGrp.neg_neg,
                             ← AddGrp.add_assoc, AddGrp.add_right_neg, AddGrp.zero_add]
                exact hM.2.2.2 (by rw [h1]; exact hM.2.1 _ _ hMy (hM_neg _ hMy1))
              have hnMxy := hsub_add x y hMx hnMy
              exact ⟨fun _ => Or.inr ⟨hMx, hnMy⟩, fun _ => hnMxy⟩
          | inr hMx1 =>
            have hnMx : ¬ M x := fun hMx => by
              have h1 : RightNearRing.one = AddGrp.add x (AddGrp.neg (AddGrp.sub x RightNearRing.one)) := by
                simp only [AddGrp.sub, CommRingWithOne.neg_add, AddGrp.neg_neg,
                           ← AddGrp.add_assoc, AddGrp.add_right_neg, AddGrp.zero_add]
              exact hM.2.2.2 (by rw [h1]; exact hM.2.1 _ _ hMx (hM_neg _ hMx1))
            cases hquot_F2 M hM hmax y with
            | inl hMy =>
              have hnMxy : ¬ M (AddGrp.add x y) := by
                rw [CommRingWithOne.add_comm]; exact hsub_add y x hMy hnMx
              exact ⟨fun _ => Or.inl ⟨hnMx, hMy⟩, fun _ => hnMxy⟩
            | inr hMy1 =>
              have hnMy : ¬ M y := fun hMy => by
                have h1 : RightNearRing.one = AddGrp.add y (AddGrp.neg (AddGrp.sub y RightNearRing.one)) := by
                  simp only [AddGrp.sub, CommRingWithOne.neg_add, AddGrp.neg_neg,
                             ← AddGrp.add_assoc, AddGrp.add_right_neg, AddGrp.zero_add]
                exact hM.2.2.2 (by rw [h1]; exact hM.2.1 _ _ hMy (hM_neg _ hMy1))
              have hMxy := hadd_case x y hMx1 hMy1
              exact ⟨fun h => False.elim (h hMxy), fun h => by
                cases h with
                | inl h1 => exact False.elim (hnMy h1.2)
                | inr h2 => exact False.elim (hnMx h2.1)⟩
        · constructor
          · intro hnMxy
            exact ⟨fun hMx => hnMxy (by rw [CommRingWithOne.mul_comm]; exact hM.2.2.1 y x hMx),
                   fun hMy => hnMxy (hM.2.2.1 x y hMy)⟩
          · intro ⟨hnMx, hnMy⟩ hMxy
            cases hquot_F2 M hM hmax x with
            | inl hMx => exact hnMx hMx
            | inr hMx1 =>
              cases hquot_F2 M hM hmax y with
              | inl hMy => exact hnMy hMy
              | inr hMy1 =>
                have h1 : RightNearRing.one = AddGrp.add (AddGrp.add (RightNearRing.mul x y)
                            (AddGrp.neg (RightNearRing.mul x (AddGrp.sub y RightNearRing.one))))
                            (AddGrp.neg (AddGrp.sub x RightNearRing.one)) := by
                  simp only [AddGrp.sub, CommRingWithOne.left_distrib, CommRingWithOne.mul_neg,
                             RightNearRing.mul_one, CommRingWithOne.neg_add, AddGrp.neg_neg]
                  rw [← AddGrp.add_assoc (RightNearRing.mul x y), AddGrp.add_right_neg, AddGrp.zero_add,
                      ← AddGrp.add_assoc x (AddGrp.neg x), AddGrp.add_right_neg, AddGrp.zero_add]
                exact hM.2.2.2 (by rw [h1]; exact hM.2.1 _ _ (hM.2.1 _ _ hMxy (hM_neg _ (hM.2.2.1 x _ hMy1))) (hM_neg _ hMx1))
      let φ : NearRingHom R B4 := {
        toFun := fun x => (decide (¬ M₁ x), decide (¬ M₂ x))
        map_add := by
          intro x y
          have h1 := (hF2_hom M₁ hM₁ hmax₁ x y).1
          have h2 := (hF2_hom M₂ hM₂ hmax₂ x y).1
          change (decide (¬ M₁ (AddGrp.add x y)), decide (¬ M₂ (AddGrp.add x y))) =
                 (xor (decide (¬ M₁ x)) (decide (¬ M₁ y)), xor (decide (¬ M₂ x)) (decide (¬ M₂ y)))
          congr 1
          · by_cases hx : M₁ x <;> by_cases hy : M₁ y <;> simp_all
          · by_cases hx : M₂ x <;> by_cases hy : M₂ y <;> simp_all
        map_mul := by
          intro x y
          have h1 := (hF2_hom M₁ hM₁ hmax₁ x y).2
          have h2 := (hF2_hom M₂ hM₂ hmax₂ x y).2
          change (decide (¬ M₁ (RightNearRing.mul x y)), decide (¬ M₂ (RightNearRing.mul x y))) =
                 (decide (¬ M₁ x) && decide (¬ M₁ y), decide (¬ M₂ x) && decide (¬ M₂ y))
          congr 1
          · by_cases hx : M₁ x <;> by_cases hy : M₁ y <;> simp_all
          · by_cases hx : M₂ x <;> by_cases hy : M₂ y <;> simp_all
        map_one := by
          change (decide (¬ M₁ RightNearRing.one), decide (¬ M₂ RightNearRing.one)) = (true, true)
          simp [hM₁.2.2.2, hM₂.2.2.2]
      }
      have hsurj : ∀ m : B4, ∃ r : R, φ.toFun r = m := by
        intro ⟨b1, b2⟩
        cases b1 <;> cases b2
        · exact ⟨AddGrp.zero, by simp [φ, hM₁.1, hM₂.1]⟩
        · exact ⟨e', by simp [φ, he'_M₁, he'_nM₂]⟩
        · exact ⟨f', by simp [φ, hf'_nM₁, hf'_M₂]⟩
        · exact ⟨RightNearRing.one, φ.map_one⟩
      letI : AddGrp (ULift.{u} Gamma4) := {
        zero := ULift.up AddGrp.zero
        add := fun x y => ULift.up (AddGrp.add x.down y.down)
        neg := fun x => ULift.up (AddGrp.neg x.down)
        add_assoc := fun x y z => congrArg ULift.up (AddGrp.add_assoc x.down y.down z.down)
        zero_add := fun x => congrArg ULift.up (AddGrp.zero_add x.down)
        add_zero := fun x => congrArg ULift.up (AddGrp.add_zero x.down)
        add_left_neg := fun x => congrArg ULift.up (AddGrp.add_left_neg x.down)
        add_right_neg := fun x => congrArg ULift.up (AddGrp.add_right_neg x.down)
      }
      letI : NAction B4 (ULift.{u} Gamma4) := {
        smul := fun n x => ULift.up (NAction.smul n x.down)
        add_smul := fun n1 n2 x => congrArg ULift.up (NAction.add_smul n1 n2 x.down)
        mul_smul := fun n1 n2 x => congrArg ULift.up (NAction.mul_smul n1 n2 x.down)
        one_smul := fun x => congrArg ULift.up (NAction.one_smul x.down)
        smul_zero := fun n => congrArg ULift.up (NAction.smul_zero n)
      }
      let K4u : NSubgroup B4 (ULift.{u} Gamma4) := {
        carrier := fun x => K4.toNSubgroup.carrier x.down
        zero_mem := K4.toNSubgroup.zero_mem
        add_mem := fun hx hy => K4.toNSubgroup.add_mem hx hy
        neg_mem := fun hx => K4.toNSubgroup.neg_mem hx
        smul_mem := fun n _ hx => K4.toNSubgroup.smul_mem n hx
      }
      have hnp_u : ¬ IsPPPure K4u := by
        intro hpure
        apply K4_not_isPPPure
        intro k r m sys ps hps ⟨xs, hxs⟩
        have heval : ∀ (t : NTerm B4 k r) (f : Fin k → Gamma4) (g : Fin r → Gamma4),
            evalTerm t (fun i => ULift.up (f i)) (fun j => ULift.up (g j)) = ULift.up (evalTerm t f g) := by
          intro t f g
          induction t with
          | var _ => rfl
          | param _ => rfl
          | zero => rfl
          | add t1 t2 ih1 ih2 =>
            change ULift.up (AddGrp.add (ULift.down (evalTerm t1 (fun i => ULift.up (f i)) (fun j => ULift.up (g j))))
                                        (ULift.down (evalTerm t2 (fun i => ULift.up (f i)) (fun j => ULift.up (g j))))) = _
            rw [ih1, ih2]; rfl
          | neg t1 ih =>
            change ULift.up (AddGrp.neg (ULift.down (evalTerm t1 (fun i => ULift.up (f i)) (fun j => ULift.up (g j))))) = _
            rw [ih]; rfl
          | smul n t1 ih =>
            change ULift.up (NAction.smul n (ULift.down (evalTerm t1 (fun i => ULift.up (f i)) (fun j => ULift.up (g j))))) = _
            rw [ih]; rfl
        have hsol_u : ∃ xs' : Fin k → ULift.{u} Gamma4, ∀ i, evalTerm (sys i) xs' (fun j => ULift.up (ps j)) = AddGrp.zero :=
          ⟨fun l => ULift.up (xs l), fun i => by rw [heval, hxs i]; rfl⟩
        obtain ⟨ys, hys_mem, hys_sol⟩ := hpure k r m sys (fun j => ULift.up (ps j)) hps hsol_u
        refine ⟨fun l => (ys l).down, hys_mem, fun i => ?_⟩
        have h1 := hys_sol i
        have h2 := heval (sys i) (fun l => (ys l).down) ps
        have hys_eq : (fun l => ULift.up (ys l).down) = ys := funext (fun l => rfl)
        rw [hys_eq, h1] at h2
        exact (congrArg ULift.down h2).symm
      obtain ⟨H', hnp'⟩ := pullback_not_isPPPure φ hsurj K4u hnp_u
      exact hnp' (@hall (ULift.{u} Gamma4) _ (NearRingHom.pullbackAction φ (ULift.{u} Gamma4)) H')
    -- Now use VNR on a ∉ {0, 1}: e = a * b is an idempotent with e * a = a
    obtain ⟨b, hb⟩ := hvnr a
    let e : R := RightNearRing.mul a b
    have he2 : RightNearRing.mul e e = e := by
      change RightNearRing.mul (RightNearRing.mul a b) (RightNearRing.mul a b) = RightNearRing.mul a b
      rw [← RightNearRing.mul_assoc (RightNearRing.mul a b) a b, hb]
    have he0 : e ≠ AddGrp.zero := by
      intro he0
      have : a = AddGrp.zero := by rw [← hb]; change RightNearRing.mul e a = _; rw [he0, RightNearRing.zero_mul]
      exact ha0 this
    cases Classical.em (e = RightNearRing.one) with
    | inr he1 => exact hcontra_idem e he2 he0 he1
    | inl he1 =>
      let c : R := AddGrp.sub a RightNearRing.one
      have hc0 : c ≠ AddGrp.zero := fun h => ha1 ((AddGrp.sub_eq_zero_iff a RightNearRing.one).mp h)
      obtain ⟨d, hd⟩ := hvnr c
      let e' : R := RightNearRing.mul c d
      have he'2 : RightNearRing.mul e' e' = e' := by
        change RightNearRing.mul (RightNearRing.mul c d) (RightNearRing.mul c d) = RightNearRing.mul c d
        rw [← RightNearRing.mul_assoc (RightNearRing.mul c d) c d, hd]
      have he'0 : e' ≠ AddGrp.zero := by
        intro h0
        have : c = AddGrp.zero := by rw [← hd]; change RightNearRing.mul e' c = _; rw [h0, RightNearRing.zero_mul]
        exact hc0 this
      cases Classical.em (e' = RightNearRing.one) with
      | inr he'1 => exact hcontra_idem e' he'2 he'0 he'1
      | inl he'1 =>
        let I₀ : R → Prop := fun x => x = AddGrp.zero
        have hI₀ : IsProperCommIdeal I₀ :=
          ⟨rfl, fun _ _ hx hy => by rw [hx, hy, AddGrp.zero_add],
           fun r _ hx => by rw [hx, RightNearRing.mul_zero], h10⟩
        obtain ⟨M, hM, _, hmax⟩ := exists_maximal_ideal_containing I₀ hI₀
        cases hquot_F2 M hM hmax a with
        | inl hMa =>
          have h1M : M RightNearRing.one := by
            rw [← he1]; change M (RightNearRing.mul a b); rw [CommRingWithOne.mul_comm]; exact hM.2.2.1 b a hMa
          exact hM.2.2.2 h1M
        | inr hMc =>
          have h1M : M RightNearRing.one := by
            rw [← he'1]; change M (RightNearRing.mul c d); rw [CommRingWithOne.mul_comm]; exact hM.2.2.1 d c hMc
          exact hM.2.2.2 h1M
  · intro hle2 Γ _ _ H
    exact card_le_two_implies_all_NSubgroups_pure hle2 H

end CommRingFieldhouse

/-! ### Non-Ring VNR Near-Ring Obstruction: M₀(ℤ₃) Acting on H₃(𝔽₃) -/

section M0Z3Section

/-- Helper: arithmetic on Fin 3 (mod 3). -/
private def f3Add (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Neg (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Mul (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

private theorem f3Add_assoc : ∀ a b c : Fin 3, f3Add (f3Add a b) c = f3Add a (f3Add b c) := by decide
private theorem f3Zero_add : ∀ a : Fin 3, f3Add ⟨0, by decide⟩ a = a := by decide
private theorem f3Add_zero : ∀ a : Fin 3, f3Add a ⟨0, by decide⟩ = a := by decide
private theorem f3Add_left_neg : ∀ a : Fin 3, f3Add (f3Neg a) a = ⟨0, by decide⟩ := by decide
private theorem f3Add_right_neg : ∀ a : Fin 3, f3Add a (f3Neg a) = ⟨0, by decide⟩ := by decide
private theorem f3Add_comm : ∀ a b : Fin 3, f3Add a b = f3Add b a := by decide
private theorem f3Mul_add : ∀ a b c : Fin 3, f3Mul a (f3Add b c) = f3Add (f3Mul a b) (f3Mul a c) := by decide
private theorem f3Add_mul : ∀ a b c : Fin 3, f3Mul (f3Add a b) c = f3Add (f3Mul a c) (f3Mul b c) := by decide
private theorem f3Mul_zero : ∀ a : Fin 3, f3Mul a ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
private theorem f3Zero_mul : ∀ a : Fin 3, f3Mul ⟨0, by decide⟩ a = ⟨0, by decide⟩ := by decide
private theorem f3Neg_mul : ∀ a b : Fin 3, f3Mul (f3Neg a) b = f3Neg (f3Mul a b) := by decide
private theorem f3Mul_neg : ∀ a b : Fin 3, f3Mul a (f3Neg b) = f3Neg (f3Mul a b) := by decide

/-- The 9-element non-distributive von Neumann regular zero-symmetric right near-ring M₀(ℤ₃).
    An element (v1, v2) represents the zero-preserving function f : ℤ₃ → ℤ₃ with
    f(0) = 0, f(1) = v1, f(2) = v2. -/
structure M0Z3 where
  v1 : Fin 3
  v2 : Fin 3
deriving DecidableEq

private def m0Eval (f : M0Z3) (x : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => f.v1
  | _ => f.v2

private theorem m0Eval_add : ∀ (a b : M0Z3) (x : Fin 3),
    m0Eval ⟨f3Add a.v1 b.v1, f3Add a.v2 b.v2⟩ x = f3Add (m0Eval a x) (m0Eval b x) := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ x
  revert a1 a2 b1 b2 x; decide

private theorem m0Eval_comp : ∀ (a b : M0Z3) (x : Fin 3),
    m0Eval ⟨m0Eval a b.v1, m0Eval a b.v2⟩ x = m0Eval a (m0Eval b x) := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ x
  revert a1 a2 b1 b2 x; decide

instance instAddGrpM0Z3 : AddGrp M0Z3 where
  zero := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  add := fun f g => ⟨f3Add f.v1 g.v1, f3Add f.v2 g.v2⟩
  neg := fun f => ⟨f3Neg f.v1, f3Neg f.v2⟩
  add_assoc := fun a b c => by
    change M0Z3.mk (f3Add (f3Add a.v1 b.v1) c.v1) (f3Add (f3Add a.v2 b.v2) c.v2) =
           M0Z3.mk (f3Add a.v1 (f3Add b.v1 c.v1)) (f3Add a.v2 (f3Add b.v2 c.v2))
    rw [f3Add_assoc, f3Add_assoc]
  zero_add := fun ⟨a1, a2⟩ => by
    change M0Z3.mk (f3Add ⟨0, by decide⟩ a1) (f3Add ⟨0, by decide⟩ a2) = M0Z3.mk a1 a2
    rw [f3Zero_add, f3Zero_add]
  add_zero := fun ⟨a1, a2⟩ => by
    change M0Z3.mk (f3Add a1 ⟨0, by decide⟩) (f3Add a2 ⟨0, by decide⟩) = M0Z3.mk a1 a2
    rw [f3Add_zero, f3Add_zero]
  add_left_neg := fun ⟨a1, a2⟩ => by
    change M0Z3.mk (f3Add (f3Neg a1) a1) (f3Add (f3Neg a2) a2) = _
    rw [f3Add_left_neg, f3Add_left_neg]
  add_right_neg := fun ⟨a1, a2⟩ => by
    change M0Z3.mk (f3Add a1 (f3Neg a1)) (f3Add a2 (f3Neg a2)) = _
    rw [f3Add_right_neg, f3Add_right_neg]

instance instRightNearRingM0Z3 : RightNearRing M0Z3 where
  one := ⟨⟨1, by decide⟩, ⟨2, by decide⟩⟩
  mul := fun f g => ⟨m0Eval f g.v1, m0Eval f g.v2⟩
  mul_assoc := fun a b c => by
    change M0Z3.mk (m0Eval ⟨m0Eval a b.v1, m0Eval a b.v2⟩ c.v1)
                   (m0Eval ⟨m0Eval a b.v1, m0Eval a b.v2⟩ c.v2) = _
    rw [m0Eval_comp, m0Eval_comp]
  one_mul := fun ⟨a1, a2⟩ => by
    revert a1 a2; decide
  mul_one := fun ⟨a1, a2⟩ => by
    revert a1 a2; decide
  right_distrib := fun a b c => by
    change M0Z3.mk (m0Eval ⟨f3Add a.v1 b.v1, f3Add a.v2 b.v2⟩ c.v1)
                   (m0Eval ⟨f3Add a.v1 b.v1, f3Add a.v2 b.v2⟩ c.v2) = _
    rw [m0Eval_add, m0Eval_add]; rfl
  mul_zero := fun _ => rfl

/-- M₀(ℤ₃) is NOT left-distributive (hence is a genuine non-ring near-ring). -/
theorem M0Z3_not_left_distrib :
    ¬ (∀ a b c : M0Z3,
        RightNearRing.mul a (AddGrp.add b c) =
        AddGrp.add (RightNearRing.mul a b) (RightNearRing.mul a c)) := by
  intro h
  have h1 := h ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  cases h1

/-- M₀(ℤ₃) is von Neumann regular. -/
theorem M0Z3_isVonNeumannRegular : IsVonNeumannRegular M0Z3 := by
  intro ⟨u, v⟩
  let a1 : Fin 3 :=
    if u = ⟨1, by decide⟩ then ⟨1, by decide⟩
    else if v = ⟨1, by decide⟩ then ⟨2, by decide⟩
    else ⟨0, by decide⟩
  let a2 : Fin 3 :=
    if u = ⟨2, by decide⟩ then ⟨1, by decide⟩
    else if v = ⟨2, by decide⟩ then ⟨2, by decide⟩
    else ⟨0, by decide⟩
  refine ⟨⟨a1, a2⟩, ?_⟩
  revert u v; decide

/-- The 27-element Heisenberg group H₃(𝔽₃) of exponent 3, partitioned into 13 cyclic
    subgroups of order 3, each carrying the standard M₀(ℤ₃)-action on ℤ₃. -/
structure H3Z3 where
  x : Fin 3
  y : Fin 3
  z : Fin 3
deriving DecidableEq

private def h3z3Add (p q : H3Z3) : H3Z3 :=
  ⟨f3Add p.x q.x, f3Add p.y q.y, f3Add (f3Add p.z q.z) (f3Mul p.x q.y)⟩

private def h3z3Neg (p : H3Z3) : H3Z3 :=
  ⟨f3Neg p.x, f3Neg p.y, f3Add (f3Neg p.z) (f3Mul p.x p.y)⟩

instance instAddGrpH3Z3 : AddGrp H3Z3 where
  zero := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  add := h3z3Add
  neg := h3z3Neg
  add_assoc := by
    intro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ ⟨x3, y3, z3⟩
    change H3Z3.mk _ _ _ = H3Z3.mk _ _ _
    congr 1
    · exact f3Add_assoc x1 x2 x3
    · exact f3Add_assoc y1 y2 y3
    · dsimp only [h3z3Add]
      have hz : ∀ a b c d e f : Fin 3,
        f3Add (f3Add (f3Add (f3Add a b) c) d) (f3Add e f) =
        f3Add (f3Add a (f3Add (f3Add b d) f)) (f3Add c e) := by decide
      rw [f3Add_mul, f3Mul_add]
      exact hz z1 z2 (f3Mul x1 y2) z3 (f3Mul x1 y3) (f3Mul x2 y3)
  zero_add := fun ⟨x, y, z⟩ => by
    change H3Z3.mk (f3Add ⟨0, by decide⟩ x) (f3Add ⟨0, by decide⟩ y)
                   (f3Add (f3Add ⟨0, by decide⟩ z) (f3Mul ⟨0, by decide⟩ y)) = _
    rw [f3Zero_add, f3Zero_add, f3Zero_add, f3Zero_mul, f3Add_zero]
  add_zero := fun ⟨x, y, z⟩ => by
    change H3Z3.mk (f3Add x ⟨0, by decide⟩) (f3Add y ⟨0, by decide⟩)
                   (f3Add (f3Add z ⟨0, by decide⟩) (f3Mul x ⟨0, by decide⟩)) = _
    rw [f3Add_zero, f3Add_zero, f3Add_zero, f3Mul_zero, f3Add_zero]
  add_left_neg := fun ⟨x, y, z⟩ => by
    change H3Z3.mk (f3Add (f3Neg x) x) (f3Add (f3Neg y) y)
                   (f3Add (f3Add (f3Add (f3Neg z) (f3Mul x y)) z) (f3Mul (f3Neg x) y)) = _
    rw [f3Add_left_neg, f3Add_left_neg, f3Neg_mul]
    congr 1
    have h : ∀ a b : Fin 3, f3Add (f3Add (f3Add (f3Neg a) b) a) (f3Neg b) = ⟨0, by decide⟩ := by decide
    exact h z (f3Mul x y)
  add_right_neg := fun ⟨x, y, z⟩ => by
    change H3Z3.mk (f3Add x (f3Neg x)) (f3Add y (f3Neg y))
                   (f3Add (f3Add z (f3Add (f3Neg z) (f3Mul x y))) (f3Mul x (f3Neg y))) = _
    rw [f3Add_right_neg, f3Add_right_neg, f3Mul_neg]
    congr 1
    have h : ∀ a b : Fin 3, f3Add (f3Add a (f3Add (f3Neg a) b)) (f3Neg b) = ⟨0, by decide⟩ := by decide
    exact h z (f3Mul x y)

private def h3z3Scale (k : Fin 3) (p : H3Z3) : H3Z3 :=
  match k.val with
  | 0 => AddGrp.zero
  | 1 => p
  | _ => h3z3Add p p

private def h3z3Sign (p : H3Z3) : Fin 3 :=
  if p.x.val ≠ 0 then p.x
  else if p.y.val ≠ 0 then p.y
  else p.z

private def h3z3Smul (f : M0Z3) (p : H3Z3) : H3Z3 :=
  match (h3z3Sign p).val with
  | 0 => AddGrp.zero
  | 1 => h3z3Scale f.v1 p
  | _ => h3z3Scale f.v2 (h3z3Add p p)

private theorem h3z3_exp3 : ∀ (x y z : Fin 3),
    h3z3Add (h3z3Add ⟨x, y, z⟩ ⟨x, y, z⟩) ⟨x, y, z⟩ = AddGrp.zero := by decide

private theorem h3z3Scale_add : ∀ (k1 k2 : Fin 3) (x y z : Fin 3),
    h3z3Scale (f3Add k1 k2) ⟨x, y, z⟩ = h3z3Add (h3z3Scale k1 ⟨x, y, z⟩) (h3z3Scale k2 ⟨x, y, z⟩) := by decide

private theorem h3z3Sign_scale : ∀ (k : Fin 3) (x y z : Fin 3),
    h3z3Sign (h3z3Scale k ⟨x, y, z⟩) = f3Mul k (h3z3Sign ⟨x, y, z⟩) := by decide

private theorem h3z3Scale_twice : ∀ (x y z : Fin 3),
    h3z3Add (h3z3Add ⟨x, y, z⟩ ⟨x, y, z⟩) (h3z3Add ⟨x, y, z⟩ ⟨x, y, z⟩) = ⟨x, y, z⟩ := by decide

private theorem h3z3Sign_zero_iff : ∀ (x y z : Fin 3),
    h3z3Sign ⟨x, y, z⟩ = ⟨0, by decide⟩ ↔ (⟨x, y, z⟩ : H3Z3) = AddGrp.zero := by decide

instance instNActionM0Z3H3Z3 : NAction M0Z3 H3Z3 where
  smul := h3z3Smul
  add_smul := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨x, y, z⟩
    change h3z3Smul ⟨f3Add a1 b1, f3Add a2 b2⟩ ⟨x, y, z⟩ =
           h3z3Add (h3z3Smul ⟨a1, a2⟩ ⟨x, y, z⟩) (h3z3Smul ⟨b1, b2⟩ ⟨x, y, z⟩)
    unfold h3z3Smul
    match h : h3z3Sign ⟨x, y, z⟩ with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact h3z3Scale_add a1 b1 x y z
    | ⟨2, _⟩ =>
      cases hp : h3z3Add ⟨x, y, z⟩ ⟨x, y, z⟩ with
      | mk x' y' z' => exact h3z3Scale_add a2 b2 x' y' z'
  mul_smul := by
    intro a b ⟨x, y, z⟩
    change h3z3Smul ⟨m0Eval a b.v1, m0Eval a b.v2⟩ ⟨x, y, z⟩ =
           h3z3Smul a (h3z3Smul b ⟨x, y, z⟩)
    unfold h3z3Smul
    match hs : h3z3Sign ⟨x, y, z⟩ with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      simp only
      have hsign : h3z3Sign (h3z3Scale b.v1 ⟨x, y, z⟩) = b.v1 := by
        rw [h3z3Sign_scale, hs]
        have h1 : ∀ k : Fin 3, f3Mul k ⟨1, by decide⟩ = k := by decide
        exact h1 b.v1
      rw [hsign]
      match hb : b.v1 with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ =>
        simp only [m0Eval, h3z3Scale, h3z3Scale_twice]
    | ⟨2, _⟩ =>
      simp only
      have hs2 : h3z3Sign (h3z3Add ⟨x, y, z⟩ ⟨x, y, z⟩) = ⟨1, by decide⟩ := by
        have h := h3z3Sign_scale ⟨2, by decide⟩ x y z
        change h3z3Sign (h3z3Add ⟨x, y, z⟩ ⟨x, y, z⟩) = f3Mul ⟨2, by decide⟩ (h3z3Sign ⟨x, y, z⟩) at h
        rw [h, hs]; apply Fin.ext; simp only [f3Mul]
      have hsign : h3z3Sign (h3z3Scale b.v2 (h3z3Add ⟨x, y, z⟩ ⟨x, y, z⟩)) = b.v2 := by
        cases hp : h3z3Add ⟨x, y, z⟩ ⟨x, y, z⟩ with
        | mk x' y' z' =>
          rw [hp] at hs2
          rw [h3z3Sign_scale, hs2]
          have h1 : ∀ k : Fin 3, f3Mul k ⟨1, by decide⟩ = k := by decide
          exact h1 b.v2
      rw [hsign]
      match hb : b.v2 with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ =>
        have h4 : h3z3Add (h3z3Scale ⟨2, by decide⟩ (h3z3Add ⟨x, y, z⟩ ⟨x, y, z⟩))
                          (h3z3Scale ⟨2, by decide⟩ (h3z3Add ⟨x, y, z⟩ ⟨x, y, z⟩)) =
                  h3z3Add ⟨x, y, z⟩ ⟨x, y, z⟩ := by
          simp only [h3z3Scale, h3z3Scale_twice]
        simp only [m0Eval]
        rw [h4]
  one_smul := by
    intro ⟨x, y, z⟩
    change h3z3Smul ⟨⟨1, by decide⟩, ⟨2, by decide⟩⟩ ⟨x, y, z⟩ = ⟨x, y, z⟩
    unfold h3z3Smul
    match hs : h3z3Sign ⟨x, y, z⟩ with
    | ⟨0, _⟩ => exact ((h3z3Sign_zero_iff x y z).mp hs).symm
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => exact h3z3Scale_twice x y z
  smul_zero := fun _ => rfl

/-- The center Z(H₃(𝔽₃)) = {(0, 0, z)} is an M₀(ℤ₃)-subgroup of H₃(𝔽₃). -/
def Z_H3Z3 : NSubgroup M0Z3 H3Z3 where
  carrier := fun p => p.x = ⟨0, by decide⟩ ∧ p.y = ⟨0, by decide⟩
  zero_mem := ⟨rfl, rfl⟩
  add_mem := by
    intro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    change x1 = ⟨0, by decide⟩ at hx1; change y1 = ⟨0, by decide⟩ at hy1
    change x2 = ⟨0, by decide⟩ at hx2; change y2 = ⟨0, by decide⟩ at hy2
    subst hx1; subst hy1; subst hx2; subst hy2; exact ⟨rfl, rfl⟩
  neg_mem := by
    intro ⟨x, y, z⟩ ⟨hx, hy⟩
    change x = ⟨0, by decide⟩ at hx; change y = ⟨0, by decide⟩ at hy
    subst hx; subst hy
    exact ⟨by simp only [AddGrp.neg, h3z3Neg, f3Neg], by simp only [AddGrp.neg, h3z3Neg, f3Neg]⟩
  smul_mem := by
    intro ⟨v1, v2⟩ ⟨x, y, z⟩ ⟨hx, hy⟩
    change x = ⟨0, by decide⟩ at hx; change y = ⟨0, by decide⟩ at hy
    subst hx; subst hy
    revert v1 v2 z; decide

/-- Theorem 4.6 (Non-Ring VNR Near-Ring Obstruction):
    Even over the genuine non-ring von Neumann regular zero-symmetric near-ring M₀(ℤ₃),
    not every N-subgroup of every unital zero-symmetric N-group is pp-pure:
    Z(H₃(𝔽₃)) fails pp-purity in H₃(𝔽₃) via the commutator equation. -/
theorem M0Z3_H3Z3_not_isPPPure : ¬ IsPPPure Z_H3Z3 := by
  intro hpure
  let t : NTerm M0Z3 2 1 :=
    NTerm.add
      (NTerm.add (NTerm.add (NTerm.var ⟨0, by decide⟩) (NTerm.var ⟨1, by decide⟩))
                 (NTerm.add (NTerm.neg (NTerm.var ⟨0, by decide⟩)) (NTerm.neg (NTerm.var ⟨1, by decide⟩))))
      (NTerm.neg (NTerm.param ⟨0, by decide⟩))
  let sys : Fin 1 → NTerm M0Z3 2 1 := fun _ => t
  let p0 : H3Z3 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩⟩
  let ps : Fin 1 → H3Z3 := fun _ => p0
  have hps : ∀ j : Fin 1, Z_H3Z3.carrier (ps j) := fun _ => ⟨rfl, rfl⟩
  have hsol : ∃ xs : Fin 2 → H3Z3, ∀ i : Fin 1, evalTerm (sys i) xs ps = AddGrp.zero := by
    let u : H3Z3 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let v : H3Z3 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
    refine ⟨fun l => if l.1 = 0 then u else v, fun _ => ?_⟩
    decide
  obtain ⟨ys, hys_mem, hys_sol⟩ := hpure 2 1 1 sys ps hps hsol
  have hy0 := hys_mem ⟨0, by decide⟩
  have hy1 := hys_mem ⟨1, by decide⟩
  have h0 := hys_sol ⟨0, by decide⟩
  cases h_y0 : ys ⟨0, by decide⟩ with
  | mk x0 y0 z0 =>
    rw [h_y0] at hy0
    cases h_y1 : ys ⟨1, by decide⟩ with
    | mk x1 y1 z1 =>
      rw [h_y1] at hy1
      obtain ⟨hx0, hy0'⟩ := hy0
      obtain ⟨hx1, hy1'⟩ := hy1
      change x0 = ⟨0, by decide⟩ at hx0; change y0 = ⟨0, by decide⟩ at hy0'
      change x1 = ⟨0, by decide⟩ at hx1; change y1 = ⟨0, by decide⟩ at hy1'
      subst hx0; subst hy0'; subst hx1; subst hy1'
      have hcomm : ∀ (a b : Fin 3),
          AddGrp.add
            (AddGrp.add (AddGrp.add (H3Z3.mk ⟨0, by decide⟩ ⟨0, by decide⟩ a)
                                    (H3Z3.mk ⟨0, by decide⟩ ⟨0, by decide⟩ b))
                        (AddGrp.add (AddGrp.neg (H3Z3.mk ⟨0, by decide⟩ ⟨0, by decide⟩ a))
                                    (AddGrp.neg (H3Z3.mk ⟨0, by decide⟩ ⟨0, by decide⟩ b))))
            (AddGrp.neg p0) ≠ AddGrp.zero := by decide
      have h0' : AddGrp.add
            (AddGrp.add (AddGrp.add (H3Z3.mk ⟨0, by decide⟩ ⟨0, by decide⟩ z0)
                                    (H3Z3.mk ⟨0, by decide⟩ ⟨0, by decide⟩ z1))
                        (AddGrp.add (AddGrp.neg (H3Z3.mk ⟨0, by decide⟩ ⟨0, by decide⟩ z0))
                                    (AddGrp.neg (H3Z3.mk ⟨0, by decide⟩ ⟨0, by decide⟩ z1))))
            (AddGrp.neg p0) = AddGrp.zero := by
        simpa only [sys, t, ps, evalTerm, h_y0, h_y1] using h0
      exact hcomm z0 z1 h0'

end M0Z3Section

/-! ## Section 5: Pure N-Ideals and the Prime Notions of Section 9.2 -/

section PrimeNotions

/-- Ideal product predicate: x ∈ I · J iff x = i * j for some i ∈ I, j ∈ J (elementwise product). -/
def IdealProdSub {N : Type u} [RightNearRing N] (I J P : TwoSidedIdeal N) : Prop :=
  ∀ a b : N, I.carrier a → J.carrier b → P.carrier (RightNearRing.mul a b)

/-- A two-sided ideal P ◁ N is 0-prime if I · J ⊆ P implies I ⊆ P or J ⊆ P. -/
def IsZeroPrime {N : Type u} [RightNearRing N] (P : TwoSidedIdeal N) : Prop :=
  ∀ I J : TwoSidedIdeal N, IdealProdSub I J P →
    (∀ x, I.carrier x → P.carrier x) ∨ (∀ x, J.carrier x → P.carrier x)

/-- A two-sided ideal P ◁ N is 3-prime if a N b ⊆ P implies a ∈ P or b ∈ P. -/
def IsThreePrime {N : Type u} [RightNearRing N] (P : TwoSidedIdeal N) : Prop :=
  ∀ a b : N, (∀ n : N, P.carrier (RightNearRing.mul (RightNearRing.mul a n) b)) →
    P.carrier a ∨ P.carrier b

/-- A two-sided ideal P ◁ N is completely prime if a * b ∈ P implies a ∈ P or b ∈ P. -/
def IsCompletelyPrime {N : Type u} [RightNearRing N] (P : TwoSidedIdeal N) : Prop :=
  ∀ a b : N, P.carrier (RightNearRing.mul a b) → P.carrier a ∨ P.carrier b

/-- A two-sided ideal P ◁ N is equiprime (Booth-Groenewald-Veldsman [17], Section 9.2) if
    for all a ∉ P and x, y ∈ N, (∀ n ∈ N, a n x - a n y ∈ P) implies x - y ∈ P. -/
def IsEquiprime {N : Type u} [RightNearRing N] (P : TwoSidedIdeal N) : Prop :=
  ∀ a x y : N, ¬ P.carrier a →
    (∀ n : N, P.carrier (AddGrp.sub (RightNearRing.mul (RightNearRing.mul a n) x)
                                    (RightNearRing.mul (RightNearRing.mul a n) y))) →
    P.carrier (AddGrp.sub x y)

/-- Theorem 5.1a: Every equiprime ideal of a zero-symmetric right near-ring is 3-prime. -/
theorem equiprime_implies_threePrime {N : Type u} [RightNearRing N]
    {P : TwoSidedIdeal N} (heq : IsEquiprime P) : IsThreePrime P := by
  intro a b hab
  cases Classical.em (P.carrier a) with
  | inl ha => exact Or.inl ha
  | inr hna =>
    right
    have hsub : P.carrier (AddGrp.sub b AddGrp.zero) := by
      apply heq a b AddGrp.zero hna
      intro n
      simp only [AddGrp.sub, RightNearRing.mul_zero, AddGrp.neg_zero, AddGrp.add_zero]
      exact hab n
    simp only [AddGrp.sub, AddGrp.neg_zero, AddGrp.add_zero] at hsub
    exact hsub

/-- Theorem 5.1b: Every completely prime ideal of a unital zero-symmetric right near-ring is 3-prime. -/
theorem completelyPrime_implies_threePrime {N : Type u} [RightNearRing N]
    {P : TwoSidedIdeal N} (hcp : IsCompletelyPrime P) : IsThreePrime P := by
  intro a b hab
  have h1 := hab RightNearRing.one
  rw [RightNearRing.mul_one] at h1
  exact hcp a b h1

/-- Theorem 5.1c: Every 3-prime ideal of a zero-symmetric right near-ring is 0-prime. -/
theorem threePrime_implies_zeroPrime {N : Type u} [RightNearRing N]
    {P : TwoSidedIdeal N} (h3p : IsThreePrime P) : IsZeroPrime P := by
  intro I J hIJ
  cases Classical.em (∀ x, I.carrier x → P.carrier x) with
  | inl hI => exact Or.inl hI
  | inr hnI =>
    right
    have hex : ∃ a, I.carrier a ∧ ¬ P.carrier a := by
      apply Classical.byContradiction; intro h
      apply hnI; intro x hx
      apply Classical.byContradiction; intro hnx
      exact h ⟨x, hx, hnx⟩
    obtain ⟨a, haI, hnaP⟩ := hex
    intro b hbJ
    cases h3p a b (fun n => hIJ (RightNearRing.mul a n) b (I.mul_right_mem n haI) hbJ) with
    | inl haP => exact False.elim (hnaP haP)
    | inr hbP => exact hbP

/-- Theorem 5.2a (Pure Ideals and 0-Prime Ideals):
    If P ◁ N is pp-pure in N and Q ◁ N is 0-prime, then for every ideal I ◁ N,
    I ∩ P ⊆ Q iff I ⊆ Q or P ⊆ Q. -/
theorem pure_ideal_zeroPrime_inter {N : Type u} [RightNearRing N]
    {P Q : TwoSidedIdeal N} (_hP : IsPPPure P.toNSubgroup) (hQ : IsZeroPrime Q)
    (I : TwoSidedIdeal N) :
    (∀ x, I.carrier x ∧ P.carrier x → Q.carrier x) ↔
    (∀ x, I.carrier x → Q.carrier x) ∨ (∀ x, P.carrier x → Q.carrier x) := by
  constructor
  · intro hinter
    apply hQ I P
    intro a b ha hb
    exact hinter (RightNearRing.mul a b) ⟨I.mul_right_mem b ha, P.smul_mem a hb⟩
  · intro h x ⟨hxI, hxP⟩
    cases h with
    | inl hIQ => exact hIQ x hxI
    | inr hPQ => exact hPQ x hxP

/-- Theorem 5.2b: If every two-sided ideal of N is pp-pure in N, then:
    (1) Every ideal I is idempotent (I · I = I), so N is 0-semiprime;
    (2) An ideal Q ◁ N is 0-prime iff Q is meet-irreducible in the lattice of ideals. -/
theorem all_ideals_pure_zeroPrime_iff_meetIrreducible {N : Type u} [RightNearRing N]
    (hall : ∀ I : TwoSidedIdeal N, IsPPPure I.toNSubgroup) :
    (∀ I : TwoSidedIdeal N, ∀ x : N, I.carrier x ↔
      ∃ a b : N, I.carrier a ∧ I.carrier b ∧ RightNearRing.mul a b = x) ∧
    (∀ Q : TwoSidedIdeal N, IsZeroPrime Q ↔
      ∀ I J : TwoSidedIdeal N, (∀ x, I.carrier x ∧ J.carrier x → Q.carrier x) →
        (∀ x, I.carrier x → Q.carrier x) ∨ (∀ x, J.carrier x → Q.carrier x)) := by
  constructor
  · intro I x
    have h := isPPPure_ideal_inter_eq_mul (hall I) I.carrier (fun n ha => I.mul_right_mem n ha) x
    exact ⟨fun hx => h.mp ⟨hx, hx⟩, fun hex => (h.mpr hex).1⟩
  · intro Q
    constructor
    · intro hQ I J hIJ
      exact (pure_ideal_zeroPrime_inter (hall J) hQ I).mp hIJ
    · intro hmeet I J hIJ
      apply hmeet I J
      intro x ⟨hxI, hxJ⟩
      obtain ⟨a, b, haI, hbJ, hab⟩ :=
        (isPPPure_ideal_inter_eq_mul (hall J) I.carrier (fun n ha => I.mul_right_mem n ha) x).mp ⟨hxI, hxJ⟩
      rw [← hab]
      exact hIJ a b haI hbJ

/-- Theorem 5.3: If every N-subgroup of N is pp-pure in N, then N is 3-semiprime
    (∀ a, a N a = {0} → a = 0). -/
theorem all_NSubgroups_pure_implies_threeSemiprime {N : Type u} [RightNearRing N]
    (hall : ∀ H : NSubgroup N N, IsPPPure H) :
    ∀ a : N, (∀ n : N, RightNearRing.mul (RightNearRing.mul a n) a = AddGrp.zero) → a = AddGrp.zero := by
  intro a ha
  obtain ⟨r, hr⟩ := all_NSubgroups_pure_implies_VNR hall a
  rw [← hr, ha r]

/-- Theorem 5.4: Over a left-distributive zero-symmetric near-ring N with 1 and no zero divisors
    (i.e. (0) is completely prime), the ONLY pp-pure two-sided ideals of N are {0} and N. -/
theorem leftDistrib_domain_pure_ideals_trivial {N : Type u} [RightNearRing N]
    (hldist : ∀ a b c : N,
      RightNearRing.mul a (AddGrp.add b c) = AddGrp.add (RightNearRing.mul a b) (RightNearRing.mul a c))
    (hdom : ∀ a b : N, RightNearRing.mul a b = AddGrp.zero → a = AddGrp.zero ∨ b = AddGrp.zero)
    (P : TwoSidedIdeal N) (hP : IsPPPure P.toNSubgroup) :
    (∀ x : N, P.carrier x → x = AddGrp.zero) ∨ (∀ x : N, P.carrier x) := by
  cases Classical.em (∀ x : N, P.carrier x → x = AddGrp.zero) with
  | inl h0 => exact Or.inl h0
  | inr hn0 =>
    right
    have hex : ∃ p : N, P.carrier p ∧ p ≠ AddGrp.zero := by
      apply Classical.byContradiction; intro h
      apply hn0; intro x hx
      apply Classical.byContradiction; intro hnx
      exact h ⟨x, hx, hnx⟩
    obtain ⟨p, hpP, hp0⟩ := hex
    obtain ⟨u, huP, hpu⟩ := isPPPure_right_s_unital hP hpP
    have hmul_neg : ∀ a b : N, RightNearRing.mul a (AddGrp.neg b) = AddGrp.neg (RightNearRing.mul a b) := by
      intro a b
      apply AddGrp.add_right_cancel (c := RightNearRing.mul a b)
      rw [← hldist, AddGrp.add_left_neg, RightNearRing.mul_zero, AddGrp.add_left_neg]
    have hsub0 : RightNearRing.mul p (AddGrp.sub u RightNearRing.one) = AddGrp.zero := by
      simp only [AddGrp.sub, hldist, hmul_neg, RightNearRing.mul_one, hpu, AddGrp.add_right_neg]
    have hu1 : u = RightNearRing.one := by
      cases hdom p (AddGrp.sub u RightNearRing.one) hsub0 with
      | inl h => exact False.elim (hp0 h)
      | inr h => exact (AddGrp.sub_eq_zero_iff u RightNearRing.one).mp h
    intro x
    rw [← RightNearRing.mul_one x, ← hu1]
    exact P.smul_mem x huP

/-- Theorem 5.5a: In B4 = F₂ × F₂, P = {(x, false)} is a proper nonzero two-sided ideal that is
    simultaneously pp-pure, equiprime, and completely prime. -/
def B4_ideal_left : TwoSidedIdeal B4 where
  carrier := fun a => a.2 = false
  zero_mem := rfl
  add_mem := by intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb; change a2 = false at ha; change b2 = false at hb; subst ha; subst hb; rfl
  neg_mem := fun ha => ha
  smul_mem := by intro ⟨r1, r2⟩ ⟨a1, a2⟩ ha; change a2 = false at ha; subst ha; cases r2 <;> rfl
  normal_mem := by intro ⟨g1, g2⟩ ⟨k1, k2⟩ hk; change k2 = false at hk; subst hk; cases g2 <;> rfl
  ideal_smul := by intro ⟨r1, r2⟩ ⟨g1, g2⟩ ⟨k1, k2⟩ hk; change k2 = false at hk; subst hk; cases r2 <;> cases g2 <;> rfl
  mul_right_mem := by intro ⟨a1, a2⟩ ⟨n1, n2⟩ ha; change a2 = false at ha; subst ha; rfl

theorem B4_pure_equiprime_completelyPrime :
    IsPPPure B4_ideal_left.toNSubgroup ∧
    IsEquiprime B4_ideal_left ∧
    IsCompletelyPrime B4_ideal_left ∧
    B4_ideal_left.carrier (true, false) ∧
    ¬ B4_ideal_left.carrier RightNearRing.one := by
  refine ⟨?_, ?_, ?_, rfl, fun h => by cases h⟩
  · apply retract_isPPPure
    refine ⟨{ toFun := fun a => (a.1, false),
              map_add := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => rfl,
              map_smul := fun ⟨r1, r2⟩ ⟨a1, a2⟩ => by cases r2 <;> rfl },
            fun _ => rfl,
            fun ⟨a1, a2⟩ ha => by change a2 = false at ha; subst ha; rfl⟩
  · intro ⟨a1, a2⟩ ⟨x1, x2⟩ ⟨y1, y2⟩ hna h
    have ha2 : a2 = true := by cases a2 <;> simp_all [B4_ideal_left]
    subst ha2
    have h1 := h (true, true)
    change xor (true && x2) (true && y2) = false at h1
    change xor x2 y2 = false
    cases x2 <;> cases y2 <;> cases h1 <;> rfl
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
    change (a2 && b2) = false at hab
    cases a2 <;> cases b2
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · cases hab

/-- Theorem 5.5b: In the non-ring VNR near-ring M₀(ℤ₃), the zero ideal (0) is pp-pure,
    equiprime (hence 3-prime and 0-prime), yet NOT completely prime. -/
def M0Z3_zero_ideal : TwoSidedIdeal M0Z3 where
  carrier := fun a => a = AddGrp.zero
  zero_mem := rfl
  add_mem := by intro a b ha hb; rw [ha, hb, AddGrp.zero_add]
  neg_mem := by intro a ha; rw [ha, AddGrp.neg_zero]
  smul_mem := by intro n a ha; rw [ha, NAction.smul_zero]
  normal_mem := by intro g k hk; rw [hk, AddGrp.add_zero, AddGrp.add_right_neg]
  ideal_smul := by intro n g k hk; rw [hk, AddGrp.add_zero, AddGrp.add_right_neg]
  mul_right_mem := by intro a n ha; rw [ha, RightNearRing.zero_mul]

theorem M0Z3_zero_pure_equiprime_not_cprime :
    IsPPPure M0Z3_zero_ideal.toNSubgroup ∧
    IsEquiprime M0Z3_zero_ideal ∧
    ¬ IsCompletelyPrime M0Z3_zero_ideal := by
  refine ⟨?_, ?_, ?_⟩
  · apply retract_isPPPure
    refine ⟨{ toFun := fun _ => AddGrp.zero,
              map_add := fun _ _ => (AddGrp.zero_add AddGrp.zero).symm,
              map_smul := fun n _ => (NAction.smul_zero n).symm },
            fun _ => rfl,
            fun h hh => hh.symm⟩
  · intro a x y hna h
    change AddGrp.sub x y = AddGrp.zero
    rw [AddGrp.sub_eq_zero_iff]
    have hcomp : ∀ n : M0Z3, RightNearRing.mul (RightNearRing.mul a n) x =
                             RightNearRing.mul (RightNearRing.mul a n) y := fun n =>
      (AddGrp.sub_eq_zero_iff _ _).mp (h n)
    -- Since a ≠ 0, there is c ∈ {1, 2} with m0Eval a c ≠ 0
    have hex_c : ∃ c : Fin 3, m0Eval a c ≠ ⟨0, by decide⟩ := by
      cases a with
      | mk a1 a2 =>
        cases Classical.em (a1 = ⟨0, by decide⟩) with
        | inr h1 => refine ⟨⟨1, by decide⟩, ?_⟩; exact h1
        | inl h1 =>
          cases Classical.em (a2 = ⟨0, by decide⟩) with
          | inr h2 => refine ⟨⟨2, by decide⟩, ?_⟩; exact h2
          | inl h2 => subst h1; subst h2; exact False.elim (hna rfl)
    obtain ⟨c, hc⟩ := hex_c
    have hpt : ∀ u v : Fin 3,
        m0Eval a (m0Eval ⟨c, ⟨0, by decide⟩⟩ u) = m0Eval a (m0Eval ⟨c, ⟨0, by decide⟩⟩ v) →
        m0Eval a (m0Eval ⟨⟨0, by decide⟩, c⟩ u) = m0Eval a (m0Eval ⟨⟨0, by decide⟩, c⟩ v) →
        u = v := by
      intro u v h1 h2
      have hlemma : ∀ (c r u v : Fin 3), r ≠ ⟨0, by decide⟩ →
          (if u = ⟨1, by decide⟩ then r else ⟨0, by decide⟩) = (if v = ⟨1, by decide⟩ then r else ⟨0, by decide⟩) →
          (if u = ⟨2, by decide⟩ then r else ⟨0, by decide⟩) = (if v = ⟨2, by decide⟩ then r else ⟨0, by decide⟩) →
          u = v := by decide
      have hm1 : ∀ t : Fin 3, m0Eval a (m0Eval ⟨c, ⟨0, by decide⟩⟩ t) =
          if t = ⟨1, by decide⟩ then m0Eval a c else ⟨0, by decide⟩ := fun t => by
        match t with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
      have hm2 : ∀ t : Fin 3, m0Eval a (m0Eval ⟨⟨0, by decide⟩, c⟩ t) =
          if t = ⟨2, by decide⟩ then m0Eval a c else ⟨0, by decide⟩ := fun t => by
        match t with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
      rw [hm1 u, hm1 v] at h1
      rw [hm2 u, hm2 v] at h2
      exact hlemma c (m0Eval a c) u v hc h1 h2
    have h1 := hcomp ⟨c, ⟨0, by decide⟩⟩
    have h2 := hcomp ⟨⟨0, by decide⟩, c⟩
    have hv1_1 := congrArg M0Z3.v1 h1
    have hv1_2 := congrArg M0Z3.v1 h2
    have hv2_1 := congrArg M0Z3.v2 h1
    have hv2_2 := congrArg M0Z3.v2 h2
    have hxv1 : x.v1 = y.v1 := hpt x.v1 y.v1
      (by rw [← m0Eval_comp a ⟨c, ⟨0, by decide⟩⟩ x.v1, ← m0Eval_comp a ⟨c, ⟨0, by decide⟩⟩ y.v1]; exact hv1_1)
      (by rw [← m0Eval_comp a ⟨⟨0, by decide⟩, c⟩ x.v1, ← m0Eval_comp a ⟨⟨0, by decide⟩, c⟩ y.v1]; exact hv1_2)
    have hxv2 : x.v2 = y.v2 := hpt x.v2 y.v2
      (by rw [← m0Eval_comp a ⟨c, ⟨0, by decide⟩⟩ x.v2, ← m0Eval_comp a ⟨c, ⟨0, by decide⟩⟩ y.v2]; exact hv2_1)
      (by rw [← m0Eval_comp a ⟨⟨0, by decide⟩, c⟩ x.v2, ← m0Eval_comp a ⟨⟨0, by decide⟩, c⟩ y.v2]; exact hv2_2)
    cases x; cases y; simp only at hxv1 hxv2; subst hxv1; subst hxv2; rfl
  · intro hcp
    let e1 : M0Z3 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
    let e2 : M0Z3 := ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩
    have hmul : RightNearRing.mul e1 e2 = AddGrp.zero := rfl
    cases hcp e1 e2 hmul with
    | inl h => have h' := congrArg (fun m => (M0Z3.v1 m).val) h; cases h'
    | inr h => have h' := congrArg (fun m => (M0Z3.v2 m).val) h; cases h'

end PrimeNotions

end NearRingPurity

/-! ## Axiom Verification -/
#print axioms NearRingPurity.retract_isPPPure
#print axioms NearRingPurity.isPPPure_rd_pure
#print axioms NearRingPurity.isPPPure_right_s_unital
#print axioms NearRingPurity.isPPPure_ideal_inter_eq_mul
#print axioms NearRingPurity.K4_isSplitNIdeal
#print axioms NearRingPurity.K4_not_isPPPure
#print axioms NearRingPurity.all_NSubgroups_pure_implies_VNR
#print axioms NearRingPurity.card_le_two_implies_all_NSubgroups_pure
#print axioms NearRingPurity.heisenberg_center_not_isPPPure
#print axioms NearRingPurity.frobTwist_not_isPPPure
#print axioms NearRingPurity.commRing_fieldhouse_iff
#print axioms NearRingPurity.M0Z3_H3Z3_not_isPPPure
#print axioms NearRingPurity.equiprime_implies_threePrime
#print axioms NearRingPurity.all_ideals_pure_zeroPrime_iff_meetIrreducible
#print axioms NearRingPurity.leftDistrib_domain_pure_ideals_trivial
#print axioms NearRingPurity.B4_pure_equiprime_completelyPrime
#print axioms NearRingPurity.M0Z3_zero_pure_equiprime_not_cprime

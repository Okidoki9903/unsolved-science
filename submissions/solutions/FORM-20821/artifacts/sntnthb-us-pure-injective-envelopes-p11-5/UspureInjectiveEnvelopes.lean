/-!
# Non-Existence of Uniform S-Pure-Injective Envelopes
# (Resolution of Problem 11.5, Part 1, of Pandey & Pandey 2026)

Target reference:
  R. J. Pandey and A. K. Pandey,
  "Purity in Module Theory and Its Relatives: A Survey of Foundations,
   Recent Advances and Open Problems",
  Scholars Journal of Physics, Mathematics and Statistics 13(10) (2026), 331-349,
  DOI: https://doi.org/10.36347/sjpms.2026.v13i10.002.

Problem 11.5 (p. 344) asks:
  "Develop a theory of u-S-pure-injective modules. Do u-S-pure-injective envelopes exist?
   Is there a topological space whose closed subsets correspond to the classes closed under
   products, direct limits and u-S-pure submodules?"

In this standalone Lean 4 (v4.36.0, Init-only) formalization, we:
1. Formalize commutative rings, multiplicative subsets, modules, homomorphisms, binary direct
   sums, arbitrary direct products, direct summands, and Cohn equational purity (P3).
2. Formalize pure-injective modules, fixed-s pure-injective modules, and u-S-pure-injective
   modules (both in the pure-extension form, the Pext^1 splitting form, and the pure-injective
   hull factorization form suggested in the Approach to Problem 11.5), and prove the exact
   three-way equivalence.
3. Prove foundational closure theorems:
   - Pure-injective and u-S-torsion modules are u-S-pure-injective.
   - u-S-pure-injective modules are closed under direct summands and finite direct sums.
   - For a fixed s in S, s-pure-injective modules are closed under arbitrary direct products;
     hence if S has a weakly absorbing element s0 (for all s in S, s0 is a multiple of s),
     u-S-pure-injective modules are closed under arbitrary direct products.
4. Prove the general preenvelope obstruction: any class C of R-modules closed under direct
   summands that is preenveloping must be closed under arbitrary direct products.
5. Construct from first principles the commutative Noetherian UFD R = Z[x] and the
   multiplicative subset S = {x^n : n in Nat} of non-zero-divisors, together with the
   family E_n = (Z[x]/(x^(n+1)))^(Nat).
   - Every E_n is u-S-torsion (annihilated by x^(n+1)), hence u-S-pure-injective.
   - The canonical inclusion E_n -> (Z[x]/(x^(n+1)))^Nat is Cohn-pure.
   - For every m in Nat, E_m is NOT x^m-pure-injective (via the 2-adic witness w_j = 2^j).
   - Therefore P = Prod_{n in Nat} E_n is NOT u-S-pure-injective.
6. Conclude that the class of u-S-pure-injective Z[x]-modules is NOT closed under direct
   products, NOT preenveloping, and NOT enveloping — refuting the existence of
   u-S-pure-injective envelopes in general (and likewise for any summand-closed class
   between u-S-torsion and u-S-pure-injective modules).
-/

namespace USPureInjective

/-! ## Section 1: Commutative Rings, Multiplicative Subsets, and Modules -/

structure CommRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

theorem CommRing.add_zero (R : CommRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem CommRing.mul_one (R : CommRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

theorem CommRing.right_distrib (R : CommRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem CommRing.add_left_cancel (R : CommRing) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) :=
    congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

theorem CommRing.mul_zero (R : CommRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply R.add_left_cancel (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, R.add_zero]

theorem CommRing.zero_mul (R : CommRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, R.mul_zero]

structure MultSet (R : CommRing) where
  mem : R.Carrier → Prop
  one_mem : mem R.one
  mul_mem : ∀ a b, mem a → mem b → mem (R.mul a b)

structure RMod (R : CommRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

theorem RMod.add_zero {R : CommRing} (M : RMod R) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem RMod.add_left_cancel {R : CommRing} (M : RMod R) {x y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 : M.add (M.neg x) (M.add x y) = M.add (M.neg x) (M.add x z) :=
    congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

theorem RMod.smul_zero {R : CommRing} (M : RMod R) (r : R.Carrier) : M.smul r M.zero = M.zero := by
  apply M.add_left_cancel (x := M.smul r M.zero)
  rw [← M.smul_add, M.zero_add, M.add_zero]

theorem RMod.zero_smul {R : CommRing} (M : RMod R) (x : M.Carrier) : M.smul R.zero x = M.zero := by
  apply M.add_left_cancel (x := M.smul R.zero x)
  rw [← M.add_smul, R.zero_add, M.add_zero]

structure RHom {R : CommRing} (A B : RMod R) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (A.smul r x) = B.smul r (toFun x)

theorem RHom.ext {R : CommRing} {A B : RMod R} {f g : RHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [RHom.mk.injEq]
  exact funext h

theorem RHom.map_zero {R : CommRing} {A B : RMod R} (f : RHom A B) : f.toFun A.zero = B.zero := by
  apply B.add_left_cancel (x := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, B.add_zero]

def RHom.id {R : CommRing} (A : RMod R) : RHom A A where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

def RHom.comp {R : CommRing} {A B C : RMod R} (g : RHom B C) (f : RHom A B) : RHom A C where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul r x := by rw [f.map_smul, g.map_smul]

def RHom.zeroHom {R : CommRing} (A B : RMod R) : RHom A B where
  toFun _ := B.zero
  map_add _ _ := (B.zero_add B.zero).symm
  map_smul r _ := (B.smul_zero r).symm

def RHom.smulHom {R : CommRing} {A B : RMod R} (s : R.Carrier) (f : RHom A B) : RHom A B where
  toFun x := B.smul s (f.toFun x)
  map_add x y := by rw [f.map_add, B.smul_add]
  map_smul r x := by
    rw [f.map_smul, ← B.mul_smul, R.mul_comm, B.mul_smul]

theorem RHom.comp_assoc {R : CommRing} {A B C D : RMod R}
    (h : RHom C D) (g : RHom B C) (f : RHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  RHom.ext (fun _ => rfl)

theorem RHom.id_comp {R : CommRing} {A B : RMod R} (f : RHom A B) :
    (RHom.id B).comp f = f :=
  RHom.ext (fun _ => rfl)

theorem RHom.comp_id {R : CommRing} {A B : RMod R} (f : RHom A B) :
    f.comp (RHom.id A) = f :=
  RHom.ext (fun _ => rfl)

theorem RHom.comp_smulHom {R : CommRing} {A B C : RMod R} (s : R.Carrier)
    (g : RHom B C) (f : RHom A B) :
    g.comp (RHom.smulHom s f) = RHom.smulHom s (g.comp f) :=
  RHom.ext (fun x => g.map_smul s (f.toFun x))

theorem RHom.smulHom_comp {R : CommRing} {A B C : RMod R} (s : R.Carrier)
    (g : RHom B C) (f : RHom A B) :
    (RHom.smulHom s g).comp f = RHom.smulHom s (g.comp f) :=
  RHom.ext (fun _ => rfl)

theorem RHom.one_smulHom {R : CommRing} {A B : RMod R} (f : RHom A B) :
    RHom.smulHom R.one f = f :=
  RHom.ext (fun x => B.one_smul (f.toFun x))

theorem RHom.mul_smulHom {R : CommRing} {A B : RMod R} (r s : R.Carrier) (f : RHom A B) :
    RHom.smulHom (R.mul r s) f = RHom.smulHom r (RHom.smulHom s f) :=
  RHom.ext (fun x => B.mul_smul r s (f.toFun x))

/-- Binary direct sum A ⊕ B of R-modules. -/
def DirectSum2 {R : CommRing} (A B : RMod R) : RMod R where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add p q := (A.add p.1 q.1, B.add p.2 q.2)
  neg p := (A.neg p.1, B.neg p.2)
  smul r p := (A.smul r p.1, B.smul r p.2)
  add_assoc _ _ _ := Prod.ext (A.add_assoc _ _ _) (B.add_assoc _ _ _)
  add_comm _ _ := Prod.ext (A.add_comm _ _) (B.add_comm _ _)
  zero_add _ := Prod.ext (A.zero_add _) (B.zero_add _)
  add_left_neg _ := Prod.ext (A.add_left_neg _) (B.add_left_neg _)
  smul_add _ _ _ := Prod.ext (A.smul_add _ _ _) (B.smul_add _ _ _)
  add_smul _ _ _ := Prod.ext (A.add_smul _ _ _) (B.add_smul _ _ _)
  mul_smul _ _ _ := Prod.ext (A.mul_smul _ _ _) (B.mul_smul _ _ _)
  one_smul _ := Prod.ext (A.one_smul _) (B.one_smul _)

def DirectSum2.fst {R : CommRing} (A B : RMod R) : RHom (DirectSum2 A B) A where
  toFun p := p.1
  map_add _ _ := rfl
  map_smul _ _ := rfl

def DirectSum2.snd {R : CommRing} (A B : RMod R) : RHom (DirectSum2 A B) B where
  toFun p := p.2
  map_add _ _ := rfl
  map_smul _ _ := rfl

def DirectSum2.pair {R : CommRing} {M A B : RMod R} (f : RHom M A) (g : RHom M B) :
    RHom M (DirectSum2 A B) where
  toFun x := (f.toFun x, g.toFun x)
  map_add x y := Prod.ext (f.map_add x y) (g.map_add x y)
  map_smul r x := Prod.ext (f.map_smul r x) (g.map_smul r x)

/-- Arbitrary direct product Π_{i : I} F i of R-modules. -/
def DirectProd {R : CommRing} {I : Type} (F : I → RMod R) : RMod R where
  Carrier := ∀ i : I, (F i).Carrier
  zero := fun i => (F i).zero
  add f g := fun i => (F i).add (f i) (g i)
  neg f := fun i => (F i).neg (f i)
  smul r f := fun i => (F i).smul r (f i)
  add_assoc _ _ _ := funext (fun i => (F i).add_assoc _ _ _)
  add_comm _ _ := funext (fun i => (F i).add_comm _ _)
  zero_add _ := funext (fun i => (F i).zero_add _)
  add_left_neg _ := funext (fun i => (F i).add_left_neg _)
  smul_add _ _ _ := funext (fun i => (F i).smul_add _ _ _)
  add_smul _ _ _ := funext (fun i => (F i).add_smul _ _ _)
  mul_smul _ _ _ := funext (fun i => (F i).mul_smul _ _ _)
  one_smul _ := funext (fun i => (F i).one_smul _)

def DirectProd.proj {R : CommRing} {I : Type} (F : I → RMod R) (i : I) :
    RHom (DirectProd F) (F i) where
  toFun f := f i
  map_add _ _ := rfl
  map_smul _ _ := rfl

def DirectProd.tuple {R : CommRing} {I : Type} {M : RMod R} {F : I → RMod R}
    (g : ∀ i : I, RHom M (F i)) : RHom M (DirectProd F) where
  toFun x := fun i => (g i).toFun x
  map_add x y := funext (fun i => (g i).map_add x y)
  map_smul r x := funext (fun i => (g i).map_smul r x)

/-- Inclusion of a single factor into a direct product (decidable index equality). -/
def DirectProd.incl {R : CommRing} {I : Type} [DecidableEq I] (F : I → RMod R) (i : I) :
    RHom (F i) (DirectProd F) where
  toFun x := fun j => if h : j = i then h ▸ x else (F j).zero
  map_add x y := funext fun j => by
    change (if h : j = i then h ▸ (F i).add x y else (F j).zero) =
           (F j).add (if h : j = i then h ▸ x else (F j).zero)
                     (if h : j = i then h ▸ y else (F j).zero)
    by_cases h : j = i
    · subst h; simp
    · simp [h, (F j).zero_add]
  map_smul r x := funext fun j => by
    change (if h : j = i then h ▸ (F i).smul r x else (F j).zero) =
           (F j).smul r (if h : j = i then h ▸ x else (F j).zero)
    by_cases h : j = i
    · subst h; simp
    · simp [h, (F j).smul_zero]

/-- A is a direct summand of B if there is a split monomorphism A -> B. -/
def IsDirectSummand {R : CommRing} (A B : RMod R) : Prop :=
  ∃ (ι : RHom A B) (π : RHom B A), π.comp ι = RHom.id A

theorem DirectProd.factor_isDirectSummand {R : CommRing} {I : Type} [DecidableEq I]
    (F : I → RMod R) (i : I) : IsDirectSummand (F i) (DirectProd F) := by
  refine ⟨DirectProd.incl F i, DirectProd.proj F i, ?_⟩
  apply RHom.ext
  intro x
  simp [RHom.comp, RHom.id, DirectProd.proj, DirectProd.incl]

/-! ## Section 2: Cohn Equational Purity (P3) and u-S-Pure-Injective Modules -/

/-- Finite linear combination ∑_{j=0}^{n-1} r_j · x_j in an R-module M. -/
def linComb {R : CommRing} {M : RMod R} :
    (n : Nat) → (Fin n → R.Carrier) → (Fin n → M.Carrier) → M.Carrier
  | 0, _, _ => M.zero
  | n + 1, r, x =>
      M.add (M.smul (r ⟨0, Nat.zero_lt_succ n⟩) (x ⟨0, Nat.zero_lt_succ n⟩))
            (linComb n (fun j => r j.succ) (fun j => x j.succ))

/-- Cohn purity via the equational criterion (P3) (Pandey & Pandey Section 2.1):
    f : A -> B is a pure monomorphism if it is injective and every finite system
    of linear equations over R with constants in f(A) solvable in B is solvable in A. -/
def IsPureMono {R : CommRing} {A B : RMod R} (f : RHom A B) : Prop :=
  (∀ x y, f.toFun x = f.toFun y → x = y) ∧
  ∀ (m n : Nat) (r : Fin m → Fin n → R.Carrier) (a : Fin m → A.Carrier) (x : Fin n → B.Carrier),
    (∀ i : Fin m, linComb n (r i) x = f.toFun (a i)) →
    ∃ y : Fin n → A.Carrier, ∀ i : Fin m, linComb n (r i) y = a i

/-- Classical pure-injective (algebraically compact) module. -/
def IsPureInjective {R : CommRing} (E : RMod R) : Prop :=
  ∀ (A B : RMod R) (f : RHom A B), IsPureMono f →
    ∀ (h : RHom A E), ∃ g : RHom B E, g.comp f = h

/-- Fixed-s pure-injective module: for every pure monomorphism f : A -> B and h : A -> E,
    s · h extends along f to B -> E. -/
def IsFixedSPureInjective {R : CommRing} (s : R.Carrier) (E : RMod R) : Prop :=
  ∀ (A B : RMod R) (f : RHom A B), IsPureMono f →
    ∀ (h : RHom A E), ∃ g : RHom B E, g.comp f = RHom.smulHom s h

/-- Uniform S-pure-injective module (pure-extension formulation). -/
def IsUSPureInjective {R : CommRing} (S : MultSet R) (E : RMod R) : Prop :=
  ∃ s : R.Carrier, S.mem s ∧ IsFixedSPureInjective s E

/-- Uniform S-pure-injective module (Pext^1 annihilation formulation:
    a single s in S splits the pushout of every pure embedding E -> B along s · id_E). -/
def IsUSPureInjectivePext {R : CommRing} (S : MultSet R) (E : RMod R) : Prop :=
  ∃ s : R.Carrier, S.mem s ∧
    ∀ (B : RMod R) (f : RHom E B), IsPureMono f →
      ∃ r : RHom B E, r.comp f = RHom.smulHom s (RHom.id E)

/-- Factorization through a pure-injective pure extension (Pandey & Pandey Problem 11.5 Approach). -/
def FactorsThroughPureInj {R : CommRing} (S : MultSet R) (E PE : RMod R) (u : RHom E PE) : Prop :=
  ∃ s : R.Carrier, S.mem s ∧ ∃ r : RHom PE E, r.comp u = RHom.smulHom s (RHom.id E)

/-- Uniform S-torsion module: s · E = 0 for some s in S. -/
def IsUSTorsion {R : CommRing} (S : MultSet R) (E : RMod R) : Prop :=
  ∃ s : R.Carrier, S.mem s ∧ ∀ x : E.Carrier, E.smul s x = E.zero

/-- Theorem 1 (Three-Way Equivalence for u-S-Pure-Injective Modules):
    Given any pure embedding u : E -> PE into a pure-injective module PE
    (for instance the pure-injective hull of E), the pure-extension definition,
    the Pext^1 definition, and factorization of s · id_E through u are all equivalent. -/
theorem usPureInjective_iff_pext_and_factors {R : CommRing} (S : MultSet R)
    (E PE : RMod R) (u : RHom E PE) (hu : IsPureMono u) (hPE : IsPureInjective PE) :
    (IsUSPureInjective S E ↔ IsUSPureInjectivePext S E) ∧
    (IsUSPureInjectivePext S E ↔ FactorsThroughPureInj S E PE u) := by
  have h12 : IsUSPureInjective S E → IsUSPureInjectivePext S E := by
    rintro ⟨s, hs, hExt⟩
    exact ⟨s, hs, fun B f hf => hExt E B f hf (RHom.id E)⟩
  have h23 : IsUSPureInjectivePext S E → FactorsThroughPureInj S E PE u := by
    rintro ⟨s, hs, hPext⟩
    exact ⟨s, hs, hPext PE u hu⟩
  have h31 : FactorsThroughPureInj S E PE u → IsUSPureInjective S E := by
    rintro ⟨s, hs, r, hr⟩
    refine ⟨s, hs, fun A B f hf h => ?_⟩
    obtain ⟨k, hk⟩ := hPE A B f hf (u.comp h)
    refine ⟨r.comp k, ?_⟩
    rw [RHom.comp_assoc, hk, ← RHom.comp_assoc, hr, RHom.smulHom_comp, RHom.id_comp]
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-- Every pure-injective module is u-S-pure-injective (with s = 1). -/
theorem isPureInjective_imp_usPureInjective {R : CommRing} (S : MultSet R)
    (E : RMod R) (hE : IsPureInjective E) : IsUSPureInjective S E := by
  refine ⟨R.one, S.one_mem, fun A B f hf h => ?_⟩
  obtain ⟨g, hg⟩ := hE A B f hf h
  exact ⟨g, by rw [RHom.one_smulHom, hg]⟩

/-- Every u-S-torsion module is u-S-pure-injective (the zero map extends s · h). -/
theorem isUSTorsion_imp_usPureInjective {R : CommRing} (S : MultSet R)
    (E : RMod R) (hT : IsUSTorsion S E) : IsUSPureInjective S E := by
  obtain ⟨s, hs, hAnn⟩ := hT
  refine ⟨s, hs, fun A B f _ h => ⟨RHom.zeroHom B E, ?_⟩⟩
  apply RHom.ext
  intro x
  simp [RHom.comp, RHom.zeroHom, RHom.smulHom, hAnn]

/-- Direct summands of fixed-s pure-injective modules are fixed-s pure-injective. -/
theorem fixedSPureInjective_of_directSummand {R : CommRing} {s : R.Carrier}
    {D E : RMod R} (hSum : IsDirectSummand D E) (hE : IsFixedSPureInjective s E) :
    IsFixedSPureInjective s D := by
  obtain ⟨ι, π, hπι⟩ := hSum
  intro A B f hf h
  obtain ⟨g, hg⟩ := hE A B f hf (ι.comp h)
  refine ⟨π.comp g, ?_⟩
  rw [RHom.comp_assoc, hg, RHom.comp_smulHom, ← RHom.comp_assoc, hπι, RHom.id_comp]

/-- Direct summands of u-S-pure-injective modules are u-S-pure-injective. -/
theorem usPureInjective_of_directSummand {R : CommRing} {S : MultSet R}
    {D E : RMod R} (hSum : IsDirectSummand D E) (hE : IsUSPureInjective S E) :
    IsUSPureInjective S D := by
  obtain ⟨s, hs, hFix⟩ := hE
  exact ⟨s, hs, fixedSPureInjective_of_directSummand hSum hFix⟩

/-- Finite direct sums of u-S-pure-injective modules are u-S-pure-injective. -/
theorem usPureInjective_directSum2 {R : CommRing} {S : MultSet R}
    {E1 E2 : RMod R} (h1 : IsUSPureInjective S E1) (h2 : IsUSPureInjective S E2) :
    IsUSPureInjective S (DirectSum2 E1 E2) := by
  obtain ⟨s1, hs1, hFix1⟩ := h1
  obtain ⟨s2, hs2, hFix2⟩ := h2
  refine ⟨R.mul s1 s2, S.mul_mem s1 s2 hs1 hs2, fun A B f hf h => ?_⟩
  obtain ⟨g1, hg1⟩ := hFix1 A B f hf ((DirectSum2.fst E1 E2).comp h)
  obtain ⟨g2, hg2⟩ := hFix2 A B f hf ((DirectSum2.snd E1 E2).comp h)
  refine ⟨DirectSum2.pair (RHom.smulHom s2 g1) (RHom.smulHom s1 g2), ?_⟩
  apply RHom.ext
  intro x
  have e1 := congrArg (fun φ => E1.smul s2 (φ.toFun x)) hg1
  have e2 := congrArg (fun φ => E2.smul s1 (φ.toFun x)) hg2
  apply Prod.ext
  · change E1.smul s2 (g1.toFun (f.toFun x)) = E1.smul (R.mul s1 s2) (h.toFun x).1
    rw [E1.mul_smul, ← E1.mul_smul, R.mul_comm s1 s2, E1.mul_smul]
    exact e1
  · change E2.smul s1 (g2.toFun (f.toFun x)) = E2.smul (R.mul s1 s2) (h.toFun x).2
    rw [E2.mul_smul]
    exact e2

/-- Positive counterpart: for a FIXED s in R, s-pure-injective modules are closed
    under arbitrary direct products. -/
theorem fixedSPureInjective_directProd {R : CommRing} {I : Type} (s : R.Carrier)
    (F : I → RMod R) (hF : ∀ i, IsFixedSPureInjective s (F i)) :
    IsFixedSPureInjective s (DirectProd F) := by
  intro A B f hf h
  have hEach : ∀ i, ∃ g : RHom B (F i), g.comp f = RHom.smulHom s ((DirectProd.proj F i).comp h) :=
    fun i => hF i A B f hf ((DirectProd.proj F i).comp h)
  let gFam : ∀ i, RHom B (F i) := fun i => Classical.choose (hEach i)
  refine ⟨DirectProd.tuple gFam, ?_⟩
  apply RHom.ext
  intro x
  funext i
  exact congrArg (fun φ => φ.toFun x) (Classical.choose_spec (hEach i))

/-- If S has a weakly absorbing element s0 (every s in S divides s0 in R),
    then u-S-pure-injective modules ARE closed under arbitrary direct products. -/
theorem usPureInjective_directProd_of_weaklyAbsorbing {R : CommRing} (S : MultSet R)
    (s0 : R.Carrier) (hs0 : S.mem s0) (hAbs : ∀ s, S.mem s → ∃ r : R.Carrier, s0 = R.mul r s)
    {I : Type} (F : I → RMod R) (hF : ∀ i, IsUSPureInjective S (F i)) :
    IsUSPureInjective S (DirectProd F) := by
  refine ⟨s0, hs0, fixedSPureInjective_directProd s0 F fun i => ?_⟩
  obtain ⟨s, hs, hFix⟩ := hF i
  obtain ⟨r, hr⟩ := hAbs s hs
  intro A B f hf h
  obtain ⟨g, hg⟩ := hFix A B f hf h
  refine ⟨RHom.smulHom r g, ?_⟩
  rw [RHom.smulHom_comp, hg, ← RHom.mul_smulHom, ← hr]

/-! ## Section 3: Preenvelopes, Envelopes, and the Product-Closure Obstruction -/

/-- A C-preenvelope of M is a morphism φ : M -> U with U in C such that every morphism
    from M into an object of C factors through φ. -/
def IsPreenvelope {R : CommRing} (C : RMod R → Prop) (M U : RMod R) (φ : RHom M U) : Prop :=
  C U ∧ ∀ (E : RMod R), C E → ∀ (f : RHom M E), ∃ g : RHom U E, g.comp φ = f

/-- A C-envelope of M is a minimal C-preenvelope. -/
def IsEnvelope {R : CommRing} (C : RMod R → Prop) (M U : RMod R) (φ : RHom M U) : Prop :=
  IsPreenvelope C M U φ ∧
    ∀ (h : RHom U U), h.comp φ = φ →
      ∃ hInv : RHom U U, hInv.comp h = RHom.id U ∧ h.comp hInv = RHom.id U

def IsPreenveloping {R : CommRing} (C : RMod R → Prop) : Prop :=
  ∀ M : RMod R, ∃ (U : RMod R) (φ : RHom M U), IsPreenvelope C M U φ

def IsEnveloping {R : CommRing} (C : RMod R → Prop) : Prop :=
  ∀ M : RMod R, ∃ (U : RMod R) (φ : RHom M U), IsEnvelope C M U φ

theorem enveloping_imp_preenveloping {R : CommRing} {C : RMod R → Prop}
    (h : IsEnveloping C) : IsPreenveloping C := by
  intro M
  obtain ⟨U, φ, hEnv⟩ := h M
  exact ⟨U, φ, hEnv.1⟩

/-- Theorem 3 (General Preenvelope Obstruction):
    Any class C of R-modules closed under direct summands that is preenveloping
    must be closed under arbitrary direct products. -/
theorem preenveloping_imp_closed_under_prod {R : CommRing} {C : RMod R → Prop}
    (hSummand : ∀ A B, IsDirectSummand A B → C B → C A)
    (hPre : IsPreenveloping C)
    {I : Type} (F : I → RMod R) (hF : ∀ i, C (F i)) :
    C (DirectProd F) := by
  obtain ⟨U, φ, hCU, hFact⟩ := hPre (DirectProd F)
  have hEach : ∀ i, ∃ g : RHom U (F i), g.comp φ = DirectProd.proj F i :=
    fun i => hFact (F i) (hF i) (DirectProd.proj F i)
  let gFam : ∀ i, RHom U (F i) := fun i => Classical.choose (hEach i)
  have hRetr : (DirectProd.tuple gFam).comp φ = RHom.id (DirectProd F) := by
    apply RHom.ext
    intro x
    funext i
    exact congrArg (fun ψ => ψ.toFun x) (Classical.choose_spec (hEach i))
  exact hSummand (DirectProd F) U ⟨φ, DirectProd.tuple gFam, hRetr⟩ hCU

/-! ## Section 4: The Polynomial Ring Z[x] and Multiplicative Subset S = {x^n} -/

/-- Sum ∑_{j=0}^{n-1} f j in Int. -/
def intSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => intSum n f + f n

theorem intSum_congr (n : Nat) {f g : Nat → Int} (h : ∀ j, j < n → f j = g j) :
    intSum n f = intSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem intSum_zero (n : Nat) : intSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [intSum, ih]

theorem intSum_add (n : Nat) (f g : Nat → Int) :
    intSum n (fun j => f j + g j) = intSum n f + intSum n g := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih]
    omega

theorem intSum_neg (n : Nat) (f : Nat → Int) :
    intSum n (fun j => -(f j)) = -(intSum n f) := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih]
    omega

theorem intSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    intSum n (fun j => c * f j) = c * intSum n f := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih, Int.mul_add]

theorem intSum_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    intSum n (fun j => f j * c) = intSum n f * c := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih, Int.add_mul]

theorem intSum_ite_eq (n k : Nat) (v : Int) :
    intSum n (fun j => if j = k then v else 0) = if k < n then v else 0 := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih]
    by_cases hkn : k < n
    · have hne : n ≠ k := by omega
      have hlt : k < n + 1 := Nat.lt_succ_of_lt hkn
      simp [hkn, hne, hlt]
    · by_cases heq : n = k
      · subst heq
        have hlt : n < n + 1 := Nat.lt_succ_self n
        simp [hkn, hlt]
      · have hnot : ¬ (k < n + 1) := by omega
        simp [hkn, heq, hnot]

/-- Reindexing a finite sum in reverse: ∑_{j=0}^{k} f j = ∑_{j=0}^{k} f (k - j). -/
theorem intSum_reverse (k : Nat) (f : Nat → Int) :
    intSum (k + 1) (fun j => f (k - j)) = intSum (k + 1) f := by
  have hsplit : ∀ (m : Nat) (g : Nat → Int),
      intSum (m + 1) g = g 0 + intSum m (fun j => g (j + 1)) := by
    intro m g
    induction m with
    | zero => simp [intSum]
    | succ m ihm =>
      change intSum (m + 1) g + g (m + 1) = g 0 + (intSum m (fun j => g (j + 1)) + g (m + 1))
      rw [ihm]
      omega
  induction k generalizing f with
  | zero => simp [intSum]
  | succ k ih =>
    rw [hsplit (k + 1) (fun j => f (k + 1 - j))]
    have hsub : ∀ j, j < k + 1 → k + 1 - (j + 1) = k - j := fun j _ => by omega
    rw [intSum_congr (k + 1) (fun j hj => by rw [hsub j hj])]
    rw [ih f]
    simp only [Nat.sub_zero, intSum]
    omega

/-- Double sum swap for Cauchy convolution associativity:
    ∑_{j=0}^{k} (∑_{i=0}^{j} a i * b (j - i)) * c (k - j)
    = ∑_{i=0}^{k} a i * (∑_{l=0}^{k - i} b l * c (k - i - l)). -/
theorem cauchy_assoc (a b c : Nat → Int) (k : Nat) :
    intSum (k + 1) (fun j => intSum (j + 1) (fun i => a i * b (j - i)) * c (k - j)) =
    intSum (k + 1) (fun i => a i * intSum (k - i + 1) (fun l => b l * c (k - i - l))) := by
  induction k generalizing c with
  | zero =>
    simp [intSum, Int.mul_assoc]
  | succ k ih =>
    have hRHS_step :
        intSum (k + 2) (fun i => a i * intSum (k + 1 - i + 1) (fun l => b l * c (k + 1 - i - l))) =
        intSum (k + 1) (fun i => a i * intSum (k - i + 1) (fun l => b l * c (k + 1 - i - l))) +
        intSum (k + 2) (fun i => a i * b (k + 1 - i) * c 0) := by
      have h1 :
          intSum (k + 2) (fun i => a i * intSum (k + 1 - i + 1) (fun l => b l * c (k + 1 - i - l))) =
          intSum (k + 1) (fun i => a i * intSum (k + 1 - i + 1) (fun l => b l * c (k + 1 - i - l))) +
          a (k + 1) * intSum (k + 1 - (k + 1) + 1) (fun l => b l * c (k + 1 - (k + 1) - l)) := rfl
      rw [h1]
      have h2 :
          intSum (k + 1) (fun i => a i * intSum (k + 1 - i + 1) (fun l => b l * c (k + 1 - i - l))) =
          intSum (k + 1) (fun i => a i * intSum (k - i + 1) (fun l => b l * c (k + 1 - i - l)) +
                                   a i * (b (k + 1 - i) * c 0)) := by
        apply intSum_congr
        intro i hi
        have hsub1 : k + 1 - i = (k - i) + 1 := by omega
        rw [hsub1]
        simp only [intSum, Int.mul_add, Nat.sub_self]
      rw [h2, intSum_add]
      have hlast : a (k + 1) * intSum (k + 1 - (k + 1) + 1) (fun l => b l * c (k + 1 - (k + 1) - l)) =
                   a (k + 1) * b (k + 1 - (k + 1)) * c 0 := by
        simp [intSum, Int.mul_assoc]
      rw [hlast]
      have hsum_last :
          intSum (k + 2) (fun i => a i * b (k + 1 - i) * c 0) =
          intSum (k + 1) (fun i => a i * b (k + 1 - i) * c 0) +
          a (k + 1) * b (k + 1 - (k + 1)) * c 0 := rfl
      rw [hsum_last]
      have hmul : intSum (k + 1) (fun i => a i * (b (k + 1 - i) * c 0)) =
                  intSum (k + 1) (fun i => a i * b (k + 1 - i) * c 0) :=
        intSum_congr (k + 1) (fun _ _ => (Int.mul_assoc _ _ _).symm)
      rw [hmul]
      omega
    rw [hRHS_step]
    have hLHS_step :
        intSum (k + 2) (fun j => intSum (j + 1) (fun i => a i * b (j - i)) * c (k + 1 - j)) =
        intSum (k + 1) (fun j => intSum (j + 1) (fun i => a i * b (j - i)) * c (k - j + 1)) +
        intSum (k + 2) (fun i => a i * b (k + 1 - i)) * c 0 := by
      have h0 :
          intSum (k + 2) (fun j => intSum (j + 1) (fun i => a i * b (j - i)) * c (k + 1 - j)) =
          intSum (k + 1) (fun j => intSum (j + 1) (fun i => a i * b (j - i)) * c (k + 1 - j)) +
          intSum (k + 2) (fun i => a i * b (k + 1 - i)) * c (k + 1 - (k + 1)) := rfl
      rw [h0, Nat.sub_self]
      congr 1
      apply intSum_congr
      intro j hj
      have hsub : k + 1 - j = k - j + 1 := by omega
      rw [hsub]
    rw [hLHS_step]
    have hih := ih (fun t => c (t + 1))
    have hih' :
        intSum (k + 1) (fun j => intSum (j + 1) (fun i => a i * b (j - i)) * c (k - j + 1)) =
        intSum (k + 1) (fun i => a i * intSum (k - i + 1) (fun l => b l * c (k + 1 - i - l))) := by
      rw [hih]
      apply intSum_congr
      intro i hi
      congr 1
      apply intSum_congr
      intro l hl
      have hsub : k - i - l + 1 = k + 1 - i - l := by omega
      rw [hsub]
    rw [hih', ← intSum_mul_right]

/-- Polynomials over Z: finitely supported coefficient functions Nat -> Int. -/
abbrev ZPoly : Type := { f : Nat → Int // ∃ N : Nat, ∀ k, N ≤ k → f k = 0 }

theorem ZPoly.ext {p q : ZPoly} (h : ∀ k, p.val k = q.val k) : p = q :=
  Subtype.ext (funext h)

def ZPoly.zero : ZPoly := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

def ZPoly.const (c : Int) : ZPoly :=
  ⟨fun k => if k = 0 then c else 0, ⟨1, fun k hk => by
    dsimp only
    have : k ≠ 0 := by omega
    simp [this]⟩⟩

def ZPoly.one : ZPoly := ZPoly.const 1

def ZPoly.add (p q : ZPoly) : ZPoly :=
  ⟨fun k => p.val k + q.val k, by
    obtain ⟨Np, hp⟩ := p.property
    obtain ⟨Nq, hq⟩ := q.property
    refine ⟨max Np Nq, fun k hk => ?_⟩
    dsimp only
    rw [hp k (Nat.le_trans (Nat.le_max_left _ _) hk),
        hq k (Nat.le_trans (Nat.le_max_right _ _) hk)]
    rfl⟩

def ZPoly.neg (p : ZPoly) : ZPoly :=
  ⟨fun k => -(p.val k), by
    obtain ⟨Np, hp⟩ := p.property
    refine ⟨Np, fun k hk => ?_⟩
    dsimp only
    rw [hp k hk]; rfl⟩

def ZPoly.mul (p q : ZPoly) : ZPoly :=
  ⟨fun k => intSum (k + 1) (fun j => p.val j * q.val (k - j)), by
    obtain ⟨Np, hp⟩ := p.property
    obtain ⟨Nq, hq⟩ := q.property
    refine ⟨Np + Nq, fun k hk => ?_⟩
    dsimp only
    refine Eq.trans (intSum_congr (k + 1) fun j hj => ?_) (intSum_zero (k + 1))
    by_cases hjp : Np ≤ j
    · rw [hp j hjp, Int.zero_mul]
    · have hjq : Nq ≤ k - j := by omega
      rw [hq (k - j) hjq, Int.mul_zero]⟩

def ZPolyRing : CommRing where
  Carrier := ZPoly
  zero := ZPoly.zero
  one := ZPoly.one
  add := ZPoly.add
  neg := ZPoly.neg
  mul := ZPoly.mul
  add_assoc a b c := ZPoly.ext (fun k => Int.add_assoc (a.val k) (b.val k) (c.val k))
  add_comm a b := ZPoly.ext (fun k => Int.add_comm (a.val k) (b.val k))
  zero_add a := ZPoly.ext (fun k => Int.zero_add (a.val k))
  add_left_neg a := ZPoly.ext (fun k => Int.add_left_neg (a.val k))
  mul_assoc a b c := ZPoly.ext (fun k => cauchy_assoc a.val b.val c.val k)
  mul_comm a b := ZPoly.ext fun k => by
    change intSum (k + 1) (fun j => a.val j * b.val (k - j)) =
           intSum (k + 1) (fun j => b.val j * a.val (k - j))
    rw [← intSum_reverse k (fun j => a.val j * b.val (k - j))]
    apply intSum_congr
    intro j hj
    have hsub : k - (k - j) = j := by omega
    rw [hsub, Int.mul_comm]
  one_mul a := ZPoly.ext fun k => by
    change intSum (k + 1) (fun j => (if j = 0 then (1 : Int) else 0) * a.val (k - j)) = a.val k
    have hcongr :
        intSum (k + 1) (fun j => (if j = 0 then (1 : Int) else 0) * a.val (k - j)) =
        intSum (k + 1) (fun j => if j = 0 then a.val k else 0) := by
      apply intSum_congr
      intro j _
      by_cases h : j = 0
      · subst h; simp
      · simp [h]
    rw [hcongr, intSum_ite_eq]
    simp
  left_distrib a b c := ZPoly.ext fun k => by
    change intSum (k + 1) (fun j => a.val j * (b.val (k - j) + c.val (k - j))) =
           intSum (k + 1) (fun j => a.val j * b.val (k - j)) +
           intSum (k + 1) (fun j => a.val j * c.val (k - j))
    rw [← intSum_add]
    apply intSum_congr
    intro j _
    exact Int.mul_add _ _ _

/-- The monomial x^n in Z[x]. -/
def xPow (n : Nat) : ZPoly :=
  ⟨fun k => if k = n then 1 else 0, ⟨n + 1, fun k hk => by
    have : k ≠ n := by omega
    simp [this]⟩⟩

theorem xPow_zero : xPow 0 = ZPolyRing.one :=
  ZPoly.ext (fun _ => rfl)

theorem xPow_mul (a b : Nat) : ZPolyRing.mul (xPow a) (xPow b) = xPow (a + b) := by
  apply ZPoly.ext
  intro k
  change intSum (k + 1) (fun j => (if j = a then (1 : Int) else 0) *
                                  (if k - j = b then (1 : Int) else 0)) =
         if k = a + b then 1 else 0
  have hcongr :
      intSum (k + 1) (fun j => (if j = a then (1 : Int) else 0) *
                                (if k - j = b then (1 : Int) else 0)) =
      intSum (k + 1) (fun j => if j = a then (if k = a + b then (1 : Int) else 0) else 0) := by
    apply intSum_congr
    intro j hj
    by_cases hja : j = a
    · subst hja
      have hiff : (k - j = b) ↔ (k = j + b) := by omega
      by_cases hk : k = j + b
      · simp [hk]
      · have hkb : k - j ≠ b := fun h => hk (hiff.mp h)
        simp [hk, hkb]
    · simp [hja]
  rw [hcongr, intSum_ite_eq]
  by_cases hk : k = a + b
  · subst hk
    have hlt : a < a + b + 1 := by omega
    simp [hlt]
  · simp [hk]

/-- The multiplicative subset S = {x^n : n in Nat} of Z[x]. -/
def xPowMultSet : MultSet ZPolyRing where
  mem p := ∃ n : Nat, p = xPow n
  one_mem := ⟨0, xPow_zero.symm⟩
  mul_mem a b ha hb := by
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨n, rfl⟩ := hb
    exact ⟨m + n, xPow_mul m n⟩

/-! ## Section 5: Truncated Modules Z[x]/(x^n), Countable Direct Sum, and Pure Inclusion -/

/-- The quotient module Z[x]/(x^n), represented by its n coefficients Fin n -> Int. -/
def TruncMod (n : Nat) : RMod ZPolyRing where
  Carrier := Fin n → Int
  zero := fun _ => 0
  add a b := fun k => a k + b k
  neg a := fun k => -(a k)
  smul p a := fun k => intSum (k.val + 1) (fun j => p.val j * (if h : k.val - j < n then a ⟨k.val - j, h⟩ else 0))
  add_assoc _ _ _ := funext (fun _ => Int.add_assoc _ _ _)
  add_comm _ _ := funext (fun _ => Int.add_comm _ _)
  zero_add _ := funext (fun _ => Int.zero_add _)
  add_left_neg _ := funext (fun _ => Int.add_left_neg _)
  smul_add p a b := funext fun k => by
    rw [← intSum_add]
    apply intSum_congr
    intro j _
    have hlt : k.val - j < n := by omega
    simp [hlt, Int.mul_add]
  add_smul p q a := funext fun k => by
    rw [← intSum_add]
    apply intSum_congr
    intro j _
    have hlt : k.val - j < n := by omega
    simp [hlt, ZPolyRing, ZPoly.add, Int.add_mul]
  mul_smul p q a := funext fun k => by
    let aExt : Nat → Int := fun t => if h : t < n then a ⟨t, h⟩ else 0
    have hL :
        intSum (k.val + 1) (fun j => (ZPolyRing.mul p q).val j * aExt (k.val - j)) =
        intSum (k.val + 1) (fun j => intSum (j + 1) (fun i => p.val i * q.val (j - i)) * aExt (k.val - j)) := rfl
    have hR :
        intSum (k.val + 1) (fun i => p.val i *
          (if h : k.val - i < n then
            intSum (k.val - i + 1) (fun l => q.val l * aExt (k.val - i - l))
          else 0)) =
        intSum (k.val + 1) (fun i => p.val i * intSum (k.val - i + 1) (fun l => q.val l * aExt (k.val - i - l))) := by
      apply intSum_congr
      intro i _
      have hlt : k.val - i < n := by omega
      simp [hlt]
    change intSum (k.val + 1) (fun j => (ZPolyRing.mul p q).val j * aExt (k.val - j)) =
           intSum (k.val + 1) (fun i => p.val i *
             (if h : k.val - i < n then
               intSum (k.val - i + 1) (fun l => q.val l * aExt (k.val - i - l))
             else 0))
    rw [hL, hR]
    exact cauchy_assoc p.val q.val aExt k.val
  one_smul a := funext fun k => by
    have hcongr :
        intSum (k.val + 1) (fun j => (if j = 0 then (1 : Int) else 0) *
          (if h : k.val - j < n then a ⟨k.val - j, h⟩ else 0)) =
        intSum (k.val + 1) (fun j => if j = 0 then a k else 0) := by
      apply intSum_congr
      intro j _
      by_cases h : j = 0
      · subst h; simp
      · simp [h]
    change intSum (k.val + 1) (fun j => (if j = 0 then (1 : Int) else 0) *
            (if h : k.val - j < n then a ⟨k.val - j, h⟩ else 0)) = a k
    rw [hcongr, intSum_ite_eq]
    simp

/-- x^n annihilates TruncMod n = Z[x]/(x^n). -/
theorem xPow_annihilates_truncMod (n : Nat) (a : (TruncMod n).Carrier) :
    (TruncMod n).smul (xPow n) a = (TruncMod n).zero := by
  funext k
  change intSum (k.val + 1) (fun j => (if j = n then (1 : Int) else 0) *
          (if h : k.val - j < n then a ⟨k.val - j, h⟩ else 0)) = 0
  refine Eq.trans (intSum_congr (k.val + 1) fun j hj => ?_) (intSum_zero (k.val + 1))
  have hne : j ≠ n := by have := k.isLt; omega
  simp [hne]

/-- On TruncMod (m + 1) = Z[x]/(x^(m+1)), the degree-m coefficient of x^m · a is a(0). -/
theorem xPow_smul_truncMod_top (m : Nat) (a : (TruncMod (m + 1)).Carrier) :
    ((TruncMod (m + 1)).smul (xPow m) a) ⟨m, Nat.lt_succ_self m⟩ = a ⟨0, Nat.zero_lt_succ m⟩ := by
  change intSum (m + 1) (fun j => (if j = m then (1 : Int) else 0) *
          (if h : m - j < m + 1 then a ⟨m - j, h⟩ else 0)) = a ⟨0, Nat.zero_lt_succ m⟩
  have hcongr :
      intSum (m + 1) (fun j => (if j = m then (1 : Int) else 0) *
        (if h : m - j < m + 1 then a ⟨m - j, h⟩ else 0)) =
      intSum (m + 1) (fun j => if j = m then a ⟨0, Nat.zero_lt_succ m⟩ else 0) := by
    apply intSum_congr
    intro j _
    by_cases h : j = m
    · subst j; simp
    · simp [h]
  rw [hcongr, intSum_ite_eq]
  simp

/-- Action of a constant polynomial ZPoly.const c on TruncMod n is pointwise multiplication by c. -/
theorem const_smul_truncMod (n : Nat) (c : Int) (a : (TruncMod n).Carrier) (k : Fin n) :
    ((TruncMod n).smul (ZPoly.const c) a) k = c * a k := by
  change intSum (k.val + 1) (fun j => (if j = 0 then c else 0) *
          (if h : k.val - j < n then a ⟨k.val - j, h⟩ else 0)) = c * a k
  have hcongr :
      intSum (k.val + 1) (fun j => (if j = 0 then c else 0) *
        (if h : k.val - j < n then a ⟨k.val - j, h⟩ else 0)) =
      intSum (k.val + 1) (fun j => if j = 0 then c * a k else 0) := by
    apply intSum_congr
    intro j _
    by_cases h : j = 0
    · subst h; simp
    · simp [h]
  rw [hcongr, intSum_ite_eq]
  simp

/-- Countable direct sum M^(Nat): finitely supported functions Nat -> M. -/
def CountableSum {R : CommRing} (M : RMod R) : RMod R where
  Carrier := { f : Nat → M.Carrier // ∃ K : Nat, ∀ j, K ≤ j → f j = M.zero }
  zero := ⟨fun _ => M.zero, ⟨0, fun _ _ => rfl⟩⟩
  add a b := ⟨fun j => M.add (a.val j) (b.val j), by
    obtain ⟨Ka, ha⟩ := a.property
    obtain ⟨Kb, hb⟩ := b.property
    refine ⟨max Ka Kb, fun j hj => ?_⟩
    dsimp only
    rw [ha j (Nat.le_trans (Nat.le_max_left _ _) hj),
        hb j (Nat.le_trans (Nat.le_max_right _ _) hj), M.zero_add]⟩
  neg a := ⟨fun j => M.neg (a.val j), by
    obtain ⟨Ka, ha⟩ := a.property
    refine ⟨Ka, fun j hj => ?_⟩
    dsimp only
    rw [ha j hj]
    apply M.add_left_cancel (x := M.zero)
    rw [M.add_zero, M.add_comm, M.add_left_neg]⟩
  smul r a := ⟨fun j => M.smul r (a.val j), by
    obtain ⟨Ka, ha⟩ := a.property
    refine ⟨Ka, fun j hj => ?_⟩
    dsimp only
    rw [ha j hj, M.smul_zero]⟩
  add_assoc _ _ _ := Subtype.ext (funext fun _ => M.add_assoc _ _ _)
  add_comm _ _ := Subtype.ext (funext fun _ => M.add_comm _ _)
  zero_add _ := Subtype.ext (funext fun _ => M.zero_add _)
  add_left_neg _ := Subtype.ext (funext fun _ => M.add_left_neg _)
  smul_add _ _ _ := Subtype.ext (funext fun _ => M.smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (funext fun _ => M.add_smul _ _ _)
  mul_smul _ _ _ := Subtype.ext (funext fun _ => M.mul_smul _ _ _)
  one_smul _ := Subtype.ext (funext fun _ => M.one_smul _)

/-- Countable direct product M^Nat. -/
def CountableProd {R : CommRing} (M : RMod R) : RMod R :=
  DirectProd (fun _ : Nat => M)

/-- Canonical inclusion M^(Nat) -> M^Nat. -/
def sumToProd {R : CommRing} (M : RMod R) : RHom (CountableSum M) (CountableProd M) where
  toFun a := a.val
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- Evaluation of linComb at a single coordinate k in CountableProd M. -/
theorem linComb_prod_eval {R : CommRing} (M : RMod R) (n : Nat)
    (r : Fin n → R.Carrier) (x : Fin n → (CountableProd M).Carrier) (k : Nat) :
    linComb (M := CountableProd M) n r x k = linComb (M := M) n r (fun j => x j k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [linComb]
    change M.add (M.smul (r ⟨0, Nat.zero_lt_succ n⟩) (x ⟨0, Nat.zero_lt_succ n⟩ k))
                 (linComb (M := CountableProd M) n (fun j => r j.succ) (fun j => x j.succ) k) =
           M.add (M.smul (r ⟨0, Nat.zero_lt_succ n⟩) (x ⟨0, Nat.zero_lt_succ n⟩ k))
                 (linComb (M := M) n (fun j => r j.succ) (fun j => x j.succ k))
    rw [ih]

/-- Evaluation of linComb at a single coordinate k in CountableSum M. -/
theorem linComb_sum_eval {R : CommRing} (M : RMod R) (n : Nat)
    (r : Fin n → R.Carrier) (y : Fin n → (CountableSum M).Carrier) (k : Nat) :
    (linComb (M := CountableSum M) n r y).val k = linComb (M := M) n r (fun j => (y j).val k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [linComb]
    change M.add (M.smul (r ⟨0, Nat.zero_lt_succ n⟩) ((y ⟨0, Nat.zero_lt_succ n⟩).val k))
                 ((linComb (M := CountableSum M) n (fun j => r j.succ) (fun j => y j.succ)).val k) =
           M.add (M.smul (r ⟨0, Nat.zero_lt_succ n⟩) ((y ⟨0, Nat.zero_lt_succ n⟩).val k))
                 (linComb (M := M) n (fun j => r j.succ) (fun j => (y j.succ).val k))
    rw [ih]

theorem linComb_zero_vec {R : CommRing} (M : RMod R) (n : Nat) (r : Fin n → R.Carrier) :
    linComb (M := M) n r (fun _ => M.zero) = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [linComb, M.smul_zero, M.zero_add]
    exact ih _

/-- Common support bound for a finite family of elements in CountableSum M. -/
theorem common_support_bound {R : CommRing} (M : RMod R) :
    ∀ (m : Nat) (a : Fin m → (CountableSum M).Carrier),
      ∃ K : Nat, ∀ (i : Fin m) (k : Nat), K ≤ k → (a i).val k = M.zero
  | 0, _ => ⟨0, fun i => Fin.elim0 i⟩
  | m + 1, a => by
    obtain ⟨K0, hK0⟩ := (a ⟨0, Nat.zero_lt_succ m⟩).property
    obtain ⟨K1, hK1⟩ := common_support_bound M m (fun i => a i.succ)
    refine ⟨max K0 K1, fun i k hk => ?_⟩
    cases i using Fin.cases with
    | zero => exact hK0 k (Nat.le_trans (Nat.le_max_left _ _) hk)
    | succ i' => exact hK1 i' k (Nat.le_trans (Nat.le_max_right _ _) hk)

/-- Theorem 4: For every R-module M, the canonical inclusion M^(Nat) -> M^Nat is Cohn-pure. -/
theorem sumToProd_isPureMono {R : CommRing} (M : RMod R) : IsPureMono (sumToProd M) := by
  refine ⟨fun x y h => Subtype.ext h, ?_⟩
  intro m n r a x hx
  obtain ⟨K, hK⟩ := common_support_bound M m a
  let y : Fin n → (CountableSum M).Carrier := fun j =>
    ⟨fun k => if k < K then x j k else M.zero,
     ⟨K, fun k hk => by
       have hnot : ¬ (k < K) := by omega
       simp [hnot]⟩⟩
  refine ⟨y, fun i => ?_⟩
  apply Subtype.ext
  funext k
  rw [linComb_sum_eval]
  by_cases hk : k < K
  · have hEq : (fun j => (y j).val k) = (fun j => x j k) := by
      funext j; simp [y, hk]
    rw [hEq, ← linComb_prod_eval]
    exact congrFun (hx i) k
  · have hge : K ≤ k := by omega
    have hEq : (fun j => (y j).val k) = (fun _ => M.zero) := by
      funext j; simp [y, hk]
    rw [hEq, linComb_zero_vec, hK i k hge]

/-! ## Section 6: The Counterexample P = Π_{n : Nat} (Z[x]/(x^(n+1)))^(Nat) -/

/-- E n = (Z[x]/(x^(n+1)))^(Nat). -/
abbrev E (n : Nat) : RMod ZPolyRing := CountableSum (TruncMod (n + 1))

/-- Every E n is u-S-torsion (annihilated by x^(n+1)). -/
theorem E_isUSTorsion (n : Nat) : IsUSTorsion xPowMultSet (E n) := by
  refine ⟨xPow (n + 1), ⟨n + 1, rfl⟩, fun a => ?_⟩
  apply Subtype.ext
  funext j
  exact xPow_annihilates_truncMod (n + 1) (a.val j)

/-- Hence every E n is u-S-pure-injective. -/
theorem E_isUSPureInjective (n : Nat) : IsUSPureInjective xPowMultSet (E n) :=
  isUSTorsion_imp_usPureInjective xPowMultSet (E n) (E_isUSTorsion n)

/-- Power of 2 in Int. -/
def twoPow : Nat → Int
  | 0 => 1
  | n + 1 => 2 * twoPow n

theorem twoPow_pos (n : Nat) : 0 < twoPow n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [twoPow]; omega

theorem twoPow_add (a b : Nat) : twoPow (a + b) = twoPow a * twoPow b := by
  induction a with
  | zero => simp [twoPow]
  | succ a ih =>
    have h : (a + 1) + b = (a + b) + 1 := by omega
    rw [h]
    simp only [twoPow, ih, Int.mul_assoc]

/-- Key Obstruction Lemma: E m = (Z[x]/(x^(m+1)))^(Nat) is NOT x^m-pure-injective. -/
theorem not_fixedSPureInjective_E (m : Nat) :
    ¬ IsFixedSPureInjective (xPow m) (E m) := by
  intro hFix
  obtain ⟨g, hg⟩ := hFix (E m) (CountableProd (TruncMod (m + 1)))
                         (sumToProd (TruncMod (m + 1)))
                         (sumToProd_isPureMono (TruncMod (m + 1)))
                         (RHom.id (E m))
  -- Witness w in (Z[x]/(x^(m+1)))^Nat with w_j = 2^j · 1
  let w : (CountableProd (TruncMod (m + 1))).Carrier :=
    fun j k => if k.val = 0 then twoPow j else 0
  obtain ⟨M, hM⟩ := (g.toFun w).property
  -- Truncation v in E m: v_j = w_j for j ≤ M, and 0 for j > M
  let v : (E m).Carrier :=
    ⟨fun j => if j ≤ M then w j else (TruncMod (m + 1)).zero,
     ⟨M + 1, fun j hj => by
       have hnot : ¬ (j ≤ M) := by omega
       simp [hnot]⟩⟩
  -- Tail u in (Z[x]/(x^(m+1)))^Nat: u_j = 0 for j ≤ M, and 2^(j - (M+1)) · 1 for j ≥ M+1
  let u : (CountableProd (TruncMod (m + 1))).Carrier :=
    fun j k => if j ≤ M then 0 else if k.val = 0 then twoPow (j - (M + 1)) else 0
  -- Verify w = sumToProd v + const(2^(M+1)) · u
  let cPoly : ZPolyRing.Carrier := ZPoly.const (twoPow (M + 1))
  have hw_decomp :
      w = (CountableProd (TruncMod (m + 1))).add
            ((sumToProd (TruncMod (m + 1))).toFun v)
            ((CountableProd (TruncMod (m + 1))).smul cPoly u) := by
    funext j k
    change w j k = (if j ≤ M then w j else (TruncMod (m + 1)).zero) k +
                   ((TruncMod (m + 1)).smul (ZPoly.const (twoPow (M + 1))) (u j)) k
    rw [const_smul_truncMod]
    by_cases hj : j ≤ M
    · simp [hj, u]
    · have hj_eq : M + 1 + (j - (M + 1)) = j := by omega
      simp only [hj, ↓reduceIte, TruncMod, Int.zero_add, w, u]
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceIte, ← twoPow_add, hj_eq]
      · simp [hk]
  -- Apply g to hw_decomp
  have hgw : g.toFun w =
      (E m).add ((E m).smul (xPow m) v)
                ((E m).smul cPoly (g.toFun u)) := by
    have h1 := congrArg g.toFun hw_decomp
    rw [g.map_add, g.map_smul] at h1
    have hgv : g.toFun ((sumToProd (TruncMod (m + 1))).toFun v) = (E m).smul (xPow m) v :=
      congrArg (fun φ => φ.toFun v) hg
    rw [hgv] at h1
    exact h1
  -- Evaluate at coordinate j = M and degree k = m
  have hLHS : ((g.toFun w).val M) ⟨m, Nat.lt_succ_self m⟩ = 0 := by
    rw [hM M (Nat.le_refl M)]
    rfl
  have hEval := congrArg (fun a => (a.val M) ⟨m, Nat.lt_succ_self m⟩) hgw
  rw [hLHS] at hEval
  change (0 : Int) =
    ((TruncMod (m + 1)).smul (xPow m) (v.val M)) ⟨m, Nat.lt_succ_self m⟩ +
    ((TruncMod (m + 1)).smul (ZPoly.const (twoPow (M + 1))) ((g.toFun u).val M))
      ⟨m, Nat.lt_succ_self m⟩ at hEval
  rw [xPow_smul_truncMod_top, const_smul_truncMod] at hEval
  have hvM0 : (v.val M) ⟨0, Nat.zero_lt_succ m⟩ = twoPow M := by
    simp [v, w]
  rw [hvM0] at hEval
  -- hEval : 0 = twoPow M + twoPow (M + 1) * c = twoPow M * (1 + 2 * c)
  let c : Int := ((g.toFun u).val M) ⟨m, Nat.lt_succ_self m⟩
  have hpos : 0 < twoPow M := twoPow_pos M
  have hfact : twoPow M * (1 + 2 * c) = 0 := by
    have h2 : twoPow (M + 1) = 2 * twoPow M := rfl
    rw [h2] at hEval
    have hring : twoPow M + 2 * twoPow M * c = twoPow M * (1 + 2 * c) := by
      rw [Int.mul_add, Int.mul_one]
      have hcomm : 2 * twoPow M * c = twoPow M * (2 * c) := by
        rw [Int.mul_comm 2 (twoPow M), Int.mul_assoc]
      rw [hcomm]
    change (0 : Int) = twoPow M + 2 * twoPow M * c at hEval
    omega
  -- Since twoPow M > 0, 1 + 2 * c = 0 in Int, contradiction!
  have hodd : 1 + 2 * c ≠ 0 := by omega
  have hzero : 1 + 2 * c = 0 := by
    cases Int.mul_eq_zero.mp hfact with
    | inl h0 => omega
    | inr h0 => exact h0
  exact hodd hzero

/-- Theorem 5: The direct product P = Π_{n : Nat} E n is NOT u-S-pure-injective. -/
theorem counterexample_prod_not_usPureInjective :
    ¬ IsUSPureInjective xPowMultSet (DirectProd E) := by
  rintro ⟨s, ⟨m, rfl⟩, hFix⟩
  have hSummand : IsDirectSummand (E m) (DirectProd E) :=
    DirectProd.factor_isDirectSummand E m
  exact not_fixedSPureInjective_E m (fixedSPureInjective_of_directSummand hSummand hFix)

/-- Theorem 6: The class of u-S-pure-injective Z[x]-modules is NOT preenveloping. -/
theorem not_preenveloping_usPureInjective :
    ¬ IsPreenveloping (IsUSPureInjective xPowMultSet) := by
  intro hPre
  exact counterexample_prod_not_usPureInjective
    (preenveloping_imp_closed_under_prod
      (fun _ _ hSum hE => usPureInjective_of_directSummand hSum hE)
      hPre E E_isUSPureInjective)

/-- Theorem 7 (Main Negative Resolution of Problem 11.5, Part 1):
    u-S-pure-injective envelopes do NOT exist in general (even over the commutative
    Noetherian UFD R = Z[x] with S = {x^n : n in Nat} consisting of non-zero-divisors). -/
theorem not_enveloping_usPureInjective :
    ¬ IsEnveloping (IsUSPureInjective xPowMultSet) :=
  fun hEnv => not_preenveloping_usPureInjective (enveloping_imp_preenveloping hEnv)

/-- Theorem 8 (Definition-Robustness Theorem):
    For ANY class C of Z[x]-modules closed under direct summands that contains all
    u-S-torsion modules and is contained in the u-S-pure-injective modules
    (in particular, any stronger u-S-pure-extension definition of u-S-pure-injective),
    C is neither preenveloping nor enveloping. -/
theorem not_enveloping_any_sandwiched_class
    (C : RMod ZPolyRing → Prop)
    (hSummand : ∀ A B, IsDirectSummand A B → C B → C A)
    (hLower : ∀ M, IsUSTorsion xPowMultSet M → C M)
    (hUpper : ∀ M, C M → IsUSPureInjective xPowMultSet M) :
    ¬ IsPreenveloping C ∧ ¬ IsEnveloping C := by
  have hNotPre : ¬ IsPreenveloping C := by
    intro hPre
    have hProd : C (DirectProd E) :=
      preenveloping_imp_closed_under_prod hSummand hPre E (fun n => hLower (E n) (E_isUSTorsion n))
    exact counterexample_prod_not_usPureInjective (hUpper (DirectProd E) hProd)
  exact ⟨hNotPre, fun hEnv => hNotPre (enveloping_imp_preenveloping hEnv)⟩

end USPureInjective

#print axioms USPureInjective.usPureInjective_iff_pext_and_factors
#print axioms USPureInjective.fixedSPureInjective_directProd
#print axioms USPureInjective.usPureInjective_directProd_of_weaklyAbsorbing
#print axioms USPureInjective.preenveloping_imp_closed_under_prod
#print axioms USPureInjective.sumToProd_isPureMono
#print axioms USPureInjective.counterexample_prod_not_usPureInjective
#print axioms USPureInjective.not_preenveloping_usPureInjective
#print axioms USPureInjective.not_enveloping_usPureInjective
#print axioms USPureInjective.not_enveloping_any_sandwiched_class

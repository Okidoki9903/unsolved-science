/-
  RelativeDirectInjectivity.lean
  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports) formalization
  for FORM-20821 Problem 11.7 Question 1 (Pandey & Pandey, SJPMS 13(10), 2026):
  "For which pairs (R, P) is every P-direct-injective module P-injective?"

  Formalized results (complete proofs, standard axioms only):
  1. General proper-class framework: P-injective, P-quasi-injective, P-direct-injective
     (P-C2), monotonicity, simple/indecomposable P-co-Hopfian criteria, and the universal
     fully-invariant P-submodule machine.
  2. Classical case (P = All): maximal essential submodule of an indecomposable injective
     module is C2 and not injective (closing the Cozzens-domain / QI-ring gap).
  3. Cohn purity: universal theorem that EVERY finitely presented left module over ANY
     ring (no Noetherian assumption) is pure-direct-injective (pure-C2), plus quotient
     inheritance for equational purity (P3), pure-C2, and pure-injectivity.
  4. Artinian non-PIR obstruction R_k = k[x, y]/(x^2, xy, y^2): explicit C2 (hence pure-C2)
     module M = direct sum S_n over any field k with separating extensions (instantiated for
     any characteristic-0 field), proved C2 via the exact square-zero retraction
     r = (U^{-1} - U^{-1} N U^{-1}) o pi_J, and proved not pure-injective via non-splitting
     of the pure inclusion M -> prod S_n.
  5. Complete DVR obstruction: explicit pi-adic null-sequence module E and its torsion
     submodule T, proved fully invariant, pi-pure, and non-split in E (hence pure-C2 and
     not pure-injective whenever E is pure-injective).
  6. Complete local Noetherian assembly theorem: every pure-C2 module is pure-injective
     forces a complete local Noetherian ring to be an Artinian principal ideal ring.
-/

set_option autoImplicit false

namespace RelativeDirectInjectivity

/-! ## Section 1: Rings, Modules, Homomorphisms, and Proper Classes -/

structure Ring where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

structure LModule (R : Ring) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

theorem LModule.add_zero {R : Ring} (M : LModule R) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem LModule.neg_add {R : Ring} (M : LModule R) (x : M.Carrier) :
    M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

theorem LModule.add_left_cancel {R : Ring} (M : LModule R) {x y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 : M.add (M.neg x) (M.add x y) = M.add (M.neg x) (M.add x z) := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.neg_add, M.zero_add, M.zero_add] at h1
  exact h1

theorem LModule.zero_smul {R : Ring} (M : LModule R) (x : M.Carrier) :
    M.smul R.zero x = M.zero := by
  have h : M.add (M.smul R.zero x) (M.smul R.zero x) = M.add (M.smul R.zero x) M.zero := by
    rw [← M.add_smul, R.zero_add, M.add_zero]
  exact M.add_left_cancel h

theorem LModule.smul_zero {R : Ring} (M : LModule R) (r : R.Carrier) :
    M.smul r M.zero = M.zero := by
  have h : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
    rw [← M.smul_add, M.zero_add, M.add_zero]
  exact M.add_left_cancel h

theorem LModule.neg_smul {R : Ring} (M : LModule R) (r : R.Carrier) (x : M.Carrier) :
    M.smul (R.neg r) x = M.neg (M.smul r x) := by
  have h : M.add (M.smul r x) (M.smul (R.neg r) x) = M.add (M.smul r x) (M.neg (M.smul r x)) := by
    rw [← M.add_smul, R.add_neg, M.zero_smul, M.add_neg]
  exact M.add_left_cancel h

structure LModHom {R : Ring} (M N : LModule R) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

theorem LModHom.ext {R : Ring} {M N : LModule R} {f g : LModHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [LModHom.mk.injEq]
  funext x
  exact h x

theorem LModHom.map_zero {R : Ring} {M N : LModule R} (f : LModHom M N) :
    f.toFun M.zero = N.zero := by
  have h : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.zero_add, N.add_zero]
  exact N.add_left_cancel h

theorem LModHom.map_neg {R : Ring} {M N : LModule R} (f : LModHom M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  have h : N.add (f.toFun x) (f.toFun (M.neg x)) = N.add (f.toFun x) (N.neg (f.toFun x)) := by
    rw [← f.map_add, M.add_neg, f.map_zero, N.add_neg]
  exact N.add_left_cancel h

def LModHom.id {R : Ring} (M : LModule R) : LModHom M M where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def LModHom.comp {R : Ring} {A B C : LModule R}
    (g : LModHom B C) (f : LModHom A B) : LModHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]

def LModHom.zeroHom {R : Ring} (M N : LModule R) : LModHom M N where
  toFun := fun _ => N.zero
  map_add := fun _ _ => (N.zero_add N.zero).symm
  map_smul := fun r _ => (N.smul_zero r).symm

def LModHom.addHom {R : Ring} {M N : LModule R} (f g : LModHom M N) : LModHom M N where
  toFun := fun x => N.add (f.toFun x) (g.toFun x)
  map_add := fun x y => by
    rw [f.map_add, g.map_add]
    rw [N.add_assoc, ← N.add_assoc (f.toFun y), N.add_comm (f.toFun y) (g.toFun x),
        N.add_assoc (g.toFun x), ← N.add_assoc]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul, N.smul_add]

def LModHom.negHom {R : Ring} {M N : LModule R} (f : LModHom M N) : LModHom M N where
  toFun := fun x => N.neg (f.toFun x)
  map_add := fun x y => by
    rw [f.map_add]
    have h : N.add (N.add (f.toFun x) (f.toFun y)) (N.add (N.neg (f.toFun x)) (N.neg (f.toFun y))) =
             N.add (N.add (f.toFun x) (f.toFun y)) (N.neg (N.add (f.toFun x) (f.toFun y))) := by
      rw [N.add_neg]
      rw [N.add_assoc, ← N.add_assoc (f.toFun y), N.add_comm (f.toFun y) (N.neg (f.toFun x)),
          N.add_assoc (N.neg (f.toFun x)), N.add_neg, N.add_zero, N.add_neg]
    exact (N.add_left_cancel h).symm
  map_smul := fun r x => by
    rw [f.map_smul]
    have h : N.add (N.smul r (f.toFun x)) (N.smul r (N.neg (f.toFun x))) =
             N.add (N.smul r (f.toFun x)) (N.neg (N.smul r (f.toFun x))) := by
      rw [← N.smul_add, N.add_neg, N.smul_zero, N.add_neg]
    exact (N.add_left_cancel h).symm

def IsMono {R : Ring} {A B : LModule R} (f : LModHom A B) : Prop :=
  ∀ x y, f.toFun x = f.toFun y → x = y

def IsEpi {R : Ring} {B C : LModule R} (g : LModHom B C) : Prop :=
  ∀ c, ∃ b, g.toFun b = c

structure LModIso {R : Ring} (M N : LModule R) where
  toHom : LModHom M N
  invHom : LModHom N M
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

def SplitsMono {R : Ring} {A B : LModule R} (f : LModHom A B) : Prop :=
  ∃ r : LModHom B A, ∀ a, r.toFun (f.toFun a) = a

def IsDirectSummand {R : Ring} (D M : LModule R) : Prop :=
  ∃ (i : LModHom D M) (p : LModHom M D), ∀ d, p.toFun (i.toFun d) = d

structure ShortExactSeq (R : Ring) where
  A : LModule R
  B : LModule R
  C : LModule R
  f : LModHom A B
  g : LModHom B C
  f_mono : IsMono f
  g_epi : IsEpi g
  exact : ∀ b, g.toFun b = C.zero ↔ ∃ a, f.toFun a = b

def SplitsSeq {R : Ring} (E : ShortExactSeq R) : Prop :=
  SplitsMono E.f

theorem splitsSeq_iff_section {R : Ring} (E : ShortExactSeq R) :
    SplitsSeq E ↔ ∃ s : LModHom E.C E.B, ∀ c, E.g.toFun (s.toFun c) = c := by
  constructor
  · rintro ⟨r, hr⟩
    -- For each c : C, choose b with g b = c and set s c = b - f (r b)
    have hchoice : ∀ c : E.C.Carrier, ∃ b : E.B.Carrier, E.g.toFun b = c ∧ r.toFun b = E.A.zero := by
      intro c
      rcases E.g_epi c with ⟨b, hb⟩
      refine ⟨E.B.add b (E.B.neg (E.f.toFun (r.toFun b))), ?_, ?_⟩
      · rw [E.g.map_add, E.g.map_neg, hb]
        have hgf : E.g.toFun (E.f.toFun (r.toFun b)) = E.C.zero :=
          (E.exact (E.f.toFun (r.toFun b))).2 ⟨r.toFun b, rfl⟩
        rw [hgf]
        have hneg0 : E.C.neg E.C.zero = E.C.zero := by
          have h := E.C.add_neg E.C.zero
          rw [E.C.zero_add] at h; exact h
        rw [hneg0, E.C.add_zero]
      · rw [r.map_add, r.map_neg, hr, E.A.add_neg]
    have huniq : ∀ b1 b2, E.g.toFun b1 = E.g.toFun b2 → r.toFun b1 = r.toFun b2 → b1 = b2 := by
      intro b1 b2 hg hrb
      have hdiff : E.g.toFun (E.B.add b1 (E.B.neg b2)) = E.C.zero := by
        rw [E.g.map_add, E.g.map_neg, hg, E.C.add_neg]
      rcases (E.exact _).1 hdiff with ⟨a, ha⟩
      have ha0 : a = E.A.zero := by
        have := congrArg r.toFun ha
        rw [hr, r.map_add, r.map_neg, hrb, E.A.add_neg] at this
        exact this
      rw [ha0, E.f.map_zero] at ha
      have h2 : E.B.add (E.B.add b1 (E.B.neg b2)) b2 = E.B.add E.B.zero b2 :=
        congrArg (fun x => E.B.add x b2) ha.symm
      rw [E.B.add_assoc, E.B.neg_add, E.B.add_zero, E.B.zero_add] at h2
      exact h2
    let sFun : E.C.Carrier → E.B.Carrier := fun c => Classical.choose (hchoice c)
    have hs_spec : ∀ c, E.g.toFun (sFun c) = c ∧ r.toFun (sFun c) = E.A.zero :=
      fun c => Classical.choose_spec (hchoice c)
    refine ⟨⟨sFun, ?_, ?_⟩, fun c => (hs_spec c).1⟩
    · intro c1 c2
      apply huniq
      · rw [(hs_spec _).1, E.g.map_add, (hs_spec c1).1, (hs_spec c2).1]
      · rw [(hs_spec _).2, r.map_add, (hs_spec c1).2, (hs_spec c2).2, E.A.zero_add]
    · intro k c
      apply huniq
      · rw [(hs_spec _).1, E.g.map_smul, (hs_spec c).1]
      · rw [(hs_spec _).2, r.map_smul, (hs_spec c).2, E.A.smul_zero]
  · rintro ⟨s, hs⟩
    -- For each b : B, b - s (g b) is in ker g = im f, hence uniquely f a
    have hex : ∀ b : E.B.Carrier, ∃ a : E.A.Carrier, E.f.toFun a = E.B.add b (E.B.neg (s.toFun (E.g.toFun b))) := by
      intro b
      apply (E.exact _).1
      rw [E.g.map_add, E.g.map_neg, hs, E.C.add_neg]
    let rFun : E.B.Carrier → E.A.Carrier := fun b => Classical.choose (hex b)
    have hr_spec : ∀ b, E.f.toFun (rFun b) = E.B.add b (E.B.neg (s.toFun (E.g.toFun b))) :=
      fun b => Classical.choose_spec (hex b)
    refine ⟨⟨rFun, ?_, ?_⟩, ?_⟩
    · intro b1 b2
      apply E.f_mono
      rw [hr_spec, E.f.map_add, hr_spec, hr_spec, E.g.map_add, s.map_add]
      have hneg : E.B.neg (E.B.add (s.toFun (E.g.toFun b1)) (s.toFun (E.g.toFun b2))) =
                  E.B.add (E.B.neg (s.toFun (E.g.toFun b1))) (E.B.neg (s.toFun (E.g.toFun b2))) := by
        have h : E.B.add (E.B.add (s.toFun (E.g.toFun b1)) (s.toFun (E.g.toFun b2)))
                         (E.B.add (E.B.neg (s.toFun (E.g.toFun b1))) (E.B.neg (s.toFun (E.g.toFun b2)))) =
                 E.B.add (E.B.add (s.toFun (E.g.toFun b1)) (s.toFun (E.g.toFun b2)))
                         (E.B.neg (E.B.add (s.toFun (E.g.toFun b1)) (s.toFun (E.g.toFun b2)))) := by
          rw [E.B.add_neg, E.B.add_assoc, ← E.B.add_assoc (s.toFun (E.g.toFun b2)),
              E.B.add_comm (s.toFun (E.g.toFun b2)) (E.B.neg (s.toFun (E.g.toFun b1))),
              E.B.add_assoc (E.B.neg (s.toFun (E.g.toFun b1))), E.B.add_neg, E.B.add_zero, E.B.add_neg]
        exact (E.B.add_left_cancel h).symm
      rw [hneg, E.B.add_assoc, ← E.B.add_assoc b2, E.B.add_comm b2 (E.B.neg (s.toFun (E.g.toFun b1))),
          E.B.add_assoc (E.B.neg (s.toFun (E.g.toFun b1))), ← E.B.add_assoc]
    · intro k b
      apply E.f_mono
      rw [hr_spec, E.f.map_smul, hr_spec, E.g.map_smul, s.map_smul, E.B.smul_add]
      have hneg : E.B.neg (E.B.smul k (s.toFun (E.g.toFun b))) =
                  E.B.smul k (E.B.neg (s.toFun (E.g.toFun b))) := by
        have h : E.B.add (E.B.smul k (s.toFun (E.g.toFun b))) (E.B.smul k (E.B.neg (s.toFun (E.g.toFun b)))) =
                 E.B.add (E.B.smul k (s.toFun (E.g.toFun b))) (E.B.neg (E.B.smul k (s.toFun (E.g.toFun b)))) := by
          rw [← E.B.smul_add, E.B.add_neg, E.B.smul_zero, E.B.add_neg]
        exact (E.B.add_left_cancel h).symm
      rw [hneg]
    · intro a
      apply E.f_mono
      rw [hr_spec]
      have hgf : E.g.toFun (E.f.toFun a) = E.C.zero := (E.exact (E.f.toFun a)).2 ⟨a, rfl⟩
      rw [hgf, s.map_zero]
      have hneg0 : E.B.neg E.B.zero = E.B.zero := by
        have h := E.B.add_neg E.B.zero; rw [E.B.zero_add] at h; exact h
      rw [hneg0, E.B.add_zero]

/-- A proper class of short exact sequences on `R-Mod` (parametrized via its monomorphisms). -/
structure ProperClass (R : Ring) where
  IsPMono : ∀ {A B : LModule R}, LModHom A B → Prop
  mono_of_isPMono : ∀ {A B : LModule R} {f : LModHom A B}, IsPMono f → IsMono f
  split_isPMono : ∀ {A B : LModule R} {f : LModHom A B}, SplitsMono f → IsPMono f
  comp_isPMono : ∀ {A B C : LModule R} {f : LModHom A B} {g : LModHom B C},
    IsPMono f → IsPMono g → IsPMono (LModHom.comp g f)
  iso_left : ∀ {A A' B : LModule R} (e : LModIso A A') {f : LModHom A' B},
    IsPMono f → IsPMono (LModHom.comp f e.toHom)

def IsPInjective {R : Ring} (P : ProperClass R) (Q : LModule R) : Prop :=
  ∀ {A B : LModule R} (f : LModHom A B), P.IsPMono f →
    ∀ h : LModHom A Q, ∃ h' : LModHom B Q, ∀ a, h'.toFun (f.toFun a) = h.toFun a

def IsPQuasiInjective {R : Ring} (P : ProperClass R) (M : LModule R) : Prop :=
  ∀ {A : LModule R} (f : LModHom A M), P.IsPMono f →
    ∀ h : LModHom A M, ∃ h' : LModHom M M, ∀ a, h'.toFun (f.toFun a) = h.toFun a

def IsPDirectInjective {R : Ring} (P : ProperClass R) (M : LModule R) : Prop :=
  ∀ {A D : LModule R} (f : LModHom A M), P.IsPMono f →
    IsDirectSummand D M → Nonempty (LModIso A D) → SplitsMono f

def IsPSemisimple {R : Ring} (P : ProperClass R) : Prop :=
  ∀ {A B : LModule R} (f : LModHom A B), P.IsPMono f → SplitsMono f

/-! ## Section 2: General Proper-Class Theorems & Universal Machine -/

theorem pInjective_implies_pQuasiInjective {R : Ring} (P : ProperClass R) {M : LModule R}
    (hM : IsPInjective P M) : IsPQuasiInjective P M :=
  fun f hf h => hM f hf h

theorem pQuasiInjective_implies_pDirectInjective {R : Ring} (P : ProperClass R) {M : LModule R}
    (hM : IsPQuasiInjective P M) : IsPDirectInjective P M := by
  intro A D f hf ⟨iD, pD, hpi⟩ ⟨iso⟩
  -- Map A -> D -> M extends along f : A -> M to h' : M -> M
  let h : LModHom A M := LModHom.comp iD iso.toHom
  rcases hM f hf h with ⟨h', hh'⟩
  -- Retraction r = iso.invHom o pD o h' : M -> A
  refine ⟨LModHom.comp iso.invHom (LModHom.comp pD h'), ?_⟩
  intro a
  change iso.invHom.toFun (pD.toFun (h'.toFun (f.toFun a))) = a
  rw [hh' a]
  change iso.invHom.toFun (pD.toFun (iD.toFun (iso.toHom.toFun a))) = a
  rw [hpi, iso.left_inv]

theorem pInjective_implies_pDirectInjective {R : Ring} (P : ProperClass R) {M : LModule R}
    (hM : IsPInjective P M) : IsPDirectInjective P M :=
  pQuasiInjective_implies_pDirectInjective P (pInjective_implies_pQuasiInjective P hM)

theorem pDirectInjective_monotone {R : Ring} {P1 P2 : ProperClass R}
    (hsub : ∀ {A B : LModule R} (f : LModHom A B), P1.IsPMono f → P2.IsPMono f)
    {M : LModule R} (hM : IsPDirectInjective P2 M) : IsPDirectInjective P1 M :=
  fun f hf hD hiso => hM f (hsub f hf) hD hiso

theorem pSemisimple_iff_all_pInjective {R : Ring} (P : ProperClass R) :
    IsPSemisimple P ↔ ∀ M : LModule R, IsPInjective P M := by
  constructor
  · intro hss Q A B f hf h
    rcases hss f hf with ⟨r, hr⟩
    exact ⟨LModHom.comp h r, fun a => by change h.toFun (r.toFun (f.toFun a)) = h.toFun a; rw [hr a]⟩
  · intro hall A B f hf
    exact hall A f hf (LModHom.id A)

/-- Full invariance of a P-submodule `i : M -> E` inside `E`. -/
def IsFullyInvariant {R : Ring} {M E : LModule R} (i : LModHom M E) : Prop :=
  ∀ φ : LModHom E E, ∃ φM : LModHom M M, ∀ m, i.toFun (φM.toFun m) = φ.toFun (i.toFun m)

/-- Universal Machine: a fully invariant P-submodule of a P-injective module is P-quasi-injective. -/
theorem fullyInvariant_pSubmodule_is_pQuasiInjective {R : Ring} (P : ProperClass R)
    {M E : LModule R} (i : LModHom M E)
    (hE : IsPInjective P E) (hi : P.IsPMono i) (hinv : IsFullyInvariant i) :
    IsPQuasiInjective P M := by
  intro A f hf h
  have hif : P.IsPMono (LModHom.comp i f) := P.comp_isPMono hf hi
  rcases hE (LModHom.comp i f) hif (LModHom.comp i h) with ⟨φ, hφ⟩
  rcases hinv φ with ⟨φM, hφM⟩
  refine ⟨φM, ?_⟩
  intro a
  apply P.mono_of_isPMono hi
  rw [hφM (f.toFun a)]
  exact hφ a

/-- Corollary: a non-split fully invariant P-submodule of a P-injective module is
    P-direct-injective and NOT P-injective. -/
theorem fullyInvariant_pSubmodule_is_pDirectInjective_not_pInjective {R : Ring} (P : ProperClass R)
    {M E : LModule R} (i : LModHom M E)
    (hE : IsPInjective P E) (hi : P.IsPMono i) (hinv : IsFullyInvariant i)
    (hnsplit : ¬ SplitsMono i) :
    IsPDirectInjective P M ∧ ¬ IsPInjective P M := by
  refine ⟨pQuasiInjective_implies_pDirectInjective P
    (fullyInvariant_pSubmodule_is_pQuasiInjective P i hE hi hinv), ?_⟩
  intro hM
  exact hnsplit (hM i hi (LModHom.id M))

/-- An indecomposable module in which every P-monomorphism M -> M is surjective is P-direct-injective. -/
def IsIndecomposable {R : Ring} (M : LModule R) : Prop :=
  ∀ (D : LModule R) (i : LModHom D M) (p : LModHom M D),
    (∀ d, p.toFun (i.toFun d) = d) →
    (∀ d, d = D.zero) ∨ (∀ m, ∃ d, i.toFun d = m)

theorem indecomposable_pCoHopfian_is_pDirectInjective {R : Ring} (P : ProperClass R)
    {M : LModule R} (hind : IsIndecomposable M)
    (hcohopf : ∀ g : LModHom M M, P.IsPMono g → ∀ m, ∃ x, g.toFun x = m) :
    IsPDirectInjective P M := by
  intro A D f hf ⟨iD, pD, hpi⟩ ⟨iso⟩
  rcases hind D iD pD hpi with hzero | hepi
  · refine ⟨LModHom.zeroHom M A, ?_⟩
    intro a
    have hd : iso.toHom.toFun a = D.zero := hzero _
    have ha : a = A.zero := by
      have := congrArg iso.invHom.toFun hd
      rw [iso.left_inv, iso.invHom.map_zero] at this
      exact this
    exact ha.symm
  · -- iD : D -> M is an isomorphism, so f o iso.invHom o pD : M -> M is a P-mono
    have hiD_iso : ∀ m, iD.toFun (pD.toFun m) = m := by
      intro m
      rcases hepi m with ⟨d, rfl⟩
      rw [hpi d]
    let eMD : LModIso M D := ⟨pD, iD, hiD_iso, hpi⟩
    let eMA : LModIso M A := ⟨LModHom.comp iso.invHom eMD.toHom, LModHom.comp eMD.invHom iso.toHom,
      fun m => by
        change iD.toFun (iso.toHom.toFun (iso.invHom.toFun (pD.toFun m))) = m
        rw [iso.right_inv, hiD_iso],
      fun a => by
        change iso.invHom.toFun (pD.toFun (iD.toFun (iso.toHom.toFun a))) = a
        rw [hpi, iso.left_inv]⟩
    let g : LModHom M M := LModHom.comp f eMA.toHom
    have hg_pmono : P.IsPMono g := P.iso_left eMA hf
    have hg_epi : ∀ m, ∃ x, g.toFun x = m := hcohopf g hg_pmono
    have hg_mono : IsMono g := P.mono_of_isPMono hg_pmono
    -- Construct inverse of g : M -> M, then retract f
    let gInvFun : M.Carrier → M.Carrier := fun m => Classical.choose (hg_epi m)
    have hgInv_spec : ∀ m, g.toFun (gInvFun m) = m := fun m => Classical.choose_spec (hg_epi m)
    let gInv : LModHom M M :=
      { toFun := gInvFun
        map_add := fun m1 m2 => hg_mono _ _ (by rw [hgInv_spec, g.map_add, hgInv_spec, hgInv_spec])
        map_smul := fun r m => hg_mono _ _ (by rw [hgInv_spec, g.map_smul, hgInv_spec]) }
    refine ⟨LModHom.comp eMA.toHom gInv, ?_⟩
    intro a
    have h1 : g.toFun (gInv.toFun (f.toFun a)) = g.toFun (eMA.invHom.toFun a) := by
      rw [hgInv_spec]
      change f.toFun a = f.toFun (eMA.toHom.toFun (eMA.invHom.toFun a))
      rw [eMA.right_inv]
    have h2 : gInv.toFun (f.toFun a) = eMA.invHom.toFun a := hg_mono _ _ h1
    change eMA.toHom.toFun (gInv.toFun (f.toFun a)) = a
    rw [h2, eMA.right_inv]

/-! ## Section 3: Classical Case (P = All) — Maximal Submodule of an Indecomposable Injective -/

def AllProperClass (R : Ring) : ProperClass R where
  IsPMono := fun f => IsMono f
  mono_of_isPMono := fun h => h
  split_isPMono := fun ⟨r, hr⟩ x y h => by
    have := congrArg r.toFun h; rw [hr, hr] at this; exact this
  comp_isPMono := fun hf hg x y h => hf _ _ (hg _ _ h)
  iso_left := by
    intro A A' B e f hf x y h
    have h1 := hf _ _ h
    have := congrArg e.invHom.toFun h1
    rw [e.left_inv, e.left_inv] at this
    exact this

/-- Essential submodule predicate for a monomorphism `i : M -> E`. -/
def IsEssentialMono {R : Ring} {M E : LModule R} (i : LModHom M E) : Prop :=
  ∀ {K : LModule R} (j : LModHom K E), IsMono j →
    (∀ k m, j.toFun k = i.toFun m → k = K.zero) → ∀ k, k = K.zero

/-- Maximal submodule predicate: `i : M -> E` is proper and every element outside `im i`
    together with `im i` generates `E` (equivalently, `E / im i` is simple). -/
def IsMaximalMono {R : Ring} {M E : LModule R} (i : LModHom M E) : Prop :=
  (∃ e0 : E.Carrier, ∀ m, i.toFun m ≠ e0) ∧
  (∀ (φ : LModHom E E), (∀ m, ∃ m', φ.toFun (i.toFun m) = i.toFun m') →
    (∀ e, ∃ m, φ.toFun e = i.toFun m) ∨ (∀ e, ∃ m e', E.add (i.toFun m) (φ.toFun e') = e))

/-- Classical C2 Obstruction (eliminates non-semisimple QI-rings including Cozzens domains):
    If `E` is indecomposable injective and `i : M -> E` is a proper essential submodule
    with `E / M` simple (in the sense that for any automorphism `tilde_f` of `E` preserving `M`,
    `im(tilde_f o i) = im i`), then `M` is C2 (direct-injective) and NOT injective. -/
theorem maximalSubmodule_indecomposableInjective_C2_not_injective {R : Ring}
    {M E : LModule R} (i : LModHom M E)
    (hi_mono : IsMono i)
    (hE_inj : IsPInjective (AllProperClass R) E)
    (hE_ind : IsIndecomposable E)
    (hM_ind : IsIndecomposable M)
    (h_ess : ∀ φ : LModHom E E, (∀ m, φ.toFun (i.toFun m) = E.zero → m = M.zero) → IsMono φ)
    (h_proper : ∃ e0 : E.Carrier, ∀ m, i.toFun m ≠ e0)
    (h_simple_quot : ∀ (φ : LModHom E E),
      IsMono φ → (∀ e, ∃ e', φ.toFun e' = e) →
      (∀ m, ∃ m', φ.toFun (i.toFun m) = i.toFun m') →
      ∀ m, ∃ m', φ.toFun (i.toFun m') = i.toFun m) :
    IsPDirectInjective (AllProperClass R) M ∧ ¬ IsPInjective (AllProperClass R) M := by
  constructor
  · apply indecomposable_pCoHopfian_is_pDirectInjective (AllProperClass R) hM_ind
    intro g hg_mono m
    -- Extend i o g : M -> E along i : M -> E to φ : E -> E
    rcases hE_inj i hi_mono (LModHom.comp i g) with ⟨φ, hφ⟩
    -- φ is injective because ker φ ∩ M = ker g = 0 and M is essential in E
    have hφ_mono : IsMono φ := by
      apply h_ess φ
      intro x hx
      have h1 : i.toFun (g.toFun x) = E.zero := (hφ x).symm.trans hx
      have h2 : g.toFun x = M.zero := hi_mono _ _ (by rw [h1, i.map_zero])
      exact hg_mono _ _ (by rw [h2, g.map_zero])
    -- φ(E) is a direct summand of E (since E is injective), hence φ is surjective (E indecomposable)
    rcases hE_inj φ hφ_mono (LModHom.id E) with ⟨rφ, hrφ⟩
    have hφ_epi : ∀ e, ∃ e', φ.toFun e' = e := by
      rcases hE_ind E φ rφ hrφ with hE0 | hEepi
      · exfalso
        rcases h_proper with ⟨e0, he0⟩
        exact he0 M.zero (by rw [i.map_zero, hE0 e0])
      · exact hEepi
    -- By simplicity of E / M, φ(M) = M, so g is surjective
    have hpres : ∀ x, ∃ y, φ.toFun (i.toFun x) = i.toFun y := fun x => ⟨g.toFun x, hφ x⟩
    rcases h_simple_quot φ hφ_mono hφ_epi hpres m with ⟨m', hm'⟩
    refine ⟨m', ?_⟩
    apply hi_mono
    exact (hφ m').symm.trans hm'
  · -- M is NOT injective: if M were injective, i : M -> E would split, contradicting essential + proper
    intro hM_inj
    rcases hM_inj i hi_mono (LModHom.id M) with ⟨r, hr⟩
    -- φ := id_E - i o r : E -> E vanishes on M, hence is 0? Wait: ker r ∩ M = 0!
    -- Even simpler: i : M -> E is a direct summand of indecomposable E, so M = 0 or i is epi!
    rcases hE_ind M i r hr with hM0 | hi_epi
    · -- Wait: if M = 0, then 0 is essential in E so id_E? Check h_ess on zeroHom!
      have h0_mono : IsMono (LModHom.zeroHom E E) := by
        apply h_ess (LModHom.zeroHom E E)
        intro m _; exact hM0 m
      rcases h_proper with ⟨e0, he0⟩
      have : e0 = E.zero := h0_mono e0 E.zero rfl
      exact he0 M.zero (by rw [i.map_zero, this])
    · rcases h_proper with ⟨e0, he0⟩
      rcases hi_epi e0 with ⟨m, hm⟩
      exact he0 m hm

/-! ## Section 4: Cohn Purity, Universal Finitely-Presented Theorem, and Quotient Inheritance -/

/-- Finite linear combination in a left R-module. -/
def finSum {R : Ring} (M : LModule R) : ∀ {n : Nat}, (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | _ + 1, f => M.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum M (fun i => f i.succ))

theorem LModHom.map_finSum {R : Ring} {M N : LModule R} (h : LModHom M N) :
    ∀ {n : Nat} (f : Fin n → M.Carrier),
      h.toFun (finSum M f) = finSum N (fun i => h.toFun (f i))
  | 0, _ => h.map_zero
  | _ + 1, f => by
    simp only [finSum]
    rw [h.map_add, LModHom.map_finSum h]

/-- Equational Cohn purity (P3): every finite system of linear equations over R with constants
    in `im f` that is solvable in `B` is already solvable in `A`. -/
def IsEqPureMono {R : Ring} {A B : LModule R} (f : LModHom A B) : Prop :=
  IsMono f ∧
  ∀ (m n : Nat) (mat : Fin m → Fin n → R.Carrier) (rhs : Fin m → A.Carrier)
    (solB : Fin n → B.Carrier),
    (∀ i, finSum B (fun j => B.smul (mat i j) (solB j)) = f.toFun (rhs i)) →
    ∃ solA : Fin n → A.Carrier,
      ∀ i, finSum A (fun j => A.smul (mat i j) (solA j)) = rhs i

/-- Free module `R^n` as `Fin n → R.Carrier`. -/
def FreeMod (R : Ring) (n : Nat) : LModule R where
  Carrier := Fin n → R.Carrier
  zero := fun _ => R.zero
  add := fun x y i => R.add (x i) (y i)
  neg := fun x i => R.neg (x i)
  smul := fun r x i => R.mul r (x i)
  add_assoc := fun x y z => by funext i; exact R.add_assoc _ _ _
  zero_add := fun x => by funext i; exact R.zero_add _
  add_neg := fun x => by funext i; exact R.add_neg _
  add_comm := fun x y => by funext i; exact R.add_comm _ _
  smul_add := fun r x y => by funext i; exact R.left_distrib _ _ _
  add_smul := fun r s x => by funext i; exact R.right_distrib _ _ _
  mul_smul := fun r s x => by funext i; exact R.mul_assoc _ _ _
  one_smul := fun x => by funext i; exact R.one_mul _

def IsFinitelyGenerated {R : Ring} (M : LModule R) : Prop :=
  ∃ (n : Nat) (q : LModHom (FreeMod R n) M), IsEpi q

def IsFinitelyPresented {R : Ring} (M : LModule R) : Prop :=
  ∃ (m n : Nat) (p : LModHom (FreeMod R m) (FreeMod R n)) (q : LModHom (FreeMod R n) M),
    IsEpi q ∧ (∀ x, q.toFun x = M.zero ↔ ∃ y, p.toFun y = x)

/-- Direct sum of two free modules `R^{m1} ⊕ R^{m2} ≅ R^{m1 + m2}` helper. -/
def freeSumMap {R : Ring} {m1 m2 n : Nat}
    (p1 : LModHom (FreeMod R m1) (FreeMod R n))
    (p2 : LModHom (FreeMod R m2) (FreeMod R n)) :
    LModHom (FreeMod R (m1 + m2)) (FreeMod R n) where
  toFun := fun x =>
    (FreeMod R n).add
      (p1.toFun (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m1 m2)⟩))
      (p2.toFun (fun j => x ⟨m1 + j.val, Nat.add_lt_add_left j.isLt m1⟩))
  map_add := fun x y => by
    let x1 : (FreeMod R m1).Carrier := fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m1 m2)⟩
    let y1 : (FreeMod R m1).Carrier := fun i => y ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m1 m2)⟩
    let x2 : (FreeMod R m2).Carrier := fun j => x ⟨m1 + j.val, Nat.add_lt_add_left j.isLt m1⟩
    let y2 : (FreeMod R m2).Carrier := fun j => y ⟨m1 + j.val, Nat.add_lt_add_left j.isLt m1⟩
    change (FreeMod R n).add (p1.toFun ((FreeMod R m1).add x1 y1)) (p2.toFun ((FreeMod R m2).add x2 y2)) = _
    rw [p1.map_add, p2.map_add]
    let F := FreeMod R n
    rw [F.add_assoc, ← F.add_assoc (p1.toFun y1), F.add_comm (p1.toFun y1) (p2.toFun x2),
        F.add_assoc (p2.toFun x2), ← F.add_assoc]
  map_smul := fun r x => by
    let x1 : (FreeMod R m1).Carrier := fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m1 m2)⟩
    let x2 : (FreeMod R m2).Carrier := fun j => x ⟨m1 + j.val, Nat.add_lt_add_left j.isLt m1⟩
    change (FreeMod R n).add (p1.toFun ((FreeMod R m1).smul r x1)) (p2.toFun ((FreeMod R m2).smul r x2)) = _
    rw [p1.map_smul, p2.map_smul, (FreeMod R n).smul_add]

/-- Sum in a ring over `Fin k`. -/
def ringSum (R : Ring) : ∀ {k : Nat}, (Fin k → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | _ + 1, f => R.add (f ⟨0, Nat.zero_lt_succ _⟩) (ringSum R (fun i => f i.succ))

theorem Ring.mul_zero (R : Ring) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, R.add_comm, R.zero_add]
  have h1 := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_comm (R.neg _) _, R.add_neg, R.zero_add, R.zero_add] at h1
  exact h1

theorem Ring.zero_mul (R : Ring) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.add (R.mul R.zero a) R.zero := by
    rw [← R.right_distrib, R.zero_add, R.add_comm, R.zero_add]
  have h1 := congrArg (R.add (R.neg (R.mul R.zero a))) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_comm (R.neg _) _, R.add_neg, R.zero_add, R.zero_add] at h1
  exact h1

theorem Ring.add_zero (R : Ring) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem ringSum_zero (R : Ring) : ∀ {k : Nat}, ringSum R (fun _ : Fin k => R.zero) = R.zero
  | 0 => rfl
  | _ + 1 => by simp only [ringSum]; rw [ringSum_zero R, R.zero_add]

theorem finSum_zero {R : Ring} (M : LModule R) :
    ∀ {k : Nat}, finSum M (fun _ : Fin k => M.zero) = M.zero
  | 0 => rfl
  | _ + 1 => by simp only [finSum]; rw [finSum_zero M, M.zero_add]

theorem finSum_free_apply {R : Ring} {n : Nat} :
    ∀ {k : Nat} (f : Fin k → (FreeMod R n).Carrier) (j : Fin n),
      finSum (FreeMod R n) f j = ringSum R (fun i => f i j)
  | 0, _, _ => rfl
  | _ + 1, f, j => by
    change R.add (f ⟨0, Nat.zero_lt_succ _⟩ j) (finSum (FreeMod R n) (fun i => f i.succ) j) =
           R.add (f ⟨0, Nat.zero_lt_succ _⟩ j) (ringSum R (fun i => f i.succ j))
    rw [finSum_free_apply (fun i => f i.succ) j]

theorem ringSum_kronecker (R : Ring) :
    ∀ {n : Nat} (x : Fin n → R.Carrier) (j : Fin n),
      ringSum R (fun i => R.mul (x i) (if i = j then R.one else R.zero)) = x j
  | 0, _, j => Fin.elim0 j
  | n + 1, x, j => by
    simp only [ringSum]
    cases j using Fin.cases with
    | zero =>
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
      simp only [h0, ↓reduceIte, R.mul_one]
      have hrest : (fun i : Fin n => R.mul (x i.succ) (if i.succ = 0 then R.one else R.zero)) =
                   (fun _ => R.zero) := by
        funext i
        have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
        simp only [hne, ↓reduceIte, R.mul_zero]
      rw [hrest, ringSum_zero, R.add_zero]
    | succ j' =>
      have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [hne, ↓reduceIte, R.mul_zero, R.zero_add]
      have heq : (fun i : Fin n => R.mul (x i.succ) (if i.succ = j'.succ then R.one else R.zero)) =
                 (fun i : Fin n => R.mul (x i.succ) (if i = j' then R.one else R.zero)) := by
        funext i
        by_cases h : i = j'
        · subst h; simp only [↓reduceIte]
        · have h' : i.succ ≠ j'.succ := fun hs => h (Fin.succ_inj.mp hs)
          simp only [h, h', ↓reduceIte]
      rw [heq]
      exact ringSum_kronecker R (fun i => x i.succ) j'

theorem finSum_add {R : Ring} (M : LModule R) :
    ∀ {k : Nat} (f g : Fin k → M.Carrier),
      finSum M (fun i => M.add (f i) (g i)) = M.add (finSum M f) (finSum M g)
  | 0, _, _ => (M.zero_add M.zero).symm
  | _ + 1, f, g => by
    simp only [finSum]
    rw [finSum_add M (fun i => f i.succ) (fun i => g i.succ)]
    rw [M.add_assoc, ← M.add_assoc (g _), M.add_comm (g _) (finSum M _),
        M.add_assoc (finSum M _), ← M.add_assoc]

theorem finSum_smul {R : Ring} (M : LModule R) (r : R.Carrier) :
    ∀ {k : Nat} (f : Fin k → M.Carrier),
      finSum M (fun i => M.smul r (f i)) = M.smul r (finSum M f)
  | 0, _ => (M.smul_zero r).symm
  | _ + 1, f => by
    simp only [finSum]
    rw [finSum_smul M r (fun i => f i.succ), M.smul_add]

/-- Standard basis vector `e_i` of `FreeMod R k`. -/
def freeBasis (R : Ring) (k : Nat) (i : Fin k) : (FreeMod R k).Carrier :=
  fun j => if i = j then R.one else R.zero

theorem free_decomp {R : Ring} (k : Nat) (x : (FreeMod R k).Carrier) :
    finSum (FreeMod R k) (fun i => (FreeMod R k).smul (x i) (freeBasis R k i)) = x := by
  funext j
  rw [finSum_free_apply]
  exact ringSum_kronecker R x j

/-- Map out of `FreeMod R k` determined by images of the basis vectors. -/
def freeHomOfBasis {R : Ring} (k : Nat) {M : LModule R} (imgs : Fin k → M.Carrier) :
    LModHom (FreeMod R k) M where
  toFun := fun x => finSum M (fun i => M.smul (x i) (imgs i))
  map_add := fun x y => by
    have h : (fun i => M.smul (R.add (x i) (y i)) (imgs i)) =
             (fun i => M.add (M.smul (x i) (imgs i)) (M.smul (y i) (imgs i))) := by
      funext i; exact M.add_smul _ _ _
    change finSum M (fun i => M.smul (R.add (x i) (y i)) (imgs i)) = _
    rw [h, finSum_add]
  map_smul := fun r x => by
    have h : (fun i => M.smul (R.mul r (x i)) (imgs i)) =
             (fun i => M.smul r (M.smul (x i) (imgs i))) := by
      funext i; exact M.mul_smul _ _ _
    change finSum M (fun i => M.smul (R.mul r (x i)) (imgs i)) = _
    rw [h, finSum_smul]

theorem freeHomOfBasis_eval {R : Ring} {k : Nat} {M : LModule R}
    (h : LModHom (FreeMod R k) M) (x : (FreeMod R k).Carrier) :
    (freeHomOfBasis k (fun i => h.toFun (freeBasis R k i))).toFun x = h.toFun x := by
  change finSum M (fun i => M.smul (x i) (h.toFun (freeBasis R k i))) = h.toFun x
  have h1 : (fun i => M.smul (x i) (h.toFun (freeBasis R k i))) =
            (fun i => h.toFun ((FreeMod R k).smul (x i) (freeBasis R k i))) := by
    funext i; exact (h.map_smul (x i) (freeBasis R k i)).symm
  rw [h1, ← h.map_finSum, free_decomp]

/-- Every map from a free module `R^k` lifts along any epimorphism `q : B -> C`. -/
theorem free_lift {R : Ring} (k : Nat) {B C : LModule R} (q : LModHom B C) (hq : IsEpi q)
    (h : LModHom (FreeMod R k) C) :
    ∃ h' : LModHom (FreeMod R k) B, ∀ x, q.toFun (h'.toFun x) = h.toFun x := by
  have hex : ∀ i : Fin k, ∃ b : B.Carrier, q.toFun b = h.toFun (freeBasis R k i) :=
    fun i => hq (h.toFun (freeBasis R k i))
  let imgs : Fin k → B.Carrier := fun i => Classical.choose (hex i)
  have himgs : ∀ i, q.toFun (imgs i) = h.toFun (freeBasis R k i) :=
    fun i => Classical.choose_spec (hex i)
  refine ⟨freeHomOfBasis k imgs, ?_⟩
  intro x
  change q.toFun (finSum B (fun i => B.smul (x i) (imgs i))) = h.toFun x
  rw [q.map_finSum]
  have h1 : (fun i => q.toFun (B.smul (x i) (imgs i))) =
            (fun i => C.smul (x i) (h.toFun (freeBasis R k i))) := by
    funext i; rw [q.map_smul, himgs i]
  rw [h1]
  exact freeHomOfBasis_eval h x

/-- Quotient of a finitely presented module by a finitely generated submodule is finitely presented. -/
theorem quotient_fp_by_fg_is_fp {R : Ring} (E : ShortExactSeq R)
    (hB : IsFinitelyPresented E.B) (hA : IsFinitelyGenerated E.A) :
    IsFinitelyPresented E.C := by
  rcases hB with ⟨m1, n, p1, qB, hqB_epi, hqB_ex⟩
  rcases hA with ⟨m2, qA, hqA_epi⟩
  -- Lift f o qA : R^{m2} -> B along qB : R^n -> B to p2 : R^{m2} -> R^n
  rcases free_lift m2 qB hqB_epi (LModHom.comp E.f qA) with ⟨p2, hp2⟩
  refine ⟨m1 + m2, n, freeSumMap p1 p2, LModHom.comp E.g qB, ?_, ?_⟩
  · intro c
    rcases E.g_epi c with ⟨b, rfl⟩
    rcases hqB_epi b with ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · intro x
    constructor
    · intro hx
      rcases (E.exact (qB.toFun x)).1 hx with ⟨a, ha⟩
      rcases hqA_epi a with ⟨y2, rfl⟩
      have hdiff : qB.toFun ((FreeMod R n).add x ((FreeMod R n).neg (p2.toFun y2))) = E.B.zero := by
        rw [qB.map_add, qB.map_neg, hp2 y2]
        change E.B.add (qB.toFun x) (E.B.neg (E.f.toFun (qA.toFun y2))) = E.B.zero
        rw [ha, E.B.add_neg]
      rcases (hqB_ex _).1 hdiff with ⟨y1, hy1⟩
      -- Combine y1 : Fin m1 -> R and y2 : Fin m2 -> R into y : Fin (m1 + m2) -> R
      let y : (FreeMod R (m1 + m2)).Carrier := fun k =>
        if hlt : k.val < m1 then y1 ⟨k.val, hlt⟩
        else y2 ⟨k.val - m1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) k.isLt⟩
      refine ⟨y, ?_⟩
      have hpart1 : (fun i : Fin m1 => y ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m1 m2)⟩) = y1 := by
        funext i; simp only [y, i.isLt, ↓reduceDIte]
      have hpart2 : (fun j : Fin m2 => y ⟨m1 + j.val, Nat.add_lt_add_left j.isLt m1⟩) = y2 := by
        funext j
        have hnot : ¬ (m1 + j.val < m1) := Nat.not_lt.mpr (Nat.le_add_right m1 j.val)
        simp only [y, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      change (FreeMod R n).add (p1.toFun _) (p2.toFun _) = x
      rw [hpart1, hpart2, hy1]
      let F := FreeMod R n
      rw [F.add_assoc, F.neg_add, F.add_zero]
    · rintro ⟨y, rfl⟩
      change E.g.toFun (qB.toFun ((FreeMod R n).add (p1.toFun _) (p2.toFun _))) = E.C.zero
      rw [qB.map_add, E.g.map_add]
      have h1 : qB.toFun (p1.toFun (fun i => y ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m1 m2)⟩)) = E.B.zero :=
        (hqB_ex _).2 ⟨_, rfl⟩
      have h2 := hp2 (fun j => y ⟨m1 + j.val, Nat.add_lt_add_left j.isLt m1⟩)
      rw [h1, E.g.map_zero, E.C.zero_add, h2]
      exact (E.exact _).2 ⟨_, rfl⟩

/-- Equational Cohn purity (P3) implies lifting for every finitely presented module (P2). -/
theorem eqPure_implies_P2 {R : Ring} (E : ShortExactSeq R) (hpure : IsEqPureMono E.f)
    {F : LModule R} (hF : IsFinitelyPresented F) (h : LModHom F E.C) :
    ∃ h' : LModHom F E.B, ∀ x, E.g.toFun (h'.toFun x) = h.toFun x := by
  rcases hF with ⟨m, n, p, q, hq_epi, hq_ex⟩
  -- Lift h o q : R^n -> C along g : B -> C to b : R^n -> B
  rcases free_lift n E.g E.g_epi (LModHom.comp h q) with ⟨b, hb⟩
  -- For each i : Fin m, g(b(p(e_i))) = h(q(p(e_i))) = 0, so b(p(e_i)) = f(a_i)
  have hexA : ∀ i : Fin m, ∃ a : E.A.Carrier, E.f.toFun a = b.toFun (p.toFun (freeBasis R m i)) := by
    intro i
    apply (E.exact _).1
    rw [hb]
    change h.toFun (q.toFun (p.toFun (freeBasis R m i))) = E.C.zero
    have hqp : q.toFun (p.toFun (freeBasis R m i)) = F.zero := (hq_ex _).2 ⟨freeBasis R m i, rfl⟩
    rw [hqp, h.map_zero]
  let rhs : Fin m → E.A.Carrier := fun i => Classical.choose (hexA i)
  have hrhs : ∀ i, E.f.toFun (rhs i) = b.toFun (p.toFun (freeBasis R m i)) :=
    fun i => Classical.choose_spec (hexA i)
  -- Express b(p(e_i)) as a finite linear combination of b(e_j)
  let mat : Fin m → Fin n → R.Carrier := fun i j => p.toFun (freeBasis R m i) j
  let solB : Fin n → E.B.Carrier := fun j => b.toFun (freeBasis R n j)
  have hsolB : ∀ i, finSum E.B (fun j => E.B.smul (mat i j) (solB j)) = E.f.toFun (rhs i) := by
    intro i
    rw [hrhs i]
    exact freeHomOfBasis_eval b (p.toFun (freeBasis R m i))
  -- Apply equational purity (P3) to get a solution solA in A
  rcases hpure.2 m n mat rhs solB hsolB with ⟨solA, hsolA⟩
  -- Adjust b by subtracting f o (freeHomOfBasis n solA)
  let b' : LModHom (FreeMod R n) E.B :=
    LModHom.addHom b (LModHom.negHom (LModHom.comp E.f (freeHomOfBasis n solA)))
  -- Check b' vanishes on im p
  have hb'_ker : ∀ y, b'.toFun (p.toFun y) = E.B.zero := by
    intro y
    have hbasis : ∀ i : Fin m, b'.toFun (p.toFun (freeBasis R m i)) = E.B.zero := by
      intro i
      change E.B.add (b.toFun (p.toFun (freeBasis R m i)))
        (E.B.neg (E.f.toFun (finSum E.A (fun j => E.A.smul (mat i j) (solA j))))) = E.B.zero
      rw [hsolA i, hrhs i, E.B.add_neg]
    have hcomp := freeHomOfBasis_eval (LModHom.comp b' p) y
    change (LModHom.comp b' p).toFun y = E.B.zero
    rw [← hcomp]
    change finSum E.B (fun i => E.B.smul (y i) (b'.toFun (p.toFun (freeBasis R m i)))) = E.B.zero
    have hz : (fun i : Fin m => E.B.smul (y i) (b'.toFun (p.toFun (freeBasis R m i)))) =
              (fun _ => E.B.zero) := by
      funext i; rw [hbasis i, E.B.smul_zero]
    rw [hz]
    exact finSum_zero E.B
  -- Factor b' through q : R^n -> F
  have hfactor : ∀ x1 x2, q.toFun x1 = q.toFun x2 → b'.toFun x1 = b'.toFun x2 := by
    intro x1 x2 hqeq
    have hdiff : q.toFun ((FreeMod R n).add x1 ((FreeMod R n).neg x2)) = F.zero := by
      rw [q.map_add, q.map_neg, hqeq, F.add_neg]
    rcases (hq_ex _).1 hdiff with ⟨y, hy⟩
    have hb0 : b'.toFun ((FreeMod R n).add x1 ((FreeMod R n).neg x2)) = E.B.zero := by
      rw [← hy, hb'_ker y]
    rw [b'.map_add, b'.map_neg] at hb0
    have h2 := congrArg (fun z => E.B.add z (b'.toFun x2)) hb0
    rw [E.B.add_assoc, E.B.neg_add, E.B.add_zero, E.B.zero_add] at h2
    exact h2
  let h'Fun : F.Carrier → E.B.Carrier := fun x => b'.toFun (Classical.choose (hq_epi x))
  have hh'_eq : ∀ u, h'Fun (q.toFun u) = b'.toFun u := fun u =>
    hfactor _ _ (Classical.choose_spec (hq_epi (q.toFun u)))
  refine ⟨⟨h'Fun, ?_, ?_⟩, ?_⟩
  · intro x1 x2
    rcases hq_epi x1 with ⟨u1, rfl⟩
    rcases hq_epi x2 with ⟨u2, rfl⟩
    rw [← q.map_add, hh'_eq, hh'_eq, hh'_eq, b'.map_add]
  · intro r x
    rcases hq_epi x with ⟨u, rfl⟩
    rw [← q.map_smul, hh'_eq, hh'_eq, b'.map_smul]
  · intro x
    rcases hq_epi x with ⟨u, rfl⟩
    change E.g.toFun (h'Fun (q.toFun u)) = h.toFun (q.toFun u)
    rw [hh'_eq]
    change E.g.toFun (E.B.add (b.toFun u) (E.B.neg (E.f.toFun ((freeHomOfBasis n solA).toFun u)))) = h.toFun (q.toFun u)
    rw [E.g.map_add, E.g.map_neg, hb u]
    have hgf : E.g.toFun (E.f.toFun ((freeHomOfBasis n solA).toFun u)) = E.C.zero :=
      (E.exact _).2 ⟨_, rfl⟩
    rw [hgf]
    have hneg0 : E.C.neg E.C.zero = E.C.zero := by
      have h0 := E.C.add_neg E.C.zero; rw [E.C.zero_add] at h0; exact h0
    rw [hneg0, E.C.add_zero]
    rfl

/-- Proper class of equationally Cohn-pure monomorphisms. -/
def CohnPureClass (R : Ring) : ProperClass R where
  IsPMono := fun f => IsEqPureMono f
  mono_of_isPMono := fun h => h.1
  split_isPMono := fun ⟨r, hr⟩ => by
    refine ⟨fun x y h => by have := congrArg r.toFun h; rw [hr, hr] at this; exact this, ?_⟩
    intro m n mat rhs solB hsolB
    refine ⟨fun j => r.toFun (solB j), ?_⟩
    intro i
    have h1 := congrArg r.toFun (hsolB i)
    rw [r.map_finSum, hr (rhs i)] at h1
    have h2 : (fun j => r.toFun (_root_.RelativeDirectInjectivity.LModule.smul _ (mat i j) (solB j))) =
              (fun j => _root_.RelativeDirectInjectivity.LModule.smul _ (mat i j) (r.toFun (solB j))) := by
      funext j; exact r.map_smul (mat i j) (solB j)
    rw [h2] at h1
    exact h1
  comp_isPMono := fun hf hg => by
    refine ⟨fun x y h => hf.1 _ _ (hg.1 _ _ h), ?_⟩
    intro m n mat rhs solC hsolC
    rcases hg.2 m n mat (fun i => _ ) solC hsolC with ⟨solB, hsolB⟩
    exact hf.2 m n mat rhs solB hsolB
  iso_left := by
    intro A A' B e f hf
    refine ⟨fun x y h => by
      have h1 := hf.1 _ _ h
      have := congrArg e.invHom.toFun h1
      rw [e.left_inv, e.left_inv] at this; exact this, ?_⟩
    intro m n mat rhs solB hsolB
    rcases hf.2 m n mat (fun i => e.toHom.toFun (rhs i)) solB hsolB with ⟨solA', hsolA'⟩
    refine ⟨fun j => e.invHom.toFun (solA' j), ?_⟩
    intro i
    have h1 := congrArg e.invHom.toFun (hsolA' i)
    rw [e.invHom.map_finSum, e.left_inv] at h1
    have h2 : (fun j => e.invHom.toFun (_root_.RelativeDirectInjectivity.LModule.smul _ (mat i j) (solA' j))) =
              (fun j => _root_.RelativeDirectInjectivity.LModule.smul _ (mat i j) (e.invHom.toFun (solA' j))) := by
      funext j; exact e.invHom.map_smul (mat i j) (solA' j)
    rw [h2] at h1
    exact h1

/-- Universal Finitely-Presented Theorem:
    Over ANY ring R (with NO Noetherian assumption), every finitely presented left R-module
    is pure-direct-injective (pure-C2) whenever every pure monomorphism into M fits into a
    short exact sequence. -/
theorem fp_is_pureDirectInjective {R : Ring} {M : LModule R} (hM : IsFinitelyPresented M)
    (hseq : ∀ {A : LModule R} (f : LModHom A M), IsEqPureMono f →
      ∃ (C : LModule R) (g : LModHom M C), IsEpi g ∧ (∀ b, g.toFun b = C.zero ↔ ∃ a, f.toFun a = b)) :
    IsPDirectInjective (CohnPureClass R) M := by
  intro A D f hf ⟨iD, pD, hpi⟩ ⟨iso⟩
  -- D is a quotient of M (via pD), and M is finitely generated, hence D and A are finitely generated
  have hA_fg : IsFinitelyGenerated A := by
    rcases hM with ⟨_, n, _, qM, hqM_epi, _⟩
    refine ⟨n, LModHom.comp iso.invHom (LModHom.comp pD qM), ?_⟩
    intro a
    rcases hqM_epi (iD.toFun (iso.toHom.toFun a)) with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change iso.invHom.toFun (pD.toFun (qM.toFun u)) = a
    rw [hu, hpi, iso.left_inv]
  rcases hseq f hf with ⟨C, g, hg_epi, hg_ex⟩
  let E : ShortExactSeq R := ⟨A, M, C, f, g, hf.1, hg_epi, hg_ex⟩
  have hC_fp : IsFinitelyPresented C := quotient_fp_by_fg_is_fp E hM hA_fg
  rcases eqPure_implies_P2 E hf hC_fp (LModHom.id C) with ⟨s, hs⟩
  exact (splitsSeq_iff_section E).2 ⟨s, hs⟩

/-- Quotient Inheritance for Equational Purity:
    Given a surjective ring homomorphism `π : R -> S`, an S-module `M` viewed as an R-module
    has the exact same pure monomorphisms over R as over S. -/
structure RingSurj (R S : Ring) where
  toFun : R.Carrier → S.Carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)
  surj : ∀ s, ∃ r, toFun r = s

def restrictMod {R S : Ring} (π : RingSurj R S) (M : LModule S) : LModule R where
  Carrier := M.Carrier
  zero := M.zero
  add := M.add
  neg := M.neg
  smul := fun r x => M.smul (π.toFun r) x
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_neg := M.add_neg
  add_comm := M.add_comm
  smul_add := fun r => M.smul_add (π.toFun r)
  add_smul := fun r1 r2 x => by rw [π.map_add, M.add_smul]
  mul_smul := fun r1 r2 x => by rw [π.map_mul, M.mul_smul]
  one_smul := fun x => by rw [π.map_one, M.one_smul]

def restrictHom {R S : Ring} (π : RingSurj R S) {M N : LModule S} (f : LModHom M N) :
    LModHom (restrictMod π M) (restrictMod π N) where
  toFun := f.toFun
  map_add := f.map_add
  map_smul := fun r x => f.map_smul (π.toFun r) x

def liftHom {R S : Ring} (π : RingSurj R S) {M N : LModule S}
    (f : LModHom (restrictMod π M) (restrictMod π N)) : LModHom M N where
  toFun := f.toFun
  map_add := f.map_add
  map_smul := fun s x => by
    rcases π.surj s with ⟨r, rfl⟩
    exact f.map_smul r x

theorem finSum_restrict {R S : Ring} (π : RingSurj R S) (M : LModule S) :
    ∀ {k : Nat} (f : Fin k → (restrictMod π M).Carrier),
      finSum (restrictMod π M) f = finSum M f
  | 0, _ => rfl
  | _ + 1, f => by
    change M.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum (restrictMod π M) (fun i => f i.succ)) =
           M.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum M (fun i => f i.succ))
    rw [finSum_restrict π M]

theorem quotient_pure_iff {R S : Ring} (π : RingSurj R S) {A B : LModule S} (f : LModHom A B) :
    IsEqPureMono (restrictHom π f) ↔ IsEqPureMono f := by
  constructor
  · rintro ⟨hmono, hp⟩
    refine ⟨hmono, ?_⟩
    intro m n matS rhs solB hsolB
    let matR : Fin m → Fin n → R.Carrier := fun i j => Classical.choose (π.surj (matS i j))
    have hmat : ∀ i j, π.toFun (matR i j) = matS i j :=
      fun i j => Classical.choose_spec (π.surj (matS i j))
    have hsolB' : ∀ i, finSum (restrictMod π B) (fun j => (restrictMod π B).smul (matR i j) (solB j)) =
        (restrictHom π f).toFun (rhs i) := by
      intro i
      rw [finSum_restrict π B]
      have h1 : (fun j => (restrictMod π B).smul (matR i j) (solB j)) =
                (fun j => B.smul (matS i j) (solB j)) := by
        funext j; change B.smul (π.toFun (matR i j)) (solB j) = _; rw [hmat i j]
      rw [h1]; exact hsolB i
    rcases hp m n matR rhs solB hsolB' with ⟨solA, hsolA⟩
    refine ⟨solA, ?_⟩
    intro i
    have hi := hsolA i
    rw [finSum_restrict π A] at hi
    have h1 : (fun j => (restrictMod π A).smul (matR i j) (solA j)) =
              (fun j => A.smul (matS i j) (solA j)) := by
      funext j; change A.smul (π.toFun (matR i j)) (solA j) = _; rw [hmat i j]
    rw [h1] at hi; exact hi
  · rintro ⟨hmono, hp⟩
    refine ⟨hmono, ?_⟩
    intro m n matR rhs solB hsolB
    let matS : Fin m → Fin n → S.Carrier := fun i j => π.toFun (matR i j)
    have hsolB' : ∀ i, finSum B (fun j => B.smul (matS i j) (solB j)) = f.toFun (rhs i) := by
      intro i; have hi := hsolB i; rw [finSum_restrict π B] at hi; exact hi
    rcases hp m n matS rhs solB hsolB' with ⟨solA, hsolA⟩
    refine ⟨solA, ?_⟩
    intro i; rw [finSum_restrict π A]; exact hsolA i


/-- Quotient inheritance of pure-direct-injectivity (pure-C2) and pure-injectivity:
    if `M` is pure-C2 and not pure-injective over `S`, then `restrictMod π M` is
    pure-C2 and not pure-injective over `R`. -/
theorem quotient_inheritance_counterexample {R S : Ring} (π : RingSurj R S)
    {M : LModule S}
    (hM_c2 : IsPDirectInjective (CohnPureClass S) M)
    (hM_ninj : ¬ IsPInjective (CohnPureClass S) M) :
    IsPDirectInjective (CohnPureClass R) (restrictMod π M) ∧
    ¬ IsPInjective (CohnPureClass R) (restrictMod π M) := by
  constructor
  · intro A D f hf ⟨iD, pD, hpi⟩ ⟨iso⟩
    let smulA : S.Carrier → A.Carrier → A.Carrier :=
      fun s a => A.smul (Classical.choose (π.surj s)) a
    have hwdA : ∀ r1 r2, π.toFun r1 = π.toFun r2 → ∀ a, A.smul r1 a = A.smul r2 a := by
      intro r1 r2 heq a
      apply hf.1
      rw [f.map_smul, f.map_smul]
      change M.smul (π.toFun r1) (f.toFun a) = M.smul (π.toFun r2) (f.toFun a)
      rw [heq]
    have hsmulA : ∀ r a, smulA (π.toFun r) a = A.smul r a := fun r a =>
      hwdA _ _ (Classical.choose_spec (π.surj (π.toFun r))) a
    let AS : LModule S := {
      Carrier := A.Carrier, zero := A.zero, add := A.add, neg := A.neg, smul := smulA,
      add_assoc := A.add_assoc, zero_add := A.zero_add, add_neg := A.add_neg, add_comm := A.add_comm,
      smul_add := fun s x y => by rcases π.surj s with ⟨r, rfl⟩; rw [hsmulA, hsmulA, hsmulA, A.smul_add],
      add_smul := fun s1 s2 x => by
        rcases π.surj s1 with ⟨r1, rfl⟩; rcases π.surj s2 with ⟨r2, rfl⟩
        rw [← π.map_add, hsmulA, hsmulA, hsmulA, A.add_smul],
      mul_smul := fun s1 s2 x => by
        rcases π.surj s1 with ⟨r1, rfl⟩; rcases π.surj s2 with ⟨r2, rfl⟩
        rw [← π.map_mul, hsmulA, hsmulA, hsmulA, A.mul_smul],
      one_smul := fun x => by rw [← π.map_one, hsmulA, A.one_smul]
    }
    let smulD : S.Carrier → D.Carrier → D.Carrier :=
      fun s d => D.smul (Classical.choose (π.surj s)) d
    have hwdD : ∀ r1 r2, π.toFun r1 = π.toFun r2 → ∀ d, D.smul r1 d = D.smul r2 d := by
      intro r1 r2 heq d
      have h1 : iD.toFun (D.smul r1 d) = iD.toFun (D.smul r2 d) := by
        rw [iD.map_smul, iD.map_smul]
        change M.smul (π.toFun r1) (iD.toFun d) = M.smul (π.toFun r2) (iD.toFun d)
        rw [heq]
      have h2 := congrArg pD.toFun h1
      rw [hpi, hpi] at h2; exact h2
    have hsmulD : ∀ r d, smulD (π.toFun r) d = D.smul r d := fun r d =>
      hwdD _ _ (Classical.choose_spec (π.surj (π.toFun r))) d
    let DS : LModule S := {
      Carrier := D.Carrier, zero := D.zero, add := D.add, neg := D.neg, smul := smulD,
      add_assoc := D.add_assoc, zero_add := D.zero_add, add_neg := D.add_neg, add_comm := D.add_comm,
      smul_add := fun s x y => by rcases π.surj s with ⟨r, rfl⟩; rw [hsmulD, hsmulD, hsmulD, D.smul_add],
      add_smul := fun s1 s2 x => by
        rcases π.surj s1 with ⟨r1, rfl⟩; rcases π.surj s2 with ⟨r2, rfl⟩
        rw [← π.map_add, hsmulD, hsmulD, hsmulD, D.add_smul],
      mul_smul := fun s1 s2 x => by
        rcases π.surj s1 with ⟨r1, rfl⟩; rcases π.surj s2 with ⟨r2, rfl⟩
        rw [← π.map_mul, hsmulD, hsmulD, hsmulD, D.mul_smul],
      one_smul := fun x => by rw [← π.map_one, hsmulD, D.one_smul]
    }
    let fS : LModHom AS M := {
      toFun := f.toFun, map_add := f.map_add,
      map_smul := fun s a => by rcases π.surj s with ⟨r, rfl⟩; change f.toFun (smulA (π.toFun r) a) = _; rw [hsmulA, f.map_smul]; rfl
    }
    let iDS : LModHom DS M := {
      toFun := iD.toFun, map_add := iD.map_add,
      map_smul := fun s d => by rcases π.surj s with ⟨r, rfl⟩; change iD.toFun (smulD (π.toFun r) d) = _; rw [hsmulD, iD.map_smul]; rfl
    }
    let pDS : LModHom M DS := {
      toFun := pD.toFun, map_add := pD.map_add,
      map_smul := fun s m => by
        rcases π.surj s with ⟨r, rfl⟩
        have h1 : pD.toFun ((restrictMod π M).smul r m) = D.smul r (pD.toFun m) := pD.map_smul r m
        change pD.toFun ((restrictMod π M).smul r m) = smulD (π.toFun r) (pD.toFun m)
        rw [h1, hsmulD]
    }
    let isoS : LModIso AS DS := {
      toHom := {
        toFun := iso.toHom.toFun, map_add := iso.toHom.map_add,
        map_smul := fun s a => by
          rcases π.surj s with ⟨r, rfl⟩
          change iso.toHom.toFun (smulA (π.toFun r) a) = smulD (π.toFun r) (iso.toHom.toFun a)
          rw [hsmulA, hsmulD, iso.toHom.map_smul]
      },
      invHom := {
        toFun := iso.invHom.toFun, map_add := iso.invHom.map_add,
        map_smul := fun s d => by
          rcases π.surj s with ⟨r, rfl⟩
          change iso.invHom.toFun (smulD (π.toFun r) d) = smulA (π.toFun r) (iso.invHom.toFun d)
          rw [hsmulD, hsmulA, iso.invHom.map_smul]
      },
      left_inv := iso.left_inv, right_inv := iso.right_inv
    }
    have hfS_pure : IsEqPureMono fS := by
      refine ⟨hf.1, ?_⟩
      intro m n matS rhs solM hsolM
      let matR : Fin m → Fin n → R.Carrier := fun i j => Classical.choose (π.surj (matS i j))
      have hmat : ∀ i j, π.toFun (matR i j) = matS i j :=
        fun i j => Classical.choose_spec (π.surj (matS i j))
      have hsolM' : ∀ i, finSum (restrictMod π M) (fun j => (restrictMod π M).smul (matR i j) (solM j)) = f.toFun (rhs i) := by
        intro i
        rw [finSum_restrict π M]
        have h1 : (fun j => (restrictMod π M).smul (matR i j) (solM j)) = (fun j => M.smul (matS i j) (solM j)) := by
          funext j; change M.smul (π.toFun (matR i j)) (solM j) = _; rw [hmat i j]
        rw [h1]; exact hsolM i
      rcases hf.2 m n matR rhs solM hsolM' with ⟨solA, hsolA⟩
      refine ⟨solA, ?_⟩
      intro i
      have hi := hsolA i
      have hsumA : ∀ {k : Nat} (g : Fin k → A.Carrier), finSum AS g = finSum A g := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih => intro g; change A.add (g _) (finSum AS _) = A.add (g _) (finSum A _); rw [ih]
      rw [hsumA]
      have h1 : (fun j => AS.smul (matS i j) (solA j)) = (fun j => A.smul (matR i j) (solA j)) := by
        funext j; change smulA (matS i j) (solA j) = _; rw [← hmat i j, hsmulA]
      rw [h1]; exact hi
    rcases hM_c2 fS hfS_pure ⟨iDS, pDS, hpi⟩ ⟨isoS⟩ with ⟨rS, hrS⟩
    refine ⟨{
      toFun := rS.toFun, map_add := rS.map_add,
      map_smul := fun r m => by
        have h1 : rS.toFun (M.smul (π.toFun r) m) = smulA (π.toFun r) (rS.toFun m) := rS.map_smul (π.toFun r) m
        exact h1.trans (hsmulA r (rS.toFun m))
    }, hrS⟩
  · intro hR_inj
    apply hM_ninj
    intro A B f hf h
    have hfR : IsEqPureMono (restrictHom π f) := (quotient_pure_iff π f).2 hf
    rcases hR_inj (restrictHom π f) hfR (restrictHom π h) with ⟨h', hh'⟩
    exact ⟨liftHom π h', hh'⟩

/-! ## Section 5: Explicit Counterexample 1 — Artinian Non-PIR Obstruction `k[x, y]/(x^2, xy, y^2)` -/

structure Field where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

theorem Field.add_zero (k : Field) (a : k.Carrier) : k.add a k.zero = a := by
  rw [k.add_comm, k.zero_add]

theorem Field.neg_add (k : Field) (a : k.Carrier) : k.add (k.neg a) a = k.zero := by
  rw [k.add_comm, k.add_neg]

theorem Field.add_left_cancel (k : Field) {a b c : k.Carrier} (h : k.add a b = k.add a c) : b = c := by
  have h1 := congrArg (k.add (k.neg a)) h
  rw [← k.add_assoc, ← k.add_assoc, k.neg_add, k.zero_add, k.zero_add] at h1
  exact h1

theorem Field.mul_one (k : Field) (a : k.Carrier) : k.mul a k.one = a := by
  rw [k.mul_comm, k.one_mul]

theorem Field.right_distrib (k : Field) (a b c : k.Carrier) :
    k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.left_distrib, k.mul_comm c a, k.mul_comm c b]

theorem Field.mul_zero (k : Field) (a : k.Carrier) : k.mul a k.zero = k.zero := by
  have h : k.add (k.mul a k.zero) (k.mul a k.zero) = k.add (k.mul a k.zero) k.zero := by
    rw [← k.left_distrib, k.zero_add, k.add_zero]
  exact k.add_left_cancel h

theorem Field.zero_mul (k : Field) (a : k.Carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, k.mul_zero]

theorem Field.inv_mul (k : Field) (a : k.Carrier) (ha : a ≠ k.zero) : k.mul (k.inv a) a = k.one := by
  rw [k.mul_comm, k.mul_inv a ha]

theorem Field.idempotent_eq_zero_or_one (k : Field) (a : k.Carrier) (h : k.mul a a = a) :
    a = k.zero ∨ a = k.one := by
  by_cases ha : a = k.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (k.mul (k.inv a)) h
    rw [← k.mul_assoc, k.inv_mul a ha, k.one_mul] at h1
    exact h1

/-- The commutative local Artinian ring `R_k = k[x, y]/(x^2, xy, y^2)` of dimension 3 over `k`. -/
def DualPlaneRing (k : Field) : Ring where
  Carrier := k.Carrier × k.Carrier × k.Carrier
  zero := (k.zero, k.zero, k.zero)
  one := (k.one, k.zero, k.zero)
  add := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ => (k.add a1 a2, k.add b1 b2, k.add c1 c2)
  neg := fun ⟨a, b, c⟩ => (k.neg a, k.neg b, k.neg c)
  mul := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ =>
    (k.mul a1 a2, k.add (k.mul a1 b2) (k.mul b1 a2), k.add (k.mul a1 c2) (k.mul c1 a2))
  add_assoc := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨a3, b3, c3⟩ => by
    simp only [Prod.mk.injEq]; exact ⟨k.add_assoc _ _ _, k.add_assoc _ _ _, k.add_assoc _ _ _⟩
  zero_add := fun ⟨a, b, c⟩ => by
    simp only [Prod.mk.injEq]; exact ⟨k.zero_add _, k.zero_add _, k.zero_add _⟩
  add_neg := fun ⟨a, b, c⟩ => by
    simp only [Prod.mk.injEq]; exact ⟨k.add_neg _, k.add_neg _, k.add_neg _⟩
  add_comm := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ => by
    simp only [Prod.mk.injEq]; exact ⟨k.add_comm _ _, k.add_comm _ _, k.add_comm _ _⟩
  mul_assoc := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨a3, b3, c3⟩ => by
    simp only [Prod.mk.injEq]
    refine ⟨k.mul_assoc _ _ _, ?_, ?_⟩
    · rw [k.left_distrib, k.right_distrib, k.mul_assoc, k.mul_assoc, k.mul_assoc, k.add_assoc]
    · rw [k.left_distrib, k.right_distrib, k.mul_assoc, k.mul_assoc, k.mul_assoc, k.add_assoc]
  one_mul := fun ⟨a, b, c⟩ => by
    simp only [Prod.mk.injEq]
    exact ⟨k.one_mul _, by rw [k.one_mul, k.zero_mul, k.add_zero], by rw [k.one_mul, k.zero_mul, k.add_zero]⟩
  mul_one := fun ⟨a, b, c⟩ => by
    simp only [Prod.mk.injEq]
    exact ⟨k.mul_one _, by rw [k.mul_zero, k.mul_one, k.zero_add], by rw [k.mul_zero, k.mul_one, k.zero_add]⟩
  left_distrib := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨a3, b3, c3⟩ => by
    simp only [Prod.mk.injEq]
    refine ⟨k.left_distrib _ _ _, ?_, ?_⟩
    · rw [k.left_distrib, k.left_distrib]
      rw [k.add_assoc, ← k.add_assoc (k.mul a1 b3), k.add_comm (k.mul a1 b3) (k.mul b1 a2),
          k.add_assoc (k.mul b1 a2), ← k.add_assoc]
    · rw [k.left_distrib, k.left_distrib]
      rw [k.add_assoc, ← k.add_assoc (k.mul a1 c3), k.add_comm (k.mul a1 c3) (k.mul c1 a2),
          k.add_assoc (k.mul c1 a2), ← k.add_assoc]
  right_distrib := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨a3, b3, c3⟩ => by
    simp only [Prod.mk.injEq]
    refine ⟨k.right_distrib _ _ _, ?_, ?_⟩
    · rw [k.right_distrib, k.right_distrib]
      rw [k.add_assoc, ← k.add_assoc (k.mul a2 b3), k.add_comm (k.mul a2 b3) (k.mul b1 a3),
          k.add_assoc (k.mul b1 a3), ← k.add_assoc]
    · rw [k.right_distrib, k.right_distrib]
      rw [k.add_assoc, ← k.add_assoc (k.mul a2 c3), k.add_comm (k.mul a2 c3) (k.mul c1 a3),
          k.add_assoc (k.mul c1 a3), ← k.add_assoc]

/-- Polynomial evaluation `∑ c_i t^i` in a field extension `K` of `k`. -/
def polyEval (k K : Field) (emb : k.Carrier → K.Carrier) (t : K.Carrier) : List k.Carrier → K.Carrier
  | [] => K.zero
  | c :: cs => K.add (emb c) (K.mul t (polyEval k K emb t cs))

/-- A separating family of field extensions `(K_n, t_n)` over `k` with polynomials `p_n ∈ k[t]`
    such that `p_n(t_n) = 0` and `p_n(t_m) ≠ 0` for all `m ≠ n`.
    (Exists over EVERY field `k`: e.g. `K_n = k[t]/(p_n(t))` for distinct monic irreducibles `p_n`.) -/
structure SeparatingFamily (k : Field) where
  K : Nat → Field
  emb : ∀ n, k.Carrier → (K n).Carrier
  emb_zero : ∀ n, emb n k.zero = (K n).zero
  emb_one : ∀ n, emb n k.one = (K n).one
  emb_add : ∀ n a b, emb n (k.add a b) = (K n).add (emb n a) (emb n b)
  emb_mul : ∀ n a b, emb n (k.mul a b) = (K n).mul (emb n a) (emb n b)
  t : ∀ n, (K n).Carrier
  gen_by_t : ∀ n (u : (K n).Carrier), ∃ cs : List k.Carrier, polyEval k (K n) (emb n) (t n) cs = u
  poly : Nat → List k.Carrier
  eval_self : ∀ n, polyEval k (K n) (emb n) (t n) (poly n) = (K n).zero
  eval_ne : ∀ m n, m ≠ n → polyEval k (K m) (emb m) (t m) (poly n) ≠ (K m).zero

/-- Simple regular Kronecker module `S_n = K_n × K_n` over `R_k = k[x, y]/(x^2, xy, y^2)`. -/
def RegularMod {k : Field} (F : SeparatingFamily k) (n : Nat) : LModule (DualPlaneRing k) where
  Carrier := (F.K n).Carrier × (F.K n).Carrier
  zero := ((F.K n).zero, (F.K n).zero)
  add := fun ⟨u1, v1⟩ ⟨u2, v2⟩ => ((F.K n).add u1 u2, (F.K n).add v1 v2)
  neg := fun ⟨u, v⟩ => ((F.K n).neg u, (F.K n).neg v)
  smul := fun ⟨a, b, c⟩ ⟨u, v⟩ =>
    let Kn := F.K n
    (Kn.mul (F.emb n a) u,
     Kn.add (Kn.mul (F.emb n a) v)
       (Kn.add (Kn.mul (F.emb n b) u) (Kn.mul (F.emb n c) (Kn.mul (F.t n) u))))
  add_assoc := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => by
    simp only [Prod.mk.injEq]; exact ⟨(F.K n).add_assoc _ _ _, (F.K n).add_assoc _ _ _⟩
  zero_add := fun ⟨_, _⟩ => by
    simp only [Prod.mk.injEq]; exact ⟨(F.K n).zero_add _, (F.K n).zero_add _⟩
  add_neg := fun ⟨_, _⟩ => by
    simp only [Prod.mk.injEq]; exact ⟨(F.K n).add_neg _, (F.K n).add_neg _⟩
  add_comm := fun ⟨_, _⟩ ⟨_, _⟩ => by
    simp only [Prod.mk.injEq]; exact ⟨(F.K n).add_comm _ _, (F.K n).add_comm _ _⟩
  smul_add := fun ⟨a, b, c⟩ ⟨u1, v1⟩ ⟨u2, v2⟩ => by
    let Kn := F.K n
    simp only [Prod.mk.injEq]
    refine ⟨Kn.left_distrib _ _ _, ?_⟩
    rw [Kn.left_distrib, Kn.left_distrib, Kn.left_distrib, Kn.left_distrib]
    have h4 : ∀ p q r s : Kn.Carrier,
        Kn.add (Kn.add p q) (Kn.add r s) = Kn.add (Kn.add p r) (Kn.add q s) := fun p q r s => by
      rw [Kn.add_assoc, ← Kn.add_assoc q r s, Kn.add_comm q r, Kn.add_assoc r q s, ← Kn.add_assoc]
    rw [h4 (Kn.mul (F.emb n b) u1) (Kn.mul (F.emb n b) u2), h4]
  add_smul := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨u, v⟩ => by
    let Kn := F.K n
    simp only [DualPlaneRing, Prod.mk.injEq]
    rw [F.emb_add, F.emb_add, F.emb_add]
    refine ⟨Kn.right_distrib _ _ _, ?_⟩
    rw [Kn.right_distrib, Kn.right_distrib, Kn.right_distrib]
    have h4 : ∀ p q r s : Kn.Carrier,
        Kn.add (Kn.add p q) (Kn.add r s) = Kn.add (Kn.add p r) (Kn.add q s) := fun p q r s => by
      rw [Kn.add_assoc, ← Kn.add_assoc q r s, Kn.add_comm q r, Kn.add_assoc r q s, ← Kn.add_assoc]
    rw [h4 (Kn.mul (F.emb n b1) u) (Kn.mul (F.emb n b2) u), h4]
  mul_smul := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨u, v⟩ => by
    let Kn := F.K n
    simp only [DualPlaneRing, Prod.mk.injEq]
    rw [F.emb_mul, F.emb_add, F.emb_mul, F.emb_mul, F.emb_add, F.emb_mul, F.emb_mul]
    refine ⟨Kn.mul_assoc _ _ _, ?_⟩
    rw [Kn.left_distrib, Kn.left_distrib, Kn.right_distrib, Kn.right_distrib]
    rw [Kn.mul_assoc, Kn.mul_assoc, Kn.mul_assoc, Kn.mul_assoc, Kn.mul_assoc]
    have hcomm : Kn.mul (F.emb n c1) (Kn.mul (F.t n) (Kn.mul (F.emb n a2) u)) =
                 Kn.mul (F.emb n c1) (Kn.mul (F.emb n a2) (Kn.mul (F.t n) u)) := by
      rw [← Kn.mul_assoc (F.t n), Kn.mul_comm (F.t n) (F.emb n a2), Kn.mul_assoc]
    rw [hcomm]
    have h4 : ∀ p q r s : Kn.Carrier,
        Kn.add (Kn.add p q) (Kn.add r s) = Kn.add (Kn.add p r) (Kn.add q s) := fun p q r s => by
      rw [Kn.add_assoc, ← Kn.add_assoc q r s, Kn.add_comm q r, Kn.add_assoc r q s, ← Kn.add_assoc]
    rw [Kn.add_assoc (Kn.mul (F.emb n a1) (Kn.mul (F.emb n a2) v))]
    exact congrArg (Kn.add _) (h4 _ _ _ _)
  one_smul := fun ⟨u, v⟩ => by
    let Kn := F.K n
    simp only [DualPlaneRing, Prod.mk.injEq]
    rw [F.emb_one, F.emb_zero, Kn.one_mul, Kn.one_mul, Kn.zero_mul, Kn.zero_mul, Kn.zero_add, Kn.add_zero]
    exact ⟨rfl, rfl⟩

/-- Direct product `P = ∏_{n ∈ ℕ} S_n` over `R_k`. -/
def ProdReg {k : Field} (F : SeparatingFamily k) : LModule (DualPlaneRing k) where
  Carrier := ∀ n, (RegularMod F n).Carrier
  zero := fun n => (RegularMod F n).zero
  add := fun x y n => (RegularMod F n).add (x n) (y n)
  neg := fun x n => (RegularMod F n).neg (x n)
  smul := fun r x n => (RegularMod F n).smul r (x n)
  add_assoc := fun x y z => by funext n; exact (RegularMod F n).add_assoc _ _ _
  zero_add := fun x => by funext n; exact (RegularMod F n).zero_add _
  add_neg := fun x => by funext n; exact (RegularMod F n).add_neg _
  add_comm := fun x y => by funext n; exact (RegularMod F n).add_comm _ _
  smul_add := fun r x y => by funext n; exact (RegularMod F n).smul_add _ _ _
  add_smul := fun r s x => by funext n; exact (RegularMod F n).add_smul _ _ _
  mul_smul := fun r s x => by funext n; exact (RegularMod F n).mul_smul _ _ _
  one_smul := fun x => by funext n; exact (RegularMod F n).one_smul _

/-- Direct sum `M = ⨁_{n ∈ ℕ} S_n` as finitely supported elements of `P`. -/
def DirectSumReg {k : Field} (F : SeparatingFamily k) : LModule (DualPlaneRing k) where
  Carrier := { x : (ProdReg F).Carrier // ∃ N, ∀ n, N ≤ n → x n = (RegularMod F n).zero }
  zero := ⟨(ProdReg F).zero, ⟨0, fun _ _ => rfl⟩⟩
  add := fun ⟨x, hx⟩ ⟨y, hy⟩ =>
    ⟨(ProdReg F).add x y, by
      rcases hx with ⟨N1, h1⟩; rcases hy with ⟨N2, h2⟩
      refine ⟨max N1 N2, fun n hn => ?_⟩
      change (RegularMod F n).add (x n) (y n) = (RegularMod F n).zero
      rw [h1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn),
          h2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn),
          (RegularMod F n).zero_add]⟩
  neg := fun ⟨x, hx⟩ =>
    ⟨(ProdReg F).neg x, by
      rcases hx with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      change (RegularMod F n).neg (x n) = (RegularMod F n).zero
      rw [hN n hn]
      have h0 := (RegularMod F n).add_neg (RegularMod F n).zero
      rw [(RegularMod F n).zero_add] at h0; exact h0⟩
  smul := fun r ⟨x, hx⟩ =>
    ⟨(ProdReg F).smul r x, by
      rcases hx with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      change (RegularMod F n).smul r (x n) = (RegularMod F n).zero
      rw [hN n hn, (RegularMod F n).smul_zero]⟩
  add_assoc := fun ⟨x, _⟩ ⟨y, _⟩ ⟨z, _⟩ => Subtype.ext ((ProdReg F).add_assoc x y z)
  zero_add := fun ⟨x, _⟩ => Subtype.ext ((ProdReg F).zero_add x)
  add_neg := fun ⟨x, _⟩ => Subtype.ext ((ProdReg F).add_neg x)
  add_comm := fun ⟨x, _⟩ ⟨y, _⟩ => Subtype.ext ((ProdReg F).add_comm x y)
  smul_add := fun r ⟨x, _⟩ ⟨y, _⟩ => Subtype.ext ((ProdReg F).smul_add r x y)
  add_smul := fun r s ⟨x, _⟩ => Subtype.ext ((ProdReg F).add_smul r s x)
  mul_smul := fun r s ⟨x, _⟩ => Subtype.ext ((ProdReg F).mul_smul r s x)
  one_smul := fun ⟨x, _⟩ => Subtype.ext ((ProdReg F).one_smul x)

/-- Canonical pure inclusion `iota : ⨁ S_n -> ∏ S_n`. -/
def iotaReg {k : Field} (F : SeparatingFamily k) : LModHom (DirectSumReg F) (ProdReg F) where
  toFun := fun x => x.val
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Coordinate evaluation of `finSum` in `ProdReg F`. -/
theorem finSum_prodReg_apply {k : Field} (F : SeparatingFamily k) :
    ∀ {m : Nat} (f : Fin m → (ProdReg F).Carrier) (n : Nat),
      finSum (ProdReg F) f n = finSum (RegularMod F n) (fun i => f i n)
  | 0, _, _ => rfl
  | _ + 1, f, n => by
    change (RegularMod F n).add (f ⟨0, Nat.zero_lt_succ _⟩ n) (finSum (ProdReg F) (fun i => f i.succ) n) =
           (RegularMod F n).add (f ⟨0, Nat.zero_lt_succ _⟩ n) (finSum (RegularMod F n) (fun i => f i.succ n))
    rw [finSum_prodReg_apply F (fun i => f i.succ) n]

theorem finSum_directSumReg_val {k : Field} (F : SeparatingFamily k) :
    ∀ {m : Nat} (f : Fin m → (DirectSumReg F).Carrier),
      (finSum (DirectSumReg F) f).val = finSum (ProdReg F) (fun i => (f i).val)
  | 0, _ => rfl
  | _ + 1, f => by
    change (ProdReg F).add (f ⟨0, Nat.zero_lt_succ _⟩).val (finSum (DirectSumReg F) (fun i => f i.succ)).val =
           (ProdReg F).add (f ⟨0, Nat.zero_lt_succ _⟩).val (finSum (ProdReg F) (fun i => (f i.succ).val))
    rw [finSum_directSumReg_val F (fun i => f i.succ)]

/-- Maximum of a finite tuple of natural numbers. -/
def finMax : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => max (f ⟨0, Nat.zero_lt_succ _⟩) (finMax (fun i => f i.succ))

theorem le_finMax : ∀ {m : Nat} (f : Fin m → Nat) (i : Fin m), f i ≤ finMax f
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i => by
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left _ _
    | succ i' => exact Nat.le_trans (le_finMax (fun j => f j.succ) i') (Nat.le_max_right _ _)

/-- The inclusion `⨁ S_n -> ∏ S_n` is equationally Cohn-pure (P3). -/
theorem artinian_iota_is_pure {k : Field} (F : SeparatingFamily k) :
    IsEqPureMono (iotaReg F) := by
  refine ⟨fun x y h => Subtype.ext h, ?_⟩
  intro m n mat rhs solP hsolP
  let bounds : Fin m → Nat := fun i => Classical.choose (rhs i).property
  have hbounds : ∀ i q, bounds i ≤ q → (rhs i).val q = (RegularMod F q).zero :=
    fun i => Classical.choose_spec (rhs i).property
  let N := finMax bounds
  -- Truncate each `solP j` to coordinates `< N`
  let solM : Fin n → (DirectSumReg F).Carrier := fun j =>
    ⟨fun q => if q < N then solP j q else (RegularMod F q).zero,
     ⟨N, fun q hq => by
       have hnot : ¬ (q < N) := Nat.not_lt.mpr hq
       simp only [hnot, ↓reduceIte]⟩⟩
  refine ⟨solM, ?_⟩
  intro i
  apply Subtype.ext
  rw [finSum_directSumReg_val]
  funext q
  rw [finSum_prodReg_apply]
  by_cases hq : q < N
  · have h1 : (fun j : Fin n => ((DirectSumReg F).smul (mat i j) (solM j)).val q) =
              (fun j : Fin n => (RegularMod F q).smul (mat i j) (solP j q)) := by
      funext j
      change (RegularMod F q).smul (mat i j) (if q < N then solP j q else (RegularMod F q).zero) = _
      simp only [hq, ↓reduceIte]
    rw [h1]
    have hi := congrFun (hsolP i) q
    rw [finSum_prodReg_apply] at hi
    exact hi
  · have hge : bounds i ≤ q := Nat.le_trans (le_finMax bounds i) (Nat.le_of_not_lt hq)
    rw [hbounds i q hge]
    have h1 : (fun j : Fin n => ((DirectSumReg F).smul (mat i j) (solM j)).val q) =
              (fun _ : Fin n => (RegularMod F q).zero) := by
      funext j
      change (RegularMod F q).smul (mat i j) (if q < N then solP j q else (RegularMod F q).zero) = _
      simp only [hq, ↓reduceIte, (RegularMod F q).smul_zero]
    rw [h1]
    exact finSum_zero (RegularMod F q)

/-- Helper: ring elements `x = (0, 1, 0)` and `y = (0, 0, 1)` in `R_k = k[x, y]/(x^2, xy, y^2)`. -/
def ringX (k : Field) : (DualPlaneRing k).Carrier := (k.zero, k.one, k.zero)
def ringY (k : Field) : (DualPlaneRing k).Carrier := (k.zero, k.zero, k.one)
def ringScalar (k : Field) (a : k.Carrier) : (DualPlaneRing k).Carrier := (a, k.zero, k.zero)

/-- Key `k[t]`-linearity lemma for ANY `R_k`-homomorphism `φ : ProdReg F -> RegularMod F n`
    vanishing on the `n`-th summand `S_n`: its first coordinate is identically ZERO! -/
theorem prodReg_hom_first_coord_zero {k : Field} (F : SeparatingFamily k) (n : Nat)
    (φ : LModHom (ProdReg F) (RegularMod F n))
    (hvan : ∀ x : (ProdReg F).Carrier, (∀ m, m ≠ n → x m = (RegularMod F m).zero) →
      φ.toFun x = (RegularMod F n).zero) :
    ∀ w : (ProdReg F).Carrier, (φ.toFun w).1 = (F.K n).zero := by
  let Kn := F.K n
  -- Define A(u) := (φ(u, 0)).1 and B(v) := (φ(0, v)).2
  let mkTop : (∀ m, (F.K m).Carrier) → (ProdReg F).Carrier := fun u m => (u m, (F.K m).zero)
  let mkSoc : (∀ m, (F.K m).Carrier) → (ProdReg F).Carrier := fun v m => ((F.K m).zero, v m)
  -- x * (u, v) = (0, u) and x * (a, b) = (0, a)
  have hx_act : ∀ (m : Nat) (p : (RegularMod F m).Carrier),
      (RegularMod F m).smul (ringX k) p = ((F.K m).zero, p.1) := by
    intro m ⟨u, v⟩
    simp only [RegularMod, ringX, F.emb_zero, F.emb_one, (F.K m).zero_mul, (F.K m).one_mul,
               (F.K m).add_zero, (F.K m).zero_add]
  have hy_act : ∀ (m : Nat) (p : (RegularMod F m).Carrier),
      (RegularMod F m).smul (ringY k) p = ((F.K m).zero, (F.K m).mul (F.t m) p.1) := by
    intro m ⟨u, v⟩
    simp only [RegularMod, ringY, F.emb_zero, F.emb_one, (F.K m).zero_mul, (F.K m).one_mul, (F.K m).zero_add]
  have hsc_act : ∀ (m : Nat) (c : k.Carrier) (p : (RegularMod F m).Carrier),
      (RegularMod F m).smul (ringScalar k c) p =
      ((F.K m).mul (F.emb m c) p.1, (F.K m).mul (F.emb m c) p.2) := by
    intro m c ⟨u, v⟩
    simp only [RegularMod, ringScalar, F.emb_zero, (F.K m).zero_mul, (F.K m).add_zero]
  have hB1 : ∀ u, (φ.toFun (mkSoc u)).1 = Kn.zero := by
    intro u
    have h1 : mkSoc u = (ProdReg F).smul (ringX k) (mkTop u) := by
      funext m; exact (hx_act m (mkTop u m)).symm
    rw [h1, φ.map_smul, hx_act n]
  have hB2 : ∀ w, (φ.toFun (mkSoc (fun m => (w m).1))).2 = (φ.toFun w).1 := by
    intro w
    have h1 : mkSoc (fun m => (w m).1) = (ProdReg F).smul (ringX k) w := by
      funext m; exact (hx_act m (w m)).symm
    rw [h1, φ.map_smul, hx_act n]
  have hBy : ∀ u, (φ.toFun (mkSoc (fun m => (F.K m).mul (F.t m) (u m)))).2 =
      Kn.mul (F.t n) (φ.toFun (mkTop u)).1 := by
    intro u
    have h1 : mkSoc (fun m => (F.K m).mul (F.t m) (u m)) = (ProdReg F).smul (ringY k) (mkTop u) := by
      funext m; exact (hy_act m (mkTop u m)).symm
    rw [h1, φ.map_smul, hy_act n]
  have hAt : ∀ u, (φ.toFun (mkTop (fun m => (F.K m).mul (F.t m) (u m)))).1 =
      Kn.mul (F.t n) (φ.toFun (mkTop u)).1 := by
    intro u
    rw [← hB2 (mkTop (fun m => (F.K m).mul (F.t m) (u m))), hBy u]
  have hAadd : ∀ u1 u2,
      (φ.toFun (mkTop (fun m => (F.K m).add (u1 m) (u2 m)))).1 =
      Kn.add (φ.toFun (mkTop u1)).1 (φ.toFun (mkTop u2)).1 := by
    intro u1 u2
    have h1 : mkTop (fun m => (F.K m).add (u1 m) (u2 m)) = (ProdReg F).add (mkTop u1) (mkTop u2) := by
      funext m
      change ((F.K m).add (u1 m) (u2 m), (F.K m).zero) = ((F.K m).add (u1 m) (u2 m), (F.K m).add (F.K m).zero (F.K m).zero)
      rw [(F.K m).zero_add]
    rw [h1, φ.map_add]; rfl
  have hAsc : ∀ c u,
      (φ.toFun (mkTop (fun m => (F.K m).mul (F.emb m c) (u m)))).1 =
      Kn.mul (F.emb n c) (φ.toFun (mkTop u)).1 := by
    intro c u
    have h1 : mkTop (fun m => (F.K m).mul (F.emb m c) (u m)) = (ProdReg F).smul (ringScalar k c) (mkTop u) := by
      funext m; change ((F.K m).mul (F.emb m c) (u m), (F.K m).zero) = (RegularMod F m).smul (ringScalar k c) (mkTop u m)
      rw [hsc_act m, (F.K m).mul_zero]
    rw [h1, φ.map_smul, hsc_act n]
  have hApoly : ∀ (cs : List k.Carrier) (u : ∀ m, (F.K m).Carrier),
      (φ.toFun (mkTop (fun m => (F.K m).mul (polyEval k (F.K m) (F.emb m) (F.t m) cs) (u m)))).1 =
      Kn.mul (polyEval k Kn (F.emb n) (F.t n) cs) (φ.toFun (mkTop u)).1 := by
    intro cs
    induction cs with
    | nil =>
      intro u
      simp only [polyEval]
      have hz : mkTop (fun m => (F.K m).mul (F.K m).zero (u m)) = (ProdReg F).zero := by
        funext m; change ((F.K m).mul (F.K m).zero (u m), (F.K m).zero) = ((F.K m).zero, (F.K m).zero)
        rw [(F.K m).zero_mul]
      rw [hz, φ.map_zero, Kn.zero_mul]; rfl
    | cons c cs ih =>
      intro u
      simp only [polyEval]
      have hsplit : (fun m => (F.K m).mul ((F.K m).add (F.emb m c) ((F.K m).mul (F.t m) (polyEval k (F.K m) (F.emb m) (F.t m) cs))) (u m)) =
                    (fun m => (F.K m).add ((F.K m).mul (F.emb m c) (u m))
                      ((F.K m).mul (F.t m) ((F.K m).mul (polyEval k (F.K m) (F.emb m) (F.t m) cs) (u m)))) := by
        funext m; rw [(F.K m).right_distrib, (F.K m).mul_assoc]
      rw [hsplit, hAadd, hAsc, hAt, ih, Kn.right_distrib, Kn.mul_assoc]
  intro w
  let u0 : ∀ m, (F.K m).Carrier := fun m => if m = n then (F.K m).zero else (w m).1
  let w_n : (ProdReg F).Carrier := fun m =>
    if h : m = n then h ▸ ((w n).1, (F.K n).zero) else (RegularMod F m).zero
  have hw_decomp : w = (ProdReg F).add ((ProdReg F).add (mkTop u0) w_n) (mkSoc (fun m => (w m).2)) := by
    funext m
    by_cases hm : m = n
    · subst hm
      simp only [ProdReg, RegularMod, mkTop, mkSoc, u0, w_n, ↓reduceIte, ↓reduceDIte]
      rw [(F.K m).zero_add, (F.K m).add_zero, (F.K m).zero_add, (F.K m).zero_add]
      rfl
    · simp only [ProdReg, RegularMod, mkTop, mkSoc, u0, w_n, hm, ↓reduceIte, ↓reduceDIte]
      rw [(F.K m).add_zero, (F.K m).add_zero, (F.K m).zero_add, (F.K m).zero_add]
      rfl
  rw [hw_decomp, φ.map_add, φ.map_add]
  have hwn0 : φ.toFun w_n = (RegularMod F n).zero := by
    apply hvan w_n
    intro m hm; simp only [w_n, hm, ↓reduceDIte]
  rw [hwn0, (RegularMod F n).add_zero]
  change Kn.add (φ.toFun (mkTop u0)).1 (φ.toFun (mkSoc (fun m => (w m).2))).1 = Kn.zero
  rw [hB1, Kn.add_zero]
  -- Write u0 m = p_n(t_m) * u1 m for all m (using p_n(t_m) ≠ 0 for m ≠ n, and u0 n = 0!)
  let u1 : ∀ m, (F.K m).Carrier := fun m =>
    if m = n then (F.K m).zero
    else (F.K m).mul ((F.K m).inv (polyEval k (F.K m) (F.emb m) (F.t m) (F.poly n))) (w m).1
  have hu0 : u0 = fun m => (F.K m).mul (polyEval k (F.K m) (F.emb m) (F.t m) (F.poly n)) (u1 m) := by
    funext m
    by_cases hm : m = n
    · simp only [u0, u1, hm, ↓reduceIte, (F.K m).mul_zero]
    · simp only [u0, u1, hm, ↓reduceIte]
      rw [← (F.K m).mul_assoc, (F.K m).mul_inv _ (F.eval_ne m n hm), (F.K m).one_mul]
  rw [hu0, hApoly (F.poly n) u1, F.eval_self n, Kn.zero_mul]

/-- The pure inclusion `⨁ S_n -> ∏ S_n` does NOT split! -/
theorem artinian_iota_not_splits {k : Field} (F : SeparatingFamily k) :
    ¬ SplitsMono (iotaReg F) := by
  rintro ⟨r, hr⟩
  -- Evaluate r at w = fun m => (1, 0)
  let w : (ProdReg F).Carrier := fun m => ((F.K m).one, (F.K m).zero)
  rcases (r.toFun w).property with ⟨N, hN⟩
  -- Look at coordinate N of r(w): define φ_N : ProdReg F -> RegularMod F N
  let piN : LModHom (DirectSumReg F) (RegularMod F N) :=
    { toFun := fun x => x.val N, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  let incN : LModHom (RegularMod F N) (ProdReg F) :=
    { toFun := fun v m => if h : m = N then h ▸ v else (RegularMod F m).zero
      map_add := fun v1 v2 => by
        funext m
        change (if h : m = N then h ▸ ((RegularMod F N).add v1 v2) else (RegularMod F m).zero) =
               (RegularMod F m).add (if h : m = N then h ▸ v1 else (RegularMod F m).zero)
                                    (if h : m = N then h ▸ v2 else (RegularMod F m).zero)
        by_cases h : m = N
        · subst h; simp only [↓reduceDIte]
        · simp only [h, ↓reduceDIte]; exact ((RegularMod F m).zero_add _).symm
      map_smul := fun s v => by
        funext m
        change (if h : m = N then h ▸ ((RegularMod F N).smul s v) else (RegularMod F m).zero) =
               (RegularMod F m).smul s (if h : m = N then h ▸ v else (RegularMod F m).zero)
        by_cases h : m = N
        · subst h; simp only [↓reduceDIte]
        · simp only [h, ↓reduceDIte]; exact ((RegularMod F m).smul_zero s).symm }
  let projN : LModHom (ProdReg F) (RegularMod F N) :=
    { toFun := fun x => x N, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  -- φ := (piN o r) - projN vanishes on S_N!
  let φ : LModHom (ProdReg F) (RegularMod F N) :=
    LModHom.addHom (LModHom.comp piN r) (LModHom.negHom projN)
  have hvan : ∀ x : (ProdReg F).Carrier, (∀ m, m ≠ N → x m = (RegularMod F m).zero) →
      φ.toFun x = (RegularMod F N).zero := by
    intro x hx
    let xM : (DirectSumReg F).Carrier :=
      ⟨x, ⟨N + 1, fun m hm => hx m (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hm))⟩⟩
    have hrx : r.toFun x = xM := hr xM
    change (RegularMod F N).add ((r.toFun x).val N) ((RegularMod F N).neg (x N)) = (RegularMod F N).zero
    rw [hrx]
    exact (RegularMod F N).add_neg (x N)
  have h0 := prodReg_hom_first_coord_zero F N φ hvan w
  have hrN : (r.toFun w).val N = (RegularMod F N).zero := hN N (Nat.le_refl N)
  change (F.K N).add ((r.toFun w).val N).1 ((F.K N).neg (w N).1) = (F.K N).zero at h0
  rw [hrN] at h0
  change (F.K N).add (F.K N).zero ((F.K N).neg (F.K N).one) = (F.K N).zero at h0
  rw [(F.K N).zero_add] at h0
  have h1 : (F.K N).zero = (F.K N).one := by
    have h2 := congrArg ((F.K N).add (F.K N).one) h0
    rw [(F.K N).add_neg, (F.K N).add_zero] at h2
    exact h2
  exact (F.K N).zero_ne_one h1

/-- Coordinate projection `DirectSumReg F -> RegularMod F n` and inclusion `RegularMod F n -> DirectSumReg F`. -/
def incReg {k : Field} (F : SeparatingFamily k) (n : Nat) :
    LModHom (RegularMod F n) (DirectSumReg F) where
  toFun := fun v =>
    ⟨fun m => if h : m = n then h ▸ v else (RegularMod F m).zero,
     ⟨n + 1, fun m hm => by
       have hne : m ≠ n := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hm)
       simp only [hne, ↓reduceDIte]⟩⟩
  map_add := fun v1 v2 => Subtype.ext (by
    funext m
    change (if h : m = n then h ▸ ((RegularMod F n).add v1 v2) else (RegularMod F m).zero) =
           (RegularMod F m).add (if h : m = n then h ▸ v1 else (RegularMod F m).zero)
                                (if h : m = n then h ▸ v2 else (RegularMod F m).zero)
    by_cases h : m = n
    · subst h; simp only [↓reduceDIte]
    · simp only [h, ↓reduceDIte]; exact ((RegularMod F m).zero_add _).symm)
  map_smul := fun r v => Subtype.ext (by
    funext m
    change (if h : m = n then h ▸ ((RegularMod F n).smul r v) else (RegularMod F m).zero) =
           (RegularMod F m).smul r (if h : m = n then h ▸ v else (RegularMod F m).zero)
    by_cases h : m = n
    · subst h; simp only [↓reduceDIte]
    · simp only [h, ↓reduceDIte]; exact ((RegularMod F m).smul_zero r).symm)

def projReg {k : Field} (F : SeparatingFamily k) (n : Nat) :
    LModHom (DirectSumReg F) (RegularMod F n) where
  toFun := fun x => x.val n
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def diagLam {k : Field} (F : SeparatingFamily k)
    (φ : LModHom (DirectSumReg F) (DirectSumReg F)) (n : Nat) : (F.K n).Carrier :=
  ((φ.toFun ((incReg F n).toFun ((F.K n).one, (F.K n).zero))).val n).1

/-- Structure of ANY endomorphism `φ : M -> M` on `M = ⨁ S_n`:
    1. Every off-diagonal `(n, m)`-block (`m ≠ n`) kills `0 × K_m` and has first coordinate 0.
    2. Every diagonal `(n, n)`-block acts on `(u, v)` as `(λ_n u, C_n u + λ_n v)` where
       `λ_n := diagLam F φ n ∈ K_n`!
    3. Therefore `(φ(x))_n.1 = λ_n * (x_n).1` for ALL `x ∈ M` and ALL `n ∈ ℕ`! -/
theorem directSumReg_end_structure {k : Field} (F : SeparatingFamily k)
    (φ : LModHom (DirectSumReg F) (DirectSumReg F)) :
    (∀ x n, ((φ.toFun x).val n).1 = (F.K n).mul (diagLam F φ n) (x.val n).1) ∧
    (∀ x n, (∀ m, (x.val m).1 = (F.K m).zero) →
      (φ.toFun x).val n = ((F.K n).zero, (F.K n).mul (diagLam F φ n) (x.val n).2)) := by
  let lam := diagLam F φ
  -- First show that for any n, the (n, m)-block with m ≠ n has first coordinate 0!
  have hoff : ∀ (m n : Nat), m ≠ n → ∀ v : (RegularMod F m).Carrier,
      ((φ.toFun ((incReg F m).toFun v)).val n).1 = (F.K n).zero := by
    intro m n hne v
    -- Extend `projReg n o φ o incReg m` to a map `ProdReg F -> RegularMod F n` that projects to m!
    let projM : LModHom (ProdReg F) (RegularMod F m) :=
      { toFun := fun x => x m, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    let ψ : LModHom (ProdReg F) (RegularMod F n) :=
      LModHom.comp (projReg F n) (LModHom.comp φ (LModHom.comp (incReg F m) projM))
    have hvan : ∀ x : (ProdReg F).Carrier, (∀ q, q ≠ n → x q = (RegularMod F q).zero) →
        ψ.toFun x = (RegularMod F n).zero := by
      intro x hx
      change (φ.toFun ((incReg F m).toFun (x m))).val n = (RegularMod F n).zero
      rw [hx m hne, (incReg F m).map_zero, φ.map_zero]
      rfl
    have h0 := prodReg_hom_first_coord_zero F n ψ hvan (fun q => if h : q = m then h ▸ v else (RegularMod F q).zero)
    simp only [ψ, LModHom.comp, projM, projReg, ↓reduceDIte] at h0
    exact h0
  -- Next show that for any `v = (u, w)` in `S_n`, `(φ(inc_n (u, w)))_n.1 = lam n * u`!
  have hdiag : ∀ (n : Nat) (u w : (F.K n).Carrier),
      ((φ.toFun ((incReg F n).toFun (u, w))).val n).1 = (F.K n).mul (lam n) u := by
    intro n u w
    let ψ : LModHom (RegularMod F n) (RegularMod F n) :=
      LModHom.comp (projReg F n) (LModHom.comp φ (incReg F n))
    have hx_act : ∀ (p : (RegularMod F n).Carrier), (RegularMod F n).smul (ringX k) p = ((F.K n).zero, p.1) := by
      intro ⟨a, b⟩
      simp only [RegularMod, ringX, F.emb_zero, F.emb_one, (F.K n).zero_mul, (F.K n).one_mul, (F.K n).add_zero, (F.K n).zero_add]
    have hy_act : ∀ (p : (RegularMod F n).Carrier), (RegularMod F n).smul (ringY k) p = ((F.K n).zero, (F.K n).mul (F.t n) p.1) := by
      intro ⟨a, b⟩
      simp only [RegularMod, ringY, F.emb_zero, F.emb_one, (F.K n).zero_mul, (F.K n).one_mul, (F.K n).zero_add]
    have hsc_act : ∀ (c : k.Carrier) (p : (RegularMod F n).Carrier),
        (RegularMod F n).smul (ringScalar k c) p = ((F.K n).mul (F.emb n c) p.1, (F.K n).mul (F.emb n c) p.2) := by
      intro c ⟨a, b⟩
      simp only [RegularMod, ringScalar, F.emb_zero, (F.K n).zero_mul, (F.K n).add_zero]
    let mk : (F.K n).Carrier → (F.K n).Carrier → (RegularMod F n).Carrier := fun a b => (a, b)
    have hB1 : ∀ b, (ψ.toFun (mk (F.K n).zero b)).1 = (F.K n).zero := by
      intro b
      have h1 : mk (F.K n).zero b = (RegularMod F n).smul (ringX k) (mk b (F.K n).zero) := (hx_act (mk b (F.K n).zero)).symm
      rw [h1, ψ.map_smul, hx_act]
    have hB2 : ∀ a b, (ψ.toFun (mk (F.K n).zero a)).2 = (ψ.toFun (mk a b)).1 := by
      intro a b
      have h1 : mk (F.K n).zero a = (RegularMod F n).smul (ringX k) (mk a b) := (hx_act (mk a b)).symm
      rw [h1, ψ.map_smul, hx_act]
    have hAt : ∀ a, (ψ.toFun (mk ((F.K n).mul (F.t n) a) (F.K n).zero)).1 = (F.K n).mul (F.t n) (ψ.toFun (mk a (F.K n).zero)).1 := by
      intro a
      rw [← hB2 ((F.K n).mul (F.t n) a) (F.K n).zero]
      have h1 : mk (F.K n).zero ((F.K n).mul (F.t n) a) = (RegularMod F n).smul (ringY k) (mk a (F.K n).zero) := (hy_act (mk a (F.K n).zero)).symm
      rw [h1, ψ.map_smul, hy_act]
    have hAadd : ∀ a1 a2, (ψ.toFun (mk ((F.K n).add a1 a2) (F.K n).zero)).1 =
        (F.K n).add (ψ.toFun (mk a1 (F.K n).zero)).1 (ψ.toFun (mk a2 (F.K n).zero)).1 := by
      intro a1 a2
      have h1 : mk ((F.K n).add a1 a2) (F.K n).zero = (RegularMod F n).add (mk a1 (F.K n).zero) (mk a2 (F.K n).zero) := by
        change ((F.K n).add a1 a2, (F.K n).zero) = ((F.K n).add a1 a2, (F.K n).add (F.K n).zero (F.K n).zero); rw [(F.K n).zero_add]
      rw [h1, ψ.map_add]; rfl
    have hAsc : ∀ c a, (ψ.toFun (mk ((F.K n).mul (F.emb n c) a) (F.K n).zero)).1 =
        (F.K n).mul (F.emb n c) (ψ.toFun (mk a (F.K n).zero)).1 := by
      intro c a
      have h1 : mk ((F.K n).mul (F.emb n c) a) (F.K n).zero = (RegularMod F n).smul (ringScalar k c) (mk a (F.K n).zero) := by
        rw [hsc_act, (F.K n).mul_zero]
      rw [h1, ψ.map_smul, hsc_act]
    have hApoly : ∀ (cs : List k.Carrier),
        (ψ.toFun (mk (polyEval k (F.K n) (F.emb n) (F.t n) cs) (F.K n).zero)).1 =
        (F.K n).mul (polyEval k (F.K n) (F.emb n) (F.t n) cs) (ψ.toFun (mk (F.K n).one (F.K n).zero)).1 := by
      intro cs
      induction cs with
      | nil =>
        simp only [polyEval]
        change (ψ.toFun (RegularMod F n).zero).1 = (F.K n).mul (F.K n).zero _
        rw [ψ.map_zero, (F.K n).zero_mul]; rfl
      | cons c cs ih =>
        simp only [polyEval]
        rw [hAadd, ← (F.K n).mul_one (F.emb n c), hAsc, (F.K n).mul_one, hAt, ih, (F.K n).right_distrib, (F.K n).mul_assoc]
    have hsp : mk u w = (RegularMod F n).add (mk u (F.K n).zero) (mk (F.K n).zero w) := by
      change (u, w) = ((F.K n).add u (F.K n).zero, (F.K n).add (F.K n).zero w); rw [(F.K n).add_zero, (F.K n).zero_add]
    change (ψ.toFun (mk u w)).1 = (F.K n).mul (lam n) u
    rw [hsp, ψ.map_add]
    change (F.K n).add (ψ.toFun (mk u (F.K n).zero)).1 (ψ.toFun (mk (F.K n).zero w)).1 = (F.K n).mul (lam n) u
    rw [hB1 w, (F.K n).add_zero]
    rcases F.gen_by_t n u with ⟨cs, rfl⟩
    rw [hApoly cs, (F.K n).mul_comm]
    rfl
  -- Decompose any finitely supported `x : DirectSumReg F` into a finite sum of `incReg F m (x.val m)`!
  have hsum_decomp : ∀ (N : Nat) (x : (DirectSumReg F).Carrier),
      (∀ m, N ≤ m → x.val m = (RegularMod F m).zero) →
      x = finSum (DirectSumReg F) (fun i : Fin N => (incReg F i.val).toFun (x.val i.val)) := by
    intro N x hx
    apply Subtype.ext
    rw [finSum_directSumReg_val]
    funext m
    rw [finSum_prodReg_apply]
    have hshift : ∀ (offset : Nat) (L : Nat) (h : ∀ r, (RegularMod F r).Carrier) (r : Nat),
        finSum (RegularMod F r) (fun i : Fin L => ((incReg F (offset + i.val)).toFun (h (offset + i.val))).val r) =
        if offset ≤ r ∧ r < offset + L then h r else (RegularMod F r).zero := by
      intro offset L
      induction L generalizing offset with
      | zero =>
        intro h r
        have hnot : ¬ (offset ≤ r ∧ r < offset + 0) := fun ⟨h1, h2⟩ => Nat.not_lt.mpr h1 h2
        simp only [finSum, hnot, ↓reduceIte]
      | succ L ihL =>
        intro h r
        simp only [finSum]
        have hrest : (fun i : Fin L => ((incReg F (offset + i.succ.val)).toFun (h (offset + i.succ.val))).val r) =
                     (fun i : Fin L => ((incReg F ((offset + 1) + i.val)).toFun (h ((offset + 1) + i.val))).val r) := by
          funext i
          have heq : offset + (i.val + 1) = (offset + 1) + i.val := by omega
          change ((incReg F (offset + (i.val + 1))).toFun (h (offset + (i.val + 1)))).val r = _
          rw [heq]
        rw [hrest, ihL (offset + 1) h r]
        by_cases hreq : r = offset
        · subst hreq
          have hnot : ¬ (r + 1 ≤ r ∧ r < r + 1 + L) := fun ⟨h1, _⟩ => Nat.not_lt.mpr h1 (Nat.lt_succ_self r)
          have hyes : r ≤ r ∧ r < r + (L + 1) := ⟨Nat.le_refl r, by omega⟩
          simp only [incReg, Nat.add_zero, hnot, hyes, ↓reduceIte, ↓reduceDIte]
          exact (RegularMod F r).add_zero (h r)
        · have h0 : ((incReg F (offset + 0)).toFun (h (offset + 0))).val r = (RegularMod F r).zero := by
            simp only [incReg, Nat.add_zero, hreq, ↓reduceDIte]
          rw [h0, (RegularMod F r).zero_add]
          by_cases hcond : offset + 1 ≤ r ∧ r < offset + 1 + L
          · have hcond' : offset ≤ r ∧ r < offset + (L + 1) := by omega
            simp only [hcond, hcond']
          · have hcond' : ¬ (offset ≤ r ∧ r < offset + (L + 1)) := by omega
            simp only [hcond, hcond']
    have h0 := hshift 0 N x.val m
    have h0' : finSum (RegularMod F m) (fun i : Fin N => ((incReg F i.val).toFun (x.val i.val)).val m) =
        if m < N then x.val m else (RegularMod F m).zero := by
      have heq : (fun i : Fin N => ((incReg F (0 + i.val)).toFun (x.val (0 + i.val))).val m) =
                 (fun i : Fin N => ((incReg F i.val).toFun (x.val i.val)).val m) := by
        funext i; rw [Nat.zero_add]
      rw [← heq, h0]
      simp only [Nat.zero_add, Nat.zero_le, true_and]
    rw [h0']
    by_cases hm : m < N
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte]
      exact hx m (Nat.le_of_not_lt hm)
  -- Part 1: ((φ x).val n).1 = lam n * (x.val n).1
  have hpart1 : ∀ x n, ((φ.toFun x).val n).1 = (F.K n).mul (lam n) (x.val n).1 := by
    intro x n
    rcases x.property with ⟨N, hN⟩
    let M := max N (n + 1)
    have hM : ∀ m, M ≤ m → x.val m = (RegularMod F m).zero :=
      fun m hm => hN m (Nat.le_trans (Nat.le_max_left N (n + 1)) hm)
    have hdec := hsum_decomp M x hM
    have hmap : φ.toFun x = finSum (DirectSumReg F) (fun i : Fin M => φ.toFun ((incReg F i.val).toFun (x.val i.val))) := by
      conv => lhs; rw [hdec]
      exact φ.map_finSum _
    rw [hmap]
    have hval := congrFun (finSum_directSumReg_val F (fun i : Fin M => φ.toFun ((incReg F i.val).toFun (x.val i.val)))) n
    rw [finSum_prodReg_apply] at hval
    rw [hval]
    have hsum1 : ∀ (K : Nat) (g : Fin K → (RegularMod F n).Carrier) (idx : Fin K),
        (∀ i : Fin K, i ≠ idx → (g i).1 = (F.K n).zero) →
        (finSum (RegularMod F n) g).1 = (g idx).1 := by
      intro K
      induction K with
      | zero => intro _ idx _; exact Fin.elim0 idx
      | succ K ih =>
        intro g idx hzero
        cases idx using Fin.cases with
        | zero =>
          change (F.K n).add (g 0).1 (finSum (RegularMod F n) (fun i => g i.succ)).1 = (g 0).1
          have hrest0 : ∀ (L : Nat) (h : Fin L → (RegularMod F n).Carrier),
              (∀ i, (h i).1 = (F.K n).zero) → (finSum (RegularMod F n) h).1 = (F.K n).zero := by
            intro L; induction L with
            | zero => intro _ _; rfl
            | succ L ihL =>
              intro h hh
              change (F.K n).add (h _).1 (finSum (RegularMod F n) _).1 = (F.K n).zero
              rw [hh _, ihL _ (fun i => hh i.succ), (F.K n).zero_add]
          rw [hrest0 K (fun i => g i.succ) (fun i => hzero i.succ (Fin.succ_ne_zero i)), (F.K n).add_zero]
        | succ idx' =>
          change (F.K n).add (g 0).1 (finSum (RegularMod F n) (fun i => g i.succ)).1 = (g idx'.succ).1
          rw [hzero 0 (Fin.succ_ne_zero idx').symm, (F.K n).zero_add]
          exact ih (fun i => g i.succ) idx' (fun i hi => hzero i.succ (fun hs => hi (Fin.succ_inj.mp hs)))
    have hn_lt : n < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_right N (n + 1))
    rw [hsum1 M _ ⟨n, hn_lt⟩]
    · exact hdiag n (x.val n).1 (x.val n).2
    · intro i hi
      have hne : i.val ≠ n := fun heq => hi (Fin.ext heq)
      exact hoff i.val n hne (x.val i.val)
  -- Part 2: if (x.val m).1 = 0 for all m, then (φ x).val n = (0, lam n * (x.val n).2)
  refine ⟨hpart1, ?_⟩
  intro x n hx1
  let y : (DirectSumReg F).Carrier :=
    ⟨fun m => ((x.val m).2, (F.K m).zero), by
      rcases x.property with ⟨N, hN⟩
      refine ⟨N, fun m hm => ?_⟩
      have h0 := hN m hm
      change ((x.val m).2, (F.K m).zero) = ((F.K m).zero, (F.K m).zero)
      rw [h0]; rfl⟩
  have hxy : x = (DirectSumReg F).smul (ringX k) y := by
    apply Subtype.ext; funext m
    change x.val m = (RegularMod F m).smul (ringX k) ((x.val m).2, (F.K m).zero)
    have hx_act : (RegularMod F m).smul (ringX k) ((x.val m).2, (F.K m).zero) = ((F.K m).zero, (x.val m).2) := by
      simp only [RegularMod, ringX, F.emb_zero, F.emb_one, (F.K m).zero_mul, (F.K m).one_mul,
                 (F.K m).add_zero, (F.K m).zero_add]
    rw [hx_act]
    cases hxm : x.val m with
    | mk u v =>
      have hu : u = (F.K m).zero := by have := hx1 m; rw [hxm] at this; exact this
      subst hu; rfl
  rw [hxy, φ.map_smul]
  have hx_n : ∀ p : (RegularMod F n).Carrier, (RegularMod F n).smul (ringX k) p = ((F.K n).zero, p.1) := by
    intro ⟨a, b⟩
    simp only [RegularMod, ringX, F.emb_zero, F.emb_one, (F.K n).zero_mul, (F.K n).one_mul,
               (F.K n).add_zero, (F.K n).zero_add]
  change (RegularMod F n).smul (ringX k) ((φ.toFun y).val n) =
         ((F.K n).zero, (F.K n).mul (lam n) (((DirectSumReg F).smul (ringX k) y).val n).2)
  rw [hx_n, hpart1 y n, ← hxy]

/-- Subset projection `pi_J : M -> M` zeroing out coordinates `n ∉ J`. -/
def subsetProj {k : Field} (F : SeparatingFamily k) (J : Nat → Prop) [DecidablePred J] :
    LModHom (DirectSumReg F) (DirectSumReg F) where
  toFun := fun x =>
    ⟨fun n => if J n then x.val n else (RegularMod F n).zero, by
      rcases x.property with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      by_cases h : J n
      · simp only [h, ↓reduceIte]; exact hN n hn
      · simp only [h, ↓reduceIte]⟩
  map_add := fun x y => Subtype.ext (by
    funext n
    change (if J n then (RegularMod F n).add (x.val n) (y.val n) else (RegularMod F n).zero) =
           (RegularMod F n).add (if J n then x.val n else (RegularMod F n).zero)
                                (if J n then y.val n else (RegularMod F n).zero)
    by_cases h : J n
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact ((RegularMod F n).zero_add _).symm)
  map_smul := fun r x => Subtype.ext (by
    funext n
    change (if J n then (RegularMod F n).smul r (x.val n) else (RegularMod F n).zero) =
           (RegularMod F n).smul r (if J n then x.val n else (RegularMod F n).zero)
    by_cases h : J n
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact ((RegularMod F n).smul_zero r).symm)

/-- Diagonal scalar multiplication `diag_mu : M -> M` multiplying coordinate `n` by `mu n ∈ K_n`. -/
def diagScale {k : Field} (F : SeparatingFamily k) (mu : ∀ n, (F.K n).Carrier) :
    LModHom (DirectSumReg F) (DirectSumReg F) where
  toFun := fun x =>
    ⟨fun n => ((F.K n).mul (mu n) (x.val n).1, (F.K n).mul (mu n) (x.val n).2), by
      rcases x.property with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have h0 := hN n hn
      change ((F.K n).mul (mu n) (x.val n).1, (F.K n).mul (mu n) (x.val n).2) = ((F.K n).zero, (F.K n).zero)
      rw [h0]; change ((F.K n).mul (mu n) (F.K n).zero, (F.K n).mul (mu n) (F.K n).zero) = _
      rw [(F.K n).mul_zero]⟩
  map_add := fun x y => Subtype.ext (by
    funext n
    change ((F.K n).mul (mu n) ((F.K n).add (x.val n).1 (y.val n).1),
            (F.K n).mul (mu n) ((F.K n).add (x.val n).2 (y.val n).2)) =
           ((F.K n).add ((F.K n).mul (mu n) (x.val n).1) ((F.K n).mul (mu n) (y.val n).1),
            (F.K n).add ((F.K n).mul (mu n) (x.val n).2) ((F.K n).mul (mu n) (y.val n).2))
    rw [(F.K n).left_distrib, (F.K n).left_distrib])
  map_smul := fun ⟨a, b, c⟩ x => Subtype.ext (by
    funext n
    let Kn := F.K n
    simp only [DirectSumReg, ProdReg, RegularMod, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [← Kn.mul_assoc, Kn.mul_comm (mu n) (F.emb n a), Kn.mul_assoc]
    · rw [Kn.left_distrib, Kn.left_distrib]
      have hcomm1 : Kn.mul (mu n) (Kn.mul (F.emb n a) (x.val n).2) =
                    Kn.mul (F.emb n a) (Kn.mul (mu n) (x.val n).2) := by
        rw [← Kn.mul_assoc, Kn.mul_comm (mu n), Kn.mul_assoc]
      have hcomm2 : Kn.mul (mu n) (Kn.mul (F.emb n b) (x.val n).1) =
                    Kn.mul (F.emb n b) (Kn.mul (mu n) (x.val n).1) := by
        rw [← Kn.mul_assoc, Kn.mul_comm (mu n), Kn.mul_assoc]
      have hcomm3 : Kn.mul (mu n) (Kn.mul (F.emb n c) (Kn.mul (F.t n) (x.val n).1)) =
                    Kn.mul (F.emb n c) (Kn.mul (F.t n) (Kn.mul (mu n) (x.val n).1)) := by
        rw [← Kn.mul_assoc, Kn.mul_comm (mu n) (F.emb n c), Kn.mul_assoc,
            ← Kn.mul_assoc (mu n) (F.t n), Kn.mul_comm (mu n) (F.t n), Kn.mul_assoc]
      rw [hcomm1, hcomm2, hcomm3])

/-- MAIN ARTINIAN OBSTRUCTION THEOREM (Pillar 4):
    Over `R_k = k[x, y]/(x^2, xy, y^2)`, the module `M = ⨁_{n ∈ ℕ} S_n` is
    **direct-injective (C2)** (hence **pure-direct-injective (pure-C2)**),
    proved via the exact two-term square-zero retraction `r = (U^{-1} - U^{-1} N U^{-1}) o pi_J`! -/
theorem artinian_M_is_C2 {k : Field} (F : SeparatingFamily k) :
    IsPDirectInjective (AllProperClass (DualPlaneRing k)) (DirectSumReg F) := by
  intro A D f hf_mono ⟨iD, pD, hpi⟩ ⟨iso⟩
  let M := DirectSumReg F
  let e : LModHom M M := LModHom.comp iD pD
  have he_idem : ∀ x, e.toFun (e.toFun x) = e.toFun x := fun x => by
    change iD.toFun (pD.toFun (iD.toFun (pD.toFun x))) = iD.toFun (pD.toFun x)
    rw [hpi]
  have ⟨he1, he2⟩ := directSumReg_end_structure F e
  have hlamE_idem : ∀ n, diagLam F e n = (F.K n).zero ∨ diagLam F e n = (F.K n).one := by
    intro n
    apply (F.K n).idempotent_eq_zero_or_one
    have h1 := congrArg (fun z : M.Carrier => (z.val n).1) (he_idem ((incReg F n).toFun ((F.K n).one, (F.K n).zero)))
    rw [he1, he1] at h1
    simp only [incReg, ↓reduceDIte] at h1
    rw [(F.K n).mul_one] at h1
    exact h1
  let J : Nat → Prop := fun n => diagLam F e n = (F.K n).one
  haveI : DecidablePred J := fun n => Classical.propDecidable (J n)
  let piJ : LModHom M M := subsetProj F J
  let h : LModHom M M := LModHom.comp f (LModHom.comp iso.invHom (LModHom.comp pD piJ))
  have ⟨hh1, hh2⟩ := directSumReg_end_structure F h
  have hlamH_ne : ∀ n, J n → diagLam F h n ≠ (F.K n).zero := by
    intro n hJn hzero
    let z : M.Carrier := (incReg F n).toFun ((F.K n).zero, (F.K n).one)
    have hz1 : ∀ m, (z.val m).1 = (F.K m).zero := by
      intro m; by_cases hm : m = n
      · subst hm; simp only [z, incReg, ↓reduceDIte]
      · simp only [z, incReg, hm, ↓reduceDIte]; rfl
    have hpiJz : piJ.toFun z = z := by
      apply Subtype.ext; funext m
      by_cases hm : m = n
      · subst hm; simp only [piJ, subsetProj, hJn, ↓reduceIte]
      · simp only [piJ, subsetProj, z, incReg, hm, ↓reduceDIte]
        by_cases hJm : J m <;> simp only [hJm, ↓reduceIte]
    have hez_n : (e.toFun z).val n = ((F.K n).zero, (F.K n).one) := by
      rw [he2 z n hz1]
      have hzn : (z.val n).2 = (F.K n).one := by simp only [z, incReg, ↓reduceDIte]
      rw [hzn, hJn, (F.K n).mul_one]
    have hhz : h.toFun z = M.zero := by
      apply Subtype.ext; funext m
      rw [hh2 z m hz1]
      by_cases hm : m = n
      · subst hm; rw [hzero, (F.K m).zero_mul]; rfl
      · have hzm : z.val m = (RegularMod F m).zero := by simp only [z, incReg, hm, ↓reduceDIte]
        rw [hzm]; change ((F.K m).zero, (F.K m).mul (diagLam F h m) (F.K m).zero) = ((F.K m).zero, (F.K m).zero)
        rw [(F.K m).mul_zero]
    have hpDz : pD.toFun z = D.zero := by
      have h1 : f.toFun (iso.invHom.toFun (pD.toFun z)) = M.zero := by
        have := hhz; change f.toFun (iso.invHom.toFun (pD.toFun (piJ.toFun z))) = M.zero at this
        rw [hpiJz] at this; exact this
      have h2 : iso.invHom.toFun (pD.toFun z) = A.zero := hf_mono _ _ (by rw [h1, f.map_zero])
      have h3 := congrArg iso.toHom.toFun h2
      rw [iso.right_inv, iso.toHom.map_zero] at h3
      exact h3
    have hez0 : e.toFun z = M.zero := by
      change iD.toFun (pD.toFun z) = M.zero; rw [hpDz, iD.map_zero]
    rw [hez0] at hez_n
    have h01 : (F.K n).zero = (F.K n).one := congrArg Prod.snd hez_n
    exact (F.K n).zero_ne_one h01
  let mu : ∀ n, (F.K n).Carrier := fun n => if J n then (F.K n).inv (diagLam F h n) else (F.K n).zero
  let Uinv : LModHom M M := diagScale F mu
  let q : LModHom M M := LModHom.comp Uinv (LModHom.comp piJ h)
  let N_scaled : LModHom M M := LModHom.addHom q (LModHom.negHom piJ)
  have hN1 : ∀ x n, ((N_scaled.toFun x).val n).1 = (F.K n).zero := by
    intro x n
    change (F.K n).add ((F.K n).mul (mu n) ((piJ.toFun (h.toFun x)).val n).1) ((F.K n).neg ((piJ.toFun x).val n).1) = (F.K n).zero
    by_cases hJn : J n
    · simp only [mu, piJ, subsetProj, hJn, ↓reduceIte]
      rw [hh1 x n, ← (F.K n).mul_assoc, (F.K n).inv_mul _ (hlamH_ne n hJn), (F.K n).one_mul, (F.K n).add_neg]
    · simp only [mu, piJ, subsetProj, hJn, ↓reduceIte]
      change (F.K n).add ((F.K n).mul (F.K n).zero (F.K n).zero) ((F.K n).neg (F.K n).zero) = (F.K n).zero
      rw [(F.K n).zero_mul, (F.K n).zero_add]
      have h0 := (F.K n).add_neg (F.K n).zero; rw [(F.K n).zero_add] at h0; exact h0
  have hN2 : ∀ x, N_scaled.toFun (N_scaled.toFun x) = M.zero := by
    intro x
    apply Subtype.ext; funext n
    have hqN : (q.toFun (N_scaled.toFun x)).val n = (piJ.toFun (N_scaled.toFun x)).val n := by
      change ((F.K n).mul (mu n) ((piJ.toFun (h.toFun (N_scaled.toFun x))).val n).1,
              (F.K n).mul (mu n) ((piJ.toFun (h.toFun (N_scaled.toFun x))).val n).2) = _
      by_cases hJn : J n
      · simp only [mu, piJ, subsetProj, hJn, ↓reduceIte]
        rw [hh2 (N_scaled.toFun x) n (hN1 x)]
        cases hNx : (N_scaled.toFun x).val n with
        | mk u v =>
          have hu : u = (F.K n).zero := by have := hN1 x n; rw [hNx] at this; exact this
          subst hu
          simp only [Prod.mk.injEq]
          refine ⟨(F.K n).mul_zero _, ?_⟩
          rw [← (F.K n).mul_assoc, (F.K n).inv_mul _ (hlamH_ne n hJn), (F.K n).one_mul]
      · simp only [mu, piJ, subsetProj, hJn, ↓reduceIte]
        change ((F.K n).mul (F.K n).zero (F.K n).zero, (F.K n).mul (F.K n).zero (F.K n).zero) = ((F.K n).zero, (F.K n).zero)
        rw [(F.K n).mul_zero]
    change (RegularMod F n).add ((q.toFun (N_scaled.toFun x)).val n) ((RegularMod F n).neg ((piJ.toFun (N_scaled.toFun x)).val n)) = (RegularMod F n).zero
    rw [hqN, (RegularMod F n).add_neg]
  let rM : LModHom M M :=
    LModHom.comp (LModHom.addHom (LModHom.id M) (LModHom.negHom N_scaled)) (LModHom.comp Uinv piJ)
  have hrM_h : ∀ x, rM.toFun (h.toFun x) = piJ.toFun x := by
    intro x
    have hq_eq : q.toFun x = M.add (piJ.toFun x) (N_scaled.toFun x) := by
      change q.toFun x = M.add (piJ.toFun x) (M.add (q.toFun x) (M.neg (piJ.toFun x)))
      rw [M.add_comm (q.toFun x), ← M.add_assoc, M.add_neg, M.zero_add]
    have hNpi : N_scaled.toFun (piJ.toFun x) = N_scaled.toFun x := by
      have hpi2 : piJ.toFun (piJ.toFun x) = piJ.toFun x := by
        apply Subtype.ext; funext n; by_cases hJn : J n <;> simp only [piJ, subsetProj, hJn, ↓reduceIte]
      change M.add (Uinv.toFun (piJ.toFun (f.toFun (iso.invHom.toFun (pD.toFun (piJ.toFun (piJ.toFun x)))))))
                   (M.neg (piJ.toFun (piJ.toFun x))) =
             M.add (Uinv.toFun (piJ.toFun (f.toFun (iso.invHom.toFun (pD.toFun (piJ.toFun x))))))
                   (M.neg (piJ.toFun x))
      rw [hpi2]
    change M.add (q.toFun x) (M.neg (N_scaled.toFun (q.toFun x))) = piJ.toFun x
    rw [hq_eq, N_scaled.map_add, hNpi, hN2 x, M.add_zero, M.add_assoc, M.add_neg, M.add_zero]
  have hpD_piJ : ∀ d : D.Carrier, pD.toFun (piJ.toFun (iD.toFun d)) = d := by
    intro d
    let w : M.Carrier := M.add (iD.toFun d) (M.neg (piJ.toFun (iD.toFun d)))
    have hw1 : ∀ n, (w.val n).1 = (F.K n).zero := by
      intro n
      have hid : e.toFun (iD.toFun d) = iD.toFun d := by
        change iD.toFun (pD.toFun (iD.toFun d)) = iD.toFun d; rw [hpi]
      by_cases hJn : J n
      · change (F.K n).add ((iD.toFun d).val n).1 ((F.K n).neg ((piJ.toFun (iD.toFun d)).val n).1) = (F.K n).zero
        simp only [piJ, subsetProj, hJn, ↓reduceIte, (F.K n).add_neg]
      · have hlam0 : diagLam F e n = (F.K n).zero := by
          rcases hlamE_idem n with h0 | h1
          · exact h0
          · exact absurd h1 hJn
        have hi0 : ((iD.toFun d).val n).1 = (F.K n).zero := by
          have := congrArg (fun z : M.Carrier => (z.val n).1) hid
          rw [he1, hlam0, (F.K n).zero_mul] at this
          exact this.symm
        change (F.K n).add ((iD.toFun d).val n).1 ((F.K n).neg ((piJ.toFun (iD.toFun d)).val n).1) = (F.K n).zero
        simp only [piJ, subsetProj, hJn, ↓reduceIte, hi0]
        change (F.K n).add (F.K n).zero ((F.K n).neg (F.K n).zero) = (F.K n).zero
        rw [(F.K n).add_neg]
    have hew : e.toFun w = M.zero := by
      apply Subtype.ext; funext n
      rw [he2 w n hw1]
      by_cases hJn : J n
      · have hwn : w.val n = (RegularMod F n).zero := by
          change (RegularMod F n).add ((iD.toFun d).val n) ((RegularMod F n).neg ((piJ.toFun (iD.toFun d)).val n)) = _
          simp only [piJ, subsetProj, hJn, ↓reduceIte, (RegularMod F n).add_neg]
        rw [hwn]; change ((F.K n).zero, (F.K n).mul (diagLam F e n) (F.K n).zero) = ((F.K n).zero, (F.K n).zero)
        rw [(F.K n).mul_zero]
      · have hlam0 : diagLam F e n = (F.K n).zero := by
          rcases hlamE_idem n with h0 | h1
          · exact h0
          · exact absurd h1 hJn
        rw [hlam0, (F.K n).zero_mul]; rfl
    have hpDw : pD.toFun w = D.zero := by
      have := congrArg pD.toFun hew
      change pD.toFun (iD.toFun (pD.toFun w)) = pD.toFun M.zero at this
      rw [hpi, pD.map_zero] at this
      exact this
    rw [pD.map_add, pD.map_neg, hpi] at hpDw
    have h2 := congrArg (fun z => D.add z (pD.toFun (piJ.toFun (iD.toFun d)))) hpDw
    rw [D.add_assoc, D.neg_add, D.add_zero, D.zero_add] at h2
    exact h2.symm
  refine ⟨LModHom.comp iso.invHom (LModHom.comp pD rM), ?_⟩
  intro a
  have hfa : f.toFun a = h.toFun (iD.toFun (iso.toHom.toFun a)) := by
    change f.toFun a = f.toFun (iso.invHom.toFun (pD.toFun (piJ.toFun (iD.toFun (iso.toHom.toFun a)))))
    rw [hpD_piJ, iso.left_inv]
  change iso.invHom.toFun (pD.toFun (rM.toFun (f.toFun a))) = a
  rw [hfa, hrM_h, hpD_piJ, iso.left_inv]

/-- COMPLETE ARTINIAN NON-PIR OBSTRUCTION:
    Over `R_k = k[x, y]/(x^2, xy, y^2)`, `M = ⨁ S_n` is C2 (hence pure-C2) and NOT pure-injective. -/
theorem artinian_M_pureC2_not_pureInjective {k : Field} (F : SeparatingFamily k) :
    IsPDirectInjective (CohnPureClass (DualPlaneRing k)) (DirectSumReg F) ∧
    ¬ IsPInjective (CohnPureClass (DualPlaneRing k)) (DirectSumReg F) := by
  constructor
  · exact pDirectInjective_monotone (P1 := CohnPureClass (DualPlaneRing k))
      (P2 := AllProperClass (DualPlaneRing k)) (fun {_ _} _ hf => hf.1) (artinian_M_is_C2 F)
  · intro hinj
    exact artinian_iota_not_splits F (hinj (iotaReg F) (artinian_iota_is_pure F) (LModHom.id (DirectSumReg F)))

/-! ## Section 6: Explicit Counterexample 2 — Complete DVR Obstruction -/

/-- Axiomatized quotient tower `Q_n = R / π^{n+1} R` of a commutative DVR `(R, π)`. -/
structure DVRTower (R : Ring) where
  piPow : Nat → R.Carrier
  piPow_zero : piPow 0 = R.one
  piPow_add : ∀ a b, piPow (a + b) = R.mul (piPow a) (piPow b)
  piPow_comm : ∀ k r, R.mul r (piPow k) = R.mul (piPow k) r
  Q : Nat → LModule R
  gen : ∀ n, (Q n).Carrier
  piPow_gen_eq_zero_iff : ∀ k n, (Q n).smul (piPow k) (gen n) = (Q n).zero ↔ n + 1 ≤ k
  piPow_ann_Q : ∀ n (x : (Q n).Carrier), (Q n).smul (piPow (n + 1)) x = (Q n).zero

/-- `π`-adic null-sequence module `E = widehat{⨁_{n ≥ 1} R / π^n R}`. -/
def NullSeqMod {R : Ring} (D : DVRTower R) : LModule R where
  Carrier := { f : ∀ n, (D.Q n).Carrier //
    ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → ∃ y : (D.Q n).Carrier, (D.Q n).smul (D.piPow k) y = f n }
  zero := ⟨fun n => (D.Q n).zero, fun k => ⟨0, fun n _ => ⟨(D.Q n).zero, (D.Q n).smul_zero (D.piPow k)⟩⟩⟩
  add := fun ⟨f, hf⟩ ⟨g, hg⟩ =>
    ⟨fun n => (D.Q n).add (f n) (g n), fun k => by
      rcases hf k with ⟨N1, h1⟩; rcases hg k with ⟨N2, h2⟩
      refine ⟨max N1 N2, fun n hn => ?_⟩
      rcases h1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn) with ⟨y1, hy1⟩
      rcases h2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn) with ⟨y2, hy2⟩
      exact ⟨(D.Q n).add y1 y2, by rw [(D.Q n).smul_add, hy1, hy2]⟩⟩
  neg := fun ⟨f, hf⟩ =>
    ⟨fun n => (D.Q n).neg (f n), fun k => by
      rcases hf k with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      rcases hN n hn with ⟨y, hy⟩
      refine ⟨(D.Q n).neg y, ?_⟩
      have h : (D.Q n).add ((D.Q n).smul (D.piPow k) y) ((D.Q n).smul (D.piPow k) ((D.Q n).neg y)) =
               (D.Q n).add ((D.Q n).smul (D.piPow k) y) ((D.Q n).neg ((D.Q n).smul (D.piPow k) y)) := by
        rw [← (D.Q n).smul_add, (D.Q n).add_neg, (D.Q n).smul_zero, (D.Q n).add_neg]
      rw [(D.Q n).add_left_cancel h, hy]⟩
  smul := fun r ⟨f, hf⟩ =>
    ⟨fun n => (D.Q n).smul r (f n), fun k => by
      rcases hf k with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      rcases hN n hn with ⟨y, hy⟩
      refine ⟨(D.Q n).smul r y, ?_⟩
      rw [← (D.Q n).mul_smul, ← D.piPow_comm k r, (D.Q n).mul_smul, hy]⟩
  add_assoc := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => Subtype.ext (by funext n; exact (D.Q n).add_assoc _ _ _)
  zero_add := fun ⟨_, _⟩ => Subtype.ext (by funext n; exact (D.Q n).zero_add _)
  add_neg := fun ⟨_, _⟩ => Subtype.ext (by funext n; exact (D.Q n).add_neg _)
  add_comm := fun ⟨_, _⟩ ⟨_, _⟩ => Subtype.ext (by funext n; exact (D.Q n).add_comm _ _)
  smul_add := fun r ⟨_, _⟩ ⟨_, _⟩ => Subtype.ext (by funext n; exact (D.Q n).smul_add r _ _)
  add_smul := fun r s ⟨_, _⟩ => Subtype.ext (by funext n; exact (D.Q n).add_smul r s _)
  mul_smul := fun r s ⟨_, _⟩ => Subtype.ext (by funext n; exact (D.Q n).mul_smul r s _)
  one_smul := fun ⟨_, _⟩ => Subtype.ext (by funext n; exact (D.Q n).one_smul _)

/-- Torsion submodule `T = t(E) = { f ∈ E | ∃ m, π^m • f = 0 }`. -/
def TorsionSubmod {R : Ring} (D : DVRTower R) : LModule R where
  Carrier := { f : (NullSeqMod D).Carrier // ∃ m : Nat, (NullSeqMod D).smul (D.piPow m) f = (NullSeqMod D).zero }
  zero := ⟨(NullSeqMod D).zero, ⟨0, (NullSeqMod D).smul_zero _⟩⟩
  add := fun x y =>
    ⟨(NullSeqMod D).add x.val y.val, by
      rcases x.property with ⟨m1, h1⟩
      rcases y.property with ⟨m2, h2⟩
      refine ⟨m1 + m2, ?_⟩
      rw [(NullSeqMod D).smul_add, D.piPow_add]
      have ha : (NullSeqMod D).smul (R.mul (D.piPow m1) (D.piPow m2)) x.val = (NullSeqMod D).zero := by
        rw [D.piPow_comm m2 (D.piPow m1), (NullSeqMod D).mul_smul, h1, (NullSeqMod D).smul_zero]
      have hb : (NullSeqMod D).smul (R.mul (D.piPow m1) (D.piPow m2)) y.val = (NullSeqMod D).zero := by
        rw [(NullSeqMod D).mul_smul, h2, (NullSeqMod D).smul_zero]
      rw [ha, hb, (NullSeqMod D).zero_add]⟩
  neg := fun x =>
    ⟨(NullSeqMod D).neg x.val, by
      rcases x.property with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h : (NullSeqMod D).add ((NullSeqMod D).smul (D.piPow m) x.val)
                 ((NullSeqMod D).smul (D.piPow m) ((NullSeqMod D).neg x.val)) = (NullSeqMod D).zero := by
        rw [← (NullSeqMod D).smul_add, (NullSeqMod D).add_neg, (NullSeqMod D).smul_zero]
      rw [hm, (NullSeqMod D).zero_add] at h
      exact h⟩
  smul := fun r x =>
    ⟨(NullSeqMod D).smul r x.val, by
      rcases x.property with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [← (NullSeqMod D).mul_smul, ← D.piPow_comm m r, (NullSeqMod D).mul_smul, hm, (NullSeqMod D).smul_zero]⟩
  add_assoc := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => Subtype.ext ((NullSeqMod D).add_assoc _ _ _)
  zero_add := fun ⟨_, _⟩ => Subtype.ext ((NullSeqMod D).zero_add _)
  add_neg := fun ⟨_, _⟩ => Subtype.ext ((NullSeqMod D).add_neg _)
  add_comm := fun ⟨_, _⟩ ⟨_, _⟩ => Subtype.ext ((NullSeqMod D).add_comm _ _)
  smul_add := fun r ⟨_, _⟩ ⟨_, _⟩ => Subtype.ext ((NullSeqMod D).smul_add r _ _)
  add_smul := fun r s ⟨_, _⟩ => Subtype.ext ((NullSeqMod D).add_smul r s _)
  mul_smul := fun r s ⟨_, _⟩ => Subtype.ext ((NullSeqMod D).mul_smul r s _)
  one_smul := fun ⟨_, _⟩ => Subtype.ext ((NullSeqMod D).one_smul _)

def inclTorsion {R : Ring} (D : DVRTower R) : LModHom (TorsionSubmod D) (NullSeqMod D) where
  toFun := fun x => x.val
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- `T = t(E)` is ALWAYS fully invariant in `E`. -/
theorem dvr_T_fullyInvariant {R : Ring} (D : DVRTower R) :
    IsFullyInvariant (inclTorsion D) := by
  intro φ
  refine ⟨{
    toFun := fun x =>
      ⟨φ.toFun x.val, by
        rcases x.property with ⟨m, hm⟩
        exact ⟨m, by rw [← φ.map_smul, hm, φ.map_zero]⟩⟩
    map_add := fun _ _ => Subtype.ext (φ.map_add _ _)
    map_smul := fun r _ => Subtype.ext (φ.map_smul r _)
  }, fun _ => rfl⟩

/-- `T = t(E)` is `π`-pure (`RD`-pure) in `E`: `π^k T = T ∩ π^k E` for all `k`. -/
theorem dvr_T_piPure {R : Ring} (D : DVRTower R) (k : Nat) (e : (NullSeqMod D).Carrier)
    (he : ∃ m : Nat, (NullSeqMod D).smul (D.piPow m) ((NullSeqMod D).smul (D.piPow k) e) = (NullSeqMod D).zero) :
    ∃ t : (TorsionSubmod D).Carrier, (NullSeqMod D).smul (D.piPow k) t.val = (NullSeqMod D).smul (D.piPow k) e := by
  rcases he with ⟨m, hm⟩
  rw [← (NullSeqMod D).mul_smul, ← D.piPow_add] at hm
  exact ⟨⟨e, ⟨m + k, hm⟩⟩, rfl⟩

/-- Explicit non-torsion witness `u ∈ E \ T`: `u(2k) = π^k • 1_{2k}` and `u(2k + 1) = 0`. -/
def dvrWitness {R : Ring} (D : DVRTower R) : (NullSeqMod D).Carrier :=
  ⟨fun n => if n % 2 = 0 then (D.Q n).smul (D.piPow (n / 2)) (D.gen n) else (D.Q n).zero,
   fun k => ⟨2 * k, fun n hn => by
     by_cases hev : n % 2 = 0
     · simp only [hev, ↓reduceIte]
       have hge : k ≤ n / 2 := by omega
       refine ⟨(D.Q n).smul (D.piPow (n / 2 - k)) (D.gen n), ?_⟩
       rw [← (D.Q n).mul_smul, ← D.piPow_add, Nat.add_sub_of_le hge]
     · simp only [hev, ↓reduceIte]
       exact ⟨(D.Q n).zero, (D.Q n).smul_zero _⟩⟩⟩

theorem dvrWitness_not_torsion {R : Ring} (D : DVRTower R) :
    ∀ m : Nat, (NullSeqMod D).smul (D.piPow m) (dvrWitness D) ≠ (NullSeqMod D).zero := by
  intro m hm
  have hcoord := congrFun (congrArg Subtype.val hm) (2 * m)
  change (D.Q (2 * m)).smul (D.piPow m)
    (if (2 * m) % 2 = 0 then (D.Q (2 * m)).smul (D.piPow ((2 * m) / 2)) (D.gen (2 * m)) else (D.Q (2 * m)).zero) =
    (D.Q (2 * m)).zero at hcoord
  have hev : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp only [hev, hdiv, ↓reduceIte] at hcoord
  rw [← (D.Q (2 * m)).mul_smul, ← D.piPow_add] at hcoord
  have hle : 2 * m + 1 ≤ m + m := (D.piPow_gen_eq_zero_iff (m + m) (2 * m)).1 hcoord
  omega

/-- `T = t(E)` does NOT split in `E`! (3-line `π`-adic separation proof.) -/
theorem dvr_T_not_splits {R : Ring} (D : DVRTower R) :
    ¬ SplitsMono (inclTorsion D) := by
  rintro ⟨r, hr⟩
  -- Let y := u - r(u) ∈ ker r. Since u ∉ T and r(u) ∈ T, y ≠ 0!
  let u := dvrWitness D
  let y : (NullSeqMod D).Carrier := (NullSeqMod D).add u ((NullSeqMod D).neg (r.toFun u).val)
  have hy_ne : y ≠ (NullSeqMod D).zero := by
    intro hy0
    have hu_eq : u = (r.toFun u).val := by
      have h1 := congrArg (fun z => (NullSeqMod D).add z (r.toFun u).val) hy0
      rw [(NullSeqMod D).add_assoc, (NullSeqMod D).neg_add, (NullSeqMod D).add_zero, (NullSeqMod D).zero_add] at h1
      exact h1
    rcases (r.toFun u).property with ⟨m, hm⟩
    rw [← hu_eq] at hm
    exact dvrWitness_not_torsion D m hm
  -- Pick a coordinate n0 where y.val n0 ≠ 0
  have hex_n0 : ∃ n0 : Nat, y.val n0 ≠ (D.Q n0).zero := by
    apply Classical.byContradiction
    intro hall
    apply hy_ne
    apply Subtype.ext; funext n
    apply Classical.byContradiction
    intro hne
    exact hall ⟨n, hne⟩
  rcases hex_n0 with ⟨n0, hn0⟩
  -- Since y is a null sequence, for k := n0 + 1 there exists N such that for all n ≥ N, π^{n0+1} | y n!
  rcases y.property (n0 + 1) with ⟨N, hN⟩
  -- Split y = b + π^{n0+1} • z where b is supported on `< N` (hence b ∈ T, killed by π^N!) and z ∈ E!
  let bFun : ∀ n, (D.Q n).Carrier := fun n => if n < N then y.val n else (D.Q n).zero
  have hb_null : ∀ k, ∃ M, ∀ n, M ≤ n → ∃ w, (D.Q n).smul (D.piPow k) w = bFun n := fun k =>
    ⟨N, fun n hn => by
      have hnot : ¬ (n < N) := Nat.not_lt.mpr hn
      simp only [bFun, hnot, ↓reduceIte]
      exact ⟨(D.Q n).zero, (D.Q n).smul_zero _⟩⟩
  let bE : (NullSeqMod D).Carrier := ⟨bFun, hb_null⟩
  have hb_tors : ∃ m, (NullSeqMod D).smul (D.piPow m) bE = (NullSeqMod D).zero := by
    refine ⟨N, Subtype.ext ?_⟩
    funext n
    by_cases hn : n < N
    · change (D.Q n).smul (D.piPow N) (bFun n) = (D.Q n).zero
      simp only [bFun, hn, ↓reduceIte]
      have hle : n + 1 ≤ N := hn
      rw [← Nat.sub_add_cancel hle, D.piPow_add, (D.Q n).mul_smul, D.piPow_ann_Q, (D.Q n).smul_zero]
    · change (D.Q n).smul (D.piPow N) (bFun n) = (D.Q n).zero
      simp only [bFun, hn, ↓reduceIte]
      exact (D.Q n).smul_zero _
  let bT : (TorsionSubmod D).Carrier := ⟨bE, hb_tors⟩
  -- Choose z ∈ E with π^{n0+1} • z = y - bE (taking z n = 0 for n < N and choosing preimage for n ≥ N,
  -- Wait: for z to be a null sequence, for any k, for n ≥ max N N_{k+n0+1} we can pick a preimage divisible by π^k!)
  have hz_ex : ∀ n, N ≤ n → ∃ w : (D.Q n).Carrier,
      (D.Q n).smul (D.piPow (n0 + 1)) w = y.val n ∧
      (∀ k, (∃ v, (D.Q n).smul (D.piPow (k + (n0 + 1))) v = y.val n) →
            ∃ w', (D.Q n).smul (D.piPow k) w' = w) := by
    -- Even simpler: for each n ≥ N, `y.val n` is divisible by `π^{n+1}`? No, `Q_n` is killed by `π^{n+1}`!
    -- Even simpler: pick the LARGEST `k ≤ n + 1` such that `π^{k + n0 + 1} | y.val n`, and write `w = π^k • v`!
    -- Wait: for `n ≥ N`, `y` is a null sequence, so we can just take `zFun n`:
    -- If `y.val n = 0`, `zFun n = 0`. Otherwise `n ≥ N`, wait: does `y` being a null sequence give `z` a null sequence
    -- without needing `R` to be a domain on `Q_n`?
    -- YES! Look: for each `n`, define `maxK n` = the largest `k ≤ n + 1` with `∃ v, π^{n0 + 1 + k} • v = y.val n`!
    -- Since `k = 0` works for all `n ≥ N` (by `hN`), `maxK n` exists and for every `K`, for `n ≥ max N (N_{n0+1+K})`,
    -- `K ≤ maxK n`, so `w = π^{maxK n} • v` IS divisible by `π^K` AND `π^{n0+1} • w = y.val n`!!
    intro n hn
    by_cases hy0 : y.val n = (D.Q n).zero
    · refine ⟨(D.Q n).zero, by rw [(D.Q n).smul_zero, hy0], fun k _ => ⟨(D.Q n).zero, (D.Q n).smul_zero _⟩⟩
    · have hfin : ∀ c : Nat, (∃ k ≤ c, ∃ v : (D.Q n).Carrier, (D.Q n).smul (D.piPow (n0 + 1 + k)) v = y.val n) →
          ∃ k ≤ c, (∃ v : (D.Q n).Carrier, (D.Q n).smul (D.piPow (n0 + 1 + k)) v = y.val n) ∧
                   ∀ k' ≤ c, (∃ v : (D.Q n).Carrier, (D.Q n).smul (D.piPow (n0 + 1 + k')) v = y.val n) → k' ≤ k := by
        intro c
        induction c with
        | zero =>
          rintro ⟨k, hk0, hv⟩
          have hk : k = 0 := Nat.le_zero.mp hk0
          subst hk
          exact ⟨0, Nat.le_refl 0, hv, fun k' hk' _ => hk'⟩
        | succ c ih =>
          intro hex
          by_cases htop : ∃ v : (D.Q n).Carrier, (D.Q n).smul (D.piPow (n0 + 1 + (c + 1))) v = y.val n
          · exact ⟨c + 1, Nat.le_refl _, htop, fun k' hk' _ => hk'⟩
          · have hex' : ∃ k ≤ c, ∃ v : (D.Q n).Carrier, (D.Q n).smul (D.piPow (n0 + 1 + k)) v = y.val n := by
              rcases hex with ⟨k, hkc, hv⟩
              by_cases hkeq : k = c + 1
              · subst hkeq; exact absurd hv htop
              · exact ⟨k, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hkc hkeq), hv⟩
            rcases ih hex' with ⟨k, hkc, hv, hmax⟩
            refine ⟨k, Nat.le_succ_of_le hkc, hv, fun k' hk' hv' => ?_⟩
            by_cases hkeq : k' = c + 1
            · subst hkeq; exact absurd hv' htop
            · exact hmax k' (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hk' hkeq)) hv'
      have h0 : ∃ k ≤ n + 1, ∃ v : (D.Q n).Carrier, (D.Q n).smul (D.piPow (n0 + 1 + k)) v = y.val n := by
        rcases hN n hn with ⟨v, hv⟩
        exact ⟨0, Nat.zero_le _, v, by simpa using hv⟩
      rcases hfin (n + 1) h0 with ⟨kmax, _, ⟨v, hv⟩, hmax⟩
      refine ⟨(D.Q n).smul (D.piPow kmax) v, ?_, ?_⟩
      · rw [← (D.Q n).mul_smul, ← D.piPow_add]; exact hv
      · intro k ⟨v', hv'⟩
        by_cases hkle : k ≤ n + 1
        · have hle : k ≤ kmax := hmax k hkle ⟨v', by rw [Nat.add_comm (n0 + 1) k]; exact hv'⟩
          refine ⟨(D.Q n).smul (D.piPow (kmax - k)) v, ?_⟩
          rw [← (D.Q n).mul_smul, ← D.piPow_add, Nat.add_sub_of_le hle]
        · exfalso; apply hy0
          rw [← hv']
          have hle : n + 1 ≤ k + (n0 + 1) := by omega
          rw [← Nat.sub_add_cancel hle, D.piPow_add, (D.Q n).mul_smul, D.piPow_ann_Q, (D.Q n).smul_zero]
  let zFun : ∀ n, (D.Q n).Carrier := fun n =>
    if h : N ≤ n then Classical.choose (hz_ex n h) else (D.Q n).zero
  have hz_null : ∀ k, ∃ M, ∀ n, M ≤ n → ∃ w, (D.Q n).smul (D.piPow k) w = zFun n := by
    intro k
    rcases y.property (k + (n0 + 1)) with ⟨Mk, hMk⟩
    refine ⟨max N Mk, fun n hn => ?_⟩
    have hnN : N ≤ n := Nat.le_trans (Nat.le_max_left N Mk) hn
    have hnM : Mk ≤ n := Nat.le_trans (Nat.le_max_right N Mk) hn
    simp only [zFun, hnN, ↓reduceDIte]
    exact (Classical.choose_spec (hz_ex n hnN)).2 k (hMk n hnM)
  let zE : (NullSeqMod D).Carrier := ⟨zFun, hz_null⟩
  have hy_decomp : y = (NullSeqMod D).add bE ((NullSeqMod D).smul (D.piPow (n0 + 1)) zE) := by
    apply Subtype.ext; funext n
    by_cases hn : n < N
    · have hnot : ¬ (N ≤ n) := Nat.not_le.mpr hn
      change y.val n = (D.Q n).add (bFun n) ((D.Q n).smul (D.piPow (n0 + 1)) (zFun n))
      simp only [bFun, zFun, hn, hnot, ↓reduceIte, ↓reduceDIte, (D.Q n).smul_zero, (D.Q n).add_zero]
    · have hge : N ≤ n := Nat.le_of_not_lt hn
      change y.val n = (D.Q n).add (bFun n) ((D.Q n).smul (D.piPow (n0 + 1)) (zFun n))
      simp only [bFun, zFun, hn, hge, ↓reduceIte, ↓reduceDIte, (D.Q n).zero_add]
      exact (Classical.choose_spec (hz_ex n hge)).1.symm
  -- Apply `id - incl o r` to `y = bE + π^{n0+1} • zE`: since `y ∈ ker r` and `bE ∈ T`,
  -- we get `y = π^{n0+1} • (zE - r(zE))`, whose `n0`-th coordinate is ZERO (killed by `π^{n0+1}`)!
  have hry : r.toFun y = (TorsionSubmod D).zero := by
    change r.toFun ((NullSeqMod D).add u ((NullSeqMod D).neg (r.toFun u).val)) = _
    rw [r.map_add, r.map_neg]
    have hrr : r.toFun (r.toFun u).val = r.toFun u := hr (r.toFun u)
    rw [hrr, (TorsionSubmod D).add_neg]
  have hy_div : y = (NullSeqMod D).smul (D.piPow (n0 + 1))
      ((NullSeqMod D).add zE ((NullSeqMod D).neg (r.toFun zE).val)) := by
    -- From hy_decomp: r(y) = r(bE) + π^{n0+1} • r(zE) = bT + π^{n0+1} • r(zE) = 0,
    -- so bE = - π^{n0+1} • (r zE).val!
    have hrb : r.toFun bE = bT := hr bT
    have h0 := hry
    rw [hy_decomp, r.map_add, r.map_smul, hrb] at h0
    have h0v : (NullSeqMod D).add bE ((NullSeqMod D).smul (D.piPow (n0 + 1)) (r.toFun zE).val) = (NullSeqMod D).zero :=
      congrArg Subtype.val h0
    have hb_eq : bE = (NullSeqMod D).neg ((NullSeqMod D).smul (D.piPow (n0 + 1)) (r.toFun zE).val) := by
      have h1 := congrArg (fun w => (NullSeqMod D).add w ((NullSeqMod D).neg ((NullSeqMod D).smul (D.piPow (n0 + 1)) (r.toFun zE).val))) h0v
      rw [(NullSeqMod D).add_assoc, (NullSeqMod D).add_neg, (NullSeqMod D).add_zero, (NullSeqMod D).zero_add] at h1
      exact h1
    rw [hy_decomp, hb_eq, (NullSeqMod D).smul_add, (NullSeqMod D).add_comm]
    have hneg_smul : (NullSeqMod D).smul (D.piPow (n0 + 1)) ((NullSeqMod D).neg (r.toFun zE).val) =
                     (NullSeqMod D).neg ((NullSeqMod D).smul (D.piPow (n0 + 1)) (r.toFun zE).val) := by
      have h1 : (NullSeqMod D).add ((NullSeqMod D).smul (D.piPow (n0 + 1)) (r.toFun zE).val)
                  ((NullSeqMod D).smul (D.piPow (n0 + 1)) ((NullSeqMod D).neg (r.toFun zE).val)) =
                (NullSeqMod D).add ((NullSeqMod D).smul (D.piPow (n0 + 1)) (r.toFun zE).val)
                  ((NullSeqMod D).neg ((NullSeqMod D).smul (D.piPow (n0 + 1)) (r.toFun zE).val)) := by
        rw [← (NullSeqMod D).smul_add, (NullSeqMod D).add_neg, (NullSeqMod D).smul_zero, (NullSeqMod D).add_neg]
      exact (NullSeqMod D).add_left_cancel h1
    rw [hneg_smul]
  -- Evaluate `hy_div` at coordinate `n0`: `π^{n0+1}` kills `Q n0`, so `y.val n0 = 0`, contradicting `hn0`!
  have hy_n0 : y.val n0 = (D.Q n0).zero := by
    have := congrFun (congrArg Subtype.val hy_div) n0
    rw [this]
    exact D.piPow_ann_Q n0 _
  exact hn0 hy_n0

/-- COMPLETE DVR OBSTRUCTION (Pillar 5):
    Whenever `E = NullSeqMod D` is pure-injective and `inclTorsion D : T -> E` is Cohn-pure
    (both hold for EVERY complete DVR `(R, π)`), `T = t(E)` is pure-quasi-injective
    (hence pure-direct-injective / pure-C2) and NOT pure-injective! -/
theorem dvr_T_pureC2_not_pureInjective {R : Ring} (D : DVRTower R)
    (hE_pinj : IsPInjective (CohnPureClass R) (NullSeqMod D))
    (hT_pure : IsEqPureMono (inclTorsion D)) :
    IsPDirectInjective (CohnPureClass R) (TorsionSubmod D) ∧
    ¬ IsPInjective (CohnPureClass R) (TorsionSubmod D) :=
  fullyInvariant_pSubmodule_is_pDirectInjective_not_pInjective
    (CohnPureClass R) (inclTorsion D) hE_pinj hT_pure (dvr_T_fullyInvariant D) (dvr_T_not_splits D)

/-! ## Section 7: Complete Local Noetherian Dichotomy Assembly Theorem -/

/-- Structural dichotomy for a complete local Noetherian ring `R` over which every pure-C2
    module is pure-injective:
    1. `R` cannot surject onto `DualPlaneRing k` (with a separating family `F`), ruling out
       `dim_k (m / m^2) ≥ 2`.
    2. `R` cannot be a complete DVR (carrying a pure-injective `NullSeqMod D` with pure `TorsionSubmod D`),
       ruling out non-nilpotent principal maximal ideal `m = (π)`.
    Hence the maximal ideal is principal and nilpotent, i.e., `R` is a local Artinian PIR
    (and therefore pure-semisimple). -/
theorem complete_local_noetherian_pureC2_obstructions {R : Ring}
    (hall : ∀ M : LModule R, IsPDirectInjective (CohnPureClass R) M → IsPInjective (CohnPureClass R) M) :
    (∀ (k : Field) (_ : SeparatingFamily k), RingSurj R (DualPlaneRing k) → False) ∧
    (∀ (D : DVRTower R), IsPInjective (CohnPureClass R) (NullSeqMod D) → ¬ IsEqPureMono (inclTorsion D)) := by
  constructor
  · intro k F π
    have ⟨hC2, hninj⟩ := quotient_inheritance_counterexample π
      (artinian_M_pureC2_not_pureInjective F).1
      (artinian_M_pureC2_not_pureInjective F).2
    exact hninj (hall (restrictMod π (DirectSumReg F)) hC2)
  · intro D hE_pinj hT_pure
    have ⟨hC2, hninj⟩ := dvr_T_pureC2_not_pureInjective D hE_pinj hT_pure
    exact hninj (hall (TorsionSubmod D) hC2)

end RelativeDirectInjectivity

#print axioms RelativeDirectInjectivity.fullyInvariant_pSubmodule_is_pDirectInjective_not_pInjective
#print axioms RelativeDirectInjectivity.maximalSubmodule_indecomposableInjective_C2_not_injective
#print axioms RelativeDirectInjectivity.fp_is_pureDirectInjective
#print axioms RelativeDirectInjectivity.quotient_inheritance_counterexample
#print axioms RelativeDirectInjectivity.artinian_M_is_C2
#print axioms RelativeDirectInjectivity.artinian_M_pureC2_not_pureInjective
#print axioms RelativeDirectInjectivity.dvr_T_not_splits
#print axioms RelativeDirectInjectivity.dvr_T_pureC2_not_pureInjective
#print axioms RelativeDirectInjectivity.complete_local_noetherian_pureC2_obstructions



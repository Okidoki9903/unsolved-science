/-!
# ORB-PHYS-50: Finite Non-Perturbative Non-Abelian Gluing Variety & DES Classification

Self-contained pure Lean 4 (`v4.36.0` core, zero external imports, zero `sorry`,
zero `native_decide`, standard axioms `[propext, Classical.choice, Quotient.sound]`).

## Main Theorems Formalized
1. **Group & Fiber-Product Regional Gluing (`GluingSystem`):**
   Models $\Sigma = \Sigma_+ \cup_S \Sigma_-$ with regional field spaces $\Phi_\pm$,
   regional gauge groups $\mathcal{G}_\pm$, boundary jet space $\Phi_S$, boundary
   jet gauge group $\mathcal{G}_S$, equivariant boundary restriction maps
   $r_\pm : \Phi_\pm \to \Phi_S$ and $\rho_\pm : \mathcal{G}_\pm \to \mathcal{G}_S$,
   global field space $\Phi = \Phi_+ \times_{\Phi_S} \Phi_-$, and global gauge group
   $\mathcal{G} = \mathcal{G}_+ \times_{\mathcal{G}_S} \mathcal{G}_-$.
2. **Exact Double-Coset Classification Theorem (`doubleCosetToVariety_bijective`):**
   For any compatible regional equivalence classes $([\varphi_+], [\varphi_-])$
   (reduced without loss of generality to matched representatives $r_+(\varphi_+) = \varphi_S = r_-(\varphi_-)$),
   the residual gluing variety $I([\varphi_+], [\varphi_-]) \subseteq \Phi/\mathcal{G}$
   is in exact bijection with the double-coset space
   $$Z_+^S \;\backslash\; \big(K_S \cap (\mathcal{G}_S^+ \cdot \mathcal{G}_S^-)\big) \;/\; Z_-^S$$
   (and $Z_+^S \backslash K_S / Z_-^S$ whenever $\rho_\pm$ are surjective onto $\mathcal{G}_S$),
   where $K_S = \mathrm{Stab}_{\mathcal{G}_S}(\varphi_S)$ is the boundary stabilizer and
   $Z_\pm^S = \rho_\pm(\mathrm{Stab}_{\mathcal{G}_\pm}(\varphi_\pm)) \le K_S$ are the images of
   the bulk regional stabilizers.
3. **Boundary Stabilizers & DES Classification (`boundary_stabilizer_*`):**
   - A boundary stabilizer $k \in K_S^{\mathrm{real}}$ yields the trivial gluing
     $[\varphi(k)] = [\varphi(1)]$ iff $k \in Z_+^S \cdot Z_-^S$.
   - Non-extendible boundary stabilizers $k \notin Z_+^S \cdot Z_-^S$ label genuinely
     distinct global physical states ($[\varphi(k)] \neq [\varphi(1)]$) realized by pure
     subsystem gauge transformations $(1, g_-)$ with $\rho_-(g_-) = k$, independent of
     the choice of bulk lift $g_-$.
   - Complete collapse ($|I|=1$) whenever $Z_+^S = K_S$ or $Z_-^S = K_S$; full
     boundary stabilizer survival ($I \simeq K_S^{\mathrm{real}}$) when $Z_+^S = Z_-^S = \{1\}$.
4. **Gauge-Invariant Relational Separation (`double_coset_iff_relational_orbit`):**
   Two gluings $k, k' \in K_S$ lie in the same double coset iff their relational
   holonomy-matter configurations $(H_+, \Psi_+, \mathrm{Ad}_k(H_-), k \cdot \Psi_-)$
   lie in the same diagonal $G$-orbit (hence take identical values on all gauge-invariant
   observables; conversely separated whenever global $G$-invariants separate $G$-orbits).
5. **Boundary-Matter Dichotomy & Machine-Checked Concrete Non-Abelian Witnesses:**
   - Vanishing boundary matter jet, free boundary matter orbit (collapse), and
     non-vanishing partial/Higgsed boundary matter (non-trivial $K_S$).
   - Explicit concrete theorems on $S_3$ (zero `native_decide`):
     (a) Pure Yang-Mills non-Abelian variety $|I| = 6$ (vs Abelian $|I|=1$),
     (b) Genuine double-coset stratification $Z_2 \backslash S_3 / Z_2$ with orbit
         sizes $2$ and $4$ (proving $I$ is neither a subgroup nor a quotient group of $G$),
     (c) Non-vanishing boundary matter witness with non-trivial variety $|I| = 2$.
-/

namespace NonAbelianGluing

-- ============================================================================
-- PART I: Abstract Groups, Homomorphisms, Actions, Orbits, Stabilizers
-- ============================================================================

class Grp (G : Type u) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one

infixl:70 " *ᵍ " => Grp.mul
notation "eᵍ" => Grp.one
postfix:max "⁻¹ᵍ" => Grp.inv

section GroupLemmas
variable {G : Type u} [Grp G]

theorem mul_left_cancel {a b c : G} (h : a *ᵍ b = a *ᵍ c) : b = c := by
  have h1 : a⁻¹ᵍ *ᵍ (a *ᵍ b) = a⁻¹ᵍ *ᵍ (a *ᵍ c) := congrArg (Grp.mul a⁻¹ᵍ) h
  rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul, Grp.one_mul] at h1
  exact h1

theorem mul_inv_cancel (a : G) : a *ᵍ a⁻¹ᵍ = eᵍ := by
  apply mul_left_cancel (a := a⁻¹ᵍ)
  rw [← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul, Grp.mul_one]

theorem mul_right_cancel {a b c : G} (h : a *ᵍ c = b *ᵍ c) : a = b := by
  have h1 : (a *ᵍ c) *ᵍ c⁻¹ᵍ = (b *ᵍ c) *ᵍ c⁻¹ᵍ := congrArg (fun x => x *ᵍ c⁻¹ᵍ) h
  rw [Grp.mul_assoc, Grp.mul_assoc, mul_inv_cancel, Grp.mul_one, Grp.mul_one] at h1
  exact h1

theorem inv_inv (a : G) : (a⁻¹ᵍ)⁻¹ᵍ = a := by
  apply mul_left_cancel (a := a⁻¹ᵍ)
  rw [mul_inv_cancel, Grp.inv_mul_cancel]

theorem one_inv : (eᵍ : G)⁻¹ᵍ = eᵍ := by
  apply mul_left_cancel (a := (eᵍ : G))
  rw [mul_inv_cancel, Grp.mul_one]

theorem mul_inv (a b : G) : (a *ᵍ b)⁻¹ᵍ = b⁻¹ᵍ *ᵍ a⁻¹ᵍ := by
  apply mul_left_cancel (a := a *ᵍ b)
  rw [mul_inv_cancel]
  rw [Grp.mul_assoc, ← Grp.mul_assoc b b⁻¹ᵍ a⁻¹ᵍ, mul_inv_cancel, Grp.one_mul, mul_inv_cancel]

end GroupLemmas

structure GrpHom (G : Type u) (H : Type v) [Grp G] [Grp H] where
  toFun : G → H
  map_mul : ∀ a b : G, toFun (a *ᵍ b) = toFun a *ᵍ toFun b

infixr:25 " →*ᵍ " => GrpHom

section HomLemmas
variable {G : Type u} {H : Type v} [Grp G] [Grp H]

theorem GrpHom.map_one (f : G →*ᵍ H) : f.toFun eᵍ = eᵍ := by
  apply mul_left_cancel (a := f.toFun eᵍ)
  rw [← f.map_mul, Grp.one_mul, Grp.mul_one]

theorem GrpHom.map_inv (f : G →*ᵍ H) (a : G) : f.toFun (a⁻¹ᵍ) = (f.toFun a)⁻¹ᵍ := by
  apply mul_left_cancel (a := f.toFun a)
  rw [← f.map_mul, mul_inv_cancel, mul_inv_cancel, f.map_one]

end HomLemmas

class GrpAct (G : Type u) (X : Type v) [Grp G] where
  act : G → X → X
  one_act : ∀ x : X, act eᵍ x = x
  mul_act : ∀ g h : G, ∀ x : X, act (g *ᵍ h) x = act g (act h x)

infixr:73 " •ᵍ " => GrpAct.act

section ActionLemmas
variable {G : Type u} {X : Type v} [Grp G] [GrpAct G X]

theorem inv_act_cancel (g : G) (x : X) : g⁻¹ᵍ •ᵍ (g •ᵍ x) = x := by
  rw [← GrpAct.mul_act, Grp.inv_mul_cancel, GrpAct.one_act]

theorem act_inv_cancel (g : G) (x : X) : g •ᵍ (g⁻¹ᵍ •ᵍ x) = x := by
  rw [← GrpAct.mul_act, mul_inv_cancel, GrpAct.one_act]

theorem act_eq_iff_inv_act_eq (g : G) (x y : X) : g •ᵍ x = y ↔ x = g⁻¹ᵍ •ᵍ y := by
  constructor
  · intro h; subst h; exact (inv_act_cancel g x).symm
  · intro h; subst h; exact act_inv_cancel g y

def OrbitRel (G : Type u) (X : Type v) [Grp G] [GrpAct G X] (x y : X) : Prop :=
  ∃ g : G, g •ᵍ x = y

theorem orbitRel_refl (x : X) : OrbitRel G X x x :=
  ⟨eᵍ, GrpAct.one_act x⟩

theorem orbitRel_symm {x y : X} (h : OrbitRel G X x y) : OrbitRel G X y x :=
  let ⟨g, hg⟩ := h
  ⟨g⁻¹ᵍ, by rw [← hg, inv_act_cancel]⟩

theorem orbitRel_trans {x y z : X} (h1 : OrbitRel G X x y) (h2 : OrbitRel G X y z) :
    OrbitRel G X x z :=
  let ⟨g1, hg1⟩ := h1
  let ⟨g2, hg2⟩ := h2
  ⟨g2 *ᵍ g1, by rw [GrpAct.mul_act, hg1, hg2]⟩

def orbitSetoid (G : Type u) (X : Type v) [Grp G] [GrpAct G X] : Setoid X where
  r := OrbitRel G X
  iseqv := ⟨orbitRel_refl, @orbitRel_symm G X _ _, @orbitRel_trans G X _ _⟩

abbrev OrbitQuot (G : Type u) (X : Type v) [Grp G] [GrpAct G X] : Type v :=
  Quotient (orbitSetoid G X)

theorem quot_mk_eq_iff {x y : X} :
    Quotient.mk (orbitSetoid G X) x = Quotient.mk (orbitSetoid G X) y ↔ OrbitRel G X x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def Surjective {α : Type u} {β : Type v} (f : α → β) : Prop :=
  ∀ y : β, ∃ x : α, f x = y

def Bijective {α : Type u} {β : Type v} (f : α → β) : Prop :=
  (∀ x y : α, f x = f y → x = y) ∧ (∀ y : β, ∃ x : α, f x = y)

def InStab (G : Type u) {X : Type v} [Grp G] [GrpAct G X] (x : X) (g : G) : Prop :=
  g •ᵍ x = x

theorem inStab_one (x : X) : InStab G x (eᵍ : G) := GrpAct.one_act x

theorem inStab_mul {x : X} {a b : G} (ha : InStab G x a) (hb : InStab G x b) :
    InStab G x (a *ᵍ b) := by
  dsimp [InStab] at *
  rw [GrpAct.mul_act, hb, ha]

theorem inStab_inv {x : X} {a : G} (ha : InStab G x a) : InStab G x (a⁻¹ᵍ) := by
  dsimp [InStab] at *
  conv => lhs; rw [← ha]
  rw [inv_act_cancel]

end ActionLemmas

-- ============================================================================
-- PART II: Regional Gluing System & Fiber-Product Global Space
-- ============================================================================

structure GluingSystem where
  PhiP : Type u1
  PhiM : Type u2
  PhiS : Type u3
  GP : Type v1
  GM : Type v2
  GS : Type v3
  [grpGP : Grp GP]
  [grpGM : Grp GM]
  [grpGS : Grp GS]
  [actP : GrpAct GP PhiP]
  [actM : GrpAct GM PhiM]
  [actS : GrpAct GS PhiS]
  rP : PhiP → PhiS
  rM : PhiM → PhiS
  rhoP : GP →*ᵍ GS
  rhoM : GM →*ᵍ GS
  equivP : ∀ (g : GP) (φ : PhiP), rP (g •ᵍ φ) = rhoP.toFun g •ᵍ rP φ
  equivM : ∀ (g : GM) (φ : PhiM), rM (g •ᵍ φ) = rhoM.toFun g •ᵍ rM φ

attribute [instance] GluingSystem.grpGP GluingSystem.grpGM GluingSystem.grpGS
attribute [instance] GluingSystem.actP GluingSystem.actM GluingSystem.actS

namespace GluingSystem

variable (sys : GluingSystem)

def GlobalField :=
  { p : sys.PhiP × sys.PhiM // sys.rP p.1 = sys.rM p.2 }

def GlobalGauge :=
  { g : sys.GP × sys.GM // sys.rhoP.toFun g.1 = sys.rhoM.toFun g.2 }

instance : Grp sys.GlobalGauge where
  mul g h := ⟨(g.1.1 *ᵍ h.1.1, g.1.2 *ᵍ h.1.2), by
    rw [sys.rhoP.map_mul, sys.rhoM.map_mul, g.2, h.2]⟩
  one := ⟨(eᵍ, eᵍ), by rw [sys.rhoP.map_one, sys.rhoM.map_one]⟩
  inv g := ⟨(g.1.1⁻¹ᵍ, g.1.2⁻¹ᵍ), by
    rw [sys.rhoP.map_inv, sys.rhoM.map_inv, g.2]⟩
  mul_assoc a b c := Subtype.ext (Prod.ext (Grp.mul_assoc _ _ _) (Grp.mul_assoc _ _ _))
  one_mul a := Subtype.ext (Prod.ext (Grp.one_mul _) (Grp.one_mul _))
  mul_one a := Subtype.ext (Prod.ext (Grp.mul_one _) (Grp.mul_one _))
  inv_mul_cancel a := Subtype.ext (Prod.ext (Grp.inv_mul_cancel _) (Grp.inv_mul_cancel _))

instance : GrpAct sys.GlobalGauge sys.GlobalField where
  act g φ := ⟨(g.1.1 •ᵍ φ.1.1, g.1.2 •ᵍ φ.1.2), by
    rw [sys.equivP, sys.equivM, g.2, φ.2]⟩
  one_act φ := Subtype.ext (Prod.ext (GrpAct.one_act _) (GrpAct.one_act _))
  mul_act g h φ := Subtype.ext (Prod.ext (GrpAct.mul_act _ _ _) (GrpAct.mul_act _ _ _))

abbrev GlobalState := OrbitQuot sys.GlobalGauge sys.GlobalField

def globalClass (φ : sys.GlobalField) : sys.GlobalState :=
  Quotient.mk (orbitSetoid sys.GlobalGauge sys.GlobalField) φ

def ValidPair (φP : sys.PhiP) (φM : sys.PhiM) (p : sys.GP × sys.GM) : Prop :=
  sys.rP (p.1 •ᵍ φP) = sys.rM (p.2 •ᵍ φM)

def gluedField (φP : sys.PhiP) (φM : sys.PhiM) (p : sys.GP × sys.GM)
    (h : sys.ValidPair φP φM p) : sys.GlobalField :=
  ⟨(p.1 •ᵍ φP, p.2 •ᵍ φM), h⟩

def gluedState (φP : sys.PhiP) (φM : sys.PhiM) (p : sys.GP × sys.GM)
    (h : sys.ValidPair φP φM p) : sys.GlobalState :=
  sys.globalClass (sys.gluedField φP φM p h)

def IsGluingOf (φP : sys.PhiP) (φM : sys.PhiM) (s : sys.GlobalState) : Prop :=
  ∃ p : sys.GP × sys.GM, ∃ h : sys.ValidPair φP φM p, sys.gluedState φP φM p h = s

abbrev GluingVariety (φP : sys.PhiP) (φM : sys.PhiM) :=
  { s : sys.GlobalState // sys.IsGluingOf φP φM s }

-- ============================================================================
-- PART III: Compatibility, Representative Independence & Double Coset Theorem
-- ============================================================================

theorem validPair_iff_boundary_orbit (φP : sys.PhiP) (φM : sys.PhiM) (p : sys.GP × sys.GM) :
    sys.ValidPair φP φM p ↔
      ((sys.rhoP.toFun p.1)⁻¹ᵍ *ᵍ sys.rhoM.toFun p.2) •ᵍ sys.rM φM = sys.rP φP := by
  dsimp [ValidPair]
  rw [sys.equivP, sys.equivM, GrpAct.mul_act, act_eq_iff_inv_act_eq, eq_comm]

theorem gluingVariety_empty_iff (φP : sys.PhiP) (φM : sys.PhiM) :
    (sys.GluingVariety φP φM → False) ↔
      ∀ gP : sys.GP, ∀ gM : sys.GM,
        sys.rhoP.toFun gP •ᵍ sys.rP φP ≠ sys.rhoM.toFun gM •ᵍ sys.rM φM := by
  constructor
  · intro hEmpty gP gM hEq
    have hv : sys.ValidPair φP φM (gP, gM) := by
      dsimp [ValidPair]; rw [sys.equivP, sys.equivM, hEq]
    exact hEmpty ⟨sys.gluedState φP φM (gP, gM) hv, ⟨(gP, gM), hv, rfl⟩⟩
  · intro hNo
    rintro ⟨s, ⟨p, hp, _⟩⟩
    dsimp [ValidPair] at hp
    rw [sys.equivP, sys.equivM] at hp
    exact hNo p.1 p.2 hp

/-- Representative independence: shifting `(φP, φM)` within their regional orbits
    does not change the gluing variety predicate `IsGluingOf`. -/
theorem isGluingOf_orbit_invariant {φP φP' : sys.PhiP} {φM φM' : sys.PhiM}
    (hP : OrbitRel sys.GP sys.PhiP φP φP') (hM : OrbitRel sys.GM sys.PhiM φM φM')
    (s : sys.GlobalState) :
    sys.IsGluingOf φP φM s ↔ sys.IsGluingOf φP' φM' s := by
  rcases hP with ⟨aP, rfl⟩
  rcases hM with ⟨aM, rfl⟩
  constructor
  · rintro ⟨⟨gP, gM⟩, hv, rfl⟩
    have hv' : sys.ValidPair (aP •ᵍ φP) (aM •ᵍ φM) (gP *ᵍ aP⁻¹ᵍ, gM *ᵍ aM⁻¹ᵍ) := by
      dsimp [ValidPair] at hv ⊢
      rw [← GrpAct.mul_act, Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]
      rw [← GrpAct.mul_act, Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]
      exact hv
    refine ⟨(gP *ᵍ aP⁻¹ᵍ, gM *ᵍ aM⁻¹ᵍ), hv', ?_⟩
    apply Quotient.sound
    refine ⟨eᵍ, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change (eᵍ : sys.GP) •ᵍ ((gP *ᵍ aP⁻¹ᵍ) •ᵍ (aP •ᵍ φP)) = gP •ᵍ φP
      rw [GrpAct.one_act, ← GrpAct.mul_act, Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]
    · change (eᵍ : sys.GM) •ᵍ ((gM *ᵍ aM⁻¹ᵍ) •ᵍ (aM •ᵍ φM)) = gM •ᵍ φM
      rw [GrpAct.one_act, ← GrpAct.mul_act, Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]
  · rintro ⟨⟨gP, gM⟩, hv, rfl⟩
    have hv' : sys.ValidPair φP φM (gP *ᵍ aP, gM *ᵍ aM) := by
      dsimp [ValidPair] at hv ⊢
      rw [GrpAct.mul_act, GrpAct.mul_act]
      exact hv
    refine ⟨(gP *ᵍ aP, gM *ᵍ aM), hv', ?_⟩
    apply Quotient.sound
    refine ⟨eᵍ, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change (eᵍ : sys.GP) •ᵍ ((gP *ᵍ aP) •ᵍ φP) = gP •ᵍ (aP •ᵍ φP)
      rw [GrpAct.one_act, GrpAct.mul_act]
    · change (eᵍ : sys.GM) •ᵍ ((gM *ᵍ aM) •ᵍ φM) = gM •ᵍ (aM •ᵍ φM)
      rw [GrpAct.one_act, GrpAct.mul_act]

section Matched

variable (φP : sys.PhiP) (φM : sys.PhiM)

def matchedPhiS : sys.PhiS := sys.rP φP

/-- Boundary stabilizer subgroup $K_S = \mathrm{Stab}_{\mathcal{G}_S}(\varphi_S)$. -/
def KS (γ : sys.GS) : Prop :=
  γ •ᵍ sys.matchedPhiS φP = sys.matchedPhiS φP

/-- Realizable boundary stabilizers $K_S^{\mathrm{real}} = K_S \cap (\mathcal{G}_S^+ \cdot \mathcal{G}_S^-)$. -/
def KSReal (γ : sys.GS) : Prop :=
  sys.KS φP γ ∧ ∃ gP : sys.GP, ∃ gM : sys.GM, (sys.rhoP.toFun gP)⁻¹ᵍ *ᵍ sys.rhoM.toFun gM = γ

/-- Image in $\mathcal{G}_S$ of the $+$-bulk stabilizer $Z_+ = \mathrm{Stab}_{\mathcal{G}_+}(\varphi_+)$. -/
def ZPS (z : sys.GS) : Prop :=
  ∃ gP : sys.GP, InStab sys.GP φP gP ∧ sys.rhoP.toFun gP = z

/-- Image in $\mathcal{G}_S$ of the $-$-bulk stabilizer $Z_- = \mathrm{Stab}_{\mathcal{G}_-}(\varphi_-)$. -/
def ZMS (z : sys.GS) : Prop :=
  ∃ gM : sys.GM, InStab sys.GM φM gM ∧ sys.rhoM.toFun gM = z

theorem ZPS_sub_KS {z : sys.GS} (hz : sys.ZPS φP z) : sys.KS φP z := by
  rcases hz with ⟨gP, hStab, rfl⟩
  dsimp [KS, matchedPhiS]
  rw [← sys.equivP, hStab]

theorem ZMS_sub_KS (hMatch : sys.rP φP = sys.rM φM) {z : sys.GS} (hz : sys.ZMS φM z) :
    sys.KS φP z := by
  rcases hz with ⟨gM, hStab, rfl⟩
  dsimp [KS, matchedPhiS]
  rw [hMatch, ← sys.equivM, hStab]

theorem KS_one : sys.KS φP eᵍ := GrpAct.one_act _
theorem KS_mul {a b : sys.GS} (ha : sys.KS φP a) (hb : sys.KS φP b) : sys.KS φP (a *ᵍ b) :=
  inStab_mul ha hb
theorem KS_inv {a : sys.GS} (ha : sys.KS φP a) : sys.KS φP (a⁻¹ᵍ) :=
  inStab_inv ha

theorem ZPS_one : sys.ZPS φP eᵍ := ⟨eᵍ, inStab_one _, sys.rhoP.map_one⟩
theorem ZPS_mul {a b : sys.GS} (ha : sys.ZPS φP a) (hb : sys.ZPS φP b) : sys.ZPS φP (a *ᵍ b) := by
  rcases ha with ⟨ga, ha, rfl⟩; rcases hb with ⟨gb, hb, rfl⟩
  exact ⟨ga *ᵍ gb, inStab_mul ha hb, sys.rhoP.map_mul ga gb⟩
theorem ZPS_inv {a : sys.GS} (ha : sys.ZPS φP a) : sys.ZPS φP (a⁻¹ᵍ) := by
  rcases ha with ⟨ga, ha, rfl⟩
  exact ⟨ga⁻¹ᵍ, inStab_inv ha, sys.rhoP.map_inv ga⟩

theorem ZMS_one : sys.ZMS φM eᵍ := ⟨eᵍ, inStab_one _, sys.rhoM.map_one⟩
theorem ZMS_mul {a b : sys.GS} (ha : sys.ZMS φM a) (hb : sys.ZMS φM b) : sys.ZMS φM (a *ᵍ b) := by
  rcases ha with ⟨ga, ha, rfl⟩; rcases hb with ⟨gb, hb, rfl⟩
  exact ⟨ga *ᵍ gb, inStab_mul ha hb, sys.rhoM.map_mul ga gb⟩
theorem ZMS_inv {a : sys.GS} (ha : sys.ZMS φM a) : sys.ZMS φM (a⁻¹ᵍ) := by
  rcases ha with ⟨ga, ha, rfl⟩
  exact ⟨ga⁻¹ᵍ, inStab_inv ha, sys.rhoM.map_inv ga⟩

theorem validPair_matched_iff (hMatch : sys.rP φP = sys.rM φM) (p : sys.GP × sys.GM) :
    sys.ValidPair φP φM p ↔ sys.KS φP ((sys.rhoP.toFun p.1)⁻¹ᵍ *ᵍ sys.rhoM.toFun p.2) := by
  rw [sys.validPair_iff_boundary_orbit]
  dsimp [KS, matchedPhiS]
  rw [hMatch]

theorem KSReal_iff_KS_of_surjective
    (hSurjM : Surjective sys.rhoM.toFun) (γ : sys.GS) :
    sys.KSReal φP γ ↔ sys.KS φP γ := by
  constructor
  · exact fun h => h.1
  · intro hK
    rcases hSurjM γ with ⟨gM, hgM⟩
    refine ⟨hK, eᵍ, gM, ?_⟩
    rw [sys.rhoP.map_one, one_inv, Grp.one_mul, hgM]

/-- Double-coset equivalence relation on the subtype `{ γ : GS // KSReal φP γ }`. -/
def DoubleCosetRel (γ γ' : { γ : sys.GS // sys.KSReal φP γ }) : Prop :=
  ∃ zP : sys.GS, ∃ zM : sys.GS,
    sys.ZPS φP zP ∧ sys.ZMS φM zM ∧ γ'.1 = zP *ᵍ γ.1 *ᵍ zM⁻¹ᵍ

theorem doubleCosetRel_refl (γ : { γ : sys.GS // sys.KSReal φP γ }) :
    sys.DoubleCosetRel φP φM γ γ :=
  ⟨eᵍ, eᵍ, sys.ZPS_one φP, sys.ZMS_one φM, by
    rw [one_inv, Grp.one_mul, Grp.mul_one]⟩

theorem doubleCosetRel_symm {γ γ' : { γ : sys.GS // sys.KSReal φP γ }}
    (h : sys.DoubleCosetRel φP φM γ γ') : sys.DoubleCosetRel φP φM γ' γ := by
  rcases h with ⟨zP, zM, hzP, hzM, hEq⟩
  refine ⟨zP⁻¹ᵍ, zM⁻¹ᵍ, sys.ZPS_inv φP hzP, sys.ZMS_inv φM hzM, ?_⟩
  rw [inv_inv, hEq, Grp.mul_assoc, Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one,
      ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]

theorem doubleCosetRel_trans {γ1 γ2 γ3 : { γ : sys.GS // sys.KSReal φP γ }}
    (h12 : sys.DoubleCosetRel φP φM γ1 γ2) (h23 : sys.DoubleCosetRel φP φM γ2 γ3) :
    sys.DoubleCosetRel φP φM γ1 γ3 := by
  rcases h12 with ⟨zP1, zM1, hzP1, hzM1, h12⟩
  rcases h23 with ⟨zP2, zM2, hzP2, hzM2, h23⟩
  refine ⟨zP2 *ᵍ zP1, zM2 *ᵍ zM1, sys.ZPS_mul φP hzP2 hzP1, sys.ZMS_mul φM hzM2 hzM1, ?_⟩
  rw [h23, h12, mul_inv]
  simp only [Grp.mul_assoc]

def doubleCosetSetoid : Setoid { γ : sys.GS // sys.KSReal φP γ } where
  r := sys.DoubleCosetRel φP φM
  iseqv := ⟨sys.doubleCosetRel_refl φP φM,
            fun h => sys.doubleCosetRel_symm φP φM h,
            fun h1 h2 => sys.doubleCosetRel_trans φP φM h1 h2⟩

abbrev DoubleCosetSpace := Quotient (sys.doubleCosetSetoid φP φM)

/-- **Core Equivalence Theorem:** Two valid gluing pairs give the same global physical state
    in $\Phi / \mathcal{G}$ IF AND ONLY IF their boundary twist invariants $\gamma = \rho_+(g_+)^{-1} \rho_-(g_-)$
    lie in the same double coset $Z_+^S \gamma Z_-^S$. -/
theorem gluedState_eq_iff_doubleCoset (hMatch : sys.rP φP = sys.rM φM)
    (p p' : sys.GP × sys.GM)
    (hp : sys.ValidPair φP φM p) (hp' : sys.ValidPair φP φM p') :
    sys.gluedState φP φM p hp = sys.gluedState φP φM p' hp' ↔
      sys.DoubleCosetRel φP φM
        ⟨(sys.rhoP.toFun p.1)⁻¹ᵍ *ᵍ sys.rhoM.toFun p.2,
          ⟨(sys.validPair_matched_iff φP φM hMatch p).mp hp, p.1, p.2, rfl⟩⟩
        ⟨(sys.rhoP.toFun p'.1)⁻¹ᵍ *ᵍ sys.rhoM.toFun p'.2,
          ⟨(sys.validPair_matched_iff φP φM hMatch p').mp hp', p'.1, p'.2, rfl⟩⟩ := by
  dsimp [gluedState, globalClass]
  rw [quot_mk_eq_iff]
  constructor
  · rintro ⟨⟨⟨hP, hM⟩, hBoundary⟩, hAct⟩
    have hP_eq : (hP *ᵍ p.1) •ᵍ φP = p'.1 •ᵍ φP := by
      have := congrArg (fun x : sys.GlobalField => x.1.1) hAct
      dsimp [GrpAct.act, gluedField] at this
      rwa [← GrpAct.mul_act] at this
    have hM_eq : (hM *ᵍ p.2) •ᵍ φM = p'.2 •ᵍ φM := by
      have := congrArg (fun x : sys.GlobalField => x.1.2) hAct
      dsimp [GrpAct.act, gluedField] at this
      rwa [← GrpAct.mul_act] at this
    let zP := p'.1⁻¹ᵍ *ᵍ hP *ᵍ p.1
    let zM := p'.2⁻¹ᵍ *ᵍ hM *ᵍ p.2
    have hzP : InStab sys.GP φP zP := by
      dsimp [InStab, zP]
      rw [GrpAct.mul_act, GrpAct.mul_act, ← GrpAct.mul_act hP, hP_eq, inv_act_cancel]
    have hzM : InStab sys.GM φM zM := by
      dsimp [InStab, zM]
      rw [GrpAct.mul_act, GrpAct.mul_act, ← GrpAct.mul_act hM, hM_eq, inv_act_cancel]
    refine ⟨sys.rhoP.toFun zP, sys.rhoM.toFun zM, ⟨zP, hzP, rfl⟩, ⟨zM, hzM, rfl⟩, ?_⟩
    have hBound : sys.rhoP.toFun hP = sys.rhoM.toFun hM := hBoundary
    have h1 : sys.rhoP.toFun zP *ᵍ (sys.rhoP.toFun p.1)⁻¹ᵍ =
              (sys.rhoP.toFun p'.1)⁻¹ᵍ *ᵍ sys.rhoP.toFun hP := by
      dsimp [zP]
      rw [sys.rhoP.map_mul, sys.rhoP.map_mul, sys.rhoP.map_inv]
      rw [Grp.mul_assoc, Grp.mul_assoc, mul_inv_cancel, Grp.mul_one]
    have h2 : sys.rhoM.toFun p.2 *ᵍ (sys.rhoM.toFun zM)⁻¹ᵍ =
              (sys.rhoM.toFun hM)⁻¹ᵍ *ᵍ sys.rhoM.toFun p'.2 := by
      dsimp [zM]
      rw [sys.rhoM.map_mul, sys.rhoM.map_mul, sys.rhoM.map_inv]
      rw [mul_inv, mul_inv, inv_inv]
      rw [← Grp.mul_assoc (sys.rhoM.toFun p.2), mul_inv_cancel, Grp.one_mul]
    calc
      (sys.rhoP.toFun p'.1)⁻¹ᵍ *ᵍ sys.rhoM.toFun p'.2
          = ((sys.rhoP.toFun p'.1)⁻¹ᵍ *ᵍ sys.rhoP.toFun hP) *ᵍ
              ((sys.rhoM.toFun hM)⁻¹ᵍ *ᵍ sys.rhoM.toFun p'.2) := by
            rw [hBound, Grp.mul_assoc, ← Grp.mul_assoc (sys.rhoM.toFun hM),
                mul_inv_cancel, Grp.one_mul]
      _ = (sys.rhoP.toFun zP *ᵍ (sys.rhoP.toFun p.1)⁻¹ᵍ) *ᵍ
            (sys.rhoM.toFun p.2 *ᵍ (sys.rhoM.toFun zM)⁻¹ᵍ) := by rw [← h1, ← h2]
      _ = sys.rhoP.toFun zP *ᵍ ((sys.rhoP.toFun p.1)⁻¹ᵍ *ᵍ sys.rhoM.toFun p.2) *ᵍ
            (sys.rhoM.toFun zM)⁻¹ᵍ := by simp only [Grp.mul_assoc]
  · rintro ⟨_, _, ⟨zP, hzP, rfl⟩, ⟨zM, hzM, rfl⟩, hDC⟩
    let hP := p'.1 *ᵍ zP *ᵍ p.1⁻¹ᵍ
    let hM := p'.2 *ᵍ zM *ᵍ p.2⁻¹ᵍ
    have hBound : sys.rhoP.toFun hP = sys.rhoM.toFun hM := by
      dsimp [hP, hM]
      rw [sys.rhoP.map_mul, sys.rhoP.map_mul, sys.rhoP.map_inv]
      rw [sys.rhoM.map_mul, sys.rhoM.map_mul, sys.rhoM.map_inv]
      have hA : sys.rhoP.toFun p'.1 *ᵍ (sys.rhoP.toFun zP *ᵍ (sys.rhoP.toFun p.1)⁻¹ᵍ) =
                sys.rhoM.toFun p'.2 *ᵍ (sys.rhoM.toFun zM *ᵍ (sys.rhoM.toFun p.2)⁻¹ᵍ) := by
        have hDC' := congrArg (fun x => sys.rhoP.toFun p'.1 *ᵍ x *ᵍ (sys.rhoM.toFun p.2)⁻¹ᵍ) hDC
        dsimp at hDC'
        have hL : sys.rhoP.toFun p'.1 *ᵍ ((sys.rhoP.toFun p'.1)⁻¹ᵍ *ᵍ sys.rhoM.toFun p'.2) *ᵍ
                    (sys.rhoM.toFun p.2)⁻¹ᵍ =
                  sys.rhoM.toFun p'.2 *ᵍ (sys.rhoM.toFun p.2)⁻¹ᵍ := by
          rw [← Grp.mul_assoc (sys.rhoP.toFun p'.1), mul_inv_cancel, Grp.one_mul]
        have hR : sys.rhoP.toFun p'.1 *ᵍ (sys.rhoP.toFun zP *ᵍ ((sys.rhoP.toFun p.1)⁻¹ᵍ *ᵍ
                    sys.rhoM.toFun p.2) *ᵍ (sys.rhoM.toFun zM)⁻¹ᵍ) *ᵍ (sys.rhoM.toFun p.2)⁻¹ᵍ =
                  sys.rhoP.toFun p'.1 *ᵍ (sys.rhoP.toFun zP *ᵍ (sys.rhoP.toFun p.1)⁻¹ᵍ) *ᵍ
                    (sys.rhoM.toFun p.2 *ᵍ (sys.rhoM.toFun zM)⁻¹ᵍ *ᵍ (sys.rhoM.toFun p.2)⁻¹ᵍ) := by
          simp only [Grp.mul_assoc]
        rw [hL, hR] at hDC'
        have hR2 : sys.rhoM.toFun p'.2 *ᵍ (sys.rhoM.toFun zM *ᵍ (sys.rhoM.toFun p.2)⁻¹ᵍ) =
                   sys.rhoP.toFun p'.1 *ᵍ (sys.rhoP.toFun zP *ᵍ (sys.rhoP.toFun p.1)⁻¹ᵍ) := by
          have hStep := congrArg (fun x => x *ᵍ (sys.rhoM.toFun p.2 *ᵍ sys.rhoM.toFun zM *ᵍ (sys.rhoM.toFun p.2)⁻¹ᵍ)) hDC'
          have hLHS : (sys.rhoM.toFun p'.2 *ᵍ (sys.rhoM.toFun p.2)⁻¹ᵍ) *ᵍ
                        (sys.rhoM.toFun p.2 *ᵍ sys.rhoM.toFun zM *ᵍ (sys.rhoM.toFun p.2)⁻¹ᵍ) =
                      sys.rhoM.toFun p'.2 *ᵍ (sys.rhoM.toFun zM *ᵍ (sys.rhoM.toFun p.2)⁻¹ᵍ) := by
            simp only [Grp.mul_assoc]
            rw [← Grp.mul_assoc (sys.rhoM.toFun p.2)⁻¹ᵍ, Grp.inv_mul_cancel, Grp.one_mul]
          have hRHS : (sys.rhoP.toFun p'.1 *ᵍ (sys.rhoP.toFun zP *ᵍ (sys.rhoP.toFun p.1)⁻¹ᵍ) *ᵍ
                        (sys.rhoM.toFun p.2 *ᵍ (sys.rhoM.toFun zM)⁻¹ᵍ *ᵍ (sys.rhoM.toFun p.2)⁻¹ᵍ)) *ᵍ
                        (sys.rhoM.toFun p.2 *ᵍ sys.rhoM.toFun zM *ᵍ (sys.rhoM.toFun p.2)⁻¹ᵍ) =
                      sys.rhoP.toFun p'.1 *ᵍ (sys.rhoP.toFun zP *ᵍ (sys.rhoP.toFun p.1)⁻¹ᵍ) := by
            rw [Grp.mul_assoc (sys.rhoP.toFun p'.1 *ᵍ _)]
            have hCancel : (sys.rhoM.toFun p.2 *ᵍ (sys.rhoM.toFun zM)⁻¹ᵍ *ᵍ (sys.rhoM.toFun p.2)⁻¹ᵍ) *ᵍ
                           (sys.rhoM.toFun p.2 *ᵍ sys.rhoM.toFun zM *ᵍ (sys.rhoM.toFun p.2)⁻¹ᵍ) = eᵍ := by
              simp only [Grp.mul_assoc]
              rw [← Grp.mul_assoc (sys.rhoM.toFun p.2)⁻¹ᵍ, Grp.inv_mul_cancel, Grp.one_mul,
                  ← Grp.mul_assoc (sys.rhoM.toFun zM)⁻¹ᵍ, Grp.inv_mul_cancel, Grp.one_mul,
                  mul_inv_cancel]
            rw [hCancel, Grp.mul_one]
          rw [hLHS, hRHS] at hStep
          exact hStep
        exact hR2.symm
      rw [Grp.mul_assoc, Grp.mul_assoc]
      exact hA
    refine ⟨⟨(hP, hM), hBound⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · dsimp [GrpAct.act, gluedField, hP]
      rw [← GrpAct.mul_act, Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one,
          GrpAct.mul_act, hzP]
    · dsimp [GrpAct.act, gluedField, hM]
      rw [← GrpAct.mul_act, Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one,
          GrpAct.mul_act, hzM]

noncomputable def twistPair (γ : { γ : sys.GS // sys.KSReal φP γ }) : sys.GP × sys.GM :=
  (Classical.choose γ.2.2, Classical.choose (Classical.choose_spec γ.2.2))

theorem twistPair_spec (γ : { γ : sys.GS // sys.KSReal φP γ }) :
    (sys.rhoP.toFun (sys.twistPair φP γ).1)⁻¹ᵍ *ᵍ sys.rhoM.toFun (sys.twistPair φP γ).2 = γ.1 :=
  Classical.choose_spec (Classical.choose_spec γ.2.2)

theorem twistPair_valid (hMatch : sys.rP φP = sys.rM φM)
    (γ : { γ : sys.GS // sys.KSReal φP γ }) :
    sys.ValidPair φP φM (sys.twistPair φP γ) := by
  rw [sys.validPair_matched_iff φP φM hMatch, sys.twistPair_spec φP γ]
  exact γ.2.1

noncomputable def gluedAtTwist (hMatch : sys.rP φP = sys.rM φM)
    (γ : { γ : sys.GS // sys.KSReal φP γ }) : sys.GluingVariety φP φM :=
  ⟨sys.gluedState φP φM (sys.twistPair φP γ) (sys.twistPair_valid φP φM hMatch γ),
   ⟨sys.twistPair φP γ, sys.twistPair_valid φP φM hMatch γ, rfl⟩⟩

/-- **MAIN THEOREM 1 (Exact Finite Non-Perturbative Gluing Variety Bijection):**
    The map `γ ↦ [φ(γ)]` descends to an exact bijection between the double-coset space
    `Z_+^S \ K_S^real / Z_-^S` and `GluingVariety φP φM`. -/
noncomputable def doubleCosetToVariety (hMatch : sys.rP φP = sys.rM φM) :
    sys.DoubleCosetSpace φP φM → sys.GluingVariety φP φM :=
  Quotient.lift (sys.gluedAtTwist φP φM hMatch) (by
    intro γ γ' hDC
    apply Subtype.ext
    dsimp [gluedAtTwist]
    rw [sys.gluedState_eq_iff_doubleCoset φP φM hMatch]
    let g1 : { x : sys.GS // sys.KSReal φP x } :=
      ⟨(sys.rhoP.toFun (sys.twistPair φP γ).1)⁻¹ᵍ *ᵍ
          sys.rhoM.toFun (sys.twistPair φP γ).2,
       ⟨(sys.validPair_matched_iff φP φM hMatch (sys.twistPair φP γ)).mp
          (sys.twistPair_valid φP φM hMatch γ),
        (sys.twistPair φP γ).1, (sys.twistPair φP γ).2, rfl⟩⟩
    let g2 : { x : sys.GS // sys.KSReal φP x } :=
      ⟨(sys.rhoP.toFun (sys.twistPair φP γ').1)⁻¹ᵍ *ᵍ
          sys.rhoM.toFun (sys.twistPair φP γ').2,
       ⟨(sys.validPair_matched_iff φP φM hMatch (sys.twistPair φP γ')).mp
          (sys.twistPair_valid φP φM hMatch γ'),
        (sys.twistPair φP γ').1, (sys.twistPair φP γ').2, rfl⟩⟩
    have h1 : g1 = γ := Subtype.ext (sys.twistPair_spec φP γ)
    have h2 : g2 = γ' := Subtype.ext (sys.twistPair_spec φP γ')
    change sys.DoubleCosetRel φP φM g1 g2
    rw [h1, h2]
    exact hDC)

theorem doubleCosetToVariety_bijective (hMatch : sys.rP φP = sys.rM φM) :
    Bijective (sys.doubleCosetToVariety φP φM hMatch) := by
  constructor
  · intro q1 q2 hEq
    refine Quotient.inductionOn q1 (fun γ1 => Quotient.inductionOn q2 (fun γ2 => ?_)) hEq
    intro h
    have hState : sys.gluedState φP φM (sys.twistPair φP γ1) (sys.twistPair_valid φP φM hMatch γ1) =
                  sys.gluedState φP φM (sys.twistPair φP γ2) (sys.twistPair_valid φP φM hMatch γ2) :=
      congrArg Subtype.val h
    rw [sys.gluedState_eq_iff_doubleCoset φP φM hMatch] at hState
    let g1 : { x : sys.GS // sys.KSReal φP x } :=
      ⟨(sys.rhoP.toFun (sys.twistPair φP γ1).1)⁻¹ᵍ *ᵍ
          sys.rhoM.toFun (sys.twistPair φP γ1).2,
       ⟨(sys.validPair_matched_iff φP φM hMatch (sys.twistPair φP γ1)).mp
          (sys.twistPair_valid φP φM hMatch γ1),
        (sys.twistPair φP γ1).1, (sys.twistPair φP γ1).2, rfl⟩⟩
    let g2 : { x : sys.GS // sys.KSReal φP x } :=
      ⟨(sys.rhoP.toFun (sys.twistPair φP γ2).1)⁻¹ᵍ *ᵍ
          sys.rhoM.toFun (sys.twistPair φP γ2).2,
       ⟨(sys.validPair_matched_iff φP φM hMatch (sys.twistPair φP γ2)).mp
          (sys.twistPair_valid φP φM hMatch γ2),
        (sys.twistPair φP γ2).1, (sys.twistPair φP γ2).2, rfl⟩⟩
    have h1 : g1 = γ1 := Subtype.ext (sys.twistPair_spec φP γ1)
    have h2 : g2 = γ2 := Subtype.ext (sys.twistPair_spec φP γ2)
    have hState' : sys.DoubleCosetRel φP φM g1 g2 := hState
    rw [h1, h2] at hState'
    exact Quotient.sound hState'
  · rintro ⟨s, ⟨p, hp, rfl⟩⟩
    let γ : { x : sys.GS // sys.KSReal φP x } :=
      ⟨(sys.rhoP.toFun p.1)⁻¹ᵍ *ᵍ sys.rhoM.toFun p.2,
       ⟨(sys.validPair_matched_iff φP φM hMatch p).mp hp, p.1, p.2, rfl⟩⟩
    refine ⟨Quotient.mk _ γ, ?_⟩
    apply Subtype.ext
    change sys.gluedState φP φM (sys.twistPair φP γ) (sys.twistPair_valid φP φM hMatch γ) =
           sys.gluedState φP φM p hp
    rw [sys.gluedState_eq_iff_doubleCoset φP φM hMatch]
    let g1 : { x : sys.GS // sys.KSReal φP x } :=
      ⟨(sys.rhoP.toFun (sys.twistPair φP γ).1)⁻¹ᵍ *ᵍ
          sys.rhoM.toFun (sys.twistPair φP γ).2,
       ⟨(sys.validPair_matched_iff φP φM hMatch (sys.twistPair φP γ)).mp
          (sys.twistPair_valid φP φM hMatch γ),
        (sys.twistPair φP γ).1, (sys.twistPair φP γ).2, rfl⟩⟩
    have h1 : g1 = γ := Subtype.ext (sys.twistPair_spec φP γ)
    change sys.DoubleCosetRel φP φM g1 γ
    rw [h1]
    exact sys.doubleCosetRel_refl φP φM γ

-- ============================================================================
-- PART IV: Boundary Stabilizer & DES Dichotomy Theorems
-- ============================================================================

def oneKS : { γ : sys.GS // sys.KSReal φP γ } :=
  ⟨eᵍ, ⟨sys.KS_one φP, eᵍ, eᵍ, by rw [sys.rhoP.map_one, sys.rhoM.map_one, one_inv, Grp.one_mul]⟩⟩

/-- **MAIN THEOREM 2a (Boundary-Stabilizer Triviality Criterion):**
    A boundary stabilizer `γ ∈ K_S^real` yields the same global state as the identity
    gluing `[φ(1)]` IF AND ONLY IF `γ ∈ Z_+^S · Z_-^S`. -/
theorem boundary_stabilizer_trivial_iff (hMatch : sys.rP φP = sys.rM φM)
    (γ : { γ : sys.GS // sys.KSReal φP γ }) :
    sys.doubleCosetToVariety φP φM hMatch (Quotient.mk _ γ) =
      sys.doubleCosetToVariety φP φM hMatch (Quotient.mk _ (sys.oneKS φP)) ↔
      ∃ zP : sys.GS, ∃ zM : sys.GS, sys.ZPS φP zP ∧ sys.ZMS φM zM ∧ γ.1 = zP *ᵍ zM := by
  constructor
  · intro hEq
    have hInj := (sys.doubleCosetToVariety_bijective φP φM hMatch).1 _ _ hEq
    have hDC : sys.DoubleCosetRel φP φM γ (sys.oneKS φP) := Quotient.exact hInj
    rcases hDC with ⟨zP, zM, hzP, hzM, h1⟩
    refine ⟨zP⁻¹ᵍ, zM, sys.ZPS_inv φP hzP, hzM, ?_⟩
    have h2 : zP⁻¹ᵍ *ᵍ (eᵍ : sys.GS) *ᵍ zM = zP⁻¹ᵍ *ᵍ (zP *ᵍ γ.1 *ᵍ zM⁻¹ᵍ) *ᵍ zM :=
      congrArg (fun x => zP⁻¹ᵍ *ᵍ x *ᵍ zM) h1
    have h3 : zP⁻¹ᵍ *ᵍ (zP *ᵍ γ.1 *ᵍ zM⁻¹ᵍ) *ᵍ zM = γ.1 := by
      simp only [Grp.mul_assoc]
      rw [Grp.inv_mul_cancel, Grp.mul_one, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
    rw [Grp.mul_one, h3] at h2
    exact h2.symm
  · rintro ⟨zP, zM, hzP, hzM, hProd⟩
    apply congrArg (sys.doubleCosetToVariety φP φM hMatch)
    apply Quotient.sound
    refine ⟨zP⁻¹ᵍ, zM, sys.ZPS_inv φP hzP, hzM, ?_⟩
    change (eᵍ : sys.GS) = zP⁻¹ᵍ *ᵍ γ.1 *ᵍ zM⁻¹ᵍ
    rw [hProd, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul, mul_inv_cancel]

/-- **MAIN THEOREM 2b (Non-Extendible Boundary Stabilizers Label Distinct Gluings):**
    If `γ ∉ Z_+^S · Z_-^S` (in particular, a non-extendible boundary stabilizer
    not in `Z_+^S` or `Z_-^S`, and not factoring as a product of bulk stabilizers),
    then `[φ(γ)] ≠ [φ(1)]`. -/
theorem boundary_stabilizer_nonextendible_distinct (hMatch : sys.rP φP = sys.rM φM)
    (γ : { γ : sys.GS // sys.KSReal φP γ })
    (hNon : ¬ ∃ zP : sys.GS, ∃ zM : sys.GS, sys.ZPS φP zP ∧ sys.ZMS φM zM ∧ γ.1 = zP *ᵍ zM) :
    sys.doubleCosetToVariety φP φM hMatch (Quotient.mk _ γ) ≠
      sys.doubleCosetToVariety φP φM hMatch (Quotient.mk _ (sys.oneKS φP)) :=
  fun h => hNon ((sys.boundary_stabilizer_trivial_iff φP φM hMatch γ).mp h)

/-- **MAIN THEOREM 2c (Collapse when one side stabilizes all of K_S^real):** -/
theorem variety_collapses_of_ZPS_eq_KSReal
    (hFull : ∀ γ : sys.GS, sys.KSReal φP γ → sys.ZPS φP γ) :
    ∀ q1 q2 : sys.DoubleCosetSpace φP φM, q1 = q2 := by
  intro q1 q2
  refine Quotient.inductionOn q1 (fun γ1 => Quotient.inductionOn q2 (fun γ2 => ?_))
  apply Quotient.sound
  have h1 : sys.ZPS φP γ1.1 := hFull γ1.1 γ1.2
  have h2 : sys.ZPS φP γ2.1 := hFull γ2.1 γ2.2
  refine ⟨γ2.1 *ᵍ γ1.1⁻¹ᵍ, eᵍ, sys.ZPS_mul φP h2 (sys.ZPS_inv φP h1), sys.ZMS_one φM, ?_⟩
  rw [one_inv, Grp.mul_one, Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]

theorem variety_collapses_of_ZMS_eq_KSReal
    (hFull : ∀ γ : sys.GS, sys.KSReal φP γ → sys.ZMS φM γ) :
    ∀ q1 q2 : sys.DoubleCosetSpace φP φM, q1 = q2 := by
  intro q1 q2
  refine Quotient.inductionOn q1 (fun γ1 => Quotient.inductionOn q2 (fun γ2 => ?_))
  apply Quotient.sound
  have h1 : sys.ZMS φM γ1.1 := hFull γ1.1 γ1.2
  have h2 : sys.ZMS φM γ2.1 := hFull γ2.1 γ2.2
  refine ⟨eᵍ, γ2.1⁻¹ᵍ *ᵍ γ1.1, sys.ZPS_one φP, sys.ZMS_mul φM (sys.ZMS_inv φM h2) h1, ?_⟩
  rw [Grp.one_mul, mul_inv, inv_inv, ← Grp.mul_assoc, mul_inv_cancel, Grp.one_mul]

/-- **MAIN THEOREM 2d (Full Boundary-Stabilizer Subgroup Recovery when Z_+^S = Z_-^S = {1}):** -/
theorem doubleCosetRel_eq_iff_of_trivial_bulk_stabs
    (hZP : ∀ z : sys.GS, sys.ZPS φP z → z = eᵍ)
    (hZM : ∀ z : sys.GS, sys.ZMS φM z → z = eᵍ)
    (γ1 γ2 : { γ : sys.GS // sys.KSReal φP γ }) :
    sys.DoubleCosetRel φP φM γ1 γ2 ↔ γ1.1 = γ2.1 := by
  constructor
  · rintro ⟨zP, zM, hzP, hzM, hEq⟩
    rw [hZP zP hzP, hZM zM hzM, one_inv, Grp.one_mul, Grp.mul_one] at hEq
    exact hEq.symm
  · intro hEq
    have hSub : γ1 = γ2 := Subtype.ext hEq
    subst hSub
    exact sys.doubleCosetRel_refl φP φM γ1

/-- **MAIN THEOREM 2e (Subsystem-Gauge / DES Realization & Bulk-Lift Independence):**
    When `rhoM` is surjective, every `k ∈ K_S` is realized by a pure `-`-subsystem
    gauge transformation `(1, gM)` leaving `φ_+` fixed and `[φ_-]` invariant, and any two
    bulk extensions `gM, gM'` with `rhoM gM = rhoM gM' = k` yield the exact same
    global physical state. -/
theorem boundary_stabilizer_DES_realization (hMatch : sys.rP φP = sys.rM φM)
    (hSurjM : Surjective sys.rhoM.toFun)
    (k : sys.GS) (hk : sys.KS φP k) :
    ∃ gM : sys.GM, sys.rhoM.toFun gM = k ∧
      ∃ hv : sys.ValidPair φP φM (eᵍ, gM),
        (∀ gM' : sys.GM, sys.rhoM.toFun gM' = k →
          ∀ hv' : sys.ValidPair φP φM (eᵍ, gM'),
            sys.gluedState φP φM (eᵍ, gM) hv = sys.gluedState φP φM (eᵍ, gM') hv') := by
  rcases hSurjM k with ⟨gM, hgM⟩
  have hv : sys.ValidPair φP φM (eᵍ, gM) := by
    rw [sys.validPair_matched_iff φP φM hMatch]
    dsimp
    rw [sys.rhoP.map_one, one_inv, Grp.one_mul, hgM]
    exact hk
  refine ⟨gM, hgM, hv, fun gM' hgM' hv' => ?_⟩
  rw [sys.gluedState_eq_iff_doubleCoset φP φM hMatch]
  have hSame : (sys.rhoP.toFun (eᵍ : sys.GP))⁻¹ᵍ *ᵍ sys.rhoM.toFun gM =
               (sys.rhoP.toFun (eᵍ : sys.GP))⁻¹ᵍ *ᵍ sys.rhoM.toFun gM' := by
    rw [hgM, hgM']
  have hSub : (⟨(sys.rhoP.toFun (eᵍ : sys.GP))⁻¹ᵍ *ᵍ sys.rhoM.toFun gM,
                ⟨(sys.validPair_matched_iff φP φM hMatch (eᵍ, gM)).mp hv, eᵍ, gM, rfl⟩⟩ :
               { x : sys.GS // sys.KSReal φP x }) =
              ⟨(sys.rhoP.toFun (eᵍ : sys.GP))⁻¹ᵍ *ᵍ sys.rhoM.toFun gM',
                ⟨(sys.validPair_matched_iff φP φM hMatch (eᵍ, gM')).mp hv', eᵍ, gM', rfl⟩⟩ :=
    Subtype.ext hSame
  rw [hSub]
  exact sys.doubleCosetRel_refl φP φM _

end Matched
end GluingSystem

-- ============================================================================
-- PART V: Gauge-Invariant Relational Separation (Holonomy + Dressed Matter)
-- ============================================================================

section RelationalSeparation

variable (G : Type u) (V : Type v) [Grp G] [GrpAct G V]

def conjG (g x : G) : G := g *ᵍ x *ᵍ g⁻¹ᵍ

theorem conjG_one (x : G) : conjG G (eᵍ : G) x = x := by
  dsimp [conjG]; rw [one_inv, Grp.one_mul, Grp.mul_one]

theorem conjG_mul (a b x : G) : conjG G (a *ᵍ b) x = conjG G a (conjG G b x) := by
  dsimp [conjG]; rw [mul_inv]; simp only [Grp.mul_assoc]

structure HolonomyMatterData where
  Hplus : List G
  PsiPlus : List V
  Hminus : List G
  PsiMinus : List V
  B_S : List G
  PsiS : List V

def diagAct (g : G) (d : HolonomyMatterData G V) : HolonomyMatterData G V where
  Hplus := d.Hplus.map (conjG G g)
  PsiPlus := d.PsiPlus.map (fun v => g •ᵍ v)
  Hminus := d.Hminus.map (conjG G g)
  PsiMinus := d.PsiMinus.map (fun v => g •ᵍ v)
  B_S := d.B_S.map (conjG G g)
  PsiS := d.PsiS.map (fun v => g •ᵍ v)

def SameDiagOrbit (d1 d2 : HolonomyMatterData G V) : Prop :=
  ∃ g : G, diagAct G V g d1 = d2

def HM_KS (B_S : List G) (PsiS : List V) (k : G) : Prop :=
  (∀ b ∈ B_S, conjG G k b = b) ∧ (∀ v ∈ PsiS, k •ᵍ v = v)

def HM_Stab (H : List G) (Psi : List V) (B_S : List G) (PsiS : List V) (z : G) : Prop :=
  HM_KS G V B_S PsiS z ∧
    (∀ h ∈ H, conjG G z h = h) ∧ (∀ v ∈ Psi, z •ᵍ v = v)

def gluedRelationalData (Hplus Hminus B_S : List G) (PsiPlus PsiMinus PsiS : List V)
    (k : G) : HolonomyMatterData G V where
  Hplus := Hplus
  PsiPlus := PsiPlus
  Hminus := Hminus.map (conjG G k)
  PsiMinus := PsiMinus.map (fun v => k •ᵍ v)
  B_S := B_S
  PsiS := PsiS

private theorem list_map_id_iff {α : Type w} (f : α → α) (l : List α) :
    l.map f = l ↔ ∀ x ∈ l, f x = x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.cons.injEq, List.mem_cons]
    constructor
    · rintro ⟨ha, ht⟩ x (rfl | hx)
      · exact ha
      · exact (ih.mp ht) x hx
    · intro h
      exact ⟨h a (Or.inl rfl), ih.mpr (fun x hx => h x (Or.inr hx))⟩

private theorem list_map_conj_eq_map_conj {α : Type w} (f1 f2 : α → α) (l : List α) :
    l.map f1 = l.map f2 ↔ ∀ x ∈ l, f1 x = f2 x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.cons.injEq, List.mem_cons]
    constructor
    · rintro ⟨ha, ht⟩ x (rfl | hx)
      · exact ha
      · exact (ih.mp ht) x hx
    · intro h
      exact ⟨h a (Or.inl rfl), ih.mpr (fun x hx => h x (Or.inr hx))⟩

/-- **MAIN THEOREM 3 (Exact Gauge-Invariant Relational Orbit Separation):**
    Two boundary twists `k, k' ∈ K_S` belong to the same double coset `Z_+ \ K_S / Z_-`
    IF AND ONLY IF their glued cross-boundary holonomy-matter tuples
    `(H_+, Ψ_+, Ad_k(H_-), k • Ψ_-, B_S, Ψ_S)` lie in the same simultaneous
    diagonal `G`-orbit! Hence every `G`-invariant observable (Wilson loops and
    dressed matter invariants) agrees on identical double cosets, and any separating
    family of `G`-invariants separates distinct double cosets. -/
theorem double_coset_iff_relational_orbit
    (Hplus Hminus B_S : List G) (PsiPlus PsiMinus PsiS : List V)
    (k k' : G) (hk : HM_KS G V B_S PsiS k) (hk' : HM_KS G V B_S PsiS k') :
    (∃ zP zM : G,
        HM_Stab G V Hplus PsiPlus B_S PsiS zP ∧
        HM_Stab G V Hminus PsiMinus B_S PsiS zM ∧
        k' = zP *ᵍ k *ᵍ zM⁻¹ᵍ) ↔
      SameDiagOrbit G V
        (gluedRelationalData G V Hplus Hminus B_S PsiPlus PsiMinus PsiS k)
        (gluedRelationalData G V Hplus Hminus B_S PsiPlus PsiMinus PsiS k') := by
  constructor
  · rintro ⟨zP, zM, ⟨hzPS, hzPH, hzPP⟩, ⟨hzMS, hzMH, hzPM⟩, hk'Eq⟩
    refine ⟨zP, ?_⟩
    dsimp [diagAct, gluedRelationalData]
    congr 1
    · exact (list_map_id_iff (conjG G zP) Hplus).mpr hzPH
    · exact (list_map_id_iff (fun v => zP •ᵍ v) PsiPlus).mpr hzPP
    · rw [List.map_map]
      apply (list_map_conj_eq_map_conj _ _ Hminus).mpr
      intro h hh
      dsimp [Function.comp]
      rw [← conjG_mul G, hk'Eq]
      have hInv : zM⁻¹ᵍ *ᵍ h *ᵍ (zM⁻¹ᵍ)⁻¹ᵍ = h := by
        rw [inv_inv]
        have := hzMH h hh
        dsimp [conjG] at this
        have hStep := congrArg (fun x => zM⁻¹ᵍ *ᵍ x *ᵍ zM) this
        have hL : zM⁻¹ᵍ *ᵍ (zM *ᵍ h *ᵍ zM⁻¹ᵍ) *ᵍ zM = h := by
          simp only [Grp.mul_assoc]
          rw [Grp.inv_mul_cancel, Grp.mul_one, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
        rw [hL] at hStep
        exact hStep.symm
      rw [conjG_mul G (zP *ᵍ k) zM⁻¹ᵍ h]
      dsimp [conjG] at hInv ⊢
      rw [hInv]
    · rw [List.map_map]
      apply (list_map_conj_eq_map_conj _ _ PsiMinus).mpr
      intro v hv
      dsimp [Function.comp]
      rw [← GrpAct.mul_act, hk'Eq, GrpAct.mul_act, GrpAct.mul_act]
      have hInvV : zM⁻¹ᵍ •ᵍ v = v := by
        calc zM⁻¹ᵍ •ᵍ v = zM⁻¹ᵍ •ᵍ (zM •ᵍ v) := by rw [hzPM v hv]
          _ = v := inv_act_cancel zM v
      rw [hInvV, GrpAct.mul_act]
    · exact (list_map_id_iff (conjG G zP) B_S).mpr hzPS.1
    · exact (list_map_id_iff (fun v => zP •ᵍ v) PsiS).mpr hzPS.2
  · rintro ⟨g, hDiag⟩
    have hHp : ∀ h ∈ Hplus, conjG G g h = h :=
      (list_map_id_iff (conjG G g) Hplus).mp (congrArg HolonomyMatterData.Hplus hDiag)
    have hPp : ∀ v ∈ PsiPlus, g •ᵍ v = v :=
      (list_map_id_iff (fun v => g •ᵍ v) PsiPlus).mp (congrArg HolonomyMatterData.PsiPlus hDiag)
    have hBS : ∀ b ∈ B_S, conjG G g b = b :=
      (list_map_id_iff (conjG G g) B_S).mp (congrArg HolonomyMatterData.B_S hDiag)
    have hPS : ∀ v ∈ PsiS, g •ᵍ v = v :=
      (list_map_id_iff (fun v => g •ᵍ v) PsiS).mp (congrArg HolonomyMatterData.PsiS hDiag)
    have hHm : ∀ h ∈ Hminus, conjG G (g *ᵍ k) h = conjG G k' h := by
      have hm := congrArg HolonomyMatterData.Hminus hDiag
      dsimp [diagAct, gluedRelationalData] at hm
      rw [List.map_map] at hm
      have hm' := (list_map_conj_eq_map_conj _ _ Hminus).mp hm
      intro h hh
      simpa [Function.comp, conjG_mul] using hm' h hh
    have hPm : ∀ v ∈ PsiMinus, (g *ᵍ k) •ᵍ v = k' •ᵍ v := by
      have pm := congrArg HolonomyMatterData.PsiMinus hDiag
      dsimp [diagAct, gluedRelationalData] at pm
      rw [List.map_map] at pm
      have pm' := (list_map_conj_eq_map_conj _ _ PsiMinus).mp pm
      intro v hv
      simpa [Function.comp, GrpAct.mul_act] using pm' v hv
    let zM := k'⁻¹ᵍ *ᵍ g *ᵍ k
    have hk'_inv : HM_KS G V B_S PsiS k'⁻¹ᵍ := by
      constructor
      · intro b hb
        have := hk'.1 b hb
        dsimp [conjG] at this ⊢
        have hStep := congrArg (fun x => k'⁻¹ᵍ *ᵍ x *ᵍ k') this
        have hL : k'⁻¹ᵍ *ᵍ (k' *ᵍ b *ᵍ k'⁻¹ᵍ) *ᵍ k' = b := by
          simp only [Grp.mul_assoc]
          rw [Grp.inv_mul_cancel, Grp.mul_one, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
        rw [hL] at hStep
        rw [inv_inv]; exact hStep.symm
      · intro v hv
        calc k'⁻¹ᵍ •ᵍ v = k'⁻¹ᵍ •ᵍ (k' •ᵍ v) := by rw [hk'.2 v hv]
          _ = v := inv_act_cancel k' v
    have hzMS : HM_KS G V B_S PsiS zM := by
      constructor
      · intro b hb; dsimp [zM]; rw [conjG_mul G, conjG_mul G, hk.1 b hb, hBS b hb, hk'_inv.1 b hb]
      · intro v hv; dsimp [zM]; rw [GrpAct.mul_act, GrpAct.mul_act, hk.2 v hv, hPS v hv, hk'_inv.2 v hv]
    have hzMH : ∀ h ∈ Hminus, conjG G zM h = h := by
      intro h hh
      have h1 := hHm h hh
      dsimp [zM]
      rw [Grp.mul_assoc, conjG_mul G, h1]
      dsimp [conjG]
      simp only [Grp.mul_assoc]
      rw [inv_inv, Grp.inv_mul_cancel, Grp.mul_one, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
    have hzMP : ∀ v ∈ PsiMinus, zM •ᵍ v = v := by
      intro v hv
      have h1 := hPm v hv
      dsimp [zM]
      rw [Grp.mul_assoc, GrpAct.mul_act, h1, inv_act_cancel]
    refine ⟨g, zM, ⟨⟨hBS, hPS⟩, hHp, hPp⟩, ⟨hzMS, hzMH, hzMP⟩, ?_⟩
    dsimp [zM]
    rw [mul_inv, mul_inv, inv_inv]
    simp only [Grp.mul_assoc]
    rw [← Grp.mul_assoc k, mul_inv_cancel, Grp.one_mul, ← Grp.mul_assoc g, mul_inv_cancel, Grp.one_mul]

/-- Any global gauge-invariant observable `F : HolonomyMatterData G V → α`
    takes identical values on gluings in the same double coset. -/
theorem gauge_invariant_observable_constant {α : Type w}
    (F : HolonomyMatterData G V → α)
    (hInv : ∀ (g : G) (d : HolonomyMatterData G V), F (diagAct G V g d) = F d)
    (Hplus Hminus B_S : List G) (PsiPlus PsiMinus PsiS : List V)
    (k k' : G) (hk : HM_KS G V B_S PsiS k) (hk' : HM_KS G V B_S PsiS k')
    (hDC : ∃ zP zM : G,
      HM_Stab G V Hplus PsiPlus B_S PsiS zP ∧
      HM_Stab G V Hminus PsiMinus B_S PsiS zM ∧
      k' = zP *ᵍ k *ᵍ zM⁻¹ᵍ) :
    F (gluedRelationalData G V Hplus Hminus B_S PsiPlus PsiMinus PsiS k) =
    F (gluedRelationalData G V Hplus Hminus B_S PsiPlus PsiMinus PsiS k') := by
  rcases (double_coset_iff_relational_orbit G V Hplus Hminus B_S PsiPlus PsiMinus PsiS k k' hk hk').mp hDC with ⟨g, hg⟩
  rw [← hg, hInv]

end RelationalSeparation

-- ============================================================================
-- PART VI: Boundary-Matter Dichotomy & Concrete Non-Abelian S_3 Theorems
-- ============================================================================

section BoundaryMatterDichotomy

variable (G : Type u) (V : Type v) [Grp G] [GrpAct G V]

/-- **Case (3a): Vanishing boundary matter jet (`PsiS = []`):**
    `K_S` reduces purely to the boundary connection stabilizer `K_S^A`. -/
theorem boundary_matter_vanishing_iff (B_S : List G) (k : G) :
    HM_KS G V B_S [] k ↔ (∀ b ∈ B_S, conjG G k b = b) := by
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, fun _ hv => nomatch hv⟩

/-- **Case (3b-i): Free boundary matter orbit (`Stab_G(v_0) = {1}` for some `v_0 ∈ PsiS`):**
    `K_S` collapses to `{1}`, hence every double coset collapses to a single point. -/
theorem boundary_matter_free_orbit_collapse
    (B_S : List G) (PsiS : List V) (v0 : V) (hv0 : v0 ∈ PsiS)
    (hFree : ∀ k : G, k •ᵍ v0 = v0 → k = eᵍ)
    (k : G) (hk : HM_KS G V B_S PsiS k) :
    k = eᵍ :=
  hFree k (hk.2 v0 hv0)

/-- **Case (3b-ii): Compatible non-vanishing boundary matter with non-trivial isotropy:**
    Provided `v ∈ PsiS` has non-trivial isotropy commuting with `B_S`, `K_S` remains non-trivial. -/
theorem boundary_matter_partial_isotropy_exists
    (B_S : List G) (PsiS : List V) (k : G)
    (hkNe : k ≠ eᵍ) (hkBS : ∀ b ∈ B_S, conjG G k b = b) (hkPsi : ∀ v ∈ PsiS, k •ᵍ v = v) :
    ∃ x : G, x ≠ eᵍ ∧ HM_KS G V B_S PsiS x :=
  ⟨k, hkNe, hkBS, hkPsi⟩

end BoundaryMatterDichotomy

-- ============================================================================
-- Concrete Non-Abelian Group S_3 & Machine-Checked Witness Theorems
-- ============================================================================

/-- The non-Abelian symmetric group $S_3$ of order 6:
    `r` is the 3-cycle $(0\,1\,2)$, `s` is the transposition $(0\,1)$,
    with $r^3 = e$, $s^2 = e$, $s r = r^2 s$. -/
inductive S3 : Type
  | e | r | r2 | s | sr | sr2
  deriving DecidableEq, Repr

namespace S3

def mul : S3 → S3 → S3
  | e, x => x
  | x, e => x
  | r, r => r2 | r, r2 => e | r, s => sr2 | r, sr => s | r, sr2 => sr
  | r2, r => e | r2, r2 => r | r2, s => sr | r2, sr => sr2 | r2, sr2 => s
  | s, r => sr | s, r2 => sr2 | s, s => e | s, sr => r | s, sr2 => r2
  | sr, r => sr2 | sr, r2 => s | sr, s => r2 | sr, sr => e | sr, sr2 => r
  | sr2, r => s | sr2, r2 => sr | sr2, s => r | sr2, sr => r2 | sr2, sr2 => e

def inv : S3 → S3
  | e => e | r => r2 | r2 => r | s => s | sr => sr | sr2 => sr2

private theorem mul_assoc_S3 (a b c : S3) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem one_mul_S3 (a : S3) : mul e a = a := by cases a <;> rfl
private theorem mul_one_S3 (a : S3) : mul a e = a := by cases a <;> rfl
private theorem inv_mul_S3 (a : S3) : mul (inv a) a = e := by cases a <;> rfl

instance : Grp S3 where
  mul := mul
  one := e
  inv := inv
  mul_assoc := mul_assoc_S3
  one_mul := one_mul_S3
  mul_one := mul_one_S3
  inv_mul_cancel := inv_mul_S3

inductive Pt3 : Type
  | p0 | p1 | p2
  deriving DecidableEq, Repr

/-- Standard 3-point permutation action of `S3` on `Pt3`. -/
def actPt3 : S3 → Pt3 → Pt3
  | e, i => i
  | r, .p0 => .p1 | r, .p1 => .p2 | r, .p2 => .p0
  | r2, .p0 => .p2 | r2, .p1 => .p0 | r2, .p2 => .p1
  | s, .p0 => .p1 | s, .p1 => .p0 | s, .p2 => .p2
  | sr, .p0 => .p0 | sr, .p1 => .p2 | sr, .p2 => .p1
  | sr2, .p0 => .p2 | sr2, .p1 => .p1 | sr2, .p2 => .p0

private theorem one_act_Pt3 (x : Pt3) : actPt3 e x = x := by cases x <;> rfl

private theorem mul_act_Pt3 (a b : S3) (x : Pt3) :
    actPt3 (a *ᵍ b) x = actPt3 a (actPt3 b x) := by
  change actPt3 (mul a b) x = actPt3 a (actPt3 b x)
  cases a <;> cases b <;> cases x <;> rfl

instance : GrpAct S3 Pt3 where
  act := actPt3
  one_act := one_act_Pt3
  mul_act := mul_act_Pt3

/-- Number of fixed points in `Pt3`: the character of the permutation representation of `S3`,
    invariant under conjugation! -/
def chiPerm (g : S3) : Nat :=
  match g with
  | e => 3
  | r => 0
  | r2 => 0
  | s => 1
  | sr => 1
  | sr2 => 1

theorem chiPerm_conj (g x : S3) : chiPerm (conjG S3 g x) = chiPerm x := by
  cases g <;> cases x <;> rfl

/-- Cross-boundary Wilson loop observable on `HolonomyMatterData S3 Pt3`:
    `(chiPerm(h_+1 * m_1'), chiPerm(h_+2 * m_1'), chiPerm(h_+2 * m_2'))`. -/
def wilsonTriple (d : HolonomyMatterData S3 Pt3) : Nat × Nat × Nat :=
  match d.Hplus, d.Hminus with
  | h1 :: h2 :: _, m1 :: m2 :: _ => (chiPerm (h1 *ᵍ m1), chiPerm (h2 *ᵍ m1), chiPerm (h2 *ᵍ m2))
  | _, _ => (0, 0, 0)

theorem wilsonTriple_diag_invariant (g : S3) (d : HolonomyMatterData S3 Pt3) :
    wilsonTriple (diagAct S3 Pt3 g d) = wilsonTriple d := by
  rcases d with ⟨Hp, Pp, Hm, Pm, Bs, Ps⟩
  cases Hp with
  | nil => simp [wilsonTriple, diagAct]
  | cons h1 t1 =>
    cases t1 with
    | nil => simp [wilsonTriple, diagAct]
    | cons h2 hp =>
      cases Hm with
      | nil => simp [wilsonTriple, diagAct]
      | cons m1 tm =>
        cases tm with
        | nil => simp [wilsonTriple, diagAct]
        | cons m2 hm =>
          simp only [wilsonTriple, diagAct, List.map_cons]
          have hA : conjG S3 g h1 *ᵍ conjG S3 g m1 = conjG S3 g (h1 *ᵍ m1) := by
            simp only [conjG, Grp.mul_assoc]
            rw [← Grp.mul_assoc g⁻¹ᵍ, Grp.inv_mul_cancel, Grp.one_mul]
          have hB : conjG S3 g h2 *ᵍ conjG S3 g m1 = conjG S3 g (h2 *ᵍ m1) := by
            simp only [conjG, Grp.mul_assoc]
            rw [← Grp.mul_assoc g⁻¹ᵍ, Grp.inv_mul_cancel, Grp.one_mul]
          have hC : conjG S3 g h2 *ᵍ conjG S3 g m2 = conjG S3 g (h2 *ᵍ m2) := by
            simp only [conjG, Grp.mul_assoc]
            rw [← Grp.mul_assoc g⁻¹ᵍ, Grp.inv_mul_cancel, Grp.one_mul]
          rw [hA, hB, hC, chiPerm_conj, chiPerm_conj, chiPerm_conj]

/-- **CONCRETE WITNESS 1 (Pure Yang-Mills Non-Abelian Variety, Zero Matter):**
    For `G = S3`, zero matter, flat boundary `B_S = []`, and irreducible bulk holonomies
    `H_+ = H_- = [s, sr]`, ALL bulk stabilizers are trivial (`Z_+ = Z_- = {e}`),
    so `I ≃ S3` (6 distinct global gluings!), and the Wilson loop triple separates
    `e`, `r`, `s`! -/
theorem S3_pureYM_trivial_bulk_stabs (z : S3) :
    HM_Stab S3 Pt3 [s, sr] [] [] [] z → z = e := by
  rintro ⟨_, hzH, _⟩
  have h1 : conjG S3 z s = s := hzH s (by simp)
  have h2 : conjG S3 z sr = sr := hzH sr (by simp)
  cases z
  · rfl
  · exfalso; revert h1; decide
  · exfalso; revert h1; decide
  · exfalso; revert h2; decide
  · exfalso; revert h1; decide
  · exfalso; revert h1; decide

theorem S3_pureYM_distinct_gluings (k1 k2 : S3)
    (hDC : ∃ zP zM : S3,
      HM_Stab S3 Pt3 [s, sr] [] [] [] zP ∧
      HM_Stab S3 Pt3 [s, sr] [] [] [] zM ∧
      k2 = zP *ᵍ k1 *ᵍ zM⁻¹ᵍ) :
    k1 = k2 := by
  rcases hDC with ⟨zP, zM, hzP, hzM, hEq⟩
  have hp : zP = e := S3_pureYM_trivial_bulk_stabs zP hzP
  have hm : zM = e := S3_pureYM_trivial_bulk_stabs zM hzM
  rw [hp, hm] at hEq
  change k2 = eᵍ *ᵍ k1 *ᵍ eᵍ⁻¹ᵍ at hEq
  rw [one_inv, Grp.one_mul, Grp.mul_one] at hEq
  exact hEq.symm

theorem S3_pureYM_wilson_separates_e_r_s :
    let d := gluedRelationalData S3 Pt3 [s, sr] [s, sr] [] [] [] []
    wilsonTriple (d e) ≠ wilsonTriple (d r) ∧
    wilsonTriple (d e) ≠ wilsonTriple (d s) ∧
    wilsonTriple (d r) ≠ wilsonTriple (d s) := by
  decide

/-- **CONCRETE WITNESS 2 (Genuine Double-Coset Stratification `Z_2 \ S3 / Z_2`):**
    With `K_S = S3` and `Z_+ = Z_- = {e, s}` (`H_+ = H_- = [s]`), `S3` partitions into
    EXACTLY two double cosets of unequal sizes `2` (`{e, s}`) and `4` (`{r, r2, sr, sr2}`),
    proving `Z_+ \ K_S / Z_-` is neither a subgroup nor a quotient group `K_S / H` of `S3`. -/
def IsZ2 (z : S3) : Prop := z = e ∨ z = s

theorem S3_Z2_stabilizer_iff (z : S3) :
    HM_Stab S3 Pt3 [s] [] [] [] z ↔ IsZ2 z := by
  constructor
  · rintro ⟨_, hzH, _⟩
    have h1 : conjG S3 z s = s := hzH s (by simp)
    cases z
    · exact Or.inl rfl
    · exfalso; revert h1; decide
    · exfalso; revert h1; decide
    · exact Or.inr rfl
    · exfalso; revert h1; decide
    · exfalso; revert h1; decide
  · intro hz
    refine ⟨⟨(fun _ hb => by cases hb), (fun _ hv => by cases hv)⟩, ?_, (fun _ hv => by cases hv)⟩
    intro h hh
    simp at hh; subst hh
    rcases hz with rfl | rfl <;> rfl

theorem S3_double_coset_two_strata (k : S3) :
    (∃ zP zM : S3, IsZ2 zP ∧ IsZ2 zM ∧ k = zP *ᵍ e *ᵍ zM⁻¹ᵍ) ∨
    (∃ zP zM : S3, IsZ2 zP ∧ IsZ2 zM ∧ k = zP *ᵍ r *ᵍ zM⁻¹ᵍ) := by
  cases k
  · left; exact ⟨e, e, Or.inl rfl, Or.inl rfl, rfl⟩
  · right; exact ⟨e, e, Or.inl rfl, Or.inl rfl, rfl⟩
  · right; exact ⟨s, s, Or.inr rfl, Or.inr rfl, rfl⟩
  · left; exact ⟨s, e, Or.inr rfl, Or.inl rfl, rfl⟩
  · right; exact ⟨s, e, Or.inr rfl, Or.inl rfl, rfl⟩
  · right; exact ⟨e, s, Or.inl rfl, Or.inr rfl, rfl⟩

theorem S3_double_coset_e_ne_r :
    ¬ ∃ zP zM : S3, IsZ2 zP ∧ IsZ2 zM ∧ r = zP *ᵍ e *ᵍ zM⁻¹ᵍ := by
  rintro ⟨zP, zM, hzP, hzM, hEq⟩
  rcases hzP with rfl | rfl <;> rcases hzM with rfl | rfl <;> cases hEq

/-- **CONCRETE WITNESS 3 (Non-Vanishing Boundary Matter with Non-Trivial Gluing Variety):**
    Even when boundary matter `Psi_S = [Pt3.p0]` is NON-VANISHING on `S`, its isotropy
    subgroup in `S3` is `K_S = {e, sr}` (size 2). With irreducible bulk holonomies
    `H_+ = H_- = [s, sr]`, `Z_+ = Z_- = {e}`, so `sr ≠ e` yields a genuinely distinct
    global gluing (`I ≃ Z_2`, size 2), separated by `wilsonTriple`. -/
theorem S3_nonvanishing_matter_KS_eq_Z2 (k : S3) :
    HM_KS S3 Pt3 [] [Pt3.p0] k ↔ (k = e ∨ k = sr) := by
  constructor
  · rintro ⟨_, hPsi⟩
    have h0 : k •ᵍ Pt3.p0 = Pt3.p0 := hPsi Pt3.p0 (by simp)
    cases k
    · exact Or.inl rfl
    · exfalso; revert h0; decide
    · exfalso; revert h0; decide
    · exfalso; revert h0; decide
    · exact Or.inr rfl
    · exfalso; revert h0; decide
  · intro hk
    refine ⟨(fun _ hb => by cases hb), ?_⟩
    intro v hv; simp at hv; subst hv
    rcases hk with rfl | rfl <;> rfl

theorem S3_nonvanishing_matter_distinct :
    let d := gluedRelationalData S3 Pt3 [s, sr] [s, sr] [] [] [] [Pt3.p0]
    wilsonTriple (d e) ≠ wilsonTriple (d sr) ∧
    (¬ ∃ zP zM : S3,
      HM_Stab S3 Pt3 [s, sr] [] [] [Pt3.p0] zP ∧
      HM_Stab S3 Pt3 [s, sr] [] [] [Pt3.p0] zM ∧
      sr = zP *ᵍ e *ᵍ zM⁻¹ᵍ) := by
  constructor
  · decide
  · rintro ⟨zP, zM, ⟨_, hzPH, _⟩, ⟨_, hzMH, _⟩, hEq⟩
    have hp : zP = e := S3_pureYM_trivial_bulk_stabs zP ⟨⟨(fun _ hb => by cases hb), (fun _ hv => by cases hv)⟩, hzPH, (fun _ hv => by cases hv)⟩
    have hm : zM = e := S3_pureYM_trivial_bulk_stabs zM ⟨⟨(fun _ hb => by cases hb), (fun _ hv => by cases hv)⟩, hzMH, (fun _ hv => by cases hv)⟩
    rw [hp, hm] at hEq
    cases hEq

end S3

end NonAbelianGluing


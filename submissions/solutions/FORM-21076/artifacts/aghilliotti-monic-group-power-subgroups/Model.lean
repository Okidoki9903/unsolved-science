import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped commutatorElement

namespace MonicGroups

abbrev F := ZMod 7
abbrev C2 := ZMod 2
abbrev C3 := ZMod 3

def sign (i : C2) : F := if i = 0 then 1 else -1
def phase (j : C3) : F := if j = 0 then 1 else if j = 1 then 2 else 4

@[simp] theorem sign_zero : sign 0 = 1 := by decide
@[simp] theorem phase_zero : phase 0 = 1 := by decide
theorem sign_add (i j : C2) : sign (i+j) = sign i * sign j := by
  fin_cases i <;> fin_cases j <;> decide
theorem phase_add (i j : C3) : phase (i+j) = phase i * phase j := by
  fin_cases i <;> fin_cases j <;> decide
theorem sign_inv (i : C2) : sign (-i) * sign i = 1 := by
  rw [← sign_add, neg_add_cancel, sign_zero]
theorem phase_inv (j : C3) : phase (-j) * phase j = 1 := by
  rw [← phase_add, neg_add_cancel, phase_zero]

private theorem pow_range_eq_subgroup {G : Type*} [Group G] {H : Subgroup G}
    {k : ℕ} (hk : k.Coprime (Nat.card H)) (mem : ∀ g : G, g ^ k ∈ H) :
    Set.range (fun g : G ↦ g ^ k) = (H : Set G) := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact mem g
  · intro hx
    let y : H := ⟨x,hx⟩
    obtain ⟨r, hr⟩ := exists_pow_eq_self_of_coprime (Nat.Coprime.coprime_dvd_right (orderOf_dvd_natCard y) hk)
    refine ⟨x ^ r, ?_⟩
    change (x ^ r) ^ k = x
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    simpa only [Subgroup.coe_pow] using congrArg Subtype.val hr

private theorem zmod_card (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

private def xPhase (same : Bool) (i : C2) (j : C3) : F :=
  if same then sign i * phase j else sign i

private def yPhase (same : Bool) (j : C3) : F := if same then 1 else phase j

@[simp] private theorem xPhase_zero (same : Bool) : xPhase same 0 0 = 1 := by
  cases same <;> simp [xPhase]

@[simp] private theorem yPhase_zero (same : Bool) : yPhase same 0 = 1 := by
  cases same <;> simp [yPhase]

private theorem xPhase_add (s : Bool) (i i' : C2) (j j' : C3) :
    xPhase s (i+i') (j+j') = xPhase s i j * xPhase s i' j' := by
  cases s
  · simp [xPhase, sign_add]
  · simp [xPhase, sign_add, phase_add]
    ring

private theorem yPhase_add (s : Bool) (j j' : C3) :
    yPhase s (j+j') = yPhase s j * yPhase s j' := by
  cases s <;> simp [yPhase,phase_add]

/-- Same or distinct coordinate for the action of the order-three factor. -/
@[ext] structure A (same : Bool) where
  x : F
  y : F
  i : C2
  j : C3
  deriving DecidableEq

variable {s : Bool}

instance : One (A s) := ⟨⟨0,0,0,0⟩⟩
instance : Mul (A s) := ⟨fun a b =>
  ⟨a.x + xPhase s a.i a.j * b.x,
   a.y + yPhase s a.j * b.y,
   a.i+b.i,a.j+b.j⟩⟩
instance : Inv (A s) := ⟨fun a =>
  ⟨- xPhase s (-a.i) (-a.j) * a.x,-yPhase s (-a.j) * a.y,-a.i,-a.j⟩⟩

theorem aOne : (1 : A s) = ⟨0,0,0,0⟩ := rfl
theorem aMul (a b : A s) :
    a*b = ⟨a.x+xPhase s a.i a.j*b.x, a.y+yPhase s a.j*b.y, a.i+b.i,a.j+b.j⟩ := rfl
theorem aInv (a : A s) :
    a⁻¹ = ⟨-xPhase s (-a.i) (-a.j)*a.x,-yPhase s (-a.j)*a.y,-a.i,-a.j⟩ := rfl

instance : Group (A s) where
  mul_assoc a b c := by ext <;> simp only [aMul,xPhase_add,yPhase_add] <;> ring
  one_mul a := by ext <;> simp [aMul,aOne]
  mul_one a := by ext <;> simp [aMul,aOne]
  inv_mul_cancel a := by
    ext <;> simp only [aMul,aInv,aOne,neg_add_cancel] <;> ring

def aProjI (s : Bool) : A s →* Multiplicative C2 where
  toFun a := Multiplicative.ofAdd a.i
  map_one' := rfl
  map_mul' _ _ := rfl

def aProjJ (s : Bool) : A s →* Multiplicative C3 where
  toFun a := Multiplicative.ofAdd a.j
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev aSq (s : Bool) : Subgroup (A s) := (aProjI s).ker
abbrev aCu (s : Bool) : Subgroup (A s) := (aProjJ s).ker

private def aSqEquiv (s : Bool) : aSq s ≃ F × F × C3 where
  toFun a := (a.1.x,a.1.y,a.1.j)
  invFun a := ⟨⟨a.1,a.2.1,0,a.2.2⟩,rfl⟩
  left_inv a := by
    have hi : a.1.i = 0 := a.2
    apply Subtype.ext
    apply A.ext <;> simp [hi]
  right_inv _ := rfl

private def aCuEquiv (s : Bool) : aCu s ≃ F × F × C2 where
  toFun a := (a.1.x,a.1.y,a.1.i)
  invFun a := ⟨⟨a.1,a.2.1,a.2.2,0⟩,rfl⟩
  left_inv a := by
    have hj : a.1.j = 0 := a.2
    apply Subtype.ext
    apply A.ext <;> simp [hj]
  right_inv _ := rfl

private def aEquiv (s : Bool) : A s ≃ F × F × C2 × C3 where
  toFun a := (a.x,a.y,a.i,a.j)
  invFun a := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem aOrder (s : Bool) : Nat.card (A s) = 294 := by
  rw [Nat.card_congr (aEquiv s)]
  simp only [Nat.card_prod,zmod_card]

theorem aSquares (s : Bool) : Set.range (fun a : A s ↦ a^2) = (aSq s : Set (A s)) := by
  apply pow_range_eq_subgroup
  · rw [Nat.card_congr (aSqEquiv s)]
    simp only [Nat.card_prod,zmod_card]
    decide
  · intro a
    change aProjI s (a^2) = 1
    rw [map_pow]
    change (2:ℕ) • a.i = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem aCubes (s : Bool) : Set.range (fun a : A s ↦ a^3) = (aCu s : Set (A s)) := by
  apply pow_range_eq_subgroup
  · rw [Nat.card_congr (aCuEquiv s)]
    simp only [Nat.card_prod,zmod_card]
    decide
  · intro a
    change aProjJ s (a^3) = 1
    rw [map_pow]
    change (3:ℕ) • a.j = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

def squares_isomorphic : aSq true ≃* aSq false where
  toFun a := ⟨⟨a.1.y,a.1.x,0,a.1.j⟩,rfl⟩
  invFun a := ⟨⟨a.1.y,a.1.x,0,a.1.j⟩,rfl⟩
  left_inv a := by
    have hi : a.1.i = 0 := a.2
    apply Subtype.ext
    apply A.ext <;> simp [hi]
  right_inv a := by
    have hi : a.1.i = 0 := a.2
    apply Subtype.ext
    apply A.ext <;> simp [hi]
  map_mul' a b := by
    have hai : a.1.i = 0 := a.2
    have hbi : b.1.i = 0 := b.2
    apply Subtype.ext
    change A.mk (a.1*b.1).y (a.1*b.1).x 0 (a.1*b.1).j =
      (A.mk a.1.y a.1.x 0 a.1.j : A false) * A.mk b.1.y b.1.x 0 b.1.j
    ext <;> simp [aMul,xPhase,yPhase,hai]

def cubes_isomorphic : aCu true ≃* aCu false where
  toFun a := ⟨⟨a.1.x,a.1.y,a.1.i,0⟩,rfl⟩
  invFun a := ⟨⟨a.1.x,a.1.y,a.1.i,0⟩,rfl⟩
  left_inv a := by
    have hj : a.1.j = 0 := a.2
    apply Subtype.ext
    apply A.ext <;> simp [hj]
  right_inv a := by
    have hj : a.1.j = 0 := a.2
    apply Subtype.ext
    apply A.ext <;> simp [hj]
  map_mul' a b := by
    have haj : a.1.j = 0 := a.2
    apply Subtype.ext
    change A.mk (a.1*b.1).x (a.1*b.1).y (a.1*b.1).i 0 =
      (A.mk a.1.x a.1.y a.1.i 0 : A false) * A.mk b.1.x b.1.y b.1.i 0
    ext <;> simp [aMul,xPhase,yPhase,haj]

private theorem parallel_center : (⟨0,1,0,0⟩ : A true) ∈ Subgroup.center (A true) := by
  rw [Subgroup.mem_center_iff]
  intro g
  ext <;> simp [aMul,xPhase,yPhase,add_comm]

private theorem sign_eq_one (i : C2) (h : sign i = 1) : i = 0 := by
  fin_cases i
  · rfl
  · exact False.elim ((show sign (1 : C2) ≠ 1 by decide) h)

private theorem phase_eq_one (j : C3) (h : phase j = 1) : j = 0 := by
  fin_cases j
  · rfl
  · exact False.elim ((show phase (1 : C3) ≠ 1 by decide) h)
  · exact False.elim ((show phase (2 : C3) ≠ 1 by decide) h)

private theorem transverse_center_trivial (g : A false)
    (hg : g ∈ Subgroup.center (A false)) : g = 1 := by
  rw [Subgroup.mem_center_iff] at hg
  have hx := congrArg A.x (hg ⟨0,0,1,0⟩)
  have hy := congrArg A.y (hg ⟨0,0,0,1⟩)
  have hi := congrArg A.x (hg ⟨1,0,0,0⟩)
  have hj := congrArg A.y (hg ⟨0,1,0,0⟩)
  have hsign : sign (1 : C2) = (-1 : F) := by decide
  have hphase : phase (1 : C3) = (2 : F) := by decide
  simp [aMul,xPhase,yPhase,hsign] at hx
  simp [aMul,xPhase,yPhase,hphase] at hy
  simp [aMul,xPhase,yPhase] at hi hj
  have hx0 : g.x = 0 := by
    have h2 : (2 : F) * g.x = 0 := calc
      _ = g.x - -g.x := by ring
      _ = _ := by rw [hx,sub_self]
    calc
      g.x = (4 : F) * (2 * g.x) := by rw [← mul_assoc, show (4 : F) * 2 = 1 by decide, one_mul]
      _ = 0 := by rw [h2, mul_zero]
  have hy0 : g.y = 0 := by
    calc
      g.y = 2 * g.y - g.y := by ring
      _ = 0 := by rw [hy,sub_self]
  apply A.ext
  · exact hx0
  · exact hy0
  · exact sign_eq_one _ (add_left_cancel (hi.symm.trans (add_comm _ _)))
  · exact phase_eq_one _ (add_left_cancel (hj.symm.trans (add_comm _ _)))

theorem groups_not_isomorphic : IsEmpty (A true ≃* A false) := by
  constructor
  intro e
  let z : A true := ⟨0,1,0,0⟩
  have hz : e z ∈ Subgroup.center (A false) := by
    rw [← Subgroup.map_center_eq e]
    exact Subgroup.mem_map_of_mem _ parallel_center
  have he : e z = e 1 := (transverse_center_trivial _ hz).trans e.map_one.symm
  have hne : z ≠ 1 := by decide
  exact hne (e.injective he)


theorem square_subgroup_proper (s : Bool) : aSq s ≠ ⊤ := by
  intro h
  have hm : (⟨0,0,1,0⟩ : A s) ∈ aSq s := by rw [h]; exact Subgroup.mem_top _
  change (1 : C2) = 0 at hm
  exact one_ne_zero hm

theorem cube_subgroup_proper (s : Bool) : aCu s ≠ ⊤ := by
  intro h
  have hm : (⟨0,0,0,1⟩ : A s) ∈ aCu s := by rw [h]; exact Subgroup.mem_top _
  change (1 : C3) = 0 at hm
  exact one_ne_zero hm

/-- Both power sets are actual proper subgroups at coprime divisors.
The pair agrees up to isomorphism in both coordinates but not as a group. -/
theorem conjecture_one_counterexample :
    Nat.Coprime 2 3 ∧
    (∀ s : Bool, 2 ∣ Nat.card (A s) ∧ 3 ∣ Nat.card (A s)) ∧
    (∀ s : Bool, Set.range (fun a : A s => a^2) = (aSq s : Set (A s)) ∧
      Set.range (fun a : A s => a^3) = (aCu s : Set (A s)) ∧
      aSq s ≠ ⊤ ∧ aCu s ≠ ⊤) ∧
    Nonempty (aSq true ≃* aSq false) ∧
    Nonempty (aCu true ≃* aCu false) ∧
    IsEmpty (A true ≃* A false) := by
  refine ⟨by decide, ?_, ?_, ⟨squares_isomorphic⟩, ⟨cubes_isomorphic⟩, groups_not_isomorphic⟩
  · intro s
    rw [aOrder]
    decide
  · intro s
    exact ⟨aSquares s, aCubes s, square_subgroup_proper s, cube_subgroup_proper s⟩

end MonicGroups

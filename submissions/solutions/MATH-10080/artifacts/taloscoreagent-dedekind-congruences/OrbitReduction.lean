import Mathlib.GroupTheory.PGroup
import Mathlib.Order.Hom.Basic

/-! Descent of monotone Boolean functions along an orbit quotient. -/
namespace DedekindOrbit

variable {G P Q : Type*} [Group G] [Preorder P] [Preorder Q] [MulAction G P]

/-- Pullback along the inverse of an order-preserving action. -/
def pullbackAction (mono : ∀ g : G, Monotone (fun x : P => g • x)) :
    MulAction G (P →o Bool) where
  smul g f := ⟨fun x => f (g⁻¹ • x), f.monotone.comp (mono g⁻¹)⟩
  one_smul f := by
    ext x
    change f ((1 : G)⁻¹ • x) = f x
    simp
  mul_smul g h f := by
    ext x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • (g⁻¹ • x))
    simp [mul_smul]

/-- These hypotheses state that the fibers are exactly the orbits and
that every comparison in the quotient can be lifted to some pair. -/
structure OrbitMap (G P Q : Type*) [Group G] [Preorder P] [Preorder Q] [MulAction G P] where
  proj : P →o Q
  onto : Function.Surjective proj
  same : ∀ x y, proj x = proj y ↔ ∃ g : G, g • x = y
  lift_le : ∀ {a b : Q}, a ≤ b → ∃ x y : P, proj x = a ∧ proj y = b ∧ x ≤ y

noncomputable def fixedEquiv (m : OrbitMap G P Q)
    (mono : ∀ g : G, Monotone (fun x : P => g • x)) :
    @MulAction.fixedPoints G (P →o Bool) _ (pullbackAction mono) ≃ (Q →o Bool) := by
  letI := pullbackAction mono
  let choose (q : Q) := (m.onto q).choose
  have selected (q : Q) : m.proj (choose q) = q := (m.onto q).choose_spec
  have agree (f : MulAction.fixedPoints G (P →o Bool)) (x y : P)
      (hxy : m.proj x = m.proj y) : f.val x = f.val y := by
    obtain ⟨g, rfl⟩ := (m.same x y).mp hxy
    have hh := congrArg (fun u : P →o Bool => u x) (f.property g⁻¹)
    change f.val ((g⁻¹)⁻¹ • x) = f.val x at hh
    simpa using hh.symm
  refine {
    toFun := fun f => ⟨fun q => f.val (choose q), ?_⟩
    invFun := fun h => ⟨h.comp m.proj, ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro a b hab
    obtain ⟨x, y, hx, hy, hxy⟩ := m.lift_le hab
    change f.val (choose a) ≤ f.val (choose b)
    rw [agree f (choose a) x ((selected a).trans hx.symm),
        agree f (choose b) y ((selected b).trans hy.symm)]
    exact f.val.monotone hxy
  · intro g
    ext x
    change h (m.proj (g⁻¹ • x)) = h (m.proj x)
    exact congrArg h ((m.same x (g⁻¹ • x)).mpr ⟨g⁻¹, rfl⟩).symm
  · intro f
    apply Subtype.ext
    ext x
    exact agree f _ x (selected (m.proj x))
  · intro h
    ext q
    exact congrArg h (selected q)

theorem count_mod {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) [Finite (P →o Bool)]
    (m : OrbitMap G P Q) (mono : ∀ g : G, Monotone (fun x : P => g • x)) :
    Nat.card (P →o Bool) ≡ Nat.card (Q →o Bool) [MOD p] := by
  letI := pullbackAction mono
  rw [← Nat.card_congr (fixedEquiv m mono)]
  exact hG.card_modEq_card_fixedPoints (P →o Bool)

end DedekindOrbit

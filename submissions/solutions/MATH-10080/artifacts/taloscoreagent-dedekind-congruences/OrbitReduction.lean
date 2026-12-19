import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.PGroup
import Mathlib.Order.Hom.Basic

/-! Descent of monotone Boolean functions along an orbit quotient. -/
namespace DedekindOrbit

variable {G P Q : Type*} [Group G] [Preorder P] [Preorder Q] [MulAction G P]

/-- Pullback along the inverse of an order-preserving action. -/
@[instance_reducible] def pullbackAction (mono : ∀ g : G, Monotone (fun x : P => g • x)) :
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
  let _ := pullbackAction mono
  rw [← Nat.card_congr (fixedEquiv m mono)]
  exact hG.card_modEq_card_fixedPoints (P →o Bool)

end DedekindOrbit

namespace DedekindOrbit
open Finset
variable {X : Type*} [DecidableEq X] {s c : X → X}

private theorem free_four (hs : Function.Involutive s) (hc : Function.Involutive c)
    (h : Function.Commute s c) (u : Finset X)
    (stable : ∀ x ∈ u, s x ∈ u ∧ c x ∈ u)
    (free : ∀ x ∈ u, s x ≠ x ∧ c x ≠ x ∧ s (c x) ≠ x) :
    4 ∣ u.card := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    rcases u.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    obtain ⟨a,b,d⟩ := free x hx
    obtain ⟨sx,cx⟩ := stable x hx
    have e : s x ≠ c x := fun eq => d (by rw [← eq, hs x])
    have f : s (c x) ≠ s x := fun eq => b (hs.injective eq)
    have g : s (c x) ≠ c x := (free _ cx).1
    let o : Finset X := {x,s x,c x,s (c x)}
    have size : o.card = 4 := by
      simp [o, Ne.symm a, Ne.symm b, Ne.symm d, e, Ne.symm f, Ne.symm g]
    have sub : o ⊆ u := by
      intro z hz
      simp [o] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hx
      · exact sx
      · exact cx
      · exact (stable _ cx).1
    have inv : ∀ y ∈ o, s y ∈ o ∧ c y ∈ o := by
      simp [o, hs x, hc x, hs (c x), ← h x, ← h (c x)]
    have smaller : u \ o ⊂ u := by
      refine ⟨sdiff_subset, fun ht => ?_⟩
      exact (mem_sdiff.mp (ht hx)).2 (by simp [o])
    have rest := ih _ smaller (by
      intro y hy
      obtain ⟨hy,out⟩ := mem_sdiff.mp hy
      obtain ⟨sy,cy⟩ := stable y hy
      exact ⟨mem_sdiff.mpr ⟨sy, fun v => out (hs y ▸ (inv _ v).1)⟩,
        mem_sdiff.mpr ⟨cy, fun v => out (hc y ▸ (inv _ v).2)⟩⟩)
      (fun y hy => free y (mem_sdiff.mp hy).1)
    rw [← card_sdiff_add_card_eq_card sub,size]
    exact dvd_add rest (dvd_refl 4)

/-- Two commuting involutions give a fixed-point formula modulo four.
Here s exchanges the two cosets of an index-two kernel and c is duality. -/
theorem dual_correction [Fintype X] (hs : Function.Involutive s)
    (hc : Function.Involutive c) (h : Function.Commute s c) :
    Fintype.card X + 2 * #{x | s x = x ∧ c x = x} ≡
      #{x | s x = x} + #{x | c x = x} + #{x | s (c x) = x} [MOD 4] := by
  let u := (univ : Finset X).filter (fun x => s x ≠ x ∧ c x ≠ x ∧ s (c x) ≠ x)
  have free (x : X) : x ∈ u ↔ s x ≠ x ∧ c x ≠ x ∧ s (c x) ≠ x := by simp [u]
  have div := free_four hs hc h u (by
    intro x hx
    obtain ⟨a,b,d⟩ := (free x).mp hx
    have e : s x ≠ c x := fun eq => d (by rw [← eq,hs x])
    rw [free,free,← h x,hs x,hc x,hs (c x)]
    exact ⟨⟨Ne.symm a,fun eq => b (hs.injective eq),Ne.symm e⟩,
      ⟨fun eq => a (hc.injective ((h x).symm.trans eq)),Ne.symm b,e⟩⟩)
    (fun x hx => (free x).mp hx)
  have tally : Fintype.card X + 2 * #{x | s x = x ∧ c x = x} =
      #{x | s x = x} + #{x | c x = x} + #{x | s (c x) = x} + u.card := by
    have point (x : X) : 1 + 2 * (if s x = x ∧ c x = x then 1 else 0 : ℕ) =
        (if s x = x then 1 else 0) + (if c x = x then 1 else 0) +
        (if s (c x) = x then 1 else 0) +
        (if s x ≠ x ∧ c x ≠ x ∧ s (c x) ≠ x then 1 else 0) := by
      by_cases a : s x = x
      · simp [h x,a]
        split <;> decide
      · by_cases b : c x = x
        · simp [a,b]
        · simp [a,b]
          split <;> simp_all
    have total := sum_congr (s₁ := univ) rfl (fun x _ => point x)
    simp only [sum_add_distrib, ← mul_sum] at total
    simpa [u] using total
  rw [tally]
  simpa using (Nat.modEq_zero_iff_dvd.mpr div).add_left
    (#{x | s x = x} + #{x | c x = x} + #{x | s (c x) = x})

end DedekindOrbit

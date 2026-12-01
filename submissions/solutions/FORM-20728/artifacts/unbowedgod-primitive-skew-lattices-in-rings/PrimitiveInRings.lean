import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.Ring.Prod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# NCS 2018 open problems, Problem 1.3 (J. Leech): primitive skew lattices in rings

Source: J. Leech, J. Pita Costa, *Open problems from NCS 2018*, Art Discrete Appl. Math. 2 (2019)
#P2.09, Problem 1.3.

`Prim θ θ'` is the primitive skew lattice built from two families of coset bijections.

* `structure_theorem` : every primitive skew lattice is isomorphic to some `Prim θ θ'` (Leech).
* `problem_1_3` : a primitive skew lattice embeds in a ring if and only if it has an injective
  labelling by an abelian group in which all coset bijections are translations.
* `embeds_iff_holonomy` : in coordinates, it embeds if and only if both holonomy groups are abelian
  and act freely.
* `not_all_embed` : a primitive skew lattice with 12 elements that embeds in no ring.
* `embeds_of_small` : every primitive skew lattice with fewer than 12 elements embeds in a ring.
-/

namespace NCS2018P13

universe u v

/-! ## Skew lattices and embeddings into rings -/

/-- A skew lattice: two associative idempotent operations with the four absorption laws. -/
class SkewLattice (S : Type u) where
  meet : S → S → S
  join : S → S → S
  meet_assoc : ∀ x y z, meet (meet x y) z = meet x (meet y z)
  join_assoc : ∀ x y z, join (join x y) z = join x (join y z)
  meet_idem : ∀ x, meet x x = x
  join_idem : ∀ x, join x x = x
  absorb1 : ∀ x y, meet x (join x y) = x
  absorb2 : ∀ x y, meet (join y x) x = x
  absorb3 : ∀ x y, join x (meet x y) = x
  absorb4 : ∀ x y, join (meet y x) x = x

open SkewLattice

/-- Green's relation `𝒟` of a skew lattice. -/
def DRel {S : Type u} [SkewLattice S] (x y : S) : Prop :=
  meet (meet x y) x = x ∧ meet (meet y x) y = y

/-- `f` sends the meet to the product and the join to the quadratic join `x + y - x y`. -/
def IsQuadratic {S : Type u} [SkewLattice S] {R : Type v} [NonUnitalRing R] (f : S → R) : Prop :=
  (∀ x y, f (meet x y) = f x * f y) ∧ ∀ x y, f (join x y) = f x + f y - f x * f y

/-- `f` sends the meet to the product and the join to the cubic join
`x + y + y x - x y x - y x y`. -/
def IsCubic {S : Type u} [SkewLattice S] {R : Type v} [NonUnitalRing R] (f : S → R) : Prop :=
  (∀ x y, f (meet x y) = f x * f y) ∧
    ∀ x y, f (join x y) = f x + f y + f y * f x - f x * f y * f x - f y * f x * f y

/-- `S` is isomorphic to a quadratic skew lattice of idempotents in a ring. -/
def EmbedsQuadratic (S : Type u) [SkewLattice S] : Prop :=
  ∃ (R : Type u) (_ : NonUnitalRing R) (f : S → R), Function.Injective f ∧ IsQuadratic f

/-- `S` is isomorphic to a cubic skew lattice of idempotents in a ring. -/
def EmbedsCubic (S : Type u) [SkewLattice S] : Prop :=
  ∃ (R : Type u) (_ : NonUnitalRing R) (f : S → R), Function.Injective f ∧ IsCubic f

/-- `S` embeds into one ring with identity so that both joins give the join of `S`. -/
def EmbedsBoth (S : Type u) [SkewLattice S] : Prop :=
  ∃ (R : Type u) (_ : Ring R) (f : S → R), Function.Injective f ∧ IsQuadratic f ∧ IsCubic f

/-! ## Primitive skew lattices -/

variable {I J C I' J' C' : Type u}

/-- The primitive skew lattice with cosets indexed by `I, I'` above and `J, J'` below, left fibre
`C`, right fibre `C'` and coset bijections `θ j i × θ' j' i'`.  It is the fibred product of the
left-handed primitive skew lattice of `θ` and the right-handed one of `θ'`. -/
inductive Prim (θ : J → I → Equiv.Perm C) (θ' : J' → I' → Equiv.Perm C') : Type u
  | up (i : I) (c : C) (i' : I') (c' : C')
  | dn (j : J) (c : C) (j' : J') (c' : C')

namespace Prim

variable {θ : J → I → Equiv.Perm C} {θ' : J' → I' → Equiv.Perm C'}

/-- Meet. -/
def meetOp : Prim θ θ' → Prim θ θ' → Prim θ θ'
  | up i c _ _, up _ _ k' d' => up i c k' d'
  | up i c _ _, dn j _ j' d' => dn j (θ j i c) j' d'
  | dn j d j' _, up _ _ i' c' => dn j d j' (θ' j' i' c')
  | dn j d _ _, dn _ _ k' e' => dn j d k' e'

/-- Join. -/
def joinOp : Prim θ θ' → Prim θ θ' → Prim θ θ'
  | up _ _ i' c', up k d _ _ => up k d i' c'
  | up i _ i' c', dn j d _ _ => up i ((θ j i).symm d) i' c'
  | dn _ _ j' d', up i c i' _ => up i c i' ((θ' j' i').symm d')
  | dn _ _ j' d', dn k e _ _ => dn k e j' d'

instance : SkewLattice (Prim θ θ') where
  meet := meetOp
  join := joinOp
  meet_assoc x y z := by cases x <;> cases y <;> cases z <;> simp [meetOp]
  join_assoc x y z := by cases x <;> cases y <;> cases z <;> simp [joinOp]
  meet_idem x := by cases x <;> simp [meetOp]
  join_idem x := by cases x <;> simp [joinOp]
  absorb1 x y := by cases x <;> cases y <;> simp [meetOp, joinOp]
  absorb2 x y := by cases x <;> cases y <;> simp [meetOp, joinOp]
  absorb3 x y := by cases x <;> cases y <;> simp [meetOp, joinOp]
  absorb4 x y := by cases x <;> cases y <;> simp [meetOp, joinOp]

/-- Whether an element lies in the upper class. -/
def isUp : Prim θ θ' → Prop
  | up _ _ _ _ => True
  | dn _ _ _ _ => False

/-- `Prim θ θ'` is primitive: it has exactly the two `𝒟`-classes `up` and `dn`. -/
theorem dRel_iff (x y : Prim θ θ') : DRel x y ↔ (isUp x ↔ isUp y) := by
  cases x <;> cases y <;> simp [DRel, SkewLattice.meet, meetOp, isUp]

/-- The upper class lies above the lower class. -/
theorem up_above_dn (x y : Prim θ θ') (hx : isUp x) (hy : ¬ isUp y) :
    meet (meet y x) y = y := by
  cases x <;> cases y <;> simp_all [SkewLattice.meet, meetOp, isUp]

end Prim

/-! ## Holonomy -/

/-- The holonomy of the loop `A₀ → B₀ → Aᵢ → Bⱼ → A₀` (right-to-left composition). -/
def hol (θ : J → I → Equiv.Perm C) (i₀ : I) (j₀ : J) (p : J × I) : Equiv.Perm C :=
  (θ p.1 i₀)⁻¹ * θ p.1 p.2 * (θ j₀ p.2)⁻¹ * θ j₀ i₀

/-- The holonomy group at the coset `A₀`. -/
def Hol (θ : J → I → Equiv.Perm C) (i₀ : I) (j₀ : J) : Subgroup (Equiv.Perm C) :=
  Subgroup.closure (Set.range (hol θ i₀ j₀))

/-- The holonomy group is abelian and acts freely on the coset. -/
def Good (θ : J → I → Equiv.Perm C) (i₀ : I) (j₀ : J) : Prop :=
  (∀ g ∈ Hol θ i₀ j₀, ∀ h ∈ Hol θ i₀ j₀, g * h = h * g) ∧
    ∀ g ∈ Hol θ i₀ j₀, ∀ c, g c = c → g = 1

/-- An injective labelling by an abelian group for which every coset bijection is a translation. -/
def Label (θ : J → I → Equiv.Perm C) : Prop :=
  ∃ (G : Type u) (_ : AddCommGroup G) (kA : I × C → G) (kB : J × C → G) (T : J → I → G),
    Function.Injective (Sum.elim kA kB) ∧ ∀ j i c, kB (j, θ j i c) = kA (i, c) + T j i

/-- If the coset bijections are translations for a labelling that is injective on one coset, the
holonomy group is abelian and acts freely. -/
lemma good_of_label {θ : J → I → Equiv.Perm C} (i₀ : I) (j₀ : J) {G : Type v} [AddCommGroup G]
    (kA : I → C → G) (kB : J → C → G) (T : J → I → G) (hinj : Function.Injective (kA i₀))
    (hT : ∀ j i c, kB j (θ j i c) = kA i c + T j i) : Good θ i₀ j₀ := by
  have key : ∀ g ∈ Hol θ i₀ j₀, ∃ t : G, ∀ c, kA i₀ (g c) = kA i₀ c + t := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨⟨j, i⟩, rfl⟩ := hg
      refine ⟨T j₀ i₀ - T j₀ i + T j i - T j i₀, fun c => ?_⟩
      have h1 := hT j₀ i₀ c
      have h2 := hT j₀ i ((θ j₀ i).symm (θ j₀ i₀ c))
      have h3 := hT j i ((θ j₀ i).symm (θ j₀ i₀ c))
      have h4 := hT j i₀ ((θ j i₀).symm (θ j i ((θ j₀ i).symm (θ j₀ i₀ c))))
      rw [Equiv.apply_symm_apply] at h2 h4
      have e : hol θ i₀ j₀ (j, i) c
          = (θ j i₀).symm (θ j i ((θ j₀ i).symm (θ j₀ i₀ c))) := rfl
      rw [e, ← sub_eq_iff_eq_add.2 h4, h3, ← sub_eq_iff_eq_add.2 h2, h1]
      abel
    | one => exact ⟨0, fun c => by simp⟩
    | mul g h _ _ hg hh =>
      obtain ⟨s, hs⟩ := hg
      obtain ⟨t, ht⟩ := hh
      refine ⟨t + s, fun c => ?_⟩
      rw [Equiv.Perm.mul_apply, hs, ht, add_assoc]
    | inv g _ hg =>
      obtain ⟨s, hs⟩ := hg
      refine ⟨-s, fun c => ?_⟩
      have := hs (g⁻¹ c)
      rw [show g (g⁻¹ c) = c from Equiv.apply_symm_apply g c] at this
      rw [this]; abel
  constructor
  · intro g hg h hh
    obtain ⟨s, hs⟩ := key g hg
    obtain ⟨t, ht⟩ := key h hh
    ext c
    apply hinj
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hs, ht, ht, hs]
    abel
  · intro g hg c hc
    obtain ⟨s, hs⟩ := key g hg
    have h0 : s = 0 := by
      have := hs c
      rw [hc] at this
      exact (add_eq_left.1 this.symm)
    ext d
    apply hinj
    rw [hs, h0, add_zero]; rfl

/-! ## Necessity -/

section Necessity

open Prim

variable {θ : J → I → Equiv.Perm C} {θ' : J' → I' → Equiv.Perm C'}

/-- The one ring identity behind necessity: in a ring, the join of a comparable pair moves by a
translation. -/
lemma good_left {R : Type v} [NonUnitalRing R] (f : Prim θ θ' → R) (hf : Function.Injective f)
    (i₀ : I) (j₀ : J) (i' : I') (j' : J') (c' : C')
    (h : ∀ i c j d, f (up i ((θ j i).symm d) i' c')
      = f (up i c i' c') + f (dn j d j' (θ' j' i' c')) - f (dn j (θ j i c) j' (θ' j' i' c'))) :
    Good θ i₀ j₀ := by
  by_cases hC : Nonempty C
  · obtain ⟨c₀⟩ := hC
    refine good_of_label i₀ j₀ (fun i c => f (up i c i' c'))
      (fun j d => f (dn j d j' (θ' j' i' c')))
      (fun j i => f (dn j (θ j i c₀) j' (θ' j' i' c')) - f (up i c₀ i' c')) ?_ ?_
    · intro c d hcd
      have := hf hcd
      simpa using this
    · intro j i c
      have := h i c₀ j (θ j i c)
      rw [Equiv.symm_apply_apply] at this
      rw [this]; abel
  · have : ∀ g : Equiv.Perm C, g = 1 := fun g => by ext c; exact absurd ⟨c⟩ hC
    exact ⟨fun g _ h _ => by rw [this g, this h], fun g _ _ _ => this g⟩

lemma good_right {R : Type v} [NonUnitalRing R] (f : Prim θ θ' → R) (hf : Function.Injective f)
    (i₀' : I') (j₀' : J') (i : I) (j : J) (c : C)
    (h : ∀ i' c' j' d', f (up i c i' ((θ' j' i').symm d'))
      = f (up i c i' c') + f (dn j (θ j i c) j' d') - f (dn j (θ j i c) j' (θ' j' i' c'))) :
    Good θ' i₀' j₀' := by
  by_cases hC : Nonempty C'
  · obtain ⟨c₀⟩ := hC
    refine good_of_label i₀' j₀' (fun i' c' => f (up i c i' c'))
      (fun j' d' => f (dn j (θ j i c) j' d'))
      (fun j' i' => f (dn j (θ j i c) j' (θ' j' i' c₀)) - f (up i c i' c₀)) ?_ ?_
    · intro c d hcd
      have := hf hcd
      simpa using this
    · intro j' i' c'
      have := h i' c₀ j' (θ' j' i' c')
      rw [Equiv.symm_apply_apply] at this
      rw [this]; abel
  · have : ∀ g : Equiv.Perm C', g = 1 := fun g => by ext c; exact absurd ⟨c⟩ hC
    exact ⟨fun g _ h _ => by rw [this g, this h], fun g _ _ _ => this g⟩

/-- Necessity for the quadratic join, in a ring of any universe. -/
theorem good_of_quadratic {R : Type v} [NonUnitalRing R] (f : Prim θ θ' → R)
    (hf : Function.Injective f) (hq : IsQuadratic f) (i₀ : I) (j₀ : J) (c₀ : C) (i₀' : I')
    (j₀' : J') (c₀' : C') : Good θ i₀ j₀ ∧ Good θ' i₀' j₀' := by
  obtain ⟨hm, hj⟩ := hq
  constructor
  · refine good_left f hf i₀ j₀ i₀' j₀' c₀' fun i c j d => ?_
    have h1 := hj (up i c i₀' c₀') (dn j d j₀' (θ' j₀' i₀' c₀'))
    rw [← hm] at h1
    exact h1
  · refine good_right f hf i₀' j₀' i₀ j₀ c₀ fun i' c' j' d' => ?_
    have h1 := hj (dn j₀ (θ j₀ i₀ c₀) j' d') (up i₀ c₀ i' c')
    rw [← hm] at h1
    rw [add_comm (f (up i₀ c₀ i' c'))]
    exact h1

/-- Necessity for the cubic join, in a ring of any universe. -/
theorem good_of_cubic {R : Type v} [NonUnitalRing R] (f : Prim θ θ' → R)
    (hf : Function.Injective f) (hq : IsCubic f) (i₀ : I) (j₀ : J) (c₀ : C) (i₀' : I')
    (j₀' : J') (c₀' : C') : Good θ i₀ j₀ ∧ Good θ' i₀' j₀' := by
  obtain ⟨hm, hj⟩ := hq
  constructor
  · refine good_left f hf i₀ j₀ i₀' j₀' c₀' fun i c j d => ?_
    have h1 := hj (up i c i₀' c₀') (dn j d j₀' (θ' j₀' i₀' c₀'))
    simp only [← hm] at h1
    have h2 : f (up i ((θ j i).symm d) i₀' c₀') = f (up i c i₀' c₀')
        + f (dn j d j₀' (θ' j₀' i₀' c₀')) + f (dn j d j₀' (θ' j₀' i₀' c₀'))
        - f (dn j (θ j i c) j₀' (θ' j₀' i₀' c₀')) - f (dn j d j₀' (θ' j₀' i₀' c₀')) := h1
    rw [h2]; abel
  · refine good_right f hf i₀' j₀' i₀ j₀ c₀ fun i' c' j' d' => ?_
    have h1 := hj (dn j₀ (θ j₀ i₀ c₀) j' d') (up i₀ c₀ i' c')
    simp only [← hm] at h1
    have h2 : f (up i₀ c₀ i' ((θ' j' i').symm d')) = f (dn j₀ (θ j₀ i₀ c₀) j' d')
        + f (up i₀ c₀ i' c') + f (dn j₀ (θ j₀ i₀ c₀) j' d')
        - f (dn j₀ (θ j₀ i₀ c₀) j' d') - f (dn j₀ (θ j₀ i₀ c₀) j' (θ' j' i' c')) := h1
    rw [h2]; abel

end Necessity

/-! ## From the holonomy condition to a labelling -/

theorem label_of_good {θ : J → I → Equiv.Perm C} {i₀ : I} {j₀ : J} (hg : Good θ i₀ j₀) :
    Label θ := by
  classical
  obtain ⟨hcomm, hfree⟩ := hg
  let H := Hol θ i₀ j₀
  let : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun a b => Subtype.ext (hcomm a a.2 b b.2) }
  -- orbits of the holonomy group
  let s : Setoid C :=
    { r := fun c d => ∃ h ∈ H, h c = d
      iseqv := ⟨fun c => ⟨1, H.one_mem, rfl⟩,
        fun {c d} ⟨h, hh, e⟩ => ⟨h⁻¹, H.inv_mem hh, by rw [← e]; exact Equiv.symm_apply_apply h c⟩,
        fun {c d e} ⟨h, hh, e1⟩ ⟨k, hk, e2⟩ =>
          ⟨k * h, H.mul_mem hk hh, by rw [Equiv.Perm.mul_apply, e1, e2]⟩⟩ }
  have hout : ∀ c : C, ∃ h : H, h.1 ((Quotient.mk s c).out) = c := by
    intro c
    obtain ⟨h, hh, e⟩ := Quotient.mk_out (s := s) c
    exact ⟨⟨h, hh⟩, e⟩
  choose w hw using hout
  let κ : C → Additive H × (Quotient s → ℤ) :=
    fun c => (Additive.ofMul (w c), Pi.single (Quotient.mk s c) 1)
  have κinj : Function.Injective κ := by
    intro c d hcd
    have h1 : w c = w d := Additive.ofMul.injective (congrArg Prod.fst hcd)
    have h2 : Quotient.mk s c = Quotient.mk s d := by
      by_contra hne
      have := congrFun (congrArg Prod.snd hcd) (Quotient.mk s c)
      simp only [κ, Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
      exact one_ne_zero this
    rw [← hw c, ← hw d, h1, h2]
  have κtrans : ∀ (h : H) (c : C), κ (h.1 c) = κ c + (Additive.ofMul h, 0) := by
    intro h c
    have hq : Quotient.mk s (h.1 c) = Quotient.mk s c :=
      (Quotient.sound (⟨h.1, h.2, rfl⟩ : s.r c (h.1 c))).symm
    have hwh : w (h.1 c) = w c * h := by
      have e1 := hw (h.1 c)
      rw [hq] at e1
      have e2 := hw c
      have e3 : ((w (h.1 c))⁻¹ * (h * w c)).1 ((Quotient.mk s c).out) = (Quotient.mk s c).out := by
        show (w (h.1 c)).1⁻¹ (h.1 ((w c).1 ((Quotient.mk s c).out))) = _
        rw [e2, Equiv.Perm.inv_eq_iff_eq, e1]
      have e4 := hfree _ ((w (h.1 c))⁻¹ * (h * w c)).2 _ e3
      have e5 : (w (h.1 c))⁻¹ * (h * w c) = 1 := Subtype.ext e4
      rw [mul_comm, ← inv_mul_eq_one]
      exact e5
    show (Additive.ofMul (w (h.1 c)), Pi.single (Quotient.mk s (h.1 c)) 1)
      = ((Additive.ofMul (w c), Pi.single (Quotient.mk s c) 1) + (Additive.ofMul h, 0) :
        Additive H × (Quotient s → ℤ))
    rw [hwh, hq, Prod.mk_add_mk, add_zero]; rfl
  refine ⟨(Additive H × (Quotient s → ℤ)) × (J → ℤ) × (I → ℤ), inferInstance,
    fun p => (κ ((θ j₀ i₀)⁻¹ (θ j₀ p.1 p.2)), 0, Pi.single p.1 1),
    fun p => (κ ((θ p.1 i₀)⁻¹ p.2), Pi.single p.1 1, 0),
    fun j i => ((Additive.ofMul ⟨hol θ i₀ j₀ (j, i), Subgroup.subset_closure ⟨(j, i), rfl⟩⟩, 0),
      Pi.single j 1, -Pi.single i 1), ?_, ?_⟩
  · have hne : ∀ {X : Type u} (x : X), (Pi.single x 1 : X → ℤ) ≠ 0 := by
      intro X x h
      have := congrFun h x
      simp at this
    have hsing : ∀ {X : Type u} (x y : X), (Pi.single x 1 : X → ℤ) = Pi.single y 1 → x = y := by
      intro X x y h
      by_contra hxy
      have := congrFun h x
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hxy] at this
      exact one_ne_zero this
    rintro (⟨i, c⟩ | ⟨j, c⟩) (⟨k, d⟩ | ⟨l, d⟩) h
    · simp only [Sum.elim_inl, Prod.mk.injEq] at h
      obtain ⟨h1, _, h2⟩ := h
      have hik := hsing _ _ h2
      subst hik
      have := κinj h1
      simpa using this
    · simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
      exact absurd h.2.1.symm (hne l)
    · simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
      exact absurd h.2.1 (hne j)
    · simp only [Sum.elim_inr, Prod.mk.injEq] at h
      obtain ⟨h1, h2, _⟩ := h
      have hjl := hsing _ _ h2
      subst hjl
      have := κinj h1
      simpa using this
  · intro j i c
    have e : (θ j i₀)⁻¹ (θ j i c)
        = hol θ i₀ j₀ (j, i) ((θ j₀ i₀)⁻¹ (θ j₀ i c)) := by
      simp [hol, Equiv.Perm.mul_apply]
    have e' := κtrans ⟨hol θ i₀ j₀ (j, i), Subgroup.subset_closure ⟨(j, i), rfl⟩⟩
      ((θ j₀ i₀)⁻¹ (θ j₀ i c))
    simp only [Prod.mk_add_mk, zero_add, add_neg_cancel]
    rw [e, e']

/-! ## From labellings to a ring -/

section Ring

variable {G : Type u} [AddCommGroup G]

/-- Ring element attached to an element of the upper class. -/
def eA (i : I) (k : G) : AddMonoid.End (G × (I → G) × ℤ) :=
  AddMonoidHom.mk' (fun p => (p.2.1 i + p.2.2 • k, p.2.1, p.2.2)) (by
    intro p q
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_smul, Prod.mk_add_mk]
    rw [Prod.mk.injEq]
    exact ⟨by abel, rfl⟩)

/-- Ring element attached to an element of the lower class. -/
def eB (t : I → G) (k : G) : AddMonoid.End (G × (I → G) × ℤ) :=
  AddMonoidHom.mk' (fun p => (p.2.2 • k, p.2.2 • t, p.2.2)) (by
    intro p q
    simp only [Prod.snd_add, add_smul, Prod.mk_add_mk])

lemma eA_apply (i : I) (k : G) (p : G × (I → G) × ℤ) :
    eA i k p = (p.2.1 i + p.2.2 • k, p.2.1, p.2.2) := rfl

lemma eB_apply (t : I → G) (k : G) (p : G × (I → G) × ℤ) :
    eB t k p = (p.2.2 • k, p.2.2 • t, p.2.2) := rfl

lemma eAA (i l : I) (k m : G) : eA i k * eA l m = eA i k := by
  ext1 p; rfl

lemma eAB (i : I) (t : I → G) (k m : G) : eA i k * eB t m = eB t (k + t i) := by
  ext1 p
  show eA i k (eB t m p) = _
  rw [eA_apply, eB_apply, eB_apply, smul_add]
  show (p.2.2 • t i + p.2.2 • k, p.2.2 • t, p.2.2) = _
  rw [add_comm]

lemma eBA (i : I) (t : I → G) (k m : G) : eB t m * eA i k = eB t m := by
  ext1 p; rfl

lemma eBB (t s : I → G) (k m : G) : eB t k * eB s m = eB t k := by
  ext1 p; rfl

lemma jAB (i : I) (t : I → G) (k m : G) :
    eA i k + eB t m - eB t (k + t i) = eA i (m - t i) := by
  ext1 p
  show eA i k p + eB t m p - eB t (k + t i) p = _
  simp only [eA_apply, eB_apply, Prod.mk_add_mk, Prod.mk_sub_mk, smul_add, smul_sub, Prod.mk.injEq]
  refine ⟨by abel, by abel, by abel⟩

end Ring

section Sufficiency

open Prim

variable {θ : J → I → Equiv.Perm C} {θ' : J' → I' → Equiv.Perm C'}

theorem embeds_of_label (h : Label θ) (h' : Label θ') : EmbedsBoth (Prim θ θ') := by
  obtain ⟨G, _, kA, kB, T, hinj, hT⟩ := h
  obtain ⟨G', _, kA', kB', T', hinj', hT'⟩ := h'
  let f : Prim θ θ' → AddMonoid.End (G × (I → G) × ℤ) ×
      (AddMonoid.End (G' × (I' → G') × ℤ))ᵐᵒᵖ
    | up i c i' c' => (eA i (kA (i, c)), MulOpposite.op (eA i' (kA' (i', c'))))
    | dn j d j' d' => (eB (T j) (kB (j, d)), MulOpposite.op (eB (T' j') (kB' (j', d'))))
  have hmeet : ∀ x y, f (meet x y) = f x * f y := by
    intro x y
    cases x <;> cases y <;>
      simp only [f, SkewLattice.meet, meetOp, Prod.mk_mul_mk, ← MulOpposite.op_mul, eAA, eAB, eBA,
        eBB, hT, hT']
  have hjoin : ∀ x y, f (join x y) = f x + f y - f x * f y := by
    intro x y
    have hs : ∀ j i d, kA (i, (θ j i).symm d) = kB (j, d) - T j i := by
      intro j i d
      have := hT j i ((θ j i).symm d)
      rw [Equiv.apply_symm_apply] at this
      rw [this]; abel
    have hs' : ∀ j i d, kA' (i, (θ' j i).symm d) = kB' (j, d) - T' j i := by
      intro j i d
      have := hT' j i ((θ' j i).symm d)
      rw [Equiv.apply_symm_apply] at this
      rw [this]; abel
    rw [← hmeet]
    cases x <;> cases y
    · simp only [f, SkewLattice.meet, SkewLattice.join, meetOp, joinOp, Prod.mk_add_mk,
        Prod.mk_sub_mk, ← MulOpposite.op_add, ← MulOpposite.op_sub]
      rw [Prod.mk.injEq]; exact ⟨by abel, by congr 1; abel⟩
    · simp only [f, SkewLattice.meet, SkewLattice.join, meetOp, joinOp, Prod.mk_add_mk,
        Prod.mk_sub_mk, ← MulOpposite.op_add, ← MulOpposite.op_sub, hT, hs, jAB]
      rw [Prod.mk.injEq]; exact ⟨rfl, by congr 1; abel⟩
    · simp only [f, SkewLattice.meet, SkewLattice.join, meetOp, joinOp, Prod.mk_add_mk,
        Prod.mk_sub_mk, ← MulOpposite.op_add, ← MulOpposite.op_sub, hT', hs']
      rw [Prod.mk.injEq]
      refine ⟨by abel, ?_⟩
      congr 1
      rw [add_comm (eB _ _), jAB]
    · simp only [f, SkewLattice.meet, SkewLattice.join, meetOp, joinOp, Prod.mk_add_mk,
        Prod.mk_sub_mk, ← MulOpposite.op_add, ← MulOpposite.op_sub]
      rw [Prod.mk.injEq]; exact ⟨by abel, by congr 1; abel⟩
  have hfst : ∀ x y, (f (meet (meet x y) x)).1 = (f (meet x y)).1 := by
    intro x y
    cases x <;> cases y <;> rfl
  have hsnd : ∀ x y, (f (meet (meet x y) x)).2 = (f (meet y x)).2 := by
    intro x y
    cases x <;> cases y <;> rfl
  refine ⟨_, inferInstance, f, ?_, ⟨hmeet, hjoin⟩, hmeet, ?_⟩
  · have evA : ∀ {X : Type u} {K : Type u} [AddCommGroup K] (i : X) (k : K),
        (eA i k (0, 0, 1)).1 = k := by
      intro X K _ i k; simp [eA_apply]
    have evB : ∀ {X : Type u} {K : Type u} [AddCommGroup K] (t : X → K) (k : K),
        (eB t k (0, 0, 1)).1 = k := by
      intro X K _ t k; simp [eB_apply]
    intro x y hxy
    cases x with
    | up i c i' c' =>
      cases y with
      | up k d k' d' =>
        have h1 := congrArg (fun z => (z.1 (0, 0, 1)).1) hxy
        have h2 := congrArg (fun z => (z.2.unop (0, 0, 1)).1) hxy
        simp only [f, MulOpposite.unop_op, evA] at h1 h2
        have e1 := @hinj (Sum.inl (i, c)) (Sum.inl (k, d)) h1
        have e2 := @hinj' (Sum.inl (i', c')) (Sum.inl (k', d')) h2
        simp only [Sum.inl.injEq, Prod.mk.injEq] at e1 e2
        rw [e1.1, e1.2, e2.1, e2.2]
      | dn l d l' d' =>
        have h1 := congrArg (fun z => (z.1 (0, 0, 1)).1) hxy
        simp only [f, evA, evB] at h1
        have e1 := @hinj (Sum.inl (i, c)) (Sum.inr (l, d)) h1
        simp at e1
    | dn j c j' c' =>
      cases y with
      | up k d k' d' =>
        have h1 := congrArg (fun z => (z.1 (0, 0, 1)).1) hxy
        simp only [f, evA, evB] at h1
        have e1 := @hinj (Sum.inr (j, c)) (Sum.inl (k, d)) h1
        simp at e1
      | dn l d l' d' =>
        have h1 := congrArg (fun z => (z.1 (0, 0, 1)).1) hxy
        have h2 := congrArg (fun z => (z.2.unop (0, 0, 1)).1) hxy
        simp only [f, MulOpposite.unop_op, evB] at h1 h2
        have e1 := @hinj (Sum.inr (j, c)) (Sum.inr (l, d)) h1
        have e2 := @hinj' (Sum.inr (j', c')) (Sum.inr (l', d')) h2
        simp only [Sum.inr.injEq, Prod.mk.injEq] at e1 e2
        rw [e1.1, e1.2, e2.1, e2.2]
  · intro x y
    rw [hjoin]
    simp only [← hmeet]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sub, hfst]; abel
    · simp only [Prod.snd_add, Prod.snd_sub, hsnd]; abel

end Sufficiency

/-! ## The characterization -/

theorem EmbedsBoth.quadratic {S : Type u} [SkewLattice S] (h : EmbedsBoth S) :
    EmbedsQuadratic S := by
  obtain ⟨R, _, f, hf, hq, _⟩ := h
  exact ⟨R, inferInstance, f, hf, hq⟩

theorem EmbedsBoth.cubic {S : Type u} [SkewLattice S] (h : EmbedsBoth S) : EmbedsCubic S := by
  obtain ⟨R, _, f, hf, _, hq⟩ := h
  exact ⟨R, inferInstance, f, hf, hq⟩

/-- **Problem 1.3, primitive case.**  For the primitive skew lattice `Prim θ θ'` the following are
equivalent: it embeds in a ring with the quadratic join; it embeds in a ring with the cubic join; it
embeds in a ring with identity in which both joins give its join; both factors have an injective
labelling by an abelian group making the coset bijections translations; both holonomy groups are
abelian and act freely. -/
theorem main (θ : J → I → Equiv.Perm C) (θ' : J' → I' → Equiv.Perm C') (i₀ : I) (j₀ : J) (c₀ : C)
    (i₀' : I') (j₀' : J') (c₀' : C') :
    List.TFAE [EmbedsQuadratic (Prim θ θ'), EmbedsCubic (Prim θ θ'), EmbedsBoth (Prim θ θ'),
      Label θ ∧ Label θ', Good θ i₀ j₀ ∧ Good θ' i₀' j₀'] := by
  tfae_have 3 → 1 := EmbedsBoth.quadratic
  tfae_have 3 → 2 := EmbedsBoth.cubic
  tfae_have 4 → 3 := fun h => embeds_of_label h.1 h.2
  tfae_have 5 → 4 := fun h => ⟨label_of_good h.1, label_of_good h.2⟩
  tfae_have 1 → 5 := by
    rintro ⟨R, _, f, hf, hq⟩
    exact good_of_quadratic f hf hq i₀ j₀ c₀ i₀' j₀' c₀'
  tfae_have 2 → 5 := by
    rintro ⟨R, _, f, hf, hq⟩
    exact good_of_cubic f hf hq i₀ j₀ c₀ i₀' j₀' c₀'
  tfae_finish

/-! ## The smallest primitive skew lattice that embeds in no ring -/

/-- Coset bijections with one twisted coset pair: a transposition of a three-element fibre. -/
def twist : Fin 2 → Fin 2 → Equiv.Perm (Fin 3) :=
  fun j i => if j = 1 ∧ i = 1 then Equiv.swap 0 1 else 1

/-- The trivial right-handed factor. -/
def triv : Unit → Unit → Equiv.Perm Unit := fun _ _ => 1

lemma twist_not_good : ¬ Good twist 0 0 := by
  intro h
  have hmem : hol twist 0 0 (1, 1) ∈ Hol twist 0 0 := Subgroup.subset_closure ⟨(1, 1), rfl⟩
  have h1 := h.2 _ hmem 2 (by decide)
  have h2 := congrArg (fun g : Equiv.Perm (Fin 3) => g 0) h1
  revert h2
  decide

/-- **"Perhaps all primitive skew lattices can be so embedded": no.**  `Prim twist triv` embeds in no
ring (with or without identity, in any universe), neither with the quadratic nor with the cubic
join. -/
theorem not_all_embed {R : Type v} [NonUnitalRing R] (f : Prim twist triv → R)
    (hf : Function.Injective f) : ¬ IsQuadratic f ∧ ¬ IsCubic f :=
  ⟨fun h => twist_not_good (good_of_quadratic f hf h 0 0 0 () () ()).1,
    fun h => twist_not_good (good_of_cubic f hf h 0 0 0 () () ()).1⟩

/-- `Prim θ θ'` as a disjoint union of products. -/
def Prim.equiv (θ : J → I → Equiv.Perm C) (θ' : J' → I' → Equiv.Perm C') :
    Prim θ θ' ≃ ((I × C) × (I' × C')) ⊕ ((J × C) × (J' × C')) where
  toFun
    | .up i c i' c' => .inl ((i, c), (i', c'))
    | .dn j c j' c' => .inr ((j, c), (j', c'))
  invFun
    | .inl ((i, c), (i', c')) => .up i c i' c'
    | .inr ((j, c), (j', c')) => .dn j c j' c'
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ <;> rfl

theorem card_twist : Nat.card (Prim twist triv) = 12 := by
  rw [Nat.card_congr (Prim.equiv twist triv), Nat.card_eq_fintype_card]
  rfl

lemma card_prim [Finite I] [Finite J] [Finite C] [Finite I'] [Finite J'] [Finite C']
    (θ : J → I → Equiv.Perm C) (θ' : J' → I' → Equiv.Perm C') :
    Nat.card (Prim θ θ') = Nat.card I * Nat.card C * (Nat.card I' * Nat.card C')
      + Nat.card J * Nat.card C * (Nat.card J' * Nat.card C') := by
  rw [Nat.card_congr (Prim.equiv θ θ'), Nat.card_sum]
  simp only [Nat.card_prod]

lemma good_of_hol_trivial {θ : J → I → Equiv.Perm C} {i₀ : I} {j₀ : J}
    (h : ∀ p, hol θ i₀ j₀ p = 1) : Good θ i₀ j₀ := by
  have hbot : ∀ g ∈ Hol θ i₀ j₀, g = 1 := by
    intro g hg
    have : Hol θ i₀ j₀ ≤ ⊥ := by
      rw [Hol, Subgroup.closure_le]
      rintro _ ⟨p, rfl⟩
      rw [h p]; exact Subgroup.one_mem _
    exact Subgroup.mem_bot.1 (this hg)
  exact ⟨fun g hg k hk => by rw [hbot g hg, hbot k hk], fun g hg _ _ => hbot g hg⟩

/-- The holonomy condition can only fail with at least two upper cosets, two lower cosets and a
fibre with at least three elements. -/
lemma good_of_small [Finite I] [Finite J] [Finite C] {θ : J → I → Equiv.Perm C} {i₀ : I} {j₀ : J}
    (h : Nat.card I ≤ 1 ∨ Nat.card J ≤ 1 ∨ Nat.card C ≤ 2) : Good θ i₀ j₀ := by
  rcases h with h | h | h
  · have : Subsingleton I := (Finite.card_le_one_iff_subsingleton).1 h
    apply good_of_hol_trivial
    rintro ⟨j, i⟩
    rw [hol, Subsingleton.elim i i₀]; group
  · have : Subsingleton J := (Finite.card_le_one_iff_subsingleton).1 h
    apply good_of_hol_trivial
    rintro ⟨j, i⟩
    rw [hol, Subsingleton.elim j j₀]; group
  · have tri : ∀ x y z : C, x = y ∨ y = z ∨ x = z := by
      classical
      intro x y z
      by_contra hne
      push Not at hne
      have := Fintype.ofFinite C
      have h3 : ({x, y, z} : Finset C).card = 3 := by
        rw [Finset.card_eq_three]; exact ⟨x, y, z, hne.1, hne.2.2, hne.2.1, rfl⟩
      have := Finset.card_le_univ ({x, y, z} : Finset C)
      rw [h3, ← Nat.card_eq_fintype_card] at this
      omega
    have fix : ∀ (g : Equiv.Perm C) (c : C), g c = c → g = 1 := by
      intro g c hc
      ext d
      rw [Equiv.Perm.one_apply]
      rcases tri c d (g d) with e | e | e
      · rw [← e, hc]
      · exact e.symm
      · have : c = d := g.injective (hc.trans e)
        rw [← this, hc]
    refine ⟨fun g _ k _ => ?_, fun g _ c hc => fix g c hc⟩
    by_cases hgf : ∃ c, g c = c
    · obtain ⟨c, hc⟩ := hgf; rw [fix g c hc, one_mul, mul_one]
    by_cases hkf : ∃ c, k c = c
    · obtain ⟨c, hc⟩ := hkf; rw [fix k c hc, one_mul, mul_one]
    have : g = k := by
      ext c
      rcases tri c (g c) (k c) with e | e | e
      · exact absurd ⟨c, e.symm⟩ hgf
      · exact e
      · exact absurd ⟨c, e.symm⟩ hkf
    rw [this]

/-- Twelve is optimal: every `Prim θ θ'` with fewer than 12 elements embeds in a ring. -/
theorem embeds_of_card_lt [Finite I] [Finite J] [Finite C] [Finite I'] [Finite J'] [Finite C']
    [Nonempty I] [Nonempty J] [Nonempty C] [Nonempty I'] [Nonempty J'] [Nonempty C']
    (θ : J → I → Equiv.Perm C) (θ' : J' → I' → Equiv.Perm C')
    (h : Nat.card (Prim θ θ') < 12) : EmbedsBoth (Prim θ θ') := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨c₀⟩ := ‹Nonempty C›
  obtain ⟨i₀'⟩ := ‹Nonempty I'›
  obtain ⟨j₀'⟩ := ‹Nonempty J'›
  obtain ⟨c₀'⟩ := ‹Nonempty C'›
  have : Nonempty I := ⟨i₀⟩
  have : Nonempty J := ⟨j₀⟩
  have : Nonempty C := ⟨c₀⟩
  have : Nonempty I' := ⟨i₀'⟩
  have : Nonempty J' := ⟨j₀'⟩
  have : Nonempty C' := ⟨c₀'⟩
  rw [card_prim] at h
  have pI : 0 < Nat.card I := Nat.card_pos
  have pJ : 0 < Nat.card J := Nat.card_pos
  have pC : 0 < Nat.card C := Nat.card_pos
  have pI' : 0 < Nat.card I' := Nat.card_pos
  have pJ' : 0 < Nat.card J' := Nat.card_pos
  have pC' : 0 < Nat.card C' := Nat.card_pos
  have arith : ∀ a b c d e f : ℕ, 0 < d → 0 < e → 0 < f → 2 ≤ a → 2 ≤ b → 3 ≤ c →
      12 ≤ a * c * (d * f) + b * c * (e * f) := by
    intro a b c d e f hd he hf ha hb hc
    have h1 : 6 ≤ a * c := by nlinarith
    have h2 : 6 ≤ b * c := by nlinarith
    have h3 : 1 ≤ d * f := Nat.mul_pos hd hf
    have h4 : 1 ≤ e * f := Nat.mul_pos he hf
    nlinarith
  refine embeds_of_label (label_of_good (good_of_small (i₀ := i₀) (j₀ := j₀) ?_))
    (label_of_good (good_of_small (i₀ := i₀') (j₀ := j₀') ?_))
  · by_contra hcon
    push Not at hcon
    have := arith (Nat.card I) (Nat.card J) (Nat.card C) (Nat.card I') (Nat.card J') (Nat.card C')
      pI' pJ' pC' (by omega) (by omega) (by omega)
    omega
  · by_contra hcon
    push Not at hcon
    have := arith (Nat.card I') (Nat.card J') (Nat.card C') (Nat.card I) (Nat.card J) (Nat.card C)
      pI pJ pC (by omega) (by omega) (by omega)
    rw [mul_comm (Nat.card I' * Nat.card C'), mul_comm (Nat.card J' * Nat.card C')] at this
    omega

/-! ## Every primitive skew lattice has this form -/

/-- `U` is the upper and its complement the lower one of exactly two `𝒟`-classes. -/
structure PrimOn {S : Type u} (K : SkewLattice S) (U : Set S) : Prop where
  classes : ∀ x y : S, @DRel S K x y ↔ (x ∈ U ↔ y ∈ U)
  above : ∀ x y : S, x ∈ U → y ∉ U → K.meet (K.meet y x) y = y

/-- A primitive skew lattice: exactly two `𝒟`-classes, one above the other. -/
def IsPrimitive (S : Type u) [K : SkewLattice S] : Prop :=
  ∃ U : Set S, U.Nonempty ∧ Uᶜ.Nonempty ∧ PrimOn K U

theorem Prim.isPrimitive [Nonempty I] [Nonempty J] [Nonempty C] [Nonempty I'] [Nonempty J']
    [Nonempty C'] (θ : J → I → Equiv.Perm C) (θ' : J' → I' → Equiv.Perm C') :
    IsPrimitive (Prim θ θ') := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨c₀⟩ := ‹Nonempty C›
  obtain ⟨i₀'⟩ := ‹Nonempty I'›
  obtain ⟨j₀'⟩ := ‹Nonempty J'›
  obtain ⟨c₀'⟩ := ‹Nonempty C'›
  exact ⟨{x | Prim.isUp x}, ⟨.up i₀ c₀ i₀' c₀', trivial⟩, ⟨.dn j₀ c₀ j₀' c₀', fun h => h⟩,
    fun x y => Prim.dRel_iff x y, fun x y hx hy => Prim.up_above_dn x y hx hy⟩

section Abstract

variable {S : Type u}

/-- Left-right dual. -/
@[reducible] def SkewLattice.opp (K : SkewLattice S) : SkewLattice S where
  meet x y := K.meet y x
  join x y := K.join y x
  meet_assoc x y z := (K.meet_assoc z y x).symm
  join_assoc x y z := (K.join_assoc z y x).symm
  meet_idem := K.meet_idem
  join_idem := K.join_idem
  absorb1 x y := K.absorb2 x y
  absorb2 x y := K.absorb1 x y
  absorb3 x y := K.absorb4 x y
  absorb4 x y := K.absorb3 x y

/-- Order dual. -/
@[reducible] def SkewLattice.dual (K : SkewLattice S) : SkewLattice S where
  meet := K.join
  join := K.meet
  meet_assoc := K.join_assoc
  join_assoc := K.meet_assoc
  meet_idem := K.join_idem
  join_idem := K.meet_idem
  absorb1 := K.absorb3
  absorb2 := K.absorb4
  absorb3 := K.absorb1
  absorb4 := K.absorb2

variable {K : SkewLattice S} {U : Set S}

lemma join_of_meet_left {x y : S} (h : K.meet x y = x) : K.join x y = y := by
  have := K.absorb4 y x
  rwa [h] at this

lemma join_of_meet_right {x y : S} (h : K.meet x y = y) : K.join x y = x := by
  have := K.absorb3 x y
  rwa [h] at this

/-- `x ∧ y ∧ x = x` implies `y ∨ x ∨ y = y`. -/
lemma below_dual {x y : S} (h : K.meet (K.meet x y) x = x) : K.join (K.join y x) y = y := by
  have h1 : K.join x (K.meet y x) = K.meet y x := by
    apply join_of_meet_left
    rw [← K.meet_assoc, h]
  have h2 : K.join y (K.meet y x) = y := K.absorb3 y x
  have h3 : K.join (K.join y x) (K.meet y x) = y := by rw [K.join_assoc, h1, h2]
  calc K.join (K.join y x) y = K.join (K.join y x) (K.join (K.join y x) (K.meet y x)) := by rw [h3]
    _ = K.join (K.join y x) (K.meet y x) := by rw [← K.join_assoc, K.join_idem]
    _ = y := h3

lemma PrimOn.opp (h : PrimOn K U) : PrimOn K.opp U where
  classes x y := by
    rw [← h.classes x y]
    show K.meet x (K.meet y x) = x ∧ K.meet y (K.meet x y) = y ↔ _
    rw [← K.meet_assoc, ← K.meet_assoc]
    exact Iff.rfl
  above x y hx hy := by
    show K.meet y (K.meet x y) = y
    rw [← K.meet_assoc]; exact h.above x y hx hy

lemma PrimOn.dual (h : PrimOn K U) : PrimOn K.dual Uᶜ where
  classes x y := by
    have e : @DRel S K.dual x y ↔ @DRel S K x y :=
      ⟨fun hd => ⟨below_dual (K := K.dual) hd.2, below_dual (K := K.dual) hd.1⟩,
        fun hd => ⟨below_dual (K := K) hd.2, below_dual (K := K) hd.1⟩⟩
    rw [e, h.classes x y]
    simp only [Set.mem_compl_iff]
    tauto
  above x y hx hy := below_dual (K := K) (h.above y x (by simpa using hy) hx)

namespace PrimOn

/-- In one class, `x ∧ y ∧ x = x`. -/
lemma rect (h : PrimOn K U) {x y : S} (hxy : x ∈ U ↔ y ∈ U) : K.meet (K.meet x y) x = x :=
  ((h.classes x y).2 hxy).1

lemma mem_of (h : PrimOn K U) {x y : S} (h1 : K.meet (K.meet x y) x = x)
    (h2 : K.meet (K.meet y x) y = y) : x ∈ U ↔ y ∈ U := (h.classes x y).1 ⟨h1, h2⟩

/-- The class of a product inside one class. -/
lemma meet_mem_iff (h : PrimOn K U) {x y : S} (hxy : x ∈ U ↔ y ∈ U) : K.meet x y ∈ U ↔ x ∈ U := by
  apply h.mem_of
  · rw [h.rect hxy, ← K.meet_assoc, K.meet_idem]
  · rw [← K.meet_assoc x x y, K.meet_idem, h.rect hxy]

/-- Inside one class the middle factor can be dropped. -/
lemma rect3 (h : PrimOn K U) {x y z : S} (hxy : x ∈ U ↔ y ∈ U) (hxz : x ∈ U ↔ z ∈ U) :
    K.meet (K.meet x y) z = K.meet x z := by
  have hzx : K.meet (K.meet z x) z = z := h.rect hxz.symm
  have hyz : K.meet y z ∈ U ↔ y ∈ U := h.meet_mem_iff (hxy.symm.trans hxz)
  have h1 : K.meet (K.meet x (K.meet y z)) x = x := h.rect (hxy.trans hyz.symm)
  calc K.meet (K.meet x y) z = K.meet (K.meet x y) (K.meet (K.meet z x) z) := by rw [hzx]
    _ = K.meet (K.meet (K.meet x (K.meet y z)) x) z := by simp only [K.meet_assoc]
    _ = K.meet x z := by rw [h1]

lemma up_dn_mem (h : PrimOn K U) {a b : S} (ha : a ∈ U) (hb : b ∉ U) : K.meet a b ∉ U := by
  have hab := h.above a b ha hb
  have : K.meet a b ∈ U ↔ b ∈ U := by
    apply h.mem_of
    · rw [K.meet_assoc a b b, K.meet_idem, K.meet_assoc a b, ← K.meet_assoc b a b, hab]
    · rw [← K.meet_assoc b a b, hab, K.meet_idem]
  rwa [this]

lemma dn_up_mem (h : PrimOn K U) {a b : S} (ha : a ∈ U) (hb : b ∉ U) : K.meet b a ∉ U :=
  h.opp.up_dn_mem ha hb

lemma join_mem_of_left (h : PrimOn K U) {a y : S} (ha : a ∈ U) : K.join a y ∈ U := by
  by_contra hu
  have h1 := h.above a (K.join a y) ha hu
  have h2 : K.meet (K.meet a (K.join a y)) a = a := by rw [K.absorb1, K.meet_idem]
  exact hu ((h.mem_of h2 h1).1 ha)

lemma join_mem_of_right (h : PrimOn K U) {a y : S} (ha : a ∈ U) : K.join y a ∈ U :=
  h.opp.join_mem_of_left ha

/-- Inside one class the join is the reversed meet. -/
lemma join_eq (h : PrimOn K U) {x y : S} (hxy : x ∈ U ↔ y ∈ U) : K.join x y = K.meet y x := by
  have hu : K.join x y ∈ U ↔ x ∈ U := by
    have := h.dual.meet_mem_iff (x := x) (y := y) (not_congr hxy)
    exact not_iff_not.1 this
  have h1 : K.meet (K.meet (K.join x y) (K.meet y x)) (K.join x y) = K.join x y :=
    h.rect (hu.trans ((h.meet_mem_iff hxy.symm).trans hxy.symm).symm)
  calc K.join x y = K.meet (K.meet (K.join x y) (K.meet y x)) (K.join x y) := h1.symm
    _ = K.meet (K.meet (K.join x y) y) (K.meet x (K.join x y)) := by simp only [K.meet_assoc]
    _ = K.meet y x := by rw [K.absorb2, K.absorb1]

/-- Regularity: an upper element between an upper and a lower one can be dropped. -/
lemma reg (h : PrimOn K U) {a m w : S} (ha : a ∈ U) (hm : m ∈ U) :
    K.meet (K.meet a m) w = K.meet a w := by
  obtain ⟨x, hx⟩ : ∃ x, x = K.meet a m := ⟨_, rfl⟩
  have hxU : x ∈ U := by rw [hx]; exact (h.meet_mem_iff (iff_of_true ha hm)).2 ha
  have xa : K.meet x a = a := by rw [hx]; exact h.rect (iff_of_true ha hm)
  have ax : K.meet a x = x := by rw [hx, ← K.meet_assoc, K.meet_idem]
  have jxa : K.join x a = x := join_of_meet_right xa
  have hk : K.join a w ∈ U := h.join_mem_of_left ha
  have e1 : K.join x w = K.meet (K.join a w) x := by
    rw [← h.join_eq (iff_of_true hxU hk), ← K.join_assoc, jxa]
  have e2 : K.meet (K.join a w) (K.meet x w) = w := by
    rw [← K.meet_assoc, ← e1, K.absorb2]
  rw [← hx]
  calc K.meet x w = K.meet a (K.meet x w) := by rw [← K.meet_assoc, ax]
    _ = K.meet (K.meet a (K.join a w)) (K.meet x w) := by rw [K.absorb1]
    _ = K.meet a w := by rw [K.meet_assoc, e2]

end PrimOn

/-- Coordinates for a left-handed primitive skew lattice, given by its two mixed operations. -/
lemma left_coords {X Y : Type u} (φ : X → Y → Y) (ψ : X → Y → X) (x₀ : X) (y₀ : Y)
    (h1 : ∀ x x' y, φ x (φ x' y) = φ x y) (h2 : ∀ x y y', ψ (ψ x y') y = ψ x y)
    (h3 : ∀ x y, φ (ψ x y) y = y) (h4 : ∀ x y, ψ x (φ x y) = x) (hψ : ψ x₀ y₀ = x₀) :
    ∃ (I J C : Type u) (θ : J → I → Equiv.Perm C) (eA : X ≃ I × C) (eB : Y ≃ J × C),
      (∀ x y, eB (φ x y) = ((eB y).1, θ (eB y).1 (eA x).1 (eA x).2)) ∧
      ∀ x y, eA (ψ x y) = ((eA x).1, (θ (eB y).1 (eA x).1).symm (eB y).2) := by
  have m1 : ∀ x y, φ (ψ x₀ (φ x y)) y = φ x y := fun x y => by
    rw [← h1 (ψ x₀ (φ x y)) x y, h3]
  have m2 : ∀ x y z, φ (ψ x (φ z y)) y = φ z y := fun x y z => by
    rw [← h1 (ψ x (φ z y)) z y, h3]
  have m3 : ∀ c, ψ c y₀ = x₀ → ∀ y, ψ x₀ (φ c y) = c := fun c hc y => by
    rw [← hc, h2, h4]
  have mC : ∀ y, ψ (ψ x₀ y) y₀ = x₀ := fun y => by rw [h2, hψ]
  let I := {x : X // ψ x y₀ = x}
  let J := {y : Y // φ x₀ y = y}
  let C := {x : X // ψ x y₀ = x₀}
  let eA : X ≃ I × C :=
    { toFun := fun x => (⟨ψ x y₀, h2 _ _ _⟩, ⟨ψ x₀ (φ x y₀), mC _⟩)
      invFun := fun p => ψ p.1.1 (φ p.2.1 y₀)
      left_inv := fun x => by
        show ψ (ψ x y₀) (φ (ψ x₀ (φ x y₀)) y₀) = x
        rw [m1, h2, h4]
      right_inv := fun p => by
        obtain ⟨⟨i, hi⟩, ⟨c, hc⟩⟩ := p
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show ψ (ψ i (φ c y₀)) y₀ = i
          rw [h2, hi]
        · show ψ x₀ (φ (ψ i (φ c y₀)) y₀) = c
          rw [m2, m3 c hc] }
  let eB : Y ≃ J × C :=
    { toFun := fun y => (⟨φ x₀ y, h1 _ _ _⟩, ⟨ψ x₀ y, mC _⟩)
      invFun := fun p => φ p.2.1 p.1.1
      left_inv := fun y => by
        show φ (ψ x₀ y) (φ x₀ y) = y
        rw [h1, h3]
      right_inv := fun p => by
        obtain ⟨⟨j, hj⟩, ⟨c, hc⟩⟩ := p
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show φ x₀ (φ c j) = j
          rw [h1, hj]
        · show ψ x₀ (φ c j) = c
          exact m3 c hc j }
  let θ : J → I → Equiv.Perm C := fun j i =>
    { toFun := fun c => ⟨ψ x₀ (φ (ψ i.1 (φ c.1 y₀)) j.1), mC _⟩
      invFun := fun c => ⟨ψ x₀ (φ (ψ i.1 (φ c.1 j.1)) y₀), mC _⟩
      left_inv := fun c => by
        apply Subtype.ext
        show ψ x₀ (φ (ψ i.1 (φ (ψ x₀ (φ (ψ i.1 (φ c.1 y₀)) j.1)) j.1)) y₀) = c.1
        rw [m1]
        have e : ψ i.1 (φ (ψ i.1 (φ c.1 y₀)) j.1) = ψ i.1 (φ c.1 y₀) := by
          rw [← h2 i.1 (φ (ψ i.1 (φ c.1 y₀)) j.1) (φ c.1 y₀), h4]
        rw [e, m2, m3 c.1 c.2]
      right_inv := fun c => by
        apply Subtype.ext
        show ψ x₀ (φ (ψ i.1 (φ (ψ x₀ (φ (ψ i.1 (φ c.1 j.1)) y₀)) y₀)) j.1) = c.1
        rw [m1]
        have e : ψ i.1 (φ (ψ i.1 (φ c.1 j.1)) y₀) = ψ i.1 (φ c.1 j.1) := by
          rw [← h2 i.1 (φ (ψ i.1 (φ c.1 j.1)) y₀) (φ c.1 j.1), h4]
        rw [e, m2, m3 c.1 c.2] }
  refine ⟨I, J, C, θ, eA, eB, fun x y => ?_, fun x y => ?_⟩
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show φ x₀ (φ x y) = φ x₀ y
      rw [h1]
    · show ψ x₀ (φ x y) = ψ x₀ (φ (ψ (ψ x y₀) (φ (ψ x₀ (φ x y₀)) y₀)) (φ x₀ y))
      rw [m1, h2, h4, h1]
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show ψ (ψ x y) y₀ = ψ x y₀
      rw [h2]
    · show ψ x₀ (φ (ψ x y) y₀) = ψ x₀ (φ (ψ (ψ x y₀) (φ (ψ x₀ y) (φ x₀ y))) y₀)
      rw [h1, h3, h2]

namespace PrimOn

/-- The left-handed part of a primitive skew lattice at a comparable pair `b₀ ≤ a₀`. -/
lemma left_part (h : PrimOn K U) {a₀ b₀ : S} (ha : a₀ ∈ U) (hb : b₀ ∉ U)
    (hab : K.meet a₀ b₀ = b₀) :
    ∃ (I J C : Type u) (θ : J → I → Equiv.Perm C) (eA : {x : S // x ∈ U ∧ K.meet x a₀ = x} ≃ I × C)
      (eB : {y : S // y ∉ U ∧ K.meet y b₀ = y} ≃ J × C),
      (∀ x y z, z.1 = K.meet x.1 y.1 → eB z = ((eB y).1, θ (eB y).1 (eA x).1 (eA x).2)) ∧
      ∀ x y z, z.1 = K.join x.1 y.1 → eA z = ((eA x).1, (θ (eB y).1 (eA x).1).symm (eB y).2) := by
  let X := {x : S // x ∈ U ∧ K.meet x a₀ = x}
  let Y := {y : S // y ∉ U ∧ K.meet y b₀ = y}
  let φ : X → Y → Y := fun x y => ⟨K.meet x.1 y.1, h.up_dn_mem x.2.1 y.2.1, by
    rw [K.meet_assoc, y.2.2]⟩
  have hXmem : ∀ (x : X) (y : Y), K.join x.1 y.1 ∈ U := fun x y => h.join_mem_of_left x.2.1
  let ψ : X → Y → X := fun x y => ⟨K.join x.1 y.1, hXmem x y, by
    have e : K.join a₀ x.1 = x.1 := by
      rw [h.join_eq (iff_of_true ha x.2.1), x.2.2]
    rw [← h.join_eq (iff_of_true ha (hXmem x y)), ← K.join_assoc, e]⟩
  obtain ⟨I, J, C, θ, eA, eB, e1, e2⟩ := left_coords φ ψ ⟨a₀, ha, K.meet_idem _⟩
    ⟨b₀, hb, K.meet_idem _⟩
    (fun x x' y => Subtype.ext (by
      show K.meet x.1 (K.meet x'.1 y.1) = K.meet x.1 y.1
      rw [← K.meet_assoc, h.reg x.2.1 x'.2.1]))
    (fun x y y' => Subtype.ext (by
      show K.join (K.join x.1 y'.1) y.1 = K.join x.1 y.1
      have : K.join y'.1 y.1 = y.1 := by
        rw [h.join_eq (iff_of_false y'.2.1 y.2.1)]
        have e := h.rect3 (x := y.1) (y := b₀) (z := y'.1) (iff_of_false y.2.1 hb)
          (iff_of_false y.2.1 y'.2.1)
        have e' := h.rect3 (x := y.1) (y := y'.1) (z := b₀) (iff_of_false y.2.1 y'.2.1)
          (iff_of_false y.2.1 hb)
        rw [K.meet_assoc, y'.2.2, y.2.2] at e'
        exact e'
      rw [K.join_assoc, this]))
    (fun x y => Subtype.ext (K.absorb2 y.1 x.1))
    (fun x y => Subtype.ext (K.absorb3 x.1 y.1))
    (Subtype.ext (join_of_meet_right hab))
  refine ⟨I, J, C, θ, eA, eB, fun x y z hz => ?_, fun x y z hz => ?_⟩
  · rw [← e1]; congr 1; exact Subtype.ext hz
  · rw [← e2]; congr 1; exact Subtype.ext hz

end PrimOn

/-- **Leech's structure theorem.**  Every primitive skew lattice is isomorphic to some
`Prim θ θ'`. -/
theorem structure_theorem (S : Type u) [K : SkewLattice S] (hS : IsPrimitive S) :
    ∃ (I J C I' J' C' : Type u) (_ : Nonempty I) (_ : Nonempty J) (_ : Nonempty C)
      (_ : Nonempty I') (_ : Nonempty J') (_ : Nonempty C') (θ : J → I → Equiv.Perm C)
      (θ' : J' → I' → Equiv.Perm C') (e : S ≃ Prim θ θ'),
      (∀ x y, e (meet x y) = meet (e x) (e y)) ∧ ∀ x y, e (join x y) = join (e x) (e y) := by
  classical
  obtain ⟨U, ⟨a₀, ha⟩, ⟨b, hb⟩, h⟩ := hS
  -- a comparable pair
  obtain ⟨b₀, hb₀, hab, hba⟩ : ∃ b₀, b₀ ∉ U ∧ K.meet a₀ b₀ = b₀ ∧ K.meet b₀ a₀ = b₀ :=
    ⟨K.meet (K.meet a₀ b) a₀, h.dn_up_mem ha (h.up_dn_mem ha hb), by
      rw [← K.meet_assoc, ← K.meet_assoc, K.meet_idem], by
      rw [K.meet_assoc, K.meet_idem]⟩
  obtain ⟨I, J, C, θ, eA, eB, l1, l2⟩ := h.left_part ha hb₀ hab
  obtain ⟨I', J', C', θ', eA', eB', r1, r2⟩ := h.opp.left_part ha hb₀ hba
  -- projections to the two parts
  have pA : ∀ x ∈ U, K.meet x a₀ ∈ U ∧ K.meet (K.meet x a₀) a₀ = K.meet x a₀ := fun x hx =>
    ⟨(h.meet_mem_iff (iff_of_true hx ha)).2 hx, by rw [K.meet_assoc, K.meet_idem]⟩
  have pB : ∀ x ∉ U, K.meet x b₀ ∉ U ∧ K.meet (K.meet x b₀) b₀ = K.meet x b₀ := fun x hx =>
    ⟨fun hm => hx ((h.meet_mem_iff (iff_of_false hx hb₀)).1 hm), by rw [K.meet_assoc, K.meet_idem]⟩
  have pA' : ∀ x ∈ U, K.meet a₀ x ∈ U ∧ K.meet a₀ (K.meet a₀ x) = K.meet a₀ x := fun x hx =>
    ⟨(h.meet_mem_iff (iff_of_true ha hx)).2 ha, by rw [← K.meet_assoc, K.meet_idem]⟩
  have pB' : ∀ x ∉ U, K.meet b₀ x ∉ U ∧ K.meet b₀ (K.meet b₀ x) = K.meet b₀ x := fun x hx =>
    ⟨fun hm => hb₀ ((h.meet_mem_iff (iff_of_false hb₀ hx)).1 hm), by
      rw [← K.meet_assoc, K.meet_idem]⟩
  let up' : ∀ x, x ∈ U → Prim θ θ' := fun x hx =>
    Prim.up (eA ⟨_, pA x hx⟩).1 (eA ⟨_, pA x hx⟩).2 (eA' ⟨_, pA' x hx⟩).1 (eA' ⟨_, pA' x hx⟩).2
  let dn' : ∀ x, x ∉ U → Prim θ θ' := fun x hx =>
    Prim.dn (eB ⟨_, pB x hx⟩).1 (eB ⟨_, pB x hx⟩).2 (eB' ⟨_, pB' x hx⟩).1 (eB' ⟨_, pB' x hx⟩).2
  let f : S → Prim θ θ' := fun x => if hx : x ∈ U then up' x hx else dn' x hx
  have fU : ∀ x (hx : x ∈ U), f x = up' x hx := fun x hx => by simp [f, hx]
  have fD : ∀ x (hx : x ∉ U), f x = dn' x hx := fun x hx => by simp [f, hx]
  have cA : ∀ {p q : {x : S // x ∈ U ∧ K.meet x a₀ = x}}, p.1 = q.1 → eA p = eA q :=
    fun hpq => congrArg eA (Subtype.ext hpq)
  have cB : ∀ {p q : {x : S // x ∉ U ∧ K.meet x b₀ = x}}, p.1 = q.1 → eB p = eB q :=
    fun hpq => congrArg eB (Subtype.ext hpq)
  have cA' : ∀ {p q : {x : S // x ∈ U ∧ K.meet a₀ x = x}}, p.1 = q.1 → eA' p = eA' q :=
    fun hpq => congrArg eA' (Subtype.ext hpq)
  have cB' : ∀ {p q : {x : S // x ∉ U ∧ K.meet b₀ x = x}}, p.1 = q.1 → eB' p = eB' q :=
    fun hpq => congrArg eB' (Subtype.ext hpq)
  -- dual regularity laws
  have regR : ∀ {a m w : S}, a ∈ U → m ∈ U → K.meet w (K.meet m a) = K.meet w a :=
    fun ha hm => h.opp.reg ha hm
  have regJ : ∀ {a m w : S}, a ∉ U → m ∉ U → K.join (K.join a m) w = K.join a w :=
    fun ha hm => h.dual.reg (a := _) (m := _) ha hm
  have regJR : ∀ {a m w : S}, a ∉ U → m ∉ U → K.join w (K.join m a) = K.join w a :=
    fun ha hm => h.dual.opp.reg (a := _) (m := _) ha hm
  have dnj : ∀ {x y : S}, x ∉ U → y ∉ U → K.join x y ∉ U := fun hx hy =>
    (h.dual.meet_mem_iff (iff_of_true hx hy)).2 hx
  have fmeet : ∀ x y, f (K.meet x y) = meet (f x) (f y) := by
    intro x y
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · have hm := (h.meet_mem_iff (iff_of_true hx hy)).2 hx
      rw [fU x hx, fU y hy, fU _ hm]
      have e1 : eA ⟨_, pA _ hm⟩ = eA ⟨_, pA x hx⟩ := cA (by
        show K.meet (K.meet x y) a₀ = K.meet x a₀
        exact h.rect3 (iff_of_true hx hy) (iff_of_true hx ha))
      have e2 : eA' ⟨_, pA' _ hm⟩ = eA' ⟨_, pA' y hy⟩ := cA' (by
        show K.meet a₀ (K.meet x y) = K.meet a₀ y
        rw [← K.meet_assoc]
        exact h.rect3 (iff_of_true ha hx) (iff_of_true ha hy))
      simp only [up', e1, e2]; rfl
    · have hm := h.up_dn_mem hx hy
      rw [fU x hx, fD y hy, fD _ hm]
      have e1 := l1 ⟨_, pA x hx⟩ ⟨_, pB y hy⟩ ⟨_, pB _ hm⟩ (by
        show K.meet (K.meet x y) b₀ = K.meet (K.meet x a₀) (K.meet y b₀)
        rw [h.reg hx ha, K.meet_assoc])
      have e2 : eB' ⟨_, pB' _ hm⟩ = eB' ⟨_, pB' y hy⟩ := cB' (by
        show K.meet b₀ (K.meet x y) = K.meet b₀ y
        have hz := h.dn_up_mem hx hb₀
        have := h.rect3 (x := b₀) (y := K.meet b₀ x) (z := y) (iff_of_false hb₀ hz)
          (iff_of_false hb₀ hy)
        rw [← K.meet_assoc b₀ b₀ x, K.meet_idem, K.meet_assoc] at this
        exact this)
      simp only [up', dn', e1, e2]; rfl
    · have hm := h.dn_up_mem hy hx
      rw [fD x hx, fU y hy, fD _ hm]
      have e1 : eB ⟨_, pB _ hm⟩ = eB ⟨_, pB x hx⟩ := cB (by
        show K.meet (K.meet x y) b₀ = K.meet x b₀
        have hz := h.up_dn_mem hy hb₀
        have := h.rect3 (x := x) (y := K.meet y b₀) (z := b₀) (iff_of_false hx hz)
          (iff_of_false hx hb₀)
        rw [K.meet_assoc, K.meet_assoc y b₀ b₀, K.meet_idem, ← K.meet_assoc] at this
        exact this)
      have e2 := r1 ⟨_, pA' y hy⟩ ⟨_, pB' x hx⟩ ⟨_, pB' _ hm⟩ (by
        show K.meet b₀ (K.meet x y) = K.meet (K.meet b₀ x) (K.meet a₀ y)
        rw [regR hy ha, K.meet_assoc])
      simp only [up', dn', e1, e2]; rfl
    · have hm : K.meet x y ∉ U := fun hm => hx ((h.meet_mem_iff (iff_of_false hx hy)).1 hm)
      rw [fD x hx, fD y hy, fD _ hm]
      have e1 : eB ⟨_, pB _ hm⟩ = eB ⟨_, pB x hx⟩ := cB (by
        show K.meet (K.meet x y) b₀ = K.meet x b₀
        exact h.rect3 (iff_of_false hx hy) (iff_of_false hx hb₀))
      have e2 : eB' ⟨_, pB' _ hm⟩ = eB' ⟨_, pB' y hy⟩ := cB' (by
        show K.meet b₀ (K.meet x y) = K.meet b₀ y
        rw [← K.meet_assoc]
        exact h.rect3 (iff_of_false hb₀ hx) (iff_of_false hb₀ hy))
      simp only [dn', e1, e2]; rfl
  have fjoin : ∀ x y, f (K.join x y) = join (f x) (f y) := by
    intro x y
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · have hj := h.join_mem_of_left (y := y) hx
      rw [fU x hx, fU y hy, fU _ hj]
      have e0 := h.join_eq (iff_of_true hx hy)
      have e1 : eA ⟨_, pA _ hj⟩ = eA ⟨_, pA y hy⟩ := cA (by
        show K.meet (K.join x y) a₀ = K.meet y a₀
        rw [e0]; exact h.rect3 (iff_of_true hy hx) (iff_of_true hy ha))
      have e2 : eA' ⟨_, pA' _ hj⟩ = eA' ⟨_, pA' x hx⟩ := cA' (by
        show K.meet a₀ (K.join x y) = K.meet a₀ x
        rw [e0, ← K.meet_assoc]
        exact h.rect3 (iff_of_true ha hy) (iff_of_true ha hx))
      simp only [up', e1, e2]; rfl
    · have hj := h.join_mem_of_left (y := y) hx
      rw [fU x hx, fD y hy, fU _ hj]
      have e1 := l2 ⟨_, pA x hx⟩ ⟨_, pB y hy⟩ ⟨_, pA _ hj⟩ (by
        show K.meet (K.join x y) a₀ = K.join (K.meet x a₀) (K.meet y b₀)
        rw [← h.join_eq (iff_of_true ha hj), ← h.join_eq (iff_of_true ha hx),
          ← h.join_eq (iff_of_false hb₀ hy), regJR hy hb₀, K.join_assoc])
      have e2 : eA' ⟨_, pA' _ hj⟩ = eA' ⟨_, pA' x hx⟩ := cA' (by
        show K.meet a₀ (K.join x y) = K.meet a₀ x
        rw [← h.join_eq (iff_of_true hj ha), ← h.join_eq (iff_of_true hx ha)]
        have hz := h.join_mem_of_right (y := y) ha
        have := h.rect3 (x := a₀) (y := K.join y a₀) (z := x) (iff_of_true ha hz)
          (iff_of_true ha hx)
        have hk : K.meet a₀ (K.join y a₀) = K.join y a₀ := by
          rw [← h.join_eq (iff_of_true hz ha), K.join_assoc, K.join_idem]
        rw [K.join_assoc, h.join_eq (iff_of_true hx hz), h.join_eq (iff_of_true hx ha), ← this, hk])
      simp only [up', dn', e1, e2]; rfl
    · have hj := h.join_mem_of_right (y := x) hy
      rw [fD x hx, fU y hy, fU _ hj]
      have e1 : eA ⟨_, pA _ hj⟩ = eA ⟨_, pA y hy⟩ := cA (by
        show K.meet (K.join x y) a₀ = K.meet y a₀
        have hz := h.join_mem_of_left (y := x) ha
        have hk : K.meet (K.join a₀ x) a₀ = K.join a₀ x := by
          rw [← h.join_eq (iff_of_true ha hz), ← K.join_assoc, K.join_idem]
        have := h.rect3 (x := y) (y := K.join a₀ x) (z := a₀) (iff_of_true hy hz)
          (iff_of_true hy ha)
        rw [← h.join_eq (iff_of_true ha hj), ← K.join_assoc, h.join_eq (iff_of_true hz hy), ← this,
          K.meet_assoc, hk])
      have e2 := r2 ⟨_, pA' y hy⟩ ⟨_, pB' x hx⟩ ⟨_, pA' _ hj⟩ (by
        show K.meet a₀ (K.join x y) = K.join (K.meet b₀ x) (K.meet a₀ y)
        rw [← h.join_eq (iff_of_true hj ha), ← h.join_eq (iff_of_true hy ha),
          ← h.join_eq (iff_of_false hx hb₀), regJ hx hb₀, K.join_assoc])
      simp only [up', dn', e1, e2]; rfl
    · have hj := dnj hx hy
      rw [fD x hx, fD y hy, fD _ hj]
      have e0 := h.join_eq (iff_of_false hx hy)
      have e1 : eB ⟨_, pB _ hj⟩ = eB ⟨_, pB y hy⟩ := cB (by
        show K.meet (K.join x y) b₀ = K.meet y b₀
        rw [e0]; exact h.rect3 (iff_of_false hy hx) (iff_of_false hy hb₀))
      have e2 : eB' ⟨_, pB' _ hj⟩ = eB' ⟨_, pB' x hx⟩ := cB' (by
        show K.meet b₀ (K.join x y) = K.meet b₀ x
        rw [e0, ← K.meet_assoc]
        exact h.rect3 (iff_of_false hb₀ hy) (iff_of_false hb₀ hx))
      simp only [dn', e1, e2]; rfl
  have recA : ∀ x ∈ U, K.meet (K.meet x a₀) (K.meet a₀ x) = x := fun x hx => by
    rw [K.meet_assoc, ← K.meet_assoc a₀ a₀ x, K.meet_idem, ← K.meet_assoc]
    exact h.rect (iff_of_true hx ha)
  have recB : ∀ x ∉ U, K.meet (K.meet x b₀) (K.meet b₀ x) = x := fun x hx => by
    rw [K.meet_assoc, ← K.meet_assoc b₀ b₀ x, K.meet_idem, ← K.meet_assoc]
    exact h.rect (iff_of_false hx hb₀)
  have finj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · rw [fU x hx, fU y hy] at hxy
      simp only [up', Prim.up.injEq] at hxy
      obtain ⟨q1, q2, q3, q4⟩ := hxy
      have e1 := congrArg Subtype.val (eA.injective (Prod.ext q1 q2))
      have e2 := congrArg Subtype.val (eA'.injective (Prod.ext q3 q4))
      simp only at e1 e2
      rw [← recA x hx, ← recA y hy, e1, e2]
    · rw [fU x hx, fD y hy] at hxy
      simp [up', dn'] at hxy
    · rw [fD x hx, fU y hy] at hxy
      simp [up', dn'] at hxy
    · rw [fD x hx, fD y hy] at hxy
      simp only [dn', Prim.dn.injEq] at hxy
      obtain ⟨q1, q2, q3, q4⟩ := hxy
      have e1 := congrArg Subtype.val (eB.injective (Prod.ext q1 q2))
      have e2 := congrArg Subtype.val (eB'.injective (Prod.ext q3 q4))
      simp only at e1 e2
      rw [← recB x hx, ← recB y hy, e1, e2]
  have fsurj : Function.Surjective f := by
    intro p
    cases p with
    | up i c i' c' =>
      obtain ⟨⟨x, hx, hx'⟩, ex⟩ := eA.surjective (i, c)
      obtain ⟨⟨y, hy, hy'⟩, ey⟩ := eA'.surjective (i', c')
      change K.meet a₀ y = y at hy'
      have hm := (h.meet_mem_iff (iff_of_true hx hy)).2 hx
      refine ⟨K.meet x y, ?_⟩
      rw [fU _ hm]
      have e1 : eA ⟨_, pA _ hm⟩ = eA ⟨x, hx, hx'⟩ := cA (by
        show K.meet (K.meet x y) a₀ = x
        rw [h.rect3 (iff_of_true hx hy) (iff_of_true hx ha), hx'])
      have e2 : eA' ⟨_, pA' _ hm⟩ = eA' ⟨y, hy, hy'⟩ := cA' (by
        show K.meet a₀ (K.meet x y) = y
        rw [← K.meet_assoc, h.rect3 (iff_of_true ha hx) (iff_of_true ha hy), hy'])
      simp only [up', e1, e2, ex, ey]
    | dn j c j' c' =>
      obtain ⟨⟨x, hx, hx'⟩, ex⟩ := eB.surjective (j, c)
      obtain ⟨⟨y, hy, hy'⟩, ey⟩ := eB'.surjective (j', c')
      change K.meet b₀ y = y at hy'
      have hm : K.meet x y ∉ U := fun hm => hx ((h.meet_mem_iff (iff_of_false hx hy)).1 hm)
      refine ⟨K.meet x y, ?_⟩
      rw [fD _ hm]
      have e1 : eB ⟨_, pB _ hm⟩ = eB ⟨x, hx, hx'⟩ := cB (by
        show K.meet (K.meet x y) b₀ = x
        rw [h.rect3 (iff_of_false hx hy) (iff_of_false hx hb₀), hx'])
      have e2 : eB' ⟨_, pB' _ hm⟩ = eB' ⟨y, hy, hy'⟩ := cB' (by
        show K.meet b₀ (K.meet x y) = y
        rw [← K.meet_assoc, h.rect3 (iff_of_false hb₀ hx) (iff_of_false hb₀ hy), hy'])
      simp only [dn', e1, e2, ex, ey]
  exact ⟨I, J, C, I', J', C', ⟨(eA ⟨_, pA a₀ ha⟩).1⟩, ⟨(eB ⟨_, pB b₀ hb₀⟩).1⟩,
    ⟨(eA ⟨_, pA a₀ ha⟩).2⟩, ⟨(eA' ⟨_, pA' a₀ ha⟩).1⟩, ⟨(eB' ⟨_, pB' b₀ hb₀⟩).1⟩,
    ⟨(eA' ⟨_, pA' a₀ ha⟩).2⟩, θ, θ', Equiv.ofBijective f ⟨finj, fsurj⟩, fmeet, fjoin⟩

end Abstract

/-! ## The answer for an arbitrary primitive skew lattice -/

/-- The natural partial order. -/
def NatLE {S : Type u} [SkewLattice S] (y x : S) : Prop := meet x y = y ∧ meet y x = y

/-- An injective labelling by an abelian group for which every coset bijection is a translation:
if `b ≤ a`, `b' ≤ a'`, `a'` lies in the coset of `a` (so `a' = b' ∨ a ∨ b'`) and `b'` in the coset
of `b` (so `b' = a' ∧ b ∧ a'`), then `f b - f a = f b' - f a'`. -/
def Translates (S : Type u) [SkewLattice S] : Prop :=
  ∃ (G : Type u) (_ : AddCommGroup G) (f : S → G), Function.Injective f ∧
    ∀ a a' b b' : S, NatLE b a → NatLE b' a' → a' = join (join b' a) b' →
      b' = meet (meet a' b) a' → f b - f a = f b' - f a'

theorem translates_of_label {θ : J → I → Equiv.Perm C} {θ' : J' → I' → Equiv.Perm C'}
    (h : Label θ) (h' : Label θ') : Translates (Prim θ θ') := by
  obtain ⟨G, _, kA, kB, T, hinj, hT⟩ := h
  obtain ⟨G', _, kA', kB', T', hinj', hT'⟩ := h'
  let f : Prim θ θ' → G × G'
    | .up i c i' c' => (kA (i, c), kA' (i', c'))
    | .dn j c j' c' => (kB (j, c), kB' (j', c'))
  refine ⟨G × G', inferInstance, f, ?_, ?_⟩
  · intro x y hxy
    cases x <;> cases y <;> simp only [f, Prod.mk.injEq] at hxy
    · rename_i i c i' c' k d k' d'
      have e1 := @hinj (Sum.inl (i, c)) (Sum.inl (k, d)) hxy.1
      have e2 := @hinj' (Sum.inl (i', c')) (Sum.inl (k', d')) hxy.2
      simp only [Sum.inl.injEq, Prod.mk.injEq] at e1 e2
      rw [e1.1, e1.2, e2.1, e2.2]
    · rename_i i c i' c' k d k' d'
      have e1 := @hinj (Sum.inl (i, c)) (Sum.inr (k, d)) hxy.1
      simp at e1
    · rename_i i c i' c' k d k' d'
      have e1 := @hinj (Sum.inr (i, c)) (Sum.inl (k, d)) hxy.1
      simp at e1
    · rename_i i c i' c' k d k' d'
      have e1 := @hinj (Sum.inr (i, c)) (Sum.inr (k, d)) hxy.1
      have e2 := @hinj' (Sum.inr (i', c')) (Sum.inr (k', d')) hxy.2
      simp only [Sum.inr.injEq, Prod.mk.injEq] at e1 e2
      rw [e1.1, e1.2, e2.1, e2.2]
  · rintro (⟨i, c, i', c'⟩ | ⟨i, c, i', c'⟩) (⟨k, e, k', e'⟩ | ⟨k, e, k', e'⟩)
      (⟨j, d, j', d'⟩ | ⟨j, d, j', d'⟩) (⟨l, g, l', g'⟩ | ⟨l, g, l', g'⟩) h1 h2 h3 h4 <;>
      simp only [NatLE, SkewLattice.meet, SkewLattice.join, Prim.meetOp, Prim.joinOp,
        Prim.up.injEq, Prim.dn.injEq, reduceCtorEq, and_true, true_and, and_self] at h1 h2 h3 h4
    · obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h1
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h2
      simp
    · obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨rfl, _, rfl, _⟩ := h3
      obtain ⟨rfl, _, rfl, _⟩ := h4
      simp only [f, hT, hT', Prod.mk_sub_mk, add_sub_cancel_left]
    · obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h1
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h2
      simp

theorem good_of_translates {θ : J → I → Equiv.Perm C} {θ' : J' → I' → Equiv.Perm C'}
    (h : Translates (Prim θ θ')) (i₀ : I) (j₀ : J) (c₀ : C) (i₀' : I') (j₀' : J') (c₀' : C') :
    Good θ i₀ j₀ ∧ Good θ' i₀' j₀' := by
  obtain ⟨G, _, f, hf, hT⟩ := h
  constructor
  · refine good_of_label i₀ j₀ (fun i c => f (.up i c i₀' c₀'))
      (fun j d => f (.dn j d j₀' (θ' j₀' i₀' c₀')))
      (fun j i => f (.dn j (θ j i c₀) j₀' (θ' j₀' i₀' c₀')) - f (.up i c₀ i₀' c₀')) ?_ ?_
    · intro c d hcd
      have := hf hcd
      simpa using this
    · intro j i c
      have := hT (.up i c₀ i₀' c₀') (.up i c i₀' c₀') (.dn j (θ j i c₀) j₀' (θ' j₀' i₀' c₀'))
        (.dn j (θ j i c) j₀' (θ' j₀' i₀' c₀')) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        (by simp [SkewLattice.join, Prim.joinOp]) rfl
      rw [this]; abel
  · refine good_of_label i₀' j₀' (fun i' c' => f (.up i₀ c₀ i' c'))
      (fun j' d' => f (.dn j₀ (θ j₀ i₀ c₀) j' d'))
      (fun j' i' => f (.dn j₀ (θ j₀ i₀ c₀) j' (θ' j' i' c₀')) - f (.up i₀ c₀ i' c₀')) ?_ ?_
    · intro c d hcd
      have := hf hcd
      simpa using this
    · intro j' i' c'
      have := hT (.up i₀ c₀ i' c₀') (.up i₀ c₀ i' c') (.dn j₀ (θ j₀ i₀ c₀) j' (θ' j' i' c₀'))
        (.dn j₀ (θ j₀ i₀ c₀) j' (θ' j' i' c')) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        (by simp [SkewLattice.join, Prim.joinOp]) rfl
      rw [this]; abel

section Transport

variable {S P : Type u} [SkewLattice S] [SkewLattice P] (e : S ≃ P)
  (hm : ∀ x y, e (meet x y) = meet (e x) (e y)) (hj : ∀ x y, e (join x y) = join (e x) (e y))

include hm hj

omit hj in
lemma symm_meet (x y : P) : e.symm (meet x y) = meet (e.symm x) (e.symm y) := by
  apply e.injective; rw [hm]; simp

omit hm in
lemma symm_join (x y : P) : e.symm (join x y) = join (e.symm x) (e.symm y) := by
  apply e.injective; rw [hj]; simp

lemma EmbedsQuadratic.transport (h : EmbedsQuadratic S) : EmbedsQuadratic P := by
  obtain ⟨R, _, f, hf, h1, h2⟩ := h
  refine ⟨R, inferInstance, f ∘ e.symm, hf.comp e.symm.injective, fun x y => ?_, fun x y => ?_⟩
  · simp only [Function.comp_apply, symm_meet e hm, h1]
  · simp only [Function.comp_apply, symm_join e hj, h2]

lemma EmbedsCubic.transport (h : EmbedsCubic S) : EmbedsCubic P := by
  obtain ⟨R, _, f, hf, h1, h2⟩ := h
  refine ⟨R, inferInstance, f ∘ e.symm, hf.comp e.symm.injective, fun x y => ?_, fun x y => ?_⟩
  · simp only [Function.comp_apply, symm_meet e hm, h1]
  · simp only [Function.comp_apply, symm_join e hj, h2]

lemma EmbedsBoth.transport (h : EmbedsBoth P) : EmbedsBoth S := by
  obtain ⟨R, _, f, hf, ⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨R, inferInstance, f ∘ e, hf.comp e.injective, ⟨fun x y => ?_, fun x y => ?_⟩,
    fun x y => ?_, fun x y => ?_⟩
  · simp only [Function.comp_apply, hm, h1]
  · simp only [Function.comp_apply, hj, h2]
  · simp only [Function.comp_apply, hm, h1]
  · simp only [Function.comp_apply, hj, h4]

lemma Translates.transport (h : Translates P) : Translates S := by
  obtain ⟨G, _, f, hf, h1⟩ := h
  refine ⟨G, inferInstance, f ∘ e, hf.comp e.injective, fun a a' b b' p q r s => ?_⟩
  refine h1 (e a) (e a') (e b) (e b') ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_
  · rw [← hm, p.1]
  · rw [← hm, p.2]
  · rw [← hm, q.1]
  · rw [← hm, q.2]
  · rw [← hj, ← hj, ← r]
  · rw [← hm, ← hm, ← s]

lemma Translates.transport_symm (h : Translates S) : Translates P := by
  obtain ⟨G, _, f, hf, h1⟩ := h
  refine ⟨G, inferInstance, f ∘ e.symm, hf.comp e.symm.injective, fun a a' b b' p q r s => ?_⟩
  refine h1 (e.symm a) (e.symm a') (e.symm b) (e.symm b') ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_
  · rw [← symm_meet e hm, p.1]
  · rw [← symm_meet e hm, p.2]
  · rw [← symm_meet e hm, q.1]
  · rw [← symm_meet e hm, q.2]
  · rw [← symm_join e hj, ← symm_join e hj, ← r]
  · rw [← symm_meet e hm, ← symm_meet e hm, ← s]

end Transport

/-- **Problem 1.3, first question.**  For every primitive skew lattice `S` the following are
equivalent: `S` embeds in a ring with the quadratic join; `S` embeds in a ring with the cubic join;
`S` embeds in a ring with identity so that both joins give its join; `S` has an injective labelling
by an abelian group for which every coset bijection is a translation. -/
theorem problem_1_3 (S : Type u) [SkewLattice S] (hS : IsPrimitive S) :
    List.TFAE [EmbedsQuadratic S, EmbedsCubic S, EmbedsBoth S, Translates S] := by
  obtain ⟨I, J, C, I', J', C', ⟨i₀⟩, ⟨j₀⟩, ⟨c₀⟩, ⟨i₀'⟩, ⟨j₀'⟩, ⟨c₀'⟩, θ, θ', e, hm, hj⟩ :=
    structure_theorem S hS
  have back : Good θ i₀ j₀ ∧ Good θ' i₀' j₀' → EmbedsBoth S := fun h =>
    (embeds_of_label (label_of_good h.1) (label_of_good h.2)).transport e hm hj
  tfae_have 3 → 1 := EmbedsBoth.quadratic
  tfae_have 3 → 2 := EmbedsBoth.cubic
  tfae_have 1 → 3 := by
    intro h
    obtain ⟨R, _, f, hf, hq⟩ := h.transport e hm hj
    exact back (good_of_quadratic f hf hq i₀ j₀ c₀ i₀' j₀' c₀')
  tfae_have 2 → 3 := by
    intro h
    obtain ⟨R, _, f, hf, hq⟩ := h.transport e hm hj
    exact back (good_of_cubic f hf hq i₀ j₀ c₀ i₀' j₀' c₀')
  tfae_have 4 → 3 := fun h =>
    back (good_of_translates (h.transport_symm e hm hj) i₀ j₀ c₀ i₀' j₀' c₀')
  tfae_have 3 → 4 := by
    intro h
    obtain ⟨R, _, f, hf, hq⟩ := h.quadratic.transport e hm hj
    have hg := good_of_quadratic f hf hq i₀ j₀ c₀ i₀' j₀' c₀'
    exact (translates_of_label (label_of_good hg.1) (label_of_good hg.2)).transport e hm hj
  tfae_finish

/-- **The criterion in coordinates.**  In any coordinates `e : S ≃ Prim θ θ'` (they exist for every
primitive `S` by `structure_theorem`), `S` embeds in a ring if and only if the left and the right
holonomy groups are abelian and act freely. -/
theorem embeds_iff_holonomy (S : Type u) [SkewLattice S] (θ : J → I → Equiv.Perm C)
    (θ' : J' → I' → Equiv.Perm C') (e : S ≃ Prim θ θ')
    (hm : ∀ x y, e (meet x y) = meet (e x) (e y)) (hj : ∀ x y, e (join x y) = join (e x) (e y))
    (i₀ : I) (j₀ : J) (c₀ : C) (i₀' : I') (j₀' : J') (c₀' : C') :
    (EmbedsQuadratic S ↔ Good θ i₀ j₀ ∧ Good θ' i₀' j₀') ∧
      (EmbedsCubic S ↔ Good θ i₀ j₀ ∧ Good θ' i₀' j₀') := by
  have back : Good θ i₀ j₀ ∧ Good θ' i₀' j₀' → EmbedsBoth S := fun h =>
    (embeds_of_label (label_of_good h.1) (label_of_good h.2)).transport e hm hj
  refine ⟨⟨fun h => ?_, fun h => (back h).quadratic⟩, ⟨fun h => ?_, fun h => (back h).cubic⟩⟩
  · obtain ⟨R, _, f, hf, hq⟩ := h.transport e hm hj
    exact good_of_quadratic f hf hq i₀ j₀ c₀ i₀' j₀' c₀'
  · obtain ⟨R, _, f, hf, hq⟩ := h.transport e hm hj
    exact good_of_cubic f hf hq i₀ j₀ c₀ i₀' j₀' c₀'

/-- Twelve is optimal: every primitive skew lattice with fewer than 12 elements embeds in a ring. -/
theorem embeds_of_small (S : Type u) [SkewLattice S] [Finite S] (hS : IsPrimitive S)
    (hcard : Nat.card S < 12) : EmbedsBoth S := by
  obtain ⟨I, J, C, I', J', C', ⟨i₀⟩, ⟨j₀⟩, ⟨c₀⟩, ⟨i₀'⟩, ⟨j₀'⟩, ⟨c₀'⟩, θ, θ', e, hm, hj⟩ :=
    structure_theorem S hS
  have hP : Finite (Prim θ θ') := Finite.of_equiv S e
  have : Finite I := Finite.of_injective (fun i => (Prim.up i c₀ i₀' c₀' : Prim θ θ'))
    fun x y hxy => by simpa using hxy
  have : Finite J := Finite.of_injective (fun j => (Prim.dn j c₀ j₀' c₀' : Prim θ θ'))
    fun x y hxy => by simpa using hxy
  have : Finite C := Finite.of_injective (fun c => (Prim.up i₀ c i₀' c₀' : Prim θ θ'))
    fun x y hxy => by simpa using hxy
  have : Finite I' := Finite.of_injective (fun i => (Prim.up i₀ c₀ i c₀' : Prim θ θ'))
    fun x y hxy => by simpa using hxy
  have : Finite J' := Finite.of_injective (fun j => (Prim.dn j₀ c₀ j c₀' : Prim θ θ'))
    fun x y hxy => by simpa using hxy
  have : Finite C' := Finite.of_injective (fun c => (Prim.up i₀ c₀ i₀' c : Prim θ θ'))
    fun x y hxy => by simpa using hxy
  have : Nonempty I := ⟨i₀⟩
  have : Nonempty J := ⟨j₀⟩
  have : Nonempty C := ⟨c₀⟩
  have : Nonempty I' := ⟨i₀'⟩
  have : Nonempty J' := ⟨j₀'⟩
  have : Nonempty C' := ⟨c₀'⟩
  exact (embeds_of_card_lt θ θ' (by rwa [← Nat.card_congr e])).transport e hm hj

/-- A 12-element primitive skew lattice that embeds in no ring. -/
theorem exists_not_embed : ∃ (S : Type) (_ : SkewLattice S), IsPrimitive S ∧ Nat.card S = 12 ∧
    ¬ EmbedsQuadratic S ∧ ¬ EmbedsCubic S := by
  refine ⟨Prim twist triv, inferInstance, Prim.isPrimitive _ _, card_twist, ?_, ?_⟩
  · rintro ⟨R, _, f, hf, hq⟩
    exact (not_all_embed f hf).1 hq
  · rintro ⟨R, _, f, hf, hq⟩
    exact (not_all_embed f hf).2 hq

end NCS2018P13

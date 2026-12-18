import Mathlib

/-!
# FORM-20555: implicative pseudo-filters and Boolean filters of pseudo-BCK algebras

This file formalizes the crisp answers given in Section 4 of

Wang Wei, Wan Hui, Du Kai and Xu Yang, *On open problems based on fuzzy filters of pseudo
BCK-algebras*, Journal of Intelligent & Fuzzy Systems 29(6) (2015) 2387-2395,
doi:10.3233/IFS-151938.

The paper takes up two open problems:
* Problem 1 (from Zhang-Gong 2010): do implicative pseudo-filters and Boolean filters coincide,
  in pseudo-BCK algebras or in bounded ones?
* Problem 2 (from Gong-Zhang 2011): is a pseudo-BCK algebra an implicative BCK-algebra if and
  only if every pseudo-filter of it is an implicative pseudo-filter (or a Boolean filter)?

Its answers, stated here as published, are:
* `FORM20555.theorem_4_6`: in a bounded pseudo-BCK algebra every implicative pseudo-filter is a
  Boolean filter, and in a pseudo-BCK algebra (pP) every Boolean filter is an implicative
  pseudo-filter;
* `FORM20555.theorem_4_10`, `FORM20555.corollary_4_11` and `FORM20555.theorem_4_12`: a
  pseudo-BCK algebra (pP) is an implicative BCK-algebra if and only if every pseudo-filter of it
  is a Boolean filter, and then every pseudo-filter is also an implicative pseudo-filter.

The results are the authors'. The proofs below are not theirs. The paper argues through fuzzy
filters, and for the (pP) half of Theorem 4.6 it relies on Cor. 4.2, which it states without
proof. Here a direct crisp argument is used instead, through the conditions `condH` and `condS`
below. That argument uses neither boundedness nor (pP). So the general statements are also
recorded, as lemmas:
`PseudoBCK.isImplicativePseudoFilter_iff_isBooleanFilter` and
`PseudoBCK.isImplicativeBCK_iff_forall_isBooleanFilter`.

Definitions follow the paper:
* Definition 2.3: pseudo-BCK algebra `(A, ≥, ⇀, ⇝, 1)`, with axioms (1)-(6);
* Definition 2.5: bounded;
* Definition 2.7: condition (pP);
* Definitions 2.2 and 2.12: (implicative) BCK-algebra;
* Definitions 2.13 and 2.15: 1-type and 2-type implicative pseudo-BCK algebras;
* Definition 3.1: pseudo-filter;
* Definition 3.5: implicative pseudo-filter;
* Definition 3.6: Boolean filter.

In Lean the arrows `⇀` and `⇝` are the fields `harp` and `squig`. The paper's `a ≥ b` is the
field `ge a b`, and `le a b` abbreviates `ge b a`.
-/

namespace FORM20555

/-- A pseudo-BCK algebra (Definition 2.3, p. 2388, after Georgescu-Iorgulescu): a structure
`(A, ≥, ⇀, ⇝, 1)` satisfying axioms (1)-(6) for all `x y z`. The fields `ge`, `harp`, `squig`
and `one` are the paper's `≥`, `⇀`, `⇝` and `1`. -/
structure PseudoBCK (X : Type*) where
  /-- the relation `≥`: `ge a b` is the paper's `a ≥ b` -/
  ge : X → X → Prop
  /-- the arrow `⇀` -/
  harp : X → X → X
  /-- the arrow `⇝` -/
  squig : X → X → X
  /-- the constant `1` -/
  one : X
  /-- (1), first part: `(z ⇀ x) ⇝ (y ⇀ x) ≥ y ⇀ z` -/
  ax1a : ∀ x y z : X, ge (squig (harp z x) (harp y x)) (harp y z)
  /-- (1), second part: `(z ⇝ x) ⇀ (y ⇝ x) ≥ y ⇝ z` -/
  ax1b : ∀ x y z : X, ge (harp (squig z x) (squig y x)) (squig y z)
  /-- (2), first part: `(y ⇀ x) ⇝ x ≥ y` -/
  ax2a : ∀ x y : X, ge (squig (harp y x) x) y
  /-- (2), second part: `(y ⇝ x) ⇀ x ≥ y` -/
  ax2b : ∀ x y : X, ge (harp (squig y x) x) y
  /-- (3): `x ≥ x` -/
  ax3 : ∀ x : X, ge x x
  /-- (4): `1 ≥ x` -/
  ax4 : ∀ x : X, ge one x
  /-- (5): `x ≥ y` and `y ≥ x` imply `x = y` -/
  ax5 : ∀ x y : X, ge x y → ge y x → x = y
  /-- (6): `x ≥ y ⇔ y ⇀ x = 1 ⇔ y ⇝ x = 1` -/
  ax6 : ∀ x y : X, (ge x y ↔ harp y x = one) ∧ (harp y x = one ↔ squig y x = one)

/-- Definition 2.2 (after Meng-Jun): `(A, ⇀, 1)` is a BCK-algebra. Here `a ≥ b` means
`b ⇀ a = 1`, as the paper says (`x ≤ y` means `x ⇀ y = 1`). The conditions are:
(1) `(z ⇀ x) ⇀ (y ⇀ x) ≥ y ⇀ z`, (2) `(y ⇀ x) ⇀ x ≥ y`, (3) `x ≥ x`,
(4) `x ≥ y` and `y ≥ x` imply `x = y`, (5) `x ⇀ 1 = 1`. -/
def IsBCKAlgebra {X : Type*} (imp : X → X → X) (one : X) : Prop :=
  (∀ x y z : X, imp (imp y z) (imp (imp z x) (imp y x)) = one) ∧
    (∀ x y : X, imp y (imp (imp y x) x) = one) ∧
    (∀ x : X, imp x x = one) ∧
    (∀ x y : X, imp y x = one → imp x y = one → x = y) ∧
    (∀ x : X, imp x one = one)

namespace PseudoBCK

variable {X : Type*} (A : PseudoBCK X)

/-- The order of the paper: `x ≤ y` means `y ≥ x`. -/
def le (x y : X) : Prop := A.ge y x

/-- Definition 2.5: `A` is bounded if there is a unique element `0` such that `0 ⇀ x = 1` or
`0 ⇝ x = 1` for any `x`. -/
def IsBounded : Prop := ∃! z : X, ∀ x : X, A.harp z x = A.one ∨ A.squig z x = A.one

/-- Definition 2.7, condition (pP): for all `x y` there exists
`x ⊙ y = min {z | x ≤ y ⇀ z} = min {z | y ≤ x ⇝ z}`, that is, an element that is the least
element of both sets. -/
def HasPP : Prop :=
  ∀ x y : X, ∃ m : X,
    (A.le x (A.harp y m) ∧ ∀ z : X, A.le x (A.harp y z) → A.le m z) ∧
      (A.le y (A.squig x m) ∧ ∀ z : X, A.le y (A.squig x z) → A.le m z)

/-- `A` is an implicative BCK-algebra: its two arrows coincide, so that `A` is the BCK-algebra
`(A, ⇀, 1)` (Definition 2.2), and that BCK-algebra is implicative (Definition 2.12:
`(x ⇀ y) ⇀ x = x`). -/
def IsImplicativeBCK : Prop :=
  (∀ x y : X, A.harp x y = A.squig x y) ∧ IsBCKAlgebra A.harp A.one ∧
    ∀ x y : X, A.harp (A.harp x y) x = x

/-- Definition 2.13: a 1-type implicative pseudo-BCK algebra,
`(x ⇀ y) ⇀ x = (x ⇝ y) ⇝ x = x`. -/
def IsOneTypeImplicative : Prop :=
  ∀ x y : X, A.harp (A.harp x y) x = x ∧ A.squig (A.squig x y) x = x

/-- Definition 2.15: a 2-type implicative pseudo-BCK algebra,
`(x ⇝ y) ⇀ x = (x ⇀ y) ⇝ x = x`. -/
def IsTwoTypeImplicative : Prop :=
  ∀ x y : X, A.harp (A.squig x y) x = x ∧ A.squig (A.harp x y) x = x

/-- Definition 3.1: a pseudo-filter is a nonempty `F` with
(F1) `x ∈ F`, `x ≤ y` imply `y ∈ F`, and
(F2) `x ∈ F` and (`x ⇀ y ∈ F` or `x ⇝ y ∈ F`) imply `y ∈ F`. -/
def IsPseudoFilter (F : Set X) : Prop :=
  F.Nonempty ∧
    (∀ x y : X, x ∈ F → A.le x y → y ∈ F) ∧
    (∀ x y : X, x ∈ F → (A.harp x y ∈ F ∨ A.squig x y ∈ F) → y ∈ F)

/-- Definition 3.5: an implicative pseudo-filter is a pseudo-filter `F` with
(1) `(x ⇀ y) ⇀ x ∈ F` implies `x ∈ F`, and (2) `(x ⇝ y) ⇝ x ∈ F` implies `x ∈ F`. -/
def IsImplicativePseudoFilter (F : Set X) : Prop :=
  A.IsPseudoFilter F ∧
    (∀ x y : X, A.harp (A.harp x y) x ∈ F → x ∈ F) ∧
    (∀ x y : X, A.squig (A.squig x y) x ∈ F → x ∈ F)

/-- Definition 3.6: a Boolean filter is a pseudo-filter `F` with
(1) `(x ⇀ y) ⇝ x ∈ F` implies `x ∈ F`, and (2) `(x ⇝ y) ⇀ x ∈ F` implies `x ∈ F`. -/
def IsBooleanFilter (F : Set X) : Prop :=
  A.IsPseudoFilter F ∧
    (∀ x y : X, A.squig (A.harp x y) x ∈ F → x ∈ F) ∧
    (∀ x y : X, A.harp (A.squig x y) x ∈ F → x ∈ F)

/-! ## Order lemmas, derived from the axioms -/

theorem ax1a_le (x y z : X) : A.le (A.harp y z) (A.squig (A.harp z x) (A.harp y x)) :=
  A.ax1a x y z

theorem ax1b_le (x y z : X) : A.le (A.squig y z) (A.harp (A.squig z x) (A.squig y x)) :=
  A.ax1b x y z

theorem le_squig_harp (x y : X) : A.le y (A.squig (A.harp y x) x) := A.ax2a x y

theorem le_harp_squig (x y : X) : A.le y (A.harp (A.squig y x) x) := A.ax2b x y

theorem le_refl (x : X) : A.le x x := A.ax3 x

theorem le_one (x : X) : A.le x A.one := A.ax4 x

theorem le_antisymm {x y : X} (h1 : A.le x y) (h2 : A.le y x) : x = y := A.ax5 x y h2 h1

theorem le_iff_harp {x y : X} : A.le x y ↔ A.harp x y = A.one := (A.ax6 y x).1

theorem le_iff_squig {x y : X} : A.le x y ↔ A.squig x y = A.one :=
  (A.ax6 y x).1.trans (A.ax6 y x).2

theorem harp_self (x : X) : A.harp x x = A.one := A.le_iff_harp.1 (A.le_refl x)

theorem squig_self (x : X) : A.squig x x = A.one := A.le_iff_squig.1 (A.le_refl x)

theorem eq_one_of_one_le {x : X} (h : A.le A.one x) : x = A.one :=
  A.le_antisymm (A.le_one x) h

/-- `⇀` is antitone in its first argument. -/
theorem harp_antitone {x y : X} (z : X) (h : A.le x y) : A.le (A.harp y z) (A.harp x z) := by
  have h1 : A.le (A.harp x y) (A.squig (A.harp y z) (A.harp x z)) := A.ax1a_le z x y
  rw [A.le_iff_harp.1 h] at h1
  exact A.le_iff_squig.2 (A.eq_one_of_one_le h1)

/-- `⇝` is antitone in its first argument. -/
theorem squig_antitone {x y : X} (z : X) (h : A.le x y) : A.le (A.squig y z) (A.squig x z) := by
  have h1 : A.le (A.squig x y) (A.harp (A.squig y z) (A.squig x z)) := A.ax1b_le z x y
  rw [A.le_iff_squig.1 h] at h1
  exact A.le_iff_harp.2 (A.eq_one_of_one_le h1)

theorem le_trans {x y z : X} (h1 : A.le x y) (h2 : A.le y z) : A.le x z := by
  have h3 : A.le (A.harp y z) (A.harp x z) := A.harp_antitone z h1
  rw [A.le_iff_harp.1 h2] at h3
  exact A.le_iff_harp.2 (A.eq_one_of_one_le h3)

/-- Exchange: `x ≤ y ⇀ z` implies `y ≤ x ⇝ z`. -/
theorem le_squig_of_le_harp {x y z : X} (h : A.le x (A.harp y z)) : A.le y (A.squig x z) :=
  A.le_trans (A.le_squig_harp z y) (A.squig_antitone z h)

/-- Exchange: `y ≤ x ⇝ z` implies `x ≤ y ⇀ z`. -/
theorem le_harp_of_le_squig {x y z : X} (h : A.le y (A.squig x z)) : A.le x (A.harp y z) :=
  A.le_trans (A.le_harp_squig z x) (A.harp_antitone z h)

theorem le_harp_self (x y : X) : A.le x (A.harp y x) :=
  A.le_harp_of_le_squig (by rw [A.squig_self]; exact A.le_one y)

theorem le_squig_self (x y : X) : A.le x (A.squig y x) :=
  A.le_squig_of_le_harp (by rw [A.harp_self]; exact A.le_one y)

/-- `⇀` is monotone in its second argument. -/
theorem harp_mono (x : X) {y z : X} (h : A.le y z) : A.le (A.harp x y) (A.harp x z) := by
  have h1 : A.le (A.harp y z) (A.harp (A.harp x y) (A.harp x z)) :=
    A.le_harp_of_le_squig (A.ax1a_le z x y)
  rw [A.le_iff_harp.1 h] at h1
  exact A.le_iff_harp.2 (A.eq_one_of_one_le h1)

/-- `⇝` is monotone in its second argument. -/
theorem squig_mono (x : X) {y z : X} (h : A.le y z) : A.le (A.squig x y) (A.squig x z) := by
  have h1 : A.le (A.squig y z) (A.squig (A.squig x y) (A.squig x z)) :=
    A.le_squig_of_le_harp (A.ax1b_le z x y)
  rw [A.le_iff_squig.1 h] at h1
  exact A.le_iff_squig.2 (A.eq_one_of_one_le h1)

/-! ## Implicative pseudo-filters and Boolean filters coincide

For a set `F`, `condH F` says that `t ⇀ y ≤ t` implies `t ∈ F`, and `condS F` says the same for
`⇝`. For a pseudo-filter, condition (1) of Definition 3.5 and condition (1) of Definition 3.6 are
each equivalent to `condH F`; the two conditions (2) are each equivalent to `condS F`. -/

/-- `t ⇀ y ≤ t` implies `t ∈ F`. -/
def condH (F : Set X) : Prop := ∀ t y : X, A.le (A.harp t y) t → t ∈ F

/-- `t ⇝ y ≤ t` implies `t ∈ F`. -/
def condS (F : Set X) : Prop := ∀ t y : X, A.le (A.squig t y) t → t ∈ F

theorem one_mem {F : Set X} (hF : A.IsPseudoFilter F) : A.one ∈ F := by
  obtain ⟨x, hx⟩ := hF.1
  exact hF.2.1 x A.one hx (A.le_one x)

theorem condH_of_impl1 {F : Set X} (hF : A.IsPseudoFilter F)
    (h : ∀ x y : X, A.harp (A.harp x y) x ∈ F → x ∈ F) : A.condH F := by
  intro t y hty
  apply h t y
  rw [A.le_iff_harp.1 hty]
  exact A.one_mem hF

theorem condH_of_bool1 {F : Set X} (hF : A.IsPseudoFilter F)
    (h : ∀ x y : X, A.squig (A.harp x y) x ∈ F → x ∈ F) : A.condH F := by
  intro t y hty
  apply h t y
  rw [A.le_iff_squig.1 hty]
  exact A.one_mem hF

theorem condS_of_impl2 {F : Set X} (hF : A.IsPseudoFilter F)
    (h : ∀ x y : X, A.squig (A.squig x y) x ∈ F → x ∈ F) : A.condS F := by
  intro t y hty
  apply h t y
  rw [A.le_iff_squig.1 hty]
  exact A.one_mem hF

theorem condS_of_bool2 {F : Set X} (hF : A.IsPseudoFilter F)
    (h : ∀ x y : X, A.harp (A.squig x y) x ∈ F → x ∈ F) : A.condS F := by
  intro t y hty
  apply h t y
  rw [A.le_iff_harp.1 hty]
  exact A.one_mem hF

/-- `condH F` gives condition (1) of Definition 3.5: with `s = (x ⇀ y) ⇀ x` and `t = s ⇝ x`,
one has `t ⇀ y ≤ x ⇀ y ≤ t`, so `t ∈ F`, and then `x ∈ F` by (F2). -/
theorem impl1_of_condH {F : Set X} (hF : A.IsPseudoFilter F) (h : A.condH F) :
    ∀ x y : X, A.harp (A.harp x y) x ∈ F → x ∈ F := by
  intro x y hs
  have h1 : A.le (A.harp x y) (A.squig (A.harp (A.harp x y) x) x) :=
    A.le_squig_harp x (A.harp x y)
  have h2 : A.le x (A.squig (A.harp (A.harp x y) x) x) := A.le_squig_self x _
  have h3 : A.le (A.harp (A.squig (A.harp (A.harp x y) x) x) y) (A.harp x y) :=
    A.harp_antitone y h2
  have ht : A.squig (A.harp (A.harp x y) x) x ∈ F := h _ y (A.le_trans h3 h1)
  exact hF.2.2 _ x hs (Or.inr ht)

/-- `condH F` gives condition (1) of Definition 3.6: with `s = (x ⇀ y) ⇝ x` and `t = s ⇀ x`,
one has `t ⇀ y ≤ x ⇀ y ≤ t`, so `t ∈ F`, and then `x ∈ F` by (F2). -/
theorem bool1_of_condH {F : Set X} (hF : A.IsPseudoFilter F) (h : A.condH F) :
    ∀ x y : X, A.squig (A.harp x y) x ∈ F → x ∈ F := by
  intro x y hs
  have h1 : A.le (A.harp x y) (A.harp (A.squig (A.harp x y) x) x) :=
    A.le_harp_squig x (A.harp x y)
  have h2 : A.le x (A.harp (A.squig (A.harp x y) x) x) := A.le_harp_self x _
  have h3 : A.le (A.harp (A.harp (A.squig (A.harp x y) x) x) y) (A.harp x y) :=
    A.harp_antitone y h2
  have ht : A.harp (A.squig (A.harp x y) x) x ∈ F := h _ y (A.le_trans h3 h1)
  exact hF.2.2 _ x hs (Or.inl ht)

/-- `condS F` gives condition (2) of Definition 3.5 (the argument of `impl1_of_condH` with the
arrows swapped). -/
theorem impl2_of_condS {F : Set X} (hF : A.IsPseudoFilter F) (h : A.condS F) :
    ∀ x y : X, A.squig (A.squig x y) x ∈ F → x ∈ F := by
  intro x y hs
  have h1 : A.le (A.squig x y) (A.harp (A.squig (A.squig x y) x) x) :=
    A.le_harp_squig x (A.squig x y)
  have h2 : A.le x (A.harp (A.squig (A.squig x y) x) x) := A.le_harp_self x _
  have h3 : A.le (A.squig (A.harp (A.squig (A.squig x y) x) x) y) (A.squig x y) :=
    A.squig_antitone y h2
  have ht : A.harp (A.squig (A.squig x y) x) x ∈ F := h _ y (A.le_trans h3 h1)
  exact hF.2.2 _ x hs (Or.inl ht)

/-- `condS F` gives condition (2) of Definition 3.6 (the argument of `bool1_of_condH` with the
arrows swapped). -/
theorem bool2_of_condS {F : Set X} (hF : A.IsPseudoFilter F) (h : A.condS F) :
    ∀ x y : X, A.harp (A.squig x y) x ∈ F → x ∈ F := by
  intro x y hs
  have h1 : A.le (A.squig x y) (A.squig (A.harp (A.squig x y) x) x) :=
    A.le_squig_harp x (A.squig x y)
  have h2 : A.le x (A.squig (A.harp (A.squig x y) x) x) := A.le_squig_self x _
  have h3 : A.le (A.squig (A.squig (A.harp (A.squig x y) x) x) y) (A.squig x y) :=
    A.squig_antitone y h2
  have ht : A.squig (A.harp (A.squig x y) x) x ∈ F := h _ y (A.le_trans h3 h1)
  exact hF.2.2 _ x hs (Or.inr ht)

/-- Every implicative pseudo-filter is a Boolean filter, in every pseudo-BCK algebra. -/
theorem isBooleanFilter_of_isImplicativePseudoFilter {F : Set X}
    (hF : A.IsImplicativePseudoFilter F) : A.IsBooleanFilter F :=
  ⟨hF.1, A.bool1_of_condH hF.1 (A.condH_of_impl1 hF.1 hF.2.1),
    A.bool2_of_condS hF.1 (A.condS_of_impl2 hF.1 hF.2.2)⟩

/-- Every Boolean filter is an implicative pseudo-filter, in every pseudo-BCK algebra. -/
theorem isImplicativePseudoFilter_of_isBooleanFilter {F : Set X}
    (hF : A.IsBooleanFilter F) : A.IsImplicativePseudoFilter F :=
  ⟨hF.1, A.impl1_of_condH hF.1 (A.condH_of_bool1 hF.1 hF.2.1),
    A.impl2_of_condS hF.1 (A.condS_of_bool2 hF.1 hF.2.2)⟩

/-- General form of Theorem 4.6 (no boundedness, no (pP)): in every pseudo-BCK algebra the
implicative pseudo-filters are exactly the Boolean filters. -/
theorem isImplicativePseudoFilter_iff_isBooleanFilter (F : Set X) :
    A.IsImplicativePseudoFilter F ↔ A.IsBooleanFilter F :=
  ⟨A.isBooleanFilter_of_isImplicativePseudoFilter, A.isImplicativePseudoFilter_of_isBooleanFilter⟩

/-! ## Implicative BCK-algebras -/

/-- The set `{1}` is a pseudo-filter. (Membership in `{x | x = 1}` is unfolded by `show` and
type ascriptions, which hold by definition.) -/
theorem isPseudoFilter_one : A.IsPseudoFilter {x | x = A.one} := by
  refine ⟨⟨A.one, show A.one = A.one from rfl⟩, fun x y hx hxy => ?_, fun x y hx hxy => ?_⟩
  · have hx' : x = A.one := hx
    show y = A.one
    rw [hx'] at hxy
    exact A.eq_one_of_one_le hxy
  · have hx' : x = A.one := hx
    show y = A.one
    rw [hx'] at hxy
    rcases hxy with h | h
    · have h' : A.harp A.one y = A.one := h
      exact A.eq_one_of_one_le (A.le_iff_harp.2 h')
    · have h' : A.squig A.one y = A.one := h
      exact A.eq_one_of_one_le (A.le_iff_squig.2 h')

/-- If `t ⇀ y ≤ t` always forces `t = 1`, then `(x ⇀ y) ⇀ x = x`. -/
theorem harp_identity_of_condH (h : ∀ t y : X, A.le (A.harp t y) t → t = A.one) (x y : X) :
    A.harp (A.harp x y) x = x := by
  have h1 : A.le (A.harp x y) (A.squig (A.harp (A.harp x y) x) x) :=
    A.le_squig_harp x (A.harp x y)
  have h2 : A.le x (A.squig (A.harp (A.harp x y) x) x) := A.le_squig_self x _
  have h3 : A.le (A.harp (A.squig (A.harp (A.harp x y) x) x) y) (A.harp x y) :=
    A.harp_antitone y h2
  have ht : A.squig (A.harp (A.harp x y) x) x = A.one := h _ y (A.le_trans h3 h1)
  exact A.le_antisymm (A.le_iff_squig.2 ht) (A.le_harp_self x _)

/-- If `t ⇝ y ≤ t` always forces `t = 1`, then `(x ⇝ y) ⇝ x = x`. -/
theorem squig_identity_of_condS (h : ∀ t y : X, A.le (A.squig t y) t → t = A.one) (x y : X) :
    A.squig (A.squig x y) x = x := by
  have h1 : A.le (A.squig x y) (A.harp (A.squig (A.squig x y) x) x) :=
    A.le_harp_squig x (A.squig x y)
  have h2 : A.le x (A.harp (A.squig (A.squig x y) x) x) := A.le_harp_self x _
  have h3 : A.le (A.squig (A.harp (A.squig (A.squig x y) x) x) y) (A.squig x y) :=
    A.squig_antitone y h2
  have ht : A.harp (A.squig (A.squig x y) x) x = A.one := h _ y (A.le_trans h3 h1)
  exact A.le_antisymm (A.le_iff_harp.2 ht) (A.le_squig_self x _)

/-- If `t ⇀ y ≤ t` always forces `t = 1`, then `x ⇀ y ≤ x ⇝ y`: put `m = (x ⇀ y) ⇀ y` and
`t = x ⇀ m`; then `t ⇀ y ≤ m ≤ t`, so `t = 1`, that is `x ≤ (x ⇀ y) ⇀ y`. -/
theorem harp_le_squig_of_condH (h : ∀ t y : X, A.le (A.harp t y) t → t = A.one) (x y : X) :
    A.le (A.harp x y) (A.squig x y) := by
  have hym : A.le y (A.harp (A.harp x y) y) := A.le_harp_self y _
  have h1 : A.le (A.harp x y) (A.harp x (A.harp (A.harp x y) y)) := A.harp_mono x hym
  have h2 : A.le (A.harp (A.harp x (A.harp (A.harp x y) y)) y) (A.harp (A.harp x y) y) :=
    A.harp_antitone y h1
  have h3 : A.le (A.harp (A.harp x y) y) (A.harp x (A.harp (A.harp x y) y)) :=
    A.le_harp_self _ x
  have ht : A.harp x (A.harp (A.harp x y) y) = A.one := h _ y (A.le_trans h2 h3)
  exact A.le_squig_of_le_harp (A.le_iff_harp.2 ht)

/-- If `t ⇝ y ≤ t` always forces `t = 1`, then `x ⇝ y ≤ x ⇀ y` (arrows swapped). -/
theorem squig_le_harp_of_condS (h : ∀ t y : X, A.le (A.squig t y) t → t = A.one) (x y : X) :
    A.le (A.squig x y) (A.harp x y) := by
  have hym : A.le y (A.squig (A.squig x y) y) := A.le_squig_self y _
  have h1 : A.le (A.squig x y) (A.squig x (A.squig (A.squig x y) y)) := A.squig_mono x hym
  have h2 : A.le (A.squig (A.squig x (A.squig (A.squig x y) y)) y) (A.squig (A.squig x y) y) :=
    A.squig_antitone y h1
  have h3 : A.le (A.squig (A.squig x y) y) (A.squig x (A.squig (A.squig x y) y)) :=
    A.le_squig_self _ x
  have ht : A.squig x (A.squig (A.squig x y) y) = A.one := h _ y (A.le_trans h2 h3)
  exact A.le_harp_of_le_squig (A.le_iff_squig.2 ht)

/-- If the two arrows coincide, `(A, ⇀, 1)` satisfies Definition 2.2. -/
theorem isBCKAlgebra_of_eq (heq : ∀ x y : X, A.harp x y = A.squig x y) :
    IsBCKAlgebra A.harp A.one := by
  refine ⟨fun x y z => ?_, fun x y => ?_, A.harp_self, fun x y h1 h2 => ?_, fun x => ?_⟩
  · have h := A.ax1a_le x y z
    rw [← heq] at h
    exact A.le_iff_harp.1 h
  · have h := A.le_squig_harp x y
    rw [← heq] at h
    exact A.le_iff_harp.1 h
  · exact A.le_antisymm (A.le_iff_harp.2 h2) (A.le_iff_harp.2 h1)
  · exact A.le_iff_harp.1 (A.le_one x)

/-- If `t ⇀ y ≤ t` and `t ⇝ y ≤ t` each force `t = 1`, then `A` is an implicative
BCK-algebra. -/
theorem isImplicativeBCK_of_conds (hH : ∀ t y : X, A.le (A.harp t y) t → t = A.one)
    (hS : ∀ t y : X, A.le (A.squig t y) t → t = A.one) : A.IsImplicativeBCK := by
  have heq : ∀ x y : X, A.harp x y = A.squig x y := fun x y =>
    A.le_antisymm (A.harp_le_squig_of_condH hH x y) (A.squig_le_harp_of_condS hS x y)
  exact ⟨heq, A.isBCKAlgebra_of_eq heq, A.harp_identity_of_condH hH⟩

/-- General form of Theorem 4.10 (no (pP)): `A` is an implicative BCK-algebra if and only if
every pseudo-filter of `A` is a Boolean filter. -/
theorem isImplicativeBCK_iff_forall_isBooleanFilter :
    A.IsImplicativeBCK ↔ ∀ F : Set X, A.IsPseudoFilter F → A.IsBooleanFilter F := by
  constructor
  · rintro ⟨heq, -, hid⟩ F hF
    refine ⟨hF, fun x y hx => ?_, fun x y hx => ?_⟩
    · rw [← heq, hid] at hx
      exact hx
    · rw [← heq, hid] at hx
      exact hx
  · intro h
    have hB := h _ A.isPseudoFilter_one
    refine A.isImplicativeBCK_of_conds (fun t y hty => ?_) (fun t y hty => ?_)
    · have ht : t ∈ {x | x = A.one} := A.condH_of_bool1 hB.1 hB.2.1 t y hty
      exact ht
    · have ht : t ∈ {x | x = A.one} := A.condS_of_bool2 hB.1 hB.2.2 t y hty
      exact ht

/-- Problem 2 with "implicative pseudo-filter" in place of "Boolean filter" (no (pP)). -/
theorem isImplicativeBCK_iff_forall_isImplicativePseudoFilter :
    A.IsImplicativeBCK ↔ ∀ F : Set X, A.IsPseudoFilter F → A.IsImplicativePseudoFilter F := by
  rw [A.isImplicativeBCK_iff_forall_isBooleanFilter]
  exact ⟨fun h F hF => A.isImplicativePseudoFilter_of_isBooleanFilter (h F hF),
    fun h F hF => A.isBooleanFilter_of_isImplicativePseudoFilter (h F hF)⟩

/-- Theorem 2.14 (cited by the paper from Zhang-Gong): `A` is a 1-type implicative pseudo-BCK
algebra if and only if it is an implicative BCK-algebra. -/
theorem isOneTypeImplicative_iff : A.IsOneTypeImplicative ↔ A.IsImplicativeBCK := by
  constructor
  · intro h
    refine A.isImplicativeBCK_of_conds (fun t y hty => ?_) (fun t y hty => ?_)
    · exact (h t y).1.symm.trans (A.le_iff_harp.1 hty)
    · exact (h t y).2.symm.trans (A.le_iff_squig.1 hty)
  · rintro ⟨heq, -, hid⟩ x y
    refine ⟨hid x y, ?_⟩
    rw [← heq, ← heq]
    exact hid x y

/-- Theorem 2.16 (cited by the paper from Zhang-Gong): `A` is a 2-type implicative pseudo-BCK
algebra if and only if it is an implicative BCK-algebra. -/
theorem isTwoTypeImplicative_iff : A.IsTwoTypeImplicative ↔ A.IsImplicativeBCK := by
  constructor
  · intro h
    refine A.isImplicativeBCK_of_conds (fun t y hty => ?_) (fun t y hty => ?_)
    · exact (h t y).2.symm.trans (A.le_iff_squig.1 hty)
    · exact (h t y).1.symm.trans (A.le_iff_harp.1 hty)
  · rintro ⟨heq, -, hid⟩ x y
    refine ⟨?_, ?_⟩
    · rw [← heq]
      exact hid x y
    · rw [← heq]
      exact hid x y

end PseudoBCK

/-! ## The paper's answers, as published -/

open PseudoBCK

variable {X : Type*}

/-- **Theorem 4.6** (p. 2394), the paper's answer to Problem 1. In a bounded pseudo-BCK algebra,
every implicative pseudo-filter is a Boolean filter. In a pseudo-BCK algebra (pP), every Boolean
filter is an implicative pseudo-filter. (The proof does not use the hypotheses "bounded" and
"(pP)"; see `PseudoBCK.isImplicativePseudoFilter_iff_isBooleanFilter`.) -/
theorem theorem_4_6 :
    (∀ A : PseudoBCK X, A.IsBounded →
      ∀ F : Set X, A.IsImplicativePseudoFilter F → A.IsBooleanFilter F) ∧
    (∀ A : PseudoBCK X, A.HasPP →
      ∀ F : Set X, A.IsBooleanFilter F → A.IsImplicativePseudoFilter F) :=
  ⟨fun A _ _ hF => A.isBooleanFilter_of_isImplicativePseudoFilter hF,
    fun A _ _ hF => A.isImplicativePseudoFilter_of_isBooleanFilter hF⟩

/-- **Theorem 4.10** (p. 2394): a pseudo-BCK algebra (pP) is an implicative BCK-algebra if and
only if every pseudo-filter of it is a Boolean filter. (The proof does not use (pP); see
`PseudoBCK.isImplicativeBCK_iff_forall_isBooleanFilter`.) -/
theorem theorem_4_10 (A : PseudoBCK X) (_hpP : A.HasPP) :
    A.IsImplicativeBCK ↔ ∀ F : Set X, A.IsPseudoFilter F → A.IsBooleanFilter F :=
  A.isImplicativeBCK_iff_forall_isBooleanFilter

/-- **Corollary 4.11** (p. 2394): if a pseudo-BCK algebra (pP) is an implicative BCK-algebra, every
pseudo-filter of it is an implicative pseudo-filter. -/
theorem corollary_4_11 (A : PseudoBCK X) (_hpP : A.HasPP) (h : A.IsImplicativeBCK) :
    ∀ F : Set X, A.IsPseudoFilter F → A.IsImplicativePseudoFilter F :=
  A.isImplicativeBCK_iff_forall_isImplicativePseudoFilter.1 h

/-- **Theorem 4.12** (p. 2394), the paper's answer to Problem 2: a pseudo-BCK algebra (pP) is an
implicative BCK-algebra if and only if every pseudo-filter of it is a Boolean filter, and these
are then also implicative pseudo-filters. -/
theorem theorem_4_12 (A : PseudoBCK X) (_hpP : A.HasPP) :
    A.IsImplicativeBCK ↔
      ∀ F : Set X, A.IsPseudoFilter F → A.IsBooleanFilter F ∧ A.IsImplicativePseudoFilter F := by
  rw [A.isImplicativeBCK_iff_forall_isBooleanFilter]
  exact ⟨fun h F hF => ⟨h F hF, A.isImplicativePseudoFilter_of_isBooleanFilter (h F hF)⟩,
    fun h F hF => (h F hF).1⟩

/-- Problem 2 in all the readings used by the paper, for pseudo-BCK algebras (pP): "implicative
BCK-algebra" (Introduction), "1-type" or "2-type implicative pseudo-BCK algebra" (abstract,
via Theorems 2.14 and 2.16), against "every pseudo-filter is Boolean" and "every pseudo-filter is
implicative". -/
theorem problem_2_answer (A : PseudoBCK X) (_hpP : A.HasPP) :
    (A.IsImplicativeBCK ↔ ∀ F : Set X, A.IsPseudoFilter F → A.IsBooleanFilter F) ∧
    (A.IsImplicativeBCK ↔ ∀ F : Set X, A.IsPseudoFilter F → A.IsImplicativePseudoFilter F) ∧
    (A.IsOneTypeImplicative ↔ A.IsImplicativeBCK) ∧
    (A.IsTwoTypeImplicative ↔ A.IsImplicativeBCK) :=
  ⟨A.isImplicativeBCK_iff_forall_isBooleanFilter,
    A.isImplicativeBCK_iff_forall_isImplicativePseudoFilter,
    A.isOneTypeImplicative_iff, A.isTwoTypeImplicative_iff⟩

/-! ## A sanity model

A five-element pseudo-BCK algebra that is bounded and satisfies (pP), but whose two arrows
differ. It shows that the axioms as encoded above do not force `⇀ = ⇝`, and that the hypotheses
of the headline theorems can hold in such an algebra. The tables were found by a computer
search; Lean checks conditions (1)-(6), boundedness and (pP) by `decide`. -/

/-- `⇀` on `{0, 1, 2, 3, 4}`, with `4` playing the constant `1`: row `x`, column `y`, entry
`x ⇀ y`. The resulting order is `2 ≤ 3 ≤ 0, 1 ≤ 4`, with `0` and `1` incomparable. -/
def exHarp : Fin 5 → Fin 5 → Fin 5 :=
  ![![4, 1, 1, 1, 4],
    ![0, 4, 2, 0, 4],
    ![4, 4, 4, 4, 4],
    ![4, 4, 1, 4, 4],
    ![0, 1, 2, 3, 4]]

/-- `⇝` on `{0, 1, 2, 3, 4}`: row `x`, column `y`, entry `x ⇝ y`. -/
def exSquig : Fin 5 → Fin 5 → Fin 5 :=
  ![![4, 1, 2, 1, 4],
    ![0, 4, 0, 0, 4],
    ![4, 4, 4, 4, 4],
    ![4, 4, 0, 4, 4],
    ![0, 1, 2, 3, 4]]

/-- The order of the model, read off `⇀` as condition (6) requires: `a ≥ b` iff `b ⇀ a = 4`. -/
abbrev exGe (a b : Fin 5) : Prop := exHarp b a = 4

/-- The model satisfies axioms (1)-(6) of Definition 2.3. -/
def exAlg : PseudoBCK (Fin 5) where
  ge := exGe
  harp := exHarp
  squig := exSquig
  one := 4
  ax1a := by decide
  ax1b := by decide
  ax2a := by decide
  ax2b := by decide
  ax3 := by decide
  ax4 := by decide
  ax5 := by decide
  ax6 := by decide

instance : DecidableRel exAlg.le := fun a b => inferInstanceAs (Decidable (exHarp a b = 4))

/-- In the model, `0 ⇀ 2 = 1` but `0 ⇝ 2 = 2`. -/
theorem exAlg_harp_ne_squig : exAlg.harp 0 2 ≠ exAlg.squig 0 2 := by decide

/-- The model is bounded, with `2` as its least element. -/
theorem exAlg_isBounded : exAlg.IsBounded := by
  refine ExistsUnique.intro 2 (by decide) fun z hz => ?_
  have key : ∀ w : Fin 5,
      (∀ x : Fin 5, exAlg.harp w x = exAlg.one ∨ exAlg.squig w x = exAlg.one) → w = 2 := by
    decide
  exact key z hz

/-- The model satisfies (pP). -/
theorem exAlg_hasPP : exAlg.HasPP := by
  unfold PseudoBCK.HasPP
  decide

/-- So the model is a bounded pseudo-BCK algebra (pP) that is not a BCK-algebra. -/
theorem exAlg_not_isImplicativeBCK : ¬ exAlg.IsImplicativeBCK :=
  fun h => exAlg_harp_ne_squig (h.1 0 2)

end FORM20555

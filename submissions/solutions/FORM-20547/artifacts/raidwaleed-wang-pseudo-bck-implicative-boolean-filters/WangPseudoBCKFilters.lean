import Mathlib

/-!
# FORM-20547: implicative pseudo-filters and Boolean filters of pseudo BCK algebras coincide

This file formalizes the published answer of

Wang Wei, *Solution to Open Problems on Fuzzy Filters in Logical algebras and Secure Communication
Encoding Scheme on Filters*, Filomat 32:5 (2018), 1679-1686, doi:10.2298/FIL1805679W,

to an open problem that the paper (p. 1682) attributes to X. H. Zhang and H. J. Gong (2010). The
problem asks whether, in a pseudo BCK algebra or a bounded pseudo BCK algebra, the notions of
implicative pseudo-filter and Boolean filter are equivalent. The paper answers yes: Theorems 4.3 and
4.4 do it for fuzzy filters and Theorem 4.5 for filters. The results and the argument are the
paper's; the proofs below follow it.

Notation. The paper writes its two implications as `→` and `↪`, and in some places as `⇀` and `⇝`.
Here `→` is Lean's function arrow and `↪` is Mathlib's notation for embeddings. So this file writes
`x ⇀ y` for the paper's `x → y` and `x ⇝ y` for the paper's `x ↪ y`.

Main results (namespace `FORM20547`):
* `theorem_4_3`: every fuzzy implicative pseudo-filter is a fuzzy Boolean filter;
* `theorem_4_4`: every fuzzy Boolean filter is a fuzzy implicative pseudo-filter;
* `theorem_4_5`: in every pseudo BCK algebra, a subset is an implicative pseudo-filter if and only
  if it is a Boolean filter. `theorem_4_5_bounded` states the bounded case separately;
* `answer`: Theorems 4.3, 4.4 and 4.5 together.

The section at the end is not from the paper. It checks that the hypotheses can hold: fuzzy
implicative pseudo-filters exist, and a three-element example has filters of both kinds and a
pseudo-filter of neither kind.
-/

namespace FORM20547

universe u

/-- Definition 2.4 (p. 1680): a pseudo BCK algebra `(A, ≥, →, ↪, 1)`.

`≥` is a primitive binary relation. Mathlib's `LE` class supplies only its notation, and nothing
about it is assumed beyond the axioms below; for instance, transitivity is derived
(`PseudoBCK.le_trans_ax`). `arr` is the paper's `→` and `arr'` is its `↪`. The axioms follow the
paper's order and use its variable names. -/
class PseudoBCK (A : Type u) extends LE A, One A where
  /-- the paper's first implication `→` -/
  arr : A → A → A
  /-- the paper's second implication `↪` -/
  arr' : A → A → A
  /-- (1): `(z → x) ↪ (y → x) ≥ y → z` -/
  ax1 : ∀ x y z : A, arr' (arr z x) (arr y x) ≥ arr y z
  /-- (1): `(z ↪ x) → (y ↪ x) ≥ y ↪ z` -/
  ax2 : ∀ x y z : A, arr (arr' z x) (arr' y x) ≥ arr' y z
  /-- (1): `(y → x) ↪ x ≥ y` -/
  ax3 : ∀ x y : A, arr' (arr y x) x ≥ y
  /-- (1): `(y ↪ x) → x ≥ y` -/
  ax4 : ∀ x y : A, arr (arr' y x) x ≥ y
  /-- (2): `x ≥ x` -/
  ax5 : ∀ x : A, x ≥ x
  /-- (2): `1 ≥ x` -/
  ax6 : ∀ x : A, (1 : A) ≥ x
  /-- (2): `x ≥ y` and `y ≥ x` imply `x = y` -/
  ax7 : ∀ x y : A, x ≥ y → y ≥ x → x = y
  /-- (2): `x ≥ y` iff `y → x = 1` -/
  ax8 : ∀ x y : A, x ≥ y ↔ arr y x = 1
  /-- (2): `x ≥ y` iff `y ↪ x = 1` -/
  ax9 : ∀ x y : A, x ≥ y ↔ arr' y x = 1

/-- `x ⇀ y` is the paper's `x → y`. -/
scoped infixr:60 " ⇀ " => PseudoBCK.arr

/-- `x ⇝ y` is the paper's `x ↪ y`. -/
scoped infixr:60 " ⇝ " => PseudoBCK.arr'

/-- Boundedness (p. 1680): there is an element `0` such that `0 → x = 1` or `0 ↪ x = 1` for
every `x`. -/
def IsBounded (A : Type u) [PseudoBCK A] : Prop :=
  ∃ z : A, ∀ x : A, z ⇀ x = 1 ∨ z ⇝ x = 1

section Definitions

variable {A : Type u} [PseudoBCK A]

/-- Definition 3.1 (p. 1681): a pseudo-filter is a nonempty subset `F` of `A` with
(F1) `x ∈ F, y ∈ A, x ≤ y ⇒ y ∈ F` and
(F2) `x ∈ F, x → y ∈ F or x ↪ y ∈ F ⇒ y ∈ F`.
The word "nonempty" is not in Definition 3.1 (reading choice 2 in `SOLUTION.md`). -/
def IsPseudoFilter (F : Set A) : Prop :=
  F.Nonempty ∧
    (∀ x y : A, x ∈ F → x ≤ y → y ∈ F) ∧
    (∀ x y : A, x ∈ F → (x ⇀ y ∈ F ∨ x ⇝ y ∈ F) → y ∈ F)

/-- Definition 3.3 (1) (p. 1681): a Boolean filter is a pseudo-filter `F` such that, for all
`x, y`, `(x → y) ↪ x ∈ F` implies `x ∈ F`, and `(x ↪ y) → x ∈ F` implies `x ∈ F`. -/
def IsBooleanFilter (F : Set A) : Prop :=
  IsPseudoFilter F ∧ ∀ x y : A, ((x ⇀ y) ⇝ x ∈ F → x ∈ F) ∧ ((x ⇝ y) ⇀ x ∈ F → x ∈ F)

/-- Definition 3.3 (2) (p. 1681): an implicative pseudo-filter is a pseudo-filter `F` such that,
for all `x, y`, `(x → y) → x ∈ F` implies `x ∈ F`, and `(x ↪ y) ↪ x ∈ F` implies `x ∈ F`. -/
def IsImplicativeFilter (F : Set A) : Prop :=
  IsPseudoFilter F ∧ ∀ x y : A, ((x ⇀ y) ⇀ x ∈ F → x ∈ F) ∧ ((x ⇝ y) ⇝ x ∈ F → x ∈ F)

/-- A fuzzy subset of `A` is a map `A → [0, 1]`, encoded as a real function with values in
`[0, 1]`. -/
def IsFuzzySubset (f : A → ℝ) : Prop :=
  ∀ x : A, 0 ≤ f x ∧ f x ≤ 1

/-- The level subset `f_t = {x ∈ A | f x ≥ t}`. -/
def levelSet (f : A → ℝ) (t : ℝ) : Set A :=
  {x | f x ≥ t}

/-- Definition 3.5 (p. 1681): a fuzzy pseudo-filter is a fuzzy subset `f` of `A` such that, for
every `t ∈ [0, 1]`, the level subset `f_t` is either empty or a pseudo-filter. -/
def IsFuzzyPseudoFilter (f : A → ℝ) : Prop :=
  IsFuzzySubset f ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → levelSet f t = ∅ ∨ IsPseudoFilter (levelSet f t)

/-- Definition 3.7 (1) (p. 1681): a fuzzy implicative pseudo-filter is a fuzzy pseudo-filter `f`
with `f ((x → y) → x) = f x` and `f ((x ↪ y) ↪ x) = f x` for all `x, y`. -/
def IsFuzzyImplicative (f : A → ℝ) : Prop :=
  IsFuzzyPseudoFilter f ∧ ∀ x y : A, f ((x ⇀ y) ⇀ x) = f x ∧ f ((x ⇝ y) ⇝ x) = f x

/-- Definition 3.7 (2) (p. 1681): a fuzzy Boolean filter is a fuzzy pseudo-filter `f` with
`f ((x → y) ↪ x) = f ((x ↪ y) → x) = f x` for all `x, y`. -/
def IsFuzzyBoolean (f : A → ℝ) : Prop :=
  IsFuzzyPseudoFilter f ∧ ∀ x y : A, f ((x ⇀ y) ⇝ x) = f x ∧ f ((x ⇝ y) ⇀ x) = f x

end Definitions

/-! ### Basic facts, derived from the axioms of Definition 2.4

The paper cites these (Proposition 2.5, from Iorgulescu) or uses them without comment. -/

namespace PseudoBCK

variable {A : Type u} [PseudoBCK A]

/-- Axiom (2), read with `≤`: `a ≤ b` iff `a → b = 1`. -/
theorem le_iff_arr {a b : A} : a ≤ b ↔ a ⇀ b = 1 :=
  ax8 b a

/-- Axiom (2), read with `≤`: `a ≤ b` iff `a ↪ b = 1`. -/
theorem le_iff_arr' {a b : A} : a ≤ b ↔ a ⇝ b = 1 :=
  ax9 b a

/-- Axiom (2): `a ≤ 1`. -/
theorem le_one_ax (a : A) : a ≤ 1 :=
  ax6 a

/-- If `1 ≤ a` then `a = 1`. -/
theorem one_le_imp_eq {a : A} (h : 1 ≤ a) : a = 1 :=
  (ax7 1 a (ax6 a) h).symm

theorem arr_self (a : A) : a ⇀ a = 1 :=
  le_iff_arr.mp (ax5 a)

theorem arr'_self (a : A) : a ⇝ a = 1 :=
  le_iff_arr'.mp (ax5 a)

/-- Transitivity of `≤`. -/
theorem le_trans_ax {a b c : A} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  have h : (b ⇀ c) ⇝ (a ⇀ c) ≥ a ⇀ b := ax1 c a b
  rw [le_iff_arr.mp hab, le_iff_arr.mp hbc] at h
  exact le_iff_arr.mpr (one_le_imp_eq (le_iff_arr'.mpr (one_le_imp_eq h)))

/-- Proposition 2.5 (1), for `→`: `x ≤ u` implies `u → y ≤ x → y`. -/
theorem arr_anti {x u : A} (y : A) (h : x ≤ u) : u ⇀ y ≤ x ⇀ y := by
  have h1 : (u ⇀ y) ⇝ (x ⇀ y) ≥ x ⇀ u := ax1 y x u
  rw [le_iff_arr.mp h] at h1
  exact le_iff_arr'.mpr (one_le_imp_eq h1)

/-- Proposition 2.5 (1), for `↪`: `x ≤ u` implies `u ↪ y ≤ x ↪ y`. -/
theorem arr'_anti {x u : A} (y : A) (h : x ≤ u) : u ⇝ y ≤ x ⇝ y := by
  have h1 : (u ⇝ y) ⇀ (x ⇝ y) ≥ x ⇝ u := ax2 y x u
  rw [le_iff_arr'.mp h] at h1
  exact le_iff_arr.mpr (one_le_imp_eq h1)

/-- `x ≤ c → x`. -/
theorem le_arr (c x : A) : x ≤ c ⇀ x := by
  have h : (x ⇝ x) ⇀ x ≥ x := ax4 x x
  rw [arr'_self] at h
  exact le_trans_ax h (arr_anti x (le_one_ax c))

/-- `x ≤ c ↪ x`. -/
theorem le_arr' (c x : A) : x ≤ c ⇝ x := by
  have h : (x ⇀ x) ⇝ x ≥ x := ax3 x x
  rw [arr_self] at h
  exact le_trans_ax h (arr'_anti x (le_one_ax c))

/-- If `x ≤ u` and `x → y ≤ u`, then `u → y ≤ u`. -/
theorem arr_le_self {x y u : A} (hx : x ≤ u) (hxy : x ⇀ y ≤ u) : u ⇀ y ≤ u :=
  le_trans_ax (arr_anti y hx) hxy

/-- If `x ≤ u` and `x ↪ y ≤ u`, then `u ↪ y ≤ u`. -/
theorem arr'_le_self {x y u : A} (hx : x ≤ u) (hxy : x ⇝ y ≤ u) : u ⇝ y ≤ u :=
  le_trans_ax (arr'_anti y hx) hxy

/-! The four identities on which the proofs of Theorems 4.3 and 4.4 rest. -/

/-- Proof of Theorem 4.3, first half: for `u = ((x → y) ↪ x) → x`, `(u → y) → u = 1`. -/
theorem key_4_3_a (x y : A) :
    ((((x ⇀ y) ⇝ x) ⇀ x) ⇀ y) ⇀ (((x ⇀ y) ⇝ x) ⇀ x) = 1 :=
  le_iff_arr.mp (arr_le_self (le_arr ((x ⇀ y) ⇝ x) x) (ax4 x (x ⇀ y)))

/-- Proof of Theorem 4.3, second half: for `v = ((x ↪ y) → x) ↪ x`, `(v ↪ y) ↪ v = 1`. -/
theorem key_4_3_b (x y : A) :
    ((((x ⇝ y) ⇀ x) ⇝ x) ⇝ y) ⇝ (((x ⇝ y) ⇀ x) ⇝ x) = 1 :=
  le_iff_arr'.mp (arr'_le_self (le_arr' ((x ⇝ y) ⇀ x) x) (ax3 x (x ⇝ y)))

/-- Proof of Theorem 4.4, first half: for `u = ((x → y) → x) ↪ x`, `(u → y) ↪ u = 1`. -/
theorem key_4_4_a (x y : A) :
    ((((x ⇀ y) ⇀ x) ⇝ x) ⇀ y) ⇝ (((x ⇀ y) ⇀ x) ⇝ x) = 1 :=
  le_iff_arr'.mp (arr_le_self (le_arr' ((x ⇀ y) ⇀ x) x) (ax3 x (x ⇀ y)))

/-- Proof of Theorem 4.4, second half: for `v = ((x ↪ y) ↪ x) → x`, `(v ↪ y) → v = 1`. -/
theorem key_4_4_b (x y : A) :
    ((((x ⇝ y) ⇝ x) ⇀ x) ⇝ y) ⇀ (((x ⇝ y) ⇝ x) ⇀ x) = 1 :=
  le_iff_arr.mp (arr'_le_self (le_arr ((x ⇝ y) ⇝ x) x) (ax4 x (x ⇝ y)))

end PseudoBCK

open PseudoBCK

/-! ### Filters: Theorem 4.5 -/

section Filters

variable {A : Type u} [PseudoBCK A]

/-- Every pseudo-filter contains `1`. -/
theorem IsPseudoFilter.one_mem {F : Set A} (hF : IsPseudoFilter F) : (1 : A) ∈ F := by
  obtain ⟨⟨x, hx⟩, hF1, -⟩ := hF
  exact hF1 x 1 hx (le_one_ax x)

/-- Theorem 3.2 (p. 1681, cited in the paper from [29]): `F` is a pseudo-filter if and only if
(F3) `1 ∈ F` and (F4) `x ∈ F, x → y ∈ F or x ↪ y ∈ F ⇒ y ∈ F`. -/
theorem isPseudoFilter_iff (F : Set A) :
    IsPseudoFilter F ↔
      (1 : A) ∈ F ∧ ∀ x y : A, x ∈ F → (x ⇀ y ∈ F ∨ x ⇝ y ∈ F) → y ∈ F := by
  constructor
  · intro hF
    exact ⟨hF.one_mem, hF.2.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨1, h1⟩, fun x y hx hxy => h2 x y hx (Or.inl ?_), h2⟩
    rw [le_iff_arr.mp hxy]
    exact h1

/-- Every implicative pseudo-filter is a Boolean filter (Theorem 4.5, one direction; the argument
is that of the proof of Theorem 4.3). -/
theorem isBooleanFilter_of_isImplicativeFilter {F : Set A} (hF : IsImplicativeFilter F) :
    IsBooleanFilter F := by
  obtain ⟨hpf, himp⟩ := hF
  refine ⟨hpf, fun x y => ⟨fun ha => ?_, fun hb => ?_⟩⟩
  · -- `a = (x → y) ↪ x ∈ F`; `u = a → x` lies in `F` because `(u → y) → u = 1`
    have hu : ((x ⇀ y) ⇝ x) ⇀ x ∈ F := by
      apply (himp (((x ⇀ y) ⇝ x) ⇀ x) y).1
      rw [key_4_3_a x y]
      exact hpf.one_mem
    exact hpf.2.2 ((x ⇀ y) ⇝ x) x ha (Or.inl hu)
  · -- `b = (x ↪ y) → x ∈ F`; `v = b ↪ x` lies in `F` because `(v ↪ y) ↪ v = 1`
    have hv : ((x ⇝ y) ⇀ x) ⇝ x ∈ F := by
      apply (himp (((x ⇝ y) ⇀ x) ⇝ x) y).2
      rw [key_4_3_b x y]
      exact hpf.one_mem
    exact hpf.2.2 ((x ⇝ y) ⇀ x) x hb (Or.inr hv)

/-- Every Boolean filter is an implicative pseudo-filter (Theorem 4.5, other direction; the
argument is that of the proof of Theorem 4.4). -/
theorem isImplicativeFilter_of_isBooleanFilter {F : Set A} (hF : IsBooleanFilter F) :
    IsImplicativeFilter F := by
  obtain ⟨hpf, hbool⟩ := hF
  refine ⟨hpf, fun x y => ⟨fun ha => ?_, fun hb => ?_⟩⟩
  · -- `a = (x → y) → x ∈ F`; `u = a ↪ x` lies in `F` because `(u → y) ↪ u = 1`
    have hu : ((x ⇀ y) ⇀ x) ⇝ x ∈ F := by
      apply (hbool (((x ⇀ y) ⇀ x) ⇝ x) y).1
      rw [key_4_4_a x y]
      exact hpf.one_mem
    exact hpf.2.2 ((x ⇀ y) ⇀ x) x ha (Or.inr hu)
  · -- `b = (x ↪ y) ↪ x ∈ F`; `v = b → x` lies in `F` because `(v ↪ y) → v = 1`
    have hv : ((x ⇝ y) ⇝ x) ⇀ x ∈ F := by
      apply (hbool (((x ⇝ y) ⇝ x) ⇀ x) y).2
      rw [key_4_4_b x y]
      exact hpf.one_mem
    exact hpf.2.2 ((x ⇝ y) ⇝ x) x hb (Or.inl hv)

/-- The whole algebra is an implicative pseudo-filter. -/
theorem isImplicativeFilter_univ : IsImplicativeFilter (Set.univ : Set A) :=
  ⟨⟨⟨1, Set.mem_univ 1⟩, fun _ y _ _ => Set.mem_univ y, fun _ y _ _ => Set.mem_univ y⟩,
    fun x _ => ⟨fun _ => Set.mem_univ x, fun _ => Set.mem_univ x⟩⟩

end Filters

/-- The question of the open problem, for one pseudo BCK algebra `A`: is a subset of `A` an
implicative pseudo-filter exactly when it is a Boolean filter? -/
def ImplicativeIffBoolean (A : Type u) [PseudoBCK A] : Prop :=
  ∀ F : Set A, IsImplicativeFilter F ↔ IsBooleanFilter F

/-- **Theorem 4.5** (p. 1683): in a pseudo BCK algebra, the notion of implicative pseudo-filter
is equivalent to the notion of Boolean filter. -/
theorem theorem_4_5 (A : Type u) [PseudoBCK A] : ImplicativeIffBoolean A := fun _ =>
  ⟨isBooleanFilter_of_isImplicativeFilter, isImplicativeFilter_of_isBooleanFilter⟩

/-- **Theorem 4.5** (p. 1683) for bounded pseudo BCK algebras, the second case named in the open
problem. It is a special case of `theorem_4_5`. -/
theorem theorem_4_5_bounded (A : Type u) [PseudoBCK A] (_hA : IsBounded A) :
    ImplicativeIffBoolean A :=
  theorem_4_5 A

/-! ### Fuzzy filters: Theorems 4.3 and 4.4 -/

section Fuzzy

variable {A : Type u} [PseudoBCK A]

/-- A nonempty level subset of a fuzzy pseudo-filter is a pseudo-filter. -/
theorem IsFuzzyPseudoFilter.levelSet_isPseudoFilter {f : A → ℝ} (hf : IsFuzzyPseudoFilter f)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : A) (hx : x ∈ levelSet f t) :
    IsPseudoFilter (levelSet f t) :=
  (hf.2 t ht0 ht1).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x, hx⟩)

/-- In a fuzzy pseudo-filter, `f x ≤ f 1`. -/
theorem IsFuzzyPseudoFilter.le_one {f : A → ℝ} (hf : IsFuzzyPseudoFilter f) (x : A) :
    f x ≤ f 1 := by
  have hx : x ∈ levelSet f (f x) := le_refl (f x)
  exact (hf.levelSet_isPseudoFilter (hf.1 x).1 (hf.1 x).2 x hx).one_mem

/-- A fuzzy pseudo-filter is order-preserving. -/
theorem IsFuzzyPseudoFilter.mono {f : A → ℝ} (hf : IsFuzzyPseudoFilter f) {x y : A}
    (h : x ≤ y) : f x ≤ f y := by
  have hx : x ∈ levelSet f (f x) := le_refl (f x)
  exact (hf.levelSet_isPseudoFilter (hf.1 x).1 (hf.1 x).2 x hx).2.1 x y hx h

/-- In a fuzzy pseudo-filter, `f y ≥ min (f x) (f (x → y))`. -/
theorem IsFuzzyPseudoFilter.min_le_arr {f : A → ℝ} (hf : IsFuzzyPseudoFilter f) (x y : A) :
    min (f x) (f (x ⇀ y)) ≤ f y := by
  have ht0 : 0 ≤ min (f x) (f (x ⇀ y)) := le_min (hf.1 x).1 (hf.1 (x ⇀ y)).1
  have ht1 : min (f x) (f (x ⇀ y)) ≤ 1 := le_trans (min_le_left (f x) (f (x ⇀ y))) (hf.1 x).2
  have hx : x ∈ levelSet f (min (f x) (f (x ⇀ y))) := min_le_left (f x) (f (x ⇀ y))
  have hxy : x ⇀ y ∈ levelSet f (min (f x) (f (x ⇀ y))) := min_le_right (f x) (f (x ⇀ y))
  exact (hf.levelSet_isPseudoFilter ht0 ht1 x hx).2.2 x y hx (Or.inl hxy)

/-- In a fuzzy pseudo-filter, `f y ≥ min (f x) (f (x ↪ y))`. -/
theorem IsFuzzyPseudoFilter.min_le_arr' {f : A → ℝ} (hf : IsFuzzyPseudoFilter f) (x y : A) :
    min (f x) (f (x ⇝ y)) ≤ f y := by
  have ht0 : 0 ≤ min (f x) (f (x ⇝ y)) := le_min (hf.1 x).1 (hf.1 (x ⇝ y)).1
  have ht1 : min (f x) (f (x ⇝ y)) ≤ 1 := le_trans (min_le_left (f x) (f (x ⇝ y))) (hf.1 x).2
  have hx : x ∈ levelSet f (min (f x) (f (x ⇝ y))) := min_le_left (f x) (f (x ⇝ y))
  have hxy : x ⇝ y ∈ levelSet f (min (f x) (f (x ⇝ y))) := min_le_right (f x) (f (x ⇝ y))
  exact (hf.levelSet_isPseudoFilter ht0 ht1 x hx).2.2 x y hx (Or.inr hxy)

/-- **Theorem 4.3** (p. 1682): in a pseudo BCK algebra, every fuzzy implicative pseudo-filter is
a fuzzy Boolean filter. -/
theorem theorem_4_3 {f : A → ℝ} (hf : IsFuzzyImplicative f) : IsFuzzyBoolean f := by
  obtain ⟨hfp, himp⟩ := hf
  refine ⟨hfp, fun x y => ⟨?_, ?_⟩⟩
  · -- `a = (x → y) ↪ x` and `u = a → x`: `f u = f 1`, so `f x ≥ min (f a) (f u) = f a`
    have hu : f (((x ⇀ y) ⇝ x) ⇀ x) = f 1 := by
      have h := (himp (((x ⇀ y) ⇝ x) ⇀ x) y).1
      rw [key_4_3_a x y] at h
      exact h.symm
    have h1 := hfp.min_le_arr ((x ⇀ y) ⇝ x) x
    rw [hu, min_eq_left (hfp.le_one ((x ⇀ y) ⇝ x))] at h1
    exact le_antisymm h1 (hfp.mono (le_arr' (x ⇀ y) x))
  · -- `b = (x ↪ y) → x` and `v = b ↪ x`: `f v = f 1`, so `f x ≥ min (f b) (f v) = f b`
    have hv : f (((x ⇝ y) ⇀ x) ⇝ x) = f 1 := by
      have h := (himp (((x ⇝ y) ⇀ x) ⇝ x) y).2
      rw [key_4_3_b x y] at h
      exact h.symm
    have h1 := hfp.min_le_arr' ((x ⇝ y) ⇀ x) x
    rw [hv, min_eq_left (hfp.le_one ((x ⇝ y) ⇀ x))] at h1
    exact le_antisymm h1 (hfp.mono (le_arr (x ⇝ y) x))

/-- **Theorem 4.4** (p. 1682): in a pseudo BCK algebra, every fuzzy Boolean filter is a fuzzy
implicative pseudo-filter. -/
theorem theorem_4_4 {f : A → ℝ} (hf : IsFuzzyBoolean f) : IsFuzzyImplicative f := by
  obtain ⟨hfp, hbool⟩ := hf
  refine ⟨hfp, fun x y => ⟨?_, ?_⟩⟩
  · -- `a = (x → y) → x` and `u = a ↪ x`: `f u = f 1`, so `f x ≥ min (f a) (f u) = f a`
    have hu : f (((x ⇀ y) ⇀ x) ⇝ x) = f 1 := by
      have h := (hbool (((x ⇀ y) ⇀ x) ⇝ x) y).1
      rw [key_4_4_a x y] at h
      exact h.symm
    have h1 := hfp.min_le_arr' ((x ⇀ y) ⇀ x) x
    rw [hu, min_eq_left (hfp.le_one ((x ⇀ y) ⇀ x))] at h1
    exact le_antisymm h1 (hfp.mono (le_arr (x ⇀ y) x))
  · -- `b = (x ↪ y) ↪ x` and `v = b → x`: `f v = f 1`, so `f x ≥ min (f b) (f v) = f b`
    have hv : f (((x ⇝ y) ⇝ x) ⇀ x) = f 1 := by
      have h := (hbool (((x ⇝ y) ⇝ x) ⇀ x) y).2
      rw [key_4_4_b x y] at h
      exact h.symm
    have h1 := hfp.min_le_arr ((x ⇝ y) ⇝ x) x
    rw [hv, min_eq_left (hfp.le_one ((x ⇝ y) ⇝ x))] at h1
    exact le_antisymm h1 (hfp.mono (le_arr' (x ⇝ y) x))

end Fuzzy

/-- **The paper's answer** (Theorems 4.3, 4.4 and 4.5). In every pseudo BCK algebra, bounded or
not:
* a fuzzy subset is a fuzzy implicative pseudo-filter iff it is a fuzzy Boolean filter;
* a subset is an implicative pseudo-filter iff it is a Boolean filter. -/
theorem answer (A : Type u) [PseudoBCK A] :
    (∀ f : A → ℝ, IsFuzzyImplicative f ↔ IsFuzzyBoolean f) ∧ ImplicativeIffBoolean A :=
  ⟨fun _ => ⟨theorem_4_3, theorem_4_4⟩, theorem_4_5 A⟩

/-! ### Sanity check (not from the paper)

The theorems above are not vacuous. In every pseudo BCK algebra the constant fuzzy subset `1` is a
fuzzy implicative pseudo-filter. The three-element Łukasiewicz chain `0 < 1/2 < 1`, with both
implications equal to `x → y = min (1, 1 - x + y)`, is a bounded pseudo BCK algebra. In it the
pseudo-filter `{1}` is neither implicative nor Boolean, while the whole algebra is both. -/

/-- The constant fuzzy subset `1` is a fuzzy implicative pseudo-filter: each of its level subsets
`f_t`, `t ∈ [0, 1]`, is the whole algebra. -/
theorem isFuzzyImplicative_const_one {A : Type u} [PseudoBCK A] :
    IsFuzzyImplicative (fun _ : A => (1 : ℝ)) :=
  ⟨⟨fun _ => ⟨zero_le_one, le_refl 1⟩,
      fun _ _ ht1 => Or.inr ⟨⟨1, ht1⟩, fun _ _ _ _ => ht1, fun _ _ _ _ => ht1⟩⟩,
    fun _ _ => ⟨rfl, rfl⟩⟩

/-- The elements `0`, `1/2`, `1` of the three-element Łukasiewicz chain. -/
inductive L3
  | zero
  | half
  | one
  deriving DecidableEq

namespace L3

/-- Łukasiewicz implication `x → y = min (1, 1 - x + y)` on `{0, 1/2, 1}`. -/
def imp : L3 → L3 → L3
  | zero, _ => one
  | half, zero => half
  | half, _ => one
  | one, y => y

theorem imp_ax1 : ∀ x y z : L3, imp (imp y z) (imp (imp z x) (imp y x)) = one := by
  intro x y z
  cases x <;> cases y <;> cases z <;> rfl

theorem imp_ax3 : ∀ x y : L3, imp y (imp (imp y x) x) = one := by
  intro x y
  cases x <;> cases y <;> rfl

theorem imp_self' : ∀ x : L3, imp x x = one := by
  intro x
  cases x <;> rfl

theorem imp_one' : ∀ x : L3, imp x one = one := by
  intro x
  cases x <;> rfl

theorem imp_antisymm : ∀ x y : L3, imp y x = one → imp x y = one → x = y := by
  intro x y
  cases x <;> cases y <;> decide

/-- `L3` with `x ≤ y` iff `x → y = 1`, and both implications equal to `imp`. -/
instance : PseudoBCK L3 where
  le x y := imp x y = L3.one
  one := L3.one
  arr := imp
  arr' := imp
  ax1 := imp_ax1
  ax2 := imp_ax1
  ax3 := imp_ax3
  ax4 := imp_ax3
  ax5 := imp_self'
  ax6 := imp_one'
  ax7 := imp_antisymm
  ax8 := fun _ _ => Iff.rfl
  ax9 := fun _ _ => Iff.rfl

theorem isBounded : IsBounded L3 :=
  ⟨L3.zero, fun x => by cases x <;> exact Or.inl rfl⟩

theorem isPseudoFilter_singleton_one : IsPseudoFilter ({1} : Set L3) := by
  refine ⟨⟨1, Set.mem_singleton 1⟩, fun x y hx hxy => ?_, fun x y hx hxy => ?_⟩
  · rw [Set.mem_singleton_iff] at hx ⊢
    subst hx
    exact hxy
  · rw [Set.mem_singleton_iff] at hx ⊢
    subst hx
    rcases hxy with h | h <;> exact h

theorem not_isImplicativeFilter_singleton_one : ¬ IsImplicativeFilter ({1} : Set L3) := by
  rintro ⟨-, h⟩
  have h1 : (L3.half ⇀ L3.zero) ⇀ L3.half ∈ ({1} : Set L3) := Set.mem_singleton_iff.mpr rfl
  have h2 := (h L3.half L3.zero).1 h1
  rw [Set.mem_singleton_iff] at h2
  exact absurd h2 (by decide)

theorem not_isBooleanFilter_singleton_one : ¬ IsBooleanFilter ({1} : Set L3) := by
  rintro ⟨-, h⟩
  have h1 : (L3.half ⇀ L3.zero) ⇝ L3.half ∈ ({1} : Set L3) := Set.mem_singleton_iff.mpr rfl
  have h2 := (h L3.half L3.zero).1 h1
  rw [Set.mem_singleton_iff] at h2
  exact absurd h2 (by decide)

/-- `L3` is a bounded pseudo BCK algebra in which `{1}` is a pseudo-filter that is neither
implicative nor Boolean, while the whole algebra is both. Each part is checked directly, without
using `theorem_4_5`. -/
theorem sanity :
    IsBounded L3 ∧ IsPseudoFilter ({1} : Set L3) ∧ ¬ IsImplicativeFilter ({1} : Set L3) ∧
      ¬ IsBooleanFilter ({1} : Set L3) ∧ IsImplicativeFilter (Set.univ : Set L3) ∧
      IsBooleanFilter (Set.univ : Set L3) :=
  ⟨isBounded, isPseudoFilter_singleton_one, not_isImplicativeFilter_singleton_one,
    not_isBooleanFilter_singleton_one, isImplicativeFilter_univ,
    ⟨isImplicativeFilter_univ.1, fun x _ => ⟨fun _ => Set.mem_univ x, fun _ => Set.mem_univ x⟩⟩⟩

end L3

end FORM20547

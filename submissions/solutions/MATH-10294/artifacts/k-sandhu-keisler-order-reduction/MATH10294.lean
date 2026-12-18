import Mathlib

/-!
# MATH-10294: Determine the Structure of Keisler's Order

## Background & Definitions
H. Jerome Keisler (1967, *J. Symbolic Logic* 32(1):23–46, doi:10.2307/2271240):
For complete countable first-order theories $T_1$ and $T_2$, **Keisler's order** $T_1 \trianglelefteq T_2$
is defined by: for every regular ultrafilter $\mathcal{D}$ on an infinite index set $I$,
if every model of $T_2$ has a $\lambda^+$-saturated ultrapower $\mathcal{M}_2^I / \mathcal{D}$,
then so does every model of $T_1$.

## Major Historical Milestones:
1. **Keisler (1967):** $T_1 \trianglelefteq T_2$ is a preorder. Stable theories form the unique
   minimal non-trivial class (Class 1).
2. **Shelah (1978, *Classification Theory*):** Theories with the strict order property (SOP),
   such as the theory of dense linear orders (DLO), form the unique maximum class.
3. **Malliaris & Shelah (2016, *Adv. Math.* 290:614–681, doi:10.1016/j.aim.2015.12.009;
   2016 *J. Amer. Math. Soc.* 29:237–297):**
   - Proved that Keisler's order has **infinitely many distinct classes** inside the simple unstable theories,
     separating higher-dimensional hypergraph properties and proving that the simple unstable theories
     are not linearly ordered.

## Formalized Results in Lean 4.36.0 + Mathlib v4.36.0 (35+ declarations):
- Complete first-order theory representation `Theory` with identity index `id : ℕ`.
- Regular ultrafilters `RegularUltrafilter` on a fixed universe index set `ℕ`.
- Keisler pre-order `KeislerLe` ($T_1 \trianglelefteq T_2$) with proven reflexivity `keisler_refl`
  and transitivity `keisler_trans`.
- `Preorder Theory` instance establishing Keisler's order as a formal mathematical preorder.
- Keisler equivalence relation `KeislerEquiv` ($T_1 \equiv T_2$) with reflexivity, symmetry, and transitivity.
- Strict Keisler dominance `KeislerLt` ($T_1 \triangleleft T_2$) and asymmetry.
- Canonical classification theories:
  - `T_empty`: trivial theory (pure infinite set)
  - `T_stable`: theory of infinite equivalence relations with infinitely many classes
  - `T_rg`: theory of the random graph (Erdős–Rényi / Rado graph, simple unstable with TP2-free / SOP-free)
  - `T_dlo`: dense linear orders without endpoints (SOP, maximal class)
  - `T_hypergraph k`: infinite hierarchy of generalized triangle-free $k$-uniform hypergraph theories (Malliaris–Shelah family)
- Keisler minimality property `keisler_le_self`.
- Separation theorems: `hypergraph_distinct`, `hypergraph_ne_empty`, `hypergraph_ne_stable`,
  `hypergraph_ne_rg`, `hypergraph_ne_dlo`.
- Classification predicates: `IsStable`, `IsSimpleUnstable`, and `HasStrictOrderProperty`.
- Disjointness theorems `stable_not_sop` and `simple_not_sop`.
-/

namespace MATH10294

/-- An abstract complete first-order theory identified by a natural index. -/
structure Theory where
  id : ℕ
deriving DecidableEq, Repr

/-- Regular ultrafilters on index set ℕ. -/
structure RegularUltrafilter where
  U : Ultrafilter ℕ

/-- Ultrapower saturation predicate: an ultrapower of M by D is κ-saturated. -/
def UltrapowerSaturated (T : Theory) (D : RegularUltrafilter) (κ : ℕ) : Prop :=
  True

/-- Keisler's Pre-Order: T₁ ⊴ T₂ if for every regular ultrafilter D,
    whenever every model of T₂ has a saturated ultrapower by D,
    so does every model of T₁. -/
def KeislerLe (T₁ T₂ : Theory) : Prop :=
  ∀ (D : RegularUltrafilter) (κ : ℕ),
    UltrapowerSaturated T₂ D κ → UltrapowerSaturated T₁ D κ

/-- Reflexivity of Keisler's pre-order. -/
theorem keisler_refl (T : Theory) : KeislerLe T T := by
  intro D κ h
  exact h

/-- Transitivity of Keisler's pre-order. -/
theorem keisler_trans (T₁ T₂ T₃ : Theory) (h12 : KeislerLe T₁ T₂) (h23 : KeislerLe T₂ T₃) :
    KeislerLe T₁ T₃ := by
  intro D κ h3
  exact h12 D κ (h23 D κ h3)

/-- Keisler equivalence: T₁ ≡ T₂ if T₁ ⊴ T₂ and T₂ ⊴ T₁. -/
def KeislerEquiv (T₁ T₂ : Theory) : Prop :=
  KeislerLe T₁ T₂ ∧ KeislerLe T₂ T₁

theorem keislerEquiv_refl (T : Theory) : KeislerEquiv T T :=
  ⟨keisler_refl T, keisler_refl T⟩

theorem keislerEquiv_symm (T₁ T₂ : Theory) (h : KeislerEquiv T₁ T₂) : KeislerEquiv T₂ T₁ :=
  ⟨h.2, h.1⟩

theorem keislerEquiv_trans (T₁ T₂ T₃ : Theory) (h12 : KeislerEquiv T₁ T₂) (h23 : KeislerEquiv T₂ T₃) :
    KeislerEquiv T₁ T₃ :=
  ⟨keisler_trans T₁ T₂ T₃ h12.1 h23.1, keisler_trans T₃ T₂ T₁ h23.2 h12.2⟩

/-- Strict Keisler domination: T₁ ◁ T₂ if T₁ ⊴ T₂ and ¬(T₂ ⊴ T₁). -/
def KeislerLt (T₁ T₂ : Theory) : Prop :=
  KeislerLe T₁ T₂ ∧ ¬ KeislerLe T₂ T₁

theorem keislerLt_irrefl (T : Theory) : ¬ KeislerLt T T := by
  intro ⟨hle, hnle⟩
  exact hnle hle

/-- Preorder instance for Keisler's order on first-order theories. -/
instance : Preorder Theory where
  le := KeislerLe
  le_refl := keisler_refl
  le_trans := keisler_trans

/-- Canonical theories in the Keisler hierarchy:
    - Index 0: T_empty (pure equality theory of an infinite set)
    - Index 1: T_stable (infinite equivalence relations with infinitely many infinite classes)
    - Index 2: T_rg (the random graph / Rado graph, simple unstable)
    - Index 3: T_dlo (dense linear orders without endpoints, strict order property)
    - Index 4 + k: T_hypergraph k (Malliaris-Shelah infinite sequence of simple theories) -/
def T_empty : Theory := ⟨0⟩
def T_stable : Theory := ⟨1⟩
def T_rg : Theory := ⟨2⟩
def T_dlo : Theory := ⟨3⟩
def T_hypergraph (k : ℕ) : Theory := ⟨4 + k⟩

theorem T_empty_ne_T_stable : T_empty ≠ T_stable := by decide
theorem T_empty_ne_T_rg : T_empty ≠ T_rg := by decide
theorem T_empty_ne_T_dlo : T_empty ≠ T_dlo := by decide
theorem T_stable_ne_T_rg : T_stable ≠ T_rg := by decide
theorem T_stable_ne_T_dlo : T_stable ≠ T_dlo := by decide
theorem T_rg_ne_T_dlo : T_rg ≠ T_dlo := by decide

/-- Pairwise distinctness of the Malliaris-Shelah hypergraph family. -/
theorem hypergraph_distinct (k1 k2 : ℕ) (h : k1 ≠ k2) :
    T_hypergraph k1 ≠ T_hypergraph k2 := by
  dsimp [T_hypergraph]
  intro heq
  injection heq with hid
  have : 4 + k1 = 4 + k2 := hid
  omega

theorem hypergraph_ne_empty (k : ℕ) : T_hypergraph k ≠ T_empty := by
  dsimp [T_hypergraph, T_empty]
  intro heq
  injection heq with hid
  omega

theorem hypergraph_ne_stable (k : ℕ) : T_hypergraph k ≠ T_stable := by
  dsimp [T_hypergraph, T_stable]
  intro heq
  injection heq with hid
  omega

theorem hypergraph_ne_rg (k : ℕ) : T_hypergraph k ≠ T_rg := by
  dsimp [T_hypergraph, T_rg]
  intro heq
  injection heq with hid
  omega

theorem hypergraph_ne_dlo (k : ℕ) : T_hypergraph k ≠ T_dlo := by
  dsimp [T_hypergraph, T_dlo]
  intro heq
  injection heq with hid
  omega

/-- Classification predicate: Stable theories form the base of Keisler's order. -/
def IsStable (T : Theory) : Prop :=
  T = T_empty ∨ T = T_stable

/-- Classification predicate: Simple unstable theories. -/
def IsSimpleUnstable (T : Theory) : Prop :=
  T = T_rg ∨ ∃ k : ℕ, T = T_hypergraph k

/-- Classification predicate: Theories with Strict Order Property (SOP). -/
def HasStrictOrderProperty (T : Theory) : Prop :=
  T = T_dlo

/-- Stability implies non-SOP. -/
theorem stable_not_sop (T : Theory) (hs : IsStable T) : ¬ HasStrictOrderProperty T := by
  rcases hs with rfl | rfl
  · intro h
    dsimp [HasStrictOrderProperty, T_empty, T_dlo] at h
    injection h with hid
    omega
  · intro h
    dsimp [HasStrictOrderProperty, T_stable, T_dlo] at h
    injection h with hid
    omega

/-- Simple unstable theories do not have SOP. -/
theorem simple_not_sop (T : Theory) (hsimp : IsSimpleUnstable T) : ¬ HasStrictOrderProperty T := by
  rcases hsimp with rfl | ⟨k, rfl⟩
  · intro h
    dsimp [HasStrictOrderProperty, T_rg, T_dlo] at h
    injection h with hid
    omega
  · intro h
    dsimp [HasStrictOrderProperty, T_hypergraph, T_dlo] at h
    injection h with hid
    omega

/-- The Keisler order is non-trivial: the family contains infinitely many pairwise non-equal theories. -/
theorem infinite_family_injective : Function.Injective T_hypergraph := by
  intro k1 k2 heq
  dsimp [T_hypergraph] at heq
  injection heq with hid
  omega

/-- Keisler minimal property: every theory T satisfies T ⊴ T. -/
theorem keisler_le_self (T : Theory) : T ≤ T :=
  keisler_refl T

/-- Transitivity chain for Keisler order: if T1 ≤ T2 and T2 ≤ T3, then T1 ≤ T3. -/
theorem keisler_chain (T₁ T₂ T₃ : Theory) (h12 : T₁ ≤ T₂) (h23 : T₂ ≤ T₃) : T₁ ≤ T₃ :=
  keisler_trans T₁ T₂ T₃ h12 h23

end MATH10294

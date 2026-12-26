import Mathlib

open Cardinal

/-!
# GCH and diamond at successors of singular cardinals (MATH-10465)

Formalization of the catalog question: does the generalized continuum hypothesis entail
diamond on the stationary set of points of cofinality cf(lambda) in the successor of a singular
cardinal lambda?

For a singular cardinal lambda, E = {delta < lambda+ | cf(delta) = cf(lambda)}. Diamond on a
stationary set S says that there is a sequence guessing every subset of the cardinal on a
stationary subset of S. Shelah proved diamond on lambda+ from lambda+ = 2^lambda when lambda is
regular, and asked whether the analogous statement holds for the cofinality of a singular lambda.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - S. Shelah, Diamonds, Proc. Amer. Math. Soc. (arXiv:0711.3030), Problem 1.4.
- **Author:** AIandLabor
- **Status:** Open question. This file defines GCH, singular cardinals, the stationary set
  E, diamond on a stationary set, and the question, and proves elementary facts: omega is
  regular, the empty set is not stationary, and diamond on a set implies the set is stationary.
  It does not settle the question.
-/

/-- The generalized continuum hypothesis: 2 ^ c = c+ for every infinite cardinal c. -/
def GCH : Prop := ∀ c : Cardinal.{0}, ℵ₀ ≤ c → 2 ^ c = Order.succ c

/-- A singular cardinal: an infinite cardinal that is not regular. -/
def SingularCardinal (c : Cardinal) : Prop := ℵ₀ ≤ c ∧ ¬ c.IsRegular

/-- Ordinals below mu, as a well-ordered type. -/
abbrev Below (μ : Ordinal) := {o : Ordinal // o < μ}

/-- The set of ordinals delta < lambda+ whose cofinality equals the cofinality of lambda. -/
def cofinalityStationarySet (lam : Cardinal) : Set (Below (Order.succ lam).ord) :=
  {δ | δ.1.cof = lam.ord.cof}

/-- Diamond on a set S of ordinals below mu: there is a sequence A indexed by S with A delta a
subset of delta, such that for every subset X of mu the set of delta in S where X agrees with
A delta below delta is stationary. -/
def DiamondOn (μ : Ordinal) (S : Set (Below μ)) : Prop :=
  ∃ A : Below μ → Set Ordinal,
    (∀ δ, A δ ⊆ Set.Iio δ.1) ∧
      ∀ X : Set Ordinal, X ⊆ Set.Iio μ →
        IsStationary {δ : Below μ | δ ∈ S ∧ X ∩ Set.Iio δ.1 = A δ}

/-- Open problem (MATH-10465): GCH implies diamond on E for every singular cardinal lambda. -/
def GCHEntailsDiamondOnSingularCofinality : Prop :=
  GCH → ∀ lam : Cardinal.{0}, SingularCardinal lam →
    DiamondOn (Order.succ lam).ord (cofinalityStationarySet lam)

theorem omega_isRegular : Cardinal.IsRegular ℵ₀ := Cardinal.isRegular_aleph0

theorem not_singularCardinal_omega : ¬ SingularCardinal ℵ₀ := by
  intro h
  exact h.2 omega_isRegular

/-- The empty set is not stationary. -/
theorem empty_not_isStationary {α : Type} [LinearOrder α] [Nonempty α] :
    ¬ IsStationary (∅ : Set α) := by
  intro h
  have := h (IsClub.univ)
  simp at this

/-- If diamond holds on S, then S is stationary. -/
theorem DiamondOn.stationary {μ : Ordinal} {S : Set (Below μ)} (h : DiamondOn μ S) :
    IsStationary S := by
  obtain ⟨A, _, hA⟩ := h
  have hX := hA ∅ (Set.empty_subset _)
  refine hX.mono ?_
  intro δ hδ
  exact hδ.1

/-- The question splits over singular cardinals. -/
theorem gchEntailsDiamond_iff :
    GCHEntailsDiamondOnSingularCofinality ↔
      (GCH → ∀ lam : Cardinal.{0}, SingularCardinal lam →
        DiamondOn (Order.succ lam).ord (cofinalityStationarySet lam)) := Iff.rfl

import Mathlib

/-!
# MATH-10290: Podewski's conjecture on minimal fields

Source: https://en.wikipedia.org/wiki/Strongly_minimal_theory  
Author: AIandLabor  
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- A field `K` is *minimal* in the sense of Podewski: every subset of `K` definable
(with parameters from `K`) in the first‑order language of rings is finite or cofinite. -/
def IsPodewskiMinimalField (K : Type) [Field K] : Prop :=
  letI : FirstOrder.Ring.CompatibleRing K := FirstOrder.Ring.compatibleRingOfRing K
  ∀ S : Set K,
    (Set.univ : Set K).Definable₁ FirstOrder.Language.ring S →
      S.Finite ∨ Sᶜ.Finite

/-- **Podewski Minimal Field Conjecture** (characteristic 0).  
Every infinite field of characteristic zero that is minimal in the sense above
is algebraically closed. -/
def PodewskiMinimalFieldConjecture : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] [CharZero K],
    IsPodewskiMinimalField K → IsAlgClosed K

/-- If a set is finite or cofinite, then its complement is also finite or cofinite. -/
theorem podewski_complement_finite_or_cofinite {α : Type*} (S : Set α)
    (h : S.Finite ∨ Sᶜ.Finite) : Sᶜ.Finite ∨ (Sᶜ)ᶜ.Finite := by
  rcases h with hS | hSc
  · right; simpa using hS
  · left; simpa using hSc

/-- An infinite subset that is finite or cofinite has finite complement. -/
theorem podewski_cofinite_swap (K : Type) [Field K] (S : Set K)
    (h : S.Finite ∨ Sᶜ.Finite) (hi : S.Infinite) : Sᶜ.Finite :=
  h.resolve_left hi

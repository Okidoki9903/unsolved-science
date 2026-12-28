import Mathlib

/-!
# Chern's conjecture for affine manifolds (MATH-10149)

An affine manifold is a manifold with an atlas whose transition maps are locally
restrictions of invertible affine transformations of `ℝⁿ`. Chern's conjecture (1955)
states that the Euler characteristic of a closed (compact, Hausdorff, second-countable)
affine manifold of positive dimension `n ≥ 1` is zero.

The Euler characteristic is defined here as the alternating sum of the Betti numbers
`dim_ℚ Hᵢ(M; ℚ)` of singular homology with rational coefficients.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Differential_geometry>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and does not settle it.
-/

open CategoryTheory AlgebraicTopology

/-- The `i`-th Betti number of `M`: the dimension over `ℚ` of the `i`-th singular
homology group of `M` with rational coefficients. -/
noncomputable def betti (M : Type) [TopologicalSpace M] (i : ℕ) : ℕ :=
  Module.finrank ℚ
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of M))

/-- The Euler characteristic `∑ i, (-1)^i bᵢ(M)`. -/
noncomputable def eulerChar (M : Type) [TopologicalSpace M] : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (betti M i : ℤ)

/-- A map `f` is affine on `s` if on `s` it agrees with `x ↦ L x + b` for an
invertible linear map `L` and a translation vector `b`. -/
def IsAffineOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)), ∀ x ∈ s, f x = L x + b

/-- A map `f` is locally affine on `s` if every point of `s` has an open neighbourhood
in `s` on which `f` is affine. This handles disconnected chart overlaps such as those
on the flat circle `ℝ / ℤ`. -/
def IsLocallyAffineOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ s, ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x ∈ U ∧ U ⊆ s ∧ IsAffineOn f U

/-- `M` is an `n`-dimensional affine manifold if it is a charted space modelled on
`ℝⁿ` whose chart transitions are locally affine on their domains. -/
def IsAffineManifold (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ e' ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
    IsLocallyAffineOn (n := n) (⇑(e.symm.trans e')) (e.symm.trans e').source

/-- Chern's conjecture: for every `n ≥ 1` and every compact Hausdorff second-countable
`n`-dimensional affine manifold `M`, the Euler characteristic of `M` is zero. -/
def ChernAffineConjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M], IsAffineManifold n M → eulerChar M = 0

/-- Translations are affine on every set. -/
theorem translation_isAffineOn {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (s : Set (EuclideanSpace ℝ (Fin n))) : IsAffineOn (fun x => x + b) s :=
  ⟨LinearEquiv.refl ℝ _, b, fun _ _ => rfl⟩

/-- The identity is affine on every set. -/
theorem id_isAffineOn {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) :
    IsAffineOn (fun x : EuclideanSpace ℝ (Fin n) => x) s :=
  ⟨LinearEquiv.refl ℝ _, 0, fun _ _ => by simp⟩

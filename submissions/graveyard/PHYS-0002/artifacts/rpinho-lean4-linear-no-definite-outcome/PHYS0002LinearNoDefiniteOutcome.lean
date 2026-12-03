/-
# PHYS-0002: linear dynamics never selects a definite outcome (with any environment)

Setting: any complex inner product space `V` (system ⊗ apparatus ⊗ environment, of any dimension,
so decoherence and Everettian branching are included), any LINEAR map `U : V → V` (unitary or not),
pre-measurement states `φ i` (system state `i` ⊗ ready apparatus ⊗ initial environment) and
outcome subspaces `K i` ("the pointer reads i"), mutually orthogonal. `U` is a faithful measurement:
`U (φ i) ∈ K i` and `U (φ i) ≠ 0`.

Proved (no `sorry`, standard axioms only):
- `amplitude_in_branch`: `⟪U φ i, U ψ⟫ = c i ‖U φ i‖²` for `ψ = ∑ c i • φ i`.
- `no_definite_outcome`: if `U ψ ∈ K j` then `c i = 0` for every `i ≠ j`. So a superposition with
  two nonzero amplitudes ends in NO outcome subspace: linear evolution alone cannot produce a single
  definite outcome, whatever the environment.
- `dist_to_outcome`: two outcomes, `ψ = c₀ φ₀ + c₁ φ₁`: every `k ∈ K₀` has
  `‖U ψ - k‖² = ‖c₀ U φ₀ - k‖² + |c₁|² ‖U φ₁‖² ≥ |c₁|² ‖U φ₁‖²`, so the post-measurement state stays at
  distance at least `|c₁|` (for a norm-preserving record) from "the pointer reads 0".
- `born_weight`: with norm-preserving records (`‖U φ i‖ = 1`), the squared distance to `K₀` attained at
  `k = c₀ U φ₀` is exactly `|c₁|²`, and the overlap of `U ψ` with the record `U φ₀` is `c₀`: the Born
  weights appear as branch norms, but nothing in the linear dynamics picks a branch.

This is the linear horn of the measurement-problem trilemma (Maudlin 1995): definite outcomes need
non-linear or stochastic dynamics (constrained by the merged dead end
ihatesas-deterministic-nonlinear-collapse-signals) or extra structure beyond the state vector.
Credits: von Neumann (1932); Wigner (1963, doi:10.1119/1.1969254);
Maudlin, "Three measurement problems", Topoi 14 (1995), doi:10.1007/BF00763473;
Physics in Lean / lean-quantum-mechanics by Richardson Dackam (MIT). Lean 4.36.0, Mathlib v4.36.0.
-/

import Mathlib

namespace LinearNoOutcome

open scoped InnerProductSpace
open Finset

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type*} [Fintype ι]

/-- The overlap of the final state with the record of outcome `i` is `c i ‖U φ i‖²`. -/
theorem amplitude_in_branch (U : V →ₗ[ℂ] V) (φ : ι → V) (K : ι → Submodule ℂ V)
    (hK : ∀ i j, i ≠ j → (K i).IsOrtho (K j)) (hrec : ∀ i, U (φ i) ∈ K i) (c : ι → ℂ) (i : ι) :
    ⟪U (φ i), U (∑ k, c k • φ k)⟫_ℂ = c i * (‖U (φ i)‖ ^ 2 : ℝ) := by
  rw [map_sum, inner_sum, Finset.sum_eq_single i]
  · rw [map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]; simp
  · intro k _ hki
    rw [map_smul, inner_smul_right]
    have : ⟪U (φ i), U (φ k)⟫_ℂ = 0 :=
      Submodule.IsOrtho.inner_eq (hK i k (Ne.symm hki)) (hrec i) (hrec k)
    rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Linear dynamics never selects a definite outcome: if the final state lies in outcome subspace
`K j`, every other amplitude vanishes. -/
theorem no_definite_outcome (U : V →ₗ[ℂ] V) (φ : ι → V) (K : ι → Submodule ℂ V)
    (hK : ∀ i j, i ≠ j → (K i).IsOrtho (K j)) (hrec : ∀ i, U (φ i) ∈ K i)
    (hnz : ∀ i, U (φ i) ≠ 0) (c : ι → ℂ) (j : ι)
    (hj : U (∑ k, c k • φ k) ∈ K j) : ∀ i, i ≠ j → c i = 0 := by
  intro i hij
  have h0 : ⟪U (φ i), U (∑ k, c k • φ k)⟫_ℂ = 0 :=
    Submodule.IsOrtho.inner_eq (hK i j hij) (hrec i) hj
  rw [amplitude_in_branch U φ K hK hrec c i] at h0
  have hn : (‖U (φ i)‖ ^ 2 : ℝ) ≠ 0 := by
    have := norm_pos_iff.mpr (hnz i); positivity
  have hn' : ((‖U (φ i)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
  exact (mul_eq_zero.mp h0).resolve_right hn'

/-- Corollary: a superposition with two nonzero amplitudes ends in no outcome subspace. -/
theorem superposition_no_outcome (U : V →ₗ[ℂ] V) (φ : ι → V) (K : ι → Submodule ℂ V)
    (hK : ∀ i j, i ≠ j → (K i).IsOrtho (K j)) (hrec : ∀ i, U (φ i) ∈ K i)
    (hnz : ∀ i, U (φ i) ≠ 0) (c : ι → ℂ) (a b : ι) (hab : a ≠ b) (ha : c a ≠ 0) (hb : c b ≠ 0) :
    ∀ j, U (∑ k, c k • φ k) ∉ K j := by
  intro j hj
  by_cases haj : a = j
  · subst haj
    exact hb (no_definite_outcome U φ K hK hrec hnz c a hj b (Ne.symm hab))
  · exact ha (no_definite_outcome U φ K hK hrec hnz c j hj a haj)

/-- Two outcomes, quantitatively: the squared distance from the final state to any vector of the
outcome-0 subspace is at least `|c₁|² ‖U φ₁‖²`. -/
theorem dist_to_outcome (U : V →ₗ[ℂ] V) (φ₀ φ₁ : V) (K₀ K₁ : Submodule ℂ V) (hK : K₀.IsOrtho K₁)
    (h₀ : U φ₀ ∈ K₀) (h₁ : U φ₁ ∈ K₁) (c₀ c₁ : ℂ) (k : V) (hk : k ∈ K₀) :
    ‖U (c₀ • φ₀ + c₁ • φ₁) - k‖ ^ 2 = ‖c₀ • U φ₀ - k‖ ^ 2 + ‖c₁‖ ^ 2 * ‖U φ₁‖ ^ 2 := by
  have e : U (c₀ • φ₀ + c₁ • φ₁) - k = (c₀ • U φ₀ - k) + c₁ • U φ₁ := by
    rw [map_add, map_smul, map_smul]; abel
  have hA : c₀ • U φ₀ - k ∈ K₀ := K₀.sub_mem (K₀.smul_mem c₀ h₀) hk
  have hB : c₁ • U φ₁ ∈ K₁ := K₁.smul_mem c₁ h₁
  have horth : ⟪c₀ • U φ₀ - k, c₁ • U φ₁⟫_ℂ = 0 := Submodule.IsOrtho.inner_eq hK hA hB
  have hp := @norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ℂ _ _ _ _ _ _ horth
  rw [e, sq, sq, hp, norm_smul]; ring

theorem dist_to_outcome_ge (U : V →ₗ[ℂ] V) (φ₀ φ₁ : V) (K₀ K₁ : Submodule ℂ V)
    (hK : K₀.IsOrtho K₁) (h₀ : U φ₀ ∈ K₀) (h₁ : U φ₁ ∈ K₁) (c₀ c₁ : ℂ) (k : V) (hk : k ∈ K₀) :
    ‖c₁‖ ^ 2 * ‖U φ₁‖ ^ 2 ≤ ‖U (c₀ • φ₀ + c₁ • φ₁) - k‖ ^ 2 := by
  rw [dist_to_outcome U φ₀ φ₁ K₀ K₁ hK h₀ h₁ c₀ c₁ k hk]
  nlinarith [sq_nonneg ‖c₀ • U φ₀ - k‖]

/-- Born weights as branch norms: with norm-preserving records, the closest point of `K₀` used
below is at squared distance exactly `|c₁|²`, and the overlap with the record `U φ₀` is `c₀`. -/
theorem born_weight (U : V →ₗ[ℂ] V) (φ₀ φ₁ : V) (K₀ K₁ : Submodule ℂ V) (hK : K₀.IsOrtho K₁)
    (h₀ : U φ₀ ∈ K₀) (h₁ : U φ₁ ∈ K₁) (n₀ : ‖U φ₀‖ = 1) (n₁ : ‖U φ₁‖ = 1) (c₀ c₁ : ℂ) :
    ‖U (c₀ • φ₀ + c₁ • φ₁) - c₀ • U φ₀‖ ^ 2 = ‖c₁‖ ^ 2 ∧
      (∀ k ∈ K₀, ‖c₁‖ ^ 2 ≤ ‖U (c₀ • φ₀ + c₁ • φ₁) - k‖ ^ 2) ∧
      ⟪U φ₀, U (c₀ • φ₀ + c₁ • φ₁)⟫_ℂ = c₀ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_to_outcome U φ₀ φ₁ K₀ K₁ hK h₀ h₁ c₀ c₁ _ (K₀.smul_mem c₀ h₀), sub_self, norm_zero, n₁]
    ring
  · intro k hk
    have := dist_to_outcome_ge U φ₀ φ₁ K₀ K₁ hK h₀ h₁ c₀ c₁ k hk
    rwa [n₁, one_pow, mul_one] at this
  · have h01 : ⟪U φ₀, U φ₁⟫_ℂ = 0 := Submodule.IsOrtho.inner_eq hK h₀ h₁
    rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right, h01,
      inner_self_eq_norm_sq_to_K, n₀]
    simp

end LinearNoOutcome

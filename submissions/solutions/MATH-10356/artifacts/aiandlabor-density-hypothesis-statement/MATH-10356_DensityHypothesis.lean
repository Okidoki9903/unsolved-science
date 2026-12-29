import Mathlib

/-!
# The density hypothesis for the zeros of the Riemann zeta function (MATH-10356)

For real `σ` and `T`, let `N(σ, T)` be the number of zeros `ρ` of the Riemann zeta
function with `re ρ ≥ σ` and `|im ρ| ≤ T`, counted with multiplicity. The density
hypothesis asserts that for every `ε > 0`,
`N(σ, T) ≪_ε T^(2(1 - σ) + ε)` uniformly for `1/2 ≤ σ ≤ 1`.
(The Wikipedia article writes `N` where `T` is meant; the standard statement uses `T`.)

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Analytic_number_theory>
  - Wikipedia, Lindelöf hypothesis, section "The density hypothesis":
    <https://en.wikipedia.org/wiki/Lindel%C3%B6f_hypothesis#The_density_hypothesis>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks that the
  zero count vanishes for `σ > 1`. It does not settle `DensityHypothesis`.
- **Definition:** The multiplicity of a zero `ρ` is `analyticOrderNatAt riemannZeta ρ`.
  The zeros in the region form a finite set because the zeros of `ζ` are discrete,
  the region is bounded (there are no zeros with real part `≥ 1`), and it is closed.
  The implied constant may depend on `ε` but not on `σ` or `T`.
-/

open Complex

/-- The zeros of `riemannZeta` in the region `re ρ ≥ σ`, `|im ρ| ≤ T`. -/
def zetaZerosIn (σ T : ℝ) : Set ℂ :=
  {ρ : ℂ | riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T}

/-- The zeros of `ζ` in `re ρ ≥ σ`, `|im ρ| ≤ T` form a finite set. -/
theorem zetaZerosIn_finite (σ T : ℝ) : (zetaZerosIn σ T).Finite := by
  have hK : IsCompact (Complex.reProdIm (Set.Icc (min σ 1) 1) (Set.Icc (-T) T)) :=
    (isCompact_Icc).reProdIm isCompact_Icc
  refine (hK.inter_riemannZetaZeros_finite).subset ?_
  rintro ρ ⟨hρ, hσ, hT⟩
  have h1 : ρ.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hρ
  refine ⟨?_, hρ⟩
  rw [Complex.mem_reProdIm]
  simp only [Set.mem_Icc]
  exact ⟨⟨le_trans (min_le_left _ _) hσ, h1.le⟩, abs_le.mp hT⟩

/-- `N(σ, T)`: the number of zeros of `ζ` with `re ρ ≥ σ` and `|im ρ| ≤ T`,
counted with multiplicity. -/
noncomputable def zeroCount (σ T : ℝ) : ℕ :=
  ∑ ρ ∈ (zetaZerosIn_finite σ T).toFinset, analyticOrderNatAt riemannZeta ρ

/-- The density hypothesis (MATH-10356): for every `ε > 0` there is `C` such that
`N(σ, T) ≤ C * T ^ (2 * (1 - σ) + ε)` for all `1/2 ≤ σ ≤ 1` and all `T ≥ 2`. -/
def DensityHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → ∀ T : ℝ, 2 ≤ T →
    (zeroCount σ T : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε)

/-- There are no zeros of `ζ` with real part greater than `1`. -/
theorem zetaZerosIn_eq_empty_of_one_lt {σ T : ℝ} (hσ : 1 < σ) : zetaZerosIn σ T = ∅ := by
  ext ρ
  simp only [zetaZerosIn, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hρ, hσρ, -⟩
  exact riemannZeta_ne_zero_of_one_le_re (by linarith) hρ

/-- `N(σ, T) = 0` for `σ > 1`. -/
theorem zeroCount_eq_zero_of_one_lt {σ T : ℝ} (hσ : 1 < σ) : zeroCount σ T = 0 := by
  have h : (zetaZerosIn_finite σ T).toFinset = ∅ := by
    rw [← Finset.coe_eq_empty, Set.Finite.coe_toFinset, zetaZerosIn_eq_empty_of_one_lt hσ]
  simp [zeroCount, h]

/-- The trivial zero `-2` of `ζ`. -/
theorem riemannZeta_neg_two : riemannZeta (-2) = 0 := by
  have h := riemannZeta_neg_two_mul_nat_add_one 0
  norm_num at h
  exact h

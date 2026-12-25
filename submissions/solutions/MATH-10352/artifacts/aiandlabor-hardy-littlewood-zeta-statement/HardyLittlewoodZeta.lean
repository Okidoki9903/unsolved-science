import Mathlib

/-!
# Hardy–Littlewood Zeta Function Conjectures (MATH-10352)

Formalization of the two Hardy–Littlewood zeta function conjectures.

- **Sources:**
  - Wikipedia, Hardy–Littlewood zeta function conjectures:
    <https://en.wikipedia.org/wiki/Hardy%E2%80%93Littlewood_zeta_function_conjectures>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open conjectures. This file records both statements, proves that the critical
  line misses the pole `1`, proves that the zeta function is analytic at every point of the
  critical line, proves that the odd-order critical zeros in `(0, T]` form a finite set, so
  the counting function `N₀` is well defined as a finite cardinality, proves that `N₀` is
  monotone, and proves that the second conjecture concerns a positive proportion of an
  interval of length `H = T ^ (1/2 + ε)`. It does not prove
  `HardyLittlewoodZetaConjecture1` or `HardyLittlewoodZetaConjecture2`.
- **Definition:** `N₀(T)` counts the ordinates `t ∈ (0, T]` at which `ζ(1/2 + i t)` has a
  zero of odd order. The order is the analytic order of `ζ` at that point. The catalog entry
  names the conjectures without stating them, so both conjectures are stated here in the form
  given by Hardy and Littlewood, as recorded on Wikipedia.
-/

open Complex

/-- The point `1/2 + i t` of the critical line. -/
noncomputable def criticalPoint (t : ℝ) : ℂ :=
  1 / 2 + t * I

/-- `t` is the ordinate of a zero of odd order of `ζ` on the critical line. -/
def IsOddOrderCriticalZero (t : ℝ) : Prop :=
  riemannZeta (criticalPoint t) = 0 ∧ Odd (analyticOrderAt riemannZeta (criticalPoint t)).toNat

/-- The ordinates in `(0, T]` of zeros of odd order of `ζ(1/2 + i t)`. -/
def oddOrderCriticalZeros (T : ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ t ≤ T ∧ IsOddOrderCriticalZero t}

/-- `N₀(T)`: the number of zeros of odd order of `ζ(1/2 + i t)` with `0 < t ≤ T`. -/
noncomputable def N0 (T : ℝ) : ℕ :=
  (oddOrderCriticalZeros T).ncard

/-- The catalog statement (MATH-10352), first Hardy–Littlewood zeta function conjecture:
for every `ε > 0` there is `T₀ > 0` such that for all `T ≥ T₀` the interval
`(T, T + T ^ (1/4 + ε)]` contains the ordinate of a zero of odd order of `ζ(1/2 + i t)`. -/
def HardyLittlewoodZetaConjecture1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    ∃ t : ℝ, T < t ∧ t ≤ T + T ^ ((1 : ℝ) / 4 + ε) ∧ IsOddOrderCriticalZero t

/-- The catalog statement (MATH-10352), second Hardy–Littlewood zeta function conjecture:
for every `ε > 0` there are `T₀ > 0` and `c > 0` such that for all `T ≥ T₀`, with
`H = T ^ (1/2 + ε)`, one has `N₀(T + H) - N₀(T) ≥ c H`. -/
def HardyLittlewoodZetaConjecture2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, T₀ ≤ T →
    c * T ^ ((1 : ℝ) / 2 + ε) ≤ (N0 (T + T ^ ((1 : ℝ) / 2 + ε)) : ℝ) - N0 T

/-- The catalog statement (MATH-10352): both Hardy–Littlewood zeta function conjectures. -/
def HardyLittlewoodZetaConjectures : Prop :=
  HardyLittlewoodZetaConjecture1 ∧ HardyLittlewoodZetaConjecture2

/-- The critical line does not contain the pole `1`. -/
theorem criticalPoint_ne_one (t : ℝ) : criticalPoint t ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp [criticalPoint] at this

/-- `ζ` is analytic at every point of the critical line. -/
theorem analyticAt_riemannZeta_criticalPoint (t : ℝ) :
    AnalyticAt ℂ riemannZeta (criticalPoint t) := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [(isOpen_compl_singleton (x := (1 : ℂ))).mem_nhds (criticalPoint_ne_one t)]
    with z hz
  exact differentiableAt_riemannZeta hz

/-- The map `t ↦ 1/2 + i t` is injective. -/
theorem criticalPoint_injective : Function.Injective criticalPoint := by
  intro a b h
  have := congrArg Complex.im h
  simpa [criticalPoint] using this

/-- The critical zeros form a discrete set, pulled back to the ordinates. -/
theorem oddOrderCriticalZeros_finite (T : ℝ) : (oddOrderCriticalZeros T).Finite := by
  -- The ordinates in `[0, max T 0]` map into a compact subset of the critical line.
  let S : Set ℂ := criticalPoint '' Set.Icc 0 (max T 0)
  have hS : IsCompact S :=
    isCompact_Icc.image (by unfold criticalPoint; fun_prop)
  have hfin : (S ∩ riemannZetaZeros).Finite := hS.inter_riemannZetaZeros_finite
  have hpre : (criticalPoint ⁻¹' (S ∩ riemannZetaZeros)).Finite :=
    hfin.preimage (criticalPoint_injective.injOn)
  apply hpre.subset
  rintro t ⟨ht0, htT, hz, -⟩
  refine ⟨⟨t, ⟨ht0.le, htT.trans (le_max_left _ _)⟩, rfl⟩, ?_⟩
  exact hz

/-- The set of odd-order critical zeros grows with `T`. -/
theorem oddOrderCriticalZeros_mono {T U : ℝ} (h : T ≤ U) :
    oddOrderCriticalZeros T ⊆ oddOrderCriticalZeros U := by
  rintro t ⟨ht0, htT, hz⟩
  exact ⟨ht0, htT.trans h, hz⟩

/-- `N₀` is monotone. -/
theorem N0_mono : Monotone N0 := by
  intro T U h
  exact Set.ncard_le_ncard (oddOrderCriticalZeros_mono h) (oddOrderCriticalZeros_finite U)

/-- For `T > 0` the interval length `T ^ (1/2 + ε)` is positive. -/
theorem rpow_half_add_pos {T ε : ℝ} (hT : 0 < T) : 0 < T ^ ((1 : ℝ) / 2 + ε) :=
  Real.rpow_pos_of_pos hT _

/-- For `T > 0` the interval length `T ^ (1/4 + ε)` is positive. -/
theorem rpow_quarter_add_pos {T ε : ℝ} (hT : 0 < T) : 0 < T ^ ((1 : ℝ) / 4 + ε) :=
  Real.rpow_pos_of_pos hT _

/-- The second conjecture asks for at least `c H` odd-order critical zeros in an interval of
length `H`, a positive quantity when `c > 0` and `T > 0`. -/
theorem second_conjecture_bound_pos {T ε c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    0 < c * T ^ ((1 : ℝ) / 2 + ε) :=
  mul_pos hc (rpow_half_add_pos hT)

/-- `N₀(T) = 0` when `T ≤ 0`, since the interval `(0, T]` is empty. -/
theorem N0_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) : N0 T = 0 := by
  have : oddOrderCriticalZeros T = ∅ := by
    ext t
    simp only [oddOrderCriticalZeros, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ht htT
    linarith
  simp [N0, this]

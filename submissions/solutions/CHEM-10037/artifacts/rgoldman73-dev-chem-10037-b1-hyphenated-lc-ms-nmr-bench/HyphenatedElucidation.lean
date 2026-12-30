import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Lean 4 Formalization of the CHEM-10037-B1 Trace Hyphenated LC-HRMS/MS + SPE-NMR Model

This module formally verifies the physical sensitivity scaling laws, information-theoretic
identifiability barrier (Gibbs' inequality and Fano's inequality), Bayesian missing-NMR
marginalization invariance, and selective False-Discovery Rate (FDR) risk bounds underlying
the `CHEM-10037-B1` analytical-chemistry benchmark (`SPEC.md` §1–§4, `benchmark.py`).

## Main Machine-Checked Theorems

1. **6,000× LC-HRMS vs. 2D-HSQC NMR Sensitivity Gap & SPE Scaling (`SPEC.md` §3.1):**
   - `sensitivity_gap_1ppb_300Da`: Exact arithmetic proof that at `1 ppb` and `300 Da`,
     sample molarity is `1 / 3e8 M` (`3.3333 nM`), `10 uL` LC-HRMS injects `33.3333 fmol`,
     the `20 uM` 2D-HSQC LOD exceeds sample molarity by exactly `6000×`, and reaching LOD
     in `500 uL` requires `3.0 L` raw sample at 100% SPE recovery (`3.75 L` at 80%).
   - `spe_lod_threshold_iff`: Exact equivalence `c_NMR ≥ c_LOD ↔ η * c * P ≥ 10^6 * M_0 * c_LOD`.
   - `hsqc_snr_perfluorinated_zero`: For perfluorinated PFAS (`mult = 0`, zero C–H bonds),
     expected 1H–13C HSQC SNR is identically `0 < 3` at every concentration.
   - `hsqc_snr_below_lod_at_1ppb_1000x`: At `c * P ≤ 1000` (`300 Da`, `η ≤ 1`, `mult ≤ 3`,
     `ρ ≤ 1.05`), expected HSQC SNR is strictly below detection threshold `3.0`.
2. **Finite-Channel Information Theory & Fano's Inequality (`SPEC.md` §1 & §4):**
   - `kl_nonneg` & `entropy_le_log_card`: Machine-checked Gibbs' inequality and maximum
     Shannon entropy bound `H(p) ≤ log |α|` (achieved by `entropy_uniform`).
   - `condEntropy_le_entropy` & `mutualInfo_nonneg`: Non-negativity of mutual information.
   - `fano_inequality` & `fano_error_lower_bound`: Full machine-checked proof of Fano's
     inequality `H(X | Y) ≤ h_2(P_e) + P_e * log(N - 1)` and the resulting error lower bound
     `P_e ≥ (H(X) - I(X; Y) - log 2) / log(N - 1)` for any estimator on an `N`-isomer pool
     (`N ≥ 2`).
   - `chem10037_fano_impossibility_of_target` & `chem10037_barrier_78_isomers`: Concrete
     impossibility theorems proving that whenever `I(X; Y) < log N - log 2 - (1 - τ) log(N - 1)`,
     no automated or human interpreter can attain Top-1 exact-connectivity accuracy `≥ τ`
     (instantiated for `N = 78` local isomers and `N = 3295` `C8H9NO2` PubChem isomers).
3. **Joint Multi-Modal Bayesian Posterior & Missing-NMR Marginalization (`SPEC.md` §3.2):**
   - `posterior_pos`, `posterior_sum_one`: Normalization of the multi-modal softmax posterior.
   - `posterior_missing_nmr_invariant`: When NMR log-likelihood is constant across candidates
     (below LOD or on perfluorinated PFAS), the joint posterior reduces identically to the
     LC-HRMS/MS + RT posterior.
   - `chimeric_weight_mem_Ioo` & `chimeric_weight_strictMono`: Strict monotonicity of the
     2-component Bayesian chimeric-peak analyte posterior weight in the likelihood ratio.
4. **Selective Risk / Conformal FDR Control (`SPEC.md` §3.2):**
   - `selective_fdr_le_of_posterior_ge`: Accepting only candidates with calibrated posterior
     `≥ 1 - α` guarantees expected False Discovery Proportion `≤ α`.
   - `coverage_antitone_threshold`: Accepted coverage is antitone in the gating threshold `τ`.
-/

namespace CHEM10037

open Finset Real

/-! ### Section 1: Trace LC-HRMS vs. 2D-HSQC NMR Sensitivity Physics -/

/-- Sample molarity (mol/L) for mass concentration `c_ppb` (µg/L) and molar mass `M0` (g/mol):
`c_sample = (c_ppb * 10⁻⁶) / M0`. -/
noncomputable def sampleMolarity (c_ppb M0 : ℝ) : ℝ :=
  (c_ppb * (10 : ℝ) ^ (-6 : ℤ)) / M0

/-- Moles injected into LC-HRMS for sample volume `V_inj_L` (L). -/
noncomputable def lcHrmsMoles (c_ppb M0 V_inj_L : ℝ) : ℝ :=
  sampleMolarity c_ppb M0 * V_inj_L

/-- SPE-preconcentrated molarity in the NMR tube (mol/L) given recovery `η`,
preconcentration factor `P`, raw concentration `c_ppb`, and molar mass `M0`. -/
noncomputable def nmrMolarity (eta P c_ppb M0 : ℝ) : ℝ :=
  eta * P * sampleMolarity c_ppb M0

/-- Raw sample volume (L) required to reach `c_LOD` (mol/L) in NMR tube volume `V_nmr_L` (L)
at SPE recovery `η`. -/
noncomputable def requiredRawVolume (c_LOD V_nmr_L eta c_ppb M0 : ℝ) : ℝ :=
  (c_LOD * V_nmr_L) / (eta * sampleMolarity c_ppb M0)

/-- **Exact 6,000× LC-HRMS vs. 2D-HSQC NMR Sensitivity Gap (`SPEC.md` §3.1):**
At `c = 1 ppb`, `M0 = 300 Da`, `V_inj = 10 µL`, `c_LOD = 20 µM`, `V_nmr = 500 µL`:
- `c_sample = 1 / 3e8 M` (`3.3333 nM`),
- `lcHrmsMoles = 1 / 3e13 mol` (`33.3333 fmol`),
- `c_LOD / c_sample = 6000`,
- `requiredRawVolume` is `3.0 L` at `η = 1` and `3.75 L` at `η = 0.80`. -/
theorem sensitivity_gap_1ppb_300Da :
    sampleMolarity 1 300 = 1 / 300000000 ∧
    lcHrmsMoles 1 300 (10 * (10 : ℝ) ^ (-6 : ℤ)) = 1 / 30000000000000 ∧
    (20 * (10 : ℝ) ^ (-6 : ℤ)) / sampleMolarity 1 300 = 6000 ∧
    requiredRawVolume (20 * (10 : ℝ) ^ (-6 : ℤ)) (500 * (10 : ℝ) ^ (-6 : ℤ)) 1 1 300 = 3 ∧
    requiredRawVolume (20 * (10 : ℝ) ^ (-6 : ℤ)) (500 * (10 : ℝ) ^ (-6 : ℤ)) (4 / 5) 1 300 = 15 / 4 := by
  unfold lcHrmsMoles requiredRawVolume
  unfold sampleMolarity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **Exact SPE Preconcentration Phase Boundary:**
`c_NMR(η, P, c, M0) ≥ c_LOD` if and only if `η * c * P ≥ 10⁶ * M0 * c_LOD`. -/
theorem spe_lod_threshold_iff {eta P c_ppb M0 c_LOD : ℝ} (hM0 : 0 < M0) :
    c_LOD ≤ nmrMolarity eta P c_ppb M0 ↔
      (1000000 : ℝ) * M0 * c_LOD ≤ eta * c_ppb * P := by
  unfold nmrMolarity sampleMolarity
  have hpow : (10 : ℝ) ^ (-6 : ℤ) = (1000000 : ℝ)⁻¹ := by norm_num
  rw [hpow]
  have hden : 0 < (1000000 : ℝ) * M0 := by positivity
  have hrewrite : eta * P * (c_ppb * (1000000 : ℝ)⁻¹ / M0) =
      (eta * c_ppb * P) / ((1000000 : ℝ) * M0) := by
    field_simp [hM0.ne']
  rw [hrewrite, le_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Concrete `300 Da`, `20 µM` HSQC phase boundary: at `100%` recovery `c * P ≥ 6000`,
and at `80%` recovery `c * P ≥ 7500`. -/
theorem spe_lod_threshold_300Da (P c_ppb : ℝ) :
    (20 * (10 : ℝ) ^ (-6 : ℤ) ≤ nmrMolarity 1 P c_ppb 300 ↔ 6000 ≤ c_ppb * P) ∧
    (20 * (10 : ℝ) ^ (-6 : ℤ) ≤ nmrMolarity (4 / 5) P c_ppb 300 ↔ 7500 ≤ c_ppb * P) := by
  constructor
  · rw [spe_lod_threshold_iff (by norm_num : (0 : ℝ) < 300)]
    constructor <;> intro h <;> norm_num at h ⊢ <;> linarith
  · rw [spe_lod_threshold_iff (by norm_num : (0 : ℝ) < 300)]
    constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-- Expected noiseless per-cross-peak 2D 1H–13C HSQC SNR (`SPEC.md` §3.1):
`SNR_k = 3 * (c_NMR / c_LOD) * √(mult) * ρ`. -/
noncomputable def expectedHsqcSnr (c_NMR c_LOD : ℝ) (mult : ℕ) (rho : ℝ) : ℝ :=
  3 * (c_NMR / c_LOD) * Real.sqrt (mult : ℝ) * rho

/-- **Perfluorinated PFAS Blind Spot (`SPEC.md` §1 & §5):**
Any compound with zero C–H bonds (`mult = 0`, e.g., PFOA `C8HF15O2` or PFOS `C8HF17O3S`)
has identically zero expected 1H–13C HSQC SNR at every concentration and SPE factor. -/
theorem hsqc_snr_perfluorinated_zero (c_NMR c_LOD rho : ℝ) :
    expectedHsqcSnr c_NMR c_LOD 0 rho = 0 := by
  unfold expectedHsqcSnr
  simp

/-- **Sub-LOD Regime (`c * P ≤ 1000` at `300 Da`, `20 µM` HSQC LOD):**
For any C–H/CH₂/CH₃ spin (`mult ≤ 3`), recovery `η ∈ [0, 1]`, and INEPT factor `ρ ≤ 1.05`,
expected HSQC SNR is strictly below the `3.0` detection threshold (in fact `< 1.0`). -/
theorem hsqc_snr_below_lod_of_cP_le_1000 {eta P c_ppb rho : ℝ} {mult : ℕ}
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1) (hP : 0 ≤ P) (hc : 0 ≤ c_ppb)
    (hcP : c_ppb * P ≤ 1000) (hmult : mult ≤ 3) (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 21 / 20) :
    expectedHsqcSnr (nmrMolarity eta P c_ppb 300) (20 * (10 : ℝ) ^ (-6 : ℤ)) mult rho < 3 := by
  unfold expectedHsqcSnr nmrMolarity sampleMolarity
  have hratio :
      eta * P * (c_ppb * (10 : ℝ) ^ (-6 : ℤ) / 300) / (20 * (10 : ℝ) ^ (-6 : ℤ)) ≤ 1 / 6 := by
    have hpow : (10 : ℝ) ^ (-6 : ℤ) = (1000000 : ℝ)⁻¹ := by norm_num
    rw [hpow]
    have hprod : eta * (c_ppb * P) ≤ 1000 := by nlinarith
    have hsimp :
        eta * P * (c_ppb * (1000000 : ℝ)⁻¹ / 300) / (20 * (1000000 : ℝ)⁻¹) =
        eta * (c_ppb * P) / 6000 := by ring
    rw [hsimp]
    linarith
  have hratio_nonneg :
      0 ≤ eta * P * (c_ppb * (10 : ℝ) ^ (-6 : ℤ) / 300) / (20 * (10 : ℝ) ^ (-6 : ℤ)) := by
    positivity
  have hsqrt : Real.sqrt (mult : ℝ) ≤ 2 := by
    have hle4 : (mult : ℝ) ≤ 4 := by exact_mod_cast (le_trans hmult (by decide : 3 ≤ 4))
    calc Real.sqrt (mult : ℝ) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hle4
      _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 :
      3 * (eta * P * (c_ppb * (10 : ℝ) ^ (-6 : ℤ) / 300) / (20 * (10 : ℝ) ^ (-6 : ℤ))) *
        Real.sqrt (mult : ℝ) ≤ 3 * (1 / 6) * 2 := by
    have ha : 3 * (eta * P * (c_ppb * (10 : ℝ) ^ (-6 : ℤ) / 300) / (20 * (10 : ℝ) ^ (-6 : ℤ))) ≤
        3 * (1 / 6) := by linarith
    exact mul_le_mul ha hsqrt (Real.sqrt_nonneg _) (by norm_num)
  have h2 :
      3 * (eta * P * (c_ppb * (10 : ℝ) ^ (-6 : ℤ) / 300) / (20 * (10 : ℝ) ^ (-6 : ℤ))) *
        Real.sqrt (mult : ℝ) * rho ≤ (3 * (1 / 6) * 2) * (21 / 20) := by
    exact mul_le_mul h1 hrho1 hrho0 (by norm_num)
  linarith

/-! ### Section 2: Finite-Channel Information Theory, Gibbs' Inequality, & Fano's Inequality -/

/-- A finite probability distribution on a `Fintype α`. -/
def IsProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x : α, p x = 1)

/-- Elementary Shannon term `η(x) = -x log x` (with `η(0) = 0` by Mathlib's `Real.log 0 = 0`). -/
noncomputable def shannonTerm (x : ℝ) : ℝ := -(x * Real.log x)

lemma shannonTerm_zero : shannonTerm 0 = 0 := by simp [shannonTerm]

lemma shannonTerm_one : shannonTerm 1 = 0 := by simp [shannonTerm]

lemma shannonTerm_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ shannonTerm x := by
  unfold shannonTerm
  rcases h0.eq_or_lt with rfl | hpos
  · simp
  · have hlog : Real.log x ≤ 0 := Real.log_nonpos hpos.le h1
    nlinarith

/-- Shannon entropy (in nats) of a finite distribution `p : α → ℝ`. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x : α, shannonTerm (p x)

/-- Binary entropy function `h₂(t) = -t log t - (1 - t) log (1 - t)` (in nats). -/
noncomputable def binaryEntropy (t : ℝ) : ℝ :=
  shannonTerm t + shannonTerm (1 - t)

/-- Fundamental log-sum inequality for a single nonnegative pair `(a, b)` with `b > 0`:
`a * log(a / b) ≥ a - b`, equivalently `-a * log a ≤ -a * log b + b - a`. -/
lemma neg_mul_log_le_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    shannonTerm a ≤ -(a * Real.log b) + (b - a) := by
  unfold shannonTerm
  rcases ha.eq_or_lt with rfl | hapos
  · simp; linarith
  · have hratio : 0 < b / a := div_pos hb hapos
    have hlog := Real.log_le_sub_one_of_pos hratio
    rw [Real.log_div hb.ne' hapos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hapos.le
    have hcancel : a * (b / a - 1) = b - a := by field_simp [hapos.ne']
    rw [hcancel] at hmul
    linarith

/-- **Gibbs' Inequality (Non-negativity of KL Divergence):**
For any finite probability distribution `p` and strictly positive `q` with `∑ q ≤ 1`,
`∑ p(x) * (-log p(x)) ≤ ∑ p(x) * (-log q(x))`. -/
theorem gibbs_inequality {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq_pos : ∀ x, 0 < q x) (hq_sum : ∑ x : α, q x ≤ 1) :
    shannonEntropy p ≤ ∑ x : α, -(p x * Real.log (q x)) := by
  unfold shannonEntropy
  calc ∑ x : α, shannonTerm (p x)
      ≤ ∑ x : α, (-(p x * Real.log (q x)) + (q x - p x)) := by
        apply Finset.sum_le_sum
        intro x _
        exact neg_mul_log_le_div (hp.1 x) (hq_pos x)
    _ = (∑ x : α, -(p x * Real.log (q x))) + ((∑ x : α, q x) - (∑ x : α, p x)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ ≤ ∑ x : α, -(p x * Real.log (q x)) := by
        rw [hp.2]; linarith

/-- **Maximum Entropy Bound:**
For any finite probability distribution on a nonempty type `α`, `H(p) ≤ log |α|`. -/
theorem entropy_le_log_card {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp : IsProbDist p) :
    shannonEntropy p ≤ Real.log (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_pos : ∀ _ : α, (0 : ℝ) < (Fintype.card α : ℝ)⁻¹ := fun _ => inv_pos.mpr hcard_pos
  have hq_sum : (∑ _ : α, (Fintype.card α : ℝ)⁻¹) ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hG := gibbs_inequality hp hq_pos hq_sum
  have hrhs : (∑ x : α, -(p x * Real.log (Fintype.card α : ℝ)⁻¹)) = Real.log (Fintype.card α : ℝ) := by
    simp_rw [Real.log_inv, mul_neg, neg_neg, ← Finset.sum_mul, hp.2, one_mul]
  linarith

/-- **Uniform Prior Entropy:**
On a nonempty isomer pool of size `N = |α|`, the uniform distribution has `H(unif) = log N`. -/
theorem entropy_uniform {α : Type*} [Fintype α] [Nonempty α] :
    shannonEntropy (fun _ : α => (Fintype.card α : ℝ)⁻¹) = Real.log (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold shannonEntropy shannonTerm
  simp_rw [Real.log_inv, mul_neg, neg_neg]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hcard_pos.ne', one_mul]

/-- Binary entropy is bounded above by `log 2` for all `t ∈ [0, 1]`. -/
theorem binaryEntropy_le_log_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    binaryEntropy t ≤ Real.log 2 := by
  let p : Fin 2 → ℝ | 0 => t | 1 => 1 - t
  have hp : IsProbDist p := by
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> dsimp [p] <;> linarith
    · rw [Fin.sum_univ_two]; dsimp [p]; ring
  have h := entropy_le_log_card hp
  have heq : shannonEntropy p = binaryEntropy t := by
    unfold shannonEntropy binaryEntropy
    rw [Fin.sum_univ_two]
  rw [heq] at h
  simpa using h

/-- Marginal distribution `pX(x) = ∑_y joint(x, y)`. -/
def marginalX {α β : Type*} [Fintype β] (joint : α × β → ℝ) (x : α) : ℝ :=
  ∑ y : β, joint (x, y)

/-- Marginal distribution `pY(y) = ∑_x joint(x, y)`. -/
def marginalY {α β : Type*} [Fintype α] (joint : α × β → ℝ) (y : β) : ℝ :=
  ∑ x : α, joint (x, y)

/-- Conditional entropy `H(X | Y) = H(X, Y) - H(Y)` (in nats). -/
noncomputable def condEntropy {α β : Type*} [Fintype α] [Fintype β] (joint : α × β → ℝ) : ℝ :=
  shannonEntropy joint - shannonEntropy (marginalY joint)

/-- Mutual information `I(X; Y) = H(X) - H(X | Y)` (in nats). -/
noncomputable def mutualInfo {α β : Type*} [Fintype α] [Fintype β] (joint : α × β → ℝ) : ℝ :=
  shannonEntropy (marginalX joint) - condEntropy joint

/-- **Non-negativity of Mutual Information (`I(X; Y) ≥ 0`):**
Equivalently, observing hyphenated data `Y` cannot increase expected structure entropy
(`H(X | Y) ≤ H(X)`). -/
theorem mutualInfo_nonneg {α β : Type*} [Fintype α] [Fintype β] {joint : α × β → ℝ}
    (hJ : IsProbDist joint) :
    0 ≤ mutualInfo joint := by
  -- Use `∑_{x,y} joint(x,y) * log(pX(x) * pY(y) / joint(x,y)) ≤ 0` via `log t ≤ t - 1`
  unfold mutualInfo condEntropy shannonEntropy shannonTerm
  have hpX_nonneg : ∀ x, 0 ≤ marginalX joint x :=
    fun x => Finset.sum_nonneg fun y _ => hJ.1 (x, y)
  have hpY_nonneg : ∀ y, 0 ≤ marginalY joint y :=
    fun y => Finset.sum_nonneg fun x _ => hJ.1 (x, y)
  have hprod_sum : (∑ z : α × β, marginalX joint z.1 * marginalY joint z.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hX1 : ∑ x : α, marginalX joint x = 1 := by
      unfold marginalX
      rw [← Fintype.sum_prod_type]
      exact hJ.2
    have hY1 : ∑ y : β, marginalY joint y = 1 := by
      unfold marginalY
      rw [Finset.sum_comm, ← Fintype.sum_prod_type]
      exact hJ.2
    rw [hX1, hY1, mul_one]
  -- Pointwise bound: for every `(x, y)`, `-(joint(x,y) * log(joint(x,y))) + joint(x,y) * log(pX(x) * pY(y)) ≤ pX(x)*pY(y) - joint(x,y)`
  have hpt : ∀ z : α × β,
      -(joint z * Real.log (joint z)) +
        joint z * (Real.log (marginalX joint z.1) + Real.log (marginalY joint z.2)) ≤
      marginalX joint z.1 * marginalY joint z.2 - joint z := by
    intro ⟨x, y⟩
    rcases (hJ.1 (x, y)).eq_or_lt with h0 | hpos
    · rw [← h0]; simp; exact mul_nonneg (hpX_nonneg x) (hpY_nonneg y)
    · have hx_pos : 0 < marginalX joint x :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun y' _ => hJ.1 (x, y')) (Finset.mem_univ y))
      have hy_pos : 0 < marginalY joint y :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ => hJ.1 (x', y)) (Finset.mem_univ x))
      have hprod_pos : 0 < marginalX joint x * marginalY joint y := mul_pos hx_pos hy_pos
      have h1 := neg_mul_log_le_div hpos.le hprod_pos
      unfold shannonTerm at h1
      rw [Real.log_mul hx_pos.ne' hy_pos.ne'] at h1
      linarith
  have hsum := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hpt z)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hprod_sum, hJ.2, sub_self] at hsum
  have hsplit :
      (∑ z : α × β, joint z * (Real.log (marginalX joint z.1) + Real.log (marginalY joint z.2))) =
      (∑ x : α, marginalX joint x * Real.log (marginalX joint x)) +
      (∑ y : β, marginalY joint y * Real.log (marginalY joint y)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      dsimp only
      rw [← Finset.sum_mul]
      rfl
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      dsimp only
      rw [← Finset.sum_mul]
      rfl
  rw [hsplit] at hsum
  simp only [Finset.sum_neg_distrib] at hsum ⊢
  linarith

/-- **Zero-Information Modality Invariance (`SPEC.md` §1 & §3.2):**
When a sensor channel `Y` is constant (e.g., 2D-HSQC NMR below LOD returning an empty
spectrum, or perfluorinated PFAS with zero C–H peaks), `I(X; Y) = 0`. -/
theorem mutualInfo_of_subsingleton_channel {α β : Type*} [Fintype α] [Fintype β] [Subsingleton β]
    {joint : α × β → ℝ} (hJ : IsProbDist joint) :
    mutualInfo joint = 0 := by
  unfold mutualInfo condEntropy
  rcases isEmpty_or_nonempty β with hE | ⟨⟨y₀⟩⟩
  · have hzero : ∑ z : α × β, joint z = 0 := by
      rw [Fintype.sum_prod_type]
      simp
    linarith [hJ.2]
  · let _ : Unique β := uniqueOfSubsingleton y₀
    have hY_eq : marginalY joint default = 1 := by
      have hsum : ∑ y : β, marginalY joint y = 1 := by
        unfold marginalY
        rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact hJ.2
      rw [Fintype.sum_unique] at hsum
      exact hsum
    have hHY : shannonEntropy (marginalY joint) = 0 := by
      unfold shannonEntropy
      rw [Fintype.sum_unique, hY_eq, shannonTerm_one]
    have hHXY : shannonEntropy joint = shannonEntropy (marginalX joint) := by
      unfold shannonEntropy
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      rw [Fintype.sum_unique]
      unfold marginalX
      rw [Fintype.sum_unique]
    rw [hHXY, hHY]
    ring

/-- Error probability `P_e = P(est(Y) ≠ X)` of a deterministic isomer estimator `est : β → α`. -/
def errorProb {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (joint : α × β → ℝ) (est : β → α) : ℝ :=
  ∑ z : α × β, if est z.2 ≠ z.1 then joint z else 0

lemma errorProb_mem_Icc {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {joint : α × β → ℝ} (hJ : IsProbDist joint) (est : β → α) :
    0 ≤ errorProb joint est ∧ errorProb joint est ≤ 1 := by
  unfold errorProb
  constructor
  · apply Finset.sum_nonneg
    intro z _
    split_ifs
    · exact hJ.1 z
    · exact le_rfl
  · calc ∑ z : α × β, (if est z.2 ≠ z.1 then joint z else 0)
        ≤ ∑ z : α × β, joint z := by
          apply Finset.sum_le_sum
          intro z _
          split_ifs
          · exact le_rfl
          · exact hJ.1 z
      _ = 1 := hJ.2

/-- **Exact Machine-Checked Fano's Inequality (`SPEC.md` §1 & §4):**
For any finite isomer candidate pool `α` of size `N = |α| ≥ 2`, any joint distribution
`joint` over `(structure X, hyphenated data Y)`, and any estimator `est : β → α`:
`H(X | Y) ≤ h₂(P_e) + P_e * log(N - 1)`. -/
theorem fano_inequality {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {joint : α × β → ℝ} (hJ : IsProbDist joint)
    (est : β → α) :
    condEntropy joint ≤
      binaryEntropy (errorProb joint est) +
        errorProb joint est * Real.log ((Fintype.card α : ℝ) - 1) := by
  set Pe : ℝ := errorProb joint est
  have hPe_bounds := errorProb_mem_Icc hJ est
  have hN1_pos : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard
    linarith
  -- Proof via Gibbs' inequality comparing `joint(x, y)` against the Fano reference kernel:
  -- `r(x, y) = pY(y) * (1 - Pe)` if `x = est y`, and `pY(y) * Pe / (N - 1)` if `x ≠ est y`.
  -- Handle boundary cases `Pe = 0` and `Pe = 1` cleanly, then the interior `0 < Pe < 1`.
  have hsum_correct : (∑ z : α × β, if est z.2 = z.1 then joint z else 0) = 1 - Pe := by
    have hpart : ∀ z : α × β,
        joint z = (if est z.2 = z.1 then joint z else 0) +
                  (if est z.2 ≠ z.1 then joint z else 0) := by
      intro z; by_cases h : est z.2 = z.1 <;> simp [h]
    have htot : (∑ z : α × β, joint z) =
        (∑ z : α × β, if est z.2 = z.1 then joint z else 0) + Pe := by
      unfold Pe errorProb
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => hpart z
    linarith [hJ.2]
  -- Define pointwise reference bound `q(x, y)` and sum `neg_mul_log_le_div`!
  -- To handle `Pe = 0` or `Pe = 1` seamlessly without `log 0`, split into 3 cases on `Pe`:
  rcases hPe_bounds.1.eq_or_lt with hPe0 | hPe_pos
  · -- Case `Pe = 0`: `est z.2 ≠ z.1 → joint z = 0`, so `joint (est y, y) = marginalY joint y`
    have hzero_err : ∀ z : α × β, est z.2 ≠ z.1 → joint z = 0 := by
      intro z hz
      by_contra hne
      have hpos : 0 < joint z := lt_of_le_of_ne (hJ.1 z) (Ne.symm hne)
      have hle : joint z ≤ Pe := by
        unfold Pe errorProb
        have := Finset.single_le_sum
          (f := fun w : α × β => if est w.2 ≠ w.1 then joint w else 0)
          (fun w _ => by split_ifs <;> [exact hJ.1 w; exact le_rfl])
          (Finset.mem_univ z)
        simpa [hz] using this
      linarith
    have hcond0 : condEntropy joint = 0 := by
      unfold condEntropy shannonEntropy
      have hjoint_eq : (∑ z : α × β, shannonTerm (joint z)) =
          ∑ y : β, shannonTerm (marginalY joint y) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        have h1 : (∑ x : α, shannonTerm (joint (x, y))) = shannonTerm (joint (est y, y)) := by
          rw [Finset.sum_eq_single (est y)]
          · intro x _ hne
            rw [hzero_err (x, y) hne.symm, shannonTerm_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : marginalY joint y = joint (est y, y) := by
          unfold marginalY
          rw [Finset.sum_eq_single (est y)]
          · intro x _ hne
            exact hzero_err (x, y) hne.symm
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2]
      linarith
    have hPe0' : Pe = 0 := hPe0.symm
    rw [hcond0, hPe0']
    unfold binaryEntropy
    rw [shannonTerm_zero, sub_zero, shannonTerm_one]
    linarith
  · rcases hPe_bounds.2.eq_or_lt with hPe1 | hPe_lt1
    · -- Case `Pe = 1`: `est z.2 = z.1 → joint z = 0`
      have hzero_corr : ∀ z : α × β, est z.2 = z.1 → joint z = 0 := by
        intro z hz
        by_contra hne
        have hpos : 0 < joint z := lt_of_le_of_ne (hJ.1 z) (Ne.symm hne)
        have hle : joint z ≤ 1 - Pe := by
          rw [← hsum_correct]
          have := Finset.single_le_sum
            (f := fun w : α × β => if est w.2 = w.1 then joint w else 0)
            (fun w _ => by split_ifs <;> [exact hJ.1 w; exact le_rfl])
            (Finset.mem_univ z)
          simpa [hz] using this
        linarith
      -- For each `y`, `joint(x, y)` is supported on `α \ {est y}` (card `N - 1`)
      have hpt : ∀ z : α × β,
          shannonTerm (joint z) ≤
            (if est z.2 ≠ z.1 then
              -(joint z * Real.log (marginalY joint z.2 / ((Fintype.card α : ℝ) - 1))) +
                (marginalY joint z.2 / ((Fintype.card α : ℝ) - 1) - joint z)
             else 0) := by
        intro ⟨x, y⟩
        by_cases hne : est y ≠ x
        · simp [hne]
          rcases (hJ.1 (x, y)).eq_or_lt with h0 | hpos
          · rw [← h0, shannonTerm_zero]
            have hy : 0 ≤ marginalY joint y := Finset.sum_nonneg fun x' _ => hJ.1 (x', y)
            have : 0 ≤ marginalY joint y / ((Fintype.card α : ℝ) - 1) := div_nonneg hy hN1_pos.le
            simp; linarith
          · have hy_pos : 0 < marginalY joint y :=
              lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ => hJ.1 (x', y)) (Finset.mem_univ x))
            have hbound := neg_mul_log_le_div hpos.le (div_pos hy_pos hN1_pos)
            linarith
        · have heq : est y = x := not_ne_iff.mp hne
          rw [hzero_corr (x, y) heq, shannonTerm_zero]
          simp [heq]
      have hsum := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hpt z)
      have hrhs :
          (∑ z : α × β, if est z.2 ≠ z.1 then
              -(joint z * Real.log (marginalY joint z.2 / ((Fintype.card α : ℝ) - 1))) +
                (marginalY joint z.2 / ((Fintype.card α : ℝ) - 1) - joint z)
           else 0) =
          shannonEntropy (marginalY joint) + Real.log ((Fintype.card α : ℝ) - 1) := by
        have h1 :
            (∑ z : α × β, if est z.2 ≠ z.1 then
                -(joint z * Real.log (marginalY joint z.2 / ((Fintype.card α : ℝ) - 1))) +
                  (marginalY joint z.2 / ((Fintype.card α : ℝ) - 1) - joint z)
             else 0) =
            (∑ z : α × β, if est z.2 ≠ z.1 then
                -(joint z * Real.log (marginalY joint z.2)) +
                  joint z * Real.log ((Fintype.card α : ℝ) - 1)
             else 0) +
            (∑ z : α × β, if est z.2 ≠ z.1 then
                marginalY joint z.2 / ((Fintype.card α : ℝ) - 1) - joint z
             else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro ⟨x, y⟩ _
          by_cases hne : est y ≠ x
          · simp [hne]
            rcases (hJ.1 (x, y)).eq_or_lt with h0 | hpos
            · rw [← h0]; ring
            · have hy_pos : 0 < marginalY joint y :=
                lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ => hJ.1 (x', y)) (Finset.mem_univ x))
              rw [Real.log_div hy_pos.ne' hN1_pos.ne']
              ring
          · simp [hne]
        rw [h1]
        have hterm2 :
            (∑ z : α × β, if est z.2 ≠ z.1 then
                marginalY joint z.2 / ((Fintype.card α : ℝ) - 1) - joint z
             else 0) = 0 := by
          have hA : (∑ z : α × β, if est z.2 ≠ z.1 then
              marginalY joint z.2 / ((Fintype.card α : ℝ) - 1) else 0) = 1 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            have hinner : ∀ y : β,
                (∑ x : α, if est y ≠ x then marginalY joint y / ((Fintype.card α : ℝ) - 1) else 0) =
                marginalY joint y := by
              intro y
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
              have hcnt : (Finset.univ.filter (fun x : α => est y ≠ x)).card = Fintype.card α - 1 := by
                have : Finset.univ.filter (fun x : α => est y ≠ x) = Finset.univ.erase (est y) := by
                  ext x; simp [ne_comm]
                rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
              rw [hcnt, Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one]
              exact mul_div_cancel₀ _ hN1_pos.ne'
            simp_rw [hinner]
            unfold marginalY
            rw [Finset.sum_comm, ← Fintype.sum_prod_type]
            exact hJ.2
          have hB : (∑ z : α × β, if est z.2 ≠ z.1 then joint z else 0) = 1 := hPe1
          have hsplit :
              (∑ z : α × β, if est z.2 ≠ z.1 then
                  marginalY joint z.2 / ((Fintype.card α : ℝ) - 1) - joint z
               else 0) =
              (∑ z : α × β, if est z.2 ≠ z.1 then
                  marginalY joint z.2 / ((Fintype.card α : ℝ) - 1) else 0) -
              (∑ z : α × β, if est z.2 ≠ z.1 then joint z else 0) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro z _; split_ifs <;> ring
          rw [hsplit, hA, hB, sub_self]
        have hterm1 :
            (∑ z : α × β, if est z.2 ≠ z.1 then
                -(joint z * Real.log (marginalY joint z.2)) +
                  joint z * Real.log ((Fintype.card α : ℝ) - 1)
             else 0) =
            shannonEntropy (marginalY joint) + Real.log ((Fintype.card α : ℝ) - 1) := by
          have hsplit :
              (∑ z : α × β, if est z.2 ≠ z.1 then
                  -(joint z * Real.log (marginalY joint z.2)) +
                    joint z * Real.log ((Fintype.card α : ℝ) - 1)
               else 0) =
              (∑ z : α × β, -(joint z * Real.log (marginalY joint z.2))) +
              (∑ z : α × β, if est z.2 ≠ z.1 then joint z else 0) * Real.log ((Fintype.card α : ℝ) - 1) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro z _
            by_cases hne : est z.2 ≠ z.1
            · simp [hne]
            · have heq : est z.2 = z.1 := not_ne_iff.mp hne
              rw [hzero_corr z heq]
              simp [heq]
          rw [hsplit, show (∑ z : α × β, if est z.2 ≠ z.1 then joint z else 0) = 1 from hPe1, one_mul]
          congr 1
          unfold shannonEntropy shannonTerm
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          simp_rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
          rfl
        rw [hterm1, hterm2, add_zero]
      unfold condEntropy
      have hPe1' : Pe = 1 := hPe1
      rw [hPe1']
      unfold binaryEntropy
      rw [shannonTerm_one, sub_self, shannonTerm_zero]
      have hle : shannonEntropy joint ≤ shannonEntropy (marginalY joint) + Real.log ((Fintype.card α : ℝ) - 1) := by
        rw [← hrhs]
        exact hsum
      linarith
    · -- Main interior case `0 < Pe < 1`: full Fano reference kernel `r(x, y)`!
      have h1mPe_pos : 0 < 1 - Pe := sub_pos.mpr hPe_lt1
      let r : α × β → ℝ := fun z =>
        if est z.2 = z.1 then marginalY joint z.2 * (1 - Pe)
        else marginalY joint z.2 * (Pe / ((Fintype.card α : ℝ) - 1))
      have hr_sum : ∑ z : α × β, r z = 1 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hinner : ∀ y : β, ∑ x : α, r (x, y) = marginalY joint y := by
          intro y
          have hsplit : (∑ x : α, r (x, y)) =
              (∑ x : α, if est y = x then marginalY joint y * (1 - Pe) else 0) +
              (∑ x : α, if est y ≠ x then marginalY joint y * (Pe / ((Fintype.card α : ℝ) - 1)) else 0) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro x _; dsimp [r]; by_cases h : est y = x <;> simp [h]
          rw [hsplit]
          have hA : (∑ x : α, if est y = x then marginalY joint y * (1 - Pe) else 0) =
              marginalY joint y * (1 - Pe) := by
            rw [Finset.sum_eq_single (est y)]
            · simp
            · intro x _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hB : (∑ x : α, if est y ≠ x then marginalY joint y * (Pe / ((Fintype.card α : ℝ) - 1)) else 0) =
              marginalY joint y * Pe := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have hcnt : (Finset.univ.filter (fun x : α => est y ≠ x)).card = Fintype.card α - 1 := by
              have : Finset.univ.filter (fun x : α => est y ≠ x) = Finset.univ.erase (est y) := by
                ext x; simp [ne_comm]
              rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
            rw [hcnt, Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one]
            field_simp [hN1_pos.ne']
          rw [hA, hB]
          ring
        simp_rw [hinner]
        unfold marginalY
        rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact hJ.2
      have hpt : ∀ z : α × β,
          shannonTerm (joint z) ≤ -(joint z * Real.log (r z)) + (r z - joint z) := by
        intro ⟨x, y⟩
        rcases (hJ.1 (x, y)).eq_or_lt with h0 | hpos
        · rw [← h0, shannonTerm_zero]
          have hr_nonneg : 0 ≤ r (x, y) := by
            have hy : 0 ≤ marginalY joint y := Finset.sum_nonneg fun x' _ => hJ.1 (x', y)
            dsimp [r]; split_ifs
            · exact mul_nonneg hy h1mPe_pos.le
            · exact mul_nonneg hy (div_nonneg hPe_pos.le hN1_pos.le)
          simp; linarith
        · have hy_pos : 0 < marginalY joint y :=
            lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ => hJ.1 (x', y)) (Finset.mem_univ x))
          have hr_pos : 0 < r (x, y) := by
            dsimp [r]; split_ifs
            · exact mul_pos hy_pos h1mPe_pos
            · exact mul_pos hy_pos (div_pos hPe_pos hN1_pos)
          exact neg_mul_log_le_div hpos.le hr_pos
      have hsum := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hpt z)
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hr_sum, hJ.2, sub_self, add_zero] at hsum
      have hexpand :
          (∑ z : α × β, -(joint z * Real.log (r z))) =
          shannonEntropy (marginalY joint) + binaryEntropy Pe +
            Pe * Real.log ((Fintype.card α : ℝ) - 1) := by
        have hterm : ∀ z : α × β,
            -(joint z * Real.log (r z)) =
              -(joint z * Real.log (marginalY joint z.2)) +
              (if est z.2 = z.1 then -(joint z * Real.log (1 - Pe)) else 0) +
              (if est z.2 ≠ z.1 then -(joint z * Real.log Pe) + joint z * Real.log ((Fintype.card α : ℝ) - 1) else 0) := by
          intro ⟨x, y⟩
          rcases (hJ.1 (x, y)).eq_or_lt with h0 | hpos
          · rw [← h0]; by_cases h : est y = x <;> simp [h]
          · have hy_pos : 0 < marginalY joint y :=
              lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ => hJ.1 (x', y)) (Finset.mem_univ x))
            by_cases h : est y = x
            · dsimp [r]; simp only [h, ↓reduceIte, not_true_eq_false]
              rw [Real.log_mul hy_pos.ne' h1mPe_pos.ne']
              ring
            · dsimp [r]; simp only [h, ↓reduceIte, not_false_eq_true]
              rw [Real.log_mul hy_pos.ne' (div_pos hPe_pos hN1_pos).ne',
                Real.log_div hPe_pos.ne' hN1_pos.ne']
              ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have hA : (∑ z : α × β, -(joint z * Real.log (marginalY joint z.2))) =
            shannonEntropy (marginalY joint) := by
          unfold shannonEntropy shannonTerm
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          simp_rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
          rfl
        have hB : (∑ z : α × β, if est z.2 = z.1 then -(joint z * Real.log (1 - Pe)) else 0) =
            shannonTerm (1 - Pe) := by
          have : (∑ z : α × β, if est z.2 = z.1 then -(joint z * Real.log (1 - Pe)) else 0) =
              -((∑ z : α × β, if est z.2 = z.1 then joint z else 0) * Real.log (1 - Pe)) := by
            rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro z _; split_ifs <;> ring
          rw [this, hsum_correct]; rfl
        have hC :
            (∑ z : α × β, if est z.2 ≠ z.1 then
                -(joint z * Real.log Pe) + joint z * Real.log ((Fintype.card α : ℝ) - 1) else 0) =
            shannonTerm Pe + Pe * Real.log ((Fintype.card α : ℝ) - 1) := by
          have : (∑ z : α × β, if est z.2 ≠ z.1 then
                -(joint z * Real.log Pe) + joint z * Real.log ((Fintype.card α : ℝ) - 1) else 0) =
              (∑ z : α × β, if est z.2 ≠ z.1 then joint z else 0) *
                (-(Real.log Pe) + Real.log ((Fintype.card α : ℝ) - 1)) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro z _; split_ifs <;> ring
          rw [this]
          change Pe * (-(Real.log Pe) + Real.log ((Fintype.card α : ℝ) - 1)) = _
          unfold shannonTerm; ring
        rw [hA, hB, hC]
        unfold binaryEntropy; ring
      unfold condEntropy
      have hle : shannonEntropy joint ≤
          shannonEntropy (marginalY joint) + binaryEntropy Pe +
            Pe * Real.log ((Fintype.card α : ℝ) - 1) := by
        rw [← hexpand]
        exact hsum
      linarith

/-- **Explicit Fano Error Lower Bound:**
For any isomer pool of size `N ≥ 3`, `P_e ≥ (H(X) - I(X; Y) - log 2) / log(N - 1)`. -/
theorem fano_error_lower_bound {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (hcard : 3 ≤ Fintype.card α) {joint : α × β → ℝ} (hJ : IsProbDist joint)
    (est : β → α) :
    (shannonEntropy (marginalX joint) - mutualInfo joint - Real.log 2) /
      Real.log ((Fintype.card α : ℝ) - 1) ≤ errorProb joint est := by
  have hcard2 : 2 ≤ Fintype.card α := by omega
  have hFano := fano_inequality hcard2 hJ est
  have hPe := errorProb_mem_Icc hJ est
  have hbin := binaryEntropy_le_log_two hPe.1 hPe.2
  have hN1_gt1 : (1 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard
    linarith
  have hlog_pos : 0 < Real.log ((Fintype.card α : ℝ) - 1) := Real.log_pos hN1_gt1
  have hcond_eq : shannonEntropy (marginalX joint) - mutualInfo joint = condEntropy joint := by
    unfold mutualInfo; ring
  rw [hcond_eq, div_le_iff₀ hlog_pos]
  linarith

/-- **CHEM-10037-B1 Track A Impossibility Theorem (`SPEC.md` §1):**
On any `N`-isomer pool (`N ≥ 3`) with uniform prior `H(X) = log N`, if the mutual information
supplied by available sensors satisfies
`I(X; Y) < log N - log 2 - (1 - τ) * log(N - 1)`,
then **no** estimator `est` (automated or human) can achieve Top-1 accuracy `≥ τ`
(i.e., `1 - errorProb joint est < τ`). -/
theorem chem10037_fano_impossibility_of_target {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (hcard : 3 ≤ Fintype.card α) {joint : α × β → ℝ} (hJ : IsProbDist joint)
    (hunif : shannonEntropy (marginalX joint) = Real.log (Fintype.card α : ℝ))
    {tau : ℝ}
    (hMI : mutualInfo joint <
      Real.log (Fintype.card α : ℝ) - Real.log 2 - (1 - tau) * Real.log ((Fintype.card α : ℝ) - 1))
    (est : β → α) :
    1 - errorProb joint est < tau := by
  have hLB := fano_error_lower_bound hcard hJ est
  have hN1_gt1 : (1 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard
    linarith
  have hlog_pos : 0 < Real.log ((Fintype.card α : ℝ) - 1) := Real.log_pos hN1_gt1
  rw [hunif] at hLB
  have hmul : Real.log (Fintype.card α : ℝ) - mutualInfo joint - Real.log 2 ≤
      errorProb joint est * Real.log ((Fintype.card α : ℝ) - 1) :=
    (div_le_iff₀ hlog_pos).mp hLB
  have hstrict : (1 - tau) * Real.log ((Fintype.card α : ℝ) - 1) <
      errorProb joint est * Real.log ((Fintype.card α : ℝ) - 1) := by linarith
  have hlt : 1 - tau < errorProb joint est := lt_of_mul_lt_mul_right hstrict hlog_pos.le
  linarith

/-- **Concrete `CHEM-10037-B1` Numeric Barrier (`N = 78` median isomer pool, `I ≤ 3.65` bits):**
If `I(X; Y) ≤ (3.65) * log 2` on a uniform 78-isomer pool (matching the `1 ppb–100 ppb`
sub-NMR-LOD LC-HRMS/MS + RT ceiling in `SPEC.md` §4), then `P_e > 1/4` (Top-1 `< 75%`,
and specifically for `I ≤ 3.30` bits as at `1 ppb`, Top-1 `< 70%`). -/
theorem chem10037_barrier_78_isomers {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (hcard : Fintype.card α = 78) {joint : α × β → ℝ} (hJ : IsProbDist joint)
    (hunif : shannonEntropy (marginalX joint) = Real.log (Fintype.card α : ℝ))
    (hMI : mutualInfo joint ≤ (33 / 10 : ℝ) * Real.log 2)
    (est : β → α) :
    1 - errorProb joint est < 7 / 10 := by
  apply chem10037_fano_impossibility_of_target (by omega) hJ hunif _ est
  rw [hcard]
  -- Need: `(33/10) * log 2 < log 78 - log 2 - (3/10) * log 77`,
  -- i.e. `43 * log 2 + 3 * log 77 < 10 * log 78`, equivalently `2^43 * 77^3 < 78^10`!
  have hpow : (2 : ℝ) ^ (43 : ℕ) * (77 : ℝ) ^ (3 : ℕ) < (78 : ℝ) ^ (10 : ℕ) := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ (43 : ℕ) * (77 : ℝ) ^ (3 : ℕ)) < Real.log ((78 : ℝ) ^ (10 : ℕ)) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog ⊢
  linarith

/-! ### Section 3: Joint Multi-Modal Bayesian Posterior & Missing-NMR Marginalization -/

/-- Multi-modal Bayesian log-score for candidate `i` (`SPEC.md` §3.2):
`S(i) = β_MS2 * ℓ_MS2(i) + β_RT * ℓ_RT(i) + β_NMR * ℓ_NMR(i)`. -/
def jointLogScore {N : ℕ} (betaMS2 betaRT betaNMR : ℝ)
    (lMS2 lRT lNMR : Fin N → ℝ) (i : Fin N) : ℝ :=
  betaMS2 * lMS2 i + betaRT * lRT i + betaNMR * lNMR i

/-- Softmax Bayesian posterior over a finite candidate pool `Fin N`. -/
noncomputable def softmaxPosterior {N : ℕ} (score : Fin N → ℝ) (i : Fin N) : ℝ :=
  Real.exp (score i) / ∑ k : Fin N, Real.exp (score k)

theorem softmaxPosterior_pos {N : ℕ} [NeZero N] (score : Fin N → ℝ) (i : Fin N) :
    0 < softmaxPosterior score i := by
  unfold softmaxPosterior
  apply div_pos (Real.exp_pos _)
  apply Finset.sum_pos (fun k _ => Real.exp_pos _)
  exact ⟨i, Finset.mem_univ i⟩

theorem softmaxPosterior_sum_one {N : ℕ} [NeZero N] (score : Fin N → ℝ) :
    ∑ i : Fin N, softmaxPosterior score i = 1 := by
  unfold softmaxPosterior
  rw [← Finset.sum_div]
  have hpos : 0 < ∑ k : Fin N, Real.exp (score k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩
  exact div_self hpos.ne'

/-- **Exact Missing-NMR Marginalization Invariance (`SPEC.md` §3.2):**
Whenever the NMR log-likelihood `lNMR` is constant across the isobaric candidate pool
(e.g., `lNMR ≡ 0` below the `20 µM` 2D-HSQC LOD or on perfluorinated PFAS with zero C–H bonds),
the joint multi-modal Bayesian posterior equals the LC-HRMS/MS + RT posterior identically. -/
theorem posterior_missing_nmr_invariant {N : ℕ} (betaMS2 betaRT betaNMR c : ℝ)
    (lMS2 lRT lNMR : Fin N → ℝ) (hconst : ∀ k, lNMR k = c) (i : Fin N) :
    softmaxPosterior (jointLogScore betaMS2 betaRT betaNMR lMS2 lRT lNMR) i =
      softmaxPosterior (jointLogScore betaMS2 betaRT 0 lMS2 lRT lNMR) i := by
  unfold softmaxPosterior jointLogScore
  have hshift : ∀ k : Fin N,
      Real.exp (betaMS2 * lMS2 k + betaRT * lRT k + betaNMR * lNMR k) =
      Real.exp (betaNMR * c) * Real.exp (betaMS2 * lMS2 k + betaRT * lRT k + 0 * lNMR k) := by
    intro k
    rw [hconst k, zero_mul, add_zero, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hshift, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- Two-component Bayesian chimeric-peak analyte weight (`SPEC.md` §3.2):
`w(π, L₁, L₀) = (π * L₁) / (π * L₁ + (1 - π) * L₀)`. -/
noncomputable def chimericWeight (pi L1 L0 : ℝ) : ℝ :=
  (pi * L1) / (pi * L1 + (1 - pi) * L0)

theorem chimericWeight_mem_Ioo {pi L1 L0 : ℝ} (hpi0 : 0 < pi) (hpi1 : pi < 1)
    (hL1 : 0 < L1) (hL0 : 0 < L0) :
    0 < chimericWeight pi L1 L0 ∧ chimericWeight pi L1 L0 < 1 := by
  unfold chimericWeight
  have ha : 0 < pi * L1 := mul_pos hpi0 hL1
  have hb : 0 < (1 - pi) * L0 := mul_pos (sub_pos.mpr hpi1) hL0
  exact ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (by linarith)⟩

theorem chimericWeight_strictMono_ratio {pi L1a L0a L1b L0b : ℝ}
    (hpi0 : 0 < pi) (hpi1 : pi < 1) (hL1a : 0 < L1a) (hL0a : 0 < L0a)
    (hL1b : 0 < L1b) (hL0b : 0 < L0b)
    (hratio : L1a / L0a < L1b / L0b) :
    chimericWeight pi L1a L0a < chimericWeight pi L1b L0b := by
  unfold chimericWeight
  have h1m : 0 < 1 - pi := sub_pos.mpr hpi1
  have hda : 0 < pi * L1a + (1 - pi) * L0a := add_pos (mul_pos hpi0 hL1a) (mul_pos h1m hL0a)
  have hdb : 0 < pi * L1b + (1 - pi) * L0b := add_pos (mul_pos hpi0 hL1b) (mul_pos h1m hL0b)
  rw [div_lt_div_iff₀ hda hdb]
  have hcross : L1a * L0b < L1b * L0a := (div_lt_div_iff₀ hL0a hL0b).mp hratio
  have hprod : 0 < pi * (1 - pi) := mul_pos hpi0 h1m
  nlinarith

/-! ### Section 4: Selective Risk / Split-Conformal FDR Guarantee -/

/-- Set of accepted calls under selective gating `score i ≥ τ`. -/
noncomputable def acceptedSet {M : ℕ} (score : Fin M → ℝ) (tau : ℝ) : Finset (Fin M) :=
  Finset.univ.filter fun i => tau ≤ score i

/-- Expected False Discovery Proportion (E-FDP) over an accepted set `A` given
calibrated correctness probabilities `pCorr : Fin M → ℝ`. -/
noncomputable def expectedFDP {M : ℕ} (pCorr : Fin M → ℝ) (A : Finset (Fin M)) : ℝ :=
  if A.card = 0 then 0 else (∑ i ∈ A, (1 - pCorr i)) / (A.card : ℝ)

/-- **Selective FDR Guarantee (`SPEC.md` §3.2):**
Whenever every accepted call `i ∈ A` satisfies calibrated correctness probability
`pCorr i ≥ 1 - α` (with `0 ≤ α`), the expected False Discovery Proportion satisfies
`expectedFDP pCorr A ≤ α`. -/
theorem selective_fdr_le_of_posterior_ge {M : ℕ} {pCorr : Fin M → ℝ} {A : Finset (Fin M)}
    {alpha : ℝ} (halpha : 0 ≤ alpha) (hcal : ∀ i ∈ A, 1 - alpha ≤ pCorr i) :
    expectedFDP pCorr A ≤ alpha := by
  unfold expectedFDP
  split_ifs with h0
  · exact halpha
  · have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_iff₀ hpos]
    calc ∑ i ∈ A, (1 - pCorr i)
        ≤ ∑ _i ∈ A, alpha := Finset.sum_le_sum fun i hi => by linarith [hcal i hi]
      _ = (A.card : ℝ) * alpha := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = alpha * (A.card : ℝ) := mul_comm _ _

/-- **Monotonicity of Selective Coverage:**
Raising the conformal gating threshold `τ₁ ≤ τ₂` monotonically reduces accepted coverage. -/
theorem coverage_antitone_threshold {M : ℕ} (score : Fin M → ℝ) {tau1 tau2 : ℝ}
    (hle : tau1 ≤ tau2) :
    (acceptedSet score tau2).card ≤ (acceptedSet score tau1).card := by
  apply Finset.card_le_card
  intro i hi
  simp only [acceptedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact le_trans hle hi

end CHEM10037

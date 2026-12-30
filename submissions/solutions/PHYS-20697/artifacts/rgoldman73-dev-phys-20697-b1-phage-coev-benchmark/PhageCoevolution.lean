import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Lean 4 Formalization of the PHYS-20697-B1 E. coli / T-even Phage Coevolutionary Model

This module formally verifies the core mathematical invariants, conservation laws,
lytic invasion/extinction thresholds, and receptor-cost competitive-exclusion theorems
governing the resource-explicit multi-strain Erlang-delay ODE and serial-transfer
microcosm model in `PHYS-20697-B1` (`SPEC.md` §2.1–§2.7, `benchmark.py`).

## Main Machine-Checked Theorems

1. **Monod Kinetics (`monodRate_nonneg`, `monodRate_lt_max`, `monodRate_strictMono`):**
   Positivity, strict carrying upper bound, and strict monotonicity in limiting glucose
   concentration `R ≥ 0` under receptor-mutation fitness cost `c_i ∈ [0, 1)`.
2. **Orthant Boundary Sub-tangency (`dR_nonneg_at_zero`, `dB_eq_zero_at_zero`,
   `dI_nonneg_at_zero`, `dP_nonneg_at_zero`):**
   The continuous-time vector field is inward-pointing on every boundary face of the
   non-negative state orthant (`R ≥ 0`, `B_i ≥ 0`, `I_{i,j}^{(m)} ≥ 0`, `P_j ≥ 0`).
3. **Exact Carbon/Biomass Mass Conservation & Global ODE Invariance
   (`dC_tot_eq`, `dC_tot_le_chemostat`, `dC_tot_le_zero_batch`,
    `C_tot_le_R_in_of_hasDerivAt`, `B_tot_le_carrying_capacity`,
    `C_tot_serial_transfer_le`, `C_tot_mutation_invariant`):**
   Exact algebraic cancellation of Monod uptake, phage adsorption, and all `M` Erlang
   latent transitions yields `dC_tot/dt = D * (R_in - C_tot) - (1 / Y_0) * ∑ k_L * I^{(M-1)}`.
   Via an exponential integrating factor (`HasDerivAt` + mean-value monotonicity),
   any differentiable non-negative trajectory with `C_tot(0) ≤ R_in` satisfies
   `C_tot(t) ≤ R_in` and `B_tot(t) ≤ Y_0 * R_in` for all `t ≥ 0`. Both serial-transfer
   dilution resets (`1:100`) and biomass-conserving bacterial strain transfers preserve
   this bound.
4. **Exact Erlang-Stage Phage Lyapunov Functional & Basic Reproduction Threshold
   (`dPhagePotential_eq`, `phage_washout_of_R0_le_one`,
    `phage_potential_antitone_of_R0_le_one`, `phage_equilibrium_host_threshold`):**
   With stage survival factor `η_j = (k_{L,j} / (k_{L,j} + D))^M`, the weighted phage
   potential `Φ_j = P_j + β_j ∑_m (k_{L,j} / (k_{L,j} + D))^{M - m} ∑_i I_{i,j}^{(m)}`
   telescopes identically across all `M` latent compartments:
   `dΦ_j/dt = ((β_j * η_j - 1) * ∑_i φ_{i,j} B_i - (D + δ_P)) * P_j`.
   Whenever the basic reproduction number `R_{0,j} ≤ 1`, `Φ_j` is non-increasing along
   every non-negative ODE trajectory; at any phage-present equilibrium (`P_j > 0`),
   the effective susceptible host density is uniquely pinned to `(D + δ_P) / (β_j * η_j - 1)`.
5. **Receptor Fitness Cost, Competitive Exclusion, ARD/FSD Structure, & Reference Certification
   (`phage_free_ratio_deriv_neg`, `phage_free_no_coexistence_of_distinct_costs`,
    `ard_cost_strictMono`, `ard_burst_strictAnti`, `fsd_alpha_symm`,
    `phys20697_ref_host_invades`, `phys20697_ref_phage_invades`):**
   In phage-free chemostats, any resistant mutant with cost `c_i > c_0` has strictly
   negative log-ratio derivative relative to wild-type whenever `R > 0`, ruling out
   phage-free coexistence of strains with distinct costs. The `PHYS-20697-B1` reference
   parameters are certified to allow wild-type *E. coli* persistence (`μ_0(R_in) > D`)
   and ancestral T-even phage invasion (`R_{0,0}(Y_0 R_in) > 1`).
-/

namespace PHYS20697

open Finset

/-! ### Section 1: Multi-Strain Erlang-Delay Chemostat & Serial-Transfer Model -/

/-- Parameter bundle for the `N_B`-host, `N_P`-phage, `M`-stage Erlang coevolution ODE
(`SPEC.md` §2.2, where `M ≥ 1` is encoded as `M = mStages + 1`). -/
structure PhageParams (NB NP mStages : ℕ) where
  muMax : ℝ
  K_R : ℝ
  Y0 : ℝ
  R_in : ℝ
  D : ℝ
  deltaP : ℝ
  cost : Fin NB → ℝ
  phi : Fin NB → Fin NP → ℝ
  kL : Fin NP → ℝ
  beta : Fin NP → ℝ

/-- Physical positivity and cost assumptions matching `SPEC.md` §2.2 and §2.6. -/
structure ValidParams {NB NP mStages : ℕ} (p : PhageParams NB NP mStages) : Prop where
  muMax_pos : 0 < p.muMax
  K_R_pos : 0 < p.K_R
  Y0_pos : 0 < p.Y0
  R_in_pos : 0 < p.R_in
  D_nonneg : 0 ≤ p.D
  deltaP_nonneg : 0 ≤ p.deltaP
  cost_nonneg : ∀ i, 0 ≤ p.cost i
  cost_lt_one : ∀ i, p.cost i < 1
  phi_nonneg : ∀ i j, 0 ≤ p.phi i j
  kL_pos : ∀ j, 0 < p.kL j
  beta_pos : ∀ j, 0 < p.beta j

/-- Instantaneous state of the `PHYS-20697-B1` mechanistic system (`SPEC.md` §2.1). -/
structure PhageState (NB NP mStages : ℕ) where
  R : ℝ
  B : Fin NB → ℝ
  I : Fin NB → Fin NP → Fin (mStages + 1) → ℝ
  P : Fin NP → ℝ

/-- Non-negativity of all state compartments (`SPEC.md` §1.2, §2.1). -/
def PhageState.Nonneg {NB NP mStages : ℕ} (s : PhageState NB NP mStages) : Prop :=
  0 ≤ s.R ∧ (∀ i, 0 ≤ s.B i) ∧ (∀ i j m, 0 ≤ s.I i j m) ∧ (∀ j, 0 ≤ s.P j)

/-- Monod growth rate with receptor-mutation fitness cost (`SPEC.md` §2.2):
`μ_i(R) = μ_{max,0} * (1 - c_i) * R / (K_R + R)`. -/
noncomputable def monodRate {NB NP mStages : ℕ} (p : PhageParams NB NP mStages)
    (i : Fin NB) (R : ℝ) : ℝ :=
  p.muMax * (1 - p.cost i) * (R / (p.K_R + R))

/-- Total bacterial density (uninfected + all Erlang latent stages), `SPEC.md` §2.1. -/
def totalBacteria {NB NP mStages : ℕ} (s : PhageState NB NP mStages) : ℝ :=
  (∑ i : Fin NB, s.B i) + ∑ i : Fin NB, ∑ j : Fin NP, ∑ m : Fin (mStages + 1), s.I i j m

/-- Total free phage density, `SPEC.md` §2.1. -/
def totalPhage {NB NP mStages : ℕ} (s : PhageState NB NP mStages) : ℝ :=
  ∑ j : Fin NP, s.P j

/-- Total nutrient-equivalent carbon mass (`SPEC.md` §2.7):
`C_tot(s) = R + B_tot / Y_0`. -/
noncomputable def C_tot {NB NP mStages : ℕ} (p : PhageParams NB NP mStages)
    (s : PhageState NB NP mStages) : ℝ :=
  s.R + totalBacteria s / p.Y0

/-- Nutrient ODE right-hand side `dR/dt` (`SPEC.md` §2.2). -/
noncomputable def dR {NB NP mStages : ℕ} (p : PhageParams NB NP mStages)
    (s : PhageState NB NP mStages) : ℝ :=
  p.D * (p.R_in - s.R) - ∑ i : Fin NB, (monodRate p i s.R / p.Y0) * s.B i

/-- Uninfected host ODE right-hand side `dB_i/dt` (`SPEC.md` §2.2). -/
noncomputable def dB {NB NP mStages : ℕ} (p : PhageParams NB NP mStages)
    (s : PhageState NB NP mStages) (i : Fin NB) : ℝ :=
  (monodRate p i s.R - p.D) * s.B i - s.B i * ∑ j : Fin NP, p.phi i j * s.P j

/-- Erlang latent compartment ODE right-hand side `dI_{i,j}^{(m)}/dt` (`SPEC.md` §2.2).
Index `m = 0` corresponds to stage `1` (entry from adsorption); `m = k + 1` receives
transitions from stage `k`. -/
noncomputable def dI {NB NP mStages : ℕ} (p : PhageParams NB NP mStages)
    (s : PhageState NB NP mStages) (i : Fin NB) (j : Fin NP) : Fin (mStages + 1) → ℝ
  | ⟨0, _⟩ => p.phi i j * s.B i * s.P j - (p.kL j + p.D) * s.I i j ⟨0, Nat.succ_pos _⟩
  | ⟨k + 1, hk⟩ =>
      p.kL j * s.I i j ⟨k, Nat.lt_of_succ_lt hk⟩ - (p.kL j + p.D) * s.I i j ⟨k + 1, hk⟩

/-- Free phage ODE right-hand side `dP_j/dt` (`SPEC.md` §2.2). -/
noncomputable def dP {NB NP mStages : ℕ} (p : PhageParams NB NP mStages)
    (s : PhageState NB NP mStages) (j : Fin NP) : ℝ :=
  (∑ i : Fin NB, p.beta j * p.kL j * s.I i j (Fin.last mStages))
    - s.P j * (∑ i : Fin NB, p.phi i j * s.B i)
    - (p.D + p.deltaP) * s.P j

/-! ### Section 2: Monod Kinetics Properties -/

theorem monodRate_nonneg {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) (i : Fin NB) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ monodRate p i R := by
  unfold monodRate
  have h1 : 0 < 1 - p.cost i := sub_pos.mpr (hp.cost_lt_one i)
  have hden : 0 < p.K_R + R := by linarith [hp.K_R_pos]
  exact mul_nonneg (mul_nonneg hp.muMax_pos.le h1.le) (div_nonneg hR hden.le)

theorem monodRate_pos {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) (i : Fin NB) {R : ℝ} (hR : 0 < R) :
    0 < monodRate p i R := by
  unfold monodRate
  have h1 : 0 < 1 - p.cost i := sub_pos.mpr (hp.cost_lt_one i)
  have hden : 0 < p.K_R + R := by linarith [hp.K_R_pos]
  exact mul_pos (mul_pos hp.muMax_pos h1) (div_pos hR hden)

theorem monodRate_lt_max {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) (i : Fin NB) {R : ℝ} (hR : 0 ≤ R) :
    monodRate p i R < p.muMax * (1 - p.cost i) := by
  unfold monodRate
  have h1 : 0 < p.muMax * (1 - p.cost i) :=
    mul_pos hp.muMax_pos (sub_pos.mpr (hp.cost_lt_one i))
  have hden : 0 < p.K_R + R := by linarith [hp.K_R_pos]
  have hfrac : R / (p.K_R + R) < 1 := (div_lt_one hden).mpr (by linarith [hp.K_R_pos])
  calc p.muMax * (1 - p.cost i) * (R / (p.K_R + R))
      < p.muMax * (1 - p.cost i) * 1 := mul_lt_mul_of_pos_left hfrac h1
    _ = p.muMax * (1 - p.cost i) := mul_one _

theorem monodRate_strictMono {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) (i : Fin NB) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hlt : R₁ < R₂) :
    monodRate p i R₁ < monodRate p i R₂ := by
  unfold monodRate
  have h1 : 0 < p.muMax * (1 - p.cost i) :=
    mul_pos hp.muMax_pos (sub_pos.mpr (hp.cost_lt_one i))
  have hd1 : 0 < p.K_R + R₁ := by linarith [hp.K_R_pos]
  have hd2 : 0 < p.K_R + R₂ := by linarith [hp.K_R_pos]
  have hfrac : R₁ / (p.K_R + R₁) < R₂ / (p.K_R + R₂) := by
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith [hp.K_R_pos]
  exact mul_lt_mul_of_pos_left hfrac h1

/-! ### Section 3: Boundary Inward-Pointing Conditions (Positivity Preservation) -/

theorem dR_nonneg_at_zero {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) {s : PhageState NB NP mStages} (hR : s.R = 0) :
    0 ≤ dR p s := by
  unfold dR monodRate
  simp [hR]
  exact mul_nonneg hp.D_nonneg hp.R_in_pos.le

theorem dB_eq_zero_at_zero {NB NP mStages : ℕ} (p : PhageParams NB NP mStages)
    {s : PhageState NB NP mStages} {i : Fin NB} (hB : s.B i = 0) :
    dB p s i = 0 := by
  unfold dB
  simp [hB]

theorem dI_nonneg_at_zero {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) {s : PhageState NB NP mStages} (hs : s.Nonneg)
    (i : Fin NB) (j : Fin NP) (m : Fin (mStages + 1)) (hIm : s.I i j m = 0) :
    0 ≤ dI p s i j m := by
  rcases m with ⟨_ | k, hk⟩
  · dsimp only [dI]
    rw [hIm, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg (hp.phi_nonneg i j) (hs.2.1 i)) (hs.2.2.2 j)
  · dsimp only [dI]
    rw [hIm, mul_zero, sub_zero]
    exact mul_nonneg (hp.kL_pos j).le (hs.2.2.1 i j ⟨k, Nat.lt_of_succ_lt hk⟩)

theorem dP_nonneg_at_zero {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) {s : PhageState NB NP mStages} (hs : s.Nonneg)
    (j : Fin NP) (hPj : s.P j = 0) :
    0 ≤ dP p s j := by
  unfold dP
  rw [hPj, zero_mul, mul_zero, sub_zero, sub_zero]
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (mul_nonneg (hp.beta_pos j).le (hp.kL_pos j).le) (hs.2.2.1 i j _)

/-! ### Section 4: Exact Carbon/Biomass Conservation Identity & Global ODE Invariance -/

/-- Exact telescoping identity across the `M = mStages + 1` Erlang latent compartments:
`∑_{m=0}^{mStages} dI(i, j, m) = φ_{i,j} B_i P_j - k_{L,j} I_{i,j}^{(M-1)} - D ∑_m I_{i,j}^{(m)}`. -/
lemma sum_dI_eq {NB NP : ℕ} :
    ∀ (mStages : ℕ) (p : PhageParams NB NP mStages) (s : PhageState NB NP mStages)
      (i : Fin NB) (j : Fin NP),
    (∑ m : Fin (mStages + 1), dI p s i j m) =
      p.phi i j * s.B i * s.P j
        - p.kL j * s.I i j (Fin.last mStages)
        - p.D * ∑ m : Fin (mStages + 1), s.I i j m := by
  intro mStages p s i j
  -- Rewrite each term `dI p s i j m` by splitting `(kL + D) * I` and telescoping the shift sum
  have hsplit : ∀ m : Fin (mStages + 1),
      dI p s i j m =
        (if h : m.val = 0 then p.phi i j * s.B i * s.P j
         else p.kL j * s.I i j ⟨m.val - 1, by omega⟩)
        - p.kL j * s.I i j m - p.D * s.I i j m := by
    intro m
    rcases m with ⟨_ | k, hk⟩
    · simp [dI]; ring
    · simp [dI]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- Prove the pure shift telescoping identity: `∑ (if m=0 then A else kL*I_{m-1}) - ∑ kL*I_m = A - kL*I_{last}`
  suffices htele :
      (∑ m : Fin (mStages + 1),
          if h : m.val = 0 then p.phi i j * s.B i * s.P j
          else p.kL j * s.I i j ⟨m.val - 1, by omega⟩)
        - p.kL j * ∑ m : Fin (mStages + 1), s.I i j m =
      p.phi i j * s.B i * s.P j - p.kL j * s.I i j (Fin.last mStages) by
    linarith
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
  rw [Fin.sum_univ_castSucc]
  simp only [← Finset.mul_sum]
  have hcast :
      (∑ x : Fin mStages, s.I i j ⟨x.val, by omega⟩) =
      (∑ x : Fin mStages, s.I i j x.castSucc) := by
    rfl
  rw [hcast]
  ring

/-- Time-derivative expression of total carbon-equivalent mass `C_tot` along the ODE vector field. -/
noncomputable def dC_tot {NB NP mStages : ℕ} (p : PhageParams NB NP mStages)
    (s : PhageState NB NP mStages) : ℝ :=
  dR p s + ((∑ i : Fin NB, dB p s i) +
    ∑ i : Fin NB, ∑ j : Fin NP, ∑ m : Fin (mStages + 1), dI p s i j m) / p.Y0

/-- **Exact Carbon/Biomass Conservation Identity (`SPEC.md` §2.7):**
Monod nutrient uptake, phage adsorption, and all `M` Erlang latent transitions cancel
identically, leaving only chemostat inflow/dilution and irreversible lysis loss. -/
theorem dC_tot_eq {NB NP mStages : ℕ} {p : PhageParams NB NP mStages} (hp : ValidParams p)
    (s : PhageState NB NP mStages) :
    dC_tot p s =
      p.D * (p.R_in - C_tot p s)
        - (∑ i : Fin NB, ∑ j : Fin NP, p.kL j * s.I i j (Fin.last mStages)) / p.Y0 := by
  have hY : p.Y0 ≠ 0 := hp.Y0_pos.ne'
  unfold dC_tot dR dB C_tot totalBacteria
  -- Apply `sum_dI_eq` to the inner Erlang sum
  simp_rw [sum_dI_eq]
  -- Expand sums cleanly
  have hBsum :
      (∑ i : Fin NB, ((monodRate p i s.R - p.D) * s.B i - s.B i * ∑ j : Fin NP, p.phi i j * s.P j)) =
      (∑ i : Fin NB, monodRate p i s.R * s.B i)
        - p.D * (∑ i : Fin NB, s.B i)
        - (∑ i : Fin NB, ∑ j : Fin NP, p.phi i j * s.B i * s.P j) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hIsum :
      (∑ i : Fin NB, ∑ j : Fin NP,
          (p.phi i j * s.B i * s.P j
            - p.kL j * s.I i j (Fin.last mStages)
            - p.D * ∑ m : Fin (mStages + 1), s.I i j m)) =
      (∑ i : Fin NB, ∑ j : Fin NP, p.phi i j * s.B i * s.P j)
        - (∑ i : Fin NB, ∑ j : Fin NP, p.kL j * s.I i j (Fin.last mStages))
        - p.D * (∑ i : Fin NB, ∑ j : Fin NP, ∑ m : Fin (mStages + 1), s.I i j m) := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hRsum :
      (∑ i : Fin NB, monodRate p i s.R / p.Y0 * s.B i) =
      (∑ i : Fin NB, monodRate p i s.R * s.B i) / p.Y0 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hBsum, hIsum, hRsum]
  field_simp [hY]
  ring

/-- **Chemostat Carbon-Balance Differential Inequality (`SPEC.md` §2.7):**
For any non-negative state, `dC_tot/dt ≤ D * (R_in - C_tot)`. -/
theorem dC_tot_le_chemostat {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) {s : PhageState NB NP mStages} (hs : s.Nonneg) :
    dC_tot p s ≤ p.D * (p.R_in - C_tot p s) := by
  rw [dC_tot_eq hp s]
  have hloss : 0 ≤ (∑ i : Fin NB, ∑ j : Fin NP, p.kL j * s.I i j (Fin.last mStages)) / p.Y0 := by
    apply div_nonneg _ hp.Y0_pos.le
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (hp.kL_pos j).le (hs.2.2.1 i j _)
  linarith

/-- **Batch / Intra-Passage Serial-Transfer Monotonicity (`D = 0`, `SPEC.md` §2.7):**
Within any serial-transfer passage (`D = 0`), `dC_tot/dt ≤ 0`. -/
theorem dC_tot_le_zero_batch {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) (hD : p.D = 0) {s : PhageState NB NP mStages} (hs : s.Nonneg) :
    dC_tot p s ≤ 0 := by
  have h := dC_tot_le_chemostat hp hs
  simpa [hD] using h

/-- **Continuous-Time Global Mass-Balance Invariance (`SPEC.md` §2.7):**
For any trajectory `s : ℝ → PhageState NB NP mStages` that is non-negative on `[0, T]`
and satisfies the `PHYS-20697-B1` ODE (`HasDerivAt (fun t => C_tot p (s t)) (dC_tot p (s t)) t`)
with `C_tot(0) ≤ R_in`, we have `C_tot(t) ≤ R_in` for all `t ∈ [0, T]`. -/
theorem C_tot_le_R_in_of_hasDerivAt {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) {T : ℝ} (hT : 0 ≤ T)
    (s : ℝ → PhageState NB NP mStages)
    (hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, (s t).Nonneg)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt (fun u => C_tot p (s u)) (dC_tot p (s t)) t)
    (hinit : C_tot p (s 0) ≤ p.R_in) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, C_tot p (s t) ≤ p.R_in := by
  -- Integrating factor: `g(t) = exp(D * t) * (C_tot(s t) - R_in)` has `g'(t) ≤ 0` on `[0, T]`
  let g : ℝ → ℝ := fun t => Real.exp (p.D * t) * (C_tot p (s t) - p.R_in)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt g
        (Real.exp (p.D * t) * (dC_tot p (s t) + p.D * (C_tot p (s t) - p.R_in))) t := by
    intro t ht
    have hexp : HasDerivAt (fun u => Real.exp (p.D * u)) (Real.exp (p.D * t) * p.D) t := by
      have hlin : HasDerivAt (fun u => p.D * u) p.D t := by
        simpa using (hasDerivAt_id t).const_mul p.D
      simpa [mul_comm] using hlin.exp
    have hsub : HasDerivAt (fun u => C_tot p (s u) - p.R_in) (dC_tot p (s t)) t :=
      (hderiv t ht).sub_const p.R_in
    have hprod := hexp.mul hsub
    convert hprod using 1
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := fun t ht =>
    (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_anti : AntitoneOn g (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hg_cont
    · intro t ht
      exact (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) T := interior_subset ht
      rw [(hg_deriv t ht').deriv]
      have hle := dC_tot_le_chemostat hp (hnonneg t ht')
      have hfac : dC_tot p (s t) + p.D * (C_tot p (s t) - p.R_in) ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hfac
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hgt_le : g t ≤ g 0 := hg_anti h0 ht ht.1
  have hg0_nonpos : g 0 ≤ 0 := by
    simp only [g, mul_zero, Real.exp_zero, one_mul]
    linarith
  have hgt_nonpos : Real.exp (p.D * t) * (C_tot p (s t) - p.R_in) ≤ 0 := le_trans hgt_le hg0_nonpos
  have hsub_nonpos : C_tot p (s t) - p.R_in ≤ 0 :=
    nonpos_of_mul_nonpos_right hgt_nonpos (Real.exp_pos _)
  linarith

/-- **Carrying-Capacity Bound (`SPEC.md` §2.6–§2.7):**
Whenever `s` is non-negative and `C_tot p s ≤ R_in`, total bacterial density satisfies
`B_tot ≤ Y_0 * R_in`. -/
theorem B_tot_le_carrying_capacity {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) {s : PhageState NB NP mStages} (hs : s.Nonneg)
    (hC : C_tot p s ≤ p.R_in) :
    totalBacteria s ≤ p.Y0 * p.R_in := by
  unfold C_tot at hC
  have hdiv : totalBacteria s / p.Y0 ≤ p.R_in := by linarith [hs.1]
  exact (div_le_iff₀ hp.Y0_pos).mp hdiv |>.trans_eq (mul_comm _ _)

/-- **Serial-Transfer Dilution Invariance (`SPEC.md` §2.3 & §2.7):**
At a passage reset with dilution fraction `d_xfer ∈ [0, 1]`, fresh medium replenishment
`R⁺ = (1 - d_xfer) * R_in + d_xfer * R⁻`, and thinned biomass `B_tot⁺ ≤ d_xfer * B_tot⁻`,
the invariant `C_tot ≤ R_in` is preserved. -/
theorem C_tot_serial_transfer_le {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) {sPrev sNext : PhageState NB NP mStages}
    {dXfer : ℝ} (hd0 : 0 ≤ dXfer)
    (hR : sNext.R = (1 - dXfer) * p.R_in + dXfer * sPrev.R)
    (hB : totalBacteria sNext ≤ dXfer * totalBacteria sPrev)
    (hPrev : C_tot p sPrev ≤ p.R_in) :
    C_tot p sNext ≤ p.R_in := by
  unfold C_tot at hPrev ⊢
  have hBdiv : totalBacteria sNext / p.Y0 ≤ dXfer * (totalBacteria sPrev / p.Y0) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hB hp.Y0_pos.le
  nlinarith

/-- **Biomass-Conserving Mutation Invariance (`SPEC.md` §2.5 & `benchmark.py`):**
Transferring biomass `amt` from host strain `i₁` to distinct strain `i₂` leaves `totalBacteria`
and `C_tot` strictly unchanged. -/
theorem C_tot_mutation_invariant {NB NP mStages : ℕ} (p : PhageParams NB NP mStages)
    (s : PhageState NB NP mStages) {i₁ i₂ : Fin NB} (hne : i₁ ≠ i₂) (amt : ℝ) :
    let s' : PhageState NB NP mStages :=
      { s with B := fun i => if i = i₁ then s.B i - amt else if i = i₂ then s.B i + amt else s.B i }
    C_tot p s' = C_tot p s := by
  intro s'
  unfold C_tot totalBacteria
  congr 1
  congr 1
  have hBsum : (∑ i : Fin NB, s'.B i) = ∑ i : Fin NB, s.B i := by
    have hrewrite : ∀ i : Fin NB,
        s'.B i = s.B i + (if i = i₂ then amt else 0) - (if i = i₁ then amt else 0) := by
      intro i
      dsimp [s']
      by_cases h1 : i = i₁
      · subst h1; simp [hne]
      · by_cases h2 : i = i₂
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp [hrewrite, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hBsum]

/-! ### Section 5: Exact Erlang-Stage Phage Lyapunov Functional & Reproduction Threshold -/

/-- Exact fraction of cells infected by phage `j` that survive chemostat washout across
all `M = mStages + 1` Erlang latent stages to reach lysis:
`η_j = (k_{L,j} / (k_{L,j} + D))^M`. -/
noncomputable def erlangSurvival {NB NP mStages : ℕ} (p : PhageParams NB NP mStages)
    (j : Fin NP) : ℝ :=
  (p.kL j / (p.kL j + p.D)) ^ (mStages + 1)

/-- Exact stage-weighted total phage potential for strain `j`:
`Φ_j(s) = P_j + β_j ∑_{m=0}^{M-1} (k_{L,j} / (k_{L,j} + D))^{M - m} ∑_i I_{i,j}^{(m)}`. -/
noncomputable def phagePotential {NB NP mStages : ℕ} (p : PhageParams NB NP mStages)
    (s : PhageState NB NP mStages) (j : Fin NP) : ℝ :=
  s.P j + p.beta j *
    ∑ m : Fin (mStages + 1),
      (p.kL j / (p.kL j + p.D)) ^ (mStages + 1 - m.val) *
        (∑ i : Fin NB, s.I i j m)

/-- Time-derivative expression of `phagePotential p s j` along the ODE vector field. -/
noncomputable def dPhagePotential {NB NP mStages : ℕ} (p : PhageParams NB NP mStages)
    (s : PhageState NB NP mStages) (j : Fin NP) : ℝ :=
  dP p s j + p.beta j *
    ∑ m : Fin (mStages + 1),
      (p.kL j / (p.kL j + p.D)) ^ (mStages + 1 - m.val) *
        (∑ i : Fin NB, dI p s i j m)

/-- Effective susceptible host adsorption rate experienced by phage strain `j`. -/
def effectiveAdsorption {NB NP mStages : ℕ} (p : PhageParams NB NP mStages)
    (s : PhageState NB NP mStages) (j : Fin NP) : ℝ :=
  ∑ i : Fin NB, p.phi i j * s.B i

/-- Basic reproduction number of phage strain `j` on host distribution `s`:
`R_{0,j}(s) = (β_j * η_j * ∑_i φ_{i,j} B_i) / (D + δ_P + ∑_i φ_{i,j} B_i)`. -/
noncomputable def phageR0 {NB NP mStages : ℕ} (p : PhageParams NB NP mStages)
    (s : PhageState NB NP mStages) (j : Fin NP) : ℝ :=
  (p.beta j * erlangSurvival p j * effectiveAdsorption p s j) /
    (p.D + p.deltaP + effectiveAdsorption p s j)

/-- Exact weighted Erlang telescoping identity for a single host-phage pair `(i, j)`. -/
lemma weighted_sum_dI_eq {NB NP : ℕ} :
    ∀ (mStages : ℕ) (p : PhageParams NB NP mStages), ValidParams p →
      ∀ (s : PhageState NB NP mStages) (i : Fin NB) (j : Fin NP),
    (∑ m : Fin (mStages + 1),
        (p.kL j / (p.kL j + p.D)) ^ (mStages + 1 - m.val) * dI p s i j m) =
      erlangSurvival p j * (p.phi i j * s.B i * s.P j)
        - p.kL j * s.I i j (Fin.last mStages) := by
  intro mStages p hp s i j
  set q : ℝ := p.kL j / (p.kL j + p.D)
  have hden : p.kL j + p.D ≠ 0 := by linarith [hp.kL_pos j, hp.D_nonneg]
  have hq_mul : q * (p.kL j + p.D) = p.kL j := div_mul_cancel₀ _ hden
  have hterm : ∀ m : Fin (mStages + 1),
      q ^ (mStages + 1 - m.val) * dI p s i j m =
        (if h : m.val = 0 then q ^ (mStages + 1) * (p.phi i j * s.B i * s.P j)
         else q ^ (mStages + 1 - m.val) * p.kL j * s.I i j ⟨m.val - 1, by omega⟩)
        - q ^ (mStages - m.val) * p.kL j * s.I i j m := by
    intro m
    have hexp : mStages + 1 - m.val = (mStages - m.val) + 1 := by omega
    have hpow : q ^ (mStages + 1 - m.val) * (p.kL j + p.D) =
        q ^ (mStages - m.val) * p.kL j := by
      rw [hexp, pow_succ, mul_assoc, hq_mul]
    rcases m with ⟨_ | k, hk⟩
    · simp only [↓reduceDIte, Nat.sub_zero, dI]
      have h0 : q ^ (mStages + 1) * (p.kL j + p.D) = q ^ mStages * p.kL j := by
        simpa using hpow
      calc q ^ (mStages + 1) * (p.phi i j * s.B i * s.P j - (p.kL j + p.D) * s.I i j ⟨0, hk⟩)
          = q ^ (mStages + 1) * (p.phi i j * s.B i * s.P j) -
              (q ^ (mStages + 1) * (p.kL j + p.D)) * s.I i j ⟨0, hk⟩ := by ring
        _ = q ^ (mStages + 1) * (p.phi i j * s.B i * s.P j) -
              q ^ mStages * p.kL j * s.I i j ⟨0, hk⟩ := by rw [h0]
    · simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, dI]
      calc q ^ (mStages + 1 - (k + 1)) *
            (p.kL j * s.I i j ⟨k, Nat.lt_of_succ_lt hk⟩ -
              (p.kL j + p.D) * s.I i j ⟨k + 1, hk⟩)
          = q ^ (mStages + 1 - (k + 1)) * p.kL j * s.I i j ⟨k, Nat.lt_of_succ_lt hk⟩ -
              (q ^ (mStages + 1 - (k + 1)) * (p.kL j + p.D)) * s.I i j ⟨k + 1, hk⟩ := by ring
        _ = q ^ (mStages + 1 - (k + 1)) * p.kL j * s.I i j ⟨k, Nat.lt_of_succ_lt hk⟩ -
              q ^ (mStages - (k + 1)) * p.kL j * s.I i j ⟨k + 1, hk⟩ := by rw [hpow]
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
  rw [Fin.sum_univ_castSucc]
  have hlast : q ^ (mStages - (Fin.last mStages).val) * p.kL j * s.I i j (Fin.last mStages) =
      p.kL j * s.I i j (Fin.last mStages) := by
    simp [Fin.val_last]
  rw [hlast]
  have hmatch :
      (∑ x : Fin mStages, q ^ (mStages + 1 - (x.val + 1)) * p.kL j * s.I i j ⟨x.val, by omega⟩) =
      (∑ x : Fin mStages, q ^ (mStages - x.castSucc.val) * p.kL j * s.I i j x.castSucc) := by
    apply Finset.sum_congr rfl
    intro x _
    have hx : mStages + 1 - (x.val + 1) = mStages - x.val := by omega
    rw [hx]
    rfl
  rw [hmatch]
  unfold erlangSurvival
  ring

/-- **Exact Phage Potential Derivative Identity:**
All `M` latent-stage densities cancel identically in `dΦ_j/dt`. -/
theorem dPhagePotential_eq {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) (s : PhageState NB NP mStages) (j : Fin NP) :
    dPhagePotential p s j =
      ((p.beta j * erlangSurvival p j - 1) * effectiveAdsorption p s j - (p.D + p.deltaP)) *
        s.P j := by
  unfold dPhagePotential dP effectiveAdsorption
  have hswap :
      (∑ m : Fin (mStages + 1),
          (p.kL j / (p.kL j + p.D)) ^ (mStages + 1 - m.val) * (∑ i : Fin NB, dI p s i j m)) =
      ∑ i : Fin NB, ∑ m : Fin (mStages + 1),
        (p.kL j / (p.kL j + p.D)) ^ (mStages + 1 - m.val) * dI p s i j m := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  simp_rw [weighted_sum_dI_eq mStages p hp s _ j, Finset.sum_sub_distrib]
  have h1 :
      p.beta j * (∑ i : Fin NB, erlangSurvival p j * (p.phi i j * s.B i * s.P j)) =
      p.beta j * erlangSurvival p j * (∑ i : Fin NB, p.phi i j * s.B i) * s.P j := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 :
      p.beta j * (∑ i : Fin NB, p.kL j * s.I i j (Fin.last mStages)) =
      ∑ i : Fin NB, p.beta j * p.kL j * s.I i j (Fin.last mStages) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [mul_sub, h1, h2]
  ring

/-- **Phage Washout Differential Inequality (`R_{0,j} ≤ 1`):**
Whenever `R_{0,j}(s) ≤ 1` (with positive total loss rate `D + δ_P + ∑ φ B > 0`) on a
non-negative state `s`, the phage potential satisfies `dΦ_j/dt ≤ 0`. -/
theorem phage_washout_of_R0_le_one {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) {s : PhageState NB NP mStages} (hs : s.Nonneg) (j : Fin NP)
    (hloss : 0 < p.D + p.deltaP + effectiveAdsorption p s j)
    (hR0 : phageR0 p s j ≤ 1) :
    dPhagePotential p s j ≤ 0 := by
  rw [dPhagePotential_eq hp s j]
  unfold phageR0 at hR0
  have hnum : p.beta j * erlangSurvival p j * effectiveAdsorption p s j ≤
      p.D + p.deltaP + effectiveAdsorption p s j :=
    (div_le_one hloss).mp hR0
  have hcoeff : (p.beta j * erlangSurvival p j - 1) * effectiveAdsorption p s j -
      (p.D + p.deltaP) ≤ 0 := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg hcoeff (hs.2.2.2 j)

/-- **Global Trajectory Phage-Potential Decay (`R_{0,j}(s(t)) ≤ 1` on `[0, T]`):**
Along any differentiable non-negative ODE trajectory with `R_{0,j}(s(t)) ≤ 1` on `[0, T]`,
the total phage potential `Φ_j(s(t))` is non-increasing, so `P_j(t) ≤ Φ_j(s(t)) ≤ Φ_j(s(0))`. -/
theorem phage_potential_antitone_of_R0_le_one {NB NP mStages : ℕ}
    {p : PhageParams NB NP mStages} (hp : ValidParams p)
    {T : ℝ} (j : Fin NP)
    (s : ℝ → PhageState NB NP mStages)
    (hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, (s t).Nonneg)
    (hloss : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < p.D + p.deltaP + effectiveAdsorption p (s t) j)
    (hR0 : ∀ t ∈ Set.Icc (0 : ℝ) T, phageR0 p (s t) j ≤ 1)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt (fun u => phagePotential p (s u) j) (dPhagePotential p (s t) j) t) :
    AntitoneOn (fun t => phagePotential p (s t) j) (Set.Icc 0 T) := by
  have hcont : ContinuousOn (fun t => phagePotential p (s t) j) (Set.Icc 0 T) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont
  · intro t ht
    exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(hderiv t ht').deriv]
    exact phage_washout_of_R0_le_one hp (hnonneg t ht') j (hloss t ht') (hR0 t ht')

/-- **Exact Phage-Present Equilibrium Host Threshold:**
At any steady state with `P_j > 0` and net burst `β_j * η_j > 1`, `dΦ_j/dt = 0` holds
if and only if the effective susceptible host adsorption equals `(D + δ_P) / (β_j * η_j - 1)`. -/
theorem phage_equilibrium_host_threshold {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) (s : PhageState NB NP mStages) (j : Fin NP)
    (hP : 0 < s.P j) (hnet : 1 < p.beta j * erlangSurvival p j) :
    dPhagePotential p s j = 0 ↔
      effectiveAdsorption p s j = (p.D + p.deltaP) / (p.beta j * erlangSurvival p j - 1) := by
  rw [dPhagePotential_eq hp s j]
  have hpos : 0 < p.beta j * erlangSurvival p j - 1 := sub_pos.mpr hnet
  constructor
  · intro h
    have hcoeff : (p.beta j * erlangSurvival p j - 1) * effectiveAdsorption p s j -
        (p.D + p.deltaP) = 0 := by
      rcases mul_eq_zero.mp h with hc | hP0
      · exact hc
      · linarith
    have heq : (p.beta j * erlangSurvival p j - 1) * effectiveAdsorption p s j = p.D + p.deltaP := by
      linarith
    exact eq_div_of_mul_eq hpos.ne' (by linarith)
  · intro heq
    rw [heq, mul_div_cancel₀ _ hpos.ne', sub_self, zero_mul]

/-! ### Section 6: Receptor-Cost Competitive Exclusion & ARD/FSD Regime Structure -/

/-- **Phage-Free Competitive Exclusion of Costly Resistant Mutants (`SPEC.md` §1.1 #4):**
When free phage is absent (`∀ j, P_j = 0`), any resistant strain `i` with strictly higher
receptor fitness cost than strain `i₀` (`cost i₀ < cost i`) experiences a strictly negative
ratio derivative `(dB_i * B_{i₀} - B_i * dB_{i₀}) < 0` whenever `R > 0`, `B_i > 0`, `B_{i₀} > 0`. -/
theorem phage_free_ratio_deriv_neg {NB NP mStages : ℕ} {p : PhageParams NB NP mStages}
    (hp : ValidParams p) {s : PhageState NB NP mStages}
    (hnoP : ∀ j, s.P j = 0) {i₀ i : Fin NB} (hcost : p.cost i₀ < p.cost i)
    (hR : 0 < s.R) (hB₀ : 0 < s.B i₀) (hBi : 0 < s.B i) :
    dB p s i * s.B i₀ - s.B i * dB p s i₀ < 0 := by
  have hPzero : ∀ k, (∑ j : Fin NP, p.phi k j * s.P j) = 0 := by
    intro k
    simp [hnoP]
  have hdB : ∀ k, dB p s k = (monodRate p k s.R - p.D) * s.B k := by
    intro k
    unfold dB
    rw [hPzero k, mul_zero, sub_zero]
  rw [hdB i, hdB i₀]
  have hfactor :
      (monodRate p i s.R - p.D) * s.B i * s.B i₀ -
        s.B i * ((monodRate p i₀ s.R - p.D) * s.B i₀) =
      (monodRate p i s.R - monodRate p i₀ s.R) * (s.B i * s.B i₀) := by ring
  rw [hfactor]
  have hrate : monodRate p i s.R < monodRate p i₀ s.R := by
    unfold monodRate
    have hden : 0 < p.K_R + s.R := by linarith [hp.K_R_pos]
    have hfrac : 0 < s.R / (p.K_R + s.R) := div_pos hR hden
    have h1 : 1 - p.cost i < 1 - p.cost i₀ := by linarith
    have h2 : p.muMax * (1 - p.cost i) < p.muMax * (1 - p.cost i₀) :=
      mul_lt_mul_of_pos_left h1 hp.muMax_pos
    exact mul_lt_mul_of_pos_right h2 hfrac
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hrate) (mul_pos hBi hB₀)

/-- **Phage-Free Competitive Exclusion at Equilibrium:**
In the absence of phage (`∀ j, P_j = 0`), no chemostat equilibrium with `R > 0` can support
two positive host strains (`B_{i₀} > 0`, `B_i > 0`) having distinct receptor fitness costs. -/
theorem phage_free_no_coexistence_of_distinct_costs {NB NP mStages : ℕ}
    {p : PhageParams NB NP mStages} (hp : ValidParams p) {s : PhageState NB NP mStages}
    (hnoP : ∀ j, s.P j = 0) {i₀ i : Fin NB} (hcost : p.cost i₀ < p.cost i)
    (hR : 0 < s.R) (hB₀ : 0 < s.B i₀) (hBi : 0 < s.B i)
    (heq₀ : dB p s i₀ = 0) (heqi : dB p s i = 0) : False := by
  have hneg := phage_free_ratio_deriv_neg hp hnoP hcost hR hB₀ hBi
  rw [heq₀, heqi] at hneg
  linarith

/-- **ARD Escalating Receptor Cost (`SPEC.md` §2.4):**
`c_i = 1 - (1 - c_step)^i` with `c_step = 0.08` lies in `[0, 1)` and is strictly increasing. -/
noncomputable def ardCost (cStep : ℝ) (i : ℕ) : ℝ :=
  1 - (1 - cStep) ^ i

theorem ardCost_mem_Ico {cStep : ℝ} (hc0 : 0 < cStep) (hc1 : cStep < 1) (i : ℕ) :
    0 ≤ ardCost cStep i ∧ ardCost cStep i < 1 := by
  unfold ardCost
  have hbase_pos : 0 < 1 - cStep := by linarith
  have hbase_le : 1 - cStep ≤ 1 := by linarith
  constructor
  · have hpow : (1 - cStep) ^ i ≤ 1 := pow_le_one₀ hbase_pos.le hbase_le
    linarith
  · have hpow : 0 < (1 - cStep) ^ i := pow_pos hbase_pos i
    linarith

theorem ardCost_strictMono {cStep : ℝ} (hc0 : 0 < cStep) (hc1 : cStep < 1) :
    StrictMono (ardCost cStep) := by
  intro a b hab
  unfold ardCost
  have hbase_pos : 0 < 1 - cStep := by linarith
  have hbase_lt : 1 - cStep < 1 := by linarith
  have hpow : (1 - cStep) ^ b < (1 - cStep) ^ a :=
    pow_lt_pow_right_of_lt_one₀ hbase_pos hbase_lt hab
  linarith

/-- **ARD Nested Infection Matrix (`SPEC.md` §2.4):**
Phage `j` infects host `i` iff `i ≤ j`, so host range is strictly nested (monotone in `j`). -/
def ardAlpha (L : ℕ) (i j : Fin L) : ℝ :=
  if i.val ≤ j.val then 1 else 0

theorem ardAlpha_nested (L : ℕ) {i j₁ j₂ : Fin L} (hj : j₁.val ≤ j₂.val) :
    ardAlpha L i j₁ ≤ ardAlpha L i j₂ := by
  unfold ardAlpha
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · norm_num
  · exact le_rfl

/-- **ARD Generalist Burst Trade-Off (`SPEC.md` §2.4):**
`β_j = β_0 * (1 - κ_P * j)` is strictly decreasing in host-range index `j`. -/
noncomputable def ardBurst (beta0 kappaP : ℝ) (j : ℕ) : ℝ :=
  beta0 * (1 - kappaP * (j : ℝ))

theorem ardBurst_strictAnti {beta0 kappaP : ℝ} (hb : 0 < beta0) (hk : 0 < kappaP) :
    StrictAnti (ardBurst beta0 kappaP) := by
  intro a b hab
  unfold ardBurst
  have habR : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  have hmul : kappaP * (a : ℝ) < kappaP * (b : ℝ) := mul_lt_mul_of_pos_left habR hk
  have hsub : 1 - kappaP * (b : ℝ) < 1 - kappaP * (a : ℝ) := by linarith
  exact mul_lt_mul_of_pos_left hsub hb

/-- **FSD Matching-Alleles Infection Matrix (`SPEC.md` §2.4):**
Symmetric and strictly diagonally dominant (`1 > ε_leak`). -/
def fsdAlpha (L : ℕ) (epsLeak : ℝ) (i j : Fin L) : ℝ :=
  if i = j then 1 else epsLeak

theorem fsdAlpha_symm (L : ℕ) (epsLeak : ℝ) (i j : Fin L) :
    fsdAlpha L epsLeak i j = fsdAlpha L epsLeak j i := by
  unfold fsdAlpha
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

theorem fsdAlpha_diag_gt_offdiag (L : ℕ) {epsLeak : ℝ} (heps : epsLeak < 1)
    {i j : Fin L} (hne : i ≠ j) :
    fsdAlpha L epsLeak i j < fsdAlpha L epsLeak i i := by
  unfold fsdAlpha
  simp [hne, heps]

/-! ### Section 7: Certification of `PHYS-20697-B1` Reference *E. coli* / T-even Parameters -/

/-- Exact `PHYS-20697-B1` reference chemostat ARD parameter instance (`SPEC.md` §2.4 & §2.6):
`L = 5`, `M = 4` (`mStages = 3`), `μ_max = 0.80`, `K_R = 4.0`, `Y_0 = 5×10^5`,
`R_in = 100`, `D = 0.20`, `φ_0 = 2×10^{-8}`, `τ_0 = 0.45` (`k_L = 4 / 0.45 = 80/9`),
`β_0 = 100`, `δ_P = 0.02`, `c_step = 0.08`, `κ_P = 0.10`. -/
noncomputable def phys20697RefARD : PhageParams 5 5 3 where
  muMax := 4 / 5
  K_R := 4
  Y0 := 500000
  R_in := 100
  D := 1 / 5
  deltaP := 1 / 50
  cost := fun i => ardCost (2 / 25) i.val
  phi := fun i j => (2 / 100000000) * ardAlpha 5 i j
  kL := fun _ => 80 / 9
  beta := fun j => ardBurst 100 (1 / 10) j.val

theorem phys20697RefARD_valid : ValidParams phys20697RefARD where
  muMax_pos := by dsimp [phys20697RefARD]; norm_num
  K_R_pos := by dsimp [phys20697RefARD]; norm_num
  Y0_pos := by dsimp [phys20697RefARD]; norm_num
  R_in_pos := by dsimp [phys20697RefARD]; norm_num
  D_nonneg := by dsimp [phys20697RefARD]; norm_num
  deltaP_nonneg := by dsimp [phys20697RefARD]; norm_num
  cost_nonneg := fun i =>
    (ardCost_mem_Ico (cStep := 2 / 25) (by norm_num) (by norm_num) i.val).1
  cost_lt_one := fun i =>
    (ardCost_mem_Ico (cStep := 2 / 25) (by norm_num) (by norm_num) i.val).2
  phi_nonneg := fun i j => by
    dsimp [phys20697RefARD, ardAlpha]
    split_ifs <;> norm_num
  kL_pos := fun _ => by dsimp [phys20697RefARD]; norm_num
  beta_pos := fun j => by
    dsimp [phys20697RefARD, ardBurst]
    have hj : (j.val : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    nlinarith

/-- **Wild-type *E. coli* persistence in the reference chemostat:**
`μ_0(R_in) = 0.80 * (100 / 104) > 0.20 = D`, so every host strain `i ∈ Fin 5`
(even the maximally cost-burdened mutant `i = 4`) exceeds chemostat washout at `R = R_in`. -/
theorem phys20697_ref_host_persists (i : Fin 5) :
    phys20697RefARD.D < monodRate phys20697RefARD i phys20697RefARD.R_in := by
  dsimp [monodRate, phys20697RefARD, ardCost]
  fin_cases i <;> norm_num

/-- **Ancestral T-even phage invasion at carrying capacity (`R_{0,0}(K_carry) > 1`):**
At carrying capacity `B_0 = Y_0 * R_in = 5 × 10^7 cells/mL`, the ancestral phage (`j = 0`)
has `φ_{0,0} B_0 = 1.0 h^{-1}`, Erlang survival `η_0 = (80 / 81.8)^4 > 0.91`, and
basic reproduction number `R_{0,0} > 70 > 1`. -/
theorem phys20697_ref_phage_invades :
    let sCarry : PhageState 5 5 3 :=
      { R := 0
        B := fun i => if i = 0 then phys20697RefARD.Y0 * phys20697RefARD.R_in else 0
        I := fun _ _ _ => 0
        P := fun _ => 0 }
    1 < phageR0 phys20697RefARD sCarry 0 := by
  intro sCarry
  unfold phageR0 erlangSurvival effectiveAdsorption
  have hsum :
      (∑ i : Fin 5, phys20697RefARD.phi i 0 * sCarry.B i) = 1 := by
    rw [Fin.sum_univ_five]
    dsimp [sCarry, phys20697RefARD, ardAlpha]
    norm_num
  rw [hsum]
  dsimp [phys20697RefARD, ardBurst]
  norm_num

end PHYS20697

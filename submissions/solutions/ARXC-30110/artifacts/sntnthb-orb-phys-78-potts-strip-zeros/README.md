# ORB-PHYS-78 (ARXC-30110): Self-Dual Potts Strip Partition-Function-Zero Accumulation Locus (Chang–Shrock Conjecture)

This repository contains the pure **Lean 4 (`v4.36.0`)** formalization ([`SelfDualPottsStrip.lean`](SelfDualPottsStrip.lean)) and pure-stdlib **Python verification suite** ([`verify_all.py`](verify_all.py)) addressing **OpenProblemBench ORB-PHYS-78** (within `ARXC-30110`, *Arbitrary-width structure of the Potts partition-function-zero accumulation locus on self-dual square-lattice strips*).

## Summary of Results

1. **Resolution of Question (b) for both odd (`L_y = 5`) and even (`L_y = 6`) widths (`Q < 0`):**
   - **Odd `L_y = 5` (rigorously Gershgorin-certified):** On `y ∈ [3.3205, 3.3215]` (`Q = -y^2 ∈ [-11.0324, -11.0257]`), a disjoint simple eigenvalue crossing occurs where the top-2 sector-1 eigenvalue moduli (`|λ| ≥ 1049.10`) strictly dominate both the `d = 1` tail (`964.17`) and all higher sectors `d = 2..6` (`987.25`), certified via a Gershgorin inclusion check.
   - **Even `L_y = 6`:** On `y ∈ [3.65, 3.72]` (`Q ∈ [-13.8384, -13.3225]`), a dominant simple sector-1 eigenvalue exhibits a continuous argument flip (`-88.0° → -28.0°`) while strictly dominating all higher sectors `d = 2..7` (eigenpair residuals `< 1e-10`).

2. **All-`L_y` Structural & Spectral Theorems Formalized in Pure Lean 4.36.0 (`SelfDualPottsStrip.lean`):**
   - `12,444` lines, `604` audited declarations, **zero external imports** (no Mathlib), **zero warnings**, **zero `sorry`**, **zero `native_decide`**, axioms strictly within `[propext, Classical.choice, Quot.sound]`.
   - **Transfer-matrix factorization, signed half-step periodicity & unit-modulus parity (`v = -2`, all `L_y ≥ 1`, all sectors):**
     - `transfer_eq_halfStep_sq`: Exact Temperley–Lieb half-step factorization `T(v) = H(v)^2`.
     - `phi_intertwines_one_plus_U` & `phi_injective`: Exact vertex-representation intertwining `Φ((I + U_i(-2)) s)(x) = Φ(s)(x ∘ swap(i, i+1))` and injectivity on the link-state module `W_N`.
     - `cycle_pow_eq_id`, `halfCycle_pow_eq_id`, `transfer_neg_two_pow_eq_id`, `halfStep_neg_two_pow_eq_signed_id`, `halfStep_neg_two_double_pow_eq_id`, `eigenvalue_neg_two_unit_modulus`: Exact `(2L_y + 1)`-periodicity `T(-2)^(2L_y+1) = I`, signed half-step theorem `H(-2)^(2L_y+1) s = (-1)^(#arcs(s)) s` (hence `H(-2)^(2(2L_y+1)) = I`) across all link states and sectors, forcing all eigenvalues at `v = -2` (`Q = 4`) onto the unit circle `|λ| = 1`.
   - **Positive-real (`v > 0`, `Q > 0`) all-sector domination, sector-1 primitivity, & unique simple Perron root over `C(R)` (all `L_y ≥ 1`):**
     - `closeDefects` & `transferMatR_pow_closeDefects_lt_of_higher_sector`: Explicit order-preserving intertwining from higher defect sectors (`defectCount ≥ 2`) to sector 1 (`defectCount = 1`), with strict `(2L_y + 1)`-step domination below sector 1 for every positive test vector `x > 0`.
     - `transfer_sector1_primitive`: Exact entrywise positivity `((T^{(1)}(v))^((2L_y+1)^2 + 2))_{t,s} > 0` for all sector-1 link states `s, t`.
     - `positive_real_higher_sector_strictly_dominated`: Every complex higher-sector eigenvalue `μ` obeys `|μ|^2 < λ_1^2` strictly below the positive sector-1 Perron root `λ_1`.
     - `positive_real_sector1_unique_dominant_and_simple` & `positive_real_sector1_real_eigenspace_simple`: On sector 1, every eigenvalue `μ` obeys `|μ|^2 ≤ λ_1^2`, equality `|μ|^2 = λ_1^2` forces `μ = (λ_1, 0)` (unique simple dominant real eigenvalue collinear with the positive Perron vector `x`), and the `λ_1`-eigenspace is 1-dimensional.
   - **Exact Single-Arc Sector `d = L_y` 2×2 Chebyshev Blocks (all `L_y ≥ 1`):**
     - `singleArc_invariant_subspace`: Explicit Chebyshev invariance reducing the `d = L_y` transfer matrix to `2×2` blocks `M(v, c)`.
     - `singleArc_beraha_eigenvalue_one`: Exact Beraha crossing `λ = 1` at `v = -c` (`blockCharPoly (-c) c 1 = 0`).
     - `singleArc_discriminant`, `singleArc_neg_ray_nonpos_disc`, `singleArc_neg_ray_modulus`, `singleArc_sub_unit_on_interval`: Negative-ray conjugate pairing with `|λ|^2 = (1+v)^2` on `v ≤ -2` and strict Schur–Cohn sub-unit modulus `|λ| < 1` on `(-2, -c)`.
   - **Exact Amplitudes `κ^(d)(Q)`, Complete `L_y = 1` Degeneracy, & Gershgorin Disks:**
     - `kappa_eq_q_mul_kappaBar`, `kappaBar_even_root_two`, `kappaBar_mult3_roots`: Exact `Q`-divisibility and Beraha root vanishing at `Q = 2` (even `d`) and `Q = 1, 3` (`3 ∣ d`).
     - `ly1_neg_ray_degenerate`: Complete `L_y = 1` negative-ray (`4 ≤ Q ≤ ∞`) conjugate degeneracy.
     - `gershgorin_inclusion`: Abstract Gershgorin disk theorem over `C(R)` for any ordered commutative ring `R`, instantiated via Cauchy–Schwarz (`cpxBound_add`) without square roots.
   - **Arbitrary-`L_y`, All-Complex-Plane Exterior Strict Spectral Hierarchy (`Section 9`, all `L_y ≥ 1`, all `1 ≤ d1 < d2 ≤ L_y + 1`, all complex `arg(v) ∈ [0, 2π)`):**
     - `transferMatCpx`, `evalStepsCpx_transferSteps`, & `TMatEntryCpx_eq_coeff_steps`: Exact complex-polynomial step decomposition of `T_{L_y}^{(d)}(v)` over `C(R)`.
     - `transferSteps_deg_le`, `monomerDimer_mem_transferSteps`, & `defectCount_canonMonomerDimer`: Constructive level-2 cut-invariant proof that every entry has degree `≤ L_y + 1 - d`, while canonical monomer–dimer states achieve the exact maximum degree `a = L_y + 1 - d` with strictly positive leading trace.
     - `complex_exterior_eigenvalue_bound`: Uniform exterior bound `|μ| ≤ 2^(2 L_y) · |v|^(L_y + 1 - d)` across all sectors and all complex arguments `arg(v) ∈ [0, 2π)`.
     - `complex_exterior_sector_domination`: For EVERY width `L_y ≥ 1`, EVERY pair `1 ≤ d1 < d2 ≤ L_y + 1`, and EVERY complex `v` in the large-`|v|` exterior (`|v| > 2 · dim(W_{d1}) · 2^(2 L_y)`), sector `d1` strictly dominates every eigenvalue of sector `d2` (`|μ|^2 < |λ_{dom}|^2`).

3. **Transparent Scope & Open Gaps:**
   - This repository resolves Question (b) cleanly for `L_y = 5, 6` and establishes exact arbitrary-`L_y` theorems for `T = H^2`, `v = -2` periodicity and signed half-step identity, all-`L_y` positive-real (`v > 0`, `Q > 0`) higher-sector domination / sector-1 primitivity / unique simple Perron eigenvalue, **all-`L_y` all-complex-angle large-`|v|` exterior strict sector domination (`1 ≤ d1 < d2 ≤ L_y + 1`)**, the `d = L_y` sector, amplitude zeros, `L_y = 1`, and Gershgorin inclusion, plus Gershgorin-certified finite-width distinct-region witnesses `N_reg(L_y) ≥ 2 L_y` for `L_y = 2, 3, 4` (`Suite 7`).
   - The full global arbitrary-`L_y` Chang–Shrock region-count lower bound `N_reg(L_y) ≥ 2L_y` and small-`|v|` interior complex-plane sector dominance away from `v > 0` across all intermediate sectors `1 ≤ d < L_y` remain open.

## Reproduction

### Lean 4.36.0 Verification
```bash
elan run leanprover/lean4:v4.36.0 lean SelfDualPottsStrip.lean
```

### Pure-Stdlib Python Verification
```bash
python3 -u verify_all.py
```
Expected summary: 7 suites pass (`ALL CHECKS PASSED`), covering cell-module dimensions & `L_y = 2` Chang–Shrock formulas, integer `T(-2)^(2L_y+1) = I` and signed `H(-2)^(2L_y+1)` for `L_y = 1..5`, `d = L_y` 2×2 Chebyshev blocks for `L_y = 1..6`, certified `Q < 0` crossings for `L_y = 5` (Gershgorin-certified) and `L_y = 6`, `v > 0` Perron–Frobenius gaps / `v = -4` parity for `L_y = 1..5`, exact integer `closeDefects` intertwining (`L_y = 1..5`) & sector-1 primitivity `(T^{(1)}(2))^((2L_y+1)^2+2) > 0` (`L_y = 1..4`), and **Suite 7**: exact `deg(T^(d)) = L_y + 1 - d`, canonical leading trace `C(L_y + d, 2d - 1)`, `L(L - I)^(a+1) = 0` (`L_y = 1..4`), multi-angle complex-exterior strict hierarchy at `|v| = 100`, and Gershgorin-certified `N_reg(L_y) ≥ 2 L_y` distinct-region witnesses for `L_y = 2, 3, 4`.

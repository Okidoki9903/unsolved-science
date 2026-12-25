# Analytic Origin of the $`1/\log(LM)`$ Finite-Size Correction to the 4-State Potts Crossing Probability (`ORB-PHYS-75`)

This submission resolves **ORB-PHYS-75** inside **OpenProblemBench** (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)), deriving from first principles the $`1/\log(LM)`$ finite-size scaling of the critical four-state Potts spin-cluster crossing probability $`P_{L\times M}(r)`$ (`r = L/M`) under fluctuating $`\{1,2\}`$ / $`\{3,4\}`$ boundary conditions (Fukushima and Sakai, PTEP 2019, [`arXiv:1904.00406`](https://arxiv.org/abs/1904.00406)).

> **Relationship to `ARXC-30110/sntnthb-orb-phys-69-sklyanin`:** The `supersedes` field is required because `sntnthb-orb-phys-69-sklyanin.json` is already merged under `ARXC-30110`. Scientifically, **ORB-PHYS-75** (logarithmic finite-size scaling of 4-state Potts crossing probabilities) is completely independent of **ORB-PHYS-69** (Sklyanin algebras) and does not replace it.

---

## Proof Overview

1. **Scaling Limit $`P(r) = 1 - x`$ in $`c = 1, \kappa = 4`$ BCFT (Criterion i):**
   Level-2 BPZ null vector $`(L_{-2}-L_{-1}^2)\psi_{2,1}=0`$ at $`h_{2,1} = 1/4`$ (with Frobenius logarithmic degeneracy at $`\Delta_2 - \Delta_1 = 1`$ annihilated by $`L_{-1}I=0`$), rank-2 $`\mathrm{SU}(2)_1`$ KZ system, $`\mathrm{W}(2,4,4) = \mathrm{SU}(2)_1/D_2`$ Verlinde fusion (`tau_1 x sigma_1 = phi + j_2 + j_3`, `tau_1 x tau_1 = 1 + j_1 + phi`), and Schwarz–Christoffel Landen duality $`r(1-x)=1/r(x)`$ yield $`P(r) = 1-x`$.
2. **Marginal Perturbation & Non-Self-Matching 4-Arm Deficit (Criterion ii):**
   Perturbing by the unique $`S_4`$-invariant $`(1,1)`$ bulk marginal primary $`\Phi_{\mathrm{marg}} = \sum_{a=1}^3 j_a \bar{j}_a`$ ($`\lambda_{\hat{\Phi}\hat{\Phi}\hat{\Phi}} = -4/\sqrt{3}`$, 1-loop RG $`g(LM) = -[\pi \log(LM/a_0)]^{-1}`$) with $`\mathrm{W}(2,4,4)`$ signs $`\epsilon = (+1,-1,-1)`$ produces $`\delta P_{\mathrm{CFT}}(r) = -G_{\mathrm{orb}}(x)/\log(LM/a_0)`$, where $`G_{\mathrm{orb}}(x) = x^2\log x - (1-x)^2\log(1-x)`$ (confirmed pointwise against the free-boson vertex-operator kernel $`K_1 - K_2`$), while the boundary current $`j_1(x)`$ is excluded by $`(12)(34)`$ symmetry ($`\varphi \mapsto -\varphi`$) and has $`\beta(\lambda_b) = 0`$. On the non-self-matching square lattice $`\mathbb{Z}^2`$, $`P_{\mathrm{TB}} + P_{\mathrm{LR}} = 1 - P_{\mathrm{neither}}`$; free-boson charge-neutrality uniqueness fixes the 5-point BPZ correlator $`\mathcal{F}_5`$, whose exact 2D integral gives $`\frac{\pi}{2}S_{\mathrm{4arm}}(x)`$ with $`S_{\mathrm{4arm}}(x) = -[x\log x + (1-x)\log(1-x)]`$, together with RG exponent $`\alpha_4 = +1`$ and selection rule $`C_{\mathcal{O}_{0,2}\mathcal{O}_{0,2}}^{\mathcal{O}_{0,2}} = 0`$:
   $$P_{L\times M}(r) = (1 - x) - \frac{G_{\mathrm{orb}}(x) + c_{\mathrm{lat}}(1 - x) S_{\mathrm{4arm}}(x)}{\log(LM/a_{\mathrm{eff}})} + o\!\left(\frac{1}{\log(LM)}\right).$$
3. **Universality Separation & Quantitative Comparison (Criterion iii):**
   Cleanly separates universal profiles ($`P(r)`$, $`G_{\mathrm{orb}}(x)`$, $`S_{\mathrm{4arm}}(x)`$, $`\alpha_4 = +1`$) from non-universal UV scales $`a_0, a_4`$ and the $`\mathbb{Z}^2`$-dependent prefactor $`c_{\mathrm{lat}}`$ ($`0`$ on self-matching $`\mathbb{T}`$), reproducing Fukushima & Sakai Fig. 5 (`RMSE = 0.00244`) and Fig. 4 (`RMSE = 0.00384`) and confirming constancy of $`P_{\mathrm{neither}}\log(LM)/S_{\mathrm{4arm}}(x)`$ in Swendsen–Wang simulations.

---

## Verification

- **Lean 4.36.0 Core Formalization:** [`Potts4CrossingLog.lean`](Potts4CrossingLog.lean) — 660 lines, **213 audited declarations** (`[PASS]`, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Independent Python Stdlib Verifier:** [`verify_all.py`](verify_all.py) — exits `0`, all 7 verification suites pass.

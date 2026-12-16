# Exact Canonical Partition Function and Helmholtz vs. Casimir Forces in the $`d \ge 2`$ Spherical Model (`ORB-PHYS-56`)

This submission resolves **ORB-PHYS-56** inside **OpenProblemBench** (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)), extending the exact theory of the fixed-magnetization (canonical) ensemble and Helmholtz fluctuation-induced forces beyond 1D chains and beyond the free Gaussian fixed point (`arXiv:2603.16030`) to the $`d \ge 2`$ **short-range Berlin–Kac spherical model** across finite hypercubic tori and 3D film geometries (`PBC`, `ABC`, `DBC`, `NN`).

> **Relationship to `ARXC-30110/sntnthb-orb-phys-69-sklyanin`:** The `supersedes` field is required because `sntnthb-orb-phys-69-sklyanin.json` is already merged under `ARXC-30110`. Scientifically, **ORB-PHYS-56** (canonical spherical model & Helmholtz forces) is completely independent of **ORB-PHYS-69** (Sklyanin algebras) and does not replace it.

---

## Summary of Main Results

1. **Exact Fixed-$`M`$ Partition Function (Deliverable 1):**
   - Orthogonal separation of $`\mathbf{e}_0 = N^{-1/2}\mathbf{1}`$ reduces $`(\sum s_i = M, \sum s_i^2 = N)`$ identically to an $`(N-1)`$-sphere of radius $`\sqrt{N(1-m^2)}`$ ($`m = M/N`$), giving exact effective coupling rescaling $`K_{\mathrm{eff}} = K(1-m^2)`$ for constant-degree BCs (`PBC`, `NN`) and a universal Schur-complement Bromwich contour representation across all $`K \in \mathbb{R}`$, $`|M| < N`$, and all four BCs (`PBC`, `ABC`, `DBC`, `NN`), with closed-form resolvent $`G_0(z)`$, $`K=0`$ closed form, $`|M| \to N^-`$ saturated limit, and $`N=2,3,4`$ benchmarks ($`\mathrm{erf}`$ at $`2\times 2`$).
2. **Helmholtz Forces & Non-Scaling Corrections (Deliverable 2):**
   - Exact finite-$`N`$ non-scaling $`\frac{\ln N}{N}`$ corrections on $`d>2`$ PBC tori across all three regimes: $`+\frac{1}{2}`$ ($`K_{\mathrm{eff}} < K_c`$), $`+\frac{2}{d}`$ ($`K_{\mathrm{eff}} = K_c, 2<d<4`$), and $`-(g_{\min}/2 - 1)`$ ($`K_{\mathrm{eff}} > K_c`$).
   - Exact 3D film force difference $`F_{\mathrm{H}}^{(M)} - F_{\mathrm{H}}^{(m)} = m(h_{\mathrm{CE}} - h_{\mathrm{bulk}})`$, exact PBC scaling amplitude $`-2\zeta(3)/(5\pi)`$, exact ABC amplitude $`\frac{1}{3}\mathrm{Cl}_2(\frac{\pi}{3}) - \frac{\zeta(3)}{6\pi}`$, strictly attractive fixed-$`m`$ force $`\Theta_{\mathrm{H}}^{(m,\mathrm{PBC})} < 0`$, and exact sign reversal of $`\Theta_{\mathrm{H}}^{(M,\mathrm{PBC})}`$ to repulsive at $`x_m^* = 1.6753624296\dots`$ ($`K = K_c`$).
3. **Comparison with Grand-Canonical Casimir Force (Deliverable 3):**
   - Exact bilateral Laplace & Legendre relations, universal inequality $`f_{\mathrm{ex}}^{\mathrm{CE}} \ge f_{\mathrm{ex}}^{\mathrm{GCE}}`$, and full classification of coincidence ($`m=0`$ film limit, $`K_{\mathrm{eff}} > K_c`$ PBC/NN power-law orders) versus genuine $`O(L^{-3})`$, $`O(m^2/L^2)`$, and $`\frac{\ln N}{N}`$ divergences.

---

## Verification

- **Lean 4.36.0 Core Formalization:** [`SphericalHelmholtz.lean`](SphericalHelmholtz.lean) — 1,160 lines, **272 audited declarations** (`[PASS]`, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, concrete rational witness `RatQ`).
- **Independent Python Stdlib Verifier:** [`verify_all.py`](verify_all.py) — exits `0`, verifying all 5 suites (`G_0(z)` closed forms, exact $`Z_{\mathrm{CE}}`$ & Laplace transform, non-scaling $`\ln N / N`$ slopes, 3D film scaling/Legendre/sign reversal, and adversarial boundary tests).
